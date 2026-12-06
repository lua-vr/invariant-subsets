"""Post-process the latexdiff output paper-diff.tex so that it compiles cleanly.

Usage: python3 fixdiff.py OLD_TEX NEW_TEX OLD_AUX NEW_AUX DIFF_TEX

* Deleted text refers to labels of the old version.  Labels that the new version no longer defines get
  their old numbers, taken from a compilation of the old version (OLD_AUX), without hyperlink anchors.
* Labels inside deleted text are removed: they would be defined twice, and latexdiff turns deleted
  numbered equations into starred ones, where \\label is an error.
* The word diff of the bibliography is replaced by the merged list of references: entries of the new
  version only in blue, entries of the old version only in red, the others as in the new version.
* Macros of the old preamble that occur in deleted text are provided, long lines get some emergency
  stretch, and the table of Lean files gets a wrapping second column.
"""

import re
import sys

old_tex, new_tex, old_aux, new_aux, diff = sys.argv[1:6]

lab = re.compile(r'^\\newlabel\{([^}]*)\}\{\{([^}]*)\}\{([^}]*)\}')
with open(new_aux) as f:
    new = {m.group(1) for line in f if (m := lab.match(line))}
with open(old_aux) as f:
    extra = ['\\newlabel{%s}{{%s}{%s}{}{}{}}' % m.groups()
             for line in f if (m := lab.match(line)) and m.group(1) not in new]

with open(diff) as f:
    s = f.read()


def strip_labels_in_deleted(s):
    out, k = [], 0
    while (j := s.find('\\DIFdel{', k)) >= 0:
        m, depth = j + len('\\DIFdel'), 0
        while True:
            c = s[m]
            if c == '\\':
                m += 2
                continue
            depth += {'{': 1, '}': -1}.get(c, 0)
            m += 1
            if depth == 0:
                break
        out += [s[k:j], re.sub(r'\\label\{[^}]*\}', '', s[j:m])]
        k = m
    return ''.join(out) + s[k:]


s = strip_labels_in_deleted(s)


def bib_entries(path):
    with open(path) as f:
        t = f.read()
    body = t[t.index('\\begin{thebibliography}'):t.index('\\end{thebibliography}')]
    body = body[body.index('}') + 1:]
    item = re.compile(r'\\bibitem(?:\[[^\]]*\])?\{([^}]*)\}(.*?)(?=\\bibitem|\Z)', re.S)
    return [(m.group(1), m.group(2).strip()) for m in item.finditer(body)]


old_bib, new_bib = bib_entries(old_tex), bib_entries(new_tex)
old_keys = {k for k, _ in old_bib}
new_keys = {k for k, _ in new_bib}
bib = ['\\begin{thebibliography}{10}', '']
for k, text in new_bib:
    bib += ['\\bibitem{%s} %s' % (k, text if k in old_keys else '{\\color{blue}%s}' % text), '']
for k, text in old_bib:
    if k not in new_keys:
        bib += ['\\bibitem[%s]{%s} {\\color{red}%s}' % (k, k, text), '']
bib.append('\\end{thebibliography}')
start = s.index('\n\\begin{thebibliography}') + 1
end = s.rindex('\n\\end{thebibliography}') + len('\n\\end{thebibliography}')
s = s[:start] + '\n'.join(bib) + s[end:]

# The table of Lean files holds the file lists of both versions; let its second column wrap.
s = s.replace('\\begin{tabular}{ll}', '\\begin{tabular}{l>{\\raggedright\\arraybackslash}p{0.62\\textwidth}}')

pre = ['% Added by fixdiff.py: macros and labels of the old version that occur in deleted text.',
       '\\usepackage{array}',
       '\\providecommand{\\cl}{\\operatorname{cl}}',
       '\\setlength{\\emergencystretch}{3em}',
       '\\hypersetup{hypertexnames=false}',
       '\\makeatletter'] + extra + ['\\makeatother']
i = s.index('\n\\begin{document}') + 1
with open(diff, 'w') as f:
    f.write(s[:i] + '\n'.join(pre) + '\n' + s[i:])
