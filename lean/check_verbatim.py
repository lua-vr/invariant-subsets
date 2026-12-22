#!/usr/bin/env python3
"""Checks that the text of the blueprints is that of the papers, word by word and formula by formula.

Usage: ./check_verbatim.py [-v] [convex|subset]...

Compares the chapters in Blueprint/, with the docstrings of the `@[blueprint]` declarations they
place, against the LaTeX sources, which are compiled (pdflatex) for their numbers. Also compared:
punctuation, numbers of statements, equations and references, `paper_env` attributes, and the
titles, authors and abstracts on the home page.

Not compared: emphasis, paragraph breaks, the figures, the bibliography entries, the subject
classification and keywords, and Lean docstrings outside `@[blueprint]` declarations.

Exits with 0 if the texts agree, 1 if they differ, 2 if the check could not run (for instance
without the submodules `overleaf` and `convex`).
"""
import difflib
import re
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path

LEAN = Path(__file__).resolve().parent

# `cites` maps the keys of the paper to those of Blueprint/**/Bibliography.lean. The statement of a
# node in `excerpts` is a passage which the paper has elsewhere, too.
PAPERS = {
    "subset": dict(
        tex="overleaf/subset.tex", dir="Subset", excerpts={"Subset.Tower.IsLimitOp"},
        cites={"Hexagon": "Cla26", "BadeaHex": "Bad26a", "Badea": "Bad26b", "Enflo": "Enf87",
               "Read84": "Rea84", "Read85": "Rea85", "Read": "Rea88", "Herrero": "Her91",
               "Salas": "Sal91", "BCP": "BCP88", "AM": "AM04", "ReisLean": "Rei26"}),
    "convex": dict(
        tex="convex/convex-ISP-05.tex", dir="Convex", excerpts=set(),
        cites={"CL": "Cla26", "Exp": "Bad26a", "Badea": "Bad26b", "Reis": "Rei26",
               "Read88": "Rea88", "Kitai": "Kit82", "Muller": "Mul05", "Remmert": "Rem91"}),
}


class CannotRun(Exception):
    pass


# ---- the common form ----
# Words separated by spaces. A formula is one word `$...$` or `$$...$$`; statements, items and
# table cells start with a marker.

# Commands with arguments; braces around anything else are redundant and removed.
ARGS = {"^": 1, "_": 1, "\\frac": 2, "\\tfrac": 2, "\\dfrac": 2, "\\binom": 2, "\\overset": 2,
        "\\underset": 2, "\\stackrel": 2} | {
    "\\" + c: 1 for c in "sqrt tilde widetilde bar hat widehat overline underline vec dot mathbb "
    "mathcal mathrm mathfrak mathbf mathit operatorname text textup textrm tag pmod substack "
    "underbrace overbrace begin end".split()}


def math(s, display=False):
    """A formula without spaces and redundant braces."""
    toks = re.findall(r"\\[a-zA-Z]+|\\.|\S", s, re.S)

    def seq(i, nested):
        out, pending = [], 0
        while i < len(toks):
            t = toks[i]
            i += 1
            if t == "}":
                if not nested:
                    raise ValueError("unbalanced braces in " + s)
                return out, i
            if t == "{":
                inner, i = seq(i, True)
                if pending and len(inner) != 1:
                    inner = ["{", *inner, "}"]
                out += inner
                pending = max(pending - 1, 0)
            elif t in ARGS:
                out.append(t)
                pending = max(pending - 1, 0) + ARGS[t]
            else:
                out.append(t)
                pending = max(pending - 1, 0)
        if nested:
            raise ValueError("unbalanced braces in " + s)
        return out, i

    toks = seq(0, False)[0]
    word = "".join(t + "~" * bool(re.match(r"\\[a-zA-Z]", t) and u.isalpha())
                   for t, u in zip(toks, toks[1:] + [""]))
    return f" $${word}$$ " if display else f"${word}$"


def words(s):
    return unicodedata.normalize("NFC", s).split()


# ---- the papers ----
def group(s, i, o="{", c="}"):
    """The contents of the group opening at `s[i]`, and the index after it."""
    depth, j = 0, i
    while True:
        if s[j] == "\\":
            j += 2
            continue
        depth += (s[j] == o) - (s[j] == c)
        if s[j] == "}" and c != "}" or s[j] == "{" and o != "{":
            _, j = group(s, j)
            continue
        j += 1
        if depth == 0:
            return s[i + 1:j - 1], j


def environment(s, i, env):
    """The contents of the environment whose `\\begin` ends at `i`, and the index after it."""
    depth, start = 1, i
    for m in re.compile(r"\\(begin|end)\{%s\}" % re.escape(env)).finditer(s, i):
        depth += 1 if m.group(1) == "begin" else -1
        if depth == 0:
            return s[start:m.start()], m.end()
    raise ValueError("unclosed environment " + env)


THEOREMS = {"theorem": "theorem", "proposition": "proposition", "lemma": "lemma",
            "corollary": "corollary", "remark": "remark", "definition": "definition",
            "maintheorem": "theorem", "maincor": "corollary",
            "theoremA": "theorem A", "corB": "corollary B"}
FORMULAS = ("equation", "align", "gather")
ACCENTS = {"'": "\u0301", '"': "\u0308", "`": "\u0300", "^": "\u0302", "~": "\u0303"}


class Paper:
    def __init__(self, tex, cites):
        self.cites = cites
        self.section = self.statement = 0
        source = re.sub(r"(?<!\\)%.*\n?", "", tex.read_text())
        self.preamble, body = source.split(r"\begin{document}")
        self.numbers = self.compile(tex)
        self.macros = self.read_macros()
        body = body[:body.index(r"\begin{thebibliography}")]
        body = self.expand(re.sub(r"\\begingroup(\s|\\[a-z]+)*$", "", body))
        i = body.index(r"\begin{abstract}") + len(r"\begin{abstract}")
        abstract, i = environment(body, i, "abstract")
        title = group(self.preamble, self.preamble.index(r"\title{") + 6)[0].replace(r"\\", " ")
        authors = re.findall(r"\\author(?:\[\d\])?\{([^}]*)\}", self.preamble)
        self.home = words(f"{title} {', '.join(authors)} {self.text(abstract)}")
        self.body = words(self.text(body[body.index(r"\section", i):]))

    @staticmethod
    def compile(tex):
        """The numbers of the labels."""
        with tempfile.TemporaryDirectory() as out:
            for _ in range(2):
                run = subprocess.run(
                    ["pdflatex", "-draftmode", "-interaction=nonstopmode", "-halt-on-error",
                     "-output-directory", out, tex.name], cwd=tex.parent, capture_output=True)
                if run.returncode:
                    raise CannotRun(f"{tex} does not compile:\n"
                                    + run.stdout.decode(errors="replace")[-1500:])
            aux = (Path(out) / tex.with_suffix(".aux").name).read_text()
        numbers = {}
        for m in re.finditer(r"\\newlabel\{([^}]*)\}\{", aux):
            numbers[m.group(1)] = group(aux, m.end())[0]
        return numbers

    def read_macros(self):
        macros = {}
        for m in re.finditer(r"\\newcommand\{\\([a-zA-Z]+)\}(?:\[(\d)\])?(?=\{)", self.preamble):
            macros[m.group(1)] = int(m.group(2) or 0), group(self.preamble, m.end())[0]
        for m in re.finditer(r"\\DeclareMathOperator\{\\([a-zA-Z]+)\}(?=\{)", self.preamble):
            macros[m.group(1)] = 0, r"\operatorname{%s}" % group(self.preamble, m.end())[0]
        return macros

    def expand(self, s):
        out, i = [], 0
        for m in iter(lambda: re.compile(r"\\([a-zA-Z]+)").search(s, i), None):
            out.append(s[i:m.start()])
            i = m.end()
            if m.group(1) not in self.macros:
                out.append(m.group(0))
                continue
            arity, body = self.macros[m.group(1)]
            args = []
            for _ in range(arity):
                i += len(s[i:]) - len(s[i:].lstrip())
                if s[i] == "{":
                    arg, i = group(s, i)
                else:
                    a = re.compile(r"\\[a-zA-Z]+|\\.|.", re.S).match(s, i)
                    arg, i = a.group(0), a.end()
                args.append(arg)
            body = re.sub(r"#(\d)", lambda m: "{" + args[int(m.group(1)) - 1] + "}", body)
            out.append("{" + self.expand(body) + "}")
        return "".join(out) + s[i:]

    def number(self, label):
        n = self.numbers[label]
        return "$%s$" % n.strip("{}$").replace(" ", "") if "$" in n else n

    def formula(self, s, env="equation*"):
        """A displayed formula, with the number of each label as a `\\tag`."""
        rows, row, depth = [], "", 0
        for t in re.findall(r"\\(?:begin|end)\{[^}]*\}|\\\\|\\.|.", s, re.S):
            depth += (t.startswith(r"\begin") or t == "{") - (t.startswith(r"\end") or t == "}")
            if t == r"\\" and depth == 0 and not env.startswith("equation"):
                rows.append(row)
                row = ""
            else:
                row += t
        rows.append(row)
        for k, row in enumerate(rows):
            m = re.search(r"\\label\{([^}]*)\}", row)
            if m:
                row = row.replace(m.group(0), "")
                if r"\tag" not in row:
                    row += r"\tag{%s}" % self.numbers[m.group(1)]
            elif not env.endswith("*") and r"\tag" not in row:
                raise ValueError("the number of this formula is unknown, label it: " + s)
            rows[k] = row
        s = r"\\".join(rows)
        if not env.startswith("equation"):
            name = env.rstrip("*") + "*"
            s = r"\begin{%s}%s\end{%s}" % (name, s, name)
        return math(s, display=True)

    TOKEN = re.compile(
        r"\$([^$]*)\$|\\\((.*?)\\\)|\\\[(.*?)\\\]|\\begin\{([a-zA-Z]+\*?)\}"
        r"|\\((?:sub)?section)\*?(?=\{)|\\(ref|eqref|label)\{([^}]*)\}|\\cite(?=[\[{])"
        r"|\\(emph|textup|textbf|textit|texttt)(?=\{)|\\([\"'`^~])(?:\{(\w)\}|(\w))"
        r"|(\\(?:noindent|medskip|smallskip|FloatBarrier)(?![a-zA-Z]))"
        r"|\\([#&, ])|(---?)|([{}])|(~)|([^\\$])", re.S)

    def text(self, s):
        out, i = [], 0
        while i < len(s):
            m = self.TOKEN.match(s, i)
            if not m:
                raise ValueError("cannot read LaTeX: " + s[i:i + 80])
            i = m.end()
            (inline, inline2, shown, env, heading, ref, label, style, accent, a1, a2, _,
             char, dash, _, tie, other) = m.groups()
            if inline is not None or inline2 is not None:
                out.append(math(inline if inline is not None else inline2))
            elif shown is not None:
                out.append(self.formula(shown))
            elif env:
                body, i = environment(s, i, env)
                out.append(self.block(env, body))
            elif heading:
                title, i = group(s, i)
                if heading == "section" and s[i - len(title) - 3] != "*":
                    self.section += 1
                    self.statement = 0
                out.append(f" § {self.text(title)} ¶ ")
            elif ref == "ref":
                out.append(self.number(label))
            elif ref == "eqref":
                out.append(f"({self.number(label)})")
            elif m.group(0) == r"\cite":
                note = ""
                if s[i] == "[":
                    note, i = group(s, i, "[", "]")
                    note = ", " + self.text(note)
                keys, i = group(s, i)
                out.append("[" + ", ".join(self.cites.get(k.strip(), k.strip())
                                           for k in keys.split(",")) + note + "]")
            elif style:
                body, i = group(s, i)
                out.append(self.text(body))
            elif accent:
                out.append(unicodedata.normalize("NFC", (a1 or a2) + ACCENTS[accent]))
            elif char:
                out.append(char if char in "#&" else " ")
            elif dash:
                out.append("–" if dash == "--" else "—")
            elif tie:
                out.append(" ")
            elif other:
                out.append(other)
        return "".join(out)

    def block(self, env, s):
        if env.rstrip("*") in FORMULAS:
            return self.formula(s, env)
        title = None
        if env in THEOREMS or env in ("proof", "enumerate"):
            m = re.match(r"\s*\[", s)
            if m:
                title, i = group(s, m.end() - 1, "[", "]")
                s = s[i:]
        if env in THEOREMS:
            m = re.match(r"\s*\\label\{([^}]*)\}", s)
            if env in ("theoremA", "corB"):
                head = THEOREMS[env]
            elif env.startswith("main"):
                head = f"{THEOREMS[env]} {self.numbers[m.group(1)]}"
            else:
                self.statement += 1
                number = f"{self.section}.{self.statement}"
                if m and self.numbers[m.group(1)] != number:
                    raise ValueError(f"{m.group(1)} is {self.numbers[m.group(1)]}, not {number}")
                head = f"{THEOREMS[env]} {number}"
            return f" ⟦{head}⟧ {self.text(title) + '.' if title else ''} {self.text(s)} ¶ "
        if env == "proof":
            return f" {self.text(title) if title else 'Proof'}. {self.text(s)} □ "
        if env in ("enumerate", "itemize"):
            return self.items(env, title, s)
        if env in ("figure", "table"):
            label = self.numbers[re.search(r"\\label\{([^}]*)\}", s).group(1)]
            caption = group(s, s.index(r"\caption") + len(r"\caption"))[0]
            cells = self.table(s) if env == "table" else ""
            return f" {cells} {env.capitalize()} {label}. {self.text(caption)} ¶ "
        raise ValueError("unknown environment " + env)

    def items(self, env, options, s):
        label, k = "•", 0
        if env == "enumerate":
            m = re.search(r"label=(\\textup)?(?=\{)", options)
            label = group(options, m.end())[0]
            m = re.search(r"start=(\d+)", options)
            k = int(m.group(1)) - 1 if m else 0
        out, depth = [], 0
        for t in re.findall(r"\\(?:begin|end)\{[^}]*\}|\\item(?![a-zA-Z])|.", s, re.S):
            depth += t.startswith(r"\begin") - t.startswith(r"\end")
            if t == r"\item" and depth == 0:
                out.append("")
            elif out:
                out[-1] += t
            elif t.strip():
                raise ValueError("text before the first item: " + s[:80])
        text = ""
        for item in out:
            k += 1
            name = label.replace(r"\alph*", chr(96 + k)).replace(r"\arabic*", str(k)).replace(
                r"\roman*", ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii"][k - 1])
            text += f" ¶ {self.text(name)} {self.text(item)} "
        return text + " ¶ "

    def table(self, s):
        i = s.index(r"\begin{tabular}") + len(r"\begin{tabular}")
        _, i = group(s, i)
        s = re.sub(r"\\(top|mid|bottom)rule", "", environment(s, i, "tabular")[0])
        cells = []
        for row in s.split(r"\\"):
            m = re.match(r"\s*\\multicolumn\{\d\}(?=\{)", row)
            row = [group(row, group(row, m.end())[1])[0]] if m else re.split(r"(?<!\\)&", row)
            cells += [self.text(cell) for cell in row if cell.strip()]
        return "".join(f" ▦ {cell}" for cell in cells) + " ¶ "


# ---- the blueprints ----
MODIFIERS = r"(?:noncomputable |protected |private |@\[[^\]]*\]\s*)*"


def nodes(folder):
    """The docstring and `paper_env` of the `@[blueprint]` declarations in `folder`."""
    found = {}
    for file in sorted((LEAN / folder).rglob("*.lean")):
        s = file.read_text()
        tags = list(re.finditer(
            r"^@\[blueprint\b(.*?)\]\n" + MODIFIERS + r"[a-z]+ ([^\s:({\[]+)", s, re.M | re.S))
        if len(tags) != len(re.findall(r"^@\[.*\bblueprint\b", s, re.M)):
            raise ValueError(f"unexpected form of a `@[blueprint]` attribute in {file}")
        for m in tags:
            scopes = []
            for c in re.finditer(r"^(?:noncomputable )?(namespace|section|end)\b *(\S*)",
                                 s[:m.start()], re.M):
                if c.group(1) == "end":
                    scopes.pop()
                else:
                    scopes.append(c.group(2) if c.group(1) == "namespace" else "")
            name = ".".join([x for x in scopes if x] + [m.group(2)])
            if not s[:m.start()].rstrip().endswith("-/"):
                raise ValueError(f"{name} has no docstring")
            doc = s[s.rindex("/--", 0, m.start()) + 3:s.rindex("-/", 0, m.start())]
            env = re.search(r'paper_env (\w+) "([^"]*)"', m.group(1))
            found[name] = doc, env and f"⟦{env.group(1)} {env.group(2)}⟧"
    return found


class Blueprint:
    def __init__(self, name, folder, numbers, excerpts):
        self.numbers, self.nodes = numbers, nodes(folder)
        self.wrong_links = []
        placed = set()

        def place(m):
            decl = m.group(1)
            if decl not in self.nodes:
                raise ValueError(f"no `@[blueprint]` declaration {decl} found in {folder}/")
            placed.add(decl)
            return "" if decl in excerpts else "\n\n" + self.node(decl) + "\n\n"

        index = (LEAN / f"Blueprint/{folder}/Index.lean").read_text()
        chapters = ""
        index = index[index.index("#doc"):]
        extra = re.sub(r"^\{(include 0 \w+|blueprint_\w+)\}$|^#doc .*", "", index,
                       flags=re.M).strip()
        if extra:
            raise ValueError(f"unexpected text in Blueprint/{folder}/Index.lean: {extra}")
        for include in re.findall(r"^\{include 0 (\w+)\}", index, re.M):
            s = (LEAN / f"Blueprint/{folder}/Chapters/{include}.lean").read_text()
            s = s[s.index("#doc"):]
            s = re.sub(r'#doc \(Manual\) "(.*)" =>', r"# \1", s, count=1)
            chapters += re.sub(r"%%%.*?%%%", "", s, flags=re.S) + "\n\n"
        chapters = re.sub(r"\{blueprint_decl (\S+?)\}", place, chapters)
        self.body = words(self.text(chapters))
        # Nodes sharing a label with a placed one, and those not reached by the build.
        self.excerpts = {decl: words(self.text(self.node(decl)))
                         for decl in self.nodes if decl in excerpts or decl not in placed}
        self.title = re.search(r'#doc \(Manual\) "(.*)" =>', index).group(1).split()

        home = (LEAN / "Blueprint/Home.lean").read_text()
        i = home.index("*[", home.index("#doc"))
        entries = [e for e in re.split(r"^\[Blueprint\][^\[]*\[Dependency graph\][^\[]*"
                                       r"\[Summary\]\([^)]*\)$", home[i:], flags=re.M) if e.strip()]
        links = [re.match(r"\s*\*\[(.*)\]\((\w+)/\)\*", e) for e in entries]
        if {l and l.group(2) for l in links} != set(PAPERS) or len(links) != len(PAPERS):
            raise ValueError("unexpected text on the home page")
        for entry, link in zip(entries, links):
            if link.group(2) == name:
                self.home = words(link.group(1) + self.text(entry[link.end():]))

    def node(self, decl):
        doc, env = self.nodes[decl]
        return f"{env or ''} {doc.strip()}" + ("\n\n¶" if env else "")

    TOKEN = re.compile(
        r"\$\$`([^`]*)`|\$`([^`]*)`|\{(\w+)\s+([^}]*)\}\[((?:[^\[\]\\`]|\\.|`[^`]*`|\[[^\]]*\])*)\]"
        r"|\\(.)|([*_])|([^{}`\\])", re.S)

    def text(self, s):
        table, lines = False, []
        for line in s.split("\n"):
            if line.startswith(":::"):
                if table:
                    lines.append("¶")
                table = line.startswith(":::table")
                continue
            if re.match(r"!\[[^\]]*\]\([^)]*\)$", line):
                continue
            line = re.sub(r"^#+ (.*)", r"§ \1 ¶", line)
            if table:
                line = "" if re.fullmatch(r"\*\s*", line) else re.sub(r"^  \*\s+", "▦ ", line)
                line = "" if line == "▦ " else line
            else:
                line = re.sub(r"^\* ", "¶ • ", line)
            lines.append(line)
        s = "\n".join(lines)
        # Statements which are not nodes, and items.
        s = re.sub(r"^\*(Theorem|Proposition|Lemma|Corollary|Remark|Definition) ([\w.]+)"
                   r"(?: \((.*?)\))?\.\*", self.heading, s, flags=re.M | re.S)
        out, i = [], 0
        while i < len(s):
            m = self.TOKEN.match(s, i)
            if not m:
                raise ValueError("cannot read Verso: " + s[i:i + 80])
            i = m.end()
            shown, inline, role, args, body, escaped, _, other = m.groups()
            if shown is not None:
                out.append(math(shown, display=True))
            elif inline is not None:
                out.append(math(inline))
            elif role in ("bpref", "ref"):
                body, label = self.text(body), args.strip().strip('"')
                number = self.numbers.get(label, body)
                if re.sub(r"[{}$ ]", "", number) != re.sub(r"[{}$ ]", "", body):
                    self.wrong_links.append(f"[{body}] links to {label}, which is {number}")
                out.append(body)
            elif role == "citep":
                out.append("[" + ", ".join(args.split() + [self.text(body)] * bool(body)) + "]")
            elif role:
                raise ValueError(f"unexpected role {role}")
            elif escaped or other:
                out.append(escaped or other)
        return "".join(out)

    @staticmethod
    def heading(m):
        return f"⟦{m.group(1).lower()} {m.group(2)}⟧" + (f" {m.group(3)}." if m.group(3) else "")


# ---- the comparison ----
def layout(ws):
    """Drops the paragraph marks, which only help to find the items."""
    return [w for w in ws if w != "¶"]


def contains(ws, part):
    return any(ws[i:i + len(part)] == part for i in range(len(ws) - len(part) + 1))


def differences(where, paper, blueprint):
    paper, blueprint = layout(paper), layout(blueprint)
    if paper == blueprint:
        return 0
    count = 0
    for op, i, j, k, l in difflib.SequenceMatcher(None, paper, blueprint, False).get_opcodes():
        if op != "equal":
            count += 1
            print(f"{where}: after “{' '.join(paper[max(0, i - 8):i])}”\n"
                  f"  paper:     {' '.join(paper[i:j]) or '(nothing)'}\n"
                  f"  blueprint: {' '.join(blueprint[k:l]) or '(nothing)'}")
    return count


def check(name, verbose):
    config = PAPERS[name]
    tex = LEAN.parent / config["tex"]
    if not tex.is_file():
        raise CannotRun(f"{tex} not found; it is in a private submodule")
    paper = Paper(tex, config["cites"])
    blueprint = Blueprint(name, config["dir"], paper.numbers, config["excerpts"])
    count = differences(f"{name}, home page", paper.home, blueprint.home)
    count += differences(name, paper.body, blueprint.body)
    if paper.home[:len(blueprint.title)] != blueprint.title:
        count += 1
        print(f"{name}: the title of the blueprint is not that of the paper")
    body = layout(paper.body)
    for decl, doc in blueprint.excerpts.items():
        if not contains(body, layout(doc)):
            count += 1
            print(f"{name}: the docstring of {decl} is not a passage of the paper")
    for link in blueprint.wrong_links:
        count += 1
        print(f"{name}: {link}")
    if verbose:
        print(f"{name}: compared {len(body)} words of the paper with "
              f"{len(layout(blueprint.body))} of the blueprint, and {len(blueprint.excerpts)} "
              f"excerpts: {', '.join(sorted(blueprint.excerpts))}")
    print(f"{name}: " + (f"{count} differences" if count else "verbatim"))
    return count


def main():
    args = sys.argv[1:]
    verbose = "-v" in args
    names = [a for a in args if a != "-v"] or list(PAPERS)
    if not set(names) <= set(PAPERS):
        print(__doc__)
        return 2
    try:
        return int(sum([check(name, verbose) for name in names]) > 0)
    except (CannotRun, OSError, ValueError) as e:
        print("The check could not run:", e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
