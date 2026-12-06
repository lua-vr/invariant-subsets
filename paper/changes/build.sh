#!/bin/sh
# Builds paper-diff.pdf (latexdiff of paper-old.tex against ../paper.tex) and changes.pdf.
# Needs latexdiff, pdflatex and python3 on PATH, e.g. on Fedora:
#   sudo dnf install texlive-scheme-medium texlive-latexdiff
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

latexdiff --type=UNDERLINE --math-markup=whole paper-old.tex ../paper.tex > paper-diff.tex 2> "$tmp/latexdiff.err"

# The label numbers of both versions, for fixdiff.py.
pdflatex -interaction=nonstopmode -output-directory="$tmp" paper-old.tex > /dev/null 2>&1 || true
pdflatex -interaction=nonstopmode -output-directory="$tmp" ../paper.tex > /dev/null 2>&1 || true
python3 -I fixdiff.py paper-old.tex ../paper.tex "$tmp/paper-old.aux" "$tmp/paper.aux" paper-diff.tex

for f in paper-diff changes; do
  pdflatex -interaction=nonstopmode "$f.tex" > /dev/null 2>&1 || true
  pdflatex -interaction=nonstopmode "$f.tex" > /dev/null 2>&1 || true
  test -s "$f.pdf" || { echo "pdflatex failed for $f.tex; see $f.log" >&2; exit 1; }
done
echo "Wrote $(pwd)/paper-diff.pdf and $(pwd)/changes.pdf"
