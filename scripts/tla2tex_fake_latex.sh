#!/bin/sh
# Stand-in for `latex` when testing TLATeX (no TeX installation needed).
#
# TLATeX runs `<latexCommand> <file>.tex` and then reads `<file>.log`, where
# tlatex.sty's \al{line}{item}{text} macro writes `\%{line}{item}{<width>pt}`
# and every tlatex environment writes `\%{<linewidth>pt}`.  This script
# writes such a log with deterministic made-up widths, so the Java jar and
# the Rust port read identical input and their outputs can be compared byte
# for byte (scripts/compare_tla2tex.py, crates/tla2tex/tests).
for last in "$@"; do :; done
case "$last" in
  *.tex) base=${last%.tex} ;;
  *) exit 0 ;;
esac
[ -f "$last" ] || exit 0
awk '
function fmt(v,   s) {
  s = sprintf("%.5f", v)
  sub(/0+$/, "", s)
  if (s ~ /\.$/) s = s "0"
  return s
}
BEGIN { print "This is a fake TeX log written by tla2tex_fake_latex.sh"; envs = 0 }
{
  s = $0
  while (match(s, /\\al[{][0-9]+[}][{][0-9]+[}]/)) {
    m = substr(s, RSTART + 4, RLENGTH - 5)
    s = substr(s, RSTART + RLENGTH)
    split(m, a, /[}][{]/)
    line = a[1] + 0; item = a[2] + 0
    dist = item * 17.5 + ((line * 7919 + item * 104729) % 1000) / 100.0
    printf "\\%%{%d}{%d}{%spt}\n", line, item, fmt(dist)
  }
  t = $0
  while ((i = index(t, "\\begin{tlatex}")) > 0) { envs++; t = substr(t, i + 14) }
}
END { for (k = 0; k < envs; k++) printf "\\%%{%spt}\n", fmt(300.0 + 12.25 * k) }
' "$last" > "$base.log"
