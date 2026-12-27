#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:?choose a fresh output directory}
out=$(realpath -m -- "$out")
case "$out" in
  "$PWD"|"$PWD"/*) echo "Use a fresh directory outside this package." >&2; exit 2;;
esac
sha256sum --quiet --strict -c SHA256SUMS
mkdir -- "$out"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for d in all32 short31 layers32 geometry32 missed32 rebuild32 rank32; do
  printf 'Checking %s\n' "$d"
  case "$d" in
    all32) python3 -IB "$d/complements.py";;
    short31) python3 -IB "$d/crosscheck.py";;
    rebuild32) python3 -IB "$d/incidence.py";;
    rank32) python3 -IB "$d/masks.py";;
    *)
      src=crosscheck
      if [ "$d" = missed32 ]; then src=quotient; fi
      c++ -std=c++20 -O2 -Wall -Wextra -Werror "$d/$src.cpp" -o "$tmp/$d"
      "$tmp/$d";;
  esac > "$out/$d.txt"
  test -s "$out/$d.txt"
  sha256sum "$out/$d.txt"
done
python3 -IB verify.py "$out"
base=$PWD
(cd "$out"; sha256sum --strict -c "$base/OUTPUTS.sha256")
