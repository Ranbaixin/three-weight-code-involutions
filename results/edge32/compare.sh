#!/usr/bin/env bash
# Run only in the separately assembled directory, with a preinstalled toolchain and dependencies.
set -euo pipefail
umask 077
if [[ $# != 3 || ( $1 != core && $1 != full ) ]]; then
  printf '%s\n' 'Usage: bash compare.sh {core|full} NEW_OUTPUT_DIRECTORY PREBUILT_PACKAGES_DIRECTORY' >&2
  exit 2
fi
mode=$1
out=$(realpath -m -- "$2")
packages=$(realpath -e -- "$3")
cd -- "$(dirname -- "$0")"
src=$PWD
if [[ ! -f Edge32.lean || ! -f lean-toolchain || ! -f lake-manifest.json ]]; then
  printf '%s\n' 'First assemble an independent working tree.' >&2
  exit 2
fi
sha256sum --check --strict --quiet SHA256SUMS
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
toolchain=$(lean --print-prefix)
export PATH="$toolchain/bin:$PATH"
for tool in lean leanchecker; do command -v "$tool" >/dev/null; done
if [[ $mode == full ]]; then
  for tool in leanexport lake con-ron nanoda_bin; do command -v "$tool" >/dev/null; done
fi
python3 -IB controls.py stage "$out"
lean --version >"$out/logs/lean-version.txt"
grep -F 'version 4.35.0,' "$out/logs/lean-version.txt"
grep -Fq 'commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$out/logs/lean-version.txt"
deps=
while IFS= read -r dependency; do
  path="$packages/$dependency/.lake/build/lib/lean"
  if [[ ! -d $path ]]; then
    # Cli supplies command-line tooling. These import closures do not require it.
    if [[ $dependency == Cli ]]; then continue; fi
    printf 'Missing built dependency %s\n' "$dependency" >&2
    exit 1
  fi
  deps="$deps:$path"
done <"$out/dependencies.txt"
(
  export LEAN_PATH="$out/proof$deps"
  while IFS= read -r module; do
    printf 'Checking %s\n' "$module"
    lean -j1 -DwarningAsError=true -o "$out/proof/$module.olean" "$module.lean" </dev/null >"$out/logs/$module.compile" 2>&1
  done <"$out/modules.txt"
  mapfile -t mods <"$out/modules.txt"
  leanchecker --verbose "${mods[@]}" </dev/null >"$out/logs/kernel.log" 2>&1
  cd -- "$out"
  lean -j1 -DwarningAsError=true Audit.lean >"$out/logs/axioms.txt" 2>&1
  code=0
  lean -j1 Wrong.lean >"$out/logs/wrong.txt" 2>&1 || code=$?
  printf '%d\n' "$code" >"$out/logs/wrong.exit"
  test "$code" -eq 1
)
while IFS= read -r kind; do
  (
    cd -- "$out/$kind"
    export LEAN_PATH="$PWD$deps"
    lean -j1 -o Challenge.olean Challenge.lean </dev/null >"$out/logs/$kind.compile" 2>&1
  )
done <"$out/cases.txt"
python3 -IB controls.py core "$out"
sha256sum --check --strict --quiet SHA256SUMS
if [[ $mode == core ]]; then
  printf '%s\n' 'Core checks complete. Export comparison was not requested.'
  exit 0
fi
mapfile -t targets <"$out/targets.txt"
roots=(Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" propext Classical.choice Quot.sound
       Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
       Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
       optParam autoParam semiOutParam outParam)
while IFS= read -r kind; do
  (
    cd -- "$out/$kind"
    export LEAN_PATH="$PWD$deps"
    leanexport Challenge -- "${roots[@]}" </dev/null >challenge.ndjson 2>"$out/logs/$kind.export"
  )
done <"$out/cases.txt"
(
  cd -- "$out/proof"
  export LEAN_PATH="$PWD$deps"
  leanexport Solution -- "${roots[@]}" >solution.ndjson 2>"$out/logs/solution.export"
)
python3 -IB controls.py exports "$out"
(
  cd -- "$out/compare"
  unset LEAN_PATH LEAN_SRC_PATH
  while IFS= read -r kind; do
    code=0
    lake comparator --config=comparator.json \
      --challenge-from-export="$out/$kind/challenge.ndjson" \
      --solution-from-export="$out/proof/solution.ndjson" </dev/null >"$out/logs/$kind.comparison" 2>&1 || code=$?
    printf '%d\n' "$code" >"$out/logs/$kind.exit"
    if [[ $kind == reference ]]; then test "$code" -eq 0; else test "$code" -eq 1; fi
  done <"$out/cases.txt"
)
cd -- "$src"
sha256sum --check --strict --quiet SHA256SUMS
python3 -IB controls.py results "$out"
