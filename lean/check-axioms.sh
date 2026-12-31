#!/bin/sh
# Prints the axioms of the main theorems. Fails unless each of the twenty-two theorems (five in Gue.lean,
# four in LB/Main.lean, eleven in AL/, two in WF/Main.lean) depends on no axioms except propext, Classical.choice and Quot.sound.
# Run after `lake build`.
cd "$(dirname "$0")" || exit 1
check() { # file, number of theorems
  out=$(lake env lean "$1" 2>&1) || { echo "$out"; echo "FAILED"; exit 1; }
  lines=$(echo "$out" | grep "depends on axioms\|does not depend")
  echo "$lines"
  all=$(echo "$lines" | grep -c .)
  bad=$(echo "$lines" | sed 's/.*depends on axioms: //; s/[][]//g; s/propext//; s/Classical.choice//; s/Quot.sound//; s/[, ]//g; s/.*doesnotdependonanyaxioms//' | grep -c .)
  if [ "$all" != "$2" ] || [ "$bad" != 0 ] || echo "$out" | grep -q "sorry"; then echo "FAILED"; exit 1; fi
}
check Gue.lean 5
check LB/Main.lean 4
check AL/Main.lean 3
check AL/Thin.lean 3
check AL/Comb.lean 2
check AL/Far.lean 3
check WF/Main.lean 2
echo "OK: standard axioms only"
