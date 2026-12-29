#!/bin/sh
# Prints the axioms of the main theorems. Fails unless each of the five theorems
# depends on no axioms except propext, Classical.choice and Quot.sound. Run after `lake build`.
cd "$(dirname "$0")" || exit 1
out=$(lake env lean Gue.lean 2>&1) || { echo "$out"; exit 1; }
lines=$(echo "$out" | grep "depends on axioms\|does not depend")
echo "$lines"
all=$(echo "$lines" | grep -c .)
bad=$(echo "$lines" | sed 's/.*depends on axioms: //; s/[][]//g; s/propext//; s/Classical.choice//; s/Quot.sound//; s/[, ]//g; s/.*doesnotdependonanyaxioms//' | grep -c .)
if [ "$all" = 5 ] && [ "$bad" = 0 ] && ! echo "$out" | grep -q "sorry"; then echo "OK: standard axioms only"; else echo "FAILED"; exit 1; fi
