# Change log

Corrections and additions get a new version. Earlier versions stay available under their tags.

## v1.1, 29 December 2026
The lower bound (Section 5) is now also proved in Lean 4, and with it the exact minimum in Theorem 1.1 and the maximum of 35 items on the 6 × 8 floor for k = 2.
- New Lean files `lean/LB.lean` and `lean/LB/`. The build files, the axiom check, the build record and GitHub's own check now cover them.
- The paper and the README say what is in Lean and what is not: abstract, beginning of Section 5, Section 8.1, acknowledgements, list of files.
- Corrected: some sentences left out conditions that the theorems have. The abstract and the README now name the conditions of Corollary 1.3 (k ≥ 2, both sides at least 2k + 2) for the smallest floor.
  Abstract, Section 1.2 and README now say that the result for k = 1 needs both sides at least 4 (Proposition 1.4). Section 7 now says that the remark on
  shorter sides that are multiples of 2k + 1 needs both sides at least 2k + 2. Remark 3.2 now says that the item is fetched along a shortest path.
  Smaller places of this kind in Sections 1.2, 1.3, 7 and 8 and in the README are clearer.
- "What the author has checked" is a new text.
- One comment in `lean/Gue.lean` now points to the new files. Its proofs are unchanged.

The theorems, the hand proofs and the programs are unchanged.

## v1.0, 29 December 2026
First version: the paper, the Lean proof and the test programs.
