# Change log

Corrections and additions get a new version. Earlier versions stay available under their tags.

## v1.3, 31 December 2026
The conjectured lower bound (Conjecture 7.1) is now proved for wider floors.
- Theorem 1.6 is new: for k ≥ 2 the bound (mn + k·min(m, n)) / (2k + 1) holds if both sides are at least 2k + 2 and the shorter side is at most 4k + 2 + ⌊k/2⌋. Before, only up to 4k + 2.
  The proof is in the new Appendix A, with Figure 3. The numbers of all earlier sections, theorems and remarks are unchanged.
- New Lean files `lean/WF.lean` and `lean/WF/` for this theorem. The files in `lean/Gue.lean`, `lean/LB/` and `lean/AL/` are unchanged.
- New programs `wide_covers.cpp`, `wide_two_arches.py`, `wide_two_strands.py`, `wide_arith.cpp`, and their input `wide-covers.txt.gz`.
- Abstract, Sections 1.2, 1.3, 1.4, 7.1, 7.4, 8 and acknowledgements say what is new and what is still open. Remark 7.5 has two more explaining sentences. No earlier theorem or proof is changed.

## v1.2, 30 December 2026
The results now cover floors of any length and somewhat wider floors.
- Theorem 1.1: the exact minimum ⌈(3k + 2)H / (2k + 1)⌉ on floors with sides 2k + 2 and H for all H ≥ 2k + 2. Before, only H ≤ 4k + 2.
  Proposition 3.1 has layouts for all these floors. In Section 5 the proof of the lower bound is the same except for the last count in Case 1, which is new, and the last line of Case 2.
- Theorem 1.2: how many more aisle cells Fill-and-Rotate uses, for all H ≥ 2k + 2, with a new last part of the proof in Section 4. Before, only H ≤ 4k + 2.
- Theorem 1.5 and Section 7 are new: a lower bound for floors with a shorter side up to 4k + 2, which is the conjectured one there (Conjecture 7.1); the exact minimum 2n + 2k on floors with a side 4k + 2,
  where Fill-and-Rotate is optimal; and an example (Remark 7.5) that shows why the proof stops there.
- Lemma 4.2 is new: Fill-and-Rotate gives a k-deep layout. The directions of filling and rotating are now stated, and Remark 4.1 names both places where Appendix A of Gue's manuscript differs from its Section 2.1.
- Figure 2 is new. Section 7 of version 1.1, on what is not known, is now part of the new Section 7.
- Related work: Li and Toulouse 2010, Srinivasan and Narayanaswamy 2021 (both for k = 1) and Fathima and Jayalalitha 2026 are cited. Versions 1 and 1.1 left them out.
- New Lean files `lean/AL.lean` and `lean/AL/` for all of this. The proofs in `lean/Gue.lean` and `lean/LB/` are unchanged; some comments are new.
- New program `checks/larger.py`.
- "Use of AI tools" and "What the author has checked" are new texts, except for the paragraphs that did not need a change.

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
