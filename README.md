# Storage layouts that beat Fill-and-Rotate

Preprint, version 1, 29 December 2026. Not peer reviewed.

Piyush Kumar, independent.

## The question
A rectangular floor is divided into square cells. Some cells are aisle, and every other cell holds one item. The aisle is connected and reaches
the edge of the floor (the door). A layout is **k-deep** if every item can be fetched by moving at most k − 1 other items. How many items fit?

Kevin R. Gue gave a simple algorithm for this, Fill-and-Rotate, in
"Very high density storage systems" (IIE Transactions 38 (2006), 79–90, [doi 10.1080/07408170500247352](https://doi.org/10.1080/07408170500247352)),
and left open whether it is optimal.

## The answer
**Fill-and-Rotate, as described in the author's manuscript of 14 March 2005, is not optimal for any k ≥ 2.**

```
k = 2, floor 6 × 8 (# item, . aisle)

Fill-and-Rotate: 34 items      new: 35 items, the maximum
# # . # # #                    # # # # # #
# # . # # #                    # . . . . #
# # . . . .                    # # . # # #
# # . # # #                    # # . # # #
# # . # # #                    # # . # # #
. . . . . .                    # # . . . .
# # # # # #                    # # . # # #
# # # # # #                    # # . # # #
```

- On a floor with sides 2k + 2 and H, where 2k + 2 ≤ H ≤ 4k + 2, the least number of aisle cells is **H + ⌈H/2⌉ + 1**.
- Fill-and-Rotate uses 2H − k aisle cells there if H ≤ 3k + 1, and H + 2k + 2 if H ≥ 3k + 2, whichever side is at the bottom.
  So it is not optimal for every H from 2k + 4 to 4k. For H = 3k + 2 it gives away exactly ⌊k/2⌋ places.
- The smallest floor on which it fails (k ≥ 2) has 6 × 8 cells.
- For k = 1 the better of its two orientations is always optimal, **if** a formula of Goto and Kobayashi
  ([arXiv 2109.14108](https://arxiv.org/abs/2109.14108), preprint) is correct.
- For other floors and k ≥ 2 the maximum is open. The paper has exact values for 141 floors and a conjecture.

This concerns single storage places. The density of Fill-and-Rotate still tends to the best possible one on large floors, as Gue proved.

**The version of the algorithm.** We worked from the manuscript of 14 March 2005 on Gue's web page. We have not seen the journal version. If the algorithm
was changed before printing, the statements about it have to be compared with the printed text again.

## What is proved where
| Part | By hand, in the paper | In Lean 4 |
|---|---|---|
| The new layouts (Proposition 3.1) | yes | yes, `layout_exists` |
| Aisle cells of Fill-and-Rotate on these floors (Theorem 1.2) | yes | yes, `far_side`, `far_side'` |
| Fill-and-Rotate is beaten for every k ≥ 2 and 2k + 4 ≤ H ≤ 4k | yes | yes, `beaten` |
| The new layouts are the best possible (lower bound, Section 5) | yes | **no** |
| The case k = 1 (Section 6) | yes, given the formula of Goto and Kobayashi | **no** |

In Lean the algorithm is a function that counts its aisle cells step by step. That this function agrees with Gue's text has to be checked by reading.
There is no `sorry` and no `native_decide`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

```lean
theorem beaten (k H : ℕ) (hk : 2 ≤ k) (h1 : 2 * k + 4 ≤ H) (h2 : H ≤ 4 * k) :
    ∃ S, Layout k H (2 * k + 2) S ∧ S.card < fillAndRotate k (2 * k + 2) H ∧
      S.card < fillAndRotate k H (2 * k + 2)
```

## Files
- `paper/`: the paper as PDF, and its LaTeX source with the figure in it (run `pdflatex` twice).
- `lean/`: the Lean proof, one file, with pinned versions. `build-record.txt` is the output of a build in a fresh copy.
- `checks/`: programs that test the statements independently. The proofs do not use them. Times are from one ordinary four-core machine.

| Program | What it does | Time |
|---|---|---|
| `cover.cpp` | lists all connected sets of a given size on a floor and counts those that cover it. `./cover 8 6 12 2` finds none among 2,584,922, `./cover 8 6 13 2` finds 40 | under 1 s |
| `ex68.py` | the 6 × 8 floor with a constraint solver: `ex68.py 13` finds a layout, `ex68.py 12` shows that there is none (needs `ortools`) | about 1 min |
| `ineq.py` | tests Lemma 5.2, the key inequality of the lower bound, on 779,408 sets | 15 s |
| `far.py`, `table1.py` | Fill-and-Rotate itself; Gue's Table 1 again; k = 1 against the formula of Goto and Kobayashi up to 120 × 120 | 1 min |
| `family.py` | the new layouts and the counts of Theorem 1.2 for k ≤ 40 | 1 min |
| `dp.cpp` | exact minimum on small floors: `./dp k W Hmax`. Output for the 141 floors of Table 1 is in `dp-output.txt` | up to 10 min per run |

- `.github/workflows/lean.yml`: on every push GitHub builds the Lean proof from the pinned versions and runs `lean/check-axioms.sh`, which fails if a main
  theorem depends on anything but the three standard axioms.

## Building the Lean proof
Requires the toolchain in `lean/lean-toolchain` (Lean 4.38.0-rc2) and Mathlib as pinned in `lean/lake-manifest.json`.

```
cd lean
lake exe cache get   # download Mathlib's build cache
lake build
sh check-axioms.sh   # prints the axioms of the main theorems and checks them
```

## Credits
- K. R. Gue: the model, the algorithm and the question.
- M. Goto and K. M. Kobayashi: the formula used for k = 1. T. Fujie: the exact values for k = 1 that Gue compared with.
- OpenAI GPT-6.3 Astra: the proof of the lower bound (Section 5), and critical reading.
- Anthropic Claude: the new layouts, the other proofs, the Lean proof and the programs.

Full references are in the paper.

## Search for earlier results
Made on 29 December 2026: arXiv through alphaXiv, OpenAlex (including the titles of the papers listed there as citing Gue's), GitHub, Zenodo, the repository
Hexagon and the web. We found no earlier answer to Gue's question for k ≥ 2 and no earlier formula for these floors. Not reached: the journal version of
Gue's paper, MathSciNet, zbMATH. This is a report on a search and not a claim of priority.

## Use of AI tools
I initiated, directed and supervised this research project, establishing its scientific objectives, methodological framework and standards of mathematical verification. I approved the selection of the research problem, oversaw the development of the investigation, and determined the criteria for publication. I established a systematic verification protocol requiring formal proof in Lean where feasible, critical examination by a second AI system, and assessment of existing mathematical literature before advancing claims of novelty.

The mathematical investigation was conducted through an AI-assisted research and formal verification framework under my direction. Claude (Anthropic) selected the problem, identified improved storage layouts, established their superiority over Gue's method, and generated the Lean formalisation, computational programs and manuscript drafts, including the initial draft of this disclosure. GPT-6.3 Astra (OpenAI) served as a critical mathematical referee and contributed the optimality proof for the class of floor dimensions considered, which was subsequently checked line by line using Claude.

I retain responsibility for the intellectual direction of the project, its methodological decisions, verification standards, presentation of the mathematical findings and the decision to make this research publicly available.

## What the author has checked
I have read the complete manuscript and undertaken a detailed review of its mathematical framework, principal arguments and conclusions. With the assistance of Claude, I worked through Sections 2–5, including the mathematical model, the construction of improved layouts, the comparative analysis of Gue's method and the arguments establishing optimality through the lower bound.

The Lean formalisation and computational programs were executed by the AI systems under my direction, rather than by me personally. For the detailed mathematical verification, I rely on the formal proofs where available, computational checks and the critical review conducted by a second AI system. The case (k=1) relies on the published preprint of Goto and Kobayashi, whose proof I have not independently verified.

I retain responsibility for the research direction, methodological decisions, standards of verification, interpretation of the mathematical findings and the decision to make this work publicly available.

## Licence
- **Lean files and programs** (`lean/`, `checks/`, `.github/`): Apache License 2.0, see `LICENSE`.
- **The paper** (`paper/`, PDF and LaTeX source): © 2026 Piyush Kumar, all rights reserved. It is not covered by `LICENSE`; see `paper/COPYRIGHT.txt`.
