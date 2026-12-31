# Storage layouts that beat Fill-and-Rotate

Preprint, version 1.3, 31 December 2026. Not peer reviewed.

Piyush Kumar, independent.

## The question
A rectangular floor is divided into square cells. Some cells are aisle, and every other cell holds one item. The aisle is connected and reaches
the edge of the floor (the door). A layout is **k-deep** if every item can be fetched by moving at most k − 1 other items. How many items fit?

Kevin R. Gue gave a simple algorithm for this, Fill-and-Rotate, in
"Very high density storage systems" (IIE Transactions 38 (2006), 79–90, [doi 10.1080/07408170500247352](https://doi.org/10.1080/07408170500247352)),
and left open whether it is optimal.

## The answer
**For every k ≥ 2 there are floors on which Fill-and-Rotate, as described in the author's manuscript of 14 March 2005, is not optimal.**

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

- On a floor with sides 2k + 2 and H ≥ 2k + 2 the least number of aisle cells is **⌈(3k + 2)H / (2k + 1)⌉**.
- Write H = q(2k + 1) + r with 1 ≤ r ≤ 2k + 1. Whichever side is at the bottom, Fill-and-Rotate uses ⌊(r − 1)/2⌋ aisle cells more than that if r ≤ k,
  and ⌊(2k + 1 − r)/2⌋ more if r ≥ k + 1. So for k ≥ 2 it is not optimal unless r is 1, 2, 2k or 2k + 1. It gives away up to ⌊k/2⌋ places.
- Among floors with both sides at least 2k + 2, k ≥ 2, the smallest one on which it fails has 6 × 8 cells.
- On a floor with sides 4k + 2 and n ≥ 2k + 2 the least number of aisle cells is **2n + 2k**, and Fill-and-Rotate with the side 4k + 2 at the bottom is optimal.
- Conjecture: on an m × n floor with m, n ≥ 2k + 2 at least (mn + k·min(m, n)) / (2k + 1) aisle cells are needed. The paper proves this if the shorter side is at most 4k + 2, and for k ≥ 2 if it is at most 4k + 2 + ⌊k/2⌋. For k ≥ 2 and wider floors it is open.
- For k = 1 and both sides at least 4 the better of the two orientations of Fill-and-Rotate is always optimal, **if** a formula of Goto and Kobayashi
  ([arXiv 2109.14108](https://arxiv.org/abs/2109.14108), preprint) is correct.
- For general floors and k ≥ 2 the maximum is open. The paper has exact values for 141 small floors.

This concerns single storage places. The density of Fill-and-Rotate still tends to the best possible one when both sides grow, as Gue proved.

**The version of the algorithm.** We worked from the manuscript of 14 March 2005 on Gue's web page. We have not seen the journal version. If the algorithm
was changed before printing, the statements about it have to be compared with the printed text again.

## What is proved where
| Part | By hand, in the paper | In Lean 4 |
|---|---|---|
| The least number of aisle cells is ⌈(3k + 2)H / (2k + 1)⌉ on floors with sides 2k + 2 and H ≥ 2k + 2 (Theorem 1.1) | yes | yes, `minimum_long` (layouts: `layout_exists_long`, lower bound: `lower_bound_long`) |
| The two formulas for how many more aisle cells Fill-and-Rotate uses there (Theorem 1.2), and that some layout is better than both of its results for 3 ≤ r ≤ 2k − 1 | yes | yes, `far_loss`, `beaten_long` |
| At most 35 items fit on the 6 × 8 floor for k = 2, and 35 do | yes | yes, `six_by_eight` |
| Lower bound (m + k)n / (2k + 1) for 2k + 2 ≤ m ≤ 3k + 2, n ≥ 2k + 2 (Theorem 1.5(a)) | yes | yes, `boundC`; exact if 2k + 1 divides n: `minimumC` |
| The minimum is 2n + 2k on floors with sides 4k + 2 and n ≥ 2k + 2 (Theorem 1.5(b)) | yes | yes, `minimumE` |
| The conjectured bound if the shorter side is at most 4k + 2 (Theorem 1.5(c)) | yes | yes, `conjecture71` |
| The conjectured bound for k ≥ 2 if both sides are at least 2k + 2 and the shorter side is at most 4k + 2 + ⌊k/2⌋ (Theorem 1.6) | yes, Appendix A | yes, `layout_wider` (both orientations), and `conjecture_wider` without the condition that the aisle reaches the edge |
| Fill-and-Rotate uses q(m + k) aisle cells if the side at the bottom is q(2k + 1), q ≥ 1, and the other side is m ≥ 2k + 2 | yes | yes, `far_comb` (for all m ≥ k + 1) |
| Fill-and-Rotate gives a k-deep layout if both sides are at least 2k + 2 (Lemma 4.2) | yes | **no** |
| "Moving at most k − 1 other items" means "distance at most k" (Lemma 2.1) | yes | **no** |
| Among floors with both sides at least 2k + 2, k ≥ 2, the smallest one on which Fill-and-Rotate fails has 6 × 8 cells (Corollary 1.3) | yes | **no** |
| The result for k = 1 and both sides at least 4 (Proposition 1.4) | yes, given the formula of Goto and Kobayashi | **no** |

In the Lean statements `Layout k H W S` says that S is a k-deep layout on the floor with H rows and W columns, and it states k-deep as a distance: every cell is at distance at most k from the aisle. Lemma 2.1 and the
exchange of rows and columns for layouts (except in `layout_wider`) are not in Lean. The algorithm is a function that counts its aisle cells step by step. That this function agrees with Gue's text has to be checked by reading,
and that the algorithm produces a k-deep layout is not proved in Lean. Section 8.1 of the paper lists what else is not in Lean.
There is no `sorry` and no `native_decide`. The theorems use only `propext`, `Classical.choice` and `Quot.sound`.

```lean
theorem minimum_long {k H : ℕ} (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) :
    IsLeast {n | ∃ S, Layout k H (2 * k + 2) S ∧ S.card = n}
      (((3 * k + 2) * H + 2 * k) / (2 * k + 1))        -- this is ⌈(3k+2)H/(2k+1)⌉

theorem minimumE {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    IsLeast {c | ∃ S, Layout k (4 * k + 2) n S ∧ S.card = c} (2 * n + 2 * k)

theorem conjecture71 {k m n : ℕ} (h1 : 2 * k + 2 ≤ m) (h2 : m ≤ 4 * k + 2) (h3 : m ≤ n)
    {S : Finset Cell} (h : Cov k n m S) : m * n + k * m ≤ (2 * k + 1) * S.card

theorem layout_wider {k H W : ℕ} (hH : 2 * k + 2 ≤ H) (hW : 2 * k + 2 ≤ W) (h : min H W ≤ 4 * k + 2 + k / 2)
    {S : Finset Gue.Cell} (hS : Gue.Layout k H W S) : H * W + k * min H W ≤ (2 * k + 1) * S.card
```
`Cov` is `Layout` without the condition that the aisle reaches the edge. In Lean `k / 2` is rounded down.

## Files
- `paper/`: the paper as PDF, and its LaTeX source with the figure in it (run `pdflatex` twice).
- `lean/`: the Lean proofs, with pinned versions. `Gue.lean`: the definitions, the new layouts and Fill-and-Rotate. `LB/`: the lower bound
  3H/2 + 1 of versions 1 and 1.1 and most of the lemmas for Section 5. `AL/`: floors of any length and wider floors; `AL/Main.lean`: Theorem 1.1, `AL/Thin.lean` and `AL/Comb.lean`:
  Section 7, `AL/Far.lean`: Fill-and-Rotate. `WF/`: Theorem 1.6 and Appendix A, with the theorem at the end of `WF/Main.lean`; there cells are pairs of integers (column, row). `build-record.txt` is the output of a build in a fresh copy.
- `checks/`: programs that test the statements independently. The proofs do not use them. Times are from one ordinary four-core machine.

| Program | What it does | Time |
|---|---|---|
| `cover.cpp` | lists all connected sets of a given size on a floor with at most 64 cells and counts those that cover it. `./cover 8 6 12 2` finds none among 2,584,922, `./cover 8 6 13 2` finds 40 | under 1 s |
| `ex68.py` | the 6 × 8 floor for k = 2 with a constraint solver: `ex68.py 13` finds a layout, `ex68.py 12` shows that there is none (needs `ortools`) | about 1 min |
| `ineq.py` | tests Lemma 5.2, the key inequality of the lower bound, on 779,408 sets | 15 s |
| `far.py`, `table1.py` | Fill-and-Rotate itself; the 22 floors with m ≥ 4 of Gue's Table 1 in both orientations; for k = 1 and 4 ≤ m ≤ n ≤ 120 the better orientation against the formula of Goto and Kobayashi | 1 min |
| `family.py` | the new layouts and the aisle cells of Fill-and-Rotate for k ≤ 40 and 2k + 2 ≤ H ≤ 4k + 2 | 1 min |
| `larger.py` | the same for longer floors and k ≤ 12, the layouts of Theorem 1.5, the example of Remark 7.5, and Theorem 1.5 against `dp-output.txt` | under 1 min |
| `dp.cpp` | exact minimum on small floors: `./dp k W Hmax`. Output for the 141 floors of Table 1 is in `dp-output.txt` | up to 10 min per run |
| `wide_covers.cpp` | made the covers in `wide-covers.txt.gz` (all different): random covers with at most two crossings between neighbouring rows | as long as one likes |
| `wide_two_arches.py`, `wide_two_strands.py` | test the estimates of Appendix A on the 2881 covers in `wide-covers.txt.gz` with random trees and witnesses. `python3 wide_two_arches.py 1 100000 wide-covers.txt.gz` (we ran seeds 1 to 4: 317 529 cases with two arches) and `python3 wide_two_strands.py 5 150000 wide-covers.txt.gz` (31 138 cases of Section A.4); no estimate failed | about 1 min each |
| `wide_arith.cpp` | tests the arithmetic of Section A.7 with integers: `./wide_arith 2 18` | under 1 s |

- `.github/workflows/lean.yml`: on every push GitHub builds the Lean proofs from the pinned versions and runs `lean/check-axioms.sh`, which fails if a main
  theorem depends on anything but the three standard axioms.

## Building the Lean proofs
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
- OpenAI GPT-6.3 Astra: the proof of the lower bound (Section 5) except for the count at the end of Case 1, which is new in version 1.2; the example in Remark 7.5; a part of the proof of Theorem 1.6 (the paper says which lemmas); critical reading.
- Anthropic Claude: the new layouts, the other proofs, among them those of Section 7 and the other part of the proof of Theorem 1.6, the Lean proofs and the programs.

Full references are in the paper.

## Search for earlier results
Made on 29, 30 and 31 December 2026: arXiv through alphaXiv, OpenAlex (including the titles of the papers listed there as citing Gue's), GitHub, Zenodo, the repository
Hexagon and the web. Apart from versions 1, 1.1 and 1.2 we found no earlier answer to Gue's question for k ≥ 2, no earlier formula for these floors, and no earlier proof of Theorem 1.6. Not reached: the journal version of
Gue's paper, MathSciNet, zbMATH. This is a report on a search and not a claim of priority.

## Use of AI tools
I initiated, directed and supervised this research project, establishing its scientific objectives, methodological framework, scope of investigation and standards of mathematical verification. My contribution encompasses the intellectual direction of the research programme, approval of the problem selection, determination of research priorities, supervision of successive mathematical developments, establishment of verification requirements, and decisions concerning the interpretation, presentation and publication of the results.

Throughout the investigation, I maintained a structured research methodology integrating AI-assisted mathematical discovery, adversarial mathematical review, computational cross-verification, formal proof in Lean 4 and examination of the existing literature. I established these requirements to ensure that the mathematical conclusions were supported by rigorous proofs and independent verification mechanisms wherever feasible, rather than relying solely on the outputs of an individual AI system.

The mathematical investigation was conducted under my direction using Claude (Anthropic) and GPT-6.3 Astra (OpenAI) in complementary research and verification roles. Claude selected the problem from the research opportunities considered, identified improved storage layouts, established their superiority over Gue's method, developed the results for wider floors in Section 7, and produced the Lean formalisation, computational programs and manuscript drafts, including drafts of these disclosures.

GPT-6.3 Astra served as a critical mathematical referee and contributed the original lower-bound proof establishing optimality for floors with a side of 2k + 2, together with the counterexample presented in Remark 7.5. Claude subsequently developed the revised counting arguments extending the optimality result to floors of arbitrary admissible length.

The further mathematical extension established in Theorem 1.6 and Appendix A was developed through the complementary contributions of both systems within the research framework established under my direction. Astra contributed the principal counting tools, the analysis of the two-strand configuration and the decomposition of the two-arch configuration. Claude resolved the remaining cases and completed the formal proof of the theorem in Lean 4, as detailed in the acknowledgements. These mathematical contributions underwent successive rounds of critical examination, correction and verification.

My authorship reflects my role as the human initiator and director of the research programme and my responsibility for its scientific objectives, methodological decisions, verification standards and scholarly presentation. It does not constitute a claim that I independently discovered every mathematical result, constructed every proof or implemented the formal verification and computational programs.

As the sole named human author, I accept responsibility for the integrity of the research, the accuracy of its disclosures, the mathematical claims advanced in the manuscript, and the identification and correction of any errors subsequently brought to my attention.

## What the author has checked
I have read the complete manuscript of version 1.3 and undertaken a structured study of its mathematical framework, principal arguments, successive theoretical developments, verification methodology and conclusions.

My examination of the research has progressed alongside the development of the manuscript, through successive AI-assisted mathematical review sessions designed to examine the reasoning underlying the principal results, identify the assumptions on which they depend, and distinguish established mathematical conclusions from conjectures and unresolved questions.

For version 1.1, on 29 December 2026, I undertook structured AI-assisted question-and-answer exercises covering Lemma 2.1 and the successive stages of the lower-bound proof in Section 5, including Lemma 5.2 and both cases. This examination also covered the improved storage layouts and comparative aisle counts for the 8 × 12 floor, the general counting arguments in Sections 3 and 4, and the principal results of Sections 6 and 7 as they then stood. Claude supplied the questions, definitions, intermediate statements and hints, and assessed the responses given by me. I have not independently reproduced every case in Section 6.

On 30 December 2026, I extended this examination to the mathematical developments introduced in version 1.2. The review covered the constructions for longer floors, the validity of Fill-and-Rotate established in Lemma 4.2, the strengthened counting arguments in Section 5, the principal stages of the proofs for wider floors in Section 7, and the mathematical implications and limitations of Remark 7.5.

On 31 December 2026, I continued this examination with a further structured AI-assisted review devoted to Theorem 1.6 and Appendix A. This review addressed five principal stages of the proof: the reduction to a smallest counterexample with at most two crossings, the principal counting tools, the analysis of the two-strand configuration, and the treatment of two arches separated by either a long or a short gap.

Claude provided the mathematical outlines, formulated targeted questions for each stage and assessed the responses given by me. This process examined the logical architecture of the extended proof, the relationships between its principal lemmas, the mechanisms by which hypothetical counterexamples are excluded, and the mathematical limitations governing the range of Theorem 1.6.

The review did not encompass the complete proofs of Lemmas A.1 and A.9 or every subcase of the short-gap argument. These sessions constituted a structured AI-assisted examination of the mathematical reasoning.

The Lean formalisation and computational programs were developed and executed by the AI systems under my direction. The principal mathematical results, including Theorem 1.6, are supported by the formal verification described in Section 8.1. For arguments outside the scope of that formalisation, I rely on the written mathematical proofs, computational cross-checks and successive rounds of critical AI-assisted review. Proposition 1.4 additionally relies on the preprint of Goto and Kobayashi, whose proof I have not independently verified.

My responsibility as author extends beyond the coordination of mathematical work. It encompasses the intellectual direction of the research programme, the establishment and oversight of its verification methodology, the evaluation and presentation of its findings, transparency concerning the origins and limitations of its mathematical contributions, and accountability for the published scientific record.

## Licence
- **Lean files and programs** (`lean/`, `checks/`, `.github/`): Apache License 2.0, see `LICENSE`.
- **The paper** (`paper/`, PDF and LaTeX source): © 2026 Piyush Kumar, all rights reserved. It is not covered by `LICENSE`; see `paper/COPYRIGHT.txt`.
