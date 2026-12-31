import WF.Join
import AL.Thin

/-! Theorem 1.6 of the paper: the conjectured bound for every floor whose shorter side is at least `2k+2` and at most `4k+2+k/2`.
The proof follows Appendix A of the paper in outline. The labels (F1) to (F13) in these files are those of the paper. -/

namespace WF
open Finset Relation
open scoped Classical

/-! ### The case of a shorter side up to `4k+2`, proved earlier -/

lemma to_old {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) :
    LB.Cov k n m (S.image (fun p => (p.2.toNat, p.1.toNat))) ∧ (S.image (fun p => (p.2.toNat, p.1.toNat))).card = S.card := by
  have hb : ∀ p ∈ S, (1 ≤ p.1 ∧ p.1 ≤ m) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := fun p hp => mem_rect.1 (h.sub hp)
  refine ⟨⟨?_, ?_, ?_⟩, card_image_of_injOn ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have := hb p hp
    rw [LB.mem_board]; simp only; omega
  · intro p hp q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    have h1 := h.conn p hp' q hq'
    clear hq hq'
    induction h1 with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hd, hn⟩ := hcd
      refine ih.tail ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hd, ?_⟩
      have := hb c hc; have := hb d hd
      unfold Nb at hn; simp only [Gue.Adj, Gue.dist]; omega
  · intro z hz
    rw [LB.mem_board] at hz
    obtain ⟨p, hp, hd⟩ := h.cover ((z.2 : ℤ), (z.1 : ℤ)) (mem_rect.2 ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩)
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    have := hb p hp
    unfold ds at hd; simp only at hd
    simp only [Gue.dist]
    rcases abs_cases (p.1 - (z.2 : ℤ)) with h1 | h1 <;> rcases abs_cases (p.2 - (z.1 : ℤ)) with h2 | h2 <;> omega
  · intro p hp q hq he
    have := hb p (mem_coe.1 hp); have := hb q (mem_coe.1 hq)
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)

theorem base {k m n : ℕ} (h1 : 2 * k + 2 ≤ m) (h2 : m ≤ 4 * k + 2) (h3 : m ≤ n) : Bound k m n := by
  intro S h
  obtain ⟨h4, h5⟩ := to_old h
  have := LB.conjecture71 h1 h2 h3 h4
  rwa [h5] at this

/-! ### Exchange of rows and columns -/

lemma Cov.swap {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) : Cov k n m (S.image Prod.swap) ∧ (S.image Prod.swap).card = S.card := by
  refine ⟨⟨?_, h.ne.image _, ?_, ?_⟩, card_image_of_injective _ Prod.swap_injective⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have := mem_rect.1 (h.sub hp)
    rw [mem_rect]; exact ⟨this.2, this.1⟩
  · intro p hp q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    have h1 := h.conn p hp' q hq'
    clear hq hq'
    induction h1 with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hd, hn⟩ := hcd
      refine ih.tail ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hd, ?_⟩
      unfold Nb at hn ⊢; simp only [Prod.fst_swap, Prod.snd_swap]; tauto
  · intro z hz
    have hz' := mem_rect.1 hz
    obtain ⟨p, hp, hd⟩ := h.cover z.swap (mem_rect.2 ⟨hz'.2, hz'.1⟩)
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    unfold ds at hd ⊢; simp only [Prod.fst_swap, Prod.snd_swap] at hd ⊢; omega

/-! ### `p < K` (Section A.2) -/

lemma R2 {k : ℕ} {e n p : ℤ} (he : 1 ≤ e) (ek : 2 * e ≤ k) (E1 : n - 4 * k - 2 - 2 * k + 1 - 2 * e ≤ 2 * p) (hp : 2 * k + 1 ≤ p) :
    e * (n - 4 * k - 2 + k) ≤ (2 * k + 1) * p := by
  have h1 : e * (n - 4 * k - 2 + k) ≤ e * (2 * p + 3 * k - 1 + 2 * e) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ p - (2 * k + 1))
  have h3 := mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (Int.natCast_nonneg k)
  have h4 := mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (by omega : 0 ≤ e)
  nlinarith

/-- **The conjecture for every floor whose shorter side is at most `4k+2+⌊k/2⌋`.**
`m` is the shorter side, `n` the longer one; a connected set `S` of cells such that every cell of the floor is
within distance `k` of `S` has at least `(mn+km)/(2k+1)` cells. -/
theorem wider {k : ℕ} : ∀ N m n : ℕ, m + n = N → 2 * k + 2 ≤ m → 2 * (m - (4 * k + 2)) ≤ k → m ≤ n → Bound k m n := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m n hN h1 h2 h3 S hS
    by_cases hb : m ≤ 4 * k + 2
    · exact base h1 hb h3 S hS
    push Not at hb
    by_cases two : ∀ r : ℤ, (cut S r).card ≤ 2
    · obtain ⟨S', T, t, hc⟩ := tree_of_cov hS two
      obtain ⟨e, he⟩ : ∃ e : ℕ, m = 2 * (2 * k + 1) + e := ⟨m - 2 * (2 * k + 1), by omega⟩
      have hT : T.card + 1 ≤ S'.card := by
        obtain ⟨p, hp, -⟩ := t.cov 0 0 le_rfl (by omega) le_rfl (by omega)
        exact t.acy.card_lt _ T rfl S' ⟨p, hp⟩ t.ends
      have E1 := sampled hS he (by omega) (by omega)
      have hT' : S'.card ≤ T.card + 1 := by
        obtain ⟨p, hp, -⟩ := t.cov 0 0 le_rfl (by omega) le_rfl (by omega)
        exact (card_le_card (fun q hq => mem_cmp.2 (t.conn p hp q hq))).trans (cmp_card_le T p)
      have key := tree_bound t (e := (e : ℤ)) (by omega) (by omega) (by omega) (by omega)
        (fun hp => R2 (by omega) (by omega) (by omega) hp)
      have hS2 : (T.card : ℤ) + 1 = S.card := by omega
      rw [hS2] at key
      have : (m : ℤ) = 4 * k + 2 + e := by omega
      zify
      rw [this]
      nlinarith
    · push Not at two
      obtain ⟨r, hr⟩ := two
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have r0 : 1 ≤ r ∧ r ≤ n := by
        obtain ⟨p, hp⟩ : (cut S r).Nonempty := card_pos.1 (by omega)
        rw [mem_cut] at hp
        have h4 := mem_rect.1 (hS.sub hp.1)
        have h5 := mem_rect.1 (hS.sub hp.2)
        simp only at h4 h5; push_cast at h5; omega
      have hf := hS.fold r0.1 r0.2
      by_cases hmn : m ≤ n
      · have := ih (m + n) (by omega) m n rfl h1 h2 hmn _ hf.1
        have h6 := Nat.mul_le_mul_left (2 * k + 1) (show (S.image (fold r)).card + 3 ≤ S.card by have := hf.2; omega)
        rw [Nat.mul_add] at h6 ⊢
        omega
      · have hm : m = n + 1 := by omega
        subst hm
        obtain ⟨h7, h8⟩ := hf.1.swap
        have := ih (n + (n + 1)) (by omega) n (n + 1) rfl (by omega) (by omega) (by omega) _ h7
        rw [h8] at this
        have h6 := Nat.mul_le_mul_left (2 * k + 1) (show (S.image (fold r)).card + 3 ≤ S.card by have := hf.2; omega)
        have h9 : n + 1 + k ≤ (2 * k + 1) * 3 := by omega
        linarith

/-- The same with the hypothesis on the shorter side `m` written as in the hand proof (`k / 2` is rounded down). -/
theorem conjecture_wider {k m n : ℕ} (h1 : 2 * k + 2 ≤ m) (h2 : m ≤ 4 * k + 2 + k / 2) (h3 : m ≤ n) {S : Finset Cell} (h : Cov k m n S) :
    m * n + k * m ≤ (2 * k + 1) * S.card :=
  wider (m + n) m n rfl h1 (by omega) h3 S h

/-! ### The statement for the layouts of the paper -/

/-- a cell `(row, column)` of the paper's files as a cell `(column, row)` here -/
def turn (p : Gue.Cell) : Cell := ((p.2 : ℤ), (p.1 : ℤ))

lemma turn_inj : Function.Injective turn := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [turn, Prod.mk.injEq] at h ⊢; omega

/-- `H` rows and `W` columns there, `W` columns and `H` rows here -/
lemma of_layout {k H W : ℕ} (hH : 1 ≤ H) (hW : 1 ≤ W) {S : Finset Gue.Cell} (h : Gue.Layout k H W S) : Cov k W H (S.image turn) := by
  have hb : ∀ p ∈ S, (1 ≤ p.1 ∧ p.1 ≤ H) ∧ 1 ≤ p.2 ∧ p.2 ≤ W := fun p hp => LB.mem_board.1 (h.sub hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have := hb p hp
    rw [mem_rect]; simp only [turn]; omega
  · obtain ⟨q, hq, -⟩ := h.cover (1, 1) (LB.mem_board.2 ⟨⟨le_rfl, hH⟩, le_rfl, hW⟩)
    exact ⟨_, mem_image_of_mem _ hq⟩
  · intro p hp q hq
    obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq', rfl⟩ := mem_image.1 hq
    have h1 := h.conn p hp' q hq'
    clear hq hq'
    induction h1 with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      obtain ⟨hc, hd, hn⟩ := hcd
      refine ih.tail ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hd, ?_⟩
      simp only [Gue.Adj, Gue.dist] at hn
      unfold Nb; simp only [turn]; omega
  · intro z hz
    rw [mem_rect] at hz
    obtain ⟨p, hp, hd⟩ := h.cover (z.2.toNat, z.1.toNat) (LB.mem_board.2 ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩)
    refine ⟨_, mem_image_of_mem _ hp, ?_⟩
    simp only [Gue.dist] at hd
    unfold ds; simp only [turn]
    rcases abs_cases ((p.2 : ℤ) - z.1) with h1 | h1 <;> rcases abs_cases ((p.1 : ℤ) - z.2) with h2 | h2 <;> omega

/-- **Conjecture 7.1 of the paper for all floors whose shorter side is at most `4k+2+⌊k/2⌋`**, for the
`k`-deep layouts of the paper (`Gue.Layout`, with a door), in both orientations. -/
theorem layout_wider {k H W : ℕ} (hH : 2 * k + 2 ≤ H) (hW : 2 * k + 2 ≤ W) (h : min H W ≤ 4 * k + 2 + k / 2) {S : Finset Gue.Cell} (hS : Gue.Layout k H W S) :
    H * W + k * min H W ≤ (2 * k + 1) * S.card := by
  have h1 := of_layout (by omega) (by omega) hS
  have h2 : (S.image turn).card = S.card := card_image_of_injective _ turn_inj
  rcases le_total W H with h3 | h3
  · rw [min_eq_right h3] at h ⊢
    have := conjecture_wider hW h h3 h1
    rw [h2] at this; linarith [Nat.mul_comm H W]
  · rw [min_eq_left h3] at h ⊢
    obtain ⟨h4, h5⟩ := h1.swap
    have := conjecture_wider hH h h3 h4
    rw [h5, h2] at this; exact this

end WF

#print axioms WF.conjecture_wider
#print axioms WF.layout_wider
