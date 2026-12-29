import Gue
import LB.Quartet
import LB.Count2

/-! From cells to components: Case 1 of the lower bound for sets of cells. -/

namespace LB

open Gue Finset

/-- one step inside the set `S` -/
def Step (S : Finset Cell) (a b : Cell) : Prop := a ∈ S ∧ b ∈ S ∧ Adj a b

/-- distance of the column from the middle line between the columns `k+1` and `k+2` -/
def U (k : ℕ) (p : Cell) : ℤ := if p.2 ≤ k + 1 then (k : ℤ) + 1 - p.2 else (p.2 : ℤ) - (k + 2)

/-- is the cell in the left half? -/
def lf (k : ℕ) (p : Cell) : Bool := decide (p.2 ≤ k + 1)

/-- The hypotheses of Proposition 5.1: a connected set of cells on the floor that covers the edge. -/
structure Net (k H : ℕ) (S : Finset Cell) : Prop where
  sub : S ⊆ Board H (2 * k + 2)
  conn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) p q
  cover : ∀ p ∈ Board H (2 * k + 2), (p.1 = 1 ∨ p.1 = H ∨ p.2 = 1 ∨ p.2 = 2 * k + 2) →
    ∃ q ∈ S, Gue.dist p q ≤ k

lemma adj_iff {a b : Cell} : Adj a b ↔ (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
    (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) := by
  unfold Adj Gue.dist; omega

lemma adj_symm {a b : Cell} (h : Adj a b) : Adj b a := by rw [adj_iff] at *; omega

lemma U_nonneg (k : ℕ) (p : Cell) : 0 ≤ U k p := by unfold U; split_ifs <;> omega

lemma lf_eq {k : ℕ} {a b : Cell} : lf k a = lf k b ↔ (a.2 ≤ k + 1 ↔ b.2 ≤ k + 1) := by
  unfold lf; rw [decide_eq_decide]

lemma adj_cross {k : ℕ} {a b : Cell} (h : Adj a b) (hs : lf k a ≠ lf k b) :
    U k a = 0 ∧ U k b = 0 ∧ a.1 = b.1 := by
  rw [ne_eq, lf_eq] at hs; rw [adj_iff] at h; unfold U; split_ifs <;> omega

lemma adj_same {k : ℕ} {a b : Cell} (h : Adj a b) (hs : lf k a = lf k b) :
    (|(a.1 : ℤ) - b.1| ≤ 1 ∧ U k a = U k b) ∨ ((a.1 : ℤ) = b.1 ∧ |U k a - U k b| ≤ 1) := by
  rw [lf_eq] at hs; rw [adj_iff] at h; unfold U; rw [abs_le, abs_le]; split_ifs <;> omega

lemma Net.mem {k H : ℕ} {S : Finset Cell} (h : Net k H S) {p : Cell} (hp : p ∈ S) :
    1 ≤ p.1 ∧ p.1 ≤ H ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * k + 2 := by
  have := h.sub hp
  simp only [Board, mem_product, mem_Icc] at this; omega

lemma Net.U_le {k H : ℕ} {S : Finset Cell} (h : Net k H S) {p : Cell} (hp : p ∈ S) :
    U k p ≤ k := by have := h.mem hp; unfold U; split_ifs <;> omega

/-- (5.1): the outer columns are covered from their own halves -/
lemma Net.outer {k H : ℕ} {S : Finset Cell} (h : Net k H S) (σ : Bool) {r : ℕ} (r1 : 1 ≤ r)
    (r2 : r ≤ H) : ∃ q ∈ S, lf k q = σ ∧ (q.1 : ℤ) - U k q ≤ r ∧ (r : ℤ) ≤ q.1 + U k q := by
  cases σ
  · obtain ⟨q, hq, hd⟩ := h.cover (r, 2 * k + 2)
      (by simp only [Board, mem_product, mem_Icc]; omega) (by simp)
    have := h.mem hq
    unfold Gue.dist at hd
    refine ⟨q, hq, ?_, ?_⟩
    · unfold lf; rw [decide_eq_false_iff_not]; dsimp only at hd; omega
    · unfold U; dsimp only at hd; split_ifs <;> omega
  · obtain ⟨q, hq, hd⟩ := h.cover (r, 1)
      (by simp only [Board, mem_product, mem_Icc]; omega) (by simp)
    have := h.mem hq
    unfold Gue.dist at hd
    refine ⟨q, hq, ?_, ?_⟩
    · unfold lf; rw [decide_eq_true_iff]; dsimp only at hd; omega
    · unfold U; dsimp only at hd; split_ifs <;> omega

/-- joined inside one half -/
def Half (k : ℕ) (S : Finset Cell) (p q : Cell) : Prop :=
  Relation.ReflTransGen (fun a b => (a ∈ S ∧ b ∈ S ∧ Adj a b) ∧ lf k a = lf k b) p q

lemma Half.symm {k : ℕ} {S : Finset Cell} {p q : Cell} (h : Half k S p q) : Half k S q p := by
  unfold Half at *
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact .head ⟨⟨h2.1.2.1, h2.1.1, adj_symm h2.1.2.2⟩, h2.2.symm⟩ ih

lemma Half.lf {k : ℕ} {S : Finset Cell} {p q : Cell} (h : Half k S p q) : lf k p = lf k q := by
  unfold Half at h
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans h2.2

lemma Half.mem {k : ℕ} {S : Finset Cell} {p q : Cell} (h : Half k S p q) (hp : p ∈ S) : q ∈ S := by
  unfold Half at h
  induction h with
  | refl => exact hp
  | tail _ h2 _ => exact h2.1.2.1

/-- the component of `p` in its half -/
noncomputable def comp (k : ℕ) (S : Finset Cell) (p : Cell) : Finset Cell :=
  @Finset.filter _ (Half k S p) (Classical.decPred _) S

lemma mem_comp {k : ℕ} {S : Finset Cell} {p q : Cell} : q ∈ comp k S p ↔ q ∈ S ∧ Half k S p q := by
  unfold comp; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

lemma comp_eq {k : ℕ} {S : Finset Cell} {p q : Cell} (h : Half k S p q) :
    comp k S p = comp k S q := by
  ext x; rw [mem_comp, mem_comp]
  exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- on the way to the other half there is a cell beside the middle line -/
lemma to_middle {k : ℕ} {S : Finset Cell} {p q : Cell}
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) p q) (hs : lf k p ≠ lf k q) :
    ∃ x ∈ S, Half k S p x ∧ U k x = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hs
  | @head a c hac _ ih =>
    by_cases h1 : lf k a = lf k c
    · obtain ⟨x, hx, h2, h3⟩ := ih (h1 ▸ hs)
      exact ⟨x, hx, .head ⟨hac, h1⟩ h2, h3⟩
    · exact ⟨a, hac.1, .refl, (adj_cross hac.2.2 h1).1⟩

/-- the grid graph on a component -/
def gr (C : Finset Cell) : SimpleGraph C where
  Adj a b := Adj a.1 b.1
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun a h => by unfold Adj Gue.dist at h; omega⟩

lemma gr_conn {k : ℕ} {S : Finset Cell} {p : Cell} (hp : p ∈ S) : (gr (comp k S p)).Connected := by
  have hpc : p ∈ comp k S p := mem_comp.2 ⟨hp, .refl⟩
  have key : ∀ q, (hq : Half k S p q) → ∃ hc : q ∈ comp k S p,
      (gr (comp k S p)).Reachable ⟨p, hpc⟩ ⟨q, hc⟩ := by
    intro q hq
    unfold Half at hq
    induction hq with
    | refl => exact ⟨hpc, .refl _⟩
    | @tail b c h1 h2 ih =>
      obtain ⟨hb, hr⟩ := ih
      have hc : c ∈ comp k S p := mem_comp.2 ⟨h2.1.2.1, Relation.ReflTransGen.tail h1 h2⟩
      exact ⟨hc, hr.trans (SimpleGraph.Adj.reachable (show (gr _).Adj ⟨b, hb⟩ ⟨c, hc⟩ from h2.1.2.2))⟩
  haveI : Nonempty (comp k S p) := ⟨⟨p, hpc⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨p, hpc⟩, fun q => (key q.1 (mem_comp.1 q.2).2).2⟩

/-- Lemma 5.2 for a component of a net -/
lemma comp_cells {k H : ℕ} {S : Finset Cell} (h : Net k H S) {p0 : Cell} (hp0 : p0 ∈ S) {l b : ℤ}
    {p q x y : Cell} (hp : p ∈ comp k S p0) (hq : q ∈ comp k S p0) (hx : x ∈ comp k S p0)
    (hy : y ∈ comp k S p0) (h1 : (p.1 : ℤ) - U k p ≤ l) (h2 : b ≤ q.1 + U k q) (hx0 : U k x = 0)
    (hy0 : U k y = 0) :
    ((x.1 : ℤ) - l ≤ (comp k S p0).card - 1) ∧ (b - x.1 ≤ (comp k S p0).card - 1) ∧
    ((x.1 : ℤ) - y.1 ≤ (comp k S p0).card - 1) ∧
    (b - l - k ≤ (comp k S p0).card - 1) ∧
    (((comp k S p0).card : ℤ) - 1 < b - l →
      (b - l) + 2 * ((x.1 : ℤ) - y.1) ≤ 2 * (((comp k S p0).card : ℤ) - 1)) := by
  have := comp_bound (gr_conn (k := k) hp0) (fun a => ((a.1.1 : ℕ) : ℤ)) (fun a => U k a.1)
    (fun a b hab => adj_same hab ((mem_comp.1 a.2).2.lf.symm.trans (mem_comp.1 b.2).2.lf))
    (fun a => U_nonneg _ _) (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (l := l) (b := b) h1 h2
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hx0 hy0
  rw [Fintype.card_coe] at this
  have hu := h.U_le (mem_comp.1 hp).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := this
  exact ⟨a1, a2, a3, by dsimp only at a4; omega, a5⟩

/-- Case 1 of Proposition 5.1, or else two components that cover a whole outer column each. -/
theorem case1_or {k H : ℕ} {S : Finset Cell} (h : Net k H S) (hH : 2 * k + 2 ≤ H) :
    3 * H + 2 ≤ 2 * S.card ∨ ∀ σ, ∃ p ∈ S, ∃ q ∈ S, lf k p = σ ∧ Half k S p q ∧
      (p.1 : ℤ) - U k p ≤ 1 ∧ (H : ℤ) ≤ q.1 + U k q := by
  classical
  set 𝒞 := S.image (comp k S) with h𝒞
  have hself : ∀ p ∈ S, p ∈ comp k S p := fun p hp => mem_comp.2 ⟨hp, .refl⟩
  have hmem : ∀ p ∈ S, comp k S p ∈ 𝒞 := fun p hp => mem_image_of_mem _ hp
  -- every component has a cell beside the middle line
  have hmid : ∀ p ∈ S, ∃ x ∈ comp k S p, U k x = 0 := by
    intro p hp
    obtain ⟨q, hq, hs, _⟩ := h.outer (!(lf k p)) (r := 1) le_rfl (by omega)
    obtain ⟨x, hx, h1, h2⟩ := to_middle (h.conn p hp q hq) (k := k) (by rw [hs]; simp)
    exact ⟨x, mem_comp.2 ⟨hx, h1⟩, h2⟩
  -- the numbers attached to a component
  have hl : ∀ C, ∃ l : ℤ, C ∈ 𝒞 → (∃ p ∈ C, l = max 1 ((p.1 : ℤ) - U k p)) ∧
      ∀ p ∈ C, l ≤ max 1 ((p.1 : ℤ) - U k p) := by
    intro C
    by_cases hC : C.Nonempty
    · obtain ⟨p, hp, hh⟩ := exists_min_image C (fun p => max 1 ((p.1 : ℤ) - U k p)) hC
      exact ⟨_, fun _ => ⟨⟨p, hp, rfl⟩, hh⟩⟩
    · refine ⟨0, fun h' => absurd ?_ hC⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h'; exact ⟨p, hself p hp⟩
  have hb : ∀ C, ∃ b : ℤ, C ∈ 𝒞 → (∃ p ∈ C, b = min (H : ℤ) ((p.1 : ℤ) + U k p)) ∧
      ∀ p ∈ C, min (H : ℤ) ((p.1 : ℤ) + U k p) ≤ b := by
    intro C
    by_cases hC : C.Nonempty
    · obtain ⟨p, hp, hh⟩ := exists_max_image C (fun p => min (H : ℤ) ((p.1 : ℤ) + U k p)) hC
      exact ⟨_, fun _ => ⟨⟨p, hp, rfl⟩, hh⟩⟩
    · refine ⟨0, fun h' => absurd ?_ hC⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.1 h'; exact ⟨p, hself p hp⟩
  have hX : ∀ C ∈ 𝒞, (C.filter (fun x => U k x = 0)).Nonempty := by
    intro C hC
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    obtain ⟨x, hx, h0⟩ := hmid p hp
    exact ⟨x, mem_filter.2 ⟨hx, h0⟩⟩
  have hm : ∀ C, ∃ m : ℤ, C ∈ 𝒞 → (∃ x ∈ C, U k x = 0 ∧ m = x.1) ∧
      ∀ x ∈ C, U k x = 0 → m ≤ x.1 := by
    intro C
    by_cases hC : C ∈ 𝒞
    · obtain ⟨p, hp, hh⟩ := exists_min_image _ (fun p => (p.1 : ℤ)) (hX C hC)
      rw [mem_filter] at hp
      exact ⟨_, fun _ => ⟨⟨p, hp.1, hp.2, rfl⟩, fun x hx h0 => hh x (mem_filter.2 ⟨hx, h0⟩)⟩⟩
    · exact ⟨0, fun h' => absurd h' hC⟩
  have hM : ∀ C, ∃ m : ℤ, C ∈ 𝒞 → (∃ x ∈ C, U k x = 0 ∧ m = x.1) ∧
      ∀ x ∈ C, U k x = 0 → (x.1 : ℤ) ≤ m := by
    intro C
    by_cases hC : C ∈ 𝒞
    · obtain ⟨p, hp, hh⟩ := exists_max_image _ (fun p => (p.1 : ℤ)) (hX C hC)
      rw [mem_filter] at hp
      exact ⟨_, fun _ => ⟨⟨p, hp.1, hp.2, rfl⟩, fun x hx h0 => hh x (mem_filter.2 ⟨hx, h0⟩)⟩⟩
    · exact ⟨0, fun h' => absurd h' hC⟩
  choose l hl using hl
  choose b hb using hb
  choose m hm using hm
  choose M hM using hM
  let side : Finset Cell → Bool := fun C => decide (∃ p ∈ C, p.2 ≤ k + 1)
  have hside : ∀ p ∈ S, side (comp k S p) = lf k p := by
    intro p hp
    simp only [side]
    by_cases h1 : p.2 ≤ k + 1
    · rw [show lf k p = true by unfold lf; simpa using h1, decide_eq_true_iff]
      exact ⟨p, hself p hp, h1⟩
    · rw [show lf k p = false by unfold lf; simpa using h1, decide_eq_false_iff_not]
      rintro ⟨q, hq, h2⟩
      have := lf_eq.1 (mem_comp.1 hq).2.lf
      omega
  have bounds : ∀ C ∈ 𝒞, 1 ≤ l C ∧ b C ≤ H ∧ l C ≤ m C ∧ m C ≤ M C ∧ M C ≤ b C ∧
      ((M C - l C ≤ C.card - 1) ∧ (b C - m C ≤ C.card - 1) ∧ (M C - m C ≤ C.card - 1) ∧
      (b C - l C - k ≤ C.card - 1) ∧ ((C.card : ℤ) - 1 < b C - l C →
        (b C - l C) + 2 * (M C - m C) ≤ 2 * ((C.card : ℤ) - 1))) := by
    intro C hC
    obtain ⟨⟨p, hp, lp⟩, l2⟩ := hl C hC
    obtain ⟨⟨q, hq, bq⟩, b2⟩ := hb C hC
    obtain ⟨⟨y, hy, y0, my⟩, m2⟩ := hm C hC
    obtain ⟨⟨x, hx, x0, Mx⟩, M2⟩ := hM C hC
    obtain ⟨p0, hp0, rfl⟩ := mem_image.1 hC
    have e1 := comp_cells h hp0 hp hq hx hy (l := l (comp k S p0)) (b := b (comp k S p0)) (by omega) (by omega) x0 y0
    have e2 := comp_cells h hp0 hp hq hy hy (l := l (comp k S p0)) (b := b (comp k S p0)) (by omega) (by omega) y0 y0
    have i1 := l2 y hy
    have i2 := b2 x hx
    have i3 := M2 y hy y0
    have i4 := h.mem (mem_comp.1 hx).1
    have i5 := h.mem (mem_comp.1 hy).1
    rw [← Mx, ← my] at e1
    rw [← my] at e2
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, e1.2.2.2.2⟩
  have data : Data (H : ℤ) (k : ℤ) 𝒞 side (fun C => (C.card : ℤ)) l b m M := by
    refine ⟨by omega, fun C hC => (bounds C hC).1, fun C hC => (bounds C hC).2.1,
      fun C hC => (bounds C hC).2.2.1, fun C hC => (bounds C hC).2.2.2.1,
      fun C hC => (bounds C hC).2.2.2.2.1, fun C hC => ?_, fun C hC => ?_, fun C hC hs => ?_,
      fun C hC hs => ?_, fun C hC hs => ?_, ?_, ?_⟩
    · have := bounds C hC; omega
    · have := bounds C hC; omega
    · have := bounds C hC; omega
    · have := bounds C hC; omega
    · have := bounds C hC; omega
    · intro σ r r1 r2
      obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
      obtain ⟨q, hq, hs, q1, q2⟩ := h.outer σ (r := r) (by omega) (by omega)
      have i1 := (hl _ (hmem q hq)).2 q (hself q hq)
      have i2 := (hb _ (hmem q hq)).2 q (hself q hq)
      exact ⟨_, hmem q hq, (hside q hq).trans hs, by omega, by omega⟩
    · intro lo hi hlh j hj1 hj2
      by_contra hno
      push Not at hno
      obtain ⟨C1, hC1, j1⟩ := hj1
      obtain ⟨C2, hC2, j2⟩ := hj2
      obtain ⟨p1, hp1, rfl⟩ := mem_image.1 hC1
      obtain ⟨p2, hp2, rfl⟩ := mem_image.1 hC2
      have key : ∀ q, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) p1 q →
          hi (comp k S q) ≤ j := by
        intro q hq
        induction hq with
        | refl => have := hno _ hC1 j1; omega
        | @tail c d _ hcd ih =>
          by_cases hs : lf k c = lf k d
          · rwa [← comp_eq (.single ⟨hcd, hs⟩)]
          · obtain ⟨c0, d0, hr⟩ := adj_cross hcd.2.2 hs
            have a1 := hlh _ (hmem c hcd.1)
            have a2 := hlh _ (hmem d hcd.2.1)
            have a3 := (hM _ (hmem c hcd.1)).2 c (hself c hcd.1) c0
            have a4 := (hm _ (hmem d hcd.2.1)).2 d (hself d hcd.2.1) d0
            have := hno _ (hmem d hcd.2.1) (by omega)
            omega
      have := key p2 (h.conn p1 hp1 p2 hp2)
      omega
  have hcard : (∑ C ∈ 𝒞, 2 * (C.card : ℤ)) = 2 * S.card := by
    rw [← mul_sum, card_eq_sum_card_image (comp k S) S, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    congr 2
    ext q
    rw [mem_filter, mem_comp]
    refine and_congr_right fun hq => ⟨fun h1 => comp_eq h1.symm, fun h1 => ?_⟩
    have := hself q hq
    rw [h1] at this
    exact (mem_comp.1 this).2
  by_cases hcase : ∃ σ, ∀ C ∈ 𝒞, side C = σ → ¬ (l C = 1 ∧ b C = H)
  · left
    have := case1 (by omega) data hcase
    rw [hcard] at this
    omega
  · right
    push Not at hcase
    intro σ
    obtain ⟨C, hC, hs, l1, b1⟩ := hcase σ
    obtain ⟨⟨p, hp, lp⟩, -⟩ := hl C hC
    obtain ⟨⟨q, hq, bq⟩, -⟩ := hb C hC
    obtain ⟨p0, hp0, rfl⟩ := mem_image.1 hC
    have hp' := mem_comp.1 hp
    have hq' := mem_comp.1 hq
    refine ⟨p, hp'.1, q, hq'.1, ?_, hp'.2.symm.trans hq'.2, by omega, by omega⟩
    rw [← hp'.2.lf, ← hside p0 hp0, hs]

end LB
