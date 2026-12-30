import LB.Cells
import AL.Count

/-! Case 1 for floors of any length. -/

namespace LB

open Gue Finset

theorem case1_or_long {k H : ℕ} {S : Finset Cell} (h : Net k H S) (hH : 2 * k + 2 ≤ H) :
    (3 * k + 2) * H ≤ (2 * k + 1) * S.card ∨ ∀ σ, ∃ p ∈ S, ∃ q ∈ S, lf k p = σ ∧ Half k S p q ∧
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
    obtain ⟨v, w, hvw, hv2, hv3⟩ := case1_lengths (by omega) data hcase
    have hs : (k : ℤ) * (∑ C ∈ 𝒞, v C + ∑ C ∈ 𝒞, w C) + ∑ C ∈ 𝒞, v C ≤
        ∑ C ∈ 𝒞, (2 * (k : ℤ) + 1) * (C.card : ℤ) := by
      rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun C hC => ?_
      have hk0 : (0 : ℤ) ≤ k := by omega
      by_cases h0 : v C + w C + 1 ≤ 2 * C.card ∧ v C ≤ C.card + k
      · nlinarith [mul_nonneg hk0 (show (0 : ℤ) ≤ 2 * C.card - (v C + w C + 1) by omega), h0.2]
      · rcases hvw C hC with ⟨a1, a2⟩ | hh
        · rw [a2]
          nlinarith [mul_nonneg hk0 (show (0 : ℤ) ≤ C.card - v C by omega)]
        · exact absurd hh h0
    rw [← mul_sum] at hs
    have hS : ∑ C ∈ 𝒞, (C.card : ℤ) = S.card := by
      rw [← mul_sum] at hcard; omega
    rw [hS] at hs
    have hk0 : (0 : ℤ) ≤ k := by omega
    have : ((3 * k + 2) * H : ℤ) ≤ (2 * k + 1) * S.card := by
      nlinarith [mul_nonneg hk0 (show (0 : ℤ) ≤ ∑ C ∈ 𝒞, v C + ∑ C ∈ 𝒞, w C - 3 * H by omega)]
    exact_mod_cast this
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
