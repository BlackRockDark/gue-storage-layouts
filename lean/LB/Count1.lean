import Mathlib

/-! The counting argument of Case 1, for abstract components.
A component `C` has a side, `s C` cells, covers the outer rows `l C .. b C`, and `m C`, `M C` are
the first and the last row of its cells beside the middle line. Lengths are counted on the scale
`0, .., 2H`, on which row `x` has the midpoint `2x-1`. -/

namespace LB

open Finset

variable {ι : Type*}

/-- the facts about the components that the counting uses -/
structure Data (H k : ℤ) (𝒞 : Finset ι) (side : ι → Bool) (s l b m M : ι → ℤ) : Prop where
  hk : 2 * k + 2 ≤ H
  l1 : ∀ C ∈ 𝒞, 1 ≤ l C
  bH : ∀ C ∈ 𝒞, b C ≤ H
  lm : ∀ C ∈ 𝒞, l C ≤ m C
  mM : ∀ C ∈ 𝒞, m C ≤ M C
  Mb : ∀ C ∈ 𝒞, M C ≤ b C
  s1 : ∀ C ∈ 𝒞, 1 + (M C - m C) ≤ s C
  s2 : ∀ C ∈ 𝒞, b C - l C + 1 - k ≤ s C
  s3 : ∀ C ∈ 𝒞, s C < b C - l C + 1 → 1 + 2 * (M C - m C) ≤ 2 * s C - (b C - l C + 1)
  s4 : ∀ C ∈ 𝒞, s C < b C - l C + 1 → 1 + (2 * M C - (l C + b C)) ≤ 2 * s C - (b C - l C + 1)
  s5 : ∀ C ∈ 𝒞, s C < b C - l C + 1 → 1 + ((l C + b C) - 2 * m C) ≤ 2 * s C - (b C - l C + 1)
  cov : ∀ σ, ∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒞, side C = σ ∧ l C ≤ r ∧ r ≤ b C
  conn : ∀ lo hi : ι → ℤ, (∀ C ∈ 𝒞, lo C ≤ 2 * m C - 1 ∧ 2 * M C - 1 ≤ hi C) → ∀ j,
    (∃ C ∈ 𝒞, lo C ≤ j) → (∃ C ∈ 𝒞, j + 1 ≤ hi C) → ∃ C ∈ 𝒞, lo C ≤ j ∧ j + 1 ≤ hi C

/-- a covering family from which nothing can be left out -/
lemma select (𝒟 : Finset ι) (H : ℤ) (l b : ι → ℤ)
    (hc : ∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒟, l C ≤ r ∧ r ≤ b C) :
    ∃ 𝒮 ⊆ 𝒟, (∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒮, l C ≤ r ∧ r ≤ b C) ∧
      ∀ C ∈ 𝒮, ∀ D ∈ 𝒮, C ≠ D → ¬ (l D ≤ l C ∧ b C ≤ b D) := by
  classical
  let P : Finset ι → Prop := fun 𝒮 => ∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒮, l C ≤ r ∧ r ≤ b C
  have hne : (𝒟.powerset.filter P).Nonempty := ⟨𝒟, by simp [P]; exact hc⟩
  obtain ⟨𝒮, h𝒮, hmin⟩ := exists_min_image _ Finset.card hne
  rw [mem_filter, mem_powerset] at h𝒮
  refine ⟨𝒮, h𝒮.1, h𝒮.2, ?_⟩
  rintro C hC D hD hne ⟨h1, h2⟩
  have := hmin (𝒮.erase C) (by
    rw [mem_filter, mem_powerset]
    refine ⟨(erase_subset _ _).trans h𝒮.1, fun r r1 r2 => ?_⟩
    obtain ⟨E, hE, e1, e2⟩ := h𝒮.2 r r1 r2
    by_cases h : E = C
    · subst h; exact ⟨D, mem_erase.2 ⟨hne.symm, hD⟩, by omega, by omega⟩
    · exact ⟨E, mem_erase.2 ⟨h, hE⟩, e1, e2⟩)
  have := card_erase_lt_of_mem hC
  omega

/-- total length and overlap of a covering family -/
lemma overlap (𝒮 : Finset ι) (H : ℤ) (hH : 0 ≤ H) (l b : ι → ℤ) (h1 : ∀ C ∈ 𝒮, 1 ≤ l C) (h2 : ∀ C ∈ 𝒮, b C ≤ H)
    (h3 : ∀ C ∈ 𝒮, l C ≤ b C) (A B : Finset ℤ) (hA : A ⊆ Icc 1 H) (hB : B ⊆ Icc 1 H)
    (hc : ∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒮, l C ≤ r ∧ r ≤ b C)
    (dA : ∀ r ∈ A, ∃ C ∈ 𝒮, ∃ D ∈ 𝒮, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D))
    (dB : ∀ r ∈ B, ∃ C ∈ 𝒮, ∃ D ∈ 𝒮, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D))
    (dAB : ∀ r ∈ A, r ∈ B → ∃ C ∈ 𝒮, ∃ D ∈ 𝒮, ∃ E ∈ 𝒮, C ≠ D ∧ C ≠ E ∧ D ≠ E ∧
      (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D) ∧ (l E ≤ r ∧ r ≤ b E)) :
    H + A.card + B.card ≤ ∑ C ∈ 𝒮, (b C - l C + 1) := by
  classical
  have e1 : ∀ C ∈ 𝒮, b C - l C + 1 = ∑ r ∈ Icc 1 H, if (l C ≤ r ∧ r ≤ b C) then (1 : ℤ) else 0 := by
    intro C hC
    have := h1 C hC; have := h2 C hC; have := h3 C hC
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
      show (Icc 1 H).filter (fun r => l C ≤ r ∧ r ≤ b C) = Icc (l C) (b C) by
        ext r; simp only [mem_filter, mem_Icc]; omega, Int.card_Icc]
    omega
  rw [sum_congr rfl e1, sum_comm]
  have e2 : (H + A.card + B.card : ℤ) =
      ∑ r ∈ Icc 1 H, (1 + (if r ∈ A then 1 else 0) + (if r ∈ B then 1 else 0)) := by
    rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 hA,
      inter_eq_right.2 hB]
    simp only [sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    omega
  rw [e2]
  refine sum_le_sum fun r hr => ?_
  rw [mem_Icc] at hr
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set F := 𝒮.filter (fun C => l C ≤ r ∧ r ≤ b C)
  have k1 : 1 ≤ F.card := by
    obtain ⟨C, hC, h⟩ := hc r hr.1 hr.2
    exact card_pos.2 ⟨C, mem_filter.2 ⟨hC, h⟩⟩
  have two : (∃ C ∈ 𝒮, ∃ D ∈ 𝒮, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D)) →
      2 ≤ F.card := by
    rintro ⟨C, hC, D, hD, hne, a, b⟩
    exact one_lt_card.2 ⟨C, mem_filter.2 ⟨hC, a⟩, D, mem_filter.2 ⟨hD, b⟩, hne⟩
  by_cases ha : r ∈ A <;> by_cases hb : r ∈ B <;> simp only [ha, hb, if_true, if_false]
  · obtain ⟨C, hC, D, hD, E, hE, n1, n2, n3, a, b, c⟩ := dAB r ha hb
    have : 2 < F.card := two_lt_card.2 ⟨C, mem_filter.2 ⟨hC, a⟩, D, mem_filter.2 ⟨hD, b⟩, E,
      mem_filter.2 ⟨hE, c⟩, n1, n2, n3⟩
    omega
  · have := two (dA r ha); omega
  · have := two (dB r hb); omega
  · omega

/-- if every unit interval of `[p, q]` lies in some `[lo C, hi C]`, the lengths inside add up -/
lemma lengths (𝒞 : Finset ι) (lo hi : ι → ℤ) (p q : ℤ)
    (h : ∀ j, p ≤ j → j < q → ∃ C ∈ 𝒞, lo C ≤ j ∧ j + 1 ≤ hi C) :
    q - p ≤ ∑ C ∈ 𝒞, max 0 (min (hi C) q - max (lo C) p) := by
  classical
  have : Ico p q ⊆ 𝒞.biUnion (fun C => Ico (max (lo C) p) (min (hi C) q)) := by
    intro j hj
    rw [mem_Ico] at hj
    obtain ⟨C, hC, a, b⟩ := h j hj.1 hj.2
    rw [mem_biUnion]
    exact ⟨C, hC, by rw [mem_Ico]; omega⟩
  have := (card_le_card this).trans card_biUnion_le
  rw [Int.card_Ico] at this
  have h2 : ((∑ C ∈ 𝒞, (Ico (max (lo C) p) (min (hi C) q)).card : ℕ) : ℤ) =
      ∑ C ∈ 𝒞, max 0 (min (hi C) q - max (lo C) p) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun C _ => ?_
    rw [Int.card_Ico]; omega
  omega

end LB
