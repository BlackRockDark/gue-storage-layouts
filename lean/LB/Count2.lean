import LB.Count1

/-! Case 1: the inequality for abstract components. -/

namespace LB

open Finset

variable {ι : Type*}

theorem case1 {H k : ℤ} (hk0 : 0 ≤ k) {𝒞 : Finset ι} {side : ι → Bool} {s l b m M : ι → ℤ}
    (h : Data H k 𝒞 side s l b m M)
    (hcase : ∃ σ, ∀ C ∈ 𝒞, side C = σ → ¬ (l C = 1 ∧ b C = H)) :
    3 * H + 2 ≤ ∑ C ∈ 𝒞, 2 * s C := by
  classical
  have hH := h.hk
  -- the selected components of the two halves
  have hsel : ∀ σ, ∃ 𝒮 ⊆ 𝒞.filter (fun C => side C = σ),
      (∀ r, 1 ≤ r → r ≤ H → ∃ C ∈ 𝒮, l C ≤ r ∧ r ≤ b C) ∧
      ∀ C ∈ 𝒮, ∀ D ∈ 𝒮, C ≠ D → ¬ (l D ≤ l C ∧ b C ≤ b D) := by
    intro σ
    refine select _ H l b fun r r1 r2 => ?_
    obtain ⟨C, hC, hs, hh⟩ := h.cov σ r r1 r2
    exact ⟨C, mem_filter.2 ⟨hC, hs⟩, hh⟩
  choose 𝒮 hsub hcov hanti using hsel
  have hside : ∀ σ, ∀ C ∈ 𝒮 σ, C ∈ 𝒞 ∧ side C = σ := fun σ C hC => mem_filter.1 (hsub σ hC)
  have hdisj : Disjoint (𝒮 true) (𝒮 false) := by
    rw [disjoint_left]; intro C h1 h2
    have := (hside _ C h1).2; have := (hside _ C h2).2; simp_all
  set 𝒯 := 𝒮 true ∪ 𝒮 false with h𝒯
  have hT𝒞 : 𝒯 ⊆ 𝒞 := by
    intro C hC
    rcases mem_union.1 hC with h | h <;> exact (hside _ C h).1
  have hinT : ∀ σ, 𝒮 σ ⊆ 𝒯 := by
    intro σ; cases σ
    · exact subset_union_right
    · exact subset_union_left
  have hsumT : ∑ C ∈ 𝒯, (b C - l C + 1) = ∑ C ∈ 𝒮 true, (b C - l C + 1) + ∑ C ∈ 𝒮 false, (b C - l C + 1) :=
    sum_union hdisj
  have hov : ∀ σ, ∀ A B : Finset ℤ, A ⊆ Icc 1 H → B ⊆ Icc 1 H →
      (∀ r ∈ A, ∃ C ∈ 𝒮 σ, ∃ D ∈ 𝒮 σ, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D)) →
      (∀ r ∈ B, ∃ C ∈ 𝒮 σ, ∃ D ∈ 𝒮 σ, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D)) →
      (∀ r ∈ A, r ∈ B → ∃ C ∈ 𝒮 σ, ∃ D ∈ 𝒮 σ, ∃ E ∈ 𝒮 σ, C ≠ D ∧ C ≠ E ∧ D ≠ E ∧
        (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D) ∧ (l E ≤ r ∧ r ≤ b E)) →
      H + A.card + B.card ≤ ∑ C ∈ 𝒮 σ, (b C - l C + 1) := by
    intro σ A B hA hB d1 d2 d3
    refine overlap (𝒮 σ) H (by omega) l b (fun C hC => h.l1 C (hside σ C hC).1)
      (fun C hC => h.bH C (hside σ C hC).1) (fun C hC => ?_) A B hA hB (hcov σ) d1 d2 d3
    have h1 := (hside σ C hC).1
    have := h.lm C h1; have := h.mM C h1; have := h.Mb C h1; omega
  have hbase : ∀ σ, H ≤ ∑ C ∈ 𝒮 σ, (b C - l C + 1) := by
    intro σ
    have := hov σ ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    simpa using this
  have hbT : 2 * H ≤ ∑ C ∈ 𝒯, (b C - l C + 1) := by
    have := hbase true; have := hbase false; omega
  -- types and constants
  let κ : ι → ℤ := fun C => if C ∈ 𝒯 then (if b C - l C + 1 ≤ s C then 0 else 1) else 2
  have hκ0 : ∀ C ∈ 𝒞, 0 ≤ κ C := by intro C _; simp only [κ]; split_ifs <;> omega
  let v' : ι → ℤ := fun C => if C ∈ 𝒯 then b C - l C + 1 else 0
  have hv' : ∑ C ∈ 𝒞, v' C = ∑ C ∈ 𝒯, (b C - l C + 1) := by
    simp only [v']
    rw [sum_ite_mem, inter_eq_right.2 hT𝒞]
  by_cases hκ : 2 ≤ ∑ C ∈ 𝒞, κ C
  swap
  · -- hardly any constant: count directly
    by_cases hall : ∀ C ∈ 𝒞, κ C = 0
    · have : ∑ C ∈ 𝒞, 2 * v' C ≤ ∑ C ∈ 𝒞, 2 * s C := by
        refine sum_le_sum fun C hC => ?_
        have := hall C hC
        simp only [κ] at this
        simp only [v']
        split_ifs at this ⊢ <;> omega
      rw [← mul_sum, hv'] at this
      omega
    · push Not at hall
      obtain ⟨C0, hC0, hne⟩ := hall
      have hsplit := add_sum_erase 𝒞 κ hC0
      have hrest0 : ∀ C ∈ 𝒞.erase C0, 0 ≤ κ C := fun C hC => hκ0 C (mem_of_mem_erase hC)
      have hpos := sum_nonneg hrest0
      have h00 := hκ0 C0 hC0
      have hrest : ∀ C ∈ 𝒞.erase C0, κ C = 0 := by
        refine (sum_eq_zero_iff_of_nonneg hrest0).1 ?_
        omega
      have hκ1 : κ C0 = 1 := by omega
      have : ∑ C ∈ 𝒞.erase C0, 2 * v' C ≤ ∑ C ∈ 𝒞.erase C0, 2 * s C := by
        refine sum_le_sum fun C hC => ?_
        have := hrest C hC
        simp only [κ] at this
        simp only [v']
        split_ifs at this ⊢ <;> omega
      rw [← mul_sum] at this
      have e1 := add_sum_erase 𝒞 v' hC0
      have e2 := add_sum_erase 𝒞 (fun C => 2 * s C) hC0
      have e3 : v' C0 = b C0 - l C0 + 1 := by
        simp only [κ] at hκ1; simp only [v']; split_ifs at hκ1 ⊢ <;> omega
      have e4 : s C0 < b C0 - l C0 + 1 := by
        simp only [κ] at hκ1; split_ifs at hκ1 <;> omega
      have := h.s3 C0 hC0 e4
      have := h.mM C0 hC0
      have := h.s2 C0 hC0
      have := h.l1 C0 hC0
      have := h.bH C0 hC0
      omega
  -- the intervals
  let lo : ι → ℤ := fun C => if C ∈ 𝒯 then
    (if b C - l C + 1 ≤ s C then 2 * l C - 2 else min (2 * m C - 1) (l C + b C - 1)) else 2 * m C - 1
  let hi : ι → ℤ := fun C => if C ∈ 𝒯 then
    (if b C - l C + 1 ≤ s C then 2 * b C else max (2 * M C - 1) (l C + b C - 1)) else 2 * M C - 1
  have hlohi : ∀ C ∈ 𝒞, lo C ≤ 2 * m C - 1 ∧ 2 * M C - 1 ≤ hi C := by
    intro C hC
    have := h.lm C hC; have := h.mM C hC; have := h.Mb C hC
    simp only [lo, hi]; split_ifs <;> omega
  have hconn := h.conn lo hi hlohi
  -- the term of a component
  have tB : ∀ C ∈ 𝒞, ¬ (C ∈ 𝒯 ∧ b C - l C + 1 ≤ s C) → v' C + κ C + (hi C - lo C) ≤ 2 * s C := by
    intro C hC hn
    have := h.lm C hC; have := h.mM C hC; have := h.Mb C hC; have := h.s1 C hC
    by_cases hT : C ∈ 𝒯
    · have hlt : s C < b C - l C + 1 := by
        by_contra hh; exact hn ⟨hT, by omega⟩
      have := h.s3 C hC hlt; have := h.s4 C hC hlt; have := h.s5 C hC hlt
      simp only [v', κ, hi, lo, hT, if_true, not_le.2 hlt, if_false]; omega
    · simp only [v', κ, hi, lo, hT, if_false]; omega
  have tA : ∀ C ∈ 𝒞, (C ∈ 𝒯 ∧ b C - l C + 1 ≤ s C) →
      2 * v' C + 2 * κ C + (hi C - lo C) ≤ 2 * (2 * s C) := by
    intro C hC hn
    simp only [v', κ, hi, lo, hn.1, hn.2, if_true]; omega
  have hle : ∀ C ∈ 𝒞, lo C ≤ hi C := fun C hC => by
    have := hlohi C hC; have := h.mM C hC; omega
  -- extremal selected components
  have hfirst : ∀ σ, ∃ C ∈ 𝒮 σ, l C = 1 := by
    intro σ
    obtain ⟨C, hC, a, _⟩ := hcov σ 1 le_rfl (by omega)
    have := h.l1 C (hside σ C hC).1
    exact ⟨C, hC, by omega⟩
  have hlast : ∀ σ, ∃ C ∈ 𝒮 σ, b C = H := by
    intro σ
    obtain ⟨C, hC, _, a⟩ := hcov σ H (by omega) le_rfl
    have := h.bH C (hside σ C hC).1
    exact ⟨C, hC, by omega⟩
  by_cases hA : ∃ C ∈ 𝒯, b C - l C + 1 ≤ s C
  swap
  · -- no component has type A
    push Not at hA
    obtain ⟨σ, hσ⟩ := hcase
    obtain ⟨C1, h1, l1⟩ := hfirst σ
    obtain ⟨C2, h2, b2⟩ := hlast σ
    have hne : C1 ≠ C2 := by
      rintro rfl; exact hσ C1 (hside σ C1 h1).1 (hside σ C1 h1).2 ⟨l1, b2⟩
    have hv : (b C1 - l C1 + 1) + (b C2 - l C2 + 1) + H ≤ ∑ C ∈ 𝒯, (b C - l C + 1) := by
      have h3 : (b C1 - l C1 + 1) + (b C2 - l C2 + 1) ≤ ∑ C ∈ 𝒮 σ, (b C - l C + 1) := by
        rw [← sum_pair (f := fun C => b C - l C + 1) hne]
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro C hC
          rcases mem_insert.1 hC with rfl | hC
          · exact h1
          · rw [mem_singleton.1 hC]; exact h2
        · intro C hC _
          have h4 := (hside σ C hC).1
          have := h.lm C h4; have := h.mM C h4; have := h.Mb C h4; omega
      cases σ
      · have := hbase true; omega
      · have := hbase false; omega
    have hC1 := (hside σ C1 h1).1
    have hC2 := (hside σ C2 h2).1
    have t1 := hinT σ h1
    have t2 := hinT σ h2
    have n1 := hA C1 t1
    have n2 := hA C2 t2
    have hlen := lengths 𝒞 lo hi (b C1) (H + l C2 - 1) (by
      intro j hj1 hj2
      refine hconn j ⟨C1, hC1, ?_⟩ ⟨C2, hC2, ?_⟩
      · simp only [lo, t1, if_true, not_le.2 n1, if_false]; omega
      · simp only [hi, t2, if_true, not_le.2 n2, if_false]; omega)
    have hsum : ∑ C ∈ 𝒞, (v' C + κ C + max 0 (min (hi C) (H + l C2 - 1) - max (lo C) (b C1))) ≤
        ∑ C ∈ 𝒞, 2 * s C := by
      refine sum_le_sum fun C hC => ?_
      have := tB C hC (fun hh => absurd hh.2 (not_le.2 (hA C hh.1)))
      have := hle C hC
      omega
    rw [sum_add_distrib, sum_add_distrib, hv'] at hsum
    omega
  -- some component has type A: `a` is the first row covered by type A, `a'` the last
  set 𝒜 := 𝒯.filter (fun C => b C - l C + 1 ≤ s C) with h𝒜
  have hAne : 𝒜.Nonempty := by
    obtain ⟨C, hC, hs⟩ := hA; exact ⟨C, mem_filter.2 ⟨hC, hs⟩⟩
  obtain ⟨J1, hJ1, hmin⟩ := exists_min_image 𝒜 l hAne
  obtain ⟨J2, hJ2, hmax⟩ := exists_max_image 𝒜 b hAne
  obtain ⟨hJ1T, hJ1s⟩ := mem_filter.1 hJ1
  obtain ⟨hJ2T, hJ2s⟩ := mem_filter.1 hJ2
  have memS : ∀ C ∈ 𝒯, ∃ σ, C ∈ 𝒮 σ := by
    intro C hC
    rcases mem_union.1 hC with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  obtain ⟨σ1, hσ1⟩ := memS J1 hJ1T
  obtain ⟨σ2, hσ2⟩ := memS J2 hJ2T
  obtain ⟨K1, hK1, lK1⟩ := hfirst σ1
  obtain ⟨K2, hK2, bK2⟩ := hlast σ2
  have hJ1𝒞 := hT𝒞 hJ1T
  have hJ2𝒞 := hT𝒞 hJ2T
  have hK1𝒞 := (hside _ _ hK1).1
  have hK2𝒞 := (hside _ _ hK2).1
  have vpos : ∀ C ∈ 𝒞, 1 ≤ l C ∧ l C ≤ b C ∧ b C ≤ H := fun C hC => by
    have := h.lm C hC; have := h.mM C hC; have := h.Mb C hC; have := h.l1 C hC
    have := h.bH C hC; omega
  have q1 := vpos _ hJ1𝒞
  have q2 := vpos _ hJ2𝒞
  have q3 := vpos _ hK1𝒞
  have q4 := vpos _ hK2𝒞
  -- if type A does not begin at the first row, the component there has type B
  have hKB1 : 1 < l J1 → s K1 < b K1 - l K1 + 1 := by
    intro hlt; by_contra hh
    have := hmin K1 (mem_filter.2 ⟨hinT _ hK1, by omega⟩); omega
  have hKB2 : b J2 < H → s K2 < b K2 - l K2 + 1 := by
    intro hlt; by_contra hh
    have := hmax K2 (mem_filter.2 ⟨hinT _ hK2, by omega⟩); omega
  have ne1 : 1 < l J1 → K1 ≠ J1 := by rintro hh rfl; omega
  have ne2 : b J2 < H → K2 ≠ J2 := by rintro hh rfl; omega
  have an1 : 1 < l J1 → b K1 < b J1 := fun hh => by
    have := hanti σ1 J1 hσ1 K1 hK1 (ne1 hh).symm; omega
  have an2 : b J2 < H → l J2 < l K2 := fun hh => by
    have := hanti σ2 J2 hσ2 K2 hK2 (ne2 hh).symm; omega
  -- the two overlaps
  let A : Finset ℤ := if 1 < l J1 then Icc (l J1) (b K1) else ∅
  let B : Finset ℤ := if b J2 < H then Icc (l K2) (b J2) else ∅
  have hAm : ∀ r ∈ A, 1 < l J1 ∧ l J1 ≤ r ∧ r ≤ b K1 := by
    intro r hr; simp only [A] at hr; split_ifs at hr with hh
    · rw [mem_Icc] at hr; exact ⟨hh, hr⟩
    · simp at hr
  have hBm : ∀ r ∈ B, b J2 < H ∧ l K2 ≤ r ∧ r ≤ b J2 := by
    intro r hr; simp only [B] at hr; split_ifs at hr with hh
    · rw [mem_Icc] at hr; exact ⟨hh, hr⟩
    · simp at hr
  have hAs : A ⊆ Icc 1 H := fun r hr => by have := hAm r hr; rw [mem_Icc]; omega
  have hBs : B ⊆ Icc 1 H := fun r hr => by have := hBm r hr; rw [mem_Icc]; omega
  have dA : ∀ r ∈ A, ∃ C ∈ 𝒮 σ1, ∃ D ∈ 𝒮 σ1, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D) := by
    intro r hr
    have hh := hAm r hr
    have := an1 hh.1
    exact ⟨K1, hK1, J1, hσ1, ne1 hh.1, by omega, by omega⟩
  have dB : ∀ r ∈ B, ∃ C ∈ 𝒮 σ2, ∃ D ∈ 𝒮 σ2, C ≠ D ∧ (l C ≤ r ∧ r ≤ b C) ∧ (l D ≤ r ∧ r ≤ b D) := by
    intro r hr
    have hh := hBm r hr
    have := an2 hh.1
    exact ⟨K2, hK2, J2, hσ2, ne2 hh.1, by omega, by omega⟩
  have hov2 : 2 * H + A.card + B.card ≤ ∑ C ∈ 𝒯, (b C - l C + 1) := by
    rw [hsumT]
    by_cases hσ : σ1 = σ2
    · subst hσ
      have := hov σ1 A B hAs hBs dA dB (by
        intro r hr hr'
        have ha := hAm r hr
        have hb := hBm r hr'
        have a1 := an1 ha.1
        refine ⟨K1, hK1, K2, hK2, J1, hσ1, ?_, ne1 ha.1, ?_, by omega, by omega, by omega⟩
        · rintro rfl
          have := hanti σ1 J1 hσ1 K1 hK1 (ne1 ha.1).symm
          omega
        · rintro rfl
          have := hKB2 hb.1
          omega)
      cases σ1
      · have := hbase true; omega
      · have := hbase false; omega
    · have e1 := hov σ1 A ∅ hAs (by simp) dA (by simp) (by simp)
      have e2 := hov σ2 ∅ B (by simp) hBs (by simp) dB (by simp)
      simp only [card_empty, Nat.cast_zero, add_zero] at e1 e2
      cases σ1 <;> cases σ2 <;> first | (exact absurd rfl hσ) | omega
  have cA : 1 < l J1 → b K1 - l J1 + 1 ≤ A.card := by
    intro hh; simp only [A, hh, if_true, Int.card_Icc]; omega
  have cB : b J2 < H → b J2 - l K2 + 1 ≤ B.card := by
    intro hh; simp only [B, hh, if_true, Int.card_Icc]; omega
  -- the lengths in the three parts
  have loA : ∀ C ∈ 𝒜, lo C = 2 * l C - 2 ∧ hi C = 2 * b C := by
    intro C hC
    obtain ⟨c1, c2⟩ := mem_filter.1 hC
    simp only [lo, hi, c1, c2, if_true, and_self]
  let p : ℤ := if 1 < l J1 then b K1 else 2 * l J1 - 2
  let q : ℤ := if b J2 < H then H + l K2 - 1 else 2 * b J2
  have hL := lengths 𝒞 lo hi p (2 * l J1 - 2) (by
    intro j hj1 hj2
    simp only [p] at hj1
    split_ifs at hj1 with hh
    · refine hconn j ⟨K1, hK1𝒞, ?_⟩ ⟨J1, hJ1𝒞, ?_⟩
      · simp only [lo, hinT _ hK1, if_true, not_le.2 (hKB1 hh), if_false]; omega
      · rw [(loA J1 hJ1).2]; omega
    · omega)
  have hR := lengths 𝒞 lo hi (2 * b J2) q (by
    intro j hj1 hj2
    simp only [q] at hj2
    split_ifs at hj2 with hh
    · refine hconn j ⟨J2, hJ2𝒞, ?_⟩ ⟨K2, hK2𝒞, ?_⟩
      · rw [(loA J2 hJ2).1]; omega
      · simp only [hi, hinT _ hK2, if_true, not_le.2 (hKB2 hh), if_false]; omega
    · omega)
  have hM := lengths 𝒞 lo hi (2 * l J1 - 2) (2 * b J2) (by
    intro j hj1 hj2
    refine hconn j ⟨J1, hJ1𝒞, ?_⟩ ⟨J2, hJ2𝒞, ?_⟩
    · rw [(loA J1 hJ1).1]; omega
    · rw [(loA J2 hJ2).2]; omega)
  have hJ12 : l J1 ≤ b J2 := by have := hmin J2 hJ2; omega
  have hsum : ∑ C ∈ 𝒞, (2 * v' C + 2 * κ C
      + 2 * max 0 (min (hi C) (2 * l J1 - 2) - max (lo C) p)
      + 2 * max 0 (min (hi C) q - max (lo C) (2 * b J2))
      + max 0 (min (hi C) (2 * b J2) - max (lo C) (2 * l J1 - 2))) ≤ ∑ C ∈ 𝒞, 2 * (2 * s C) := by
    refine sum_le_sum fun C hC => ?_
    have hh := hle C hC
    by_cases hC' : C ∈ 𝒯 ∧ b C - l C + 1 ≤ s C
    · have hCA : C ∈ 𝒜 := mem_filter.2 hC'
      have := tA C hC hC'
      have := hmin C hCA; have := hmax C hCA; have := loA C hCA
      omega
    · have := tB C hC hC'
      omega
  simp only [sum_add_distrib, ← mul_sum] at hsum ⊢
  rw [hv'] at hsum
  have fin1 : l J1 - 1 ≤ (A.card : ℤ) + max 0 (2 * l J1 - 2 - p) := by
    simp only [p]
    split_ifs with hh
    · have := cA hh; omega
    · omega
  have fin2 : H - b J2 ≤ (B.card : ℤ) + max 0 (q - 2 * b J2) := by
    simp only [q]
    split_ifs with hh
    · have := cB hh; omega
    · omega
  have nn : ∀ f g : ι → ℤ, 0 ≤ ∑ C ∈ 𝒞, max 0 (f C - g C) :=
    fun f g => sum_nonneg fun C _ => le_max_left _ _
  have n1 := nn (fun C => min (hi C) (2 * l J1 - 2)) (fun C => max (lo C) p)
  have n2 := nn (fun C => min (hi C) q) (fun C => max (lo C) (2 * b J2))
  omega

end LB
