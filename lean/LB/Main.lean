import LB.Shadow

/-! The lower bound for floors with sides `2k+2` and `H`, and the exact minimum. -/

namespace LB

open Gue Finset

/-- Case 2: in each half one component covers the whole outer column. -/
theorem case2 {k H : ℕ} {S : Finset Cell} (h : Net k H S) (hH : 2 * k + 2 ≤ H)
    (h2 : ∀ σ, ∃ p ∈ S, ∃ q ∈ S, lf k p = σ ∧ Half k S p q ∧
      (p.1 : ℤ) - U k p ≤ 1 ∧ (H : ℤ) ≤ q.1 + U k q) : 2 * H ≤ S.card + k := by
  classical
  obtain ⟨p1, hp1, q1, _, s1, j1, a1, b1⟩ := h2 true
  obtain ⟨p2, hp2, q2, _, s2, j2, a2, b2⟩ := h2 false
  obtain ⟨A, hA, nA, t1, E1, E1n, cA, fA⟩ := half_path h (by omega) hp1 j1 a1 b1
  obtain ⟨B, hB, nB, t2, E2, E2n, cB, fB⟩ := half_path h (by omega) hp2 j2 a2 b2
  rw [s1] at fA
  rw [s2] at fB
  have hAcol : ∀ c ∈ A, (c.2 : ℤ) ≤ k + 1 - t1 := by
    intro c hc
    obtain ⟨e1, e2, _⟩ := fA c hc
    unfold lf at e1; rw [decide_eq_true_iff] at e1
    unfold U at e2; rw [if_pos e1] at e2; omega
  have hBcol : ∀ c ∈ B, (k : ℤ) + 2 + t2 ≤ c.2 := by
    intro c hc
    obtain ⟨e1, e2, _⟩ := fB c hc
    unfold lf at e1; rw [decide_eq_false_iff_not] at e1
    unfold U at e2; rw [if_neg e1] at e2; omega
  have hd : Disjoint A B := by
    rw [disjoint_left]; intro c h1 h2
    have := (fA c h1).1; have := (fB c h2).1; simp_all
  obtain ⟨G, hG, a, ha, z, hz, w, hw, hlen⟩ := connecting h hA hB nA nB hd
  set Q := w.support.toFinset with hQ
  have hQS : Q ⊆ S := fun c hc => hw c (List.mem_toFinset.1 hc)
  set D := A ∪ B ∪ Q with hD
  have hDS : D ⊆ S := union_subset (union_subset hA hB) hQS
  have cD : A.card + B.card + (Q \ (A ∪ B)).card + (S \ D).card = S.card := by
    rw [← card_union_of_disjoint hd, add_comm (A ∪ B).card, card_sdiff_add_card, union_comm Q]
    rw [add_comm, card_sdiff_add_card, union_eq_left.2 hDS]
  have hadd := add_cells (W := 2 * k + 2) h D hDS (nA.mono (subset_union_left.trans subset_union_left))
  have hv := hor_add_ver w
  have hdz := (ends hG w).1
  -- all top and bottom cells are covered
  have full1 : ∀ j ∈ Icc (1 : ℤ) ((2 * k + 2 : ℕ) : ℤ), j ∈ shadow (2 * k + 2) (tp k) S := by
    intro j hj
    rw [mem_Icc] at hj
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    obtain ⟨q, hq, hh⟩ := h.cover (1, j) (by simp only [Board, mem_product, mem_Icc]; omega) (by simp)
    have := h.mem hq
    unfold Gue.dist at hh; dsimp only at hh
    rw [mem_shadow]
    exact ⟨hj, q, hq, by unfold tp; rw [abs_le]; omega⟩
  have full2 : ∀ j ∈ Icc (1 : ℤ) ((2 * k + 2 : ℕ) : ℤ), j ∈ shadow (2 * k + 2) (bt k H) S := by
    intro j hj
    rw [mem_Icc] at hj
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
    obtain ⟨q, hq, hh⟩ := h.cover (H, j) (by simp only [Board, mem_product, mem_Icc]; omega) (by simp)
    have := h.mem hq
    unfold Gue.dist at hh; dsimp only at hh
    rw [mem_shadow]
    exact ⟨hj, q, hq, by unfold bt; rw [abs_le]; omega⟩
  -- the columns that neither path reaches
  let M : Finset ℤ := Icc (2 * k + 2 - 2 * t1 + E1) (1 + 2 * t2 - E2)
  have hM1 : ∀ c ∈ A ∪ B, ∀ j ∈ M, ¬ |(c.2 : ℤ) - j| ≤ tp k c.1 ∧ ¬ |(c.2 : ℤ) - j| ≤ bt k H c.1 := by
    intro c hc j hj
    rw [mem_Icc] at hj
    unfold tp bt
    rw [abs_le, abs_le]
    rcases mem_union.1 hc with hc | hc
    · have := hAcol c hc; have := fA c hc; omega
    · have := hBcol c hc; have := fB c hc; omega
  have ht1 : t1 ≤ k := by
    obtain ⟨c, hc⟩ := nA
    have := (fA c hc).2.1; have := h.U_le (hA hc); omega
  have ht2 : t2 ≤ k := by
    obtain ⟨c, hc⟩ := nB
    have := (fB c hc).2.1; have := h.U_le (hB hc); omega
  have hMW : M ⊆ Icc (1 : ℤ) ((2 * k + 2 : ℕ) : ℤ) := by
    intro j hj; rw [mem_Icc] at *; push_cast; omega
  -- a column of `M` reached by `D` is reached by `Q`
  have hred : ∀ f : ℤ → ℤ, (∀ c ∈ A ∪ B, ∀ j ∈ M, ¬ |(c.2 : ℤ) - j| ≤ f c.1) →
      ∀ j ∈ M, j ∈ shadow (2 * k + 2) f D → j ∈ shadow (2 * k + 2) f Q := by
    intro f hf j hj hjD
    obtain ⟨h1, c, hc, h3⟩ := mem_shadow.1 hjD
    rcases mem_union.1 hc with hc | hc
    · exact absurd h3 (hf c hc j hj)
    · exact mem_shadow.2 ⟨h1, c, hc, h3⟩
  set TQ := shadow (2 * k + 2) (tp k) Q with hTQ
  set LQ := shadow (2 * k + 2) (lw k) Q with hLQ
  have hbl : shadow (2 * k + 2) (bt k H) Q ⊆ LQ := by
    intro j hj
    obtain ⟨h1, c, hc, h3⟩ := mem_shadow.1 hj
    refine mem_shadow.2 ⟨h1, c, hc, h3.trans ?_⟩
    unfold bt lw; omega
  have hMsub : M ⊆ (TQ ∩ LQ) ∪ ((shadow (2 * k + 2) (tp k) S \ shadow (2 * k + 2) (tp k) D) ∪
      (shadow (2 * k + 2) (bt k H) S \ shadow (2 * k + 2) (bt k H) D)) := by
    intro j hj
    have i1 := full1 j (hMW hj)
    have i2 := full2 j (hMW hj)
    simp only [mem_union, mem_inter, mem_sdiff]
    by_cases h1 : j ∈ shadow (2 * k + 2) (tp k) D
    · by_cases h2 : j ∈ shadow (2 * k + 2) (bt k H) D
      · exact Or.inl ⟨hred _ (fun c hc j hj => (hM1 c hc j hj).1) j hj h1,
          hbl (hred _ (fun c hc j hj => (hM1 c hc j hj).2) j hj h2)⟩
      · exact Or.inr (Or.inr ⟨i2, h2⟩)
    · exact Or.inr (Or.inl ⟨i1, h1⟩)
  have cM := (card_le_card hMsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have m1 := card_sdiff_add_card_eq_card (shadow_mono (W := 2 * k + 2) (f := tp k) hDS)
  have m2 := card_sdiff_add_card_eq_card (shadow_mono (W := 2 * k + 2) (f := bt k H) hDS)
  have cM' : 2 * t1 + 2 * t2 - 2 * k - E1 - E2 ≤ M.card := by
    rw [Int.card_Icc]; omega
  -- columns whose top and bottom cells are both reached by `Q`
  have hdist : (k : ℤ) + 2 + t2 - (k + 1 - t1) ≤ z.2 - a.2 := by
    have := hAcol a ha; have := hBcol z hz; omega
  rw [abs_le] at hdz
  have hboth : ((TQ ∩ LQ).card : ℤ) ≤ hor w + 2 * ver w - (z.2 - a.2) := by
    have hemp : (∀ c ∈ w.support, c.1 ≤ k + 1) ∨ (∀ c ∈ w.support, k + 2 ≤ c.1) →
        (TQ ∩ LQ).card = 0 := by
      rintro (hh | hh)
      · have : LQ = ∅ := shadow_empty fun c hc => by
          have := hh c (List.mem_toFinset.1 hc); unfold lw; omega
        rw [this, inter_empty, card_empty]
      · have : TQ = ∅ := shadow_empty fun c hc => by
          have := hh c (List.mem_toFinset.1 hc); unfold tp; omega
        rw [this, empty_inter, card_empty]
    rcases path_shadow (W := 2 * k + 2) k hG w with ⟨hh, _⟩ | ⟨hh, _⟩ | hh
    · rw [hemp (Or.inl hh)]; push_cast; omega
    · rw [hemp (Or.inr hh)]; push_cast; omega
    · have hvis : Icc (a.2 : ℤ) z.2 ⊆ TQ ∪ LQ := by
        intro j hj
        rw [mem_Icc] at hj
        obtain ⟨c, hc, e⟩ := columns hG w j hj.1 hj.2
        have := h.mem (hw c hc)
        have hcQ := List.mem_toFinset.2 hc
        rw [mem_union, mem_shadow, mem_shadow]
        by_cases hr : c.1 ≤ k + 1
        · exact Or.inl ⟨by push_cast; omega, c, hcQ, by unfold tp; rw [abs_le]; omega⟩
        · exact Or.inr ⟨by push_cast; omega, c, hcQ, by unfold lw; rw [abs_le]; omega⟩
      have c1 := card_le_card hvis
      rw [Int.card_Icc] at c1
      have c2 := card_union_add_card_inter TQ LQ
      have c3 : TQ.card + LQ.card ≤ 1 + hor w + 2 * ver w := hh
      omega
  omega

/-- The lower bound in the form of versions 1 and 1.1 of the paper; `lower_bound_long` in
`AL/Main.lean` is the sharper form of version 1.2. A connected set of cells on the floor with `H ≥ 2k+2` rows and `2k+2`
columns that covers all cells on the edge of the floor has at least `3H/2 + 1` cells. -/
theorem lower_bound {k H : ℕ} (hH : 2 * k + 2 ≤ H) {S : Finset Cell} (h : Net k H S) :
    3 * H + 2 ≤ 2 * S.card := by
  rcases case1_or h hH with h1 | h2
  · exact h1
  · have := case2 h hH h2
    omega

/-- A layout is a net, so the bound holds for layouts. -/
theorem Net.of_layout {k H : ℕ} {S : Finset Cell} (h : Layout k H (2 * k + 2) S) : Net k H S :=
  ⟨h.sub, h.conn, fun p hp _ => h.cover p hp⟩

/-- The same bound for layouts, rounded up. -/
theorem layout_lower_bound {k H : ℕ} (hH : 2 * k + 2 ≤ H) {S : Finset Cell}
    (h : Layout k H (2 * k + 2) S) : H + (H + 1) / 2 + 1 ≤ S.card := by
  have := lower_bound hH (Net.of_layout h)
  omega

/-- Theorem 1.1 for `H ≤ 4k+2`. For `k ≥ 1` and `2k+2 ≤ H ≤ 4k+2` the least number of aisle cells of a
`k`-deep layout on the floor with `H` rows and `2k+2` columns is `H + ⌈H/2⌉ + 1`. -/
theorem minimum {k H : ℕ} (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) (h2 : H ≤ 4 * k + 2) :
    IsLeast {n | ∃ S, Layout k H (2 * k + 2) S ∧ S.card = n} (H + (H + 1) / 2 + 1) := by
  refine ⟨layout_exists k H hk h1 h2, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact layout_lower_bound h1 hS

/-- On the `6 × 8` floor at most `35` items can be stored two deep, and `35` can be. -/
theorem six_by_eight :
    IsGreatest {n | ∃ S, Layout 2 8 6 S ∧ (Board 8 6 \ S).card = n} 35 := by
  have hc : ∀ S : Finset Cell, Layout 2 8 6 S → (Board 8 6 \ S).card + S.card = 48 := by
    intro S hS
    rw [card_sdiff_add_card_eq_card hS.sub]
    simp [Board]
  have hm := minimum (k := 2) (H := 8) (by omega) (by omega) (by omega)
  constructor
  · obtain ⟨S, hS, h13⟩ := hm.1
    have := hc S hS
    exact ⟨S, hS, by omega⟩
  · rintro n ⟨S, hS, rfl⟩
    have := hm.2 ⟨S, hS, rfl⟩
    have := hc S hS
    omega

end LB

#print axioms LB.lower_bound
#print axioms LB.layout_lower_bound
#print axioms LB.minimum
#print axioms LB.six_by_eight
