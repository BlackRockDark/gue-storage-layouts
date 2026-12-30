import AL.Thin

/-! The comb: one full column with arms every `2k+1` rows. It gives equality in Theorem 1.5 (a) when
`2k+1` divides the length, and the exact minimum `2n+2k` when the side is `4k+2`. -/

namespace LB

open Gue Finset

/-- column `k+1` and, in the rows `k+1+i(2k+1)`, `i < q`, the cells right of it -/
def comb (k q W : ℕ) : Finset Cell :=
  (Icc 1 (q * (2 * k + 1)) ×ˢ ({k + 1} : Finset ℕ)) ∪
  ((range q).image (fun i => k + 1 + i * (2 * k + 1)) ×ˢ Icc (k + 2) W)

lemma mem_comb {k q W : ℕ} {p : Cell} : p ∈ comb k q W ↔
    ((1 ≤ p.1 ∧ p.1 ≤ q * (2 * k + 1)) ∧ p.2 = k + 1) ∨
    ((∃ i < q, k + 1 + i * (2 * k + 1) = p.1) ∧ k + 2 ≤ p.2 ∧ p.2 ≤ W) := by
  simp only [comb, mem_union, mem_product, mem_Icc, mem_singleton, mem_image, mem_range]

lemma arm_le {k q i : ℕ} (h : i < q) : k + 1 + i * (2 * k + 1) + k ≤ q * (2 * k + 1) := by
  have := Nat.mul_le_mul_right (2 * k + 1) (show i + 1 ≤ q by omega)
  rw [Nat.add_mul] at this; omega

theorem card_comb {k q W : ℕ} (hW : k + 1 ≤ W) : (comb k q W).card = q * (W + k) := by
  unfold comb
  rw [card_union_of_disjoint, card_product, card_product, card_image_of_injective]
  · simp only [Nat.card_Icc, card_singleton, card_range]
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hW
    have : k + 1 + g + 1 - (k + 2) = g := by omega
    rw [this, Nat.add_sub_cancel]; ring
  · intro a b h
    have h' : a * (2 * k + 1) = b * (2 * k + 1) := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h'
  · rw [disjoint_left]; rintro ⟨a, b⟩
    simp only [mem_product, mem_singleton, mem_Icc]; omega

theorem layout_comb {k q W : ℕ} (hq : 1 ≤ q) (hW : k + 1 ≤ W) :
    Layout k (q * (2 * k + 1)) W (comb k q W) := by
  have hH : 2 * k + 1 ≤ q * (2 * k + 1) := Nat.le_mul_of_pos_left _ hq
  have col : ∀ r, 1 ≤ r → r ≤ q * (2 * k + 1) → Relation.ReflTransGen
      (fun x y => x ∈ comb k q W ∧ y ∈ comb k q W ∧ Adj x y) (1, k + 1) (r, k + 1) := by
    intro r a b
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a
    exact walk_col d fun s h1 h2 => mem_comb.2 (.inl ⟨⟨h1, by omega⟩, rfl⟩)
  have key : ∀ p ∈ comb k q W, Relation.ReflTransGen
      (fun x y => x ∈ comb k q W ∧ y ∈ comb k q W ∧ Adj x y) (1, k + 1) p := by
    rintro ⟨r, c⟩ hp
    rcases mem_comb.1 hp with ⟨⟨a, b⟩, e⟩ | ⟨⟨i, hi, e⟩, a, b⟩
    · dsimp only at a b e; subst e; exact col r a b
    · dsimp only at a b e
      have := arm_le (k := k) hi
      refine (col r (by omega) (by omega)).trans ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ c by omega)
      refine walk_row d fun s h1 h2 => ?_
      rcases Nat.eq_or_lt_of_le h1 with e' | e'
      · exact mem_comb.2 (.inl ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, e'.symm⟩)
      · exact mem_comb.2 (.inr ⟨⟨i, hi, e⟩, by dsimp only; omega, by dsimp only; omega⟩)
  refine ⟨?_, ⟨(1, k + 1), mem_comb.2 (.inl ⟨⟨le_rfl, by dsimp only; omega⟩, rfl⟩), by simp⟩,
    fun p hp q hq => (symm_walk (key p hp)).trans (key q hq), ?_⟩
  · rintro ⟨r, c⟩ hp
    rw [mem_board]
    rcases mem_comb.1 hp with ⟨⟨a, b⟩, e⟩ | ⟨⟨i, hi, e⟩, a, b⟩
    · dsimp only at *; omega
    · have := arm_le (k := k) hi
      dsimp only at *; omega
  · rintro ⟨r, c⟩ hp
    rw [mem_board] at hp
    obtain ⟨⟨r1, r2⟩, c1, c2⟩ := hp
    dsimp only at r1 r2 c1 c2
    by_cases hc : c ≤ 2 * k + 1
    · exact ⟨(r, k + 1), mem_comb.2 (.inl ⟨⟨r1, r2⟩, rfl⟩), by simp only [Gue.dist]; omega⟩
    · have h1 := Nat.div_add_mod (r - 1) (2 * k + 1)
      have h2 := Nat.mod_lt (r - 1) (show 0 < 2 * k + 1 by omega)
      have h3 : (r - 1) / (2 * k + 1) < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      rw [Nat.mul_comm] at h1
      refine ⟨(k + 1 + (r - 1) / (2 * k + 1) * (2 * k + 1), c),
        mem_comb.2 (.inr ⟨⟨_, h3, rfl⟩, by dsimp only; omega, c2⟩), ?_⟩
      simp only [Gue.dist]; omega

/-- **Theorem 1.5 (a), equality.** Side `W` between `2k+2` and `3k+2`, length `q(2k+1)`, `q ≥ 2`: the
least number of aisle cells is `q(W+k)`. -/
theorem minimumC {k q W : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) (h1 : 2 * k + 2 ≤ W) (h2 : W ≤ 3 * k + 2) :
    IsLeast {c | ∃ S, Layout k (q * (2 * k + 1)) W S ∧ S.card = c} (q * (W + k)) := by
  refine ⟨⟨_, layout_comb (by omega) (by omega), card_comb (by omega)⟩, ?_⟩
  rintro _ ⟨S, h, rfl⟩
  have h3 : 2 * k + 2 ≤ q * (2 * k + 1) := by
    have := Nat.mul_le_mul_right (2 * k + 1) hq; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
  have := boundC h1 h2 d S (by rw [← hd]; exact Cov.of_layout h)
  rw [← hd] at this
  have h5 : (2 * k + 1) * (q * (W + k)) ≤ (2 * k + 1) * S.card := by
    calc _ = (W + k) * (q * (2 * k + 1)) := by ring
      _ ≤ _ := this
  exact Nat.le_of_mul_le_mul_left h5 (Nat.succ_pos _)

/-- **Theorem 1.5 (b).** One side `4k+2`, the other side any `n ≥ 2k+2`: the least number of aisle
cells is `2n+2k`. -/
theorem minimumE {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    IsLeast {c | ∃ S, Layout k (4 * k + 2) n S ∧ S.card = c} (2 * n + 2 * k) := by
  have e : 4 * k + 2 = 2 * (2 * k + 1) := by ring
  refine ⟨⟨comb k 2 n, ?_, ?_⟩, ?_⟩
  · rw [e]; exact layout_comb (by omega) (by omega)
  · rw [card_comb (by omega)]; ring
  rintro _ ⟨S, h, rfl⟩
  have hc := Cov.of_layout h
  by_cases h2 : n ≤ 3 * k + 2
  · have := (minimumC hk le_rfl hn h2).2 ⟨S, by rw [← e]; exact h, rfl⟩
    omega
  · by_cases h3 : n ≤ 4 * k + 2
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * k + 2 ≤ n by omega)
      have hj : j ≤ k := by omega
      have e4 : 3 * k + 2 + j + (k - j) = 4 * k + 2 := by omega
      have := boundD j hj (k - j) S (by rw [e4]; exact hc)
      omega
    · obtain ⟨hs, es⟩ := hc.swap
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 4 * k + 2 ≤ n by omega)
      have := boundD k le_rfl d (S.image Prod.swap) (by
        rw [show 3 * k + 2 + k = 4 * k + 2 by omega]; exact hs)
      omega

end LB

#print axioms LB.minimumC
#print axioms LB.minimumE
