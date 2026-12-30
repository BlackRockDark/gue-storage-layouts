import LB.Main
import AL.Case1

/-! Floors with sides `2k+2` and `H`, for every `H ≥ 2k+2`: the least number of aisle cells of a
`k`-deep layout is `⌈(3k+2)H/(2k+1)⌉`. -/

namespace LB

open Gue Finset

/-- **Proposition 5.1.** The lower bound: `(2k+1)|S| ≥ (3k+2)H` for every connected set that covers the edge cells. -/
theorem lower_bound_long {k H : ℕ} (hH : 2 * k + 2 ≤ H) {S : Finset Cell} (h : Net k H S) :
    (3 * k + 2) * H ≤ (2 * k + 1) * S.card := by
  rcases case1_or_long h hH with h1 | h2
  · exact h1
  · have h3 := case2 h hH h2
    have h4 : (2 * k + 1) * (2 * H) ≤ (2 * k + 1) * (S.card + k) := Nat.mul_le_mul_left _ h3
    have h5 : k * (2 * k + 1) ≤ k * H := Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-- `2k+1` more rows with `3k+2` more aisle cells: the long aisle goes on, and one arm is added -/
def more (k H : ℕ) : Finset Cell :=
  (Icc (H + 1) (H + (2 * k + 1)) ×ˢ ({k + 1} : Finset ℕ)) ∪
  (({H + k + 1} : Finset ℕ) ×ˢ Icc (k + 2) (2 * k + 2))

lemma mem_more {k H : ℕ} {p : Cell} : p ∈ more k H ↔
    ((H + 1 ≤ p.1 ∧ p.1 ≤ H + (2 * k + 1)) ∧ p.2 = k + 1) ∨
    (p.1 = H + k + 1 ∧ k + 2 ≤ p.2 ∧ p.2 ≤ 2 * k + 2) := by
  simp only [more, mem_union, mem_product, mem_singleton, mem_Icc]

lemma wider {S T : Finset Cell} (hST : S ⊆ T) {p q : Cell}
    (h : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) p q) :
    Relation.ReflTransGen (fun x y => x ∈ T ∧ y ∈ T ∧ Adj x y) p q := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact ih.tail ⟨hST h2.1, hST h2.2.1, h2.2.2⟩

theorem extend {k H : ℕ} {S : Finset Cell} (h : Layout k H (2 * k + 2) S) (hd : (H, k + 1) ∈ S) :
    Layout k (H + (2 * k + 1)) (2 * k + 2) (S ∪ more k H) ∧
      (H + (2 * k + 1), k + 1) ∈ S ∪ more k H ∧ (S ∪ more k H).card = S.card + (3 * k + 2) := by
  have hb : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ H ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 * k + 2 := by
    intro p hp
    have := h.sub hp
    simp only [Board, mem_product, mem_Icc] at this
    omega
  have hm : ∀ r, H ≤ r → r ≤ H + (2 * k + 1) → (r, k + 1) ∈ S ∪ more k H := by
    intro r h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact mem_union_left _ hd
    · exact mem_union_right _ (mem_more.2 (Or.inl ⟨⟨by simp only; omega, h2⟩, rfl⟩))
  have harm : ∀ c, k + 1 ≤ c → c ≤ 2 * k + 2 → (H + k + 1, c) ∈ S ∪ more k H := by
    intro c h1 h2
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact hm _ (by omega) (by omega)
    · exact mem_union_right _ (mem_more.2 (Or.inr ⟨rfl, by simp only; omega, h2⟩))
  have stem : ∀ r, H ≤ r → r ≤ H + (2 * k + 1) → Relation.ReflTransGen
      (fun x y => x ∈ S ∪ more k H ∧ y ∈ S ∪ more k H ∧ Adj x y) (H, k + 1) (r, k + 1) := by
    intro r a b
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a
    exact walk_col d fun s hs1 hs2 => hm s (by omega) (by omega)
  have key : ∀ p ∈ S ∪ more k H, Relation.ReflTransGen
      (fun x y => x ∈ S ∪ more k H ∧ y ∈ S ∪ more k H ∧ Adj x y) (H, k + 1) p := by
    rintro ⟨r, c⟩ hp
    rcases mem_union.1 hp with hp | hp
    · exact wider subset_union_left (h.conn _ hd _ hp)
    · rcases mem_more.1 hp with ⟨⟨a, b⟩, a0⟩ | ⟨a0, a, b⟩ <;> dsimp only at a0 a b <;> subst a0
      · exact stem r (by omega) b
      · refine (stem (H + k + 1) (by omega) (by omega)).trans ?_
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ c by omega)
        exact walk_row d fun s hs1 hs2 => harm s hs1 (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hm _ (by omega) le_rfl, ?_⟩
  · rintro ⟨r, c⟩ hp
    simp only [Board, mem_product, mem_Icc]
    rcases mem_union.1 hp with hp | hp
    · have := hb _ hp; dsimp only at this; omega
    · rcases mem_more.1 hp with ⟨⟨a, b⟩, a0⟩ | ⟨a0, a, b⟩ <;> dsimp only at a0 a b <;> omega
  · exact ⟨_, hm (H + (2 * k + 1)) (by omega) le_rfl, by simp⟩
  · exact fun p hp q hq => (symm_walk (key p hp)).trans (key q hq)
  · rintro ⟨r, c⟩ hp
    simp only [Board, mem_product, mem_Icc] at hp
    by_cases hr : r ≤ H
    · obtain ⟨q, hq, hh⟩ := h.cover (r, c) (by simp only [Board, mem_product, mem_Icc]; omega)
      exact ⟨q, mem_union_left _ hq, hh⟩
    · by_cases hc : c = 2 * k + 2
      · exact ⟨_, harm (2 * k + 2) (by omega) le_rfl, by simp only [Gue.dist]; omega⟩
      · exact ⟨_, hm r (by omega) (by omega), by simp only [Gue.dist]; omega⟩
  · rw [card_union_of_disjoint, more, card_union_of_disjoint]
    · simp only [card_product, card_singleton, Nat.card_Icc]; omega
    · rw [disjoint_left]; rintro ⟨a, b⟩
      simp only [mem_product, mem_singleton, mem_Icc]; omega
    · rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
      have := hb _ h1
      have := mem_more.1 h2
      dsimp only at *; omega

/-- **Proposition 3.1.** Layouts with `⌈(3k+2)H/(2k+1)⌉` aisle cells, for every `H ≥ 2k+2` -/
theorem layout_exists_long (k : ℕ) (hk : 1 ≤ k) : ∀ H, 2 * k + 2 ≤ H →
    ∃ S, Layout k H (2 * k + 2) S ∧ (H, k + 1) ∈ S ∧
      S.card = ((3 * k + 2) * H + 2 * k) / (2 * k + 1) := by
  intro H
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    intro h1
    by_cases h2 : H ≤ 4 * k + 2
    · refine ⟨better k H ((H + 1) / 2), layout_better k H _ hk (by omega) (by omega) (by omega)
        (by omega), mem_stem (by omega) le_rfl rfl, ?_⟩
      rw [card_better k H _ hk (by omega) (by omega) (by omega) (by omega)]
      symm
      rw [Nat.div_eq_iff (by omega)]
      rcases Nat.even_or_odd' H with ⟨a, rfl | rfl⟩
      · have e : (2 * a + 1) / 2 = a := by omega
        rw [e]; exact ⟨by nlinarith, Nat.le_sub_one_of_lt (by nlinarith)⟩
      · have e : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        rw [e]; exact ⟨by nlinarith, Nat.le_sub_one_of_lt (by nlinarith)⟩
    · obtain ⟨S, hS, hd, hc⟩ := ih (H - (2 * k + 1)) (by omega) (by omega)
      obtain ⟨a1, a2, a3⟩ := extend hS hd
      rw [Nat.sub_add_cancel (by omega)] at a1 a2
      refine ⟨_, a1, a2, ?_⟩
      rw [a3, hc]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k + 1 ≤ H by omega)
      rw [Nat.add_sub_cancel_left, show (3 * k + 2) * (2 * k + 1 + d) + 2 * k =
        (3 * k + 2) * d + 2 * k + (3 * k + 2) * (2 * k + 1) by ring, Nat.add_mul_div_right _ _ (by omega)]

/-- **Theorem 1.1.** The exact minimum on every floor with a side `2k+2`. For `k ≥ 1` and `H ≥ 2k+2` the least
number of aisle cells of a `k`-deep layout with `H` rows and `2k+2` columns is
`⌈(3k+2)H/(2k+1)⌉`. -/
theorem minimum_long {k H : ℕ} (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) :
    IsLeast {n | ∃ S, Layout k H (2 * k + 2) S ∧ S.card = n}
      (((3 * k + 2) * H + 2 * k) / (2 * k + 1)) := by
  constructor
  · obtain ⟨S, hS, _, hc⟩ := layout_exists_long k hk H h1
    exact ⟨S, hS, hc⟩
  · rintro n ⟨S, hS, rfl⟩
    have := lower_bound_long h1 (Net.of_layout hS)
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega

end LB

#print axioms LB.lower_bound_long
#print axioms LB.layout_exists_long
#print axioms LB.minimum_long
