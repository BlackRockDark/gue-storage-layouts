import Mathlib

/-! Gue's storage problem: Fill-and-Rotate is not optimal for any depth k ≥ 2.
Cells are pairs (r, c) with 1 ≤ r ≤ H, 1 ≤ c ≤ W.
Main statements: `layout_exists` (the new layouts), `far_side` and `far_side'` (aisle cells of
Fill-and-Rotate, both orientations), `beaten` and `not_optimal` (the comparison).
The lower bound (Section 5 of the paper) is in the folders `LB` and `AL`; longer and wider floors
(Section 7) are in `AL`. -/

namespace Gue

abbrev Cell := ℕ × ℕ

/-- grid distance -/
def dist (p q : Cell) : ℕ := (p.1 - q.1) + (q.1 - p.1) + ((p.2 - q.2) + (q.2 - p.2))

def Adj (p q : Cell) : Prop := dist p q = 1

def Board (H W : ℕ) : Finset Cell := Finset.Icc 1 H ×ˢ Finset.Icc 1 W

/-- A `k`-deep layout: aisle cells `S` on the board, connected, with a door cell on the edge,
every cell of the board within distance `k` of the aisle. -/
structure Layout (k H W : ℕ) (S : Finset Cell) : Prop where
  sub : S ⊆ Board H W
  door : ∃ p ∈ S, p.1 = 1 ∨ p.1 = H ∨ p.2 = 1 ∨ p.2 = W
  conn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) p q
  cover : ∀ p ∈ Board H W, ∃ q ∈ S, dist p q ≤ k

/-- number of aisle cells marked by lines 9-22 of Algorithm 1 (`l1` columns, `l2` rows left) -/
def tail1 (k l1 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, l2 =>
    if 2 * k + 1 < l2 then l1 + tail1 k l1 fuel (l2 - (2 * k + 1))
    else if k < l2 then l1
    else -- lines 17-21, completed as in Section 2.1 of the manuscript: an aisle of l2 cells,
         -- then an aisle in the last row of the free cells, if there are any
      l2 + (l1 - (k + 1))

/-- lines 3-23 of Algorithm 1; `m'` is the height `m - (k+1)` of the region that is left -/
def loop1 (k m' : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, l1 =>
    if 2 * k + 1 ≤ l1 then m' + loop1 k m' fuel (l1 - (2 * k + 1))
    else if l1 ≤ k then 0
    else tail1 k l1 (m' + 1) (m' - k)

/-- aisle cells used by Fill-and-Rotate on `m` rows and `n` columns, `n` side at the bottom -/
def fillAndRotate (k m n : ℕ) : ℕ :=
  n + (m - (k + 1)) + loop1 k (m - (k + 1)) (n + 1) (n - (k + 1))

theorem far_long (k : ℕ) (hk : 1 ≤ k) : fillAndRotate k (2 * k + 2) (3 * k + 2) = 5 * k + 4 := by
  have e1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  have e2 : 3 * k + 2 - (k + 1) = 2 * k + 1 := by omega
  unfold fillAndRotate
  rw [e1, e2, show 3 * k + 2 + 1 = (3 * k + 1) + 1 + 1 by ring]
  simp only [loop1, le_refl, ite_true, Nat.sub_self]
  have : ¬ (2 * k + 1 ≤ 0) := by omega
  simp [this]; omega

theorem far_short (k : ℕ) (hk : 1 ≤ k) : fillAndRotate k (3 * k + 2) (2 * k + 2) = 5 * k + 4 := by
  have e1 : 3 * k + 2 - (k + 1) = 2 * k + 1 := by omega
  have e2 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  unfold fillAndRotate
  rw [e1, e2]
  have h1 : ¬ (2 * k + 1 ≤ k + 1) := by omega
  have h2 : ¬ (k + 1 ≤ k) := by omega
  have e3 : 2 * k + 1 - k = k + 1 := by omega
  have h3 : ¬ (2 * k + 1 < k + 1) := by omega
  have h4 : k < k + 1 := by omega
  simp only [loop1, h1, h2, ite_false, e3, tail1, h3, h4, ite_true]; omega

/-- Fill-and-Rotate on the floor with sides `2k+2` and `H`, side `H` at the bottom -/
theorem far_side (k H : ℕ) (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) (h2 : H ≤ 4 * k + 2) :
    fillAndRotate k (2 * k + 2) H = if H ≤ 3 * k + 1 then 2 * H - k else H + 2 * k + 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, H = a + 1 := ⟨H - 1, by omega⟩
  have e1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  unfold fillAndRotate
  rw [e1]
  by_cases h : a + 1 ≤ 3 * k + 1
  · have c1 : ¬ (2 * k + 1 ≤ a + 1 - (k + 1)) := by omega
    have c2 : ¬ (a + 1 - (k + 1) ≤ k) := by omega
    have e3 : k + 1 - k = 1 := by omega
    have c3 : ¬ (2 * k + 1 < 1) := by omega
    have c4 : ¬ (k < 1) := by omega
    simp only [loop1, c1, c2, ite_false, e3, tail1, c3, c4, h, ite_true]; omega
  · have c1 : 2 * k + 1 ≤ a + 1 - (k + 1) := by omega
    have c2 : ¬ (2 * k + 1 ≤ a + 1 - (k + 1) - (2 * k + 1)) := by omega
    have c3 : a + 1 - (k + 1) - (2 * k + 1) ≤ k := by omega
    simp only [loop1, c1, c2, c3, ite_true, ite_false, h]; omega

/-- the same floor with the side `2k+2` at the bottom -/
theorem far_side' (k H : ℕ) (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) (h2 : H ≤ 4 * k + 2) :
    fillAndRotate k H (2 * k + 2) = if H ≤ 3 * k + 1 then 2 * H - k else H + 2 * k + 2 := by
  have e2 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  unfold fillAndRotate
  rw [e2]
  have c1 : ¬ (2 * k + 1 ≤ k + 1) := by omega
  have c2 : ¬ (k + 1 ≤ k) := by omega
  have c3 : ¬ (2 * k + 1 < H - (k + 1) - k) := by omega
  by_cases h : H ≤ 3 * k + 1
  · have c4 : ¬ (k < H - (k + 1) - k) := by omega
    simp only [loop1, c1, c2, ite_false, tail1, c3, c4, h, ite_true]; omega
  · have c4 : k < H - (k + 1) - k := by omega
    simp only [loop1, c1, c2, ite_false, tail1, c3, c4, h, ite_true]; omega

/-- the new layout; `h = ⌈H/2⌉` -/
def better (k H h : ℕ) : Finset Cell :=
  (({h - k} : Finset ℕ) ×ˢ Finset.Icc (2 * k + 2 - h) (h + 1)) ∪
  ((Finset.Icc (h - k + 1) H ×ˢ ({k + 1} : Finset ℕ)) ∪
   (({2 * h - k} : Finset ℕ) ×ˢ Finset.Icc (k + 2) (2 * k + 2)))

lemma mem_bar {k H h r c : ℕ} (a : r = h - k) (b : 2 * k + 2 ≤ c + h) (d : c ≤ h + 1) :
    ((r, c) : Cell) ∈ better k H h := by
  simp only [better, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
  left; exact ⟨a, by omega, d⟩

lemma mem_stem {k H h r c : ℕ} (a : h - k + 1 ≤ r) (b : r ≤ H) (d : c = k + 1) :
    ((r, c) : Cell) ∈ better k H h := by
  simp only [better, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
  right; left; exact ⟨⟨by omega, b⟩, d⟩

lemma mem_stub {k H h r c : ℕ} (a : r = 2 * h - k) (b : k + 2 ≤ c) (d : c ≤ 2 * k + 2) :
    ((r, c) : Cell) ∈ better k H h := by
  simp only [better, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
  right; right; exact ⟨a, b, d⟩

lemma mem_better {k H h : ℕ} {p : Cell} : p ∈ better k H h ↔
    (p.1 = h - k ∧ 2 * k + 2 - h ≤ p.2 ∧ p.2 ≤ h + 1) ∨
    ((h - k + 1 ≤ p.1 ∧ p.1 ≤ H) ∧ p.2 = k + 1) ∨
    (p.1 = 2 * h - k ∧ k + 2 ≤ p.2 ∧ p.2 ≤ 2 * k + 2) := by
  simp only [better, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]

theorem card_better (k H h : ℕ) (hk : 1 ≤ k) (h1 : k + 1 ≤ h) (h2 : h ≤ 2 * k + 1)
    (h3 : H ≤ 2 * h) (h4 : 2 * h ≤ H + 1) : (better k H h).card = H + h + 1 := by
  unfold better
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc]; omega
  · rw [Finset.disjoint_left]; rintro ⟨a, b⟩; simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]; omega
  · rw [Finset.disjoint_left]; rintro ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]; omega

/-- walking along a row or a column inside `S` -/
lemma walk_row {S : Finset Cell} {r a : ℕ} : ∀ d, (∀ c, a ≤ c → c ≤ a + d → (r, c) ∈ S) →
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) (r, a) (r, a + d)
  | 0, _ => .refl
  | d + 1, h => (walk_row d fun c h1 h2 => h c h1 (by omega)).tail
      ⟨h _ (by omega) (by omega), h _ (by omega) (by omega), by simp [Adj, dist]; omega⟩

lemma walk_col {S : Finset Cell} {c a : ℕ} : ∀ d, (∀ r, a ≤ r → r ≤ a + d → (r, c) ∈ S) →
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) (a, c) (a + d, c)
  | 0, _ => .refl
  | d + 1, h => (walk_col d fun r h1 h2 => h r h1 (by omega)).tail
      ⟨h _ (by omega) (by omega), h _ (by omega) (by omega), by simp [Adj, dist]; omega⟩

lemma symm_walk {S : Finset Cell} {p q : Cell}
    (h : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) p q) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) q p := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih =>
    obtain ⟨a, b, c⟩ := h2
    refine Relation.ReflTransGen.head ⟨b, a, ?_⟩ ih
    unfold Adj dist at *; omega

theorem layout_better (k H h : ℕ) (hk : 1 ≤ k) (h1 : k + 1 ≤ h) (h2 : h ≤ 2 * k + 1)
    (h3 : H ≤ 2 * h) (h4 : 2 * h ≤ H + 1) : Layout k H (2 * k + 2) (better k H h) := by
  have stem : ∀ r, h - k ≤ r → r ≤ H → Relation.ReflTransGen
      (fun x y => x ∈ better k H h ∧ y ∈ better k H h ∧ Adj x y) (h - k, k + 1) (r, k + 1) := by
    intro r a b
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a
    refine walk_col d fun s hs1 hs2 => ?_
    rcases Nat.eq_or_lt_of_le hs1 with e | e
    · exact mem_bar e.symm (by omega) (by omega)
    · exact mem_stem (by omega) (by omega) rfl
  have key : ∀ p ∈ better k H h, Relation.ReflTransGen
      (fun x y => x ∈ better k H h ∧ y ∈ better k H h ∧ Adj x y) (h - k, k + 1) p := by
    rintro ⟨r, c⟩ hp
    rcases mem_better.1 hp with ⟨a0, a, b⟩ | ⟨⟨a, b⟩, a0⟩ | ⟨a0, a, b⟩
    · dsimp only at a0 a b
      subst a0
      rcases le_total (k + 1) c with hc | hc
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
        exact walk_row d fun s hs1 hs2 => mem_bar rfl (by omega) (by omega)
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hc
        rw [hd]
        exact symm_walk (walk_row d fun s hs1 hs2 => mem_bar rfl (by omega) (by omega))
    · dsimp only at a0 a b
      subst a0
      exact stem r (by omega) b
    · dsimp only at a0 a b
      subst a0
      refine (stem (2 * h - k) (by omega) (by omega)).trans ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ c by omega)
      refine walk_row d fun s hs1 hs2 => ?_
      rcases Nat.eq_or_lt_of_le hs1 with e | e
      · exact mem_stem (by omega) (by omega) e.symm
      · exact mem_stub rfl (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨r, c⟩ hp
    rcases mem_better.1 hp with ⟨a0, a, b⟩ | ⟨⟨a, b⟩, a0⟩ | ⟨a0, a, b⟩ <;> dsimp only at a0 a b <;>
      simp only [Board, Finset.mem_product, Finset.mem_Icc] <;> omega
  · exact ⟨(H, k + 1), mem_stem (by omega) le_rfl rfl, by simp⟩
  · exact fun p hp q hq => (symm_walk (key p hp)).trans (key q hq)
  · rintro ⟨r, c⟩ hp
    simp only [Board, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨r1, r2⟩, c1, c2⟩ := hp
    by_cases hr : h - k ≤ r
    · by_cases hc : c = 2 * k + 2
      · by_cases hr2 : r < 2 * (h - k)
        · exact ⟨(h - k, h + 1), mem_bar rfl (by omega) (by omega), by simp only [dist]; omega⟩
        · exact ⟨(2 * h - k, 2 * k + 2), mem_stub rfl (by omega) (by omega), by simp only [dist]; omega⟩
      · rcases Nat.eq_or_lt_of_le hr with e | e
        · exact ⟨(r, k + 1), mem_bar e.symm (by omega) (by omega), by simp only [dist]; omega⟩
        · exact ⟨(r, k + 1), mem_stem (by omega) r2 rfl, by simp only [dist]; omega⟩
    · by_cases hc : c < 2 * k + 2 - h
      · exact ⟨(h - k, 2 * k + 2 - h), mem_bar rfl (by omega) (by omega), by simp only [dist]; omega⟩
      · by_cases hc2 : h + 1 < c
        · exact ⟨(h - k, h + 1), mem_bar rfl (by omega) (by omega), by simp only [dist]; omega⟩
        · exact ⟨(h - k, c), mem_bar rfl (by omega) (by omega), by simp only [dist]; omega⟩

/-- Proposition 3.1 of the paper for `H ≤ 4k+2`; longer floors: `layout_exists_long`. -/
theorem layout_exists (k H : ℕ) (hk : 1 ≤ k) (h1 : 2 * k + 2 ≤ H) (h2 : H ≤ 4 * k + 2) :
    ∃ S, Layout k H (2 * k + 2) S ∧ S.card = H + (H + 1) / 2 + 1 :=
  ⟨better k H ((H + 1) / 2), layout_better k H _ hk (by omega) (by omega) (by omega) (by omega),
    card_better k H _ hk (by omega) (by omega) (by omega) (by omega)⟩

/-- Fill-and-Rotate is not optimal for any `k ≥ 2`: on the (3k+2) x (2k+2) floor both orientations
use `5k+4` aisle cells, and `5k+4-⌊k/2⌋` are enough. -/
theorem not_optimal (k : ℕ) (hk : 2 ≤ k) :
    fillAndRotate k (2 * k + 2) (3 * k + 2) = 5 * k + 4 ∧
    fillAndRotate k (3 * k + 2) (2 * k + 2) = 5 * k + 4 ∧
    ∃ S, Layout k (3 * k + 2) (2 * k + 2) S ∧ S.card + k / 2 = 5 * k + 4 := by
  refine ⟨far_long k (by omega), far_short k (by omega), ?_⟩
  obtain ⟨S, hS, hc⟩ := layout_exists k (3 * k + 2) (by omega) (by omega) (by omega)
  exact ⟨S, hS, by omega⟩

/-- For `2k+4 ≤ H ≤ 4k` a layout with fewer aisle cells than both results of Fill-and-Rotate exists. -/
theorem beaten (k H : ℕ) (hk : 2 ≤ k) (h1 : 2 * k + 4 ≤ H) (h2 : H ≤ 4 * k) :
    ∃ S, Layout k H (2 * k + 2) S ∧ S.card < fillAndRotate k (2 * k + 2) H ∧
      S.card < fillAndRotate k H (2 * k + 2) := by
  obtain ⟨S, hS, hc⟩ := layout_exists k H (by omega) (by omega) (by omega)
  refine ⟨S, hS, ?_, ?_⟩
  · rw [far_side k H (by omega) (by omega) (by omega)]; split <;> omega
  · rw [far_side' k H (by omega) (by omega) (by omega)]; split <;> omega

#print axioms layout_exists
#print axioms far_side
#print axioms far_side'
#print axioms beaten
#print axioms not_optimal
#eval (fillAndRotate 2 6 8, fillAndRotate 2 8 6, fillAndRotate 1 10 10, fillAndRotate 2 6 7, fillAndRotate 2 7 6)
end Gue
