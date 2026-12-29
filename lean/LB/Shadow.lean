import LB.Case2

/-! Columns whose top or bottom cell is covered: the counting in Case 2. -/

namespace LB

open Gue Finset

/-- The columns `1..W` in reach of `X`, where a cell in row `r` reaches the columns at most
`f r` away. -/
noncomputable def shadow (W : ℕ) (f : ℤ → ℤ) (X : Finset Cell) : Finset ℤ :=
  @Finset.filter _ (fun j => ∃ c ∈ X, |(c.2 : ℤ) - j| ≤ f c.1) (Classical.decPred _) (Icc 1 (W : ℤ))

variable {W : ℕ} {f : ℤ → ℤ}

lemma mem_shadow {X : Finset Cell} {j : ℤ} : j ∈ shadow W f X ↔
    (1 ≤ j ∧ j ≤ W) ∧ ∃ c ∈ X, |(c.2 : ℤ) - j| ≤ f c.1 := by
  unfold shadow; rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _, mem_Icc]

lemma shadow_mono {X Y : Finset Cell} (h : X ⊆ Y) : shadow W f X ⊆ shadow W f Y := by
  intro j hj; rw [mem_shadow] at *
  obtain ⟨h1, c, hc, h2⟩ := hj; exact ⟨h1, c, h hc, h2⟩

lemma shadow_grow {X : Finset Cell} {c : Cell} (E : Finset ℤ)
    (hE : ∀ j, |(c.2 : ℤ) - j| ≤ f c.1 → j ∈ E ∨ ∃ d ∈ X, |(d.2 : ℤ) - j| ≤ f d.1) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card + E.card := by
  classical
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  rw [mem_union, mem_shadow]
  obtain ⟨h1, d, hd, h2⟩ := mem_shadow.1 hj
  rcases mem_insert.1 hd with rfl | hd
  · rcases hE j h2 with h | h
    · exact Or.inr h
    · exact Or.inl ⟨h1, h⟩
  · exact Or.inl ⟨h1, d, hd, h2⟩

/-- a new cell beside its neighbour in the same row -/
lemma growH {X : Finset Cell} {c d : Cell} (hd : d ∈ X) (h1 : c.1 = d.1)
    (h2 : c.2 + 1 = d.2 ∨ d.2 + 1 = c.2) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card + 1 := by
  rcases h2 with h2 | h2
  · refine shadow_grow {(c.2 : ℤ) - f c.1} fun j hj => ?_
    rw [mem_singleton]
    by_cases h : j = (c.2 : ℤ) - f c.1
    · exact Or.inl h
    · refine Or.inr ⟨d, hd, ?_⟩
      rw [abs_le] at *; rw [← h1]; omega
  · refine shadow_grow {(c.2 : ℤ) + f c.1} fun j hj => ?_
    rw [mem_singleton]
    by_cases h : j = (c.2 : ℤ) + f c.1
    · exact Or.inl h
    · refine Or.inr ⟨d, hd, ?_⟩
      rw [abs_le] at *; rw [← h1]; omega

/-- a new cell above or below its neighbour -/
lemma growV {X : Finset Cell} {c d : Cell} (hd : d ∈ X) (h1 : c.2 = d.2)
    (h2 : f c.1 ≤ f d.1 + 1) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card + 2 := by
  refine (shadow_grow {(c.2 : ℤ) - f c.1, (c.2 : ℤ) + f c.1} fun j hj => ?_).trans
    (Nat.add_le_add_left card_le_two _)
  rw [mem_insert, mem_singleton]
  by_cases h : j = (c.2 : ℤ) - f c.1 ∨ j = (c.2 : ℤ) + f c.1
  · exact Or.inl h
  · refine Or.inr ⟨d, hd, ?_⟩
    rw [abs_le] at *; rw [← h1]; omega

lemma growD {X : Finset Cell} {c d : Cell} (hd : d ∈ X) (h1 : c.2 = d.2) (h2 : f c.1 ≤ f d.1) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card :=
  shadow_grow ∅ fun j hj => Or.inr ⟨d, hd, by rw [abs_le] at *; rw [← h1]; omega⟩

lemma grow0 {X : Finset Cell} {c : Cell} (h2 : f c.1 ≤ 0) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card + 1 :=
  shadow_grow {(c.2 : ℤ)} fun j hj => Or.inl (by rw [abs_le] at *; rw [mem_singleton]; omega)

lemma growN {X : Finset Cell} {c : Cell} (h2 : f c.1 < 0) :
    (shadow W f (insert c X)).card ≤ (shadow W f X).card :=
  shadow_grow ∅ fun j hj => absurd (abs_nonneg ((c.2 : ℤ) - j)) (by omega)

/-- reach of a cell for the top row, for the bottom row, and the larger reach used for `Q` -/
def tp (k : ℕ) (r : ℤ) : ℤ := k + 1 - r
def bt (k H : ℕ) (r : ℤ) : ℤ := r + k - H
def lw (k : ℕ) (r : ℤ) : ℤ := r - (k + 2)

/-- adding cells one after another: at most two new top and bottom cells for each -/
lemma add_cells {k H : ℕ} {S : Finset Cell} (h : Net k H S) (A : Finset Cell) (hA : A ⊆ S)
    (hne : A.Nonempty) :
    (shadow W (tp k) S).card + (shadow W (bt k H) S).card ≤
      (shadow W (tp k) A).card + (shadow W (bt k H) A).card + 2 * (S \ A).card := by
  classical
  induction hn : (S \ A).card generalizing A with
  | zero =>
    have : S ⊆ A := by rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn; exact hn
    rw [subset_antisymm hA this]; omega
  | succ n ih =>
    obtain ⟨q, hq⟩ : (S \ A).Nonempty := card_pos.1 (by omega)
    obtain ⟨p, hp⟩ := hne
    rw [mem_sdiff] at hq
    have key : ∀ q, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b) p q → q ∉ A →
        ∃ d ∈ A, ∃ c ∈ S, c ∉ A ∧ Adj d c := by
      intro q hpq
      induction hpq with
      | refl => exact fun hh => absurd hp hh
      | @tail b c _ hbc ih =>
        intro hc
        by_cases hb : b ∈ A
        · exact ⟨b, hb, c, hbc.2.1, hc, hbc.2.2⟩
        · exact ih hb
    obtain ⟨d, hd, c, hc, hcA, hadj⟩ := key q (h.conn p (hA hp) q hq.1) hq.2
    have hs : (S \ insert c A).card = n := by
      have : S \ insert c A = (S \ A).erase c := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      rw [this, card_erase_of_mem (mem_sdiff.2 ⟨hc, hcA⟩)]; omega
    have := ih (insert c A) (insert_subset hc hA) (insert_nonempty _ _) hs
    rcases adj_iff.1 hadj with ⟨e1, e2⟩ | ⟨e1, e2 | e2⟩
    · have := growH (W := W) (f := tp k) hd e1.symm (by omega)
      have := growH (W := W) (f := bt k H) hd e1.symm (by omega)
      omega
    · have := growD (W := W) (f := tp k) hd e1.symm (by unfold tp; omega)
      have := growV (W := W) (f := bt k H) hd e1.symm (by unfold bt; omega)
      omega
    · have := growV (W := W) (f := tp k) hd e1.symm (by unfold tp; omega)
      have := growD (W := W) (f := bt k H) hd e1.symm (by unfold bt; omega)
      omega

lemma shadow_single {c : Cell} : (shadow W f {c}).card ≤ (2 * f c.1 + 1).toNat := by
  have : shadow W f {c} ⊆ Icc ((c.2 : ℤ) - f c.1) (c.2 + f c.1) := by
    intro j hj
    obtain ⟨_, d, hd, h⟩ := mem_shadow.1 hj
    rw [mem_singleton] at hd; subst hd
    rw [abs_le] at h; rw [mem_Icc]; omega
  refine (card_le_card this).trans ?_
  rw [Int.card_Icc]; omega

lemma shadow_empty {X : Finset Cell} (h : ∀ c ∈ X, f c.1 < 0) : shadow W f X = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨_, c, hc, h'⟩ := mem_shadow.1 hj
  have := h c hc; have := abs_nonneg ((c.2 : ℤ) - j); omega

/-- What a path covers: it stays on one side of the cut between the rows `k+1` and `k+2`, or the
two shadows together have at most `1 + hor + 2 ver` columns. -/
lemma path_shadow (k : ℕ) {G : SimpleGraph Cell} (hG : ∀ a b, G.Adj a b → Adj a b) {p q : Cell}
    (w : G.Walk p q) :
    ((∀ c ∈ w.support, c.1 ≤ k + 1) ∧ ((shadow W (tp k) w.support.toFinset).card : ℤ) ≤
        1 + hor w + 2 * ver w + 2 * tp k p.1) ∨
    ((∀ c ∈ w.support, k + 2 ≤ c.1) ∧ ((shadow W (lw k) w.support.toFinset).card : ℤ) ≤
        1 + hor w + 2 * ver w + 2 * lw k p.1) ∨
    (shadow W (tp k) w.support.toFinset).card + (shadow W (lw k) w.support.toFinset).card ≤
        1 + hor w + 2 * ver w := by
  induction w with
  | @nil a =>
    have e : (SimpleGraph.Walk.nil : G.Walk a a).support.toFinset = {a} := by simp
    rw [e]
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, forall_eq, hor, ver]
    by_cases ha : a.1 ≤ k + 1
    · left
      have := shadow_single (W := W) (f := tp k) (c := a)
      refine ⟨ha, ?_⟩
      unfold tp at *; push_cast; omega
    · right; left
      have := shadow_single (W := W) (f := lw k) (c := a)
      refine ⟨by omega, ?_⟩
      unfold lw at *; push_cast; omega
  | @cons a b c h w ih =>
    have e : (SimpleGraph.Walk.cons h w).support.toFinset = insert a w.support.toFinset := by
      rw [SimpleGraph.Walk.support_cons, List.toFinset_cons]
    have hb : b ∈ w.support.toFinset := List.mem_toFinset.2 w.start_mem_support
    have hb' := w.start_mem_support
    have hall : ∀ P : Cell → Prop, (∀ x ∈ (SimpleGraph.Walk.cons h w).support, P x) ↔
        P a ∧ ∀ x ∈ w.support, P x := by
      intro P; rw [SimpleGraph.Walk.support_cons]; simp
    rw [e, hall, hall]
    set X := w.support.toFinset
    rcases adj_iff.1 (hG _ _ h) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hh : hor (SimpleGraph.Walk.cons h w) = 1 + hor w := by simp [hor, e1]
      have hv : ver (SimpleGraph.Walk.cons h w) = ver w := by simp [ver, e1]
      have g1 := growH (W := W) (f := tp k) hb e1 e2
      have g2 := growH (W := W) (f := lw k) hb e1 e2
      rw [hh, hv, e1]
      rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩ | i
      · left; exact ⟨⟨i1 b hb', i1⟩, by push_cast; omega⟩
      · right; left; exact ⟨⟨i1 b hb', i1⟩, by push_cast; omega⟩
      · right; right
        by_cases ha : a.1 ≤ k + 1
        · have := growN (W := W) (f := lw k) (X := X) (c := a) (by unfold lw; omega)
          omega
        · have := growN (W := W) (f := tp k) (X := X) (c := a) (by unfold tp; omega)
          omega
    · have hne : a.1 ≠ b.1 := by omega
      have hh : hor (SimpleGraph.Walk.cons h w) = hor w := by simp [hor, hne]
      have hv : ver (SimpleGraph.Walk.cons h w) = 1 + ver w := by simp [ver, hne]
      rw [hh, hv]
      have g1 : (shadow W (tp k) (insert a X)).card ≤ (shadow W (tp k) X).card + 2 :=
        growV hb e1 (by unfold tp; omega)
      have g2 : (shadow W (lw k) (insert a X)).card ≤ (shadow W (lw k) X).card + 2 :=
        growV hb e1 (by unfold lw; omega)
      rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩ | i
      · have hb1 := i1 b hb'
        by_cases ha : a.1 ≤ k + 1
        · left; refine ⟨⟨ha, i1⟩, ?_⟩
          rcases e2 with e2 | e2
          · have := growD (W := W) (f := lw k) (c := a) hb e1 (by unfold lw; omega)
            unfold tp at *; push_cast; omega
          · have := growD (W := W) (f := tp k) (c := a) hb e1 (by unfold tp; omega)
            unfold tp at *; push_cast; omega
        · right; right
          have z := shadow_empty (W := W) (f := lw k) (X := X) (fun c hc => by
            have := i1 c (List.mem_toFinset.1 hc); unfold lw; omega)
          have g3 := grow0 (W := W) (f := lw k) (X := X) (c := a) (by unfold lw; omega)
          have g4 := growD (W := W) (f := tp k) (c := a) hb e1 (by unfold tp; omega)
          rw [z, card_empty] at g3
          have : tp k b.1 = 0 := by unfold tp; omega
          omega
      · have hb1 := i1 b hb'
        by_cases ha : k + 2 ≤ a.1
        · right; left; refine ⟨⟨ha, i1⟩, ?_⟩
          rcases e2 with e2 | e2
          · have := growD (W := W) (f := lw k) (c := a) hb e1 (by unfold lw; omega)
            unfold lw at *; push_cast; omega
          · unfold lw at *; push_cast; omega
        · right; right
          have z := shadow_empty (W := W) (f := tp k) (X := X) (fun c hc => by
            have := i1 c (List.mem_toFinset.1 hc); unfold tp; omega)
          have g3 := grow0 (W := W) (f := tp k) (X := X) (c := a) (by unfold tp; omega)
          have g4 := growD (W := W) (f := lw k) (c := a) hb e1 (by unfold lw; omega)
          rw [z, card_empty] at g3
          have : lw k b.1 = 0 := by unfold lw; omega
          omega
      · right; right
        rcases e2 with e2 | e2
        · have := growD (W := W) (f := lw k) (c := a) hb e1 (by unfold lw; omega)
          omega
        · have := growD (W := W) (f := tp k) (c := a) hb e1 (by unfold tp; omega)
          omega

end LB
