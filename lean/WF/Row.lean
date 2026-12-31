import WF.LR

/-! The cells of one row that are covered by a set of cells. -/

namespace WF
open Finset Relation
open scoped Classical

variable {k : ℕ}

/-- columns covered in row `y` -/
noncomputable def rowN (k : ℕ) (F : Finset Cell) (y : ℤ) : Finset ℤ := ((nbh k F).filter (fun z => z.2 = y)).image Prod.fst

lemma mem_rowN {F : Finset Cell} {x y : ℤ} : x ∈ rowN k F y ↔ ∃ p ∈ F, |p.1 - x| + |p.2 - y| ≤ k := by
  unfold rowN; simp only [mem_image, mem_filter, mem_nbh, ds]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨p, hp, h⟩, rfl⟩, rfl⟩; exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨(x, y), ⟨⟨p, hp, h⟩, rfl⟩, rfl⟩

lemma rowN_card (F : Finset Cell) (y : ℤ) : (rowN k F y).card = ((nbh k F).filter (fun z => z.2 = y)).card := by
  refine card_image_of_injOn ?_
  rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
  simp only [mem_coe, mem_filter] at h h' e
  rw [Prod.mk.injEq]; exact ⟨e, by rw [h.2, h'.2]⟩

lemma rowN_mono {F F' : Finset Cell} (h : F ⊆ F') (y : ℤ) : rowN k F y ⊆ rowN k F' y := by
  intro x hx; rw [mem_rowN] at *; obtain ⟨p, hp, h2⟩ := hx; exact ⟨p, h hp, h2⟩

lemma rowN_insert (v : Cell) (F : Finset Cell) (y : ℤ) : rowN k (insert v F) y = rowN k F y ∪ rowN k {v} y := by
  ext x; simp only [mem_union, mem_rowN, mem_insert, mem_singleton]
  constructor
  · rintro ⟨p, rfl | hp, h⟩
    · exact Or.inr ⟨p, rfl, h⟩
    · exact Or.inl ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, rfl, h⟩)
    · exact ⟨p, Or.inr hp, h⟩
    · exact ⟨p, Or.inl rfl, h⟩

lemma rowN_single (v : Cell) (y : ℤ) : rowN k {v} y = Icc (v.1 - (k - |v.2 - y|)) (v.1 + (k - |v.2 - y|)) := by
  ext x; simp only [mem_rowN, mem_singleton, exists_eq_left, mem_Icc]
  have := abs_le (a := v.1 - x) (b := k - |v.2 - y|)
  constructor
  · intro h; have := this.1 (by omega); omega
  · intro h; have := this.2 (by omega); omega

lemma rowN_single_card (v : Cell) (y : ℤ) : ((rowN k {v} y).card : ℤ) = max (2 * (k - |v.2 - y|) + 1) 0 := by
  rw [rowN_single, Int.card_Icc]; omega

lemma step_card {C : Finset Cell} {u v : Cell} (hu : u ∈ C) (y : ℤ) : (rowN k (insert v C) y).card ≤ (rowN k C y).card + (rowN k {v} y \ rowN k {u} y).card := by
  rw [rowN_insert]
  have : rowN k C y ∪ rowN k {v} y ⊆ rowN k C y ∪ (rowN k {v} y \ rowN k {u} y) := by
    intro x hx; rw [mem_union, mem_sdiff] at *
    by_cases h : x ∈ rowN k {u} y
    · exact Or.inl (rowN_mono (singleton_subset_iff.2 hu) y h)
    · rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx, h⟩
  exact (card_le_card this).trans (card_union_le _ _)

lemma step_h {u v : Cell} (h : u.2 = v.2) (h' : |v.1 - u.1| ≤ 1) (y : ℤ) : (rowN k {v} y \ rowN k {u} y).card ≤ 1 := by
  rw [abs_le] at h'
  rw [rowN_single, rowN_single, h]
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_sdiff, mem_Icc] at ha hb; omega

lemma step_v {u v : Cell} (h : u.1 = v.1) (h' : |v.2 - u.2| ≤ 1) (y : ℤ) : (rowN k {v} y \ rowN k {u} y).card ≤ 2 := by
  have h2 : |u.2 - y| ≤ |v.2 - y| + 1 := by
    have := abs_sub_le u.2 v.2 y; rw [abs_sub_comm u.2 v.2] at this; omega
  have : rowN k {v} y \ rowN k {u} y ⊆ {v.1 - (k - |v.2 - y|), v.1 + (k - |v.2 - y|)} := by
    intro x hx
    rw [rowN_single, rowN_single, h] at hx
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton] at *; omega
  exact (card_le_card this).trans card_le_two

lemma step_away {u v : Cell} (h : u.1 = v.1) (y : ℤ) (h' : |u.2 - y| ≤ |v.2 - y|) : (rowN k {v} y \ rowN k {u} y).card = 0 := by
  rw [card_eq_zero, sdiff_eq_empty_iff_subset, rowN_single, rowN_single, h]
  exact Icc_subset_Icc (by omega) (by omega)

lemma Ends.cases {e : Edge} {u v : Cell} (h : Ends e u v) :
    (e.2 = true ∧ u.2 = v.2 ∧ |v.1 - u.1| ≤ 1) ∨ (e.2 = false ∧ u.1 = v.1 ∧ |v.2 - u.2| ≤ 1) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip]

lemma hz_insert {F : Finset Edge} {e : Edge} (h : e ∉ F) (b : e.2 = true) : hz (insert e F) = hz F + 1 := by
  unfold hz; rw [filter_insert, ite_eq_left b, card_insert_of_notMem (fun hh => h (mem_filter.1 hh).1)]; push_cast; rfl
lemma hz_insert' {F : Finset Edge} {e : Edge} (b : e.2 = false) : hz (insert e F) = hz F := by
  unfold hz; rw [filter_insert, ite_eq_right (by simp [b])]
lemma vt_insert {F : Finset Edge} {e : Edge} (h : e ∉ F) (b : e.2 = false) : vt (insert e F) = vt F + 1 := by
  unfold vt; rw [filter_insert, ite_eq_left b, card_insert_of_notMem (fun hh => h (mem_filter.1 hh).1)]; push_cast; rfl
lemma vt_insert' {F : Finset Edge} {e : Edge} (b : e.2 = true) : vt (insert e F) = vt F := by
  unfold vt; rw [filter_insert, ite_eq_right (by simp [b])]

/-- a component covers in a row at most ..., where `v` is any of its cells -/
theorem cover_far {F : Finset Edge} {r v : Cell} (y : ℤ) (hv : Joins F r v) (hry : r.2 ≤ y) :
    ((rowN k (cmp F r) y).card : ℤ) + 2 * (v.2 - y) ≤ (rowN k {r} y).card + hz F + 2 * vt F := by
  obtain ⟨F', h1, h2, -⟩ := grow (F := F) (r := r) (fun C F' => ∀ v ∈ C, ((rowN k C y).card : ℤ) + 2 * max (v.2 - y) 0 ≤ (rowN k {r} y).card + hz F' + 2 * vt F')
    (by intro v hv; rw [mem_singleton] at hv; subst hv; simp [hz, vt]; omega)
    (by
      intro C F' u v e ih _ _ _ hu hvC _ he hE w hw
      have hs := step_card (k := k) (v := v) hu y
      have hz0 := hz_nonneg F'
      rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
      · have := step_h (k := k) h1 h2 y
        rw [hz_insert he b, vt_insert' b]
        rcases mem_insert.1 hw with rfl | hw
        · have := ih u hu; rw [h1] at this; omega
        · have := ih w hw; omega
      · have h3 := step_v (k := k) h1 h2 y
        rw [hz_insert' b, vt_insert he b]
        rcases mem_insert.1 hw with rfl | hw
        · have h4 := ih u hu
          by_cases h5 : y ≤ u.2 ∧ u.2 ≤ w.2
          · have := step_away (k := k) h1 y (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
            rw [abs_le] at h2; omega
          · rw [abs_le] at h2; omega
        · have := ih w hw; omega)
  have := h2 v (mem_cmp.2 hv)
  have := hz_mono h1
  have := vt_mono h1
  omega

/-- what a branch covers in a row beyond its root -/
theorem cover_branch (F : Finset Edge) (r : Cell) (y : ℤ) : (rowN k (cmp F r) y \ rowN k {r} y).card ≤ 2 * F.card := by
  obtain ⟨F', h1, h2, -⟩ := grow (F := F) (r := r) (fun C F' => (rowN k C y \ rowN k {r} y).card ≤ 2 * F'.card) (by simp)
    (by
      intro C F' u v e ih _ _ _ hu hvC _ he hE
      rw [card_insert_of_notMem he]
      have : rowN k (insert v C) y \ rowN k {r} y ⊆ (rowN k C y \ rowN k {r} y) ∪ (rowN k {v} y \ rowN k {u} y) := by
        intro x hx
        rw [rowN_insert, mem_sdiff, mem_union] at hx
        rw [mem_union, mem_sdiff, mem_sdiff]
        by_cases h : x ∈ rowN k C y
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr ⟨hx.1.resolve_left h, fun hh => h (rowN_mono (singleton_subset_iff.2 hu) y hh)⟩
      have h3 := (card_le_card this).trans (card_union_le _ _)
      have h4 : (rowN k {v} y \ rowN k {u} y).card ≤ 2 := by
        rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
        · exact (step_h h1 h2 y).trans one_le_two
        · exact step_v h1 h2 y
      omega)
  have := card_le_card h1
  omega

/-- the cells covered by a branch and not by its root -/
theorem nbh_branch (F : Finset Edge) (r : Cell) : (nbh k (cmp F r) \ nbh k {r}).card ≤ (2 * k + 1) * F.card := by
  obtain ⟨F', h1, h2, -⟩ := grow (F := F) (r := r) (fun C F' => (nbh k C \ nbh k {r}).card ≤ (2 * k + 1) * F'.card) (by simp)
    (by
      intro C F' u v e ih _ _ _ hu hvC _ he hE
      rw [card_insert_of_notMem he]
      have : nbh k (insert v C) \ nbh k {r} ⊆ (nbh k C \ nbh k {r}) ∪ (ball k v \ ball k u) := by
        intro x hx
        simp only [mem_sdiff, mem_union, mem_nbh, mem_insert, mem_ball] at *
        obtain ⟨⟨p, hp, h⟩, h2⟩ := hx
        by_cases h3 : ∃ p ∈ C, ds p x ≤ k
        · exact Or.inl ⟨h3, h2⟩
        · right
          rcases hp with rfl | hp
          · exact ⟨h, fun hh => h3 ⟨u, hu, hh⟩⟩
          · exact absurd ⟨p, hp, h⟩ h3
      have h3 := (card_le_card this).trans (card_union_le _ _)
      have h4 := new_cells (k := k) hE.nb
      nlinarith)
  have := card_le_card h1
  nlinarith

/-- a connected set all of whose cells are near the row covers an interval of it -/
theorem interval {F : Finset Edge} {r p q : Cell} {y x₀ x₁ x : ℤ} (hp : Joins F r p) (hq : Joins F r q) (hy : ∀ w, Joins F r w → |w.2 - y| ≤ k)
    (h0 : |p.1 - x₀| + |p.2 - y| ≤ k) (h1 : |q.1 - x₁| + |q.2 - y| ≤ k) (a : x₀ ≤ x) (b : x ≤ x₁) : x ∈ rowN k (cmp F r) y := by
  by_contra hn
  have hn' : ∀ w, Joins F r w → (k : ℤ) < |w.1 - x| + |w.2 - y| := by
    intro w hw; by_contra hh; exact hn (mem_rowN.2 ⟨w, mem_cmp.2 hw, by omega⟩)
  obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit (hp.symm.trans hq) (fun w => Joins F r w ∧ w.1 + (k - |w.2 - y|) < x) (by
      refine ⟨hp, ?_⟩
      have := hn' p hp
      have := neg_abs_le (p.1 - x₀)
      have := le_abs_self (p.1 - x₀)
      rcases abs_cases (p.1 - x) with h | h <;> omega)
    (by
      rintro ⟨-, h⟩
      have := hn' q hq
      have := neg_abs_le (q.1 - x₁)
      have := le_abs_self (q.1 - x₁)
      have := abs_nonneg (q.2 - y)
      omega)
  have ju := hu.1
  have jv : Joins F r v := hu.1.trans (.edge he hE)
  have a1 := hn' v jv
  have a2 := hy v jv
  have a3 := hy u ju
  have a4 : ¬ v.1 + (k - |v.2 - y|) < x := fun h => hv ⟨jv, h⟩
  have a5 := hu.2
  have a6 : v.1 - u.1 ≤ 1 := by
    rcases hE.cases with ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact (abs_le.1 h).2
    · omega
  rcases abs_cases (v.1 - x) with h | h <;> omega

/-- horizontal edges near enough to row `y` to matter there -/
noncomputable def hzn (k : ℕ) (F : Finset Edge) (y : ℤ) : ℤ := (F.filter (fun e => e.2 = true ∧ |e.1.2 - y| ≤ k)).card

lemma hzn_nonneg (F : Finset Edge) (y : ℤ) : 0 ≤ hzn k F y := by unfold hzn; positivity
lemma hzn_mono {F F' : Finset Edge} (h : F ⊆ F') (y : ℤ) : hzn k F y ≤ hzn k F' y := by
  unfold hzn; exact_mod_cast card_le_card (filter_subset_filter _ h)
lemma hzn_le_hz (F : Finset Edge) (y : ℤ) : hzn k F y ≤ hz F := by
  unfold hzn hz; exact_mod_cast card_le_card (fun e he => by rw [mem_filter] at *; exact ⟨he.1, he.2.1⟩)
lemma hzn_insert {F : Finset Edge} {e : Edge} {y : ℤ} (h : e ∉ F) (b : e.2 = true) (h2 : |e.1.2 - y| ≤ k) : hzn k (insert e F) y = hzn k F y + 1 := by
  unfold hzn; rw [filter_insert, ite_eq_left ⟨b, h2⟩, card_insert_of_notMem (fun hh => h (mem_filter.1 hh).1)]; push_cast; rfl

lemma step_far {u v : Cell} {y : ℤ} (h : (k : ℤ) < |v.2 - y|) : (rowN k {v} y \ rowN k {u} y).card = 0 := by
  rw [rowN_single v, Icc_eq_empty (by omega)]; simp

lemma ends_row {e : Edge} {u v : Cell} (h : Ends e u v) (b : e.2 = true) : e.1.2 = v.2 := by
  obtain ⟨⟨x, y⟩, t⟩ := e; simp only at b; subst b
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip]

/-- `cover_far`, counting only the horizontal edges near the row -/
theorem cover_far' {F : Finset Edge} {r v : Cell} (y : ℤ) (hv : Joins F r v) (hry : r.2 ≤ y) :
    ((rowN k (cmp F r) y).card : ℤ) + 2 * (v.2 - y) ≤ (rowN k {r} y).card + hzn k F y + 2 * vt F := by
  obtain ⟨F', h1, h2, -⟩ := grow (F := F) (r := r) (fun C F' => ∀ v ∈ C, ((rowN k C y).card : ℤ) + 2 * max (v.2 - y) 0 ≤ (rowN k {r} y).card + hzn k F' y + 2 * vt F')
    (by intro v hv; rw [mem_singleton] at hv; subst hv; simp [hzn, vt]; omega)
    (by
      intro C F' u v e ih _ _ _ hu hvC _ he hE w hw
      have hs := step_card (k := k) (v := v) hu y
      have hz0 := hzn_nonneg (k := k) F' y
      rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
      · have h5 := step_h (k := k) h1 h2 y
        have h6 : ((rowN k {v} y \ rowN k {u} y).card : ℤ) + hzn k F' y ≤ hzn k (insert e F') y := by
          by_cases h7 : |e.1.2 - y| ≤ k
          · rw [hzn_insert he b h7]; omega
          · rw [ends_row hE b] at h7
            rw [step_far (by omega)]; have := hzn_mono (k := k) (subset_insert e F') y; push_cast; omega
        rw [vt_insert' b]
        rcases mem_insert.1 hw with rfl | hw
        · have := ih u hu; rw [h1] at this; omega
        · have := ih w hw; omega
      · have h3 := step_v (k := k) h1 h2 y
        have h6 := hzn_mono (k := k) (subset_insert e F') y
        rw [vt_insert he b]
        rcases mem_insert.1 hw with rfl | hw
        · have h4 := ih u hu
          by_cases h5 : y ≤ u.2 ∧ u.2 ≤ w.2
          · have := step_away (k := k) h1 y (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
            rw [abs_le] at h2; omega
          · rw [abs_le] at h2; omega
        · have := ih w hw; omega)
  have := h2 v (mem_cmp.2 hv)
  have := hzn_mono (k := k) h1 y
  have := vt_mono h1
  omega

theorem cover_branch' (F : Finset Edge) (r : Cell) (y : ℤ) : ((rowN k (cmp F r) y \ rowN k {r} y).card : ℤ) ≤ 2 * (hzn k F y + vt F) := by
  obtain ⟨F', h1, h2, -⟩ := grow (F := F) (r := r) (fun C F' => ((rowN k C y \ rowN k {r} y).card : ℤ) ≤ 2 * (hzn k F' y + vt F')) (by simp [hzn, vt])
    (by
      intro C F' u v e ih _ _ _ hu hvC _ he hE
      have : rowN k (insert v C) y \ rowN k {r} y ⊆ (rowN k C y \ rowN k {r} y) ∪ (rowN k {v} y \ rowN k {u} y) := by
        intro x hx
        rw [rowN_insert, mem_sdiff, mem_union] at hx
        rw [mem_union, mem_sdiff, mem_sdiff]
        by_cases h : x ∈ rowN k C y
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr ⟨hx.1.resolve_left h, fun hh => h (rowN_mono (singleton_subset_iff.2 hu) y hh)⟩
      have h3 := (card_le_card this).trans (card_union_le _ _)
      have h6 := hzn_mono (k := k) (subset_insert e F') y
      rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
      · have h5 := step_h (k := k) h1 h2 y
        rw [vt_insert' b]
        by_cases h7 : |e.1.2 - y| ≤ k
        · rw [hzn_insert he b h7]; omega
        · rw [ends_row hE b] at h7
          rw [step_far (by omega)] at h3; omega
      · have h5 := step_v (k := k) h1 h2 y
        rw [vt_insert he b]; omega)
  have := hzn_mono (k := k) h1 y
  have := vt_mono h1
  omega

/-- a branch that starts out of reach of the row -/
theorem climb (F : Finset Edge) (r : Cell) (y : ℤ) (h : (k : ℤ) < |r.2 - y|) :
    ((rowN k (cmp F r) y).card : ℤ) ≤ max (2 * (F.card - (|r.2 - y| - k)) + 1) 0 := by
  obtain ⟨F', h1, ⟨-, h2⟩, -⟩ := grow (F := F) (r := r)
    (fun C F' => (∀ v ∈ C, |r.2 - y| ≤ F'.card + |v.2 - y|) ∧ ((rowN k C y).card : ℤ) ≤ max (2 * (F'.card - (|r.2 - y| - k)) + 1) 0)
    (by
      refine ⟨fun v hv => by rw [mem_singleton] at hv; subst hv; simp, ?_⟩
      have := rowN_single_card (k := k) r y; omega)
    (by
      intro C F' u v e ⟨ih1, ih2⟩ _ _ _ hu hvC _ he hE
      have hs := step_card (k := k) (v := v) hu y
      have h4 : (rowN k {v} y \ rowN k {u} y).card ≤ 2 := by
        rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
        · exact (step_h h1 h2 y).trans one_le_two
        · exact step_v h1 h2 y
      have h6 : (rowN k {v} y \ rowN k {u} y).card ≤ (rowN k {v} y).card := card_le_card sdiff_subset
      have h7 := rowN_single_card (k := k) v y
      have h5 : |u.2 - y| ≤ 1 + |v.2 - y| := by
        have h8 : |u.2 - v.2| ≤ 1 := by
          rcases hE.cases with ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩
          · rw [h1]; simp
          · rwa [abs_sub_comm]
        have := abs_sub_le u.2 v.2 y; omega
      have h9 := ih1 u hu
      rw [card_insert_of_notMem he]
      refine ⟨?_, by push_cast; omega⟩
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · push_cast; omega
      · have := ih1 w hw; push_cast; omega)
  have := card_le_card h1
  omega

lemma mem_rowN_single {k : ℕ} {v : Cell} {x y : ℤ} : x ∈ rowN k {v} y ↔ |v.1 - x| + |v.2 - y| ≤ k := by simp [mem_rowN]

end WF
