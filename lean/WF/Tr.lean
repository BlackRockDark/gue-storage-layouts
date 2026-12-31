import WF.Sample

/-! Edge sets of the grid: joins, exits, acyclic sets, counting. An edge is a cell with a direction:
`(p, true)` joins `p` to the next column, `(p, false)` joins `p` to the next row. -/

namespace WF
open Finset Relation
open scoped Classical

abbrev Edge := Cell × Bool

def tip (e : Edge) : Cell := if e.2 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)

/-- `e` has the ends `u`, `v` -/
def Ends (e : Edge) (u v : Cell) : Prop := (u = e.1 ∧ v = tip e) ∨ (v = e.1 ∧ u = tip e)

lemma Ends.symm {e : Edge} {u v : Cell} (h : Ends e u v) : Ends e v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma Ends.nb {e : Edge} {u v : Cell} (h : Ends e u v) : Nb u v := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  unfold Nb
  cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip]

def Joins (F : Finset Edge) (a b : Cell) : Prop := ReflTransGen (fun u v => ∃ e ∈ F, Ends e u v) a b

lemma Joins.refl (F : Finset Edge) (a : Cell) : Joins F a a := ReflTransGen.refl

lemma Joins.symm {F : Finset Edge} {a b : Cell} (h : Joins F a b) : Joins F b a := by
  unfold Joins at *
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => obtain ⟨e, he, h⟩ := h2; exact ReflTransGen.head ⟨e, he, h.symm⟩ ih

lemma Joins.mono {F F' : Finset Edge} {a b : Cell} (h : Joins F a b) (hs : F ⊆ F') : Joins F' a b :=
  ReflTransGen.mono (fun _ _ ⟨e, he, h⟩ => ⟨e, hs he, h⟩) _ _ h

lemma Joins.trans {F : Finset Edge} {a b c : Cell} (h : Joins F a b) (h' : Joins F b c) : Joins F a c :=
  ReflTransGen.trans h h'

lemma Joins.edge {F : Finset Edge} {e : Edge} (he : e ∈ F) {u v : Cell} (h : Ends e u v) : Joins F u v :=
  ReflTransGen.single ⟨e, he, h⟩

lemma Joins.edge' {F : Finset Edge} {e : Edge} (he : e ∈ F) : Joins F e.1 (tip e) := .edge he (Or.inl ⟨rfl, rfl⟩)

lemma joins_empty {a b : Cell} (h : Joins ∅ a b) : a = b := by
  unfold Joins at h
  induction h with
  | refl => rfl
  | tail _ h2 _ => obtain ⟨e, he, _⟩ := h2; simp at he

/-- the edges with both ends in `A` -/
noncomputable def In (A : Cell → Prop) (F : Finset Edge) : Finset Edge := F.filter (fun e => A e.1 ∧ A (tip e))

lemma mem_In {A : Cell → Prop} {F : Finset Edge} {e : Edge} : e ∈ In A F ↔ e ∈ F ∧ A e.1 ∧ A (tip e) := by simp [In]

lemma In_sub (A : Cell → Prop) (F : Finset Edge) : In A F ⊆ F := filter_subset _ _

lemma Ends.in_iff {e : Edge} {u v : Cell} (h : Ends e u v) (A : Cell → Prop) : (A e.1 ∧ A (tip e)) ↔ (A u ∧ A v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- **Exit lemma.** -/
lemma exit {F : Finset Edge} {a b : Cell} (h : Joins F a b) (A : Cell → Prop) (ha : A a) (hb : ¬ A b) :
    ∃ e ∈ F, ∃ u v, Ends e u v ∧ A u ∧ ¬ A v ∧ Joins (In A F) a u := by
  have : ∀ b, Joins F a b → (∃ e ∈ F, ∃ u v, Ends e u v ∧ A u ∧ ¬ A v ∧ Joins (In A F) a u) ∨ (A b ∧ Joins (In A F) a b) := by
    intro b h
    unfold Joins at h
    induction h with
    | refl => exact Or.inr ⟨ha, .refl _ _⟩
    | @tail c d _ hcd ih =>
      rcases ih with h | ⟨hc, h⟩
      · exact Or.inl h
      · obtain ⟨e, he, hE⟩ := hcd
        by_cases hd : A d
        · exact Or.inr ⟨hd, h.trans (.edge (mem_In.2 ⟨he, (hE.in_iff A).2 ⟨hc, hd⟩⟩) hE)⟩
        · exact Or.inl ⟨e, he, c, d, hE, hc, hd, h⟩
  rcases this b h with h | h
  · exact h
  · exact absurd h.1 hb

/-- the edges of the component of `a` -/
noncomputable def EC (F : Finset Edge) (a : Cell) : Finset Edge := F.filter (fun e => Joins F a e.1)

lemma EC_sub (F : Finset Edge) (a : Cell) : EC F a ⊆ F := filter_subset _ _

lemma mem_EC {F : Finset Edge} {a : Cell} {e : Edge} : e ∈ EC F a ↔ e ∈ F ∧ Joins F a e.1 := by simp [EC]

lemma joins_EC {F : Finset Edge} {a b : Cell} (h : Joins F a b) : Joins (EC F a) a b := by
  have : ∀ b, Joins F a b → Joins (EC F a) a b := by
    intro b h
    unfold Joins at h
    induction h with
    | refl => exact .refl _ _
    | @tail c d h1 h2 ih =>
      obtain ⟨e, he, hE⟩ := h2
      refine ih.trans (.edge (e := e) (mem_EC.2 ⟨he, ?_⟩) hE)
      rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · exact Joins.trans h1 (Joins.edge' he).symm
  exact this b h

/-- the cells joined to `a` -/
noncomputable def cmp (F : Finset Edge) (a : Cell) : Finset Cell := (insert a (F.image Prod.fst ∪ F.image tip)).filter (Joins F a)

lemma mem_cmp {F : Finset Edge} {a b : Cell} : b ∈ cmp F a ↔ Joins F a b := by
  simp only [cmp, mem_filter, mem_insert, mem_union, mem_image, and_iff_right_iff_imp]
  intro h
  rcases ReflTransGen.cases_tail h with h | ⟨c, _, e, he, hE⟩
  · exact Or.inl h
  · rcases hE with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Or.inr (Or.inr ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inl ⟨e, he, rfl⟩)

/-- joins with one more edge -/
lemma use_edge {F : Finset Edge} {e : Edge} {a b : Cell} (h : Joins (insert e F) a b) :
    Joins F a b ∨ ∃ u v, Ends e u v ∧ Joins F a u ∧ Joins F v b := by
  unfold Joins at h
  induction h with
  | refl => exact Or.inl (.refl _ _)
  | @tail c d _ hcd ih =>
    obtain ⟨f, hf, hE⟩ := hcd
    rcases mem_insert.1 hf with rfl | hf
    · rcases ih with h | ⟨u, v, h1, h2, h3⟩
      · exact Or.inr ⟨c, d, hE, h, .refl _ _⟩
      · -- c is one end; the walk came through the edge before
        have : (u = d ∧ v = c) ∨ (u = c ∧ v = d) := by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h2
        · exact Or.inr ⟨u, v, hE, h2, .refl _ _⟩
    · rcases ih with h | ⟨u, v, h1, h2, h3⟩
      · exact Or.inl (h.trans (.edge hf hE))
      · exact Or.inr ⟨u, v, h1, h2, h3.trans (.edge hf hE)⟩

/-- no edge joins two cells that are joined without it -/
def Acy (T : Finset Edge) : Prop := ∀ e ∈ T, ¬ Joins (T.erase e) e.1 (tip e)

lemma Acy.ends {T : Finset Edge} (h : Acy T) {e : Edge} (he : e ∈ T) {u v : Cell} (hE : Ends e u v) : ¬ Joins (T.erase e) u v := by
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h e he
  · exact fun hh => h e he hh.symm

lemma Acy.mono {T F : Finset Edge} (h : Acy T) (hF : F ⊆ T) : Acy F :=
  fun e he hh => h e (hF he) (hh.mono (erase_subset_erase _ hF))

lemma Acy.insert {T : Finset Edge} (h : Acy T) {e : Edge} (he : ¬ Joins T e.1 (tip e)) : Acy (insert e T) := by
  have hn : e ∉ T := fun hh => he (.edge' hh)
  intro f hf hj
  rcases mem_insert.1 hf with rfl | hf
  · rw [erase_insert hn] at hj; exact he hj
  · have hne : e ≠ f := fun hh => hn (hh ▸ hf)
    rw [erase_insert_of_ne hne] at hj
    rcases use_edge hj with hj | ⟨u, v, h1, h2, h3⟩
    · exact h f hf hj
    · have s := erase_subset f T
      have : Joins T u v := (h2.mono s).symm.trans ((Joins.edge' hf).trans (h3.mono s).symm)
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he this
      · exact he this.symm

/-- **Intersection lemma**: in an acyclic set the common part of two joining sets joins. -/
theorem Acy.inter {T F F' : Finset Edge} (h : Acy T) (h1 : F ⊆ T) (h2 : F' ⊆ T) {a b : Cell} (j1 : Joins F a b)
    (j2 : Joins F' a b) : Joins (F ∩ F') a b := by
  by_contra hn
  obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit j1.symm (fun v => ¬ Joins (F ∩ F') a v) hn (by push Not; exact .refl _ _)
  push Not at hv
  have he' : e ∉ F' := fun hh => hu (hv.trans (.edge (mem_inter.2 ⟨he, hh⟩) hE.symm))
  refine h.ends (h1 he) hE ?_
  have s1 : In (fun v => ¬ Joins (F ∩ F') a v) F ⊆ T.erase e := by
    intro f hf
    refine mem_erase.2 ⟨?_, h1 (In_sub _ _ hf)⟩
    rintro rfl
    exact ((hE.in_iff (fun v => ¬ Joins (F ∩ F') a v)).1 (mem_In.1 hf).2).2 hv
  have s2 : F' ⊆ T.erase e := fun f hf => mem_erase.2 ⟨fun hh => he' (hh ▸ hf), h2 hf⟩
  have s3 : F ∩ F' ⊆ T.erase e := inter_subset_right.trans s2
  exact (hj.mono s1).symm.trans ((j2.mono s2).symm.trans (hv.mono s3))

/-- the edges that every joining set must contain -/
noncomputable def Pth (T : Finset Edge) (a b : Cell) : Finset Edge := T.filter (fun e => ¬ Joins (T.erase e) a b)

lemma Pth_sub {T F : Finset Edge} {a b : Cell} (hF : F ⊆ T) (h : Joins F a b) : Pth T a b ⊆ F := by
  intro e he
  by_contra hn
  exact (mem_filter.1 he).2 (h.mono (fun f hf => mem_erase.2 ⟨fun hh => hn (hh ▸ hf), hF hf⟩))

lemma Acy.pth {T : Finset Edge} (h : Acy T) {a b : Cell} (j : Joins T a b) : Joins (Pth T a b) a b := by
  obtain ⟨F, hF, hmin⟩ := exists_min_image (T.powerset.filter (fun F => Joins F a b)) card ⟨T, by simp [j]⟩
  obtain ⟨h1, h2⟩ : F ⊆ T ∧ Joins F a b := by simpa using hF
  refine h2.mono (fun e he => mem_filter.2 ⟨h1 he, fun hh => ?_⟩)
  have h3 := h.inter h1 (erase_subset e T) h2 hh
  have h4 := hmin (F ∩ T.erase e) (by simp only [mem_filter, mem_powerset]; exact ⟨inter_subset_left.trans h1, h3⟩)
  have h5 : F ∩ T.erase e ⊂ F := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun hh2 => ?_⟩
    have : e ∈ F ∩ T.erase e := by rw [hh2]; exact he
    simp at this
  exact absurd (card_lt_card h5) (by omega)

/-- **Growth**: a component is built from its root by adding one cell and one edge at a time. -/
theorem grow {F : Finset Edge} {r : Cell} (P : Finset Cell → Finset Edge → Prop) (h0 : P {r} ∅)
    (hs : ∀ C F' u v e, P C F' → F' ⊆ F → (∀ f ∈ F', f.1 ∈ C ∧ tip f ∈ C) → (∀ w ∈ C, Joins F r w) → u ∈ C → v ∉ C → e ∈ F → e ∉ F' → Ends e u v →
      P (insert v C) (insert e F')) : ∃ F' ⊆ F, P (cmp F r) F' ∧ F'.card + 1 = (cmp F r).card := by
  let Q := ((cmp F r).powerset ×ˢ F.powerset).filter (fun X => r ∈ X.1 ∧ P X.1 X.2 ∧ (∀ f ∈ X.2, f.1 ∈ X.1 ∧ tip f ∈ X.1) ∧ X.2.card + 1 = X.1.card)
  have hQ : Q.Nonempty := ⟨({r}, ∅), by simp [Q, h0, mem_cmp, Joins.refl]⟩
  obtain ⟨⟨C, F'⟩, hX, hmax⟩ := exists_max_image Q (fun X => X.1.card) hQ
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ : (C ⊆ cmp F r ∧ F' ⊆ F) ∧ r ∈ C ∧ P C F' ∧ (∀ f ∈ F', f.1 ∈ C ∧ tip f ∈ C) ∧ F'.card + 1 = C.card := by
    simpa only [Q, mem_filter, mem_product, mem_powerset] using hX
  have : C = cmp F r := by
    refine Subset.antisymm h1 (fun w hw => ?_)
    by_contra hn
    obtain ⟨e, he, u, v, hE, hu, hv, -⟩ := exit (mem_cmp.1 hw) (· ∈ C) h3 hn
    have he' : e ∉ F' := fun hh => hv (((hE.in_iff (· ∈ C)).1 (h5 e hh)).2)
    have := hmax (insert v C, insert e F') (by
      simp only [Q, mem_filter, mem_product, mem_powerset]
      refine ⟨⟨insert_subset (mem_cmp.2 ((mem_cmp.1 (h1 hu)).trans (.edge he hE))) h1, insert_subset he h2⟩, mem_insert_of_mem h3,
        hs C F' u v e h4 h2 h5 (fun w hw => mem_cmp.1 (h1 hw)) hu hv he he' hE, ?_, ?_⟩
      · intro f hf
        rcases mem_insert.1 hf with rfl | hf
        · exact (hE.in_iff (· ∈ insert v C)).2 ⟨mem_insert_of_mem hu, mem_insert_self _ _⟩
        · exact ⟨mem_insert_of_mem (h5 f hf).1, mem_insert_of_mem (h5 f hf).2⟩
      · rw [card_insert_of_notMem he', card_insert_of_notMem hv]; omega)
    simp only [card_insert_of_notMem hv] at this
    omega
  subst this
  exact ⟨F', h2, h4, h6⟩

lemma cmp_card_le (F : Finset Edge) (r : Cell) : (cmp F r).card ≤ F.card + 1 := by
  obtain ⟨F', h1, -, h2⟩ := grow (F := F) (r := r) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  have := card_le_card h1
  omega

/-- an acyclic set has fewer edges than cells -/
theorem Acy.card_lt : ∀ n, ∀ T : Finset Edge, T.card = n → Acy T → ∀ S : Finset Cell, S.Nonempty → (∀ e ∈ T, e.1 ∈ S ∧ tip e ∈ S) → T.card + 1 ≤ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT h S hS hE
    rcases T.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simpa using hS
    set T' := T.erase e with hT'
    set A := S.filter (Joins T' e.1) with hA
    have hc : T'.card + 1 = T.card := card_erase_add_one he
    set F1 := T'.filter (fun f => Joins T' e.1 f.1) with hF1
    set F2 := T'.filter (fun f => ¬ Joins T' e.1 f.1) with hF2
    have hc2 : F1.card + F2.card = T'.card := card_filter_add_card_filter_not _
    have hs1 : F1 ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
    have hs2 : F2 ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
    have a1 := ih F1.card (by omega) F1 rfl (h.mono hs1) A ⟨e.1, mem_filter.2 ⟨(hE e he).1, .refl _ _⟩⟩ (by
      intro f hf
      have := mem_filter.1 hf
      exact ⟨mem_filter.2 ⟨(hE f (hs1 hf)).1, this.2⟩, mem_filter.2 ⟨(hE f (hs1 hf)).2, this.2.trans (.edge' this.1)⟩⟩)
    have a2 := ih F2.card (by omega) F2 rfl (h.mono hs2) (S \ A) ⟨tip e, mem_sdiff.2 ⟨(hE e he).2, fun hh => h e he (mem_filter.1 hh).2⟩⟩ (by
      intro f hf
      have := mem_filter.1 hf
      exact ⟨mem_sdiff.2 ⟨(hE f (hs2 hf)).1, fun hh => this.2 (mem_filter.1 hh).2⟩,
        mem_sdiff.2 ⟨(hE f (hs2 hf)).2, fun hh => this.2 ((mem_filter.1 hh).2.trans (Joins.edge' this.1).symm)⟩⟩)
    have := card_sdiff_add_card_eq_card (filter_subset (Joins T' e.1) S)
    rw [← hA] at this
    omega

/-- a spanning acyclic subset -/
theorem spanning (E : Finset Edge) : ∃ T ⊆ E, Acy T ∧ ∀ e ∈ E, Joins T e.1 (tip e) := by
  obtain ⟨T, hT, hmax⟩ := exists_max_image (E.powerset.filter Acy) card ⟨∅, by simp [Acy]⟩
  obtain ⟨h1, h2⟩ : T ⊆ E ∧ Acy T := by simpa using hT
  refine ⟨T, h1, h2, fun e he => ?_⟩
  by_contra hn
  have := hmax (insert e T) (by simp only [mem_filter, mem_powerset]; exact ⟨insert_subset he h1, h2.insert hn⟩)
  rw [card_insert_of_notMem (fun hh => hn (.edge' hh))] at this
  omega

/-- horizontal and vertical edges -/
noncomputable def hz (F : Finset Edge) : ℤ := (F.filter (fun e => e.2 = true)).card
noncomputable def vt (F : Finset Edge) : ℤ := (F.filter (fun e => e.2 = false)).card
/-- horizontal edges in row `r`, vertical edges at the cut below row `r` -/
noncomputable def hr (F : Finset Edge) (r : ℤ) : ℤ := (F.filter (fun e => e.2 = true ∧ e.1.2 = r)).card
noncomputable def vr (F : Finset Edge) (r : ℤ) : ℤ := (F.filter (fun e => e.2 = false ∧ e.1.2 = r)).card

lemma hz_add_vt (F : Finset Edge) : hz F + vt F = F.card := by
  unfold hz vt
  have := card_filter_add_card_filter_not (s := F) (fun e : Edge => e.2 = true)
  simp only [Bool.not_eq_true] at this
  exact_mod_cast this

lemma hz_mono {F F' : Finset Edge} (h : F ⊆ F') : hz F ≤ hz F' := by
  unfold hz; exact_mod_cast card_le_card (filter_subset_filter _ h)
lemma vt_mono {F F' : Finset Edge} (h : F ⊆ F') : vt F ≤ vt F' := by
  unfold vt; exact_mod_cast card_le_card (filter_subset_filter _ h)
lemma hr_mono {F F' : Finset Edge} (h : F ⊆ F') (r : ℤ) : hr F r ≤ hr F' r := by
  unfold hr; exact_mod_cast card_le_card (filter_subset_filter _ h)
lemma vr_mono {F F' : Finset Edge} (h : F ⊆ F') (r : ℤ) : vr F r ≤ vr F' r := by
  unfold vr; exact_mod_cast card_le_card (filter_subset_filter _ h)
lemma hz_nonneg (F : Finset Edge) : 0 ≤ hz F := by unfold hz; positivity
lemma vt_nonneg (F : Finset Edge) : 0 ≤ vt F := by unfold vt; positivity
lemma hr_nonneg (F : Finset Edge) (r : ℤ) : 0 ≤ hr F r := by unfold hr; positivity
lemma vr_nonneg (F : Finset Edge) (r : ℤ) : 0 ≤ vr F r := by unfold vr; positivity

lemma hz_union {F F' : Finset Edge} (h : Disjoint F F') : hz (F ∪ F') = hz F + hz F' := by
  unfold hz; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; push_cast; rfl
lemma vt_union {F F' : Finset Edge} (h : Disjoint F F') : vt (F ∪ F') = vt F + vt F' := by
  unfold vt; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; push_cast; rfl
lemma vr_union {F F' : Finset Edge} (h : Disjoint F F') (r : ℤ) : vr (F ∪ F') r = vr F r + vr F' r := by
  unfold vr; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; push_cast; rfl

lemma sum_hr (F : Finset Edge) (I : Finset ℤ) (h : ∀ e ∈ F, e.2 = true → e.1.2 ∈ I) : ∑ r ∈ I, hr F r = hz F := by
  unfold hz hr
  rw [card_eq_sum_card_fiberwise (f := fun e : Edge => e.1.2) (t := I) (fun e he => by
    have := mem_filter.1 (mem_coe.1 he); exact h e this.1 this.2)]
  push_cast
  refine sum_congr rfl (fun r _ => ?_)
  rw [filter_filter]

lemma sum_vr (F : Finset Edge) (I : Finset ℤ) (h : ∀ e ∈ F, e.2 = false → e.1.2 ∈ I) : ∑ r ∈ I, vr F r = vt F := by
  unfold vt vr
  rw [card_eq_sum_card_fiberwise (f := fun e : Edge => e.1.2) (t := I) (fun e he => by
    have := mem_filter.1 (mem_coe.1 he); exact h e this.1 this.2)]
  push_cast
  refine sum_congr rfl (fun r _ => ?_)
  rw [filter_filter]

lemma sum_vr_le (F : Finset Edge) (I : Finset ℤ) : ∑ r ∈ I, vr F r ≤ vt F := by
  have h := sum_vr (F.filter (fun e => e.1.2 ∈ I)) I (fun e he _ => (mem_filter.1 he).2)
  have : ∑ r ∈ I, vr F r = ∑ r ∈ I, vr (F.filter (fun e => e.1.2 ∈ I)) r := by
    refine sum_congr rfl (fun r hr => ?_)
    unfold vr; rw [filter_filter]; congr 2; ext e; simp only [mem_filter]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h2 ▸ hr, h1, h2⟩
    · rintro ⟨h0, _, h⟩; exact ⟨h0, h⟩
  rw [this, h]; exact vt_mono (filter_subset _ _)

/-- columns between two joined cells are crossed -/
lemma cross_h {F : Finset Edge} {a b : Cell} (h : Joins F a b) {c : ℤ} (h1 : a.1 ≤ c) (h2 : c < b.1) : ∃ y, ((c, y), true) ∈ F := by
  obtain ⟨⟨⟨x, y⟩, t⟩, he, u, v, hE, hu, hv, -⟩ := exit h (fun p => p.1 ≤ c) h1 (by simpa using h2)
  cases t <;> rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip] at hu hv
  · omega
  · omega
  · have : x = c := by omega
    exact ⟨y, this ▸ he⟩
  · omega

lemma cross_v {F : Finset Edge} {a b : Cell} (h : Joins F a b) {c : ℤ} (h1 : a.2 ≤ c) (h2 : c < b.2) : ∃ x, ((x, c), false) ∈ F := by
  obtain ⟨⟨⟨x, y⟩, t⟩, he, u, v, hE, hu, hv, -⟩ := exit h (fun p => p.2 ≤ c) h1 (by simpa using h2)
  cases t <;> rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip] at hu hv
  · have : y = c := by omega
    exact ⟨x, this ▸ he⟩
  · omega
  · omega
  · omega

lemma hz_ge' {F : Finset Edge} {a b : Cell} (h : Joins F a b) : b.1 - a.1 ≤ hz F := by
  have : Ico a.1 b.1 ⊆ (F.filter (fun e => e.2 = true)).image (fun e => e.1.1) := by
    intro c hc
    rw [mem_Ico] at hc
    obtain ⟨y, hy⟩ := cross_h h hc.1 hc.2
    exact mem_image.2 ⟨_, mem_filter.2 ⟨hy, rfl⟩, rfl⟩
  have := (card_le_card this).trans card_image_le
  rw [Int.card_Ico] at this
  unfold hz; omega

lemma hz_ge {F : Finset Edge} {a b : Cell} (h : Joins F a b) : |b.1 - a.1| ≤ hz F :=
  abs_le.2 ⟨by linarith [hz_ge' h.symm], hz_ge' h⟩

lemma vr_pos {F : Finset Edge} {x r : ℤ} (h : ((x, r), false) ∈ F) : 1 ≤ vr F r := by
  unfold vr
  have : 0 < (F.filter (fun e => e.2 = false ∧ e.1.2 = r)).card := card_pos.2 ⟨_, mem_filter.2 ⟨h, rfl, rfl⟩⟩
  omega

lemma vr_two {F : Finset Edge} {x y r : ℤ} (h : ((x, r), false) ∈ F) (h' : ((y, r), false) ∈ F) (hn : x ≠ y) : 2 ≤ vr F r := by
  unfold vr
  have : 1 < (F.filter (fun e => e.2 = false ∧ e.1.2 = r)).card :=
    one_lt_card.2 ⟨_, mem_filter.2 ⟨h, rfl, rfl⟩, _, mem_filter.2 ⟨h', rfl, rfl⟩, by simpa using hn⟩
  omega

lemma vr_three {F : Finset Edge} {x y z r : ℤ} (h : ((x, r), false) ∈ F) (h' : ((y, r), false) ∈ F) (h'' : ((z, r), false) ∈ F)
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : 3 ≤ vr F r := by
  unfold vr
  have : 2 < (F.filter (fun e => e.2 = false ∧ e.1.2 = r)).card :=
    two_lt_card.2 ⟨_, mem_filter.2 ⟨h, rfl, rfl⟩, _, mem_filter.2 ⟨h', rfl, rfl⟩, _, mem_filter.2 ⟨h'', rfl, rfl⟩, by simpa using h1, by simpa using h2, by simpa using h3⟩
  omega

end WF
