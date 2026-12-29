import Mathlib

/-! Four points in a connected graph, and the inequality for one component
(Lemma 5.2 of the paper) in an abstract form. -/

namespace LB

variable {V : Type*} [DecidableEq V]

/-- `a` and `b` are joined by edges from `F` -/
def Joins (F : Finset (Sym2 V)) (a b : V) : Prop :=
  Relation.ReflTransGen (fun x y => s(x, y) ∈ F) a b

omit [DecidableEq V] in
lemma Joins.symm {F : Finset (Sym2 V)} {a b : V} (h : Joins F a b) : Joins F b a := by
  unfold Joins at *
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head (by rw [Sym2.eq_swap]; exact h2) ih

omit [DecidableEq V] in
lemma Joins.mono {F F' : Finset (Sym2 V)} {a b : V} (h : Joins F a b) (hs : F ⊆ F') :
    Joins F' a b := Relation.ReflTransGen.mono (fun _ _ h => hs h) _ _ h

omit [DecidableEq V] in
lemma Joins.trans' {F : Finset (Sym2 V)} {a b c : V} (h : Joins F a b) (h' : Joins F b c) :
    Joins F a c := Relation.ReflTransGen.trans h h'

lemma Joins.union {F F' : Finset (Sym2 V)} {a b c : V} (h : Joins F a b) (h' : Joins F' b c) :
    Joins (F ∪ F') a c :=
  (h.mono Finset.subset_union_left).trans' (h'.mono Finset.subset_union_right)

/-- the two ends of the edge have different values of `f` -/
def Mv (f : V → ℤ) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => f x ≠ f y, fun x y => by simp only [ne_eq, eq_comm]⟩

noncomputable instance (f : V → ℤ) : DecidablePred (Mv f) := Classical.decPred _

def lowEnd (f : V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => min (f x) (f y), fun x y => min_comm _ _⟩

omit [DecidableEq V] in
lemma cross {F : Finset (Sym2 V)} (f : V → ℤ) (hf : ∀ x y, s(x, y) ∈ F → |f x - f y| ≤ 1)
    {a b : V} (h : Joins F a b) (t : ℤ) (h1 : f a ≤ t) (h2 : t < f b) :
    ∃ e ∈ F, Mv f e ∧ lowEnd f e = t := by
  unfold Joins at h
  induction h with
  | refl => omega
  | @tail c d _ hcd ih =>
    by_cases hc : t < f c
    · exact ih hc
    · have := hf _ _ hcd
      rw [abs_le] at this
      refine ⟨_, hcd, ?_, ?_⟩
      · simp only [Mv, Sym2.lift_mk]; omega
      · simp only [lowEnd, Sym2.lift_mk]; omega

omit [DecidableEq V] in
lemma count {F : Finset (Sym2 V)} (f : V → ℤ) (hf : ∀ x y, s(x, y) ∈ F → |f x - f y| ≤ 1)
    {a b : V} (h : Joins F a b) : f b - f a ≤ (F.filter (Mv f)).card := by
  have : (Finset.Ico (f a) (f b)) ⊆ (F.filter (Mv f)).image (lowEnd f) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    obtain ⟨e, he, h1, h2⟩ := cross f hf h t ht.1 ht.2
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, h1⟩, h2⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  rw [Int.card_Ico] at this
  omega

/-- walk from `x` until the set `A` is reached -/
lemma reach {E : Finset (Sym2 V)} (A : Finset V) {x z : V} (h : Joins E x z) (hz : z ∈ A) :
    ∃ z' ∈ A, ∃ F ⊆ E, ∃ B : Finset V, Joins F x z' ∧ (∀ e ∈ F, ∃ v ∈ e, v ∉ A) ∧
      (∀ e ∈ F, ∀ v ∈ e, v ∈ B) ∧ (∀ v ∈ B, Joins F x v) := by
  unfold Joins at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨z, hz, ∅, by simp, ∅, .refl, by simp, by simp, by simp⟩
  | @head a c hac _ ih =>
    by_cases ha : a ∈ A
    · exact ⟨a, ha, ∅, by simp, ∅, .refl, by simp, by simp, by simp⟩
    obtain ⟨z', h1, F, h2, B, h3, h4, h5, h6⟩ := ih
    have hs : Joins (insert s(a, c) F) a c := Relation.ReflTransGen.single (by simp)
    refine ⟨z', h1, insert s(a, c) F, ?_, insert a (insert c B), ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hac h2
    · exact hs.trans' (h3.mono (Finset.subset_insert _ _))
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact ⟨a, by simp, ha⟩
      · exact h4 e he
    · intro e he v hv
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp
      · simp [h5 e he v hv]
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact .refl
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hs
      · exact hs.trans' ((h6 v hv).mono (Finset.subset_insert _ _))

lemma toWalk {E : Finset (Sym2 V)} {p q : V} (h : Joins E p q) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable p q := by
  unfold Joins at h
  induction h with
  | refl => exact .refl _
  | @tail b c _ h2 ih =>
    by_cases hbc : b = c
    · exact hbc ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).2 ⟨by exact_mod_cast h2, hbc⟩))

lemma walk_joins {G : SimpleGraph V} {p q : V} (w : G.Walk p q) :
    Joins w.edges.toFinset p q := by
  induction w with
  | nil => exact .refl
  | @cons a b c h w ih =>
    refine Relation.ReflTransGen.head (b := b) (by simp) (ih.mono ?_)
    intro e he
    simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons, Finset.mem_insert]
    exact Or.inr he

lemma walk_split {G : SimpleGraph V} {p q : V} (w : G.Walk p q) (hw : w.IsPath) :
    ∀ z ∈ w.support, ∀ y ∈ w.support,
      ∃ F1 ⊆ w.edges.toFinset, ∃ F2 ⊆ w.edges.toFinset, Disjoint F1 F2 ∧
        ((Joins F1 p z ∧ Joins F2 y q) ∨ (Joins F1 p y ∧ Joins F2 z q)) := by
  induction w with
  | nil =>
    intro z hz y hy
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz hy
    subst hz; subst hy
    exact ⟨∅, by simp, ∅, by simp, by simp, Or.inl ⟨.refl, .refl⟩⟩
  | @cons a b c h w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hw
    obtain ⟨hp, ha⟩ := hw
    have hall : ∀ y ∈ (SimpleGraph.Walk.cons h w).support,
        Joins (SimpleGraph.Walk.cons h w).edges.toFinset y c := by
      intro y hy
      refine (walk_joins ((SimpleGraph.Walk.cons h w).dropUntil y hy)).mono ?_
      intro e he
      rw [List.mem_toFinset] at he ⊢
      exact (SimpleGraph.Walk.isSubwalk_dropUntil _ hy).edges_subset he
    intro z hz y hy
    by_cases h1 : z = a
    · subst h1
      exact ⟨∅, by simp, _, subset_rfl, by simp, Or.inl ⟨.refl, hall y hy⟩⟩
    by_cases h2 : y = a
    · subst h2
      exact ⟨∅, by simp, _, subset_rfl, by simp, Or.inr ⟨.refl, hall z hz⟩⟩
    have hz' : z ∈ w.support := by simpa [h1] using hz
    have hy' : y ∈ w.support := by simpa [h2] using hy
    obtain ⟨F1, s1, F2, s2, hd, hj⟩ := ih hp z hz' y hy'
    have hs : Joins (insert s(a, b) F1) a b := Relation.ReflTransGen.single (by simp)
    have hn : s(a, b) ∉ F2 := fun hh =>
      ha (w.fst_mem_support_of_mem_edges (List.mem_toFinset.1 (s2 hh)))
    refine ⟨insert s(a, b) F1, ?_, F2, ?_, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
      exact Finset.insert_subset_insert _ s1
    · simp only [SimpleGraph.Walk.edges_cons, List.toFinset_cons]
      exact s2.trans (Finset.subset_insert _ _)
    · rw [Finset.disjoint_insert_left]; exact ⟨hn, hd⟩
    · rcases hj with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · exact Or.inl ⟨hs.trans' (j1.mono (Finset.subset_insert _ _)), j2⟩
      · exact Or.inr ⟨hs.trans' (j1.mono (Finset.subset_insert _ _)), j2⟩

/-- Among four points of a connected graph two pairs can be joined by disjoint sets of edges. -/
theorem quartet {E : Finset (Sym2 V)} {p q x y : V} (hpq : Joins E p q) (hx : Joins E x p)
    (hy : Joins E y p) :
    ∃ F1 ⊆ E, ∃ F2 ⊆ E, Disjoint F1 F2 ∧ ((Joins F1 p q ∧ Joins F2 x y) ∨
      (Joins F1 p x ∧ Joins F2 y q) ∨ (Joins F1 p y ∧ Joins F2 x q)) := by
  obtain ⟨w, hw⟩ := (toWalk hpq).exists_isPath
  have hwE : w.edges.toFinset ⊆ E := by
    intro e he
    have := w.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact_mod_cast this.1
  set A := w.support.toFinset with hA
  have hwA : ∀ e ∈ w.edges.toFinset, ∀ v ∈ e, v ∈ A := by
    intro e he v hv
    rw [hA, List.mem_toFinset]
    exact w.mem_support_of_mem_edges (List.mem_toFinset.1 he) hv
  have hpA : p ∈ A := by rw [hA, List.mem_toFinset]; exact w.start_mem_support
  obtain ⟨z, hz, Fx, sx, B, jx, nx, bx, cx⟩ := reach A hx hpA
  obtain ⟨z', hz', Fy, sy, B', jy, ny, _, _⟩ := reach (A ∪ B) hy (Finset.mem_union_left _ hpA)
  have dx : ∀ F ⊆ w.edges.toFinset, Disjoint F Fx := by
    intro F hF
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨v, hv, hn⟩ := nx e h2
    exact hn (hwA e (hF h1) v hv)
  have dy : ∀ F ⊆ w.edges.toFinset ∪ Fx, Disjoint F Fy := by
    intro F hF
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨v, hv, hn⟩ := ny e h2
    rcases Finset.mem_union.1 (hF h1) with h | h
    · exact hn (Finset.mem_union_left _ (hwA e h v hv))
    · exact hn (Finset.mem_union_right _ (bx e h v hv))
  by_cases hB : z' ∈ B
  · refine ⟨_, hwE, Fx ∪ Fy, Finset.union_subset sx sy, ?_, Or.inl ⟨walk_joins w, ?_⟩⟩
    · rw [Finset.disjoint_union_right]
      exact ⟨dx _ subset_rfl, dy _ Finset.subset_union_left⟩
    · exact (cx z' hB).union jy.symm
  have hz'' : z' ∈ A := by
    rcases Finset.mem_union.1 hz' with h | h
    · exact h
    · exact absurd h hB
  obtain ⟨F1, s1, F2, s2, hd, hj⟩ := walk_split w hw z (List.mem_toFinset.1 hz) z'
    (List.mem_toFinset.1 hz'')
  rcases hj with ⟨j1, j2⟩ | ⟨j1, j2⟩
  · refine ⟨F1 ∪ Fx, Finset.union_subset (s1.trans hwE) sx, Fy ∪ F2,
      Finset.union_subset sy (s2.trans hwE), ?_, Or.inr (Or.inl ⟨j1.union jx.symm, jy.union j2⟩)⟩
    rw [Finset.disjoint_union_right, Finset.disjoint_union_left (u := F2)]
    exact ⟨dy _ (Finset.union_subset_union s1 subset_rfl), hd, (dx _ s2).symm⟩
  · refine ⟨F1 ∪ Fy, Finset.union_subset (s1.trans hwE) sy, Fx ∪ F2,
      Finset.union_subset sx (s2.trans hwE), ?_, Or.inr (Or.inr ⟨j1.union jy.symm, jx.union j2⟩)⟩
    rw [Finset.disjoint_union_right, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨dx _ s1, (dy _ Finset.subset_union_right).symm⟩, hd,
      (dy _ (s2.trans Finset.subset_union_left)).symm⟩

/-- A connected graph has a set of edges, one fewer than its vertices, that joins everything. -/
lemma spanning {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} (hG : G.Connected) :
    ∃ E : Finset (Sym2 W), E.card + 1 = Fintype.card W ∧ (∀ e ∈ E, e ∈ G.edgeSet) ∧
      ∀ a b, Joins E a b := by
  classical
  obtain ⟨T, hT, hTree⟩ := hG.exists_isTree_le
  refine ⟨T.edgeFinset, hTree.card_edgeFinset, ?_, ?_⟩
  · intro e he
    exact SimpleGraph.edgeSet_mono hT (SimpleGraph.mem_edgeFinset.1 he)
  · intro a b
    obtain ⟨w⟩ := hTree.connected.preconnected a b
    refine (walk_joins w).mono ?_
    intro e he
    exact SimpleGraph.mem_edgeFinset.2 (w.edges_subset_edgeSet (List.mem_toFinset.1 he))

/-- Lemma 5.2 (and the simple bound (5.3)) for a connected graph with two coordinates. -/
theorem comp_bound {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (row u : W → ℤ)
    (hadj : ∀ a b, G.Adj a b → (|row a - row b| ≤ 1 ∧ u a = u b) ∨ (row a = row b ∧ |u a - u b| ≤ 1))
    (h0 : ∀ a, 0 ≤ u a) {l b : ℤ} {p q : W} (hp : row p - u p ≤ l) (hq : b ≤ row q + u q)
    {x y : W} (hx : u x = 0) (hy : u y = 0) :
    (row x - l ≤ Fintype.card W - 1) ∧ (b - row x ≤ Fintype.card W - 1) ∧
    (row x - row y ≤ Fintype.card W - 1) ∧
    (b - l - u p ≤ Fintype.card W - 1) ∧
    (Fintype.card W - 1 < b - l →
      (b - l) + 2 * (row x - row y) ≤ 2 * ((Fintype.card W : ℤ) - 1)) := by
  classical
  obtain ⟨E, hc, hE, hj⟩ := spanning hG
  have r1 : ∀ F ⊆ E, ∀ a b, s(a, b) ∈ F → |row a - row b| ≤ 1 := by
    intro F hF a b h
    rcases hadj a b (hE _ (hF h)) with h | h
    · exact h.1
    · rw [h.1]; simp
  have u1 : ∀ F ⊆ E, ∀ a b, s(a, b) ∈ F → |u a - u b| ≤ 1 := by
    intro F hF a b h
    rcases hadj a b (hE _ (hF h)) with h | h
    · rw [h.2]; simp
    · exact h.2
  have cr : ∀ F ⊆ E, ∀ a b, Joins F a b → row b - row a ≤ (F.filter (Mv row)).card ∧
      row a - row b ≤ (F.filter (Mv row)).card :=
    fun F hF a b h => ⟨count row (r1 F hF) h, count row (r1 F hF) h.symm⟩
  have cu : ∀ F ⊆ E, ∀ a b, Joins F a b → u b - u a ≤ (F.filter (Mv u)).card ∧
      u a - u b ≤ (F.filter (Mv u)).card :=
    fun F hF a b h => ⟨count u (u1 F hF) h, count u (u1 F hF) h.symm⟩
  have hsum : (E.filter (Mv row)).card + (E.filter (Mv u)).card ≤ E.card := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    · rw [Finset.disjoint_left]
      intro e
      induction e with
      | _ a b =>
        intro h1 h2
        rw [Finset.mem_filter] at h1 h2
        have m1 := h1.2
        have m2 := h2.2
        simp only [Mv, Sym2.lift_mk] at m1 m2
        rcases hadj a b (hE _ h1.1) with h | h
        · exact m2 h.2
        · exact m1 h.1
  have two : ∀ F1 ⊆ E, ∀ F2 ⊆ E, Disjoint F1 F2 → ∀ f : W → ℤ,
      (F1.filter (Mv f)).card + (F2.filter (Mv f)).card ≤ (E.filter (Mv f)).card := by
    intro F1 h1 F2 h2 hd f
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), ← Finset.filter_union]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.union_subset h1 h2))
  have hcard : (Fintype.card W : ℤ) - 1 = E.card := by omega
  rw [hcard]
  have a1 := cr E subset_rfl p x (hj _ _)
  have a2 := cu E subset_rfl p x (hj _ _)
  have a3 := cr E subset_rfl q x (hj _ _)
  have a4 := cu E subset_rfl q x (hj _ _)
  have a5 := cr E subset_rfl y x (hj _ _)
  have a6 := cr E subset_rfl p q (hj _ _)
  have p0 := h0 p
  have q0 := h0 q
  refine ⟨by omega, by omega, by omega, by omega, fun hlt => ?_⟩
  obtain ⟨F1, s1, F2, s2, hd, hq⟩ := quartet (hj p q) (hj x p) (hj y p)
  have t1 := two F1 s1 F2 s2 hd row
  have t2 := two F1 s1 F2 s2 hd u
  rcases hq with ⟨j1, j2⟩ | ⟨j1, j2⟩ | ⟨j1, j2⟩
  · have b1 := cr F1 s1 _ _ j1
    have b2 := cr F2 s2 _ _ j2
    omega
  · have b1 := cu F1 s1 _ _ j1
    have b2 := cu F2 s2 _ _ j2
    omega
  · have b1 := cu F1 s1 _ _ j1
    have b2 := cu F2 s2 _ _ j2
    omega

end LB
