import WF.Exc

/-! Cutting a tree into small pieces, and a theorem (`theoremJ`, not used in the paper): cuts with a witness are paid for by the excess. -/

namespace WF

/-- `ex` is supermodular -/
lemma ex_super {k : ℕ} (X Y : Finset Cell) : ex k X + ex k Y ≤ ex k (X ∪ Y) + ex k (X ∩ Y) := by
  have a := Finset.card_union_add_card_inter X Y
  have b := Finset.card_union_add_card_inter (nbh k X) (nbh k Y)
  have c : nbh k (X ∪ Y) = nbh k X ∪ nbh k Y := by unfold nbh; exact Finset.union_biUnion
  have d : (nbh k (X ∩ Y)).card ≤ (nbh k X ∩ nbh k Y).card := by
    apply Finset.card_le_card
    intro z hz
    obtain ⟨p, hp, h⟩ := mem_nbh.1 hz
    rw [Finset.mem_inter] at hp
    exact Finset.mem_inter.2 ⟨mem_nbh.2 ⟨p, hp.1, h⟩, mem_nbh.2 ⟨p, hp.2, h⟩⟩
  have a' : ((X ∪ Y).card : ℤ) + (X ∩ Y).card = X.card + Y.card := by exact_mod_cast a
  have b' : ((nbh k X ∪ nbh k Y).card : ℤ) + (nbh k X ∩ nbh k Y).card = (nbh k X).card + (nbh k Y).card := by exact_mod_cast b
  have d' : ((nbh k (X ∩ Y)).card : ℤ) ≤ (nbh k X ∩ nbh k Y).card := by exact_mod_cast d
  unfold ex; rw [c]
  have := congrArg (fun z : ℤ => (2 * (k : ℤ) + 1) * z) a'
  simp only [mul_add] at this
  linarith

lemma ex_single {k : ℕ} (p : Cell) : ex k {p} = 0 := by
  unfold ex nbh
  rw [Finset.singleton_biUnion, ball_card, Finset.card_singleton]; push_cast; ring

lemma ex_leaf {k : ℕ} {F : Finset Cell} {u v : Cell} (hu : u ∈ F) (hv : v ∉ F) (h : Nb u v) : ex k F ≤ ex k (insert v F) := by
  have := ex_step (k := k) hu hv h ∅ (by simp); simpa using this

lemma Grown.ex_nonneg {k : ℕ} {F : Finset Cell} (h : Grown F) : 0 ≤ ex k F := by
  induction h with
  | single p => rw [ex_single]
  | leaf hF u v hu hv h ih => exact ih.trans (ex_leaf hu hv h)

/-- two trees with a common cell -/
lemma Grown.union {Y : Finset Cell} (hY : Grown Y) : ∀ X, Grown X → (X ∩ Y).Nonempty → Grown (X ∪ Y) := by
  induction hY with
  | single p =>
    intro X hX ⟨q, hq⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hq
    rw [Finset.union_eq_left.2 (by rw [Finset.singleton_subset_iff]; exact hq.2 ▸ hq.1)]; exact hX
  | @leaf Y hY u v hu hv h ih =>
    have add : ∀ X, Grown X → u ∈ X → Grown (insert v X) := by
      intro X hX huX
      by_cases c : v ∈ X
      · rw [Finset.insert_eq_of_mem c]; exact hX
      · exact .leaf hX u v huX c h
    intro X hX hne
    by_cases c : (X ∩ Y).Nonempty
    · rw [Finset.union_insert]; exact add _ (ih X hX c) (Finset.mem_union_right _ hu)
    · obtain ⟨q, hq⟩ := hne
      rw [Finset.mem_inter, Finset.mem_insert] at hq
      have hvX : v ∈ X := by
        rcases hq.2 with e | e
        · exact e ▸ hq.1
        · exact absurd ⟨q, Finset.mem_inter.2 ⟨hq.1, e⟩⟩ c
      have huX : u ∉ X := fun e => c ⟨u, Finset.mem_inter.2 ⟨e, hu⟩⟩
      have := ih _ (.leaf hX v u hvX huX h.symm) ⟨u, by simp [hu]⟩
      have e : insert u X ∪ Y = X ∪ insert v Y := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((e | e) | e)
          · right; right; exact e ▸ hu
          · left; exact e
          · right; right; exact e
        · rintro (e | e | e)
          · left; right; exact e
          · left; right; exact e ▸ hvX
          · right; exact e
      rwa [e] at this

/-- split at the root -/
lemma Grown.split {V : Finset Cell} (hV : Grown V) : ∀ o ∈ V, V ≠ {o} →
    ∃ A C, Grown A ∧ Grown C ∧ Disjoint A C ∧ A ∪ C = V ∧ o ∈ A ∧ ∃ c ∈ C, Nb o c := by
  induction hV with
  | single p => intro o ho h; rw [Finset.mem_singleton] at ho; exact absurd (by rw [ho]) h
  | @leaf F hF u v hu hv h ih =>
    intro o ho _
    by_cases ov : o = v
    · subst ov
      exact ⟨{o}, F, .single o, hF, by simpa using hv, by simp, by simp, u, hu, h.symm⟩
    have hoF : o ∈ F := (Finset.mem_insert.1 ho).resolve_left ov
    by_cases e : F = {o}
    · subst e
      rw [Finset.mem_singleton] at hu; subst hu
      exact ⟨{u}, {v}, .single u, .single v, by simpa using ov, by rw [Finset.union_comm]; rfl, by simp, v, by simp, h⟩
    obtain ⟨A, C, hA, hC, dj, un, oA, c, cC, hc⟩ := ih o hoF e
    have vA : v ∉ A := fun e => hv (un ▸ Finset.mem_union_left _ e)
    have vC : v ∉ C := fun e => hv (un ▸ Finset.mem_union_right _ e)
    rw [← un] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact ⟨insert v A, C, .leaf hA u v hu vA h, hC, by rw [Finset.disjoint_insert_left]; exact ⟨vC, dj⟩, by rw [Finset.insert_union, un],
        Finset.mem_insert_of_mem oA, c, cC, hc⟩
    · exact ⟨A, insert v C, hA, .leaf hC u v hu vC h, by rw [Finset.disjoint_insert_right]; exact ⟨vA, dj⟩, by rw [Finset.union_insert, un],
        oA, c, Finset.mem_insert_of_mem cC, hc⟩

/-- a tree with total deficit below `k` -/
def Small (k : ℕ) (F : Finset Cell) : Prop := Grown F ∧ ∃ d1 d2, Dfc true F d1 ∧ Dfc false F d2 ∧ d1 + d2 < k

lemma small_single {k : ℕ} (hk : 1 ≤ k) (p : Cell) : Small k {p} :=
  ⟨.single p, 0, 0, dfc_single _ p, dfc_single _ p, by omega⟩

lemma big_ex {k : ℕ} {F : Finset Cell} (hF : Grown F) (h : ¬ Small k F) : (k : ℤ) * (k + 1) ≤ 2 * ex k F := by
  obtain ⟨d1, _, h1⟩ := hF.dfc (s := true); obtain ⟨d2, _, h2⟩ := hF.dfc (s := false)
  have : (k : ℤ) ≤ d1 + d2 := by
    by_contra c; push Not at c; exact h ⟨hF, d1, d2, h1, h2, c⟩
  have := repetition (k := k) hF d1 d2 h1 h2 k (by omega) le_rfl this
  linarith

/-- the union of a list of sets -/
def Un (L : List (Finset Cell)) : Finset Cell := L.foldr (· ∪ ·) ∅

lemma mem_Un {L : List (Finset Cell)} {z : Cell} : z ∈ Un L ↔ ∃ P ∈ L, z ∈ P := by
  unfold Un; induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- **Decomposition**: a small rest containing the root, and `≤ 2s` small pieces, where every pair is paid `k(k+1)/2`. -/
theorem decomp {k : ℕ} (hk : 1 ≤ k) : ∀ n, ∀ V : Finset Cell, V.card = n → Grown V → ∀ o ∈ V,
    ∃ R : Finset Cell, ∃ L : List (Finset Cell), ∃ s : ℕ, Small k R ∧ o ∈ R ∧ R ⊆ V ∧ (∀ P ∈ L, Small k P ∧ P ⊆ V) ∧
      (∀ z ∈ V, z ∈ R ∨ ∃ P ∈ L, z ∈ P) ∧ L.length ≤ 2 * s ∧
      (s : ℤ) * (k * (k + 1)) ≤ 2 * (ex k V - ex k R) ∧ (L.map (ex k)).sum ≤ ex k V - ex k R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hn hV o ho
  by_cases hs : V = {o}
  · subst hs
    exact ⟨{o}, [], 0, small_single hk o, by simp, subset_rfl, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨A, C, hA, hC, dj, un, oA, c, cC, hc⟩ := hV.split o ho hs
  have cardV : A.card + C.card = V.card := by rw [← un, Finset.card_union_of_disjoint dj]
  have pA : 0 < A.card := Finset.card_pos.2 ⟨o, oA⟩
  have pC : 0 < C.card := Finset.card_pos.2 ⟨c, cC⟩
  have AV : A ⊆ V := un ▸ Finset.subset_union_left
  have CV : C ⊆ V := un ▸ Finset.subset_union_right
  obtain ⟨RA, LA, sA, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih A.card (by omega) A rfl hA o oA
  obtain ⟨RC, LC, sC, c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih C.card (by omega) C rfl hC c cC
  have oC : o ∉ C := fun e => Finset.disjoint_left.1 dj oA e
  have oRC : o ∉ RC := fun e => oC (c3 e)
  have hW : Grown (insert o RC) := .leaf c1.1 c o c2 oRC hc.symm
  have hU : Grown (RA ∪ insert o RC) := hW.union RA a1.1 ⟨o, by simp [a2]⟩
  have WV : insert o RC ⊆ V := Finset.insert_subset ho (c3.trans CV)
  have m1 : ex k RC ≤ ex k (insert o RC) := ex_leaf c2 oRC hc.symm
  -- the three uses of supermodularity
  have disj : ∀ z, z ∈ A → z ∈ C → False := fun z h h' => Finset.disjoint_left.1 dj h h'
  have i1 : ex k C + ex k (insert o RC) ≤ ex k (insert o C) + ex k RC := by
    have := ex_super (k := k) C (insert o RC)
    have e1 : C ∪ insert o RC = insert o C := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h | h); exacts [Or.inr h, Or.inl h, Or.inr (c3 h)]
      · rintro (h | h); exacts [Or.inr (Or.inl h), Or.inl h]
    have e2 : C ∩ insert o RC = RC := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨h, h' | h'⟩; exacts [absurd (h' ▸ h) oC, h']
      · intro h; exact ⟨c3 h, Or.inr h⟩
    rwa [e1, e2] at this
  have i2 : ex k (A ∪ insert o RC) + ex k (insert o C) ≤ ex k V + ex k (insert o RC) := by
    have := ex_super (k := k) (A ∪ insert o RC) (insert o C)
    have e1 : (A ∪ insert o RC) ∪ insert o C = V := by
      rw [← un]; ext z; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ((h | h | h) | h | h)
        exacts [Or.inl h, Or.inl (h ▸ oA), Or.inr (c3 h), Or.inl (h ▸ oA), Or.inr h]
      · rintro (h | h); exacts [Or.inl (Or.inl h), Or.inr (Or.inr h)]
    have e2 : (A ∪ insert o RC) ∩ insert o C = insert o RC := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h' | h'⟩; exacts [Or.inl h', (disj z h h').elim, h, h]
      · rintro (h | h); exacts [⟨Or.inr (Or.inl h), Or.inl h⟩, ⟨Or.inr (Or.inr h), Or.inr (c3 h)⟩]
    rwa [e1, e2] at this
  have i3 : ex k A + ex k (RA ∪ insert o RC) ≤ ex k (A ∪ insert o RC) + ex k RA := by
    have := ex_super (k := k) A (RA ∪ insert o RC)
    have e1 : A ∪ (RA ∪ insert o RC) = A ∪ insert o RC := by
      rw [← Finset.union_assoc, Finset.union_eq_left.2 a3]
    have e2 : A ∩ (RA ∪ insert o RC) = RA := by
      ext z; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨h, h' | h' | h'⟩; exacts [h', h' ▸ a2, (disj z h (c3 h')).elim]
      · intro h; exact ⟨a3 h, Or.inl h⟩
    rwa [e1, e2] at this
  have i4 : ex k RA + ex k (insert o RC) ≤ ex k (RA ∪ insert o RC) := by
    have := ex_super (k := k) RA (insert o RC)
    have e2 : RA ∩ insert o RC = {o} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h' | h'⟩; exacts [h', (disj z (a3 h) (c3 h')).elim]
      · intro h; exact ⟨h ▸ a2, Or.inl h⟩
    rwa [e2, ex_single, add_zero] at this
  have subL : ∀ P ∈ LA ++ LC, Small k P ∧ P ⊆ V := by
    intro P hP
    rcases List.mem_append.1 hP with h | h
    · exact ⟨(a4 P h).1, (a4 P h).2.trans AV⟩
    · exact ⟨(c4 P h).1, (c4 P h).2.trans CV⟩
  have covL : ∀ z ∈ V, z ∈ RA ∨ z ∈ RC ∨ ∃ P ∈ LA ++ LC, z ∈ P := by
    intro z hz
    rw [← un] at hz
    rcases Finset.mem_union.1 hz with h | h
    · rcases a5 z h with h | ⟨P, hP, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨P, List.mem_append_left _ hP, h⟩)
    · rcases c5 z h with h | ⟨P, hP, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨P, List.mem_append_right _ hP, h⟩)
  have sumL : ((LA ++ LC).map (ex k)).sum = (LA.map (ex k)).sum + (LC.map (ex k)).sum := by simp
  by_cases b1 : Small k (insert o RC)
  · by_cases b2 : Small k (RA ∪ insert o RC)
    · refine ⟨RA ∪ insert o RC, LA ++ LC, sA + sC, b2, Finset.mem_union_left _ a2, Finset.union_subset (a3.trans AV) WV, subL, ?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases covL z hz with h | h | h
        · exact Or.inl (Finset.mem_union_left _ h)
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
        · exact Or.inr h
      · rw [List.length_append]; omega
      · push_cast; rw [add_mul]; linarith
      · rw [sumL]; linarith
    · have big := big_ex hU b2
      refine ⟨{o}, RA :: insert o RC :: (LA ++ LC), sA + sC + 1, small_single hk o, by simp, by simpa using ho, ?_, ?_, ?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_cons.1 hP with h | hP
        · rw [h]; exact ⟨a1, a3.trans AV⟩
        rcases List.mem_cons.1 hP with h | hP
        · rw [h]; exact ⟨b1, WV⟩
        exact subL P hP
      · intro z hz
        rcases covL z hz with h | h | ⟨P, hP, h⟩
        · exact Or.inr ⟨RA, by simp, h⟩
        · exact Or.inr ⟨insert o RC, by simp, Finset.mem_insert_of_mem h⟩
        · exact Or.inr ⟨P, by simp only [List.mem_cons]; exact Or.inr (Or.inr hP), h⟩
      · simp only [List.length_cons, List.length_append]; omega
      · rw [ex_single]; push_cast; rw [add_mul, add_mul]; linarith
      · rw [ex_single]; simp only [List.map_cons, List.sum_cons]; rw [sumL]; linarith
  · have big := big_ex hW b1
    refine ⟨RA, RC :: {o} :: (LA ++ LC), sA + sC + 1, a1, a2, a3.trans AV, ?_, ?_, ?_, ?_, ?_⟩
    · intro P hP
      rcases List.mem_cons.1 hP with h | hP
      · rw [h]; exact ⟨c1, c3.trans CV⟩
      rcases List.mem_cons.1 hP with h | hP
      · rw [h]; exact ⟨small_single hk o, by simpa using ho⟩
      exact subL P hP
    · intro z hz
      rcases covL z hz with h | h | ⟨P, hP, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨RC, by simp, h⟩
      · exact Or.inr ⟨P, by simp only [List.mem_cons]; exact Or.inr (Or.inr hP), h⟩
    · simp only [List.length_cons, List.length_append]; omega
    · push_cast; rw [add_mul, add_mul]; linarith
    · simp only [List.map_cons, List.sum_cons]; rw [sumL, ex_single]; linarith

/-- `q` is a witness of the cut between the rows `r` and `r+1` -/
def Wit (k : ℕ) (V : Finset Cell) (r : ℤ) (q : Cell) : Prop :=
  q ∈ V ∧ |q.2 - r| ≤ k ∧ ∀ p, (p, r) ∈ V → (p, r + 1) ∈ V → |q.2 - r| < |q.1 - p|

/-- cuts with a witness in a small piece -/
lemma piece_cuts {k : ℕ} {V P : Finset Cell} (hP : Small k P) (PV : P ⊆ V) (C : Finset ℤ) (hC : ∀ r ∈ C, ∃ q ∈ P, Wit k V r q) :
    (k + 1 : ℤ) * C.card ≤ 2 * ex k P + (k + 1) * (2 * k + 1) := by
  classical
  obtain ⟨hG, d1, d2, D1, D2, hd⟩ := hP
  obtain ⟨a, ha, amin⟩ := Finset.exists_min_image P (fun p => p.2) hG.nonempty
  obtain ⟨b, hb, bmax⟩ := Finset.exists_max_image P (fun p => p.2) hG.nonempty
  let I := C.filter (fun r => a.2 ≤ r ∧ r < b.2)
  have h1 : (I.card : ℤ) ≤ d1 + d2 := by
    apply exceptional hG D1 D2
    intro r hr
    obtain ⟨hr, r1, r2⟩ := Finset.mem_filter.1 hr
    obtain ⟨q, hq, _, _, w⟩ := hC r hr
    exact ⟨⟨a, ha, r1⟩, ⟨b, hb, r2⟩, q, hq, fun p p1 p2 => w p (PV p1) (PV p2)⟩
  have h2 : (C.filter (fun r => ¬ (a.2 ≤ r ∧ r < b.2))) ⊆ Finset.Ico (a.2 - k) a.2 ∪ Finset.Icc b.2 (b.2 + k) := by
    intro r hr
    obtain ⟨hr, r1⟩ := Finset.mem_filter.1 hr
    obtain ⟨q, hq, _, w, _⟩ := hC r hr
    have := amin q hq; have := bmax q hq
    rw [abs_le] at w
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  rw [Int.card_Ico, Int.card_Icc] at h3
  have h4 := Finset.card_filter_add_card_filter_not (s := C) (fun r => a.2 ≤ r ∧ r < b.2)
  have h5 : (C.card : ℤ) ≤ d1 + d2 + (2 * k + 1) := by
    have : I.card = (C.filter (fun r => a.2 ≤ r ∧ r < b.2)).card := rfl
    omega
  have h0 : 0 ≤ d1 + d2 := le_trans (by positivity) h1
  have h6 := repetition (k := k) hG d1 d2 D1 D2 (d1 + d2) h0 hd.le le_rfl
  have h7 : (d1 + d2) * (k + 1) ≤ (d1 + d2) * (2 * k + 1 - (d1 + d2)) := mul_le_mul_of_nonneg_left (by linarith) h0
  have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℤ) ≤ k + 1)
  linarith

/-- **Theorem J**: cuts with a witness are paid for by the excess. -/
theorem theoremJ {k : ℕ} (hk : 1 ≤ k) {V : Finset Cell} (hV : Grown V) (C : Finset ℤ) (hC : ∀ r ∈ C, ∃ q, Wit k V r q) :
    (k : ℤ) * (k + 1) * (C.card - (2 * k + 1)) ≤ (10 * k + 4) * ex k V := by
  classical
  obtain ⟨o, ho⟩ := hV.nonempty
  obtain ⟨R, L, s, r1, _, r3, r4, r5, r6, r7, r8⟩ := decomp hk _ V rfl hV o ho
  let S := fun P : Finset Cell => C.filter (fun r => ∃ q ∈ P, Wit k V r q)
  have hS : ∀ P, ∀ r ∈ S P, ∃ q ∈ P, Wit k V r q := fun P r hr => (Finset.mem_filter.1 hr).2
  have sums : ∀ M : List (Finset Cell), (∀ P ∈ M, Small k P ∧ P ⊆ V) → ∀ D : Finset ℤ, (∀ r ∈ D, ∃ P ∈ M, r ∈ S P) →
      (k + 1 : ℤ) * D.card ≤ 2 * (M.map (ex k)).sum + M.length * ((k + 1) * (2 * k + 1)) := by
    intro M
    induction M with
    | nil =>
      intro _ D hD
      have : D = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by obtain ⟨P, hP, _⟩ := hD r hr; simp at hP
      simp [this]
    | cons P M ih =>
      intro hM D hD
      have h1 := ih (fun Q hQ => hM Q (List.mem_cons_of_mem _ hQ)) (D.filter (fun r => r ∉ S P)) (by
        intro r hr
        obtain ⟨hr, hr'⟩ := Finset.mem_filter.1 hr
        obtain ⟨Q, hQ, h⟩ := hD r hr
        rcases List.mem_cons.1 hQ with e | e
        · exact absurd (e ▸ h) hr'
        · exact ⟨Q, e, h⟩)
      have h2 := piece_cuts (hM P (by simp)).1 (hM P (by simp)).2 (D.filter (fun r => r ∈ S P)) (fun r hr => hS P r (Finset.mem_filter.1 hr).2)
      have h3 : ((D.filter (fun r => r ∈ S P)).card : ℤ) + (D.filter (fun r => r ∉ S P)).card = D.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun r => r ∈ S P)
      rw [← h3, List.map_cons, List.sum_cons, List.length_cons]; push_cast
      rw [mul_add]; linarith
  have h := sums (R :: L) (by
    intro P hP
    rcases List.mem_cons.1 hP with e | e
    · rw [e]; exact ⟨r1, r3⟩
    · exact r4 P e) C (by
    intro r hr
    obtain ⟨q, hq⟩ := hC r hr
    rcases r5 q hq.1 with h | ⟨P, hP, h⟩
    · exact ⟨R, by simp, Finset.mem_filter.2 ⟨hr, q, h, hq⟩⟩
    · exact ⟨P, List.mem_cons_of_mem _ hP, Finset.mem_filter.2 ⟨hr, q, h, hq⟩⟩)
  rw [List.map_cons, List.sum_cons, List.length_cons] at h
  push_cast at h
  have eR := r1.1.ex_nonneg (k := k)
  have l6 : (L.length : ℤ) ≤ 2 * s := by exact_mod_cast r6
  have k0 : (0 : ℤ) ≤ k := by positivity
  have h1 : (k + 1 : ℤ) * C.card ≤ 2 * ex k V + (2 * s + 1) * ((k + 1) * (2 * k + 1)) := by
    have := mul_le_mul_of_nonneg_right l6 (by positivity : (0 : ℤ) ≤ (k + 1) * (2 * k + 1))
    linarith
  have h2 : (k : ℤ) * ((k + 1) * C.card) ≤ k * (2 * ex k V + (2 * s + 1) * ((k + 1) * (2 * k + 1))) := mul_le_mul_of_nonneg_left h1 k0
  have h3 : (s : ℤ) * (k * (k + 1)) * (2 * (2 * k + 1)) ≤ 2 * ex k V * (2 * (2 * k + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [h2, h3]

end WF
