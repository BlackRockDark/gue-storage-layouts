import WF.Floor

/-! The lemma on three sampled columns (Section A.2). `2|S| ≥ 5n - K + 2e` for a floor of width `2K+e`, `K = 2k+1`. -/

namespace WF

variable {F : Finset Cell} {o : Cell} {par : Cell → Cell} {dep : Cell → ℕ}

/-- one component: target column `X = 1`, entry from the column `X = g+1`. -/
lemma comp_cost {k : ℕ} {g : ℤ} (hg : 2 * (k : ℤ) + 1 ≤ g) {D : Finset Cell} {r : Cell} (R : Rooted D r par dep) (X : Cell → ℤ)
    (hX : ∀ u v, Nb u v → (X u = X v ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨ (u.2 = v.2 ∧ (X u = X v + 1 ∨ X v = X u + 1)))
    (hr : X r = g) (w : Cell → ℤ) (w0 : ∀ v ∈ D, 0 ≤ w v) (w1 : ∀ v ∈ D, X v = X (par v) → 1 ≤ w v)
    (w2 : ∀ v ∈ D, X (par v) = X v + 1 → (k : ℤ) + 2 ≤ X v → X v ≤ g → 2 ≤ w v)
    (w3 : ∀ v ∈ D, X (par v) = X v + 1 → X v = (k : ℤ) + 1 → 1 ≤ w v) (hpr : X (par r) = g + 1)
    {v0 : Cell} (h0 : v0 ∈ D) (h0' : X v0 ≤ k + 1) (C : Finset ℤ) (hC : ∀ z ∈ C, ∃ v ∈ D, |v.2 - z| ≤ k) :
    (C.card : ℤ) + 2 * (g - (2 * k + 1)) ≤ ∑ v ∈ D, w v := by
  classical
  have sX : Slow X := by
    intro u v h; rw [abs_le]
    rcases hX u v h with ⟨a, _⟩ | ⟨_, a | a⟩ <;> constructor <;> linarith
  -- the cells where the columns are entered
  have ent : ∀ j ∈ Finset.Icc ((k : ℤ) + 1) g, ∃ v ∈ D, X (par v) = j + 1 ∧ X v = j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    by_cases c : j = g
    · exact ⟨r, R.mem, by rw [hpr, c], by rw [hr, c]⟩
    · obtain ⟨v, a1, _, _, _, a5, a6⟩ := R.cross_down sX (R.anc' h0) j (by rw [hr]; omega) (by linarith)
      exact ⟨v, a1, a5, a6⟩
  choose! f f1 f2 f3 using ent
  -- the vertical edges
  obtain ⟨a, ha, amin⟩ := Finset.exists_min_image D (fun p => p.2) ⟨r, R.mem⟩
  obtain ⟨b, hb, bmax⟩ := Finset.exists_max_image D (fun p => p.2) ⟨r, R.mem⟩
  have ver : ∀ c ∈ Finset.Ico a.2 b.2, ∃ v ∈ D, v ≠ r ∧ (((par v).2 = c ∧ v.2 = c + 1) ∨ ((par v).2 = c + 1 ∧ v.2 = c)) := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    by_cases h : r.2 ≤ c
    · obtain ⟨v, a1, a2, _, _, a5, a6⟩ := R.cross_up slow_y (R.anc' hb) c h (by omega)
      exact ⟨v, a1, a2, Or.inl ⟨a5, a6⟩⟩
    · obtain ⟨v, a1, a2, _, _, a5, a6⟩ := R.cross_down slow_y (R.anc' ha) c (by omega) (by omega)
      exact ⟨v, a1, a2, Or.inr ⟨a5, a6⟩⟩
  choose! e e1 e2 e3 using ver
  have eX : ∀ c ∈ Finset.Ico a.2 b.2, X (e c) = X (par (e c)) := by
    intro c hc
    have := (R.up _ (e1 c hc) (e2 c hc)).2.1
    rcases hX _ _ this with ⟨h, _⟩ | ⟨h, _⟩
    · exact h.symm
    · rcases e3 c hc with h' | h' <;> omega
  have dj : Disjoint ((Finset.Icc ((k : ℤ) + 1) g).image f) ((Finset.Ico a.2 b.2).image e) := by
    rw [Finset.disjoint_left]; intro v hv hv'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨c, hc, h⟩ := Finset.mem_image.1 hv'
    have := eX c hc; rw [h, f2 j hj, f3 j hj] at this; omega
  have sub : (Finset.Icc ((k : ℤ) + 1) g).image f ∪ (Finset.Ico a.2 b.2).image e ⊆ D := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv; exact f1 j hj
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv; exact e1 j hj
  have s0 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun v hv _ => w0 v hv)
  rw [Finset.sum_union dj] at s0
  have fi : Set.InjOn f (Finset.Icc ((k : ℤ) + 1) g) := by
    intro i hi j hj h
    have a1 := f3 i hi; have a2 := f3 j hj; rw [h] at a1; omega
  have ei : Set.InjOn e (Finset.Ico a.2 b.2) := by
    intro i hi j hj h
    have a1 := e3 i hi; have a2 := e3 j hj; rw [h] at a1; omega
  rw [Finset.sum_image fi, Finset.sum_image ei] at s0
  have s1 : 2 * (g - (k + 1)) + 1 ≤ ∑ j ∈ Finset.Icc ((k : ℤ) + 1) g, w (f j) := by
    have hs : Finset.Icc ((k : ℤ) + 1) g = insert ((k : ℤ) + 1) (Finset.Icc ((k : ℤ) + 2) g) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn : (k : ℤ) + 1 ∉ Finset.Icc ((k : ℤ) + 2) g := by simp
    rw [hs, Finset.sum_insert hn]
    have t1 : 1 ≤ w (f ((k : ℤ) + 1)) := by
      have hm : (k : ℤ) + 1 ∈ Finset.Icc ((k : ℤ) + 1) g := by rw [Finset.mem_Icc]; omega
      exact w3 _ (f1 _ hm) (by rw [f2 _ hm, f3 _ hm]) (f3 _ hm)
    have t2 : (Finset.Icc ((k : ℤ) + 2) g).card • (2 : ℤ) ≤ ∑ j ∈ Finset.Icc ((k : ℤ) + 2) g, w (f j) := by
      apply Finset.card_nsmul_le_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hm : j ∈ Finset.Icc ((k : ℤ) + 1) g := by rw [Finset.mem_Icc]; omega
      exact w2 _ (f1 _ hm) (by rw [f2 _ hm, f3 _ hm]) (by rw [f3 _ hm]; exact hj.1) (by rw [f3 _ hm]; exact hj.2)
    rw [Int.card_Icc, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)] at t2
    linarith
  have s2 : b.2 - a.2 ≤ ∑ c ∈ Finset.Ico a.2 b.2, w (e c) := by
    have := Finset.card_nsmul_le_sum (Finset.Ico a.2 b.2) (fun c => w (e c)) 1 (fun c hc => w1 _ (e1 c hc) (eX c hc))
    have ab := amin b hb
    rw [Int.card_Ico, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)] at this
    linarith
  have s3 : (C.card : ℤ) ≤ b.2 - a.2 + (2 * k + 1) := by
    have : C ⊆ Finset.Icc (a.2 - k) (b.2 + k) := by
      intro z hz
      obtain ⟨v, hv, h⟩ := hC z hz
      have := amin v hv; have := bmax v hv
      rw [abs_le] at h; rw [Finset.mem_Icc]; omega
    have := Finset.card_le_card this
    have ab := amin b hb
    rw [Int.card_Icc] at this; omega
  linarith

/-- the entry cell of the component of `v` -/
def topN (par : Cell → Cell) (X : Cell → ℤ) (g : ℤ) : ℕ → Cell → Cell
  | 0, v => v
  | n + 1, v => if X (par v) = g + 1 then v else topN par X g n (par v)

/-- all components on one side -/
lemma side_cost {k n : ℕ} {g : ℤ} (hg : 2 * (k : ℤ) + 1 ≤ g) (hn : 1 ≤ n) (R : Rooted F o par dep) (X : Cell → ℤ)
    (hX : ∀ u v, Nb u v → (X u = X v ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)) ∨ (u.2 = v.2 ∧ (X u = X v + 1 ∨ X v = X u + 1)))
    (ho : X o = g + 1) (w : Cell → ℤ) (w0 : ∀ v ∈ F, v ≠ o → 0 ≤ w v) (w1 : ∀ v ∈ F, v ≠ o → X v = X (par v) → 1 ≤ w v)
    (w2 : ∀ v ∈ F, v ≠ o → X (par v) = X v + 1 → (k : ℤ) + 2 ≤ X v → X v ≤ g → 2 ≤ w v)
    (w3 : ∀ v ∈ F, v ≠ o → X (par v) = X v + 1 → X v = (k : ℤ) + 1 → 1 ≤ w v)
    (hC : ∀ z ∈ Finset.Icc 1 (n : ℤ), ∃ v ∈ F, X v ≤ k + 1 ∧ |v.2 - z| ≤ k) :
    (n : ℤ) + 2 * (g - (2 * k + 1)) ≤ ∑ v ∈ F.filter (fun v => X v ≤ g), w v := by
  classical
  set L := F.filter (fun v => X v ≤ g) with hL
  have mL : ∀ v, v ∈ L ↔ v ∈ F ∧ X v ≤ g := fun v => Finset.mem_filter
  have Lo : ∀ v ∈ L, v ≠ o := by intro v hv e; have := ((mL v).1 hv).2; rw [e, ho] at this; omega
  have pL : ∀ v ∈ L, X (par v) ≠ g + 1 → par v ∈ L := by
    intro v hv h
    obtain ⟨a, b, _⟩ := R.up v ((mL v).1 hv).1 (Lo v hv)
    have := ((mL v).1 hv).2
    rw [mL]; refine ⟨a, ?_⟩
    rcases hX _ _ b with ⟨c, _⟩ | ⟨_, c⟩ <;> omega
  let top : Cell → Cell := fun v => topN par X g (dep v) v
  have top1 : ∀ v ∈ L, X (par v) = g + 1 → top v = v := by
    intro v hv h; show topN par X g (dep v) v = v
    cases dep v with
    | zero => rfl
    | succ n => simp [topN, h]
  have top2 : ∀ v ∈ L, X (par v) ≠ g + 1 → top v = top (par v) := by
    intro v hv h; show topN par X g (dep v) v = topN par X g (dep (par v)) (par v)
    rw [(R.up v ((mL v).1 hv).1 (Lo v hv)).2.2]; simp [topN, h]
  have topL : ∀ n, ∀ v ∈ L, dep v = n → top v ∈ L ∧ X (par (top v)) = g + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases h : X (par v) = g + 1
      · rw [top1 v hv h]; exact ⟨hv, h⟩
      · rw [top2 v hv h]
        exact ih (dep (par v)) (by have := (R.up v ((mL v).1 hv).1 (Lo v hv)).2.2; omega) _ (pL v hv h) rfl
  -- the components
  let D := fun r => L.filter (fun v => top v = r)
  have rD : ∀ r ∈ L, X (par r) = g + 1 → Rooted (D r) r par (fun v => dep v - dep r) ∧ X r = g := by
    intro r hr h
    refine ⟨⟨Finset.mem_filter.2 ⟨hr, top1 r hr h⟩, by simp, ?_⟩, ?_⟩
    · intro v hv hvr
      obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
      have h' : X (par v) ≠ g + 1 := fun c => hvr (by rw [← top1 v v1 c]; exact v2)
      obtain ⟨_, b, c⟩ := R.up v ((mL v).1 v1).1 (Lo v v1)
      refine ⟨Finset.mem_filter.2 ⟨pL v v1 h', by rw [← top2 v v1 h']; exact v2⟩, b, ?_⟩
      have : ∀ n, ∀ u ∈ L, dep u = n → dep (top u) ≤ dep u := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro u hu hn
          by_cases hh : X (par u) = g + 1
          · rw [top1 u hu hh]
          · have e := (R.up u ((mL u).1 hu).1 (Lo u hu)).2.2
            rw [top2 u hu hh]
            exact (ih _ (by omega) _ (pL u hu hh) rfl).trans (by omega)
      have := this _ (par v) (pL v v1 h') rfl
      rw [← top2 v v1 h', v2] at this
      show dep v - dep r = dep (par v) - dep r + 1; omega
    · obtain ⟨_, b, _⟩ := R.up r ((mL r).1 hr).1 (Lo r hr)
      have := ((mL r).1 hr).2
      rcases hX _ _ b with ⟨c, _⟩ | ⟨_, c⟩ <;> omega
  let N := L.filter (fun v => X v ≤ k + 1)
  let P := N.image top
  let rows := fun r => (Finset.Icc 1 (n : ℤ)).filter (fun z => ∃ v ∈ D r, |v.2 - z| ≤ k)
  have cost : ∀ r ∈ P, ((rows r).card : ℤ) + 2 * (g - (2 * k + 1)) ≤ ∑ v ∈ D r, w v := by
    intro r hr
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv0
    obtain ⟨t1, t2⟩ := topL _ v0 v1 rfl
    obtain ⟨RR, hr'⟩ := rD _ t1 t2
    have DL : ∀ v ∈ D (top v0), v ∈ F ∧ v ≠ o := fun v hv => ⟨((mL v).1 (Finset.mem_filter.1 hv).1).1, Lo v (Finset.mem_filter.1 hv).1⟩
    exact comp_cost hg RR X hX hr' w (fun v hv => w0 v (DL v hv).1 (DL v hv).2) (fun v hv => w1 v (DL v hv).1 (DL v hv).2)
      (fun v hv => w2 v (DL v hv).1 (DL v hv).2) (fun v hv => w3 v (DL v hv).1 (DL v hv).2) t2 (Finset.mem_filter.2 ⟨v1, rfl⟩) v2 _
      (fun z hz => (Finset.mem_filter.1 hz).2)
  have kg : (k : ℤ) + 1 ≤ g := by omega
  have cov : Finset.Icc 1 (n : ℤ) ⊆ P.biUnion rows := by
    intro z hz
    obtain ⟨v, v1, v2, v3⟩ := hC z hz
    have vL : v ∈ L := (mL v).2 ⟨v1, by omega⟩
    exact Finset.mem_biUnion.2 ⟨top v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨vL, v2⟩), Finset.mem_filter.2 ⟨hz, v, Finset.mem_filter.2 ⟨vL, rfl⟩, v3⟩⟩
  have c1 := (Finset.card_le_card cov).trans Finset.card_biUnion_le
  rw [Int.card_Icc] at c1
  have c1' : (n : ℤ) ≤ ∑ r ∈ P, ((rows r).card : ℤ) := by
    have : n ≤ ∑ r ∈ P, (rows r).card := by omega
    exact_mod_cast this
  have Pne : P.Nonempty := by
    obtain ⟨v, v1, v2, v3⟩ := hC 1 (by rw [Finset.mem_Icc]; omega)
    exact ⟨top v, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨(mL v).2 ⟨v1, by omega⟩, v2⟩)⟩
  have c2 : (P.card : ℤ) * (2 * (g - (2 * k + 1))) + ∑ r ∈ P, ((rows r).card : ℤ) ≤ ∑ r ∈ P, ∑ v ∈ D r, w v := by
    have := Finset.sum_le_sum cost
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this; linarith
  have c3 : ∑ r ∈ P, ∑ v ∈ D r, w v ≤ ∑ v ∈ L, w v := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro v hv
        obtain ⟨r, _, h⟩ := Finset.mem_biUnion.1 hv
        exact (Finset.mem_filter.1 h).1
      · intro v hv _; exact w0 v ((mL v).1 hv).1 (Lo v hv)
    · intro r _ r' _ hrr
      show Disjoint (D r) (D r')
      rw [Finset.disjoint_left]; intro v hv hv'
      exact hrr ((Finset.mem_filter.1 hv).2.symm.trans (Finset.mem_filter.1 hv').2)
  have p1 : (1 : ℤ) ≤ P.card := by exact_mod_cast Finset.card_pos.2 Pne
  have := mul_le_mul_of_nonneg_right p1 (by omega : 0 ≤ 2 * (g - (2 * (k : ℤ) + 1)))
  linarith

lemma l1_iff {a b k : ℤ} : |a| + |b| ≤ k ↔ a + b ≤ k ∧ a - b ≤ k ∧ -a + b ≤ k ∧ -a - b ≤ k := by
  constructor
  · intro h
    have := le_abs_self a; have := le_abs_self b; have := neg_le_abs a; have := neg_le_abs b
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases b with ⟨f, _⟩ | ⟨f, _⟩ <;> rw [e, f] <;> linarith

/-- the sampled columns -/
def Col (k m : ℕ) (z : Cell) : Prop := z.1 = 1 ∨ z.1 = 2 * k + 2 ∨ z.1 = m

instance (k m : ℕ) : DecidablePred (Col k m) := fun z => by unfold Col; infer_instance

/-- newly covered sampled cells in a step from `u` to `v` -/
def Yi (k m : ℕ) (u v : Cell) : Finset Cell := (ball k v \ ball k u).filter (Col k m)

lemma mem_Yi {k m : ℕ} {u v z : Cell} : z ∈ Yi k m u v ↔
    ((v.1 - z.1 + (v.2 - z.2) ≤ k ∧ v.1 - z.1 - (v.2 - z.2) ≤ k ∧ -(v.1 - z.1) + (v.2 - z.2) ≤ k ∧ -(v.1 - z.1) - (v.2 - z.2) ≤ k) ∧
     ¬ (u.1 - z.1 + (u.2 - z.2) ≤ k ∧ u.1 - z.1 - (u.2 - z.2) ≤ k ∧ -(u.1 - z.1) + (u.2 - z.2) ≤ k ∧ -(u.1 - z.1) - (u.2 - z.2) ≤ k)) ∧
     (z.1 = 1 ∨ z.1 = 2 * k + 2 ∨ z.1 = m) := by
  unfold Yi; rw [Finset.mem_filter, Finset.mem_sdiff, mem_ball, mem_ball]; unfold ds; rw [l1_iff, l1_iff]; rfl

lemma Yi_le_two {k m : ℕ} (hm : 4 * k + 3 ≤ m) {u v : Cell} (h : Nb u v) : (Yi k m u v).card ≤ 2 := by
  have : (Yi k m u v).card ≤ (Finset.univ : Finset Bool).card := by
    apply Finset.card_le_card_of_injOn (fun z => decide (v.2 ≤ z.2)) (fun _ _ => Finset.mem_univ _)
    intro z hz z' hz' e
    have a := mem_Yi.1 hz; have b := mem_Yi.1 hz'
    have e' : v.2 ≤ z.2 ↔ v.2 ≤ z'.2 := by simpa using e
    unfold Nb at h
    have c1 : z.1 = z'.1 := by omega
    have c2 : z.2 = z'.2 := by
      by_cases c : v.2 ≤ z.2
      · have := e'.1 c; omega
      · have := fun q => c (e'.2 q); omega
    exact Prod.ext c1 c2
  simpa using this

lemma Yi_vert {k m : ℕ} (hm : 4 * k + 3 ≤ m) {u v : Cell} (h : Nb u v) (hx : u.1 = v.1) : (Yi k m u v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  have a := mem_Yi.1 hz; have b := mem_Yi.1 hz'
  unfold Nb at h
  have c1 : z.1 = z'.1 := by omega
  exact Prod.ext c1 (by omega)

lemma Yi_zero {k m : ℕ} {u v : Cell} (h : ∀ z, z ∉ Yi k m u v) : (Yi k m u v).card = 0 := by
  rw [Finset.card_eq_zero]; exact Finset.eq_empty_of_forall_notMem h

/-- **Theorem E1** (three sampled columns). -/
theorem sampled {k m n e : ℕ} {S : Finset Cell} (h : Cov k m n S) (hm : m = 2 * (2 * k + 1) + e) (he : 1 ≤ e) (hn : 1 ≤ n) :
    5 * n + 2 * e ≤ 2 * S.card + (2 * k + 1) := by
  classical
  have hm' : (m : ℤ) = 4 * k + 2 + e := by rw [hm]; push_cast; ring
  have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
  have cov : ∀ z ∈ rect m n, ∃ v ∈ S, |v.1 - z.1| + |v.2 - z.2| ≤ k := h.cover
  -- a cell in the middle sampled column
  have mid : ∃ o ∈ S, o.1 = 2 * (k : ℤ) + 2 := by
    obtain ⟨a, ha, da⟩ := cov (1, 1) (by rw [mem_rect]; dsimp only; omega)
    obtain ⟨b, hb, db⟩ := cov (m, 1) (by rw [mem_rect]; dsimp only; omega)
    rw [l1_iff] at da db; dsimp only at da db
    obtain ⟨par, dep, R⟩ := h.grown.rooted a ha
    have sx : Slow (fun p => p.1) := by
      intro u v h; rw [abs_le]; unfold Nb at h; constructor <;> (show (_:ℤ) ≤ _) <;> beta_reduce <;> omega
    obtain ⟨v, a1, _, _, _, _, a6⟩ := R.cross_up sx (R.anc' hb) (2 * k + 1) (by omega) (by omega)
    exact ⟨v, a1, by rw [a6]; ring⟩
  obtain ⟨o, ho, ox⟩ := mid
  obtain ⟨par, dep, R⟩ := h.grown.rooted o ho
  let w : Cell → ℤ := fun v => 2 - (Yi k m (par v) v).card
  have hm3 : 4 * k + 3 ≤ m := by omega
  have nbp : ∀ v ∈ S, v ≠ o → Nb (par v) v := fun v hv h => (R.up v hv h).2.1
  have w0 : ∀ v ∈ S, v ≠ o → 0 ≤ w v := by
    intro v hv hvo
    have : ((Yi k m (par v) v).card : ℤ) ≤ 2 := by exact_mod_cast Yi_le_two hm3 (nbp v hv hvo)
    show 0 ≤ 2 - ((Yi k m (par v) v).card : ℤ); linarith
  have wv : ∀ v ∈ S, v ≠ o → (par v).1 = v.1 → 1 ≤ w v := by
    intro v hv hvo hx
    have : ((Yi k m (par v) v).card : ℤ) ≤ 1 := by exact_mod_cast Yi_vert hm3 (nbp v hv hvo) hx
    show 1 ≤ 2 - ((Yi k m (par v) v).card : ℤ); linarith
  have wz : ∀ v ∈ S, v ≠ o → (∀ z, z ∉ Yi k m (par v) v) → 2 ≤ w v := by
    intro v hv hvo hz
    show 2 ≤ 2 - ((Yi k m (par v) v).card : ℤ); rw [Yi_zero hz]; simp
  have wo : ∀ v ∈ S, v ≠ o → (∀ z ∈ Yi k m (par v) v, z.2 = v.2 ∧ (z.1 = 1 ∨ z.1 = m) ∧ |v.1 - z.1| ≤ k) → 1 ≤ w v := by
    intro v hv hvo hz
    have : (Yi k m (par v) v).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z h1 z' h2
      obtain ⟨a1, a2, a3⟩ := hz z h1; obtain ⟨b1, b2, b3⟩ := hz z' h2
      rw [abs_le] at a3 b3
      exact Prod.ext (by omega) (by omega)
    have : ((Yi k m (par v) v).card : ℤ) ≤ 1 := by exact_mod_cast this
    show 1 ≤ 2 - ((Yi k m (par v) v).card : ℤ); linarith
  -- left side
  have left := side_cost (k := k) (n := n) (g := 2 * k + 1) le_rfl hn R (fun p => p.1)
    (by intro u v h; unfold Nb at h; omega) (by rw [ox]; ring) w w0 (fun v hv hvo hx => wv v hv hvo hx.symm)
    (by
      intro v hv hvo h1 h2 h3
      have := nbp v hv hvo; unfold Nb at this
      apply wz v hv hvo
      intro z hz; have := mem_Yi.1 hz; omega)
    (by
      intro v hv hvo h1 h2
      have := nbp v hv hvo; unfold Nb at this
      apply wo v hv hvo
      intro z hz; have := mem_Yi.1 hz
      refine ⟨by omega, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega)
    (by
      intro z hz
      rw [Finset.mem_Icc] at hz
      obtain ⟨v, hv, d⟩ := cov (1, z) (by rw [mem_rect]; dsimp only; omega)
      have d' := l1_iff.1 d
      dsimp only at d' ⊢
      refine ⟨v, hv, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega)
  -- right side
  have right := side_cost (k := k) (n := n) (g := m - 2 * k - 2) (by omega) hn R (fun p => m + 1 - p.1)
    (by intro u v h; unfold Nb at h; omega) (by rw [ox]; ring) w w0 (fun v hv hvo hx => wv v hv hvo (by linarith))
    (by
      intro v hv hvo h1 h2 h3
      have := nbp v hv hvo; unfold Nb at this
      apply wz v hv hvo
      intro z hz; have := mem_Yi.1 hz; omega)
    (by
      intro v hv hvo h1 h2
      have := nbp v hv hvo; unfold Nb at this
      apply wo v hv hvo
      intro z hz; have := mem_Yi.1 hz
      refine ⟨by omega, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega)
    (by
      intro z hz
      rw [Finset.mem_Icc] at hz
      obtain ⟨v, hv, d⟩ := cov (m, z) (by rw [mem_rect]; dsimp only; omega)
      have d' := l1_iff.1 d
      dsimp only at d' ⊢
      refine ⟨v, hv, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega)
  -- all sampled cells are counted
  let S0 : Finset Cell := ({1, 2 * (k : ℤ) + 2, (m : ℤ)} : Finset ℤ) ×ˢ Finset.Icc 1 (n : ℤ)
  have cS0 : S0.card = 3 * n := by
    show (_ ×ˢ _ : Finset Cell).card = _
    rw [Finset.card_product, Int.card_Icc, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp
    · rw [Finset.mem_singleton]; omega
    · rw [Finset.mem_insert, Finset.mem_singleton]; omega
  have reach : ∀ j, ∀ v ∈ S, dep v = j → ∀ z, ds v z ≤ k → Col k m z →
      z ∈ (ball k o).filter (Col k m) ∪ (S.erase o).biUnion (fun v => Yi k m (par v) v) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv hj z hz hc
      by_cases hvo : v = o
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_ball.2 (hvo ▸ hz), hc⟩)
      by_cases c : ds (par v) z ≤ k
      · obtain ⟨a, _, b⟩ := R.up v hv hvo
        exact ih _ (by omega) _ a rfl z c hc
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_erase.2 ⟨hvo, hv⟩, ?_⟩)
        unfold Yi
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_ball, mem_ball]; exact ⟨⟨hz, c⟩, hc⟩
  have sub : S0 ⊆ (ball k o).filter (Col k m) ∪ (S.erase o).biUnion (fun v => Yi k m (par v) v) := by
    intro z hz
    obtain ⟨z1, z2⟩ := Finset.mem_product.1 hz
    rw [Finset.mem_Icc] at z2
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at z1
    obtain ⟨v, hv, hd⟩ := h.cover z (by rw [mem_rect]; omega)
    exact reach _ v hv rfl z hd z1
  have c0 : ((ball k o).filter (Col k m)).card ≤ 2 * k + 1 := by
    have : (ball k o).filter (Col k m) ⊆ ({2 * (k : ℤ) + 2} : Finset ℤ) ×ˢ Finset.Icc (o.2 - k) (o.2 + k) := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
      rw [mem_ball] at z1; unfold ds at z1; rw [l1_iff] at z1; unfold Col at z2
      rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]; omega
    have := Finset.card_le_card this
    rw [Finset.card_product, Finset.card_singleton, Int.card_Icc] at this; omega
  have c1 := ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add c0 Finset.card_biUnion_le)
  rw [cS0] at c1
  have c1' : (3 * n : ℤ) ≤ (2 * k + 1) + ∑ v ∈ S.erase o, ((Yi k m (par v) v).card : ℤ) := by exact_mod_cast c1
  have tot : ∑ v ∈ S.erase o, w v = 2 * ((S.card : ℤ) - 1) - ∑ v ∈ S.erase o, ((Yi k m (par v) v).card : ℤ) := by
    show ∑ v ∈ S.erase o, (2 - ((Yi k m (par v) v).card : ℤ)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem ho, nsmul_eq_mul]
    have : 1 ≤ S.card := Finset.card_pos.2 ⟨o, ho⟩
    push_cast [Nat.cast_sub this]; ring
  have dj : Disjoint (S.filter (fun v => v.1 ≤ 2 * (k : ℤ) + 1)) (S.filter (fun v => (m : ℤ) + 1 - v.1 ≤ m - 2 * k - 2)) := by
    rw [Finset.disjoint_left]; intro v hv hv'
    have := (Finset.mem_filter.1 hv).2; have := (Finset.mem_filter.1 hv').2; omega
  have sub2 : S.filter (fun v => v.1 ≤ 2 * (k : ℤ) + 1) ∪ S.filter (fun v => (m : ℤ) + 1 - v.1 ≤ m - 2 * k - 2) ⊆ S.erase o := by
    intro v hv
    rw [Finset.mem_erase]
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨a, b⟩ := Finset.mem_filter.1 hv <;> refine ⟨fun e => ?_, a⟩ <;> rw [e, ox] at b <;> omega
  have s := Finset.sum_le_sum_of_subset_of_nonneg sub2 (f := w) (fun v hv _ => w0 v (Finset.mem_erase.1 hv).2 (Finset.mem_erase.1 hv).1)
  rw [Finset.sum_union dj, tot] at s
  have : (5 * n + 2 * e : ℤ) ≤ 2 * S.card + (2 * k + 1) := by linarith
  exact_mod_cast this

/-- the bound for long floors of width `4k+2+e`, `2e ≤ 2k` -/
theorem sampled_bound {k m n e : ℕ} (hm : m = 2 * (2 * k + 1) + e) (he : 1 ≤ e) (hn : 1 ≤ n)
    (hl : 2 * (m * n + k * m) + (2 * k + 1) * (2 * k + 1) ≤ (2 * k + 1) * (5 * n + 2 * e)) : Bound k m n := by
  intro S hS
  have := Nat.mul_le_mul_left (2 * k + 1) (sampled hS hm he hn)
  have e1 : (2 * k + 1) * (2 * S.card + (2 * k + 1)) = 2 * ((2 * k + 1) * S.card) + (2 * k + 1) * (2 * k + 1) := by ring
  omega

end WF
