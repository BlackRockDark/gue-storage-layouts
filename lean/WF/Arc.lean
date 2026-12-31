import WF.Row

/-! Top/bottom pairing (Section A.5 of the paper): two arches, a connector and at most two further branches. -/

namespace WF
open Finset Relation
open scoped Classical

structure Arc (k : ℕ) (m n e : ℤ) where
  (S : Finset Cell) (T : Finset Edge) (a b : ℤ)
  (U W C D D' : Finset Cell) (EU EW EQ E E' : Finset Edge)
  (ra rb r r' w₁ w₂ v₁ v₂ : Cell)
  t : Tree k m n S T
  co : Corners k m n S w₁ w₂ v₁ v₂
  hm : m = 4 * k + 2 + e
  he : 1 ≤ e
  ek : 2 * e ≤ k
  ab : a < b
  a0 : 0 ≤ a
  bn : b ≤ n - 1
  ju : Joins (Le a T) w₁ w₂
  jl : Joins (Ge b T) v₁ v₂
  su : ¬ Joins (Le (a - 1) T) w₁ w₂
  sl : ¬ Joins (Ge (b + 1) T) v₁ v₂
  hU : ∀ p, p ∈ U ↔ Joins (Le a T) w₁ p
  hW : ∀ p, p ∈ W ↔ Joins (Ge b T) v₁ p
  hEU : ∀ f, f ∈ EU ↔ f ∈ Le a T ∧ f.1 ∈ U ∧ tip f ∈ U
  hEW : ∀ f, f ∈ EW ↔ f ∈ Ge b T ∧ f.1 ∈ W ∧ tip f ∈ W
  hC : ∀ p, p ∈ C ↔ Joins EQ ra p
  hD : ∀ p, p ∈ D ↔ Joins E r p
  hD' : ∀ p, p ∈ D' ↔ Joins E' r' p
  sQ : EQ ⊆ T
  sE : E ⊆ T
  sE' : E' ⊆ T
  jC : Joins EQ ra rb
  raU : ra ∈ U
  rU : r ∈ U
  rbW : rb ∈ W
  rW : r' ∈ W
  ra2 : ra.2 = a
  r2 : r.2 = a
  rb2 : rb.2 = b
  r2' : r'.2 = b
  Drow : ∀ p ∈ D, p = r ∨ a < p.2
  Drow' : ∀ p ∈ D', p = r' ∨ p.2 < b
  cov : ∀ p ∈ S, p ∈ U ∨ p ∈ W ∨ p ∈ C ∨ p ∈ D ∨ p ∈ D'
  jQ : ∀ f ∈ EQ, Joins EQ ra f.1
  jE : ∀ f ∈ E, Joins E r f.1
  jE' : ∀ f ∈ E', Joins E' r' f.1
  dE : ∀ f ∈ E, f.1 ∉ C ∧ tip f ∉ C
  dE' : ∀ f ∈ E', f.1 ∉ C ∧ tip f ∉ C
  tot : EU.card + EW.card + EQ.card + E.card + E'.card ≤ T.card

lemma joins_le_row {F : Finset Edge} {a : ℤ} {p q : Cell} (h : Joins (Le a F) p q) (hp : p.2 ≤ a) : q.2 ≤ a := by
  rcases ReflTransGen.cases_tail h with h | ⟨c, _, e, he, hE⟩
  · exact h ▸ hp
  · have h1 := (mem_Le.1 he).2
    have h2 := src_le_tip e
    rcases hE with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
lemma joins_ge_row {F : Finset Edge} {a : ℤ} {p q : Cell} (h : Joins (Ge a F) p q) (hp : a ≤ p.2) : a ≤ q.2 := by
  rcases ReflTransGen.cases_tail h with h | ⟨c, _, e, he, hE⟩
  · exact h ▸ hp
  · have h1 := (mem_Ge.1 he).2
    have h2 := src_le_tip e
    rcases hE with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
lemma joins_le_row' {F : Finset Edge} {a : ℤ} {p q : Cell} (h : Joins (Le a F) p q) (hn : p ≠ q) : p.2 ≤ a := by
  rcases ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hE⟩, _⟩
  · exact absurd h hn
  · have h1 := (mem_Le.1 he).2
    have h2 := src_le_tip e
    rcases hE with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega
lemma joins_ge_row' {F : Finset Edge} {a : ℤ} {p q : Cell} (h : Joins (Ge a F) p q) (hn : p ≠ q) : a ≤ p.2 := by
  rcases ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hE⟩, _⟩
  · exact absurd h hn
  · have h1 := (mem_Ge.1 he).2
    have h2 := src_le_tip e
    rcases hE with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega

lemma first_edge {F : Finset Edge} {p q : Cell} (h : Joins F p q) (hn : p ≠ q) : ∃ e ∈ F, ∃ v, Ends e p v := by
  rcases ReflTransGen.cases_head h with h | ⟨c, ⟨e, he, hE⟩, _⟩
  · exact absurd h hn
  · exact ⟨e, he, c, hE⟩

lemma Acy.no_two {T F F' : Finset Edge} (h : Acy T) (h1 : F ⊆ T) (h2 : F' ⊆ T) (d : Disjoint F F') {p q : Cell} (j1 : Joins F p q) (j2 : Joins F' p q) : p = q := by
  have := h.inter h1 h2 j1 j2
  rw [disjoint_iff_inter_eq_empty.1 d] at this
  exact joins_empty this

variable {k : ℕ} {m n e : ℤ} {S : Finset Cell} {T : Finset Edge}

theorem exists_arc (t : Tree k m n S T) (hm : m = 4 * k + 2 + e) (he : 1 ≤ e) (ek : 2 * e ≤ k) {a b : ℤ} (ab : a < b) {w₁ w₂ v₁ v₂ : Cell} (co : Corners k m n S w₁ w₂ v₁ v₂)
    (ju : Joins (Le a T) w₁ w₂) (jl : Joins (Ge b T) v₁ v₂) (su : ¬ Joins (Le (a - 1) T) w₁ w₂) (sl : ¬ Joins (Ge (b + 1) T) v₁ v₂) :
    ∃ A : Arc k m n e, A.S = S ∧ A.T = T := by
  have nw : w₁ ≠ w₂ := by
    rintro rfl; have := co.da; have := co.db; have := t.bd _ co.ma; omega
  have nv : v₁ ≠ v₂ := by
    rintro rfl; have := co.dc; have := co.dd; have := t.bd _ co.mc; omega
  have ra0 := joins_le_row' ju nw
  have rb0 := joins_ge_row' jl nv
  set U := cmp (Le a T) w₁ with hU
  set W := cmp (Ge b T) v₁ with hW
  have mU : ∀ p, p ∈ U ↔ Joins (Le a T) w₁ p := fun p => mem_cmp
  have mW : ∀ p, p ∈ W ↔ Joins (Ge b T) v₁ p := fun p => mem_cmp
  have rowU : ∀ p ∈ U, p.2 ≤ a := fun p hp => joins_le_row ((mU p).1 hp) ra0
  have rowW : ∀ p ∈ W, b ≤ p.2 := fun p hp => joins_ge_row ((mW p).1 hp) rb0
  set EU := EC (Le a T) w₁ with hEU
  set EW := EC (Ge b T) v₁ with hEW
  have mEU : ∀ f, f ∈ EU ↔ f ∈ Le a T ∧ f.1 ∈ U ∧ tip f ∈ U := by
    intro f; rw [hEU, mem_EC, mU, mU]
    exact ⟨fun h => ⟨h.1, h.2, h.2.trans (.edge' h.1)⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have mEW : ∀ f, f ∈ EW ↔ f ∈ Ge b T ∧ f.1 ∈ W ∧ tip f ∈ W := by
    intro f; rw [hEW, mem_EC, mW, mW]
    exact ⟨fun h => ⟨h.1, h.2, h.2.trans (.edge' h.1)⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have sEU : EU ⊆ T := (EC_sub _ _).trans (Le_sub _ _)
  have sEW : EW ⊆ T := (EC_sub _ _).trans (Ge_sub _ _)
  have jU : ∀ p ∈ U, ∀ q ∈ U, Joins EU p q := fun p hp q hq => (joins_EC ((mU p).1 hp)).symm.trans (joins_EC ((mU q).1 hq))
  have jW : ∀ p ∈ W, ∀ q ∈ W, Joins EW p q := fun p hp q hq => (joins_EC ((mW p).1 hp)).symm.trans (joins_EC ((mW q).1 hq))
  set Q := T \ (EU ∪ EW) with hQ
  have sQ : Q ⊆ T := sdiff_subset
  have mQ : ∀ f ∈ T, f ∉ EU → f ∉ EW → f ∈ Q := fun f h h1 h2 => by rw [hQ, mem_sdiff, mem_union]; exact ⟨h, by tauto⟩
  have dUQ : Disjoint EU Q := by rw [disjoint_left]; intro f h1 h2; rw [hQ, mem_sdiff, mem_union] at h2; tauto
  have dWQ : Disjoint EW Q := by rw [disjoint_left]; intro f h1 h2; rw [hQ, mem_sdiff, mem_union] at h2; tauto
  have dUW : Disjoint EU EW := by
    rw [disjoint_left]; intro f h1 h2
    have := rowU _ ((mEU f).1 h1).2.1; have := rowW _ ((mEW f).1 h2).2.1; omega
  have port : ∀ f ∈ Q, ∀ u v, Ends f u v → u ∈ U → f = ((u.1, a), false) ∧ u = (u.1, a) := by
    intro f hf u v hE hu
    refine ends_down hE (rowU u hu) (fun hv => ?_)
    have hu' := rowU u hu
    have h1 : f ∈ Le a T := mem_Le.2 ⟨sQ hf, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption⟩
    have h2 : v ∈ U := (mU v).2 (((mU u).1 hu).trans (.edge h1 hE))
    exact (disjoint_left.1 dUQ) ((mEU f).2 ⟨h1, (hE.in_iff (· ∈ U)).2 ⟨hu, h2⟩⟩) hf
  have port' : ∀ f ∈ Q, ∀ u v, Ends f u v → u ∈ W → f = ((u.1, b - 1), false) ∧ u = (u.1, b) := by
    intro f hf u v hE hu
    refine ends_up hE (rowW u hu) (fun hv => ?_)
    have hu' := rowW u hu
    have h1 : f ∈ Ge b T := mem_Ge.2 ⟨sQ hf, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption⟩
    have h2 : v ∈ W := (mW v).2 (((mW u).1 hu).trans (.edge h1 hE))
    exact (disjoint_left.1 dWQ) ((mEW f).2 ⟨h1, (hE.in_iff (· ∈ W)).2 ⟨hu, h2⟩⟩) hf
  have w1U : w₁ ∈ U := (mU _).2 (.refl _ _)
  have v1W : v₁ ∈ W := (mW _).2 (.refl _ _)
  -- the connector
  obtain ⟨ra, hra, rb, hrb, jab⟩ : ∃ u ∈ U, ∃ v ∈ W, Joins Q u v := by
    by_cases h : ∃ u ∈ U, Joins Q u v₁
    · obtain ⟨u, hu, h⟩ := h; exact ⟨u, hu, _, v1W, h⟩
    · obtain ⟨f, hf, x, y, hE, ⟨u, hu, hx⟩, hy, -⟩ := exit (t.conn _ co.ma _ co.mc) (fun z => ∃ u ∈ U, Joins Q u z) ⟨_, w1U, .refl _ _⟩ h
      by_cases f1 : f ∈ EU
      · exact absurd ⟨y, ((hE.in_iff (· ∈ U)).1 ((mEU f).1 f1).2).2, .refl _ _⟩ hy
      by_cases f2 : f ∈ EW
      · exact ⟨u, hu, x, ((hE.in_iff (· ∈ W)).1 ((mEW f).1 f2).2).1, hx⟩
      · exact absurd ⟨u, hu, hx.trans (.edge (mQ f hf f1 f2) hE)⟩ hy
  have nab : ra ≠ rb := by rintro rfl; have := rowU _ hra; have := rowW _ hrb; omega
  obtain ⟨ea, hea, va, hEa⟩ := first_edge jab nab
  obtain ⟨eb, heb, vb, hEb⟩ := first_edge jab.symm nab.symm
  obtain ⟨ea1, ea2⟩ := port _ hea _ _ hEa hra
  obtain ⟨eb1, eb2⟩ := port' _ heb _ _ hEb hrb
  rw [ea1] at hea
  rw [eb1] at heb
  -- the further branches
  obtain ⟨r, E, hr, r2, hEs, Drow, hrest, hdis⟩ : ∃ r E, r ∈ U ∧ r.2 = a ∧ (E = EC Q r ∨ E = ∅) ∧ (∀ p, Joins E r p → p = r ∨ a < p.2) ∧
      (∀ p, ∀ u ∈ U, Joins Q p u → p ∈ U ∨ Joins Q ra p ∨ Joins E r p) ∧ (E = ∅ ∨ r ≠ ra) := by
    by_cases h : ∃ x, x ≠ ra.1 ∧ ((x, a), false) ∈ Q ∧ (x, a) ∈ U
    · obtain ⟨x, hx, hxQ, hxU⟩ := h
      have hne : (x, a) ≠ ra := by intro hh; exact hx (by rw [← hh])
      have hnj : ¬ Joins Q ra (x, a) := fun hj => hne (t.acy.no_two sEU sQ dUQ (jU _ hra _ hxU) hj).symm
      refine ⟨(x, a), EC Q (x, a), hxU, rfl, Or.inl rfl, ?_, ?_, Or.inr hne⟩
      · intro p hp
        by_contra hn
        obtain ⟨f, hf, u, v, hE, hu, hv, hj⟩ := exit hp (fun z => z = (x, a) ∨ a < z.2) (Or.inl rfl) hn
        have hf' := EC_sub _ _ hf
        push Not at hv
        have hjv : Joins Q (x, a) v := ((hj.mono (In_sub _ _)).trans (.edge hf hE)).mono (EC_sub _ _)
        rcases hu with rfl | hu
        · have := (port f hf' _ _ hE hxU).1
          rw [this] at hE
          rcases hE with ⟨_, rfl⟩ | ⟨rfl, h2⟩
          · have := hv.2; simp [tip] at this
          · simp [tip] at h2
        · obtain ⟨h1, h2⟩ := ends_down hE.symm hv.2 (by omega)
          rcases t.third (sQ hea) (sQ hxQ) (h1 ▸ sQ hf') hx.symm with h3 | h3
          · rw [h2, h3, ← ea2] at hjv; exact hnj hjv.symm
          · exact hv.1 (by rw [h2, h3])
      · intro p u hu hj
        by_cases hpu : p = u
        · exact Or.inl (hpu ▸ hu)
        right
        obtain ⟨f, hf, v, hE⟩ := first_edge hj.symm (Ne.symm hpu)
        obtain ⟨h1, h2⟩ := port f hf _ _ hE hu
        rcases t.third (sQ hea) (sQ hxQ) (h1 ▸ sQ hf) hx.symm with h3 | h3
        · left; rw [ea2, ← h3, ← h2]; exact hj.symm
        · right; refine joins_EC ?_; rw [← h3, ← h2]; exact hj.symm
    · push Not at h
      refine ⟨ra, ∅, hra, by rw [ea2], Or.inr rfl, fun p hp => Or.inl (joins_empty hp).symm, ?_, Or.inl rfl⟩
      intro p u hu hj
      by_cases hpu : p = u
      · exact Or.inl (hpu ▸ hu)
      right; left
      obtain ⟨f, hf, v, hE⟩ := first_edge hj.symm (Ne.symm hpu)
      obtain ⟨h1, h2⟩ := port f hf _ _ hE hu
      by_cases h3 : u.1 = ra.1
      · rw [ea2, ← h3, ← h2]; exact hj.symm
      · exact absurd (h2 ▸ hu) (h _ h3 (h1 ▸ hf))
  obtain ⟨r', E', hr', r2', hEs', Drow', hrest', hdis'⟩ : ∃ r E, r ∈ W ∧ r.2 = b ∧ (E = EC Q r ∨ E = ∅) ∧ (∀ p, Joins E r p → p = r ∨ p.2 < b) ∧
      (∀ p, ∀ u ∈ W, Joins Q p u → p ∈ W ∨ Joins Q ra p ∨ Joins E r p) ∧ (E = ∅ ∨ r ≠ rb) := by
    by_cases h : ∃ x, x ≠ rb.1 ∧ ((x, b - 1), false) ∈ Q ∧ (x, b) ∈ W
    · obtain ⟨x, hx, hxQ, hxU⟩ := h
      have hne : (x, b) ≠ rb := by intro hh; exact hx (by rw [← hh])
      have hnj : ¬ Joins Q rb (x, b) := fun hj => hne (t.acy.no_two sEW sQ dWQ (jW _ hrb _ hxU) hj).symm
      refine ⟨(x, b), EC Q (x, b), hxU, rfl, Or.inl rfl, ?_, ?_, Or.inr hne⟩
      · intro p hp
        by_contra hn
        obtain ⟨f, hf, u, v, hE, hu, hv, hj⟩ := exit hp (fun z => z = (x, b) ∨ z.2 < b) (Or.inl rfl) hn
        have hf' := EC_sub _ _ hf
        push Not at hv
        have hjv : Joins Q (x, b) v := ((hj.mono (In_sub _ _)).trans (.edge hf hE)).mono (EC_sub _ _)
        rcases hu with rfl | hu
        · have := (port' f hf' _ _ hE hxU).1
          rw [this] at hE
          rcases hE with ⟨h2, _⟩ | ⟨rfl, _⟩
          · have := congrArg Prod.snd h2; simp only at this; omega
          · have := hv.2; simp only at this; omega
        · obtain ⟨h1, h2⟩ := ends_up hE.symm hv.2 (by omega)
          rcases t.third (sQ heb) (sQ hxQ) (h1 ▸ sQ hf') hx.symm with h3 | h3
          · rw [h2, h3, ← eb2] at hjv; exact hnj hjv.symm
          · exact hv.1 (by rw [h2, h3])
      · intro p u hu hj
        by_cases hpu : p = u
        · exact Or.inl (hpu ▸ hu)
        right
        obtain ⟨f, hf, v, hE⟩ := first_edge hj.symm (Ne.symm hpu)
        obtain ⟨h1, h2⟩ := port' f hf _ _ hE hu
        rcases t.third (sQ heb) (sQ hxQ) (h1 ▸ sQ hf) hx.symm with h3 | h3
        · left; refine jab.trans ?_; rw [eb2, ← h3, ← h2]; exact hj.symm
        · right; refine joins_EC ?_; rw [← h3, ← h2]; exact hj.symm
    · push Not at h
      refine ⟨rb, ∅, hrb, by rw [eb2], Or.inr rfl, fun p hp => Or.inl (joins_empty hp).symm, ?_, Or.inl rfl⟩
      intro p u hu hj
      by_cases hpu : p = u
      · exact Or.inl (hpu ▸ hu)
      right; left
      obtain ⟨f, hf, v, hE⟩ := first_edge hj.symm (Ne.symm hpu)
      obtain ⟨h1, h2⟩ := port' f hf _ _ hE hu
      by_cases h3 : u.1 = rb.1
      · refine jab.trans ?_; rw [eb2, ← h3, ← h2]; exact hj.symm
      · exact absurd (h2 ▸ hu) (h _ h3 (h1 ▸ hf))
  have sE : E ⊆ Q := by rcases hEs with rfl | rfl <;> [exact EC_sub _ _; exact empty_subset _]
  have sE' : E' ⊆ Q := by rcases hEs' with rfl | rfl <;> [exact EC_sub _ _; exact empty_subset _]
  have nr : E ≠ ∅ → ¬ Joins Q ra r := by
    intro h hj
    exact (hdis.resolve_left h) (t.acy.no_two sEU sQ dUQ (jU _ hra _ hr) hj).symm
  have nr' : E' ≠ ∅ → ¬ Joins Q ra r' := by
    intro h hj
    exact (hdis'.resolve_left h) (t.acy.no_two sEW sQ dWQ (jW _ hrb _ hr') (jab.symm.trans hj)).symm
  have nrr : E ≠ ∅ → E' ≠ ∅ → ¬ Joins Q r r' := by
    intro h h' hj
    refine (hdis.resolve_left h) (t.acy.no_two sEU (union_subset sQ sEW) (disjoint_union_right.2 ⟨dUQ, dUW⟩) (jU _ hr _ hra) ?_)
    exact (hj.mono subset_union_left).trans (((jW _ hr' _ hrb).mono subset_union_right).trans (jab.symm.mono subset_union_left))
  have inE : ∀ f ∈ E, Joins Q r f.1 := by
    intro f hf; rcases hEs with rfl | rfl <;> [exact (mem_EC.1 hf).2; simp at hf]
  have inE' : ∀ f ∈ E', Joins Q r' f.1 := by
    intro f hf; rcases hEs' with rfl | rfl <;> [exact (mem_EC.1 hf).2; simp at hf]
  have d1 : Disjoint (EC Q ra) E := by
    rw [disjoint_left]; intro f h1 h2
    exact nr (ne_empty_of_mem h2) ((mem_EC.1 h1).2.trans (inE f h2).symm)
  have d2 : Disjoint (EC Q ra) E' := by
    rw [disjoint_left]; intro f h1 h2
    exact nr' (ne_empty_of_mem h2) ((mem_EC.1 h1).2.trans (inE' f h2).symm)
  have d3 : Disjoint E E' := by
    rw [disjoint_left]; intro f h1 h2
    exact nrr (ne_empty_of_mem h1) (ne_empty_of_mem h2) ((inE f h1).trans (inE' f h2).symm)
  have tot : EU.card + EW.card + (EC Q ra).card + E.card + E'.card ≤ T.card := by
    have h1 : EC Q ra ∪ E ∪ E' ⊆ Q := union_subset (union_subset (EC_sub _ _) sE) sE'
    have h2 := card_le_card h1
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d2, d3⟩), card_union_of_disjoint d1] at h2
    have h3 := card_sdiff_add_card_eq_card (union_subset sEU sEW)
    rw [card_union_of_disjoint dUW, ← hQ] at h3
    omega
  refine ⟨{ S := S, T := T, a := a, b := b, U := U, W := W, C := cmp Q ra, D := cmp E r, D' := cmp E' r', EU := EU, EW := EW, EQ := EC Q ra, E := E, E' := E',
            ra := ra, rb := rb, r := r, r' := r', w₁ := w₁, w₂ := w₂, v₁ := v₁, v₂ := v₂, t := t, co := co, hm := hm, he := he, ek := ek, ab := ab,
            a0 := by have := t.bd _ co.ma; omega
            bn := by have := t.bd _ co.mc; omega
            ju := ju, jl := jl, su := su, sl := sl, hU := mU, hW := mW, hEU := mEU, hEW := mEW
            hC := fun p => mem_cmp.trans ⟨joins_EC, fun h => h.mono (EC_sub _ _)⟩
            hD := fun p => mem_cmp, hD' := fun p => mem_cmp
            sQ := (EC_sub _ _).trans sQ, sE := sE.trans sQ, sE' := sE'.trans sQ
            jC := joins_EC jab, raU := hra, rU := hr, rbW := hrb, rW := hr'
            ra2 := by rw [ea2], r2 := r2, rb2 := by rw [eb2], r2' := r2'
            Drow := fun p hp => Drow p (mem_cmp.1 hp), Drow' := fun p hp => Drow' p (mem_cmp.1 hp)
            jQ := fun f hf => joins_EC (mem_EC.1 hf).2
            jE := by
              intro f hf; rcases hEs with rfl | rfl <;> [exact joins_EC (mem_EC.1 hf).2; simp at hf]
            jE' := by
              intro f hf; rcases hEs' with rfl | rfl <;> [exact joins_EC (mem_EC.1 hf).2; simp at hf]
            dE := by
              intro f hf
              have h1 := nr (ne_empty_of_mem hf)
              have h2 := inE f hf
              exact ⟨fun h => h1 ((mem_cmp.1 h).trans h2.symm), fun h => h1 ((mem_cmp.1 h).trans (h2.trans (.edge' (sE hf))).symm)⟩
            dE' := by
              intro f hf
              have h1 := nr' (ne_empty_of_mem hf)
              have h2 := inE' f hf
              exact ⟨fun h => h1 ((mem_cmp.1 h).trans h2.symm), fun h => h1 ((mem_cmp.1 h).trans (h2.trans (.edge' (sE' hf))).symm)⟩
            cov := ?_, tot := tot }, rfl, rfl⟩
  intro p hp
  have : ∃ u, (u ∈ U ∨ u ∈ W) ∧ Joins Q p u := by
    by_cases h : Joins Q p w₁
    · exact ⟨_, Or.inl w1U, h⟩
    · obtain ⟨f, hf, x, y, hE, hx, hy, -⟩ := exit (t.conn _ hp _ co.ma) (fun z => Joins Q p z) (.refl _ _) h
      by_cases f1 : f ∈ EU
      · exact ⟨x, Or.inl ((hE.in_iff (· ∈ U)).1 ((mEU f).1 f1).2).1, hx⟩
      by_cases f2 : f ∈ EW
      · exact ⟨x, Or.inr ((hE.in_iff (· ∈ W)).1 ((mEW f).1 f2).2).1, hx⟩
      · exact absurd (hx.trans (.edge (mQ f hf f1 f2) hE)) hy
  simp only [mem_cmp]
  obtain ⟨u, hu | hu, hj⟩ := this
  · rcases hrest p u hu hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases hrest' p u hu hj with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma flip_j {F : Finset Edge} {c : Cell} (h : ∀ f ∈ F, Joins F c f.1) : ∀ f ∈ F.image (fe n), Joins (F.image (fe n)) (fl n c) f.1 := by
  intro f hf
  have h1 := mem_fe.1 hf
  have h2 := h _ h1
  have h3 := h2.trans (.edge' h1)
  cases b : f.2
  · have := h3.flip n; rwa [(tip_fe_v n f b).2, fl_fl] at this
  · have := h2.flip n; rwa [(tip_fe_h n f b).1, fl_fl] at this

lemma flip_d {F : Finset Edge} {C : Finset Cell} (h : ∀ f ∈ F, f.1 ∉ C ∧ tip f ∉ C) : ∀ f ∈ F.image (fe n), f.1 ∉ C.image (fl n) ∧ tip f ∉ C.image (fl n) := by
  intro f hf
  have h1 := h _ (mem_fe.1 hf)
  rw [mem_fl, mem_fl]
  cases b : f.2
  · rw [(tip_fe_v n f b).1, (tip_fe_v n f b).2] at h1; exact h1.symm
  · rwa [(tip_fe_h n f b).1, (tip_fe_h n f b).2] at h1

/-- upside down -/
noncomputable def Arc.flip (A : Arc k m n e) : Arc k m n e where
  S := A.S.image (fl n)
  T := A.T.image (fe n)
  a := n - 1 - A.b
  b := n - 1 - A.a
  U := A.W.image (fl n)
  W := A.U.image (fl n)
  C := A.C.image (fl n)
  D := A.D'.image (fl n)
  D' := A.D.image (fl n)
  EU := A.EW.image (fe n)
  EW := A.EU.image (fe n)
  EQ := A.EQ.image (fe n)
  E := A.E'.image (fe n)
  E' := A.E.image (fe n)
  ra := fl n A.rb
  rb := fl n A.ra
  r := fl n A.r'
  r' := fl n A.r
  w₁ := fl n A.v₁
  w₂ := fl n A.v₂
  v₁ := fl n A.w₁
  v₂ := fl n A.w₂
  t := A.t.flip
  co := A.co.flip
  hm := A.hm
  he := A.he
  ek := A.ek
  ab := by have := A.ab; omega
  a0 := by have := A.bn; omega
  bn := by have := A.a0; omega
  ju := by rw [Le_flip, Joins.flip_iff, show n - 1 - (n - 1 - A.b) = A.b by ring]; exact A.jl
  jl := by rw [Ge_flip, Joins.flip_iff, show n - 1 - (n - 1 - A.a) = A.a by ring]; exact A.ju
  su := by rw [Le_flip, Joins.flip_iff, show n - 1 - (n - 1 - A.b - 1) = A.b + 1 by ring]; exact A.sl
  sl := by rw [Ge_flip, Joins.flip_iff, show n - 1 - (n - 1 - A.a + 1) = A.a - 1 by ring]; exact A.su
  hU := by
    intro p; rw [mem_fl, A.hW, Le_flip, show n - 1 - (n - 1 - A.b) = A.b by ring, ← Joins.flip_iff n, fl_fl]
  hW := by
    intro p; rw [mem_fl, A.hU, Ge_flip, show n - 1 - (n - 1 - A.a) = A.a by ring, ← Joins.flip_iff n, fl_fl]
  hEU := by
    intro f; rw [mem_fe, A.hEW, Le_flip, mem_fe, show n - 1 - (n - 1 - A.b) = A.b by ring, mem_fl, mem_fl]
    cases h : f.2
    · rw [(tip_fe_v n f h).1, (tip_fe_v n f h).2]; tauto
    · rw [(tip_fe_h n f h).1, (tip_fe_h n f h).2]
  hEW := by
    intro f; rw [mem_fe, A.hEU, Ge_flip, mem_fe, show n - 1 - (n - 1 - A.a) = A.a by ring, mem_fl, mem_fl]
    cases h : f.2
    · rw [(tip_fe_v n f h).1, (tip_fe_v n f h).2]; tauto
    · rw [(tip_fe_h n f h).1, (tip_fe_h n f h).2]
  hC := by
    intro p; rw [mem_fl, A.hC, ← Joins.flip_iff n, fl_fl]
    exact ⟨fun h => (A.jC.symm.flip n).trans h, fun h => (A.jC.flip n).trans h⟩
  hD := by intro p; rw [mem_fl, A.hD', ← Joins.flip_iff n, fl_fl]
  hD' := by intro p; rw [mem_fl, A.hD, ← Joins.flip_iff n, fl_fl]
  sQ := image_subset_image A.sQ
  sE := image_subset_image A.sE'
  sE' := image_subset_image A.sE
  jC := A.jC.symm.flip n
  raU := mem_image_of_mem _ A.rbW
  rU := mem_image_of_mem _ A.rW
  rbW := mem_image_of_mem _ A.raU
  rW := mem_image_of_mem _ A.rU
  ra2 := by simp only [fl]; rw [A.rb2]
  r2 := by simp only [fl]; rw [A.r2']
  rb2 := by simp only [fl]; rw [A.ra2]
  r2' := by simp only [fl]; rw [A.r2]
  Drow := by
    intro p hp; rcases A.Drow' _ (mem_fl.1 hp) with h | h
    · left; rw [← h, fl_fl]
    · right; simp only [fl] at h; omega
  Drow' := by
    intro p hp; rcases A.Drow _ (mem_fl.1 hp) with h | h
    · left; rw [← h, fl_fl]
    · right; simp only [fl] at h; omega
  cov := by
    intro p hp; have := A.cov _ (mem_fl.1 hp); simp only [mem_fl]; tauto
  jQ := by
    intro f hf
    exact (A.jC.symm.flip n).trans (flip_j A.jQ f hf)
  jE := flip_j A.jE'
  jE' := flip_j A.jE
  dE := flip_d A.dE'
  dE' := flip_d A.dE
  tot := by have := A.tot; simp only [card_flip]; omega

end WF
