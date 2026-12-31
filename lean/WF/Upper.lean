import WF.Arc

/-! The upper end of a floor with two arches. (The lower end is the upper end of the reflected floor.) -/

namespace WF
open Finset Relation
open scoped Classical

/-- length of an arch -/
lemma arch {F : Finset Edge} {w₁ w₂ : Cell} {a : ℤ} (h : Joins F w₁ w₂) (h1 : w₁.2 ≤ a) (h2 : w₂.2 ≤ a) (hn : ¬ Joins (Le (a - 1) F) w₁ w₂) :
    w₂.1 - w₁.1 + 2 * a - w₁.2 - w₂.2 ≤ F.card := by
  have c := hz_add_vt F
  have hh := hz_ge' h
  by_cases hs : w₁.2 ≤ a - 1 ∧ w₂.2 ≤ a - 1
  · obtain ⟨x, y, hxy, hx, hy, jx, jy⟩ := two_cross h hs.1 hs.2 hn
    have dis : Disjoint (EC (Le (a - 1) F) w₁) (EC (Le (a - 1) F) w₂) := by
      rw [disjoint_left]; intro f hf hf'
      rw [mem_EC] at hf hf'
      exact hn (hf.2.trans hf'.2.symm)
    set P : Finset Edge := {((x, a - 1), false), ((y, a - 1), false)} with hP
    have d2 : Disjoint (EC (Le (a - 1) F) w₁ ∪ EC (Le (a - 1) F) w₂) P := by
      rw [disjoint_left]; intro f hf hf'
      have : f ∈ Le (a - 1) F := by rcases mem_union.1 hf with h | h <;> exact EC_sub _ _ h
      have := (mem_Le.1 this).2
      rw [hP, mem_insert, mem_singleton] at hf'
      rcases hf' with rfl | rfl <;> simp [tip] at this
    have hu : EC (Le (a - 1) F) w₁ ∪ EC (Le (a - 1) F) w₂ ∪ P ⊆ F := by
      refine union_subset (union_subset ((EC_sub _ _).trans (Le_sub _ _)) ((EC_sub _ _).trans (Le_sub _ _))) ?_
      rw [hP, insert_subset_iff, singleton_subset_iff]; exact ⟨hx, hy⟩
    have V := vt_mono hu
    rw [vt_union d2, vt_union dis] at V
    have v1 := vt_ge' (joins_EC jx)
    have v2 := vt_ge' (joins_EC jy)
    have v3 : 2 ≤ vt P := by
      have := sum_vr_le P {a - 1}
      rw [sum_singleton] at this
      exact (vr_two (x := x) (y := y) (by simp [hP]) (by simp [hP]) hxy).trans this
    simp only at v1 v2
    omega
  · have v1 := vt_ge' h
    have v2 := vt_ge' h.symm
    omega

namespace Arc

variable {k : ℕ} {m n e : ℤ} (A : Arc k m n e)

/-- savings -/
noncomputable def al : ℤ := A.EU.card - (2 * A.a + 2 * k + 1 + e)
noncomputable def be : ℤ := A.EW.card - (2 * (n - 1 - A.b) + 2 * k + 1 + e)
noncomputable def X : ℤ := A.EQ.card - (A.b - A.a)
noncomputable def pp : ℤ := A.T.card + 1 - (2 * n + 2 * k + 2 * e)

lemma flip_al : A.flip.al = A.be := by
  show ((A.EW.image (fe n)).card : ℤ) - (2 * (n - 1 - A.b) + 2 * k + 1 + e) = _
  rw [card_flip]; rfl
lemma flip_be : A.flip.be = A.al := by
  show ((A.EU.image (fe n)).card : ℤ) - (2 * (n - 1 - (n - 1 - A.a)) + 2 * k + 1 + e) = _
  rw [card_flip]; unfold al; ring
lemma flip_X : A.flip.X = A.X := by
  show ((A.EQ.image (fe n)).card : ℤ) - (n - 1 - A.a - (n - 1 - A.b)) = _
  rw [card_flip]; unfold X; ring
lemma flip_pp : A.flip.pp = A.pp := by
  show ((A.T.image (fe n)).card : ℤ) + 1 - _ = _
  rw [card_flip]; rfl
lemma flip_a : A.flip.a = n - 1 - A.b := rfl
lemma flip_b : A.flip.b = n - 1 - A.a := rfl
lemma flip_E : (A.flip.E.card : ℤ) = A.E'.card := by show ((A.E'.image (fe n)).card : ℤ) = _; rw [card_flip]
lemma flip_E' : (A.flip.E'.card : ℤ) = A.E.card := by show ((A.E.image (fe n)).card : ℤ) = _; rw [card_flip]

/-- (F1) -/
lemma F1 : 2 * k + 1 - (A.b - A.a) + (A.al + A.be + A.X + A.E.card + A.E'.card) ≤ A.pp := by
  have := A.tot
  unfold al be X pp; omega

lemma joinU {p q : Cell} (hp : p ∈ A.U) (hq : q ∈ A.U) : Joins A.EU p q := by
  have key : ∀ p ∈ A.U, Joins A.EU A.w₁ p := by
    intro p hp
    refine (joins_EC ((A.hU p).1 hp)).mono (fun f hf => ?_)
    rw [mem_EC] at hf
    exact (A.hEU f).2 ⟨hf.1, (A.hU _).2 hf.2, (A.hU _).2 (hf.2.trans (.edge' hf.1))⟩
  exact (key p hp).symm.trans (key q hq)

lemma sEU : A.EU ⊆ A.T := fun f hf => Le_sub _ _ ((A.hEU f).1 hf).1

lemma nw : A.w₁ ≠ A.w₂ := by
  intro h; have := A.co.da; have := A.co.db; have := A.hm; have := A.he; have := A.t.bd _ A.co.ma; rw [← h] at *; omega

lemma w1U : A.w₁ ∈ A.U := (A.hU _).2 (.refl _ _)
lemma w2U : A.w₂ ∈ A.U := (A.hU _).2 A.ju

lemma rowU {p : Cell} (hp : p ∈ A.U) : p.2 ≤ A.a := joins_le_row ((A.hU p).1 hp) (joins_le_row' A.ju A.nw)

lemma rowW {p : Cell} (hp : p ∈ A.W) : A.b ≤ p.2 := by
  have := A.flip.rowU (p := fl n p) (mem_image_of_mem _ hp)
  rw [flip_a] at this; simp only [fl] at this; omega

lemma US {p : Cell} (hp : p ∈ A.U) : p ∈ A.S := A.t.joins_mem A.co.ma (((A.hU p).1 hp).mono (Le_sub _ _))

lemma inEU {f : Edge} (hf : f ∈ A.T) (h : f.1 ∈ A.U) (h2 : (tip f).2 ≤ A.a) : f ∈ A.EU := by
  have : f ∈ Le A.a A.T := mem_Le.2 ⟨hf, h2⟩
  exact (A.hEU f).2 ⟨this, h, (A.hU _).2 (((A.hU _).1 h).trans (.edge' this))⟩

lemma al_nonneg : 0 ≤ A.al := by
  have := arch (A.joinU A.w1U A.w2U) (A.rowU A.w1U) (A.rowU A.w2U) (fun h => A.su (h.mono (Le_mono' _ A.sEU)))
  have := A.co.da; have := A.co.db; have := A.hm
  unfold al; omega

lemma be_nonneg : 0 ≤ A.be := by rw [← flip_al]; exact A.flip.al_nonneg

lemma X_nonneg : 0 ≤ A.X := by
  have h1 := vt_ge' A.jC
  have h2 := hz_add_vt A.EQ
  have h3 := hz_nonneg A.EQ
  rw [A.ra2, A.rb2] at h1; unfold X; omega

structure Up (A : Arc k m n e) (G : ℤ) : Prop where
  G0 : 0 ≤ G
  Gk : G ≤ k
  ka : k + 1 ≤ A.a
  inU : ∀ p ∈ A.S, p.2 < A.a → p ∈ A.U
  tail : ∀ v, G + 1 ≤ v → v ≤ A.a → hz (Ge v A.EU) + ∑ r ∈ Icc (G + 1) (v - 1), hr A.T r ≤ 2 * k + 1 - G + A.al
  win : ∀ r, G + 1 + k ≤ r → r + k ≤ A.a - 1 → Win (hr A.T) k r
  fd : ∀ v, G + 1 ≤ v → v ≤ A.a → FD A.S A.T v
  low : e + 3 * G ≤ (Le G A.T).card
  two : ∀ r, G ≤ r → r < A.a → vr A.T r = 2

theorem up (h : (k : ℤ) + 1 ≤ A.a) : ∃ G, A.Up G := by
  have hm := A.hm
  have he := A.he
  have hb := A.bn
  have hab := A.ab
  obtain ⟨G, b₁, b₂, G0, Gk, s, j1, j2, hG⟩ := upper_end A.t A.hm (by omega) (by omega) A.co.ma A.co.mb A.co.da A.co.db
    (fun hh => A.su (hh.mono (Le_mono (by omega) _)))
  have s' : Str A.S A.T G (A.a - 1) b₁ b₂ := by
    refine ⟨s.m1, s.m2, s.r1, s.r2, fun hh => A.su ?_⟩
    have hs := Le_mono (r := k) (r' := A.a - 1) (by omega) A.T
    exact (j1.mono hs).trans (hh.trans (j2.mono hs).symm)
  have inU : ∀ p ∈ A.S, p.2 < A.a → p ∈ A.U := by
    intro p hp hr
    rw [A.hU]
    have hs := Le_mono (r := k) (r' := A.a) (by omega) A.T
    have hs' := Le_mono (r := A.a - 1) (r' := A.a) (by omega) A.T
    rcases s'.either A.t (r := A.a - 1) (by omega) le_rfl hp (by omega) with hh | hh
    · exact (j1.mono hs).trans (hh.mono hs')
    · exact A.ju.trans ((j2.mono hs).trans (hh.mono hs'))
  have eH : ∀ r, r < A.a → hr A.EU r = hr A.T r := by
    intro r hr'
    unfold hr; congr 2; ext ⟨⟨x, y⟩, b⟩; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨A.sEU h1, h2⟩
    · rintro ⟨h1, rfl, h3⟩; subst h3
      exact ⟨A.inEU h1 (inU _ (A.t.ends _ h1).1 hr') (by simp [tip]; omega), rfl, rfl⟩
  have eV : ∀ r, r < A.a → vr A.EU r = vr A.T r := by
    intro r hr'
    unfold vr; congr 2; ext ⟨⟨x, y⟩, b⟩; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨A.sEU h1, h2⟩
    · rintro ⟨h1, rfl, h3⟩; subst h3
      exact ⟨A.inEU h1 (inU _ (A.t.ends _ h1).1 hr') (by simp [tip]; omega), rfl, rfl⟩
  have eL : Le G A.EU = Le G A.T := by
    refine Subset.antisymm (Le_mono' _ A.sEU) (fun f hf => ?_)
    rw [mem_Le] at hf ⊢
    have := src_le_tip f
    exact ⟨A.inEU hf.1 (inU _ (A.t.ends _ hf.1).1 (by omega)) (by omega), hf.2⟩
  refine ⟨G, G0, Gk, h, inU, ?_, fun r h1 h2 => s'.win A.t (by omega) h1 h2 (by omega), fun v h1 h2 => s'.fd A.t (by omega) (by omega), hG, fun r h1 h2 => s'.two A.t h1 (by omega)⟩
  intro v v1 v2
  have tp := three_parts A.EU (i := G) (j := v) (by omega)
  have eS : ∑ r ∈ Icc (G + 1) (v - 1), hr A.EU r = ∑ r ∈ Icc (G + 1) (v - 1), hr A.T r := sum_congr rfl (fun r hr => eH r (by rw [mem_Icc] at hr; omega))
  rw [eL, eS, sum_two (by omega) (fun r h1 h2 => by rw [eV r (by omega)]; exact s'.two A.t h1 (by omega))] at tp
  have h1 := hz_add_vt (Ge v A.EU)
  have h2 := sum_vr_le (Ge v A.EU) (Icc v (A.a - 1))
  rw [sum_two (by omega) (fun r h1 h2 => by
    have : vr (Ge v A.EU) r = vr A.EU r := by
      unfold vr; congr 2; ext f; simp only [mem_filter, mem_Ge]
      constructor
      · rintro ⟨⟨h3, -⟩, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, by omega⟩, h4, h5⟩
    rw [this, eV r (by omega)]; exact s'.two A.t (by omega) (by omega))] at h2
  unfold al; omega

namespace Up

variable {A} {G : ℤ} (u : A.Up G)
include u

lemma joinG {v : ℤ} (v1 : G + 1 ≤ v) (v2 : v ≤ A.a) {p q : Cell} (hp : p ∈ A.U) (hq : q ∈ A.U) (p1 : v ≤ p.2) (q1 : v ≤ q.2) : Joins (Ge v A.EU) p q := by
  refine (A.t.acy.inter (Ge_sub _ _) A.sEU (u.fd v v1 v2 p (A.US hp) q (A.US hq) p1 q1) (A.joinU hp hq)).mono (fun f hf => ?_)
  rw [mem_inter, mem_Ge] at hf; exact mem_Ge.2 ⟨hf.2, hf.1.2⟩

lemma span {v : ℤ} (v1 : G + 1 ≤ v) (v2 : v ≤ A.a) : ∃ lo hi, hi - lo ≤ hz (Ge v A.EU) ∧ ∀ p ∈ A.U, v ≤ p.2 → lo ≤ p.1 ∧ p.1 ≤ hi := by
  have ne : A.ra ∈ A.U.filter (fun p => v ≤ p.2) := mem_filter.2 ⟨A.raU, by rw [A.ra2]; exact v2⟩
  obtain ⟨p, hp, hp'⟩ := exists_min_image _ Prod.fst ⟨_, ne⟩
  obtain ⟨q, hq, hq'⟩ := exists_max_image _ Prod.fst ⟨_, ne⟩
  rw [mem_filter] at hp hq
  exact ⟨p.1, q.1, hz_ge' (u.joinG v1 v2 hp.1 hq.1 hp.2 hq.2), fun w hw h => ⟨hp' w (mem_filter.2 ⟨hw, h⟩), hq' w (mem_filter.2 ⟨hw, h⟩)⟩⟩

/-- how a row at or below `a` is covered -/
theorem row_count {v y : ℤ} (v1 : G + 1 ≤ v) (v2 : v ≤ A.a) (y1 : A.a ≤ y) (y2 : y ≤ A.a + k) (y3 : v + k ≤ y) (y4 : y + k < A.b) :
    m ≤ hz (Ge v A.EU) + (rowN k A.C y).card + (rowN k A.D y \ rowN k {A.r} y).card + (rowN k A.D' y \ rowN k {A.r'} y).card := by
  obtain ⟨lo, hi, h1, h2⟩ := u.span v1 v2
  set I := Icc (lo - (k - (y - A.a))) (hi + (k - (y - A.a))) with hI
  have ha := A.a0
  have hb := A.bn
  have inI : ∀ p ∈ A.U, ∀ x, |p.1 - x| + |p.2 - y| ≤ k → x ∈ I := by
    intro p hp x hx
    have r1 := A.rowU hp
    have := neg_abs_le (p.2 - y)
    have := abs_nonneg (p.1 - x)
    have h3 := h2 p hp (by omega)
    have := neg_abs_le (p.1 - x)
    have := le_abs_self (p.1 - x)
    rw [hI, mem_Icc]; omega
  have cov : Icc 0 (m - 1) ⊆ (I ∪ rowN k A.C y) ∪ (rowN k A.D y \ rowN k {A.r} y) ∪ (rowN k A.D' y \ rowN k {A.r'} y) := by
    intro x hx
    rw [mem_Icc] at hx
    obtain ⟨p, hp, hd⟩ := A.t.cov x y hx.1 (by omega) (by omega) (by omega)
    simp only [mem_union, mem_sdiff]
    have np := abs_nonneg (p.1 - x)
    rcases A.cov p hp with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (inI p h x hd)))
    · exfalso
      have h3 := A.rowW h
      have := le_abs_self (p.2 - y); omega
    · exact Or.inl (Or.inl (Or.inr (mem_rowN.2 ⟨p, h, hd⟩)))
    · by_cases h4 : x ∈ rowN k {A.r} y
      · exact Or.inl (Or.inl (Or.inl (inI _ A.rU x (mem_rowN_single.1 h4))))
      · exact Or.inl (Or.inr ⟨mem_rowN.2 ⟨p, h, hd⟩, h4⟩)
    · refine Or.inr ⟨mem_rowN.2 ⟨p, h, hd⟩, fun h4 => ?_⟩
      rw [mem_rowN_single, A.r2'] at h4
      have := le_abs_self (A.b - y); have := abs_nonneg (A.r'.1 - x); omega
  have c1 := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have c2 := card_union_add_card_inter I (rowN k A.C y)
  have c3 : rowN k {A.ra} y ⊆ I ∩ rowN k A.C y := by
    intro x hx
    exact mem_inter.2 ⟨inI _ A.raU x (mem_rowN_single.1 hx), rowN_mono (singleton_subset_iff.2 ((A.hC _).2 (.refl _ _))) y hx⟩
  have c4 := card_le_card c3
  have c5 := rowN_single_card (k := k) A.ra y
  rw [A.ra2, abs_of_nonpos (by omega)] at c5
  have c6 : (I.card : ℤ) = hi - lo + 1 + 2 * (k - (y - A.a)) := by
    have h3 := h2 _ A.raU (by rw [A.ra2]; exact v2)
    rw [hI, Int.card_Icc]; omega
  rw [Int.card_Icc] at c1
  have hm := A.hm; have := A.he
  omega

end Up

end Arc
end WF
