import WF.Far

/-! A short gap between the arches: Section A.8 of the paper. An end is of type M if it is `long` there. -/

namespace WF
open Finset Relation
open scoped Classical

namespace Arc
variable {k : ℕ} {m n e : ℤ} (A : Arc k m n e)

lemma flip_hz (F : Finset Edge) : hz (F.image (fe n)) = hz F := hz_flip n F

/-- what the connector covers in the rows `a..a+k` -/
lemma sC_le {y : ℤ} (h1 : A.a ≤ y) (h2 : y ≤ A.a + k) : A.sC y ≤ 2 * k + 1 + hzn k A.EQ y + 2 * (vt A.EQ - (A.b - A.a)) := by
  have := cover_far' (k := k) y A.jC (by rw [A.ra2]; exact h1)
  have h3 := rowN_single_card (k := k) A.ra y
  rw [A.ra2, abs_of_nonpos (by omega)] at h3
  rw [← A.C_eq, A.rb2] at this
  unfold sC; omega

lemma X_eq : A.X = hz A.EQ + (vt A.EQ - (A.b - A.a)) := by have := hz_add_vt A.EQ; unfold X; omega
lemma v_ge : A.b - A.a ≤ vt A.EQ := by have := vt_ge' A.jC; rwa [A.ra2, A.rb2] at this

lemma sD_le (y : ℤ) : A.sD y ≤ 2 * (hzn k A.E y + vt A.E) := by
  have := cover_branch' (k := k) A.E A.r y; rw [← A.D_eq] at this; exact this
lemma sD'_le (y : ℤ) : A.sD' y ≤ 2 * (hzn k A.E' y + vt A.E') := by
  have := cover_branch' (k := k) A.E' A.r' y; rw [← A.D'_eq] at this; exact this

namespace Up
variable {A} {G : ℤ} (u : A.Up G)
include u

/-- from (F5) -/
lemma al_big (h : k + G + 2 ≤ A.a - k) : e * (A.a - k) - e ≤ (2 * k + 1) * A.al := by
  obtain ⟨h1, h2⟩ := u.F5 (by omega)
  have he := A.he
  have hk := A.ek
  have G0 := u.G0
  have p1 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ A.al - e - G)
  have p2 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e) G0
  have p3 := mul_nonneg (by omega : 0 ≤ e) (by omega : 0 ≤ 2 * (A.al - e - G) - (A.a - 3 * k - 2 - G))
  nlinarith

/-- (F10) -/
lemma F10 (s0 : 0 < A.a - k) (sG : A.a - k ≤ G) (hb' : A.a + (G + 1 - (A.a - k)) + k < A.b) :
    e + G ≤ A.al + 2 * (A.X + A.E.card + A.E'.card) := by
  have hm := A.hm
  have Gk := u.Gk
  have h1 := u.row_count (v := G + 1) (y := A.a + (G + 1 - (A.a - k))) le_rfl (by omega) (by omega) (by omega) (by omega) hb'
  have h2 := u.tail (G + 1) le_rfl (by omega)
  rw [Icc_eq_empty (by omega), sum_empty] at h2
  have h3 := A.sC_le (y := A.a + (G + 1 - (A.a - k))) (by omega) (by omega)
  have h4 := A.sD_le (A.a + (G + 1 - (A.a - k)))
  have h5 := A.sD'_le (A.a + (G + 1 - (A.a - k)))
  have h6 := hzn_le_hz (k := k) A.EQ (A.a + (G + 1 - (A.a - k)))
  have h7 := hzn_le_hz (k := k) A.E (A.a + (G + 1 - (A.a - k)))
  have h8 := hzn_le_hz (k := k) A.E' (A.a + (G + 1 - (A.a - k)))
  have h9 := hz_add_vt A.E
  have h10 := hz_add_vt A.E'
  have h11 := A.X_eq
  have h12 := A.v_ge
  have h13 := hz_nonneg A.EQ
  unfold sC at h3; unfold sD at h4; unfold sD' at h5
  omega

/-- (F11) -/
lemma F11 (hn : 4 * (k : ℤ) + 2 < n) {H : ℤ} (u' : A.flip.Up H) : e + G + H - (A.b - A.a) ≤ A.pp := by
  have hm := A.hm
  have he := A.he
  have Gk := u.Gk
  have Hk := u'.Gk
  have ka := u.ka
  have kb := u'.ka
  have G0 := u.G0
  have H0 := u'.G0
  rw [flip_a] at kb
  have hab := A.ab
  have hbn := A.bn
  -- edges
  have low' : e + 3 * H ≤ (Ge (n - 1 - H) A.T).card := by
    have := u'.low
    have h2 : Le H A.flip.T = (Ge (n - 1 - H) A.T).image (fe n) := Le_flip n H A.T
    rw [h2, card_flip] at this; exact this
  have two' : ∀ r, A.b ≤ r → r < n - 1 - H → vr A.T r = 2 := by
    intro r h1 h2
    have := u'.two (n - 2 - r) (by omega) (by rw [flip_a]; omega)
    have h3 : vr A.flip.T (n - 2 - r) = vr A.T (n - 2 - (n - 2 - r)) := vr_flip n (n - 2 - r) A.T
    rw [h3, show n - 2 - (n - 2 - r) = r by ring] at this; exact this
  have tp := three_parts A.T (i := G) (j := n - 1 - H) (by omega)
  have sp1 := sum_split (fun r => vr A.T r) (i := G) (j := A.a) (l := n - 1 - H - 1) (by omega) (by omega)
  have sp2 := sum_split (fun r => vr A.T r) (i := A.a) (j := A.b) (l := n - 1 - H - 1) (by omega) (by omega)
  have s1 : ∑ r ∈ Icc G (A.a - 1), vr A.T r = 2 * (A.a - 1 + 1 - G) := sum_two (by omega) (fun r h1 h2 => u.two r h1 (by omega))
  have s3 : ∑ r ∈ Icc A.b (n - 1 - H - 1), vr A.T r = 2 * (n - 1 - H - 1 + 1 - A.b) := sum_two (by omega) (fun r h1 h2 => two' r h1 (by omega))
  have s2 : A.b - A.a ≤ ∑ r ∈ Icc A.a (A.b - 1), vr A.T r := by
    have : ∑ r ∈ Icc A.a (A.b - 1), (1 : ℤ) ≤ ∑ r ∈ Icc A.a (A.b - 1), vr A.T r := by
      refine sum_le_sum (fun r hr => ?_)
      rw [mem_Icc] at hr
      obtain ⟨x, hx⟩ := cross_v A.jC (c := r) (by rw [A.ra2]; exact hr.1) (by rw [A.rb2]; omega)
      exact vr_pos (A.sQ hx)
    rw [sum_const, Int.card_Icc, nsmul_eq_mul, mul_one] at this; omega
  -- a row between the ends
  obtain ⟨z₁, hz1, w1⟩ := A.t.cov 0 (G + k + 1) le_rfl (by omega) (by omega) (by omega)
  obtain ⟨z₂, hz2, w2⟩ := A.t.cov (m - 1) (G + k + 1) (by omega) (by omega) (by omega) (by omega)
  have p1 := abs_nonneg (z₁.2 - (G + k + 1))
  have p2 := abs_nonneg (z₂.2 - (G + k + 1))
  have b1 := abs_nonneg (z₁.1 - 0)
  have b2 := abs_nonneg (z₂.1 - (m - 1))
  have q1 := le_abs_self (z₁.2 - (G + k + 1))
  have q2 := le_abs_self (z₂.2 - (G + k + 1))
  have q3 := neg_abs_le (z₁.2 - (G + k + 1))
  have q4 := neg_abs_le (z₂.2 - (G + k + 1))
  have jg := u.fd (G + 1) le_rfl (by omega) _ hz1 _ hz2 (by omega) (by omega)
  have jl : Joins (Le (n - 1 - H - 1) A.T) z₁ z₂ := by
    have h1 : FD (A.S.image (fl n)) (A.T.image (fe n)) (H + 1) := u'.fd (H + 1) le_rfl (by rw [flip_a]; omega)
    rw [FD_flip, show n - 1 - (H + 1) = n - 1 - H - 1 by ring] at h1
    exact h1 _ hz1 _ hz2 (by omega) (by omega)
  have hw := wall_h w1 w2 (A.t.inter jg jl)
  rw [hz_band] at hw
  unfold pp
  have hr := u.low
  omega

end Up

/-- the rest of the connector and the first branch lie below row `a` -/
lemma row_EQE {f : Edge} (hf : f ∈ A.E) : A.a < (tip f).2 := by
  have h1 := A.Drow f.1 ((A.hD _).2 (A.jE f hf))
  have h2 := A.Drow (tip f) ((A.hD _).2 ((A.jE f hf).trans (.edge' hf)))
  obtain ⟨⟨x, y⟩, b⟩ := f
  have hr := A.r2
  cases b
  · simp only [tip_v] at *
    rcases h1 with h1 | h1
    · have := congrArg Prod.snd h1; simp only at this; omega
    · omega
  · simp only [tip_h] at *
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have h3 := congrArg Prod.fst h1; have h4 := congrArg Prod.fst h2; simp only at h3 h4; omega
    · exact h2
    · exact h1
    · exact h1

/-- on a path that stays below row `a` and starts in `C` nothing but edges of the connector is used -/
lemma stay {c : ℤ} (hc : A.a ≤ c) {P : Finset Edge} (hP : P ⊆ A.EU ∪ A.EQ ∪ A.E) {p w : Cell} (hp : p ∈ A.C) (h : Joins (Ge (c + 1) P) p w) : w ∈ A.C := by
  unfold Joins at h
  induction h with
  | refl => exact hp
  | @tail u v _ h2 ih =>
    obtain ⟨f, hf, hE⟩ := h2
    rw [mem_Ge] at hf
    have h3 := hP hf.1
    rw [mem_union, mem_union] at h3
    rcases h3 with (h3 | h3) | h3
    · exfalso
      have := mem_Le.1 ((A.hEU f).1 h3).1
      have := src_le_tip f; omega
    · exact (A.hC _).2 (((A.hC _).1 ih).trans (.edge h3 hE))
    · exfalso
      have := A.dE f h3
      rcases hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact this.1 ih
      · exact this.2 ih

/-- (F13), the count of vertical edges -/
lemma F13 {z₁ z₂ : Cell} {P : Finset Edge} (hP : P ⊆ A.EU ∪ A.EQ ∪ A.E) (hj : Joins P z₁ z₂) {f : Edge} (hf : f ∈ P) (hfp : ¬ Joins (A.T.erase f) z₁ z₂)
    (bf : f.2 = true) (hfE : f ∈ A.EQ ∨ f ∈ A.E) :
    f.1.2 - A.a ≤ max (z₁.2 - A.a) 0 + max (z₂.2 - A.a) 0 + (vt A.EQ - (A.b - A.a)) + vt A.E := by
  have hv := A.v_ge
  have hv' := vt_nonneg A.E
  have hPT : P ⊆ A.T := hP.trans (union_subset (union_subset A.sEU A.sQ) A.sE)
  rcases hfE with hq | hd
  swap
  · have := vt_ge' (A.jE f hd); rw [A.r2] at this; omega
  by_cases hy : f.1.2 ≤ max A.a (max z₁.2 z₂.2)
  · omega
  push Not at hy
  -- the two halves of the path
  have htip : (tip f).2 = f.1.2 := by obtain ⟨⟨x, y⟩, b⟩ := f; simp only at bf; subst bf; rfl
  have fC : f.1 ∈ A.C := (A.hC _).2 (A.jQ f hq)
  have tC : tip f ∈ A.C := (A.hC _).2 ((A.jQ f hq).trans (.edge' hq))
  have hs : P.erase f ⊆ P := erase_subset _ _
  have hsT : P.erase f ⊆ A.T.erase f := erase_subset_erase _ hPT
  obtain ⟨p, q, hp, hq', pC, qC, pr, qr, hpq⟩ : ∃ p q : Cell, Joins (P.erase f) p z₁ ∧ Joins (P.erase f) q z₂ ∧ p ∈ A.C ∧ q ∈ A.C ∧ p.2 = f.1.2 ∧ q.2 = f.1.2 ∧ ¬ Joins (A.T.erase f) p q := by
    rw [← insert_erase hf] at hj
    rcases use_edge hj with h | ⟨p, q, hE, h1, h2⟩
    · exact absurd (h.mono hsT) hfp
    · refine ⟨p, q, h1.symm, h2, ?_, ?_, ?_, ?_, A.t.acy.ends (hPT hf) hE⟩ <;> rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | assumption | rfl
  have cross : ∀ c, max A.a (max z₁.2 z₂.2) ≤ c → c < f.1.2 → 2 ≤ vr A.EQ c := by
    intro c c1 c2
    have side : ∀ p z : Cell, p ∈ A.C → p.2 = f.1.2 → z.2 ≤ c → Joins (P.erase f) p z → ∃ x, ((x, c), false) ∈ A.EQ ∧ Joins (Ge (c + 1) (P.erase f)) p (x, c + 1) := by
      intro p z pC pr zc h
      obtain ⟨x, hx, h3⟩ := exit_up h (r := c + 1) (by omega) (by omega)
      rw [show c + 1 - 1 = c by ring] at hx
      have h4 := A.stay (by omega) (hs.trans hP) pC h3
      refine ⟨x, ?_, h3⟩
      have h5 := hP (hs hx)
      rw [mem_union, mem_union] at h5
      rcases h5 with (h5 | h5) | h5
      · have := (mem_Le.1 ((A.hEU _).1 h5).1).2; simp only [tip_v] at this; omega
      · exact h5
      · exact absurd h4 (A.dE _ h5).2
    obtain ⟨x, hx, jx⟩ := side p z₁ pC pr (by omega) hp
    obtain ⟨y, hy, jy⟩ := side q z₂ qC qr (by omega) hq'
    refine vr_two hx hy (fun hxy => hpq ?_)
    subst hxy
    exact ((jx.mono (Ge_sub _ _)).trans (jy.mono (Ge_sub _ _)).symm).mono hsT
  have one : ∀ c, A.a ≤ c → c < A.b → 1 ≤ vr A.EQ c := by
    intro c c1 c2
    obtain ⟨x, hx⟩ := cross_v A.jC (c := c) (by rw [A.ra2]; exact c1) (by rw [A.rb2]; exact c2)
    exact vr_pos hx
  set M := max A.a (max z₁.2 z₂.2) with hM
  have hab := A.ab
  have hsum : ∑ c ∈ Icc A.a (max A.b f.1.2), ((if c < A.b then 1 else 0) + (if M ≤ c ∧ c < f.1.2 then 1 else 0) : ℤ) ≤ ∑ c ∈ Icc A.a (max A.b f.1.2), vr A.EQ c := by
    refine sum_le_sum (fun c hc => ?_)
    rw [mem_Icc] at hc
    split_ifs with h1 h2 h2
    · have := cross c h2.1 h2.2; omega
    · have := one c hc.1 h1; omega
    · have := cross c h2.1 h2.2; omega
    · have := vr_nonneg A.EQ c; omega
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const] at hsum
  have e1 : (Icc A.a (max A.b f.1.2)).filter (fun c => c < A.b) = Icc A.a (A.b - 1) := by ext c; simp only [mem_filter, mem_Icc]; omega
  have e2 : (Icc A.a (max A.b f.1.2)).filter (fun c => M ≤ c ∧ c < f.1.2) = Icc M (f.1.2 - 1) := by ext c; simp only [mem_filter, mem_Icc]; omega
  rw [e1, e2, Int.card_Icc, Int.card_Icc] at hsum
  simp only [nsmul_eq_mul, mul_one] at hsum
  have := sum_vr_le A.EQ (Icc A.a (max A.b f.1.2))
  omega

/-- the horizontal edges of the wall path that count in (F4) -/
noncomputable def AQ (P : Finset Edge) : Finset Edge := (P ∩ A.EQ).filter (fun e => e.2 = true)
noncomputable def AE (P : Finset Edge) : Finset Edge := (P ∩ A.E).filter (fun e => e.2 = true)

/-- **(F4)** at an end of type M whose row `a` is not reached by the other branch. -/
theorem F4 {G : ℤ} (u : A.Up G) (sG : G < A.a - k) (hz' : (k : ℤ) < A.b - A.a) (hD : rowN k A.D' A.a = ∅) :
    ∃ (c : ℤ) (P : Finset Edge), P ⊆ A.EU ∪ A.EQ ∪ A.E ∧ 0 ≤ c ∧ e * (A.a - k + k) ≤ (2 * k + 1) * c ∧ c ≤ A.al + (A.AQ P).card + (A.AE P).card ∧
      ∀ f ∈ A.AQ P ∪ A.AE P, c + (f.1.2 - A.a) ≤ A.al + (A.AQ P).card + (A.AE P).card + (vt A.EQ - (A.b - A.a)) + vt A.E := by
  have hm := A.hm
  have he := A.he
  have hk := A.ek
  have hab := A.ab
  have hbn := A.bn
  have G0 := u.G0
  have ka := u.ka
  have inn : ∀ z ∈ A.S, ∀ x : ℤ, |z.1 - x| + |z.2 - A.a| ≤ k → z ∈ A.U ∨ z ∈ A.C ∨ z ∈ A.D := by
    intro z hz x hd
    have := abs_nonneg (z.1 - x)
    have := le_abs_self (z.2 - A.a)
    rcases A.cov z hz with h | h | h | h | h
    · exact Or.inl h
    · have := A.rowW h; omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have : x ∈ rowN k A.D' A.a := mem_rowN.2 ⟨z, h, hd⟩
      rw [hD] at this; simp at this
  obtain ⟨z₁, hz1, w1⟩ := A.t.cov 0 A.a le_rfl (by omega) (by omega) (by omega)
  obtain ⟨z₂, hz2, w2⟩ := A.t.cov (m - 1) A.a (by omega) (by omega) (by omega) (by omega)
  have p1 := abs_nonneg (z₁.2 - A.a)
  have p2 := abs_nonneg (z₂.2 - A.a)
  have b1 := abs_nonneg (z₁.1 - 0)
  have b2 := abs_nonneg (z₂.1 - (m - 1))
  have q3 := neg_abs_le (z₁.2 - A.a)
  have q4 := neg_abs_le (z₂.2 - A.a)
  set F := A.EU ∪ A.EQ ∪ A.E with hF
  have hFT : F ⊆ A.T := union_subset (union_subset A.sEU A.sQ) A.sE
  have toU : ∀ z, z ∈ A.U ∨ z ∈ A.C ∨ z ∈ A.D → Joins F A.ra z := by
    have s1 : A.EU ⊆ F := subset_union_left.trans subset_union_left
    have s2 : A.EQ ⊆ F := subset_union_right.trans subset_union_left
    have s3 : A.E ⊆ F := subset_union_right
    rintro z (h | h | h)
    · exact (A.joinU A.raU h).mono s1
    · exact ((A.hC _).1 h).mono s2
    · exact ((A.joinU A.raU A.rU).mono s1).trans (((A.hD _).1 h).mono s3)
  have jF : Joins F z₁ z₂ := (toU _ (inn _ hz1 _ w1)).symm.trans (toU _ (inn _ hz2 _ w2))
  have hacy := A.t.acy
  set P := Pth A.T z₁ z₂ with hPdef
  have hPF : P ⊆ F := Pth_sub hFT jF
  have hjP : Joins P z₁ z₂ := hacy.pth (jF.mono hFT)
  set v := min A.a (min z₁.2 z₂.2) with hv
  have hPv : P ⊆ Ge v A.T := Pth_sub (Ge_sub _ _) (u.fd v (by omega) (by omega) _ hz1 _ hz2 (by omega) (by omega))
  have hw := wall_h w1 w2 hjP
  have split : hz P ≤ hz (Ge v A.EU) + (A.AQ P).card + (A.AE P).card := by
    have h1 : P.filter (fun e => e.2 = true) ⊆ (Ge v A.EU).filter (fun e => e.2 = true) ∪ A.AQ P ∪ A.AE P := by
      intro f hf
      rw [mem_filter] at hf
      have h2 := hPF hf.1
      have h3 := (mem_Ge.1 (hPv hf.1)).2
      rw [hF, mem_union, mem_union] at h2
      rw [mem_union, mem_union]
      unfold AQ AE
      simp only [mem_filter, mem_inter, mem_Ge]
      rcases h2 with (h2 | h2) | h2
      · exact Or.inl (Or.inl ⟨⟨h2, h3⟩, hf.2⟩)
      · exact Or.inl (Or.inr ⟨⟨hf.1, h2⟩, hf.2⟩)
      · exact Or.inr ⟨⟨hf.1, h2⟩, hf.2⟩
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    unfold hz; exact_mod_cast h2
  obtain ⟨M, M0, M1, M2⟩ := u.queue (r := A.a) le_rfl
  have hM := M2 v (by omega) (by omega)
  have ht := u.tail v (by omega) (by omega)
  have main : e + G + M + (max (z₁.2 - A.a) 0 + max (z₂.2 - A.a) 0) ≤ A.al + (A.AQ P).card + (A.AE P).card := by
    rcases abs_cases (z₁.2 - A.a) with h3 | h3 <;> rcases abs_cases (z₂.2 - A.a) with h4 | h4 <;> omega
  refine ⟨e + G + M, P, hPF, by omega, ?_, by omega, ?_⟩
  · have p1 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e) G0
    have p2 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) M0
    have p3 := mul_nonneg (by omega : 0 ≤ e) (by omega : 0 ≤ 2 * M + 2 * k + 1 + G - A.a)
    nlinarith
  · intro f hf
    unfold AQ AE at hf
    simp only [mem_union, mem_filter, mem_inter] at hf
    have hfP : f ∈ P := by tauto
    have bf : f.2 = true := by tauto
    have := A.F13 hPF hjP hfP (mem_filter.1 hfP).2 bf (by tauto)
    omega


/-- what every near floor has to satisfy -/
def Good (A : Arc k m n e) : Prop := e * (n - 4 * k - 2 + k) ≤ (2 * k + 1) * A.pp

lemma good_flip (h : A.flip.Good) : A.Good := by unfold Good at *; rwa [flip_pp] at h

/-- savings against the length of an end, in every case -/
lemma al_any : e * (A.a - k) - e * (2 * k + 1) ≤ (2 * k + 1) * A.al := by
  have he := A.he
  have h0 := mul_nonneg (by positivity : (0 : ℤ) ≤ 2 * k + 1) A.al_nonneg
  by_cases h : A.a - k ≤ 2 * k + 1
  · nlinarith [mul_nonneg (by omega : 0 ≤ e) (by omega : 0 ≤ 2 * (k : ℤ) + 1 - (A.a - k))]
  · obtain ⟨G, u⟩ := A.up (by omega)
    have := u.al_big (by have := u.Gk; omega)
    nlinarith [mul_nonneg (by omega : 0 ≤ e) (Int.natCast_nonneg k)]

lemma be_any : e * (n - 1 - A.b - k) - e * (2 * k + 1) ≤ (2 * k + 1) * A.be := by
  have := A.flip.al_any; rwa [flip_al, flip_a] at this

lemma P_nonneg : 0 ≤ A.al ∧ 0 ≤ A.be ∧ 0 ≤ A.X ∧ (0 : ℤ) ≤ A.E.card ∧ (0 : ℤ) ≤ A.E'.card :=
  ⟨A.al_nonneg, A.be_nonneg, A.X_nonneg, by positivity, by positivity⟩

/-- Step 0 -/
lemma step0 (h : A.b - A.a ≤ k) : A.Good := by
  have h1 := A.al_any
  have h2 := A.be_any
  have h3 := A.F1
  have h4 := A.P_nonneg
  have he := A.he
  have hk := A.ek
  have h5 : (2 * (k : ℤ) + 1) * (2 * k + 1 - (A.b - A.a) + (A.al + A.be)) ≤ (2 * k + 1) * A.pp := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  unfold Good
  nlinarith [mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (Int.natCast_nonneg k), mul_nonneg (by omega : 0 ≤ (k : ℤ) - (A.b - A.a)) (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e)]

/-- (F12): at an end of type M the other branch does not reach row `a`, or we are done. -/
lemma F12 {G : ℤ} (u : A.Up G) (sG : G < A.a - k) (hz1 : (k : ℤ) < A.b - A.a) (hz2 : A.b - A.a ≤ 2 * k + 1) : rowN k A.D' A.a = ∅ ∨ A.Good := by
  by_cases hD : rowN k A.D' A.a = ∅
  · exact Or.inl hD
  right
  have hm := A.hm
  have he := A.he
  have hk := A.ek
  have Gk := u.Gk
  have G0 := u.G0
  have a0 := A.a0
  have ab := A.ab
  have cl := climb (k := k) A.E' A.r' A.a (by rw [A.r2', abs_of_nonneg (by omega)]; exact hz1)
  rw [← A.D'_eq, A.r2', abs_of_nonneg (by omega : 0 ≤ A.b - A.a)] at cl
  have pos : 0 < (rowN k A.D' A.a).card := card_pos.2 (nonempty_of_ne_empty hD)
  have h1 := u.row_count (v := A.a - k) (y := A.a) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  have h2 := u.tail (A.a - k) (by omega) (by omega)
  have h2' := sum_nonneg (fun r (_ : r ∈ Icc (G + 1) (A.a - k - 1)) => hr_nonneg A.T r)
  have h3 := A.sC_le (y := A.a) le_rfl (by omega)
  have h4 := A.sD_le A.a
  have h5 : (rowN k A.D' A.a \ rowN k {A.r'} A.a).card ≤ (rowN k A.D' A.a).card := card_le_card sdiff_subset
  have h6 := hzn_le_hz (k := k) A.EQ A.a
  have h7 := hzn_le_hz (k := k) A.E A.a
  have h9 := hz_add_vt A.E
  have h11 := A.X_eq
  have h12 := A.v_ge
  have h13 := hz_nonneg A.EQ
  unfold sC at h3; unfold sD at h4
  have hF1 := A.F1
  have hP := A.P_nonneg
  have key : 2 * k + e + G + 1 ≤ 2 * A.pp := by omega
  have key2 : k + 1 + A.al + A.be ≤ A.pp := by omega
  have key2' : (2 * (k : ℤ) + 1) * (k + 1 + A.al + A.be) ≤ (2 * k + 1) * A.pp := mul_le_mul_of_nonneg_left key2 (by positivity)
  have key' : (2 * (k : ℤ) + 1) * (2 * k + e + G + 1) ≤ (2 * k + 1) * (2 * A.pp) := mul_le_mul_of_nonneg_left key (by positivity)
  have a1 := A.al_any
  have a2 := A.be_any
  have hz' : 0 ≤ e * (2 * k + 1 - (A.b - A.a)) := mul_nonneg (by omega) (by omega)
  have ke := mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (Int.natCast_nonneg k)
  unfold Good
  by_cases c1 : k + G + 2 ≤ A.a - k
  · have := u.al_big c1
    nlinarith
  by_cases c2 : 2 * k + 1 < n - 1 - A.b - k
  · obtain ⟨H, u'⟩ := A.flip.up (by rw [flip_a]; omega)
    have h := u'.al_big (by rw [flip_a]; have := u'.Gk; omega)
    rw [flip_al, flip_a] at h
    nlinarith
  · have : n - 4 * k - 2 + k ≤ 4 * k + 2 + G - (2 * k + 1 - (A.b - A.a)) := by omega
    have h8 : e * (n - 4 * k - 2 + k) ≤ e * (4 * k + 2 + G) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) G0, mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (by omega : 0 ≤ e)]

lemma AQ_le (P : Finset Edge) : ((A.AQ P).card : ℤ) ≤ hz A.EQ := by
  unfold AQ hz; exact_mod_cast card_le_card (filter_subset_filter _ inter_subset_right)
lemma AE_le (P : Finset Edge) : ((A.AE P).card : ℤ) ≤ hz A.E := by
  unfold AE hz; exact_mod_cast card_le_card (filter_subset_filter _ inter_subset_right)

/-- everything about one end of type M in numbers: `c` with `K c ≥ e(s+k)`, `del = P - c` -/
theorem typeM {G : ℤ} (u : A.Up G) (sG : G < A.a - k) (hz1 : (k : ℤ) < A.b - A.a) (hD : rowN k A.D' A.a = ∅) :
    ∃ (c : ℤ) (P : Finset Edge), 0 ≤ c ∧ e * (A.a - k + k) ≤ (2 * k + 1) * c ∧ c ≤ A.al + (A.AQ P).card + (A.AE P).card ∧
      ∀ f ∈ A.AQ P ∪ A.AE P, A.be + (f.1.2 - A.a) ≤ A.al + A.be + A.X + A.E.card + A.E'.card - c := by
  obtain ⟨c, P, -, h1, h2, h3, h4⟩ := A.F4 u sG hz1 hD
  refine ⟨c, P, h1, h2, h3, fun f hf => ?_⟩
  have h5 := h4 f hf
  have h6 := A.AQ_le P
  have h7 := A.AE_le P
  have h8 := hz_add_vt A.E
  have h9 := A.X_eq
  have h10 := A.P_nonneg
  omega

/-- type M against type N -/
lemma caseMN {G : ℤ} (u : A.Up G) (sG : G < A.a - k) (hz1 : (k : ℤ) < A.b - A.a) (hz2 : A.b - A.a ≤ 2 * k + 1) (hD : rowN k A.D' A.a = ∅) (ht : n - 1 - A.b - k ≤ 0) : A.Good := by
  obtain ⟨c, P, h1, h2, h3, -⟩ := A.typeM u sG hz1 hD
  have h6 := A.AQ_le P
  have h7 := A.AE_le P
  have h8 := hz_add_vt A.E
  have h8' := vt_nonneg A.E
  have h9 := A.X_eq
  have h10 := A.P_nonneg
  have h11 := A.v_ge
  have h12 := A.F1
  have he := A.he
  have key : c ≤ A.pp := by omega
  have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
  have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold Good; linarith

/-- type S against type N -/
lemma caseSN {G : ℤ} (u : A.Up G) (sG : A.a - k ≤ G) (hz2 : A.b - A.a ≤ 2 * k + 1) (hn : 4 * (k : ℤ) + 2 < n) (ht : n - 1 - A.b - k ≤ 0) : A.Good := by
  have ka := u.ka
  have Gk := u.Gk
  have h1 := u.F10 (by omega) sG (by omega)
  have h12 := A.F1
  have h10 := A.P_nonneg
  have he := A.he
  have hk := A.ek
  have key : e + (A.a - k) ≤ 2 * A.pp := by omega
  have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
  have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold Good
  nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ A.a - k)]

/-- type S twice -/
lemma caseSS {G H : ℤ} (u : A.Up G) (u' : A.flip.Up H) (sG : A.a - k ≤ G) (sH : n - 1 - A.b - k ≤ H) (hz2 : A.b - A.a ≤ 2 * k + 1) (hn : 4 * (k : ℤ) + 2 < n) : A.Good := by
  have ka := u.ka
  have Gk := u.Gk
  have kb := u'.ka
  have Hk := u'.Gk
  rw [flip_a] at kb
  have h12 := A.F1
  have h10 := A.P_nonneg
  have he := A.he
  have hk := A.ek
  have h1 := u.F10 (by omega) sG
  have h2 := u'.F10 (by rw [flip_a]; omega) (by rw [flip_a]; omega)
  rw [flip_al, flip_X, flip_E, flip_E', flip_a, flip_b] at h2
  have h3 := u.F11 hn u'
  have fin : ∀ x : ℤ, x ≤ 2 * A.pp → 2 * (e * (n - 4 * k - 2 + k)) ≤ (2 * k + 1) * x → A.Good := by
    intro x h4 h5
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℤ) ≤ 2 * k + 1)
    unfold Good; linarith
  by_cases c1 : A.a + (G + 1 - (A.a - k)) + k < A.b
  · have h1 := h1 c1
    by_cases c2 : n - 1 - A.b + (H + 1 - (n - 1 - A.b - k)) + k < n - 1 - A.a
    · have h2 := h2 c2
      -- both ends by the second alternative
      by_cases gh : H ≤ G
      · refine fin (e + G) (by omega) ?_
        have : e * (n - 4 * k - 2 + k) ≤ e * (2 * G + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 4 * e) u.G0]
      · refine fin (e + H) (by omega) ?_
        have : e * (n - 4 * k - 2 + k) ≤ e * (2 * H + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 4 * e) u'.G0]
    · refine fin (e + (A.a - k)) (by omega) ?_
      have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ A.a - k)]
  · by_cases c2 : n - 1 - A.b + (H + 1 - (n - 1 - A.b - k)) + k < n - 1 - A.a
    · have h2 := h2 c2
      refine fin (e + (n - 1 - A.b - k)) (by omega) ?_
      have : e * (n - 4 * k - 2 + k) ≤ e * (n - 1 - A.b - k + k) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ n - 1 - A.b - k)]
    · refine fin (2 * (e - 1 + (n - 4 * k - 2))) (by omega) ?_
      nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e) (by omega : 0 ≤ n - 4 * k - 3), mul_nonneg (by omega : 0 ≤ (k : ℤ)) (by omega : 0 ≤ e - 1)]

lemma AQ_mem {P : Finset Edge} {f : Edge} (h : f ∈ A.AQ P) : f ∈ A.EQ ∧ f.2 = true := by
  unfold AQ at h; simp only [mem_filter, mem_inter] at h; exact ⟨h.1.2, h.2⟩
lemma AE_mem {P : Finset Edge} {f : Edge} (h : f ∈ A.AE P) : f ∈ A.E ∧ f.2 = true := by
  unfold AE at h; simp only [mem_filter, mem_inter] at h; exact ⟨h.1.2, h.2⟩

/-- type M twice -/
lemma caseMM {G H : ℤ} (u : A.Up G) (u' : A.flip.Up H) (sG : G < A.a - k) (sH : H < n - 1 - A.b - k) (hz1 : (k : ℤ) < A.b - A.a) (hz2 : A.b - A.a ≤ 2 * k + 1)
    (hD : rowN k A.D' A.a = ∅) (hD' : rowN k A.flip.D' A.flip.a = ∅) : A.Good := by
  obtain ⟨c, P, h1, h2, h3, h4⟩ := A.typeM u sG hz1 hD
  obtain ⟨c', P', h1', h2', h3', h4'⟩ := A.flip.typeM u' (by rw [flip_a]; exact sH) (by rw [flip_a, flip_b]; omega) hD'
  simp only [flip_al, flip_be, flip_X, flip_E, flip_E', flip_a] at h2' h3' h4'
  have h6 := A.AQ_le P
  have h7 := A.AE_le P
  have h7' := A.flip.AE_le P'
  have h8 := hz_add_vt A.E
  have h8' := hz_add_vt A.E'
  have h8a := vt_nonneg A.E
  have h8b := vt_nonneg A.E'
  have e1 : hz A.flip.E = hz A.E' := hz_flip n A.E'
  rw [e1] at h7'
  have h9 := A.X_eq
  have h10 := A.P_nonneg
  have h11 := A.v_ge
  have h12 := A.F1
  have he := A.he
  have hk := A.ek
  unfold Good
  by_cases hd : Disjoint (A.AQ P) ((A.flip.AQ P').image (fe n))
  · have hc : (A.AQ P).card + (A.flip.AQ P').card ≤ (A.EQ.filter (fun e => e.2 = true)).card := by
      rw [← card_flip n (A.flip.AQ P'), ← card_union_of_disjoint hd]
      refine card_le_card (union_subset (fun f hf => mem_filter.2 (A.AQ_mem hf)) (fun f hf => ?_))
      have h13 := A.flip.AQ_mem (mem_fe.1 hf)
      have h14 : fe n f ∈ A.EQ.image (fe n) := h13.1
      rw [mem_fe, fe_fe] at h14
      exact mem_filter.2 ⟨h14, by have := h13.2; rwa [fe_snd] at this⟩
    have hc' : ((A.AQ P).card : ℤ) + (A.flip.AQ P').card ≤ hz A.EQ := by unfold hz; exact_mod_cast hc
    have key : c + c' ≤ A.pp := by omega
    have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
    have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) + e * (n - 1 - A.b - k + k) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · rw [not_disjoint_iff] at hd
    obtain ⟨f, f1, f2⟩ := hd
    have g1 := h4 f (mem_union_left _ f1)
    have g2 := h4' _ (mem_union_left _ (mem_fe.1 f2))
    have hb := (A.AQ_mem f1).2
    rw [(tip_fe_h n f hb).1] at g2
    simp only [fl] at g2
    have a1 := A.al_any
    have a2 := A.be_any
    have hz3 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ 2 * (k : ℤ) + 1 - (A.b - A.a))
    have hz4 := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ A.b - A.a)
    by_cases hh : A.b - A.a ≤ 2 * (f.1.2 - A.a)
    · have key : 2 * (2 * k + 1) - (A.b - A.a) + 2 * c + 2 * A.be ≤ 2 * A.pp := by omega
      have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
      nlinarith
    · have key : 2 * (2 * k + 1) - (A.b - A.a) + 2 * c' + 2 * A.al ≤ 2 * A.pp := by omega
      have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
      nlinarith

lemma hzn_flip (F : Finset Edge) (y : ℤ) : hzn k (F.image (fe n)) y = hzn k F (n - 1 - y) := by
  unfold hzn; congr 1; refine card_filter_flip _ _ _ _ ?_
  rintro ⟨⟨x, z⟩, b⟩; cases b <;> simp [fe]
  rw [show n - 1 - z - y = -(z - (n - 1 - y)) by ring, abs_neg]

/-- type M against type S -/
lemma caseMS {G H : ℤ} (u : A.Up G) (u' : A.flip.Up H) (sG : G < A.a - k) (sH : n - 1 - A.b - k ≤ H) (hz1 : (k : ℤ) < A.b - A.a) (hz2 : A.b - A.a ≤ 2 * k + 1)
    (hD : rowN k A.D' A.a = ∅) : A.Good := by
  have kb := u'.ka
  have Hk := u'.Gk
  rw [flip_a] at kb
  obtain ⟨c, P, h1, h2, h3, h4⟩ := A.typeM u sG hz1 hD
  have h6 := A.AQ_le P
  have h7 := A.AE_le P
  have h8 := hz_add_vt A.E
  have h8a := vt_nonneg A.E
  have h9 := A.X_eq
  have h10 := A.P_nonneg
  have h11 := A.v_ge
  have h12 := A.F1
  have he := A.he
  have hk := A.ek
  have hab := A.ab
  have hm := A.hm
  have easy : c + (n - 1 - A.b - k) ≤ A.pp → A.Good := by
    intro key
    have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
    have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) + e * (n - 1 - A.b - k) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
    unfold Good
    nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e) (by omega : 0 ≤ n - 1 - A.b - k)]
  by_cases c2 : n - 1 - A.b + (H + 1 - (n - 1 - A.b - k)) + k < n - 1 - A.a
  swap
  · exact easy (by omega)
  by_cases hf : ∃ f ∈ A.AQ P ∪ A.AE P, A.b - (H + 1 - (n - 1 - A.b - k)) - k ≤ f.1.2
  · obtain ⟨f, f1, f2⟩ := hf
    have := h4 f f1
    exact easy (by omega)
  push Not at hf
  set y := n - 1 - A.b + (H + 1 - (n - 1 - A.b - k)) with hy
  have r1 := u'.row_count (v := H + 1) (y := y) le_rfl (by rw [flip_a]; omega) (by rw [flip_a]; omega) (by rw [flip_a]; omega) (by omega) (by rw [flip_b]; omega)
  have r2 := u'.tail (H + 1) le_rfl (by rw [flip_a]; omega)
  rw [Icc_eq_empty (by omega), sum_empty, flip_al] at r2
  have r3 := A.flip.sC_le (y := y) (by rw [flip_a]; omega) (by rw [flip_a]; omega)
  have r4 := A.flip.sD_le y
  have r5 := A.flip.sD'_le y
  have e1 : hzn k A.flip.EQ y = hzn k A.EQ (n - 1 - y) := hzn_flip A.EQ y
  have e2 : hzn k A.flip.E' y = hzn k A.E (n - 1 - y) := hzn_flip A.E y
  have e3 : vt A.flip.EQ = vt A.EQ := vt_flip n A.EQ
  have e4 : vt A.flip.E' = vt A.E := vt_flip n A.E
  have e5 := hz_add_vt A.flip.E
  have e6 := hzn_le_hz (k := k) A.flip.E y
  rw [flip_E] at e5
  rw [e1, e3, flip_a, flip_b] at r3
  rw [e2, e4] at r5
  have hrow : n - 1 - y = A.b - (H + 1 - (n - 1 - A.b - k)) := by omega
  -- edges counted in (F4) are too far from the row
  have q1 : hzn k A.EQ (n - 1 - y) + (A.AQ P).card ≤ hz A.EQ := by
    unfold hzn hz
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · refine Int.ofNat_le.2 (card_le_card (union_subset (fun f hf => ?_) (fun f hf => mem_filter.2 (A.AQ_mem hf))))
      rw [mem_filter] at *; exact ⟨hf.1, hf.2.1⟩
    · rw [disjoint_left]; intro f g1 g2
      have g3 := (mem_filter.1 g1).2.2
      have := hf f (mem_union_left _ g2)
      have := neg_abs_le (f.1.2 - (n - 1 - y)); omega
  have q2 : hzn k A.E (n - 1 - y) + (A.AE P).card ≤ hz A.E := by
    unfold hzn hz
    rw [← Nat.cast_add, ← card_union_of_disjoint]
    · refine Int.ofNat_le.2 (card_le_card (union_subset (fun f hf => ?_) (fun f hf => mem_filter.2 (A.AE_mem hf))))
      rw [mem_filter] at *; exact ⟨hf.1, hf.2.1⟩
    · rw [disjoint_left]; intro f g1 g2
      have g3 := (mem_filter.1 g1).2.2
      have := hf f (mem_union_right _ g2)
      have := neg_abs_le (f.1.2 - (n - 1 - y)); omega
  unfold sC at r3; unfold sD at r4; unfold sD' at r5
  have key : 2 * c + e + H ≤ 2 * A.pp := by omega
  have key' := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℤ) ≤ 2 * k + 1)
  have : e * (n - 4 * k - 2 + k) ≤ e * (A.a - k + k) + e * H := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold Good
  nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) u'.G0]

lemma flip_flip : A.flip.flip = A := by
  rcases A with ⟨S, T, a, b, U, W, C, D, D', EU, EW, EQ, E, E', ra, rb, r, r', w₁, w₂, v₁, v₂⟩
  simp only [Arc.flip, Arc.mk.injEq, image_fe_fe, image_fl_fl, fl_fl, true_and, and_true]
  constructor <;> ring

/-- **Near arches.** -/
theorem near (hz2 : A.b - A.a ≤ 2 * k + 1) (hn : 4 * (k : ℤ) + 2 < n) : A.Good := by
  by_cases hz1 : A.b - A.a ≤ k
  · exact A.step0 hz1
  push Not at hz1
  -- the upper end is of type S or M; the lower end is arbitrary
  have half : ∀ A : Arc k m n e, A.b - A.a ≤ 2 * k + 1 → (k : ℤ) < A.b - A.a → ∀ G, A.Up G → (n - 1 - A.b - k ≤ 0 ∨ ∃ H, A.flip.Up H ∧ n - 1 - A.b - k ≤ H) → A.Good := by
    intro A z2 z1 G u hl
    by_cases sG : A.a - k ≤ G
    · rcases hl with h | ⟨H, u', h⟩
      · exact A.caseSN u sG z2 hn h
      · exact A.caseSS u u' sG h z2 hn
    · push Not at sG
      rcases A.F12 u sG z1 z2 with hD | h
      · rcases hl with h | ⟨H, u', h⟩
        · exact A.caseMN u sG z1 z2 hD h
        · exact A.caseMS u u' sG h z1 z2 hD
      · exact h
  have fz1 : (k : ℤ) < A.flip.b - A.flip.a := by rw [flip_a, flip_b]; omega
  have fz2 : A.flip.b - A.flip.a ≤ 2 * k + 1 := by rw [flip_a, flip_b]; omega
  by_cases ha : A.a - k ≤ 0
  · by_cases hb : n - 1 - A.b - k ≤ 0
    · omega
    · obtain ⟨H, u'⟩ := A.flip.up (by rw [flip_a]; omega)
      exact A.good_flip (half A.flip fz2 fz1 H u' (Or.inl (by rw [flip_b]; omega)))
  · obtain ⟨G, u⟩ := A.up (by omega)
    by_cases hb : n - 1 - A.b - k ≤ 0
    · exact half A hz2 hz1 G u (Or.inl hb)
    · obtain ⟨H, u'⟩ := A.flip.up (by rw [flip_a]; omega)
      by_cases sH : n - 1 - A.b - k ≤ H
      · exact half A hz2 hz1 G u (Or.inr ⟨H, u', sH⟩)
      by_cases sG : A.a - k ≤ G
      · refine A.good_flip (half A.flip fz2 fz1 H u' (Or.inr ⟨G, ?_, by rw [flip_b]; omega⟩))
        rw [A.flip_flip]; exact u
      push Not at sG sH
      rcases A.F12 u sG hz1 hz2 with hD | h
      · rcases A.flip.F12 u' (by rw [flip_a]; exact sH) fz1 fz2 with hD' | h
        · exact A.caseMM u u' sG sH hz1 hz2 hD hD'
        · exact A.good_flip h
      · exact h

end Arc
end WF
