import WF.Exs
import WF.Arith

/-! A long gap between the arches: Section A.7 of the paper. -/

namespace WF
open Finset Relation
open scoped Classical

namespace Arc
variable {k : ℕ} {m n e : ℤ} (A : Arc k m n e)

noncomputable def sC (y : ℤ) : ℤ := (rowN k A.C y).card
noncomputable def sD (y : ℤ) : ℤ := (rowN k A.D y \ rowN k {A.r} y).card
noncomputable def sD' (y : ℤ) : ℤ := (rowN k A.D' y \ rowN k {A.r'} y).card
noncomputable def mu (y : ℤ) : ℤ := A.sC y + A.sD y + A.sD' y - (2 * k + 1)

lemma rowN_flip (F : Finset Cell) (y : ℤ) : rowN k (F.image (fl n)) y = rowN k F (n - 1 - y) := by
  ext x; simp only [mem_rowN, mem_image]
  have : ∀ p : Cell, |(fl n p).1 - x| + |(fl n p).2 - y| = |p.1 - x| + |p.2 - (n - 1 - y)| := by
    intro p; simp only [fl]
    rw [show n - 1 - p.2 - y = -(p.2 - (n - 1 - y)) by ring, abs_neg]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, by rwa [this] at h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨_, ⟨p, hp, rfl⟩, by rwa [this]⟩

lemma flip_sC (y : ℤ) : A.flip.sC y = A.sC (n - 1 - y) := by
  show ((rowN k (A.C.image (fl n)) y).card : ℤ) = _; rw [rowN_flip]; rfl
lemma flip_sD (y : ℤ) : A.flip.sD y = A.sD' (n - 1 - y) := by
  show ((rowN k (A.D'.image (fl n)) y \ rowN k {fl n A.r'} y).card : ℤ) = _
  rw [← image_singleton, rowN_flip, rowN_flip]; rfl
lemma flip_sD' (y : ℤ) : A.flip.sD' y = A.sD (n - 1 - y) := by
  show ((rowN k (A.D.image (fl n)) y \ rowN k {fl n A.r} y).card : ℤ) = _
  rw [← image_singleton, rowN_flip, rowN_flip]; rfl
lemma flip_mu (y : ℤ) : A.flip.mu y = A.mu (n - 1 - y) := by
  unfold mu; rw [flip_sC, flip_sD, flip_sD']; ring
lemma flip_hzQ : hz A.flip.EQ = hz A.EQ := hz_flip n A.EQ

lemma C_eq : A.C = cmp A.EQ A.ra := by ext p; rw [A.hC, mem_cmp]
lemma D_eq : A.D = cmp A.E A.r := by ext p; rw [A.hD, mem_cmp]
lemma D'_eq : A.D' = cmp A.E' A.r' := by ext p; rw [A.hD', mem_cmp]

lemma visit {y : ℤ} (h1 : A.a ≤ y) (h2 : y ≤ A.b) : ∃ p ∈ A.C, p.2 = y := by
  by_cases h : y = A.b
  · exact ⟨A.rb, (A.hC _).2 A.jC, by rw [A.rb2, h]⟩
  · obtain ⟨x, _, h3⟩ := exit_dn A.jC (r := y) (by rw [A.ra2]; exact h1) (by rw [A.rb2]; omega)
    exact ⟨_, (A.hC _).2 (h3.mono (Le_sub _ _)), rfl⟩

lemma sC_ge {y : ℤ} (h1 : A.a ≤ y) (h2 : y ≤ A.b) : 2 * k + 1 ≤ A.sC y := by
  obtain ⟨p, hp, h⟩ := A.visit h1 h2
  have := card_le_card (rowN_mono (k := k) (singleton_subset_iff.2 hp) y)
  have h3 := rowN_single_card (k := k) p y
  rw [h, sub_self, abs_zero] at h3
  unfold sC; omega

lemma sD_nonneg (y : ℤ) : 0 ≤ A.sD y := by unfold sD; positivity
lemma sD'_nonneg (y : ℤ) : 0 ≤ A.sD' y := by unfold sD'; positivity

/-- (F8) -/
theorem F8 {y : ℤ} (hy : A.a + k + 1 ≤ y) : ∃ l : ℤ, 0 ≤ l ∧ A.sD y ≤ l ∧ (1 ≤ l → ∀ i : ℕ, 1 ≤ i → i ≤ k → min (2 * (i : ℤ)) (l + 1) ≤ A.sD (A.a + i)) := by
  rcases (rowN k A.D y).eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, le_rfl, ?_, by omega⟩
    unfold sD; rw [h0]; simp
  set c₀ := (rowN k A.D y).min' h0 with hc0
  set c₁ := (rowN k A.D y).max' h0 with hc1
  have m0 := (rowN k A.D y).min'_mem h0
  have m1 := (rowN k A.D y).max'_mem h0
  rw [← hc0] at m0; rw [← hc1] at m1
  have hle : c₀ ≤ c₁ := min'_le _ _ m1
  refine ⟨c₁ - c₀ + 1, by omega, ?_, ?_⟩
  · have h1 : rowN k A.D y ⊆ Icc c₀ c₁ := fun x hx => mem_Icc.2 ⟨min'_le _ _ hx, le_max' _ _ hx⟩
    have h2 := card_le_card h1
    have h3 := card_le_card (sdiff_subset (s := rowN k A.D y) (t := rowN k {A.r} y))
    rw [Int.card_Icc] at h2; unfold sD; omega
  · intro _ i i1 ik
    have hr0 := rowN_single_card (k := k) A.r (A.a + i)
    rw [A.r2, show A.a - (A.a + i) = -(i : ℤ) by ring, abs_neg, abs_of_nonneg (by positivity)] at hr0
    have hs := le_card_sdiff (rowN k {A.r} (A.a + i)) (rowN k A.D (A.a + i))
    by_cases hreach : ∃ p ∈ A.D, p.2 = A.a + i
    · obtain ⟨p, hp, h⟩ := hreach
      have := card_le_card (rowN_mono (k := k) (singleton_subset_iff.2 hp) (A.a + i))
      have h3 := rowN_single_card (k := k) p (A.a + i)
      rw [h, sub_self, abs_zero] at h3
      unfold sD; omega
    · have hlow : ∀ p ∈ A.D, A.a ≤ p.2 ∧ p.2 < A.a + i := by
        intro p hp
        refine ⟨by rcases A.Drow p hp with rfl | h <;> [rw [A.r2]; omega], ?_⟩
        by_contra hh
        obtain ⟨x, hx, h3⟩ := exit_dn ((A.hD p).1 hp) (r := A.a + i - 1) (by rw [A.r2]; omega) (by omega)
        exact hreach ⟨_, (A.hD _).2 ((h3.mono (Le_sub _ _)).trans (.edge hx (ends_v _ _))), by simp⟩
      rw [mem_rowN] at m0 m1
      obtain ⟨p, hp, dp⟩ := m0
      obtain ⟨q, hq, dq⟩ := m1
      have lp := hlow p hp
      have lq := hlow q hq
      rw [abs_of_nonpos (by omega : p.2 - y ≤ 0)] at dp
      rw [abs_of_nonpos (by omega : q.2 - y ≤ 0)] at dq
      have h1 : Icc (c₀ - (k + 1 - i)) (c₁ + (k + 1 - i)) ⊆ rowN k A.D (A.a + i) := by
        intro x hx
        rw [mem_Icc] at hx
        rw [A.D_eq]
        refine interval ((A.hD _).1 hp) ((A.hD _).1 hq) ?_ ?_ ?_ hx.1 hx.2
        · intro w hw; have := hlow w ((A.hD _).2 hw); rw [abs_le]; omega
        · rw [abs_of_nonpos (by omega : p.2 - (A.a + i) ≤ 0)]
          have := abs_sub_le p.1 c₀ (c₀ - (k + 1 - i))
          rw [show c₀ - (c₀ - (k + 1 - (i : ℤ))) = k + 1 - i by ring, abs_of_nonneg (by omega : (0 : ℤ) ≤ k + 1 - i)] at this
          omega
        · rw [abs_of_nonpos (by omega : q.2 - (A.a + i) ≤ 0)]
          have := abs_sub_le q.1 c₁ (c₁ + (k + 1 - i))
          rw [show c₁ - (c₁ + (k + 1 - (i : ℤ))) = -(k + 1 - i) by ring, abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ k + 1 - i)] at this
          omega
      have h2 := card_le_card h1
      rw [Int.card_Icc] at h2
      unfold sD; omega

namespace Up
variable {A} {G : ℤ} (u : A.Up G)
include u

lemma queue {r : ℤ} (r2 : r ≤ A.a) : ∃ M : ℤ, 0 ≤ M ∧ r - 1 - G ≤ 2 * M + 2 * k ∧ ∀ v, G + 1 ≤ v → v ≤ r → M ≤ ∑ r ∈ Icc (G + 1) (v - 1), hr A.T r + (r - v) := by
  obtain ⟨M, h0, h1, h2⟩ := queueZ (hr A.T) (hr_nonneg A.T) k (G + 1) (r - 1) (fun r h1 h2 => u.win r h1 (by omega))
  exact ⟨M, h0, by omega, fun v v1 v2 => by have := h2 v v1 (by omega); omega⟩

/-- (F5) -/
theorem F5 (h : 2 * k + G + 2 ≤ A.a) : e + G ≤ A.al ∧ A.a - 3 * k - 2 - G ≤ 2 * (A.al - e - G) := by
  have hm := A.hm
  have he := A.he
  have hb := A.bn
  have hab := A.ab
  have G0 := u.G0
  obtain ⟨M, M0, M1, M2⟩ := u.queue (r := A.a - k - 1) (by omega)
  obtain ⟨z₁, hz1, w1⟩ := A.t.cov 0 (A.a - k - 1) le_rfl (by omega) (by omega) (by omega)
  obtain ⟨z₂, hz2, w2⟩ := A.t.cov (m - 1) (A.a - k - 1) (by omega) (by omega) (by omega) (by omega)
  have p1 := abs_nonneg (z₁.2 - (A.a - k - 1))
  have p2 := abs_nonneg (z₂.2 - (A.a - k - 1))
  have b1 := abs_nonneg (z₁.1 - 0)
  have b2 := abs_nonneg (z₂.1 - (m - 1))
  have q1 := le_abs_self (z₁.2 - (A.a - k - 1))
  have q2 := le_abs_self (z₂.2 - (A.a - k - 1))
  have q3 := neg_abs_le (z₁.2 - (A.a - k - 1))
  have q4 := neg_abs_le (z₂.2 - (A.a - k - 1))
  have hj := u.joinG (v := min (A.a - k - 1) (min z₁.2 z₂.2)) (by omega) (by omega) (u.inU _ hz1 (by omega)) (u.inU _ hz2 (by omega)) (by omega) (by omega)
  have hw := wall_h w1 w2 hj
  have ht := u.tail (min (A.a - k - 1) (min z₁.2 z₂.2)) (by omega) (by omega)
  have hM := M2 (min (A.a - k - 1) (min z₁.2 z₂.2)) (by omega) (by omega)
  omega

/-- (F9) -/
theorem F9 (hz' : 2 * (k : ℤ) + 1 < A.b - A.a) {i : ℕ} (ik : i ≤ k) (hi : G - (A.a - k) < i) :
    ∃ M : ℤ, 0 ≤ M ∧ (A.a - k) + i - 1 - G - 2 * k ≤ 2 * M ∧ e + G - A.al + M ≤ A.mu (A.a + i) := by
  have hm := A.hm
  obtain ⟨M, M0, M1, M2⟩ := u.queue (r := A.a + i - k) (by omega)
  refine ⟨M, M0, by omega, ?_⟩
  have h1 := u.row_count (v := A.a + i - k) (y := A.a + i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 := u.tail (A.a + i - k) (by omega) (by omega)
  have h3 := M2 (A.a + i - k) (by omega) le_rfl
  unfold mu sC sD sD'; omega

end Up

/-- the Claim for the upper end -/
theorem upper_claim (hz' : 2 * (k : ℤ) + 1 < A.b - A.a) {l : ℤ} (l0 : 0 ≤ l)
    (hl : 1 ≤ l → ∀ i : ℕ, 1 ≤ i → i ≤ k → min (2 * (i : ℤ)) (l + 1) ≤ A.sD (A.a + i)) :
    let Q := (2 * k + 1) * A.al + ∑ y ∈ Icc A.a (A.a + k), A.mu y - e * (A.a - k)
    (1 ≤ l → SS k (l + 1) - e * (k + 1) ≤ Q) ∧ 0 ≤ Q ∧ (1 ≤ l → e ≤ l + 1 → l + 1 ≤ 2 * e → (l + 1 - e) ^ 2 ≤ 4 * Q) := by
  intro Q
  have hsum : ∑ y ∈ Icc A.a (A.a + k), A.mu y = ∑ i ∈ range (k + 1), A.mu (A.a + i) := by
    have := sum_shift_Icc A.mu A.a 0 k
    rw [show A.a + ((0 : ℕ) : ℤ) = A.a by simp] at this
    rw [← this]; congr 1; ext i; simp only [mem_range, mem_Icc]; omega
  have mu0 : ∀ i : ℕ, i ≤ k → A.sD (A.a + i) ≤ A.mu (A.a + i) := by
    intro i hi
    have := A.sC_ge (y := A.a + i) (by omega) (by omega)
    have := A.sD'_nonneg (A.a + i)
    unfold mu; omega
  have h1 : ∀ q : ℤ, 0 ≤ q → (∀ i : ℕ, 1 ≤ i → i ≤ k → min (2 * (i : ℤ)) q ≤ A.mu (A.a + i)) →
      SS k q - e * (k + 1) ≤ Q ∧ 0 ≤ Q ∧ (2 ≤ q → e ≤ q → q ≤ 2 * e → (q - e) ^ 2 ≤ 4 * Q) := by
    intro q q0 hl
    have hf : ∀ i ≤ k, min (2 * (i : ℤ)) q ≤ A.mu (A.a + i) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · have := mu0 0 (by omega); have := A.sD_nonneg (A.a + (0 : ℕ)); push_cast at *; omega
      · exact hl i h hi
    simp only [Q, hsum]
    by_cases hs : 0 < A.a - k
    · obtain ⟨G, u⟩ := A.up (by omega)
      exact claim (G := G) (f := fun i => A.mu (A.a + i)) A.he A.ek A.al_nonneg q0 hf (fun _ => ⟨u.G0, u.Gk, fun i hi h => u.F9 hz' hi h, fun h => by
        have := u.F5 (by omega); omega⟩)
    · exact claim (G := 0) (f := fun i => A.mu (A.a + i)) A.he A.ek A.al_nonneg q0 hf (fun h => absurd h hs)
  by_cases l1 : 1 ≤ l
  · have := h1 (l + 1) (by omega) (fun i i1 i2 => (hl l1 i i1 i2).trans (mu0 i i2))
    exact ⟨fun _ => this.1, this.2.1, fun _ => this.2.2 (by omega)⟩
  · refine ⟨fun h => absurd h l1, ?_, fun h => absurd h l1⟩
    exact (h1 0 le_rfl (fun i _ i2 => by have := mu0 i i2; have := A.sD_nonneg (A.a + i); omega)).2.1

lemma rows_le (N : Finset Cell) (I : Finset ℤ) : ∑ y ∈ I, ((N.filter (fun z => z.2 = y)).card : ℤ) ≤ N.card := by
  have := card_eq_sum_card_fiberwise (s := N.filter (fun z => z.2 ∈ I)) (t := I) (f := Prod.snd) (fun z hz => (mem_filter.1 (mem_coe.1 hz)).2)
  have h2 := card_le_card (filter_subset (fun z : Cell => z.2 ∈ I) N)
  rw [this] at h2
  refine le_trans (le_of_eq ?_) (Int.ofNat_le.2 h2)
  push_cast
  refine sum_congr rfl (fun y hy => ?_)
  rw [filter_filter]; congr 2; ext z; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hy, h2⟩
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

lemma dif_le (F : Finset Cell) (r : Cell) (y : ℤ) : ((rowN k F y \ rowN k {r} y).card : ℤ) ≤ ((nbh k F \ nbh k {r}).filter (fun z => z.2 = y)).card := by
  have : rowN k F y \ rowN k {r} y ⊆ ((nbh k F \ nbh k {r}).filter (fun z => z.2 = y)).image Prod.fst := by
    intro x hx
    rw [mem_sdiff, mem_rowN, mem_rowN] at hx
    have e : ∀ F : Finset Cell, (x, y) ∈ nbh k F ↔ ∃ p ∈ F, |p.1 - x| + |p.2 - y| ≤ k := fun F => mem_nbh
    refine mem_image.2 ⟨(x, y), ?_, rfl⟩
    rw [mem_filter, mem_sdiff, e, e]
    exact ⟨hx, rfl⟩
  exact_mod_cast (card_le_card this).trans card_image_le

lemma branch_rows (F : Finset Edge) (r : Cell) (I : Finset ℤ) : ∑ y ∈ I, ((rowN k (cmp F r) y \ rowN k {r} y).card : ℤ) ≤ (2 * k + 1) * F.card := by
  have h1 : ((nbh k (cmp F r) \ nbh k {r}).card : ℤ) ≤ (2 * k + 1) * F.card := by exact_mod_cast nbh_branch (k := k) F r
  exact (sum_le_sum (fun y _ => dif_le (cmp F r) r y)).trans ((rows_le _ I).trans h1)

/-- a row that only the connector and the branches reach -/
lemma strip_row {y : ℤ} (h1 : A.a + k + 1 ≤ y) (h2 : y ≤ A.b - k - 1) : m ≤ A.sC y + A.sD y + A.sD' y := by
  have hm := A.hm
  have ha := A.a0
  have hb := A.bn
  have cov : Icc 0 (m - 1) ⊆ rowN k A.C y ∪ (rowN k A.D y \ rowN k {A.r} y) ∪ (rowN k A.D' y \ rowN k {A.r'} y) := by
    intro x hx
    rw [mem_Icc] at hx
    obtain ⟨p, hp, hd⟩ := A.t.cov x y hx.1 (by omega) (by omega) (by omega)
    simp only [mem_union, mem_sdiff]
    have np := abs_nonneg (p.1 - x)
    have np1 := le_abs_self (p.2 - y)
    have np2 := neg_abs_le (p.2 - y)
    rcases A.cov p hp with h | h | h | h | h
    · have := A.rowU h; omega
    · have := A.rowW h; omega
    · exact Or.inl (Or.inl (mem_rowN.2 ⟨p, h, hd⟩))
    · refine Or.inl (Or.inr ⟨mem_rowN.2 ⟨p, h, hd⟩, fun h4 => ?_⟩)
      rw [mem_rowN_single, A.r2] at h4
      have := neg_abs_le (A.a - y); have := abs_nonneg (A.r.1 - x); omega
    · refine Or.inr ⟨mem_rowN.2 ⟨p, h, hd⟩, fun h4 => ?_⟩
      rw [mem_rowN_single, A.r2'] at h4
      have := le_abs_self (A.b - y); have := abs_nonneg (A.r'.1 - x); omega
  have c1 := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Int.card_Icc] at c1
  unfold sC sD sD'; omega

set_option maxHeartbeats 1000000 in
/-- (F6) -/
theorem F6 (hz' : 2 * (k : ℤ) + 1 < A.b - A.a) : e * (A.b - A.a - (2 * k + 1)) + ex k A.C + ((2 * k + 1) * A.al + ∑ y ∈ Icc A.a (A.a + k), A.mu y) +
    ((2 * k + 1) * A.be + ∑ y ∈ Icc (A.b - k) A.b, A.mu y) ≤ (2 * k + 1) * A.pp := by
  have hm := A.hm
  have ha := A.a0
  have hb := A.bn
  set I := Icc (A.a - k) (A.b + k) with hI
  have cC : ∑ y ∈ I, A.sC y ≤ (nbh k A.C).card := by
    refine le_trans (le_of_eq (sum_congr rfl (fun y _ => ?_))) (rows_le (nbh k A.C) I)
    unfold sC; rw [rowN_card]
  have cD : ∑ y ∈ I, A.sD y ≤ (2 * k + 1) * A.E.card := by
    have := branch_rows (k := k) A.E A.r I
    rwa [← A.D_eq] at this
  have cD' : ∑ y ∈ I, A.sD' y ≤ (2 * k + 1) * A.E'.card := by
    have := branch_rows (k := k) A.E' A.r' I
    rwa [← A.D'_eq] at this
  have cN : (nbh k A.C).card + ex k A.C ≤ (2 * k + 1) * (A.EQ.card + 1) + 2 * k ^ 2 := by
    have h1 := cmp_card_le A.EQ A.ra
    rw [← A.C_eq] at h1
    unfold ex
    have : ((A.C.card : ℤ)) ≤ A.EQ.card + 1 := by exact_mod_cast h1
    nlinarith
  -- lower estimates row by row
  have cap : ∀ (c : Cell) (_ : c ∈ A.C), (k : ℤ) ^ 2 ≤ ∑ y ∈ Icc (c.2 - k) (c.2 - 1), A.sC y ∧ (k : ℤ) ^ 2 ≤ ∑ y ∈ Icc (c.2 + 1) (c.2 + k), A.sC y := by
    intro c hc
    have base : ∀ y, |c.2 - y| ≤ k → 2 * (k - |c.2 - y|) + 1 ≤ A.sC y := by
      intro y hy
      have := card_le_card (rowN_mono (k := k) (singleton_subset_iff.2 hc) y)
      have h3 := rowN_single_card (k := k) c y
      unfold sC; omega
    have tri : ∀ N : ℕ, N ≤ k → ∑ i ∈ range N, (2 * ((k : ℤ) - (k - i)) + 1) = N ^ 2 := by
      intro N; induction N with
      | zero => intro _; simp
      | succ N ih => intro h; rw [sum_range_succ, ih (by omega)]; push_cast; ring
    have tri' := tri k le_rfl
    constructor
    · rw [← tri']
      refine le_trans (sum_le_sum (g := fun i : ℕ => A.sC (c.2 - k + i)) (fun i hi => ?_)) (le_of_eq ?_)
      · rw [mem_range] at hi
        have := base (c.2 - k + i) (by rw [abs_of_nonneg (by omega)]; omega)
        rw [abs_of_nonneg (by omega)] at this; omega
      · refine sum_bij (fun i _ => c.2 - k + i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
        · intro i _ j _ h; omega
        · intro y hy; rw [mem_Icc] at hy; exact ⟨(y - (c.2 - k)).toNat, by rw [mem_range]; omega, by omega⟩
    · rw [← tri']
      refine le_trans (sum_le_sum (g := fun i : ℕ => A.sC (c.2 + k - i)) (fun i hi => ?_)) (le_of_eq ?_)
      · rw [mem_range] at hi
        have := base (c.2 + k - i) (by rw [abs_of_nonpos (by omega)]; omega)
        rw [abs_of_nonpos (by omega)] at this; omega
      · refine sum_bij (fun i _ => c.2 + k - i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
        · intro i _ j _ h; omega
        · intro y hy; rw [mem_Icc] at hy; exact ⟨(c.2 + k - y).toNat, by rw [mem_range]; omega, by omega⟩
  have ca := (cap A.ra ((A.hC _).2 (.refl _ _))).1
  have cb := (cap A.rb ((A.hC _).2 A.jC)).2
  rw [A.ra2] at ca; rw [A.rb2] at cb
  have mid : ∀ y ∈ Icc (A.a + k + 1) (A.b - k - 1), m ≤ A.sC y + A.sD y + A.sD' y := fun y hy => by
    rw [mem_Icc] at hy; exact A.strip_row hy.1 hy.2
  have tot : ∀ y, A.sC y ≤ A.sC y + A.sD y + A.sD' y := fun y => by have := A.sD_nonneg y; have := A.sD'_nonneg y; omega
  have mueq : ∀ i j : ℤ, i ≤ j + 1 → ∑ y ∈ Icc i j, (A.sC y + A.sD y + A.sD' y) = ∑ y ∈ Icc i j, A.mu y + (2 * k + 1) * (j + 1 - i) := by
    intro i j hij
    have : ∑ y ∈ Icc i j, (A.sC y + A.sD y + A.sD' y) = ∑ y ∈ Icc i j, (A.mu y + (2 * k + 1)) := sum_congr rfl (fun y _ => by unfold mu; ring)
    rw [this, sum_add_distrib, sum_const, Int.card_Icc, nsmul_eq_mul]
    have : ((j + 1 - i).toNat : ℤ) = j + 1 - i := by omega
    rw [this]; ring
  have whole : ∑ y ∈ I, (A.sC y + A.sD y + A.sD' y) = ∑ y ∈ I, A.sC y + ∑ y ∈ I, A.sD y + ∑ y ∈ I, A.sD' y := by rw [sum_add_distrib, sum_add_distrib]
  have sp : ∑ y ∈ I, (A.sC y + A.sD y + A.sD' y) = ∑ y ∈ Icc (A.a - k) (A.a - 1), (A.sC y + A.sD y + A.sD' y) + (∑ y ∈ Icc A.a (A.a + k), (A.sC y + A.sD y + A.sD' y) +
      (∑ y ∈ Icc (A.a + k + 1) (A.b - k - 1), (A.sC y + A.sD y + A.sD' y) + (∑ y ∈ Icc (A.b - k) A.b, (A.sC y + A.sD y + A.sD' y) + ∑ y ∈ Icc (A.b + 1) (A.b + k), (A.sC y + A.sD y + A.sD' y)))) := by
    rw [hI, sum_split _ (i := A.a - k) (j := A.a) (l := A.b + k) (by omega) (by omega), sum_split _ (i := A.a) (j := A.a + k + 1) (l := A.b + k) (by omega) (by omega),
      sum_split _ (i := A.a + k + 1) (j := A.b - k) (l := A.b + k) (by omega) (by omega), sum_split _ (i := A.b - k) (j := A.b + 1) (l := A.b + k) (by omega) (by omega)]
    simp only [add_sub_cancel_right]
  have s1 := sum_le_sum (fun y (_ : y ∈ Icc (A.a - k) (A.a - 1)) => tot y)
  have s5 := sum_le_sum (fun y (_ : y ∈ Icc (A.b + 1) (A.b + k)) => tot y)
  have s3 := sum_le_sum mid
  rw [sum_const, Int.card_Icc, nsmul_eq_mul, show (((A.b - k - 1 + 1 - (A.a + k + 1)).toNat : ℕ) : ℤ) = A.b - A.a - (2 * k + 1) by omega] at s3
  rw [mueq A.a (A.a + k) (by omega), mueq (A.b - k) A.b (by omega)] at sp
  have hF1 := A.F1
  have hF1' : (2 * (k : ℤ) + 1) * (2 * k + 1 - (A.b - A.a) + (A.al + A.be + A.X + A.E.card + A.E'.card)) ≤ (2 * k + 1) * A.pp := mul_le_mul_of_nonneg_left hF1 (by positivity)
  have hX : (A.EQ.card : ℤ) = A.X + (A.b - A.a) := by unfold X; ring
  rw [hX] at cN
  have hm' : (A.b - A.a - (2 * k + 1)) * m = (A.b - A.a - (2 * k + 1)) * (4 * k + 2 + e) := congrArg _ hm
  linarith

/-- **Far arches.** -/
theorem far (hz' : 2 * (k : ℤ) + 1 < A.b - A.a) : e * (n - 4 * k - 2 + k) ≤ (2 * k + 1) * A.pp := by
  have hm := A.hm
  have ha := A.a0
  have hb := A.bn
  obtain ⟨l₁, p1, q1, g1⟩ := A.F8 (y := A.a + k + 1) le_rfl
  obtain ⟨l₂, p2, q2, g2⟩ := A.flip.F8 (y := n - 1 - (A.a + k + 1)) (by rw [flip_a]; omega)
  rw [flip_sD, show n - 1 - (n - 1 - (A.a + k + 1)) = A.a + k + 1 by ring] at q2
  have c1 := A.upper_claim hz' p1 g1
  have c2 := A.flip.upper_claim (by rw [flip_a, flip_b]; omega) p2 g2
  have hf : ∑ y ∈ Icc A.flip.a (A.flip.a + k), A.flip.mu y = ∑ y ∈ Icc (A.b - k) A.b, A.mu y := by
    rw [sum_congr rfl (fun y _ => A.flip_mu y), sum_flip A.mu, flip_a]; congr 2 <;> ring
  simp only [flip_al] at c2
  rw [hf, flip_a] at c2
  have h6 := A.F6 hz'
  have hacy : Acy (EC A.EQ A.ra) := A.t.acy.mono ((EC_sub _ _).trans A.sQ)
  have hC' : A.C = cmp (EC A.EQ A.ra) A.ra := by
    ext p; rw [A.hC, mem_cmp]; exact ⟨joins_EC, fun h => h.mono (EC_sub _ _)⟩
  have hv : (k : ℤ) ≤ vt (EC A.EQ A.ra) := by
    have := vt_ge' (joins_EC A.jC); rw [A.ra2, A.rb2] at this; omega
  have hE := ex_ge (k := k) hacy (r := A.ra) (fun f hf => joins_EC (mem_EC.1 hf).2) hv
  rw [← hC'] at hE
  -- (F7)
  have h7 : 2 * k + 1 + e ≤ hz (EC A.EQ A.ra) + l₁ + l₂ := by
    have hmid := A.strip_row (y := A.a + k + 1) (by omega) (by omega)
    have hs : A.sC (A.a + k + 1) ≤ 2 * k + 1 + hz (EC A.EQ A.ra) := by
      have ne : A.ra ∈ A.C := (A.hC _).2 (.refl _ _)
      obtain ⟨p, hp, hp'⟩ := exists_min_image A.C Prod.fst ⟨_, ne⟩
      obtain ⟨q, hq, hq'⟩ := exists_max_image A.C Prod.fst ⟨_, ne⟩
      have h1 : rowN k A.C (A.a + k + 1) ⊆ Icc (p.1 - k) (q.1 + k) := by
        intro x hx
        obtain ⟨w, hw, hd⟩ := mem_rowN.1 hx
        have := hp' w hw; have := hq' w hw
        have := abs_nonneg (w.2 - (A.a + k + 1)); have := neg_abs_le (w.1 - x); have := le_abs_self (w.1 - x)
        rw [mem_Icc]; omega
      have h2 := card_le_card h1
      have h3 := hp' q hq
      rw [Int.card_Icc] at h2
      have h4 := hz_ge' ((joins_EC ((A.hC p).1 hp)).symm.trans (joins_EC ((A.hC q).1 hq)))
      unfold sC; omega
    omega
  have := conclude A.he A.ek (hz_nonneg _) p1 p2 hE h7 c1.1 c1.2.1 c1.2.2 c2.1 c2.2.1 c2.2.2
  linarith

end Arc
end WF
