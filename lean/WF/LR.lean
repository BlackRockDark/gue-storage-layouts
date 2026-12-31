import WF.Ends

/-! Left/right and diagonal pairings of the corners: Section A.4 of the paper. -/

namespace WF
open Finset Relation
open scoped Classical

variable {k : ℕ} {m n : ℤ} {S : Finset Cell} {T : Finset Edge}

/-- upper part, a block of cuts and rows, lower part -/
lemma three_parts (T : Finset Edge) {i j : ℤ} (h : i < j) :
    ((Le i T).card : ℤ) + ∑ r ∈ Icc i (j - 1), vr T r + ∑ r ∈ Icc (i + 1) (j - 1), hr T r + (Ge j T).card ≤ T.card := by
  have e1 : ∑ r ∈ Icc i (j - 1), vr T r = vt (T.filter (fun e => e.2 = false ∧ i ≤ e.1.2 ∧ e.1.2 ≤ j - 1)) := by
    rw [← sum_vr _ (Icc i (j - 1)) (by intro e he _; rw [mem_filter] at he; rw [mem_Icc]; exact he.2.2)]
    refine sum_congr rfl (fun r hr => ?_)
    rw [mem_Icc] at hr
    unfold vr; congr 2; ext e; simp only [mem_filter]
    constructor
    · rintro ⟨h, h2, h3⟩; exact ⟨⟨h, h2, by omega, by omega⟩, h2, h3⟩
    · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
  have e2 : ∑ r ∈ Icc (i + 1) (j - 1), hr T r = hz (T.filter (fun e => e.2 = true ∧ i + 1 ≤ e.1.2 ∧ e.1.2 ≤ j - 1)) := by
    rw [← sum_hr _ (Icc (i + 1) (j - 1)) (by intro e he _; rw [mem_filter] at he; rw [mem_Icc]; exact he.2.2)]
    refine sum_congr rfl (fun r hr => ?_)
    rw [mem_Icc] at hr
    unfold WF.hr; congr 2; ext e; simp only [mem_filter]
    constructor
    · rintro ⟨h, h2, h3⟩; exact ⟨⟨h, h2, by omega, by omega⟩, h2, h3⟩
    · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
  set A := T.filter (fun e => e.2 = false ∧ i ≤ e.1.2 ∧ e.1.2 ≤ j - 1)
  set B := T.filter (fun e => e.2 = true ∧ i + 1 ≤ e.1.2 ∧ e.1.2 ≤ j - 1)
  have c1 : vt A ≤ A.card := by have := hz_add_vt A; have := hz_nonneg A; omega
  have c2 : hz B ≤ B.card := by have := hz_add_vt B; have := vt_nonneg B; omega
  have d1 : Disjoint (Le i T) A := by
    rw [disjoint_left]; rintro ⟨⟨x, y⟩, b⟩ h1 h2
    rw [mem_Le] at h1; simp only [A, mem_filter] at h2; obtain ⟨-, rfl, h3, h4⟩ := h2; simp [tip] at h1; omega
  have d2 : Disjoint (Le i T ∪ A) B := by
    rw [disjoint_left]; rintro ⟨⟨x, y⟩, b⟩ h1 h2
    rw [mem_union, mem_Le] at h1; simp only [A, B, mem_filter] at h1 h2; obtain ⟨-, rfl, h3, h4⟩ := h2; simp [tip] at h1; omega
  have d3 : Disjoint (Le i T ∪ A ∪ B) (Ge j T) := by
    rw [disjoint_left]; rintro e h1 h2
    rw [mem_union, mem_union, mem_Le] at h1; rw [mem_Ge] at h2; simp only [A, B, mem_filter] at h1
    have := src_le_tip e
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hs : Le i T ∪ A ∪ B ∪ Ge j T ⊆ T := union_subset (union_subset (union_subset (Le_sub _ _) (filter_subset _ _)) (filter_subset _ _)) (Ge_sub _ _)
  have := card_le_card hs
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  omega

lemma sum_two {f : ℤ → ℤ} {i j : ℤ} (h : i ≤ j + 1) (hf : ∀ r, i ≤ r → r ≤ j → f r = 2) : ∑ r ∈ Icc i j, f r = 2 * (j + 1 - i) := by
  have h0 : ∑ r ∈ Icc i j, f r = ∑ r ∈ Icc i j, (2 : ℤ) := sum_congr rfl (fun r hr => by rw [mem_Icc] at hr; exact hf r hr.1 hr.2)
  rw [h0, sum_const, Int.card_Icc, nsmul_eq_mul]
  have : ((j + 1 - i).toNat : ℤ) = j + 1 - i := by omega
  rw [this]; ring

lemma sum_split (f : ℤ → ℤ) {i j l : ℤ} (h1 : i ≤ j) (h2 : j ≤ l + 1) : ∑ r ∈ Icc i l, f r = ∑ r ∈ Icc i (j - 1), f r + ∑ r ∈ Icc j l, f r := by
  rw [← sum_union (by rw [disjoint_left]; intro x; simp only [mem_Icc]; omega)]
  congr 1; ext x; simp only [mem_union, mem_Icc]; omega

/-- witnesses of the four corners, `l` left and `r` right -/
structure Corners (k : ℕ) (m n : ℤ) (S : Finset Cell) (a b c d : Cell) : Prop where
  ma : a ∈ S
  mb : b ∈ S
  mc : c ∈ S
  md : d ∈ S
  da : a.1 + a.2 ≤ k
  db : m - 1 - b.1 + b.2 ≤ k
  dc : c.1 + (n - 1 - c.2) ≤ k
  dd : m - 1 - d.1 + (n - 1 - d.2) ≤ k

lemma Corners.flip {a b c d : Cell} (h : Corners k m n S a b c d) : Corners k m n (S.image (fl n)) (fl n c) (fl n d) (fl n a) (fl n b) := by
  refine ⟨mem_image_of_mem _ h.mc, mem_image_of_mem _ h.md, mem_image_of_mem _ h.ma, mem_image_of_mem _ h.mb, ?_, ?_, ?_, ?_⟩ <;> simp only [fl]
  · exact h.dc
  · exact h.dd
  · have := h.da; omega
  · have := h.db; omega

/-- two disjoint edge sets, one joining each upper corner to a lower one -/
structure Down (T : Finset Edge) (a b c d : Cell) (P Q : Finset Edge) : Prop where
  p : P ⊆ T
  q : Q ⊆ T
  dis : Disjoint P Q
  j : (Joins P a c ∧ Joins Q b d) ∨ (Joins P a d ∧ Joins Q b c)

lemma Down.edges (t : Tree k m n S T) {a b c d : Cell} {P Q : Finset Edge} (D : Down T a b c d P Q) {r : ℤ} (ha : a.2 ≤ r) (hb : b.2 ≤ r) (hc : r < c.2) (hd : r < d.2) :
    ∃ x y, x ≠ y ∧ ((x, r), false) ∈ T ∧ ((y, r), false) ∈ T ∧ Joins (Le r P) a (x, r) ∧ Joins (Le r Q) b (y, r) ∧
      (Joins (Ge (r + 1) T) (x, r + 1) c ∧ Joins (Ge (r + 1) T) (y, r + 1) d ∨ Joins (Ge (r + 1) T) (x, r + 1) d ∧ Joins (Ge (r + 1) T) (y, r + 1) c) := by
  have one : ∀ (P Q : Finset Edge) (a b c d : Cell), P ⊆ T → Q ⊆ T → Disjoint P Q → Joins P a c → Joins Q b d → a.2 ≤ r → b.2 ≤ r → r < c.2 → r < d.2 →
      ∃ x y, x ≠ y ∧ ((x, r), false) ∈ T ∧ ((y, r), false) ∈ T ∧ Joins (Le r P) a (x, r) ∧ Joins (Le r Q) b (y, r) ∧
        Joins (Ge (r + 1) T) (x, r + 1) c ∧ Joins (Ge (r + 1) T) (y, r + 1) d := by
    intro P Q a b c d hP hQ dis j1 j2 ha hb hc hd
    obtain ⟨x, hx, jx⟩ := exit_dn j1 ha hc
    obtain ⟨y, hy, jy⟩ := exit_dn j2 hb hd
    obtain ⟨x', hx', jx'⟩ := exit_up j1.symm (r := r + 1) (by omega) (by omega)
    obtain ⟨y', hy', jy'⟩ := exit_up j2.symm (r := r + 1) (by omega) (by omega)
    rw [show r + 1 - 1 = r by ring] at hx' hy'
    have ne : ∀ z z', ((z, r), false) ∈ P → ((z', r), false) ∈ Q → z ≠ z' := by
      rintro z z' h h' rfl; exact (disjoint_left.1 dis) h h'
    have hxy := ne _ _ hx hy
    have ex : x' = x := (t.third (hP hx) (hQ hy) (hP hx') hxy).resolve_right (ne _ _ hx' hy)
    have ey : y' = y := (t.third (hP hx) (hQ hy) (hQ hy') hxy).resolve_left (fun h => ne _ _ hx hy' h.symm)
    subst ex; subst ey
    exact ⟨x', y', hxy, hP hx, hQ hy, jx, jy, (jx'.mono (Ge_mono' _ hP)).symm, (jy'.mono (Ge_mono' _ hQ)).symm⟩
  rcases D.j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, y, h⟩ := one P Q a b c d D.p D.q D.dis h1 h2 ha hb hc hd
    exact ⟨x, y, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Or.inl h.2.2.2.2.2⟩
  · obtain ⟨x, y, h⟩ := one P Q a b d c D.p D.q D.dis h1 h2 ha hb hd hc
    exact ⟨x, y, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Or.inr h.2.2.2.2.2⟩

lemma Down.flip {a b c d : Cell} {P Q : Finset Edge} (n : ℤ) (D : Down T a b c d P Q) :
    ∃ P' Q', Down (T.image (fe n)) (fl n c) (fl n d) (fl n a) (fl n b) P' Q' := by
  have di : Disjoint (P.image (fe n)) (Q.image (fe n)) := by
    rw [disjoint_left]; intro e h1 h2; rw [mem_fe] at h1 h2; exact (disjoint_left.1 D.dis) h1 h2
  rcases D.j with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨P.image (fe n), Q.image (fe n), image_subset_image D.p, image_subset_image D.q, di, Or.inl ⟨h1.symm.flip n, h2.symm.flip n⟩⟩
  · exact ⟨Q.image (fe n), P.image (fe n), image_subset_image D.q, image_subset_image D.p, di.symm, Or.inr ⟨h2.symm.flip n, h1.symm.flip n⟩⟩

/-- the ends cannot be joined on both sides of a cut -/
lemma Down.not_both (t : Tree k m n S T) {a b c d : Cell} {P Q : Finset Edge} (D : Down T a b c d P Q) {r : ℤ} (ha : a.2 ≤ r) (hb : b.2 ≤ r) (hc : r < c.2) (hd : r < d.2)
    (h1 : Joins (Le r T) a b) (h2 : Joins (Ge (r + 1) T) c d) : False := by
  obtain ⟨x, y, hxy, hx, hy, jx, jy, h⟩ := D.edges t ha hb hc hd
  refine t.no_both hx hy hxy ((jx.mono (Le_mono' r D.p)).symm.trans (h1.trans (jy.mono (Le_mono' r D.q)))) ?_
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact h3.trans (h2.trans h4.symm)
  · exact h3.trans (h2.symm.trans h4.symm)

/-- a joined upper end -/
lemma upper_joined (t : Tree k m n S T) {a b c d : Cell} {P Q : Finset Edge} (C : Corners k m n S a b c d) (D : Down T a b c d P Q) (hn : 2 * (k : ℤ) + 2 ≤ n)
    (h : Joins (Le k T) a b) : m - 1 ≤ (Le k T).card := by
  have ba := t.bd _ C.ma
  have bb := t.bd _ C.mb
  obtain ⟨x, y, -, -, -, jx, jy, -⟩ := D.edges t (r := k) (by have := C.da; omega) (by have := C.db; omega) (by have := C.dc; have := t.bd _ C.mc; omega) (by have := C.dd; have := t.bd _ C.md; omega)
  have h1 := hz_ge' h
  have v1 := vt_ge' jx
  have v2 := vt_ge' jy
  have dis : Disjoint (Le k P) (Le k Q) := disjoint_of_subset_left (Le_sub _ _) (disjoint_of_subset_right (Le_sub _ _) D.dis)
  have hu : Le k P ∪ Le k Q ⊆ Le k T := union_subset (Le_mono' _ D.p) (Le_mono' _ D.q)
  have V := vt_mono hu
  rw [vt_union dis] at V
  have := hz_add_vt (Le k T)
  have := C.da; have := C.db
  simp only at v1 v2
  omega

/-- upper end separate, lower end joined -/
theorem lr_one (t : Tree k m n S T) {e d' : ℤ} (hm : m = 4 * k + 2 + e) (hnn : n = 4 * k + 2 + d') (e1 : 1 ≤ e) (d1 : 1 ≤ d') {a b c d : Cell} {P Q : Finset Edge}
    (C : Corners k m n S a b c d) (D : Down T a b c d P Q)
    (h1 : ¬ Joins (Le k T) a b) (h2 : Joins (Ge (n - 1 - k) T) c d) : 5 * k + 4 * e + d' + 4 * n - 2 ≤ 2 * (T.card : ℤ) := by
  have ba := t.bd _ C.ma
  have bb := t.bd _ C.mb
  have bc := t.bd _ C.mc
  have bd := t.bd _ C.md
  have da := C.da; have db := C.db; have dc := C.dc; have dd := C.dd
  obtain ⟨G, b₁, b₂, G0, Gk, s, j1, j2, hG⟩ := upper_end t hm (by omega) (by omega) C.ma C.mb da db h1
  obtain ⟨P', Q', D'⟩ := D.flip n
  have low := upper_joined t.flip C.flip D' (by omega) (by rw [Le_flip, Joins.flip_iff]; exact h2)
  rw [Le_flip, card_flip] at low
  have s' : Str S T G (n - 2 - k) b₁ b₂ := by
    refine ⟨s.m1, s.m2, s.r1, s.r2, fun h => ?_⟩
    refine D.not_both t (r := n - 2 - k) (by omega) (by omega) (by omega) (by omega) ?_ (by rwa [show n - 2 - k + 1 = n - 1 - k by ring])
    have hs := Le_mono (r := k) (r' := n - 2 - k) (by omega) T
    exact (j1.mono hs).trans (h.trans (j2.mono hs).symm)
  obtain ⟨M, M0, M1, M2⟩ := queueZ (hr T) (hr_nonneg T) k (G + 1) (n - 2 - k) (fun r h1 h2 => s'.win t (by omega) (by omega) h2 (by omega))
  have M3 := M2 (n - 2 - k + 1) (by omega) le_rfl
  have tp := three_parts T (i := G) (j := n - 1 - k) (by omega)
  rw [sum_two (by omega) (fun r h1 h2 => s'.two t h1 (by omega))] at tp
  rw [show n - 2 - k + 1 - 1 = n - 1 - k - 1 by ring] at M3
  omega

lemma wall_h {z₁ z₂ : Cell} {r : ℤ} {F : Finset Edge} (h1 : |z₁.1 - 0| + |z₁.2 - r| ≤ k) (h2 : |z₂.1 - (m - 1)| + |z₂.2 - r| ≤ k) (hj : Joins F z₁ z₂) :
    m - 1 - 2 * k + |z₁.2 - r| + |z₂.2 - r| ≤ hz F := by
  have := hz_ge' hj
  have a1 := le_abs_self (z₁.1 - 0)
  have a2 := neg_abs_le (z₂.1 - (m - 1))
  omega

/-- both ends separate -/
theorem lr_two (t : Tree k m n S T) {e d' : ℤ} (hm : m = 4 * k + 2 + e) (hnn : n = 4 * k + 2 + d') (e1 : 1 ≤ e) (d1 : 1 ≤ d') {a b c d : Cell} {P Q : Finset Edge}
    (C : Corners k m n S a b c d) (D : Down T a b c d P Q)
    (h1 : ¬ Joins (Le k T) a b) (h2 : ¬ Joins (Ge (n - 1 - k) T) c d) : 4 * n + 4 * k + 6 * e + d' - 3 ≤ 2 * (T.card : ℤ) := by
  have ba := t.bd _ C.ma
  have bb := t.bd _ C.mb
  have bc := t.bd _ C.mc
  have bd := t.bd _ C.md
  have da := C.da; have db := C.db; have dc := C.dc; have dd := C.dd
  obtain ⟨G, b₁, b₂, G0, Gk, s, j1, j2, hG⟩ := upper_end t hm (by omega) (by omega) C.ma C.mb da db h1
  obtain ⟨H, c₁, c₂, H0, Hk, u, i1, i2, hH⟩ := lower_end t hm (by omega) (by omega) C.mc C.md dc dd h2
  -- the row where the strands are joined
  obtain ⟨y, hy, hmin⟩ : ∃ y : ℤ, Joins (Le y T) b₁ b₂ ∧ ∀ z, z < y → ¬ Joins (Le z T) b₁ b₂ := by
    have hall : Joins (Le (n - 1) T) b₁ b₂ := (t.conn _ s.m1 _ s.m2).mono (fun f hf => mem_Le.2 ⟨hf, by have := t.bd _ (t.ends f hf).2; omega⟩)
    obtain ⟨y, hy, hh⟩ := Int.exists_least_of_bdd (P := fun y => Joins (Le y T) b₁ b₂)
      ⟨k, fun z hz => by by_contra hc; exact s.sep (hz.mono (Le_mono (by omega) T))⟩ ⟨_, hall⟩
    exact ⟨y, hy, fun z hz hj => by have := hh z hj; omega⟩
  have yk : k < y := by by_contra hc; exact s.sep (hy.mono (Le_mono (by omega) T))
  have s' : Str S T G (y - 1) b₁ b₂ := ⟨s.m1, s.m2, s.r1, s.r2, hmin _ (by omega)⟩
  have yn : y ≤ n - 2 - k := by
    by_contra hc
    have := s'.fd t (i := n - 1 - k) (by omega) (by omega)
    exact u.sep (this _ u.m1 _ u.m2 (by have := u.r1; omega) (by have := u.r2; omega))
  have u' : StrD S T (n - 1 - H) (y + 1) c₁ c₂ := by
    refine ⟨u.m1, u.m2, u.r1, u.r2, fun h => ?_⟩
    refine D.not_both t (r := y) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · have hs := Le_mono (r := k) (r' := y) (by omega) T
      exact (j1.mono hs).trans (hy.trans (j2.mono hs).symm)
    · have hs := Ge_mono (r := n - 1 - k) (r' := y + 1) (by omega) T
      exact (i1.mono hs).trans (h.trans (i2.mono hs).symm)
  -- count
  have tp := three_parts T (i := G) (j := n - 1 - H) (by omega)
  rw [sum_two (by omega) (fun r h1 h2 => by
    by_cases hr : r < y
    · exact s'.two t h1 (by omega)
    · exact u'.two t (by omega) (by omega))] at tp
  set Hs := ∑ r ∈ Icc (G + 1) (n - 1 - H - 1), hr T r with hHs
  suffices hsuf : 2 * (m - 1 - 2 * k) + (d' - 1 - G - H) ≤ 2 * Hs by omega
  have general : ∀ r, G + k + 1 ≤ r → r ≤ n - 2 - H - k → ∃ v v', G + 1 ≤ v ∧ v ≤ y ∧ y ≤ v' ∧ v' ≤ n - 2 - H ∧
      m - 1 - 2 * k ≤ ∑ r ∈ Icc v v', hr T r ∧ (r ≤ y → m - 1 - 2 * k + (r - v) ≤ ∑ r ∈ Icc v v', hr T r) ∧
      (y ≤ r → m - 1 - 2 * k + (v' - r) ≤ ∑ r ∈ Icc v v', hr T r) ∧ (y = r → m - 1 - 2 * k + (r - v) + (v' - r) ≤ ∑ r ∈ Icc v v', hr T r) := by
    intro r r1 r2
    obtain ⟨z₁, hz1, w1⟩ := t.cov 0 r le_rfl (by omega) (by omega) (by omega)
    obtain ⟨z₂, hz2, w2⟩ := t.cov (m - 1) r (by omega) (by omega) (by omega) (by omega)
    have b1 : |z₁.2 - r| ≤ k := by have := abs_nonneg (z₁.1 - 0); omega
    have b2 : |z₂.2 - r| ≤ k := by have := abs_nonneg (z₂.1 - (m - 1)); omega
    rw [abs_le] at b1 b2
    have p1 := abs_nonneg (z₁.2 - r)
    have p2 := abs_nonneg (z₂.2 - r)
    have q1 := le_abs_self (z₁.2 - r)
    have q2 := le_abs_self (z₂.2 - r)
    have q3 := neg_abs_le (z₁.2 - r)
    have q4 := neg_abs_le (z₂.2 - r)
    refine ⟨min y (min z₁.2 z₂.2), max y (max z₁.2 z₂.2), by omega, by omega, by omega, by omega, ?_⟩
    have jl := u'.fu t (i := max y (max z₁.2 z₂.2)) (by omega) (by omega) _ hz1 _ hz2 (by omega) (by omega)
    have jg := s'.fd t (i := min y (min z₁.2 z₂.2)) (by omega) (by omega) _ hz1 _ hz2 (by omega) (by omega)
    have := wall_h w1 w2 (t.inter jg jl)
    rw [hz_band] at this
    generalize ∑ r ∈ Icc (min y (min z₁.2 z₂.2)) (max y (max z₁.2 z₂.2)), hr T r = Z at this ⊢
    clear tp hHs
    rcases abs_cases (z₁.2 - r) with h3 | h3 <;> rcases abs_cases (z₂.2 - r) with h4 | h4 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  have cut : ∀ v v', G + 1 ≤ v → v ≤ v' + 1 → v' ≤ n - 2 - H →
      Hs = ∑ r ∈ Icc (G + 1) (v - 1), hr T r + ∑ r ∈ Icc v v', hr T r + ∑ r ∈ Icc (v' + 1) (n - 2 - H), hr T r := by
    intro v v' h1 h2 h3
    rw [hHs, show n - 1 - H - 1 = n - 2 - H by ring, sum_split (hr T) (i := G + 1) (j := v) (l := n - 2 - H) h1 (by omega), sum_split (hr T) (i := v) (j := v' + 1) (l := n - 2 - H) (by omega) (by omega),
      show v' + 1 - 1 = v' by ring]
    ring
  have nn : ∀ i j, 0 ≤ ∑ r ∈ Icc i j, hr T r := fun i j => sum_nonneg (fun r _ => hr_nonneg T r)
  by_cases hy1 : y < G + k + 1
  · obtain ⟨v, v', a1, a2, a3, a4, a5, a6, a7, a8⟩ := general (G + k + 1) (by omega) (by omega)
    obtain ⟨M, M0, M1, M2⟩ := queueZ' (hr T) (hr_nonneg T) k (G + k + 1 + 1) (n - 2 - H) (fun r h1 h2 => u'.win t (by omega) (by omega) (by omega) (by omega))
    have c := cut v v' a1 (by omega) a4
    have n1 := nn (G + 1) (v - 1)
    have b := a7 (by omega)
    by_cases hv : G + k + 1 ≤ v'
    · have := M2 v' (by omega) a4; omega
    · have := M2 (G + k + 1) (by omega) (by omega)
      have := sum_split (hr T) (i := v' + 1) (j := G + k + 1 + 1) (l := n - 2 - H) (by omega) (by omega)
      have := nn (v' + 1) (G + k + 1 + 1 - 1); omega
  by_cases hy2 : n - 2 - H - k < y
  · obtain ⟨v, v', a1, a2, a3, a4, a5, a6, a7, a8⟩ := general (n - 2 - H - k) (by omega) (by omega)
    obtain ⟨M, M0, M1, M2⟩ := queueZ (hr T) (hr_nonneg T) k (G + 1) (n - 2 - H - k - 1) (fun r h1 h2 => s'.win t (by omega) (by omega) (by omega) (by omega))
    have c := cut v v' a1 (by omega) a4
    have n1 := nn (v' + 1) (n - 2 - H)
    have b := a6 (by omega)
    by_cases hv : v ≤ n - 2 - H - k
    · have := M2 v a1 (by omega); omega
    · have := M2 (n - 2 - H - k) (by omega) (by omega)
      have := sum_split (hr T) (i := G + 1) (j := n - 2 - H - k) (l := v - 1) (by omega) (by omega)
      have := nn (n - 2 - H - k) (v - 1); omega
  · obtain ⟨v, v', a1, a2, a3, a4, a5, a6, a7, a8⟩ := general y (by omega) (by omega)
    obtain ⟨M, M0, M1, M2⟩ := queueZ (hr T) (hr_nonneg T) k (G + 1) (y - 1) (fun r h1 h2 => s'.win t (by omega) (by omega) (by omega) (by omega))
    obtain ⟨M', M0', M1', M2'⟩ := queueZ' (hr T) (hr_nonneg T) k (y + 1) (n - 2 - H) (fun r h1 h2 => u'.win t (by omega) (by omega) (by omega) (by omega))
    have c := cut v v' a1 (by omega) a4
    have b := a8 rfl
    have := M2 v a1 (by omega)
    have := M2' v' (by omega) a4
    omega

/-- **Left/right and diagonal pairings.** -/
theorem lr (t : Tree k m n S T) {e d' : ℤ} (hm : m = 4 * k + 2 + e) (hnn : n = 4 * k + 2 + d') (e1 : 1 ≤ e) (ek : e ≤ k) (d1 : 1 ≤ d') {a b c d : Cell} {P Q : Finset Edge}
    (C : Corners k m n S a b c d) (D : Down T a b c d P Q) :
    e * (d' + k) ≤ (2 * k + 1) * (T.card + 1 - (2 * n + 2 * k + 2 * e)) := by
  have ba := t.bd _ C.ma
  have bb := t.bd _ C.mb
  have bc := t.bd _ C.mc
  have bd := t.bd _ C.md
  have da := C.da; have db := C.db; have dc := C.dc; have dd := C.dd
  by_cases h1 : Joins (Le k T) a b <;> by_cases h2 : Joins (Ge (n - 1 - k) T) c d
  · exfalso
    exact D.not_both t (r := k) (by omega) (by omega) (by omega) (by omega) h1 (h2.mono (Ge_mono (by omega) T))
  · obtain ⟨P', Q', D'⟩ := D.flip n
    have := lr_one t.flip hm hnn e1 d1 C.flip D' (by rwa [Le_flip, Joins.flip_iff]) (by rw [Ge_flip, Joins.flip_iff, show n - 1 - (n - 1 - (k : ℤ)) = k by ring]; exact h1)
    rw [card_flip] at this
    have h3 : (k : ℤ) + d' ≤ 2 * (T.card + 1 - (2 * n + 2 * k + 2 * e)) := by omega
    nlinarith
  · have := lr_one t hm hnn e1 d1 C D h1 h2
    have h3 : (k : ℤ) + d' ≤ 2 * (T.card + 1 - (2 * n + 2 * k + 2 * e)) := by omega
    nlinarith
  · have := lr_two t hm hnn e1 d1 C D h1 h2
    have h3 : 2 * e + d' - 1 ≤ 2 * (T.card + 1 - (2 * n + 2 * k + 2 * e)) := by omega
    nlinarith [mul_nonneg (by linarith : 0 ≤ e) (by linarith : 0 ≤ d' - 1), mul_nonneg (by linarith : (0 : ℤ) ≤ k - e) (by linarith : 0 ≤ d' - 1)]

end WF
