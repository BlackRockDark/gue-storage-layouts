import WF.Rows

/-! Two strands in a range of rows, their windows, and the estimate at a separate end. -/

namespace WF
open Finset Relation
open scoped Classical

variable {k : ℕ} {m n : ℤ} {S : Finset Cell} {T : Finset Edge}

lemma vt_ge' {F : Finset Edge} {a b : Cell} (h : Joins F a b) : b.2 - a.2 ≤ vt F := by
  by_cases h1 : b.2 ≤ a.2
  · have := vt_nonneg F; omega
  push Not at h1
  have h2 : ∑ r ∈ Icc a.2 (b.2 - 1), (1 : ℤ) ≤ ∑ r ∈ Icc a.2 (b.2 - 1), vr F r := by
    refine sum_le_sum (fun r hr => ?_)
    rw [mem_Icc] at hr
    obtain ⟨x, hx⟩ := cross_v h hr.1 (by omega)
    exact vr_pos hx
  have := sum_vr_le F (Icc a.2 (b.2 - 1))
  rw [sum_const, Int.card_Icc] at h2
  simp only [nsmul_eq_mul, mul_one] at h2
  omega

lemma vt_ge {F : Finset Edge} {a b : Cell} (h : Joins F a b) : |b.2 - a.2| ≤ vt F :=
  abs_le.2 ⟨by have := vt_ge' h.symm; omega, vt_ge' h⟩

/-- horizontal edges in the rows `i..j` -/
lemma hz_band (F : Finset Edge) (i j : ℤ) : hz (Ge i (Le j F)) = ∑ r ∈ Icc i j, hr F r := by
  rw [← sum_hr (Ge i (Le j F)) (Icc i j)]
  · refine sum_congr rfl (fun r hr => ?_)
    rw [mem_Icc] at hr
    unfold WF.hr; congr 2; ext ⟨⟨x, y⟩, b⟩
    simp only [mem_filter, mem_Ge, mem_Le]
    constructor
    · rintro ⟨h, h2⟩; exact ⟨h.1.1, h2⟩
    · rintro ⟨h, h2, h3⟩; subst h2; subst h3; exact ⟨⟨⟨h, hr.2⟩, hr.1⟩, rfl, rfl⟩
  · rintro ⟨⟨x, y⟩, b⟩ he hb
    simp only at hb; subst hb
    rw [mem_Ge, mem_Le] at he; rw [mem_Icc]; exact ⟨he.2, he.1.2⟩

def Win (h : ℤ → ℤ) (k : ℕ) (r : ℤ) : Prop := ∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ (i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j ∨ i + 1 ≤ ∑ j ∈ Icc r (r + i), h j)

lemma Win.flip {h h' : ℤ → ℤ} {k : ℕ} {r c : ℤ} (e : ∀ j, h' j = h (c - j)) (w : Win h' k (c - r)) : Win h k r := by
  obtain ⟨i, h1, h2, h3⟩ := w
  refine ⟨i, h1, h2, ?_⟩
  simp only [e] at h3
  rw [sum_flip h, sum_flip h] at h3
  rcases h3 with h3 | h3
  · right; rwa [show c - (c - r) = r by ring, show c - (c - r - i) = r + i by ring] at h3
  · left; rwa [show c - (c - r) = r by ring, show c - (c - r + i) = r - i by ring] at h3

/-- two cells high up that are not joined in the rows `≤ R` -/
structure Str (S : Finset Cell) (T : Finset Edge) (G R : ℤ) (b₁ b₂ : Cell) : Prop where
  m1 : b₁ ∈ S
  m2 : b₂ ∈ S
  r1 : b₁.2 ≤ G
  r2 : b₂.2 ≤ G
  sep : ¬ Joins (Le R T) b₁ b₂

lemma Str.mono {G G' R R' : ℤ} {b₁ b₂ : Cell} (s : Str S T G R b₁ b₂) (h : G ≤ G') (h' : R' ≤ R) : Str S T G' R' b₁ b₂ :=
  ⟨s.m1, s.m2, s.r1.trans h, s.r2.trans h, fun hh => s.sep (hh.mono (Le_mono h' T))⟩

lemma Str.edges (t : Tree k m n S T) {r : ℤ} {b₁ b₂ : Cell} (s : Str S T r r b₁ b₂) :
    ∃ x y, x ≠ y ∧ ((x, r), false) ∈ T ∧ ((y, r), false) ∈ T ∧ Joins (Le r T) b₁ (x, r) ∧ Joins (Le r T) b₂ (y, r) :=
  two_cross (t.conn _ s.m1 _ s.m2) s.r1 s.r2 s.sep

lemma Str.two (t : Tree k m n S T) {G R r : ℤ} {b₁ b₂ : Cell} (s : Str S T G R b₁ b₂) (h1 : G ≤ r) (h2 : r ≤ R) : vr T r = 2 := by
  obtain ⟨x, y, h, hx, hy, -⟩ := (s.mono h1 h2).edges t
  exact le_antisymm (t.two r) (vr_two hx hy h)

lemma Str.either (t : Tree k m n S T) {G R r : ℤ} {b₁ b₂ : Cell} (s : Str S T G R b₁ b₂) (h1 : G ≤ r) (h2 : r ≤ R) {p : Cell} (hp : p ∈ S) (hr : p.2 ≤ r) :
    Joins (Le r T) b₁ p ∨ Joins (Le r T) b₂ p := by
  obtain ⟨x, y, h, hx, hy, j1, j2⟩ := (s.mono h1 h2).edges t
  obtain ⟨z, hz, j3⟩ := exit_dn (t.conn p hp _ (t.top hx).2) hr (by simp)
  rcases t.third hx hy hz h with rfl | rfl
  · exact Or.inl (j1.trans j3.symm)
  · exact Or.inr (j2.trans j3.symm)

lemma Str.fd (t : Tree k m n S T) {G R i : ℤ} {b₁ b₂ : Cell} (s : Str S T G R b₁ b₂) (h1 : G < i) (h2 : i ≤ R + 1) : FD S T i := by
  have := t.fu_or_fd (i - 1) (fun h => (s.mono (G' := i - 1) (R' := i - 1) (by omega) (by omega)).sep (h _ s.m1 _ s.m2 (by have := s.r1; omega) (by have := s.r2; omega)))
    ⟨b₁, s.m1, by have := s.r1; omega⟩
  rwa [sub_add_cancel] at this

/-- a column missed by two balls -/
lemma missed {x₁ x₂ : ℤ} (hm : 4 * (k : ℤ) + 3 ≤ m) (h1 : 0 ≤ x₁) (h1' : x₁ < m) (h2 : 0 ≤ x₂) (h2' : x₂ < m) :
    ∃ X, 0 ≤ X ∧ X < m ∧ (k : ℤ) + 1 ≤ |X - x₁| ∧ (k : ℤ) + 1 ≤ |X - x₂| := by
  by_cases a1 : (k : ℤ) + 1 ≤ x₁ ∧ (k : ℤ) + 1 ≤ x₂
  · exact ⟨0, le_rfl, by omega, by rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _), by rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _)⟩
  by_cases a2 : x₁ + k + 1 < m ∧ (x₁ + 2 * k + 2 ≤ x₂ ∨ x₂ ≤ x₁)
  · refine ⟨x₁ + k + 1, by omega, a2.1, le_trans (by omega) (le_abs_self _), ?_⟩
    rcases a2.2 with h | h
    · rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _)
    · exact le_trans (by omega) (le_abs_self _)
  · refine ⟨x₂ + k + 1, by omega, by omega, ?_, le_trans (by omega) (le_abs_self _)⟩
    by_cases h : x₁ ≤ x₂
    · exact le_trans (by omega) (le_abs_self _)
    · rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _)

lemma abs_split {a b c : ℤ} {s t : ℤ} (h1 : s ≤ |a - b|) (h2 : |c - a| + t ≤ s - 1) : t + 1 ≤ |c - b| := by
  have := abs_sub_le a c b
  rw [abs_sub_comm a c] at this; omega

/-- **Windows of two strands.** -/
theorem Str.win (t : Tree k m n S T) (hm : 4 * (k : ℤ) + 3 ≤ m) {G R r : ℤ} {b₁ b₂ : Cell} (s : Str S T G R b₁ b₂) (h1 : G + 1 + k ≤ r) (h2 : r + k ≤ R) (h3 : r < n) :
    Win (hr T) k r := by
  have r0 : 0 ≤ r := by have := (t.bd _ s.m1).2.1; have := s.r1; omega
  obtain ⟨x, y, h, hx, hy, j1, j2⟩ := (s.mono (G' := r) (R' := r) (by omega) (by omega)).edges t
  have bx := t.bd _ (t.top hx).1
  have bY := t.bd _ (t.top hy).1
  obtain ⟨X, X0, X1, X2, X3⟩ := missed hm bx.1.1 bx.1.2 bY.1.1 bY.1.2
  obtain ⟨w, hw, hd⟩ := t.cov X r X0 X1 r0 h3
  have hd' := abs_nonneg (w.1 - X)
  have hd2 := abs_nonneg (w.2 - r)
  have main : ∀ c : ℤ, (c, r) ∈ S → (k : ℤ) + 1 ≤ |X - c| → (Joins (Le r T) b₁ (c, r) ∨ Joins (Le r T) b₂ (c, r)) →
      Joins (Le (max r w.2) T) (c, r) w → Win (hr T) k r := by
    intro c hc hX _ hj
    have hg : Joins (Ge (min r w.2) T) (c, r) w := by
      have : |w.2 - r| ≤ k := by omega
      rw [abs_le] at this
      refine s.fd t (i := min r w.2) ?_ ?_ _ hc _ hw (min_le_left _ _) (min_le_right _ _)
      · rw [lt_min_iff]; omega
      · have := min_le_left r w.2; omega
    have hb := hz_ge (t.inter hg hj)
    rw [hz_band] at hb
    have hc2 : |w.2 - r| + 1 ≤ |w.1 - c| := abs_split hX (by omega)
    refine ⟨|w.2 - r|, abs_nonneg _, by omega, ?_⟩
    rcases le_total w.2 r with hle | hle
    · left; rw [min_eq_right hle, max_eq_left hle] at hb
      rw [abs_of_nonpos (by omega : w.2 - r ≤ 0)] at hc2 ⊢
      rw [show r - -(w.2 - r) = w.2 by ring]; exact hc2.trans hb
    · right; rw [min_eq_left hle, max_eq_right hle] at hb
      rw [abs_of_nonneg (by omega : 0 ≤ w.2 - r)] at hc2 ⊢
      rw [show r + (w.2 - r) = w.2 by ring]; exact hc2.trans hb
  have hv : |w.2 - r| ≤ k := by omega
  rw [abs_le] at hv
  rcases s.either t (r := max r w.2) (by have := le_max_left r w.2; omega) (max_le (by omega) (by omega)) hw (le_max_right _ _) with hh | hh
  · exact main x (t.top hx).1 X2 (Or.inl j1) ((j1.mono (Le_mono (le_max_left _ _) T)).symm.trans hh)
  · exact main y (t.top hy).1 X3 (Or.inr j2) ((j2.mono (Le_mono (le_max_left _ _) T)).symm.trans hh)

/-- two cells low down that are not joined in the rows `≥ R` -/
structure StrD (S : Finset Cell) (T : Finset Edge) (G R : ℤ) (b₁ b₂ : Cell) : Prop where
  m1 : b₁ ∈ S
  m2 : b₂ ∈ S
  r1 : G ≤ b₁.2
  r2 : G ≤ b₂.2
  sep : ¬ Joins (Ge R T) b₁ b₂

lemma StrD.mono {G G' R R' : ℤ} {b₁ b₂ : Cell} (s : StrD S T G R b₁ b₂) (h : G' ≤ G) (h' : R ≤ R') : StrD S T G' R' b₁ b₂ :=
  ⟨s.m1, s.m2, h.trans s.r1, h.trans s.r2, fun hh => s.sep (hh.mono (Ge_mono h' T))⟩

lemma StrD.flip {G R : ℤ} {b₁ b₂ : Cell} (n : ℤ) (s : StrD S T G R b₁ b₂) : Str (S.image (fl n)) (T.image (fe n)) (n - 1 - G) (n - 1 - R) (fl n b₁) (fl n b₂) := by
  refine ⟨mem_image_of_mem _ s.m1, mem_image_of_mem _ s.m2, ?_, ?_, ?_⟩
  · have := s.r1; simp only [fl]; omega
  · have := s.r2; simp only [fl]; omega
  · rw [Le_flip, Joins.flip_iff, show n - 1 - (n - 1 - R) = R by ring]; exact s.sep

lemma Str.unflip {G R : ℤ} {b₁ b₂ : Cell} (n : ℤ) (s : Str (S.image (fl n)) (T.image (fe n)) G R b₁ b₂) : StrD S T (n - 1 - G) (n - 1 - R) (fl n b₁) (fl n b₂) := by
  refine ⟨mem_fl.1 s.m1, mem_fl.1 s.m2, ?_, ?_, ?_⟩
  · have := s.r1; simp only [fl]; omega
  · have := s.r2; simp only [fl]; omega
  · intro h; have := h.flip n; rw [fl_fl, fl_fl, ← Le_flip] at this; exact s.sep this

lemma StrD.two (t : Tree k m n S T) {G R r : ℤ} {b₁ b₂ : Cell} (s : StrD S T G R b₁ b₂) (h1 : R - 1 ≤ r) (h2 : r ≤ G - 1) : vr T r = 2 := by
  have := (s.flip n).two t.flip (r := n - 2 - r) (by omega) (by omega)
  rwa [vr_flip, show n - 2 - (n - 2 - r) = r by ring] at this

lemma StrD.fu (t : Tree k m n S T) {G R i : ℤ} {b₁ b₂ : Cell} (s : StrD S T G R b₁ b₂) (h1 : i < G) (h2 : R - 1 ≤ i) : FU S T i := by
  have := (s.flip n).fd t.flip (i := n - 1 - i) (by omega) (by omega)
  rwa [FD_flip, show n - 1 - (n - 1 - i) = i by ring] at this

lemma StrD.win (t : Tree k m n S T) (hm : 4 * (k : ℤ) + 3 ≤ m) {G R r : ℤ} {b₁ b₂ : Cell} (s : StrD S T G R b₁ b₂) (h1 : r + k + 1 ≤ G) (h2 : R + k ≤ r) (h3 : 0 ≤ r) :
    Win (hr T) k r :=
  Win.flip (h' := hr (T.image (fe n))) (c := n - 1) (fun j => hr_flip n j T) ((s.flip n).win t.flip hm (by omega) (by omega) (by omega))

/-- **The estimate (F2) at a separate end.** -/
theorem upper_end (t : Tree k m n S T) {e : ℤ} (hm : m = 4 * k + 2 + e) (e0 : 0 ≤ e) (hn : 0 < n) {w₁ w₂ : Cell} (h1 : w₁ ∈ S) (h2 : w₂ ∈ S)
    (d1 : w₁.1 + w₁.2 ≤ k) (d2 : m - 1 - w₂.1 + w₂.2 ≤ k) (hs : ¬ Joins (Le k T) w₁ w₂) :
    ∃ (G : ℤ) (b₁ b₂ : Cell), 0 ≤ G ∧ G ≤ k ∧ Str S T G k b₁ b₂ ∧ Joins (Le k T) w₁ b₁ ∧ Joins (Le k T) w₂ b₂ ∧ e + 3 * G ≤ (Le G T).card := by
  have s0 : Str S T k k w₁ w₂ := ⟨h1, h2, by have := t.bd _ h1; omega, by have := t.bd _ h2; omega, hs⟩
  let C : Cell → Finset Cell := fun w => S.filter (fun p => p.2 ≤ k ∧ Joins (Le k T) w p)
  have mC : ∀ w p, p ∈ C w ↔ p ∈ S ∧ p.2 ≤ k ∧ Joins (Le k T) w p := fun w p => by simp [C]
  have c1 : w₁ ∈ C w₁ := (mC _ _).2 ⟨h1, s0.r1, .refl _ _⟩
  have c2 : w₂ ∈ C w₂ := (mC _ _).2 ⟨h2, s0.r2, .refl _ _⟩
  obtain ⟨p₁, hp1, mp1⟩ := exists_min_image (C w₁) (fun p => p.1 + p.2) ⟨_, c1⟩
  obtain ⟨p₂, hp2, mp2⟩ := exists_min_image (C w₂) (fun p => p.1 + p.2) ⟨_, c2⟩
  obtain ⟨q₁, hq1, mq1⟩ := exists_max_image (C w₁) (fun p => p.1 - p.2) ⟨_, c1⟩
  obtain ⟨q₂, hq2, mq2⟩ := exists_max_image (C w₂) (fun p => p.1 - p.2) ⟨_, c2⟩
  have e1 := mp1 _ c1
  have e2 := mq2 _ c2
  rw [mC] at hp1 hp2 hq1 hq2
  have key : p₂.1 + p₂.2 - k ≤ q₁.1 - q₁.2 + k + 1 := by
    by_cases hh : q₁.1 - q₁.2 + k + 1 < m
    · have h0 : 0 ≤ q₁.1 - q₁.2 + k + 1 := by have := t.bd _ hq1.1; omega
      obtain ⟨w, hw, hd⟩ := t.cov (q₁.1 - q₁.2 + k + 1) 0 h0 hh le_rfl hn
      have b := t.bd _ hw
      rw [sub_zero, abs_of_nonneg b.2.1] at hd
      have hd1 := le_abs_self (w.1 - (q₁.1 - q₁.2 + k + 1))
      have hd2 := neg_abs_le (w.1 - (q₁.1 - q₁.2 + k + 1))
      have hd3 := abs_nonneg (w.1 - (q₁.1 - q₁.2 + k + 1))
      rcases s0.either t le_rfl le_rfl hw (by omega) with hj | hj
      · have := mq1 w ((mC _ _).2 ⟨hw, by omega, hj⟩); omega
      · have := mp2 w ((mC _ _).2 ⟨hw, by omega, hj⟩); omega
    · have := mp2 _ c2
      have := t.bd _ h2; have := s0.r2; omega
  obtain ⟨G, hG, hG'⟩ : ∃ G, G = max (max p₁.2 q₁.2) (max p₂.2 q₂.2) ∧ G ≤ k := ⟨_, rfl, by simp only [max_le_iff]; exact ⟨⟨hp1.2.1, hq1.2.1⟩, hp2.2.1, hq2.2.1⟩⟩
  have g1 : p₁.2 ≤ G ∧ q₁.2 ≤ G ∧ p₂.2 ≤ G ∧ q₂.2 ≤ G ∧ (G = p₁.2 ∨ G = q₁.2 ∨ G = p₂.2 ∨ G = q₂.2) := by omega
  clear hG
  have G0 : 0 ≤ G := by have := t.bd _ hp1.1; omega
  have hLe : Le G T ⊆ Le k T := Le_mono hG' T
  have s1 : Str S T G k p₁ p₂ := ⟨hp1.1, hp2.1, g1.1, g1.2.2.1, fun h => hs (hp1.2.2.trans (h.trans hp2.2.2.symm))⟩
  have low : ∃ z ∈ S, G < z.2 := by
    obtain ⟨x, y, -, hx, -⟩ := (s1.mono le_rfl hG').edges t
    exact ⟨_, (t.top hx).2, by simp⟩
  obtain ⟨z, hz, zG⟩ := low
  have join : ∀ p q o : Cell, p ∈ S → q ∈ S → o ∈ S → p.2 ≤ G → q.2 ≤ G → o.2 ≤ G → Joins (Le k T) p q → ¬ Joins (Le k T) p o → Joins (Le G T) p q := by
    intro p q o hp hq ho ap aq ao hj hn
    by_contra hh
    obtain ⟨x, y, hxy, hx, hy, j1, j2⟩ := two_cross (t.conn p hp q hq) ap aq hh
    obtain ⟨c, hc, j3⟩ := exit_dn (t.conn o ho z hz) ao zG
    rcases t.third hx hy hc hxy with rfl | rfl
    · exact hn ((j1.trans j3.symm).mono hLe)
    · exact hn (hj.trans ((j2.trans j3.symm).mono hLe))
  have J1 := join p₁ q₁ p₂ hp1.1 hq1.1 hp2.1 g1.1 g1.2.1 g1.2.2.1 (hp1.2.2.symm.trans hq1.2.2) s1.sep
  have J2 := join p₂ q₂ p₁ hp2.1 hq2.1 hp1.1 g1.2.2.1 g1.2.2.2.1 g1.1 (hp2.2.2.symm.trans hq2.2.2) (fun h => s1.sep h.symm)
  obtain ⟨x₁, -, X1⟩ := exit_dn (t.conn p₁ hp1.1 z hz) g1.1 zG
  obtain ⟨x₂, -, X2⟩ := exit_dn (t.conn p₂ hp2.1 z hz) g1.2.2.1 zG
  have dis : Disjoint (EC (Le G T) p₁) (EC (Le G T) p₂) := by
    rw [disjoint_left]; intro f hf hf'
    rw [mem_EC] at hf hf'
    exact s1.sep ((hf.2.trans hf'.2.symm).mono hLe)
  have hu : EC (Le G T) p₁ ∪ EC (Le G T) p₂ ⊆ Le G T := union_subset (EC_sub _ _) (EC_sub _ _)
  have H := hz_mono hu
  have V := vt_mono hu
  rw [hz_union dis] at H
  rw [vt_union dis] at V
  have a1 := hz_ge' (joins_EC J1)
  have a2 := hz_ge' (joins_EC J2)
  have v1 := vt_ge' (joins_EC X1)
  have v2 := vt_ge' (joins_EC X2)
  have v3 := vt_ge' ((joins_EC J1).symm.trans (joins_EC X1))
  have v4 := vt_ge' ((joins_EC J2).symm.trans (joins_EC X2))
  have hc := hz_add_vt (Le G T)
  refine ⟨G, p₁, p₂, G0, hG', s1, hp1.2.2, hp2.2.2, ?_⟩
  simp only at e1 e2 v1 v2 v3 v4
  have n1 := (t.bd _ hp1.1).2.1
  have n2 := (t.bd _ hp2.1).2.1
  have n3 := (t.bd _ hq1.1).2.1
  have n4 := (t.bd _ hq2.1).2.1
  omega

theorem lower_end (t : Tree k m n S T) {e : ℤ} (hm : m = 4 * k + 2 + e) (e0 : 0 ≤ e) (hn : 0 < n) {w₁ w₂ : Cell} (h1 : w₁ ∈ S) (h2 : w₂ ∈ S)
    (d1 : w₁.1 + (n - 1 - w₁.2) ≤ k) (d2 : m - 1 - w₂.1 + (n - 1 - w₂.2) ≤ k) (hs : ¬ Joins (Ge (n - 1 - k) T) w₁ w₂) :
    ∃ (G : ℤ) (b₁ b₂ : Cell), 0 ≤ G ∧ G ≤ k ∧ StrD S T (n - 1 - G) (n - 1 - k) b₁ b₂ ∧ Joins (Ge (n - 1 - k) T) w₁ b₁ ∧ Joins (Ge (n - 1 - k) T) w₂ b₂ ∧ e + 3 * G ≤ (Ge (n - 1 - G) T).card := by
  obtain ⟨G, b₁, b₂, h3, h4, h5, h6, h7, h8⟩ := upper_end t.flip hm e0 hn (mem_image_of_mem (fl n) h1) (mem_image_of_mem (fl n) h2) d1 d2
    (by rw [Le_flip, Joins.flip_iff]; exact hs)
  refine ⟨G, fl n b₁, fl n b₂, h3, h4, h5.unflip n, ?_, ?_, ?_⟩
  · have := h6.flip n; rwa [Le_flip, image_fe_fe, fl_fl] at this
  · have := h7.flip n; rwa [Le_flip, image_fe_fe, fl_fl] at this
  · rwa [Le_flip, card_flip] at h8

end WF
