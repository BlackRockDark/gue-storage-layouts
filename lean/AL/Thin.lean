import AL.Main

/-! Floors of any width: identify two neighbouring rows; covers with at most one vertical edge
between any two neighbouring rows ("thin" covers). -/

namespace LB

open Gue Finset

/-- a connected set of cells of the floor with `H` rows and `W` columns within distance `k` of every
cell of the floor (no door is asked for) -/
structure Cov (k H W : ℕ) (S : Finset Cell) : Prop where
  sub : S ⊆ Board H W
  conn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (Step S) p q
  cover : ∀ p ∈ Board H W, ∃ q ∈ S, Gue.dist p q ≤ k

lemma mem_board {H W : ℕ} {p : Cell} : p ∈ Board H W ↔ (1 ≤ p.1 ∧ p.1 ≤ H) ∧ 1 ≤ p.2 ∧ p.2 ≤ W := by
  simp only [Board, mem_product, mem_Icc]

theorem Cov.of_layout {k H W : ℕ} {S : Finset Cell} (h : Layout k H W S) : Cov k H W S :=
  ⟨h.sub, h.conn, h.cover⟩

theorem Cov.net {k H : ℕ} {S : Finset Cell} (h : Cov k H (2 * k + 2) S) : Net k H S :=
  ⟨h.sub, h.conn, fun p hp _ => h.cover p hp⟩

/-- a map of cells that moves neighbours to neighbours or together carries covers to covers -/
lemma Cov.image {k H W H' W' : ℕ} {S : Finset Cell} (h : Cov k H W S) (f : Cell → Cell)
    (hf : ∀ p ∈ Board H W, f p ∈ Board H' W') (h1 : ∀ p q, Gue.dist (f p) (f q) ≤ Gue.dist p q)
    (hs : ∀ p ∈ Board H' W', ∃ q ∈ Board H W, f q = p) : Cov k H' W' (S.image f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    exact hf q (h.sub hq)
  · intro p hp q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hp
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hq
    have key : ∀ q, Relation.ReflTransGen (Step S) p q →
        Relation.ReflTransGen (Step (S.image f)) (f p) (f q) := by
      intro q this
      induction this with
      | refl => exact .refl
      | @tail b c _ h2 ih =>
        by_cases e : f b = f c
        · rwa [← e]
        · refine ih.tail ⟨mem_image_of_mem _ h2.1, mem_image_of_mem _ h2.2.1, ?_⟩
          have a1 := h1 b c
          have a2 : Gue.dist b c = 1 := h2.2.2
          have a3 : Gue.dist (f b) (f c) ≠ 0 := by
            intro h0; apply e; unfold Gue.dist at h0; ext <;> omega
          unfold Adj; omega
    exact key q (h.conn p (by assumption) q (by assumption))
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := hs p hp
    obtain ⟨s, hs, hd⟩ := h.cover q hq
    exact ⟨f s, mem_image_of_mem _ hs, (h1 q s).trans hd⟩

/-- exchange of rows and columns -/
theorem Cov.swap {k H W : ℕ} {S : Finset Cell} (h : Cov k H W S) :
    Cov k W H (S.image Prod.swap) ∧ (S.image Prod.swap).card = S.card := by
  refine ⟨h.image _ ?_ ?_ ?_, card_image_of_injective _ Prod.swap_injective⟩
  · intro p hp; rw [mem_board] at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega
  · intro p q; simp only [Gue.dist, Prod.fst_swap, Prod.snd_swap]; omega
  · intro p hp; refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    rw [mem_board] at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega

/-- the rows `r` and `r+1` are identified -/
def fold (r : ℕ) (p : Cell) : Cell := (if p.1 ≤ r then p.1 else p.1 - 1, p.2)

/-- the columns `j` with a vertical edge of `S` between the rows `r` and `r+1` -/
def cut (S : Finset Cell) (r : ℕ) : Finset Cell := S.filter (fun p => p.1 = r ∧ (r + 1, p.2) ∈ S)

lemma mem_cut {S : Finset Cell} {r : ℕ} {p : Cell} :
    p ∈ cut S r ↔ p ∈ S ∧ p.1 = r ∧ (r + 1, p.2) ∈ S := mem_filter

/-- **Lemma 7.2.** Identifying two neighbouring rows gives a cover with `V_r` cells less -/
theorem Cov.fold {k H W : ℕ} {S : Finset Cell} (h : Cov k (H + 1) W S) {r : ℕ} (r1 : 1 ≤ r)
    (r2 : r ≤ H) : Cov k H W (S.image (fold r)) ∧ (S.image (fold r)).card + (cut S r).card ≤ S.card := by
  constructor
  · refine h.image _ ?_ ?_ ?_
    · intro p hp; rw [mem_board] at *; simp only [LB.fold]; split_ifs <;> omega
    · intro p q; simp only [Gue.dist, LB.fold]; split_ifs <;> omega
    · intro p hp
      rw [mem_board] at hp
      by_cases hh : p.1 ≤ r
      · exact ⟨p, by rw [mem_board]; omega, by simp only [LB.fold, hh, ite_true]⟩
      · refine ⟨(p.1 + 1, p.2), by rw [mem_board]; dsimp only; omega, ?_⟩
        have : ¬ p.1 + 1 ≤ r := by omega
        simp only [LB.fold, this, ite_false, Nat.add_sub_cancel]
  · have hsub : S.image (LB.fold r) ⊆ (S \ cut S r).image (LB.fold r) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      by_cases hc : q ∈ cut S r
      · obtain ⟨_, c1, c2⟩ := mem_cut.1 hc
        refine mem_image.2 ⟨(r + 1, q.2), mem_sdiff.2 ⟨c2, fun hh => ?_⟩, ?_⟩
        · have := (mem_cut.1 hh).2.1; dsimp only at this; omega
        · have a1 : ¬ r + 1 ≤ r := by omega
          have a2 : q.1 ≤ r := by omega
          unfold LB.fold
          dsimp only
          rw [if_neg a1, if_pos a2, c1, Nat.add_sub_cancel]
      · exact mem_image_of_mem _ (mem_sdiff.2 ⟨hq, hc⟩)
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 := card_sdiff_add_card_eq_card (filter_subset (fun p => p.1 = r ∧ (r + 1, p.2) ∈ S) S)
    unfold cut at *
    omega

/-- thin: at most one vertical edge between any two neighbouring rows -/
def Thin (S : Finset Cell) : Prop := ∀ r, (cut S r).card ≤ 1

lemma Thin.eq {S : Finset Cell} (h : Thin S) {r a b : ℕ} (a1 : (r, a) ∈ S) (a2 : (r + 1, a) ∈ S)
    (b1 : (r, b) ∈ S) (b2 : (r + 1, b) ∈ S) : a = b := by
  have := card_le_one.1 (h r) (r, a) (mem_cut.2 ⟨a1, rfl, a2⟩) (r, b) (mem_cut.2 ⟨b1, rfl, b2⟩)
  exact (Prod.mk.inj this).2

/-- steps inside the rows `x, .., y` -/
def Band (S : Finset Cell) (x y : ℕ) (a b : Cell) : Prop :=
  Step S a b ∧ (x ≤ a.1 ∧ a.1 ≤ y) ∧ x ≤ b.1 ∧ b.1 ≤ y

/-- Lemma 7.3, first step: in a thin set one can go from `p` to `q` inside the rows between them -/
lemma Thin.band {S : Finset Cell} (h : Thin S) {x y : ℕ} {p q : Cell} (hp : x ≤ p.1 ∧ p.1 ≤ y)
    (hpq : Relation.ReflTransGen (Step S) p q) :
    (x ≤ q.1 ∧ q.1 ≤ y → Relation.ReflTransGen (Band S x y) p q) ∧
    (y < q.1 → ∃ j, (y, j) ∈ S ∧ (y + 1, j) ∈ S ∧ Relation.ReflTransGen (Band S x y) p (y, j)) ∧
    (q.1 < x → ∃ i j, x = i + 1 ∧ (i, j) ∈ S ∧ (i + 1, j) ∈ S ∧
      Relation.ReflTransGen (Band S x y) p (i + 1, j)) := by
  induction hpq with
  | refl => exact ⟨fun _ => .refl, by omega, by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    obtain ⟨hb, hc, ha⟩ := hbc
    have ha' := adj_iff.1 ha
    dsimp only at *
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · by_cases hb1 : x ≤ b1 ∧ b1 ≤ y
      · exact (i1 hb1).tail ⟨⟨hb, hc, ha⟩, hb1, hh⟩
      · by_cases hb2 : y < b1
        · obtain ⟨j, j1, j2, j3⟩ := i2 hb2
          obtain ⟨rfl, rfl, rfl⟩ : c1 = y ∧ b1 = y + 1 ∧ c2 = b2 := by clear i1 i2 i3; omega
          rwa [h.eq hc hb j1 j2]
        · obtain ⟨i, j, rfl, j1, j2, j3⟩ := i3 (by omega)
          obtain ⟨rfl, rfl, rfl⟩ : c1 = i + 1 ∧ b1 = i ∧ c2 = b2 := by clear i1 i2 i3; omega
          rwa [h.eq hb hc j1 j2]
    · by_cases hb2 : y < b1
      · exact i2 hb2
      · obtain ⟨rfl, rfl, rfl⟩ : b1 = y ∧ c1 = b1 + 1 ∧ c2 = b2 := by clear i1 i2 i3; omega
        exact ⟨c2, hb, hc, i1 (by omega)⟩
    · by_cases hb2 : b1 < x
      · exact i3 hb2
      · obtain ⟨rfl, rfl⟩ : b1 = c1 + 1 ∧ c2 = b2 := by clear i1 i2 i3; omega
        obtain rfl : x = c1 + 1 := by omega
        exact ⟨c1, c2, rfl, hc, hb, i1 (by omega)⟩

/-- every row has a horizontal edge at the column cut `c` within `k` rows -/
def Near (k H W : ℕ) (S : Finset Cell) : Prop :=
  ∀ c, k + 1 ≤ c → c + k + 1 ≤ W → ∀ r, 1 ≤ r → r ≤ H →
    ∃ i, r ≤ i + k ∧ i ≤ r + k ∧ (i, c) ∈ S ∧ (i, c + 1) ∈ S

/-- a walk inside a band that changes from the columns `≤ c` to the columns `> c` -/
lemma crossing {S : Finset Cell} {x y c : ℕ} {p q : Cell} (hp : p.2 ≤ c)
    (h : Relation.ReflTransGen (Band S x y) p q) (hq : c < q.2) :
    ∃ i, x ≤ i ∧ i ≤ y ∧ (i, c) ∈ S ∧ (i, c + 1) ∈ S := by
  induction h with
  | refl => omega
  | @tail a b _ hab ih =>
    by_cases ha : c < a.2
    · exact ih ha
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hab
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      have := adj_iff.1 h3
      dsimp only at *
      obtain ⟨rfl, rfl, rfl⟩ : b1 = a1 ∧ a2 = c ∧ b2 = a2 + 1 := by omega
      exact ⟨b1, h4.1, h4.2, h1, h2⟩

/-- Lemma 7.3, second step -/
theorem Thin.near {k H W : ℕ} {S : Finset Cell} (ht : Thin S) (h : Cov k H W S) : Near k H W S := by
  intro c c1 c2 r r1 r2
  obtain ⟨p, hp, dp⟩ := h.cover (r, 1) (by rw [mem_board]; dsimp only; omega)
  obtain ⟨q, hq, dq⟩ := h.cover (r, W) (by rw [mem_board]; dsimp only; omega)
  have bp := mem_board.1 (h.sub hp)
  have bq := mem_board.1 (h.sub hq)
  unfold Gue.dist at dp dq
  dsimp only at dp dq
  have hb := (ht.band (x := min p.1 q.1) (y := max p.1 q.1) (by omega) (h.conn p hp q hq)).1 (by omega)
  obtain ⟨i, i1, i2, i3, i4⟩ := crossing (c := c) (by omega) hb (by omega)
  exact ⟨i, by omega, by omega, i3, i4⟩

/-- rows with a horizontal edge at every cut: `H ≤ (2k+1) h` -/
lemma serve {k H : ℕ} (R : Finset ℕ) (h : ∀ r, 1 ≤ r → r ≤ H → ∃ i ∈ R, r ≤ i + k ∧ i ≤ r + k) :
    H ≤ (2 * k + 1) * R.card := by
  have hs : Icc 1 H ⊆ R.biUnion (fun i => Icc (i - k) (i + k)) := by
    intro r hr
    rw [mem_Icc] at hr
    obtain ⟨i, hi, h1, h2⟩ := h r hr.1 hr.2
    exact mem_biUnion.2 ⟨i, hi, by rw [mem_Icc]; omega⟩
  have h1 := (card_le_card hs).trans (card_biUnion_le_card_mul R _ (2 * k + 1) fun i _ => by
    rw [Nat.card_Icc]; omega)
  rw [Nat.card_Icc, mul_comm] at h1
  omega

/-- Lemma 7.3, third step: `g` columns are taken out one after another -/
theorem near_bound {k H : ℕ} (hH : 2 * k + 2 ≤ H) : ∀ g : ℕ, ∀ S : Finset Cell,
    Cov k H (2 * k + 2 + g) S → Near k H (2 * k + 2 + g) S →
    ((3 * k + 2) * H + 2 * k) / (2 * k + 1) + g * ((H + 2 * k) / (2 * k + 1)) ≤ S.card := by
  intro g
  induction g with
  | zero =>
    intro S h _
    have := lower_bound_long hH h.net
    rw [Nat.zero_mul, Nat.add_zero, Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  | succ g ih =>
    intro S h hn
    obtain ⟨h1, e1⟩ := h.swap
    have h1' : Cov k ((2 * k + 2 + g) + 1) H (S.image Prod.swap) := h1
    obtain ⟨h2, e2⟩ := h1'.fold (r := k + 1) (by omega) (by omega)
    obtain ⟨h3, e3⟩ := h2.swap
    have key := ih _ h3 (by
      intro c c1 c2 r r1 r2
      obtain ⟨i, i1, i2, i3, i4⟩ := hn (c + 1) (by omega) (by omega) r r1 r2
      refine ⟨i, i1, i2, ?_, ?_⟩
      · refine mem_image.2 ⟨(c, i), mem_image.2 ⟨(c + 1, i), mem_image.2 ⟨_, i3, rfl⟩, ?_⟩, rfl⟩
        have : ¬ c + 1 ≤ k + 1 := by omega
        simp only [LB.fold, this, ite_false, Nat.add_sub_cancel]
      · refine mem_image.2 ⟨(c + 1, i), mem_image.2 ⟨(c + 1 + 1, i), mem_image.2 ⟨_, i4, rfl⟩, ?_⟩, rfl⟩
        have : ¬ c + 1 + 1 ≤ k + 1 := by omega
        simp only [LB.fold, this, ite_false, Nat.add_sub_cancel])
    have hserve := serve (k := k) (H := H) ((cut (S.image Prod.swap) (k + 1)).image Prod.snd) (by
      intro r r1 r2
      obtain ⟨i, i1, i2, i3, i4⟩ := hn (k + 1) le_rfl (by omega) r r1 r2
      exact ⟨i, mem_image.2 ⟨(k + 1, i), mem_cut.2 ⟨mem_image.2 ⟨_, i3, rfl⟩, rfl,
        mem_image.2 ⟨_, i4, rfl⟩⟩, rfl⟩, i1, i2⟩)
    have h5 : (H + 2 * k) / (2 * k + 1) ≤ (cut (S.image Prod.swap) (k + 1)).card := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have := hserve.trans (Nat.mul_le_mul_left _ card_image_le)
      omega
    have h6 : S.card ≥ (cut (S.image Prod.swap) (k + 1)).card +
      (Finset.image Prod.swap (Finset.image (LB.fold (k + 1)) (Finset.image Prod.swap S))).card := by
      omega
    calc _ = (((3 * k + 2) * H + 2 * k) / (2 * k + 1) + g * ((H + 2 * k) / (2 * k + 1))) +
          (H + 2 * k) / (2 * k + 1) := by ring
      _ ≤ _ := (Nat.add_le_add key h5).trans (by rw [Nat.add_comm]; exact h6)

/-- **Lemma 7.3.** Thin covers -/
theorem thin_bound {k H W : ℕ} (hH : 2 * k + 2 ≤ H) (hW : 2 * k + 2 ≤ W) {S : Finset Cell}
    (h : Cov k H W S) (ht : Thin S) :
    ((3 * k + 2) * H + 2 * k) / (2 * k + 1) + (W - (2 * k + 2)) * ((H + 2 * k) / (2 * k + 1)) ≤ S.card := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hW
  have := near_bound hH g S h (ht.near h)
  rwa [Nat.add_sub_cancel_left]

theorem thin_bound' {k H W : ℕ} (hH : 2 * k + 2 ≤ H) (hW : 2 * k + 2 ≤ W) {S : Finset Cell}
    (h : Cov k H W S) (ht : Thin S) : (W + k) * H ≤ (2 * k + 1) * S.card := by
  have h1 := thin_bound hH hW h ht
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [Nat.add_sub_cancel_left] at h1
  have a1 : (3 * k + 2) * H ≤ (2 * k + 1) * (((3 * k + 2) * H + 2 * k) / (2 * k + 1)) := by
    have := Nat.lt_mul_div_succ ((3 * k + 2) * H + 2 * k) (show 0 < 2 * k + 1 by omega)
    rw [Nat.mul_succ] at this; omega
  have a2 : H ≤ (2 * k + 1) * ((H + 2 * k) / (2 * k + 1)) := by
    have := Nat.lt_mul_div_succ (H + 2 * k) (show 0 < 2 * k + 1 by omega)
    rw [Nat.mul_succ] at this; omega
  have a3 := Nat.mul_le_mul_left g a2
  have a4 := Nat.mul_le_mul_left (2 * k + 1) h1
  nlinarith

/-- if one row less needs at least `|S| - 1` cells, then `S` is thin -/
lemma thin_of {k H W : ℕ} {S : Finset Cell} (h : Cov k (H + 1) W S)
    (hA : ∀ T, Cov k H W T → S.card ≤ T.card + 1) : Thin S := by
  intro r
  by_cases hr : 1 ≤ r ∧ r ≤ H
  · obtain ⟨h1, h2⟩ := h.fold hr.1 hr.2
    have := hA _ h1
    omega
  · have : cut S r = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨p1, p2, p3⟩ := mem_cut.1 hp
      have := mem_board.1 (h.sub p1)
      have := mem_board.1 (h.sub p3)
      dsimp only at *
      omega
    rw [this]; simp

/-- **Theorem 1.5 (a), the inequality.** Side `W` between `2k+2` and `3k+2`: `(2k+1)|S| ≥ (W+k)H` for every `H ≥ 2k+2`. -/
theorem boundC {k W : ℕ} (h1 : 2 * k + 2 ≤ W) (h2 : W ≤ 3 * k + 2) : ∀ d : ℕ, ∀ S : Finset Cell,
    Cov k (2 * k + 2 + d) W S → (W + k) * (2 * k + 2 + d) ≤ (2 * k + 1) * S.card := by
  intro d
  induction d with
  | zero =>
    intro S h
    obtain ⟨h3, e⟩ := h.swap
    have := lower_bound_long h1 (S := S.image Prod.swap) (by simpa using h3.net)
    rw [e] at this
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h1
    nlinarith [Nat.zero_le (k * g)]
  | succ d ih =>
    intro S h
    by_contra hlt
    push Not at hlt
    refine absurd (thin_bound' (by omega) h1 h (thin_of h fun T hT => ?_)) (not_le.2 hlt)
    have h5 := ih T hT
    by_contra h6
    push Not at h6
    have h7 := Nat.mul_le_mul_left (2 * k + 1) (show T.card + 2 ≤ S.card by omega)
    nlinarith

/-- **Proposition 7.4.** Shorter side `3k+2+j`, `j ≤ k`: at least `2n+2j` cells. -/
theorem boundD {k : ℕ} : ∀ j ≤ k, ∀ d : ℕ, ∀ S : Finset Cell,
    Cov k (3 * k + 2 + j + d) (3 * k + 2 + j) S → 2 * (3 * k + 2 + j + d) + 2 * j ≤ S.card := by
  intro j
  induction j with
  | zero =>
    intro _ d S h
    have := boundC (k := k) (W := 3 * k + 2) (by omega) le_rfl (k + d) S
      (by rwa [show 2 * k + 2 + (k + d) = 3 * k + 2 + 0 + d by ring])
    have e : (3 * k + 2 + k) * (2 * k + 2 + (k + d)) = (2 * k + 1) * (2 * (3 * k + 2 + 0 + d)) := by ring
    rw [e] at this
    have := Nat.le_of_mul_le_mul_left this (by omega)
    omega
  | succ j ihj =>
    intro hj d
    -- a cover with fewer cells is thin, and thin covers are not that small
    have fin : ∀ n, 3 * k + 2 + (j + 1) ≤ n → ∀ S, Cov k n (3 * k + 2 + (j + 1)) S → Thin S →
        2 * n + 2 * (j + 1) ≤ S.card := by
      intro n hn S h ht
      by_cases hn2 : n ≤ 4 * k + 2
      · have h1 := thin_bound (by omega) (by omega) h ht
        have h2 : 2 ≤ (n + 2 * k) / (2 * k + 1) := by
          rw [Nat.le_div_iff_mul_le (by omega)]; omega
        have h3 : n + n / 2 + 1 ≤ ((3 * k + 2) * n + 2 * k) / (2 * k + 1) := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have : 2 * (n / 2) ≤ n := by omega
          nlinarith
        have h4 := Nat.mul_le_mul_left (3 * k + 2 + (j + 1) - (2 * k + 2)) h2
        omega
      · have h1 := thin_bound' (by omega) (by omega) h ht
        by_contra h2
        push Not at h2
        have h3 := Nat.mul_le_mul_left (2 * k + 1) (show S.card + 1 ≤ 2 * n + 2 * (j + 1) by omega)
        have h4 := Nat.mul_le_mul_left (j + 1) (show 4 * k + 3 ≤ n by omega)
        nlinarith
    induction d with
    | zero =>
      intro S h
      by_contra hlt
      push Not at hlt
      refine absurd (fin _ (by omega) S h (thin_of (H := 3 * k + 2 + j) h fun T hT => ?_)) (not_le.2 hlt)
      obtain ⟨h3, e⟩ := hT.swap
      have := ihj (by omega) 1 _ h3
      omega
    | succ d ihd =>
      intro S h
      by_contra hlt
      push Not at hlt
      refine absurd (fin _ (by omega) S h (thin_of (H := 3 * k + 2 + (j + 1) + d) h fun T hT => ?_))
        (not_le.2 hlt)
      have := ihd T hT
      omega

/-- **Theorem 1.5 (c).** The inequality of Conjecture 7.1 for every shorter side `m ≤ 4k+2`. -/
theorem conjecture71 {k m n : ℕ} (h1 : 2 * k + 2 ≤ m) (h2 : m ≤ 4 * k + 2) (h3 : m ≤ n)
    {S : Finset Cell} (h : Cov k n m S) : m * n + k * m ≤ (2 * k + 1) * S.card := by
  by_cases hm : m ≤ 3 * k + 2
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k + 2 ≤ n by omega)
    have := boundC h1 hm d S h
    nlinarith [Nat.mul_le_mul_left k h3]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * k + 2 ≤ m by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    have := Nat.mul_le_mul_left (2 * k + 1) (boundD j (by omega) d S h)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
    nlinarith [Nat.zero_le (i * d), Nat.zero_le (i * j), Nat.zero_le (j * i)]

end LB

#print axioms LB.boundC
#print axioms LB.boundD
#print axioms LB.conjecture71
