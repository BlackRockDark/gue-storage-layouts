import WF.Dec

/-! What the theorem on cuts with a witness (`theoremJ`, not used in the paper) says for covers of an `m x n` floor. -/

namespace WF

/-- the floor: columns `1..m`, rows `1..n` -/
def rect (m n : ℕ) : Finset Cell := (Finset.Icc 1 (m : ℤ)) ×ˢ (Finset.Icc 1 (n : ℤ))

lemma mem_rect {m n : ℕ} {p : Cell} : p ∈ rect m n ↔ (1 ≤ p.1 ∧ p.1 ≤ m) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  simp [rect]

/-- steps inside a set -/
def StepIn (S : Finset Cell) (a b : Cell) : Prop := a ∈ S ∧ b ∈ S ∧ Nb a b

/-- `S` is a connected set of cells of the floor and every cell of the floor is within `k` of `S` -/
structure Cov (k m n : ℕ) (S : Finset Cell) : Prop where
  sub : S ⊆ rect m n
  ne : S.Nonempty
  conn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (StepIn S) p q
  cover : ∀ z ∈ rect m n, ∃ p ∈ S, ds p z ≤ k

/-- a connected set can be grown -/
lemma grown_of_conn {S : Finset Cell} (ne : S.Nonempty) (conn : ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (StepIn S) p q) : Grown S := by
  classical
  obtain ⟨p, hp⟩ := ne
  let Q := S.powerset.filter (fun F => Grown F ∧ p ∈ F)
  have hQ : Q.Nonempty := ⟨{p}, by simp [Q, hp, Grown.single]⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image Q Finset.card hQ
  obtain ⟨h1, h2, h3⟩ : F ⊆ S ∧ Grown F ∧ p ∈ F := by simpa [Q] using hF
  have : ∀ q, Relation.ReflTransGen (StepIn S) p q → q ∈ F := by
    intro q hq
    induction hq with
    | refl => exact h3
    | @tail b c _ hbc ih =>
      by_contra hc
      have := hmax (insert c F) (by
        simp only [Q, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hbc.2.1 h1, .leaf h2 b c ih hc hbc.2.2, Finset.mem_insert_of_mem h3⟩)
      rw [Finset.card_insert_of_notMem hc] at this; omega
  have : F = S := Finset.Subset.antisymm h1 (fun q hq => this q (conn p hp q hq))
  exact this ▸ h2

lemma Cov.grown {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) : Grown S := grown_of_conn h.ne h.conn

/-- the columns crossed at the cut between the rows `r` and `r+1` -/
def cut (S : Finset Cell) (r : ℤ) : Finset ℤ := (S.filter (fun p => p.2 = r ∧ (p.1, r + 1) ∈ S)).image Prod.fst

lemma mem_cut {S : Finset Cell} {r p : ℤ} : p ∈ cut S r ↔ (p, r) ∈ S ∧ (p, r + 1) ∈ S := by
  unfold cut; simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨by rw [← h2]; exact h1, h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨(p, r), ⟨h1, rfl, h2⟩, rfl⟩

/-- the rows `r` and `r+1` are identified -/
def fold (r : ℤ) (p : Cell) : Cell := (p.1, if p.2 ≤ r then p.2 else p.2 - 1)

lemma fold_nb {r : ℤ} {p q : Cell} (h : Nb p q) : fold r p = fold r q ∨ Nb (fold r p) (fold r q) := by
  unfold Nb at *; unfold fold
  by_cases a : p.2 ≤ r <;> by_cases b : q.2 ≤ r <;> simp only [a, b, ite_true, ite_false, Prod.ext_iff] <;> omega

lemma fold_ds {r : ℤ} (p q : Cell) : ds (fold r p) (fold r q) ≤ ds p q := by
  unfold ds fold
  by_cases a : p.2 ≤ r <;> by_cases b : q.2 ≤ r <;> simp only [a, b, ite_true, ite_false] <;> refine add_le_add le_rfl ?_ <;>
    rw [abs_le] <;> rcases abs_cases (p.2 - q.2) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> constructor <;> omega

/-- **Contraction** (Lemma 1 of the earlier part) -/
theorem Cov.fold {k m n : ℕ} {S : Finset Cell} (h : Cov k m (n + 1) S) {r : ℤ} (r1 : 1 ≤ r) (r2 : r ≤ n) :
    Cov k m n (S.image (fold r)) ∧ (S.image (WF.fold r)).card + (cut S r).card ≤ S.card := by
  classical
  constructor
  · refine ⟨?_, h.ne.image _, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      have := mem_rect.1 (h.sub hq); push_cast at this
      rw [mem_rect]; unfold WF.fold; by_cases a : q.2 ≤ r <;> simp only [a, ite_true, ite_false] <;> omega
    · intro p hp q hq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      have := h.conn a ha b hb
      clear hb hq
      induction this with
      | refl => exact .refl
      | @tail x y _ hxy ih =>
        rcases fold_nb (r := r) hxy.2.2 with e | e
        · rw [← e]; exact ih
        · exact ih.tail ⟨Finset.mem_image_of_mem _ hxy.1, Finset.mem_image_of_mem _ hxy.2.1, e⟩
    · intro z hz
      rw [mem_rect] at hz
      by_cases a : z.2 ≤ r
      · obtain ⟨p, hp, hd⟩ := h.cover z (by rw [mem_rect]; push_cast; omega)
        refine ⟨_, Finset.mem_image_of_mem _ hp, le_trans ?_ hd⟩
        have := fold_ds (r := r) p z
        have e : WF.fold r z = z := by unfold WF.fold; simp [a]
        rwa [e] at this
      · obtain ⟨p, hp, hd⟩ := h.cover (z.1, z.2 + 1) (by rw [mem_rect]; push_cast; omega)
        refine ⟨_, Finset.mem_image_of_mem _ hp, le_trans ?_ hd⟩
        have := fold_ds (r := r) p (z.1, z.2 + 1)
        have e : WF.fold r (z.1, z.2 + 1) = z := by
          unfold WF.fold; have : ¬ z.2 + 1 ≤ r := by omega
          simp [this]
        rwa [e] at this
  · let D := S.filter (fun p => p.2 = r ∧ (p.1, r + 1) ∈ S)
    have hD : (cut S r).card ≤ D.card := Finset.card_image_le
    have hsub : S.image (WF.fold r) ⊆ (S \ D).image (WF.fold r) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      by_cases c : q ∈ D
      · obtain ⟨_, c1, c2⟩ := Finset.mem_filter.1 c
        refine Finset.mem_image.2 ⟨(q.1, r + 1), Finset.mem_sdiff.2 ⟨c2, fun e => ?_⟩, ?_⟩
        · have := (Finset.mem_filter.1 e).2.1; simp at this
        · unfold WF.fold; simp [c1]
      · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hq, c⟩)
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h2 : (S \ D).card + D.card = S.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p : Cell => p.2 = r ∧ (p.1, r + 1) ∈ S) S)
    omega

/-- a cut with too few crossings has a witness -/
lemma Cov.wit {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) {r : ℤ} (r1 : 1 ≤ r) (r2 : r ≤ n) (hc : (2 * k + 1) * (cut S r).card < m) :
    ∃ q, Wit k S r q := by
  classical
  have : ∃ c ∈ Finset.Icc 1 (m : ℤ), ∀ p ∈ cut S r, (k : ℤ) < |c - p| := by
    by_contra hh
    push Not at hh
    have hs : Finset.Icc 1 (m : ℤ) ⊆ (cut S r).biUnion (fun p => Finset.Icc (p - k) (p + k)) := by
      intro c hc
      obtain ⟨p, hp, h⟩ := hh c hc
      rw [abs_le] at h
      exact Finset.mem_biUnion.2 ⟨p, hp, by rw [Finset.mem_Icc]; omega⟩
    have h1 := (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul (cut S r) _ (2 * k + 1) fun p _ => by
      rw [Int.card_Icc]; omega)
    rw [Int.card_Icc, mul_comm] at h1
    omega
  obtain ⟨c, hc, hp⟩ := this
  rw [Finset.mem_Icc] at hc
  obtain ⟨q, hq, hd⟩ := h.cover (c, r) (by rw [mem_rect]; exact ⟨hc, r1, r2⟩)
  unfold ds at hd; dsimp only at hd
  refine ⟨q, hq, by have := abs_nonneg (q.1 - c); linarith, ?_⟩
  intro p p1 p2
  have := hp p (mem_cut.2 ⟨p1, p2⟩)
  have := abs_sub_le c q.1 p
  rw [abs_sub_comm c q.1] at this
  linarith

/-! ### cells outside the floor -/

lemma min_sum_small (a : ℕ) : ∀ u : ℕ, u ≤ a → 2 * ∑ w ∈ Finset.range u, min (a : ℤ) w = (u : ℤ) ^ 2 - u := by
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    intro h
    rw [Finset.sum_range_succ, mul_add, ih (by omega), min_eq_right (by exact_mod_cast (by omega : u ≤ a))]; push_cast; ring

lemma min_sum_large (a : ℕ) : ∀ u : ℕ, a ≤ u → 2 * ∑ w ∈ Finset.range u, min (a : ℤ) w = 2 * (a : ℤ) * u - a ^ 2 - a := by
  intro u h
  induction u, h using Nat.le_induction with
  | base => rw [min_sum_small a a le_rfl]; ring
  | succ u h ih => rw [Finset.sum_range_succ, mul_add, ih, min_eq_left (by exact_mod_cast h)]; push_cast; ring

/-- the cells below the floor served by `p`, near a corner -/
lemma cap {k : ℕ} (p : Cell) (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (h : (p.1 - 1) + (p.2 - 1) ≤ k) :
    ∃ T ⊆ ball k p, (∀ z ∈ T, z.2 < 1 ∧ 1 ≤ z.1 ∧ z.1 ≤ k + 1) ∧ ∀ a u v : ℤ, a = p.1 - 1 → u = k + 1 - p.2 → v = k + 1 - p.1 →
      (v ≤ u → 2 * (T.card : ℤ) = 2 * u + (2 * a * u - a ^ 2 - a) + (2 * v * u - v ^ 2 - v)) ∧
      (u ≤ v → 2 * (T.card : ℤ) = 2 * u + (2 * a * u - a ^ 2 - a) + (u ^ 2 - u)) := by
  classical
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p.1 - 1)
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) + 1 - p.2)
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) + 1 - p.1)
  let X : Finset (Σ _ : ℕ, ℤ) := (Finset.range u).sigma (fun w => Finset.Icc (p.1 - min (a : ℤ) w) (p.1 + min (v : ℤ) w))
  let g : (Σ _ : ℕ, ℤ) → Cell := fun z => (z.2, 1 - ((u : ℤ) - z.1))
  have gi : Function.Injective g := by
    rintro ⟨w, x⟩ ⟨w', x'⟩ e
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only [g] at e1 e2
    have : w = w' := by omega
    subst this; subst e1; rfl
  have mX : ∀ z ∈ X, z.1 < u ∧ p.1 - min (a : ℤ) z.1 ≤ z.2 ∧ z.2 ≤ p.1 + min (v : ℤ) z.1 := by
    intro z hz
    obtain ⟨z1, z2⟩ := Finset.mem_sigma.1 hz
    rw [Finset.mem_Icc] at z2; rw [Finset.mem_range] at z1
    exact ⟨z1, z2⟩
  refine ⟨X.image g, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨z1, z2, z3⟩ := mX z hz
    have := min_le_right (a : ℤ) z.1
    have := min_le_right (v : ℤ) z.1
    rw [mem_ball]; unfold ds; simp only [g]
    have b1 : |p.1 - z.2| ≤ z.1 := by rw [abs_le]; constructor <;> linarith
    have b2 : |p.2 - (1 - ((u : ℤ) - z.1))| = p.2 - (1 - ((u : ℤ) - z.1)) := abs_of_nonneg (by omega)
    rw [b2]; omega
  · intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨z1, z2, z3⟩ := mX z hz
    have := min_le_left (a : ℤ) z.1
    have := min_le_left (v : ℤ) z.1
    simp only [g]; omega
  · intro a' u' v' ea eu ev
    rw [hu] at eu; rw [ha] at ea; rw [hv] at ev
    subst ea; subst eu; subst ev
    rw [Finset.card_image_of_injective _ gi, Finset.card_sigma]
    have e : ((∑ w ∈ Finset.range u, (Finset.Icc (p.1 - min (a : ℤ) w) (p.1 + min (v : ℤ) w)).card : ℕ) : ℤ) =
        u + ∑ w ∈ Finset.range u, min (a : ℤ) w + ∑ w ∈ Finset.range u, min (v : ℤ) w := by
      have : (u : ℤ) = ∑ w ∈ Finset.range u, (1 : ℤ) := by simp
      rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      push_cast
      apply Finset.sum_congr rfl
      intro w _
      rw [Int.card_Icc, Int.toNat_of_nonneg]
      · ring
      · have : 0 ≤ min (a : ℤ) w := le_min (by positivity) (by positivity)
        have : 0 ≤ min (v : ℤ) w := le_min (by positivity) (by positivity)
        linarith
    have m1 := min_sum_large a u (by omega)
    rw [e]
    constructor
    · intro c
      have m2 := min_sum_large v u (by exact_mod_cast c)
      linarith
    · intro c
      have m2 := min_sum_small v u (by exact_mod_cast c)
      linarith

lemma nbhMap {k : ℕ} {S : Finset Cell} {p : Cell} (hp : p ∈ S) (f : Cell → Cell) (hf : ∀ a b, ds (f a) (f b) = ds a b) (inv : ∀ a, f (f a) = a)
    {T : Finset Cell} (hT : T ⊆ ball k (f p)) : T.image f ⊆ nbh k S := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
  have := mem_ball.1 (hT ht)
  exact mem_nbh.2 ⟨p, hp, by rw [← hf, inv]; exact this⟩

/-- the outside cells near one corner, seen through an isometry `f` that brings the corner to `(1,1)` -/
lemma corner {k : ℕ} {S : Finset Cell} {p : Cell} (hp : p ∈ S) (f : Cell → Cell) (hf : ∀ a b, ds (f a) (f b) = ds a b) (inv : ∀ a, f (f a) = a)
    (h1 : 1 ≤ (f p).1) (h2 : 1 ≤ (f p).2) (h : ds (f p) (1, 1) ≤ k) :
    ∃ T ⊆ nbh k S, (∀ z ∈ T, ((f z).2 < 1 ∧ 1 ≤ (f z).1 ∧ (f z).1 ≤ k + 1) ∨ ((f z).1 < 1 ∧ 1 ≤ (f z).2 ∧ (f z).2 ≤ k + 1)) ∧
      (k : ℤ) ^ 2 ≤ 2 * T.card := by
  classical
  have h' : ((f p).1 - 1) + ((f p).2 - 1) ≤ k := by
    unfold ds at h; dsimp only at h
    rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h
  obtain ⟨T1, a1, a2, a3⟩ := cap (f p) h1 h2 h'
  obtain ⟨T2, b1, b2, b3⟩ := cap (k := k) (f p).swap h2 h1 (by simp only [Prod.fst_swap, Prod.snd_swap]; linarith)
  have si : Function.Injective (Prod.swap : Cell → Cell) := Prod.swap_injective
  have fi : Function.Injective f := fun a b e => by rw [← inv a, e, inv]
  refine ⟨T1.image f ∪ (T2.image Prod.swap).image f, Finset.union_subset (nbhMap hp f hf inv a1) (nbhMap hp f hf inv ?_), ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    have := mem_ball.1 (b1 ht)
    rw [mem_ball]; unfold ds at *; simp only [Prod.fst_swap, Prod.snd_swap] at *; linarith
  · intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      rw [inv]; exact Or.inl (a2 t ht)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
      rw [inv]; exact Or.inr (b2 t' ht')
  · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fi, Finset.card_image_of_injective _ fi, Finset.card_image_of_injective _ si]
    · push_cast
      simp only [Prod.fst_swap, Prod.snd_swap] at b3
      have A := a3 _ _ _ rfl rfl rfl
      have B := b3 _ _ _ rfl rfl rfl
      generalize (f p).1 = x at *
      generalize (f p).2 = y at *
      have pos := mul_nonneg (by linarith : 0 ≤ (k : ℤ) - (x - 1 + (y - 1))) (by linarith : 0 ≤ (k : ℤ) + (x - 1 + (y - 1)))
      rcases le_total x y with c | c
      · have A' := A.2 (by linarith); have B' := B.1 (by linarith)
        nlinarith
      · have A' := A.1 (by linarith); have B' := B.2 (by linarith)
        nlinarith
    · rw [Finset.disjoint_left]; intro z hz hz'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨t', ht', e⟩ := Finset.mem_image.1 hz'
      obtain ⟨t'', ht'', rfl⟩ := Finset.mem_image.1 ht'
      have := fi e; subst this
      have := a2 _ ht; have := b2 _ ht''
      simp only [Prod.fst_swap, Prod.snd_swap] at *; omega

/-- **Outside cells**: `K|S| - mn ≥ ex S` on every floor with both sides at least `2k+2`. -/
theorem Cov.gain {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) (hm : 2 * k + 2 ≤ m) (hn : 2 * k + 2 ≤ n) :
    (m : ℤ) * n + ex k S ≤ (2 * k + 1) * S.card := by
  classical
  let f1 : Cell → Cell := fun p => p
  let f2 : Cell → Cell := fun p => (m + 1 - p.1, p.2)
  let f3 : Cell → Cell := fun p => (p.1, n + 1 - p.2)
  let f4 : Cell → Cell := fun p => (m + 1 - p.1, n + 1 - p.2)
  have r1 : ∀ c x y : ℤ, |c - x - (c - y)| = |x - y| := by intro c x y; rw [abs_sub_comm x y]; congr 1; ring
  have get : ∀ f : Cell → Cell, (∀ a b, ds (f a) (f b) = ds a b) → (∀ a, f (f a) = a) → (∀ z ∈ rect m n, f z ∈ rect m n) →
      ∃ T ⊆ nbh k S, (∀ z ∈ T, ((f z).2 < 1 ∧ 1 ≤ (f z).1 ∧ (f z).1 ≤ k + 1) ∨ ((f z).1 < 1 ∧ 1 ≤ (f z).2 ∧ (f z).2 ≤ k + 1)) ∧
        (k : ℤ) ^ 2 ≤ 2 * T.card := by
    intro f hf inv hr
    obtain ⟨p, hp, hd⟩ := h.cover (f (1, 1)) (hr _ (by rw [mem_rect]; dsimp only; omega))
    have := mem_rect.1 (hr p (h.sub hp))
    exact corner hp f hf inv this.1.1 this.2.1 (by rw [← hf, inv]; exact hd)
  obtain ⟨T1, a1, b1, c1⟩ := get f1 (fun _ _ => rfl) (fun _ => rfl) (fun _ h => h)
  obtain ⟨T2, a2, b2, c2⟩ := get f2 (by intro a b; simp only [ds, f2, r1]) (by intro a; simp [f2]) (by intro z; simp only [mem_rect, f2]; omega)
  obtain ⟨T3, a3, b3, c3⟩ := get f3 (by intro a b; simp only [ds, f3, r1]) (by intro a; simp [f3]) (by intro z; simp only [mem_rect, f3]; omega)
  obtain ⟨T4, a4, b4, c4⟩ := get f4 (by intro a b; simp only [ds, f4, r1]) (by intro a; simp [f4]) (by intro z; simp only [mem_rect, f4]; omega)
  simp only [f1, f2, f3, f4] at b1 b2 b3 b4
  have hm' : 2 * (k : ℤ) + 2 ≤ m := by exact_mod_cast hm
  have hn' : 2 * (k : ℤ) + 2 ≤ n := by exact_mod_cast hn
  have d0 : ∀ T ∈ ({T1, T2, T3, T4} : Set (Finset Cell)), Disjoint T (rect m n) := by
    intro T hT
    rw [Finset.disjoint_left]; intro z hz hz'
    rw [mem_rect] at hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with e | e | e | e <;> subst e
    · have := b1 z hz; omega
    · have := b2 z hz; omega
    · have := b3 z hz; omega
    · have := b4 z hz; omega
  have d12 : Disjoint T1 T2 := by rw [Finset.disjoint_left]; intro z x y; have := b1 z x; have := b2 z y; omega
  have d123 : Disjoint (T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]; intro z x y; have := b3 z y
    rcases Finset.mem_union.1 x with x | x
    · have := b1 z x; omega
    · have := b2 z x; omega
  have d1234 : Disjoint (T1 ∪ T2 ∪ T3) T4 := by
    rw [Finset.disjoint_left]; intro z x y; have := b4 z y
    rcases Finset.mem_union.1 x with x | x
    · rcases Finset.mem_union.1 x with x | x
      · have := b1 z x; omega
      · have := b2 z x; omega
    · have := b3 z x; omega
  have dr : Disjoint (T1 ∪ T2 ∪ T3 ∪ T4) (rect m n) := by
    simp only [Finset.disjoint_union_left]
    exact ⟨⟨⟨d0 T1 (by simp), d0 T2 (by simp)⟩, d0 T3 (by simp)⟩, d0 T4 (by simp)⟩
  have hsub : T1 ∪ T2 ∪ T3 ∪ T4 ∪ rect m n ⊆ nbh k S := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset a1 a2) a3) a4) ?_
    intro z hz; exact mem_nbh.2 (h.cover z hz)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dr, Finset.card_union_of_disjoint d1234, Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12] at hc
  have hr : (rect m n).card = m * n := by unfold rect; rw [Finset.card_product, Int.card_Icc, Int.card_Icc]; simp
  rw [hr] at hc
  have hc' : (T1.card : ℤ) + T2.card + T3.card + T4.card + m * n ≤ (nbh k S).card := by exact_mod_cast hc
  unfold ex; linarith

/-! ### the consequences -/

/-- if no cut has enough crossings, the gain is at least of order `n` -/
theorem Cov.all_gaps {k m n : ℕ} (hk : 1 ≤ k) {S : Finset Cell} (h : Cov k m n S) (hm : 2 * k + 2 ≤ m) (hn : 2 * k + 2 ≤ n)
    (hg : ∀ r : ℤ, 1 ≤ r → r < n → (2 * k + 1) * (cut S r).card < m) :
    (k : ℤ) * (k + 1) * (n - (2 * k + 2)) ≤ (10 * k + 4) * ((2 * k + 1) * S.card - m * n) := by
  have h1 := theoremJ hk h.grown (Finset.Ico 1 (n : ℤ)) (by
    intro r hr; rw [Finset.mem_Ico] at hr
    exact h.wit hr.1 hr.2.le (hg r hr.1 hr.2))
  rw [Int.card_Ico, Int.toNat_of_nonneg (by omega)] at h1
  have h2 := h.gain hm hn
  have h3 := mul_le_mul_of_nonneg_left (by linarith : ex k S ≤ (2 * k + 1) * S.card - m * n) (by positivity : (0 : ℤ) ≤ 10 * k + 4)
  have e : (n : ℤ) - 1 - (2 * k + 1) = n - (2 * k + 2) := by ring
  rw [e] at h1; linarith

/-- the bound of Conjecture 7.1 for the floor `m x n`, `m ≤ n` -/
def Bound (k m n : ℕ) : Prop := ∀ S, Cov k m n S → m * n + k * m ≤ (2 * k + 1) * S.card

/-- **Linear cutoff**: if the bound holds for the lengths `n` from `m` up to about `11 m`, it holds for all lengths. -/
theorem cutoff {k m : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m)
    (H : ∀ n, m ≤ n → (k + 1) * n < (k + 1) * (2 * k + 2) + (10 * k + 4) * m → Bound k m n) : ∀ n, m ≤ n → Bound k m n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn S hS
    by_cases c : (k + 1) * (n + 1) < (k + 1) * (2 * k + 2) + (10 * k + 4) * m
    · exact H _ hn c S hS
    by_cases e : m = n + 1
    · exfalso; apply c; rw [← e]
      have : (k + 1) * m ≤ (10 * k + 4) * m := Nat.mul_le_mul_right _ (by omega)
      have : 0 < (k + 1) * (2 * k + 2) := by positivity
      omega
    by_contra hf
    push Not at hf
    have := hS.all_gaps hk hm (by omega) (by
      intro r r1 r2
      push_cast at r2
      obtain ⟨F1, F2⟩ := hS.fold (r := r) r1 (by omega)
      have b := ih (by omega) _ F1
      have b' := Nat.mul_le_mul_left (2 * k + 1) F2
      rw [mul_add] at b' hf
      omega)
    have f' : (2 * k + 1 : ℤ) * S.card - m * (n + 1 : ℕ) < k * m := by
      have : ((2 * k + 1) * S.card : ℤ) < m * (n + 1 : ℕ) + k * m := by exact_mod_cast hf
      linarith
    have k0 : (0 : ℤ) < k := by exact_mod_cast hk
    have g := lt_of_le_of_lt this (mul_lt_mul_of_pos_left f' (by positivity : (0 : ℤ) < 10 * k + 4))
    have g' : (k : ℤ) * ((k + 1) * ((n + 1 : ℕ) - (2 * k + 2))) < k * ((10 * k + 4) * m) := by linarith
    have g2 := lt_of_mul_lt_mul_left g' k0.le
    have : ((k + 1) * (n + 1) : ℤ) < (k + 1) * (2 * k + 2) + (10 * k + 4) * m := by push_cast at g2; linarith
    exact c (by exact_mod_cast this)

/-- the same with a round number -/
theorem cutoff11 {k m : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m) (H : ∀ n, m ≤ n → n < 11 * m → Bound k m n) : ∀ n, m ≤ n → Bound k m n := by
  refine cutoff hk hm fun n h1 h2 => H n h1 ?_
  by_contra c
  push Not at c
  have a := Nat.mul_le_mul_left (k + 1) c
  have b := Nat.mul_le_mul_left (k + 1) hm
  have : (10 * k + 4) * m + (k + 1) * m ≤ (k + 1) * (11 * m) := by
    have : (k + 1) * (11 * m) = (10 * k + 4) * m + (k + 1) * m + 6 * m := by ring
    omega
  omega

/-- **Long floors** whose width is not a multiple of `K = 2k+1`: with `m + δ` the next multiple, the gain grows with the length. -/
theorem long {k m δ q : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m) (hq : m + δ = (2 * k + 1) * q) (hδ : δ ≤ 2 * k) {c : ℕ}
    (c1 : c ≤ k * (k + 1)) (c2 : c ≤ (10 * k + 4) * δ) : ∀ n, 2 * k + 2 ≤ n → ∀ S, Cov k m n S →
    (c : ℤ) * (n - (2 * k + 2)) ≤ (10 * k + 4) * ((2 * k + 1) * S.card - m * n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro S hS
    have h1 := hS.gain hm le_rfl
    have h2 := hS.grown.ex_nonneg (k := k)
    have := mul_nonneg (by positivity : (0 : ℤ) ≤ 10 * k + 4) (by linarith : (0 : ℤ) ≤ (2 * k + 1) * S.card - m * (2 * k + 2 : ℕ))
    have e : ((2 * k + 2 : ℕ) : ℤ) - (2 * k + 2) = 0 := by push_cast; ring
    rw [e, mul_zero]; exact this
  | succ n hn ih =>
    intro S hS
    by_cases g : ∀ r : ℤ, 1 ≤ r → r < (n + 1 : ℕ) → (2 * k + 1) * (cut S r).card < m
    · have h1 := hS.all_gaps hk hm (by omega) g
      refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c1) ?_) h1
      push_cast; have : (2 * k + 2 : ℤ) ≤ n := by exact_mod_cast hn
      linarith
    · push Not at g
      obtain ⟨r, r1, r2, r3⟩ := g
      push_cast at r2
      obtain ⟨F1, F2⟩ := hS.fold (r := r) r1 (by omega)
      have h1 := ih _ F1
      have h3 : q ≤ (cut S r).card := by
        by_contra e
        push Not at e
        have := Nat.mul_le_mul_left (2 * k + 1) (Nat.succ_le_of_lt e)
        rw [← hq, Nat.mul_succ] at this
        omega
      have h4 : (2 * k + 1) * (S.image (fold r)).card + (m + δ) ≤ (2 * k + 1) * S.card := by
        rw [hq, ← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
      have h5 : ((2 * k + 1) * (S.image (fold r)).card + (m + δ) : ℤ) ≤ (2 * k + 1) * S.card := by exact_mod_cast h4
      have h6 : (c : ℤ) ≤ (10 * k + 4) * δ := by exact_mod_cast c2
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℤ) ≤ 10 * k + 4)
      push_cast
      linarith

/-- so the bound of Conjecture 7.1 holds for all long floors of such a width -/
theorem long_bound {k m δ q : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m) (hq : m + δ = (2 * k + 1) * q) (hδ : δ ≤ 2 * k) {c : ℕ}
    (c1 : c ≤ k * (k + 1)) (c2 : c ≤ (10 * k + 4) * δ) {n : ℕ} (hn : 2 * k + 2 ≤ n)
    (hl : (10 * k + 4) * (k * m) + c * (2 * k + 2) ≤ c * n) : Bound k m n := by
  intro S hS
  have h1 := long hk hm hq hδ c1 c2 n hn S hS
  have h2 : ((10 * k + 4) * (k * m) + c * (2 * k + 2) : ℤ) ≤ c * n := by exact_mod_cast hl
  have h3 : (10 * k + 4 : ℤ) * (k * m) ≤ (10 * k + 4) * ((2 * k + 1) * S.card - m * n) := by linarith
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  have : (m * n + k * m : ℤ) ≤ (2 * k + 1) * S.card := by linarith
  exact_mod_cast this

end WF
