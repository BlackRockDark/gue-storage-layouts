import Mathlib

/-! Trees of cells grown leaf by leaf, their excess, and the repetition lemma. -/

namespace WF

abbrev Cell := ℤ × ℤ

/-- l1-distance -/
def ds (p q : Cell) : ℤ := |p.1 - q.1| + |p.2 - q.2|

/-- neighbours -/
def Nb (p q : Cell) : Prop := (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨ (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))

/-- the ball of radius `k` -/
def ball (k : ℕ) (p : Cell) : Finset Cell :=
  ((Finset.Icc (p.1 - k) (p.1 + k)) ×ˢ (Finset.Icc (p.2 - k) (p.2 + k))).filter (fun q => ds p q ≤ k)

lemma mem_ball {k : ℕ} {p q : Cell} : q ∈ ball k p ↔ ds p q ≤ k := by
  unfold ball
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  unfold ds at h
  have h1 := abs_nonneg (p.1 - q.1); have h2 := abs_nonneg (p.2 - q.2)
  have h3 : |p.1 - q.1| ≤ k := by linarith
  have h4 : |p.2 - q.2| ≤ k := by linarith
  rw [abs_le] at h3 h4
  constructor <;> constructor <;> linarith

/-- cells within distance `k` of `F` -/
def nbh (k : ℕ) (F : Finset Cell) : Finset Cell := F.biUnion (ball k)

lemma mem_nbh {k : ℕ} {F : Finset Cell} {z : Cell} : z ∈ nbh k F ↔ ∃ p ∈ F, ds p z ≤ k := by
  simp [nbh, mem_ball]

/-- a tree grown by adding one new neighbouring cell at a time -/
inductive Grown : Finset Cell → Prop
  | single (p : Cell) : Grown {p}
  | leaf {F : Finset Cell} (hF : Grown F) (u v : Cell) (hu : u ∈ F) (hv : v ∉ F) (h : Nb u v) : Grown (insert v F)

lemma Grown.nonempty {F : Finset Cell} (h : Grown F) : F.Nonempty := by
  cases h <;> simp

/-- the excess `K|F| + 2k² - |N_k(F)|` -/
def ex (k : ℕ) (F : Finset Cell) : ℤ := (2 * k + 1) * F.card + 2 * k ^ 2 - (nbh k F).card

/-- a function on cells that changes by one between neighbours: `x+y` or `y-x` -/
def fd (s : Bool) (p : Cell) : ℤ := if s then p.2 + p.1 else p.2 - p.1

/-- `lo`, `hi` are the least and the largest value of `h` on `F` -/
structure Rng (h : Cell → ℤ) (F : Finset Cell) (lo hi : ℤ) : Prop where
  lo_mem : ∃ p ∈ F, h p = lo
  hi_mem : ∃ p ∈ F, h p = hi
  ge : ∀ p ∈ F, lo ≤ h p
  le : ∀ p ∈ F, h p ≤ hi

/-- `d` is the deficit of `F` for the function `fd s` -/
def Dfc (s : Bool) (F : Finset Cell) (d : ℤ) : Prop := ∃ lo hi, Rng (fd s) F lo hi ∧ d = (F.card : ℤ) - 1 - (hi - lo)

lemma nb_fd {s : Bool} {u v : Cell} (h : Nb u v) : fd s v = fd s u + 1 ∨ fd s v = fd s u - 1 := by
  unfold Nb at h; unfold fd; cases s <;> simp <;> omega

lemma Rng.unique {h : Cell → ℤ} {F : Finset Cell} {a b a' b' : ℤ} (H : Rng h F a b) (H' : Rng h F a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨p, hp, e1⟩ := H.lo_mem; obtain ⟨q, hq, e2⟩ := H.hi_mem
  obtain ⟨p', hp', e3⟩ := H'.lo_mem; obtain ⟨q', hq', e4⟩ := H'.hi_mem
  have := H.ge _ hp'; have := H.le _ hq'; have := H'.ge _ hp; have := H'.le _ hq
  constructor <;> linarith

/-- every value between two values is taken -/
lemma Grown.ivt {s : Bool} {F : Finset Cell} (hF : Grown F) : ∀ p ∈ F, ∀ q ∈ F, ∀ c, fd s p ≤ c → c ≤ fd s q → ∃ r ∈ F, fd s r = c := by
  induction hF with
  | single p => intro a ha b hb c h1 h2; simp at ha hb; subst ha; subst hb; exact ⟨_, by simp, le_antisymm h1 h2⟩
  | @leaf F hF u v hu hv h ih =>
    intro p hp q hq c h1 h2
    by_cases hc : c = fd s v
    · exact ⟨v, by simp, hc.symm⟩
    have key : ∀ p' ∈ insert v F, fd s p' ≤ c → ∃ a ∈ F, fd s a ≤ c := by
      intro p' hp' hle
      rcases Finset.mem_insert.1 hp' with e | e
      · subst e; refine ⟨u, hu, ?_⟩; rcases nb_fd (s := s) h with h' | h' <;> omega
      · exact ⟨p', e, hle⟩
    have key2 : ∀ p' ∈ insert v F, c ≤ fd s p' → ∃ a ∈ F, c ≤ fd s a := by
      intro p' hp' hle
      rcases Finset.mem_insert.1 hp' with e | e
      · subst e; refine ⟨u, hu, ?_⟩; rcases nb_fd (s := s) h with h' | h' <;> omega
      · exact ⟨p', e, hle⟩
    obtain ⟨a, ha, ha'⟩ := key p hp h1
    obtain ⟨b, hb, hb'⟩ := key2 q hq h2
    obtain ⟨r, hr, hr'⟩ := ih a ha b hb c ha' hb'
    exact ⟨r, Finset.mem_insert_of_mem hr, hr'⟩

/-- one growth step: either the value of the new cell is new and the deficit stays, or it is a repetition and the deficit grows by one -/
lemma dfc_step {s : Bool} {F : Finset Cell} (hF : Grown F) {u v : Cell} (hu : u ∈ F) (hv : v ∉ F) (h : Nb u v) {d : ℤ}
    (hd : Dfc s F d) : (Dfc s (insert v F) d ∧ ∀ w ∈ F, fd s w ≠ fd s v) ∨ (Dfc s (insert v F) (d + 1) ∧ ∃ w ∈ F, fd s w = fd s v) := by
  obtain ⟨lo, hi, R, e⟩ := hd
  have hcard : ((insert v F).card : ℤ) = F.card + 1 := by rw [Finset.card_insert_of_notMem hv]; push_cast; ring
  have g1 := R.ge u hu; have g2 := R.le u hu
  obtain ⟨pl, hpl, el⟩ := R.lo_mem; obtain ⟨ph, hph, eh⟩ := R.hi_mem
  by_cases hrep : ∃ w ∈ F, fd s w = fd s v
  · right; refine ⟨⟨lo, hi, ⟨⟨pl, by simp [hpl], el⟩, ⟨ph, by simp [hph], eh⟩, ?_, ?_⟩, by rw [hcard, e]; ring⟩, hrep⟩
    · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
      · obtain ⟨w, hw, ew⟩ := hrep; subst e'; rw [← ew]; exact R.ge w hw
      · exact R.ge p e'
    · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
      · obtain ⟨w, hw, ew⟩ := hrep; subst e'; rw [← ew]; exact R.le w hw
      · exact R.le p e'
  · left; push Not at hrep; refine ⟨?_, hrep⟩
    have hout : fd s v < lo ∨ hi < fd s v := by
      by_contra hc; push Not at hc
      obtain ⟨r, hr, hr'⟩ := hF.ivt (s := s) pl hpl ph hph (fd s v) (by omega) (by omega)
      exact hrep r hr hr'
    rcases nb_fd (s := s) h with h' | h'
    · have : fd s v = hi + 1 := by omega
      refine ⟨lo, hi + 1, ⟨⟨pl, by simp [hpl], el⟩, ⟨v, by simp, this⟩, ?_, ?_⟩, by rw [hcard, e]; ring⟩
      · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
        · subst e'; omega
        · exact R.ge p e'
      · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
        · subst e'; omega
        · have := R.le p e'; omega
    · have : fd s v = lo - 1 := by omega
      refine ⟨lo - 1, hi, ⟨⟨v, by simp, this⟩, ⟨ph, by simp [hph], eh⟩, ?_, ?_⟩, by rw [hcard, e]; ring⟩
      · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
        · subst e'; omega
        · have := R.ge p e'; omega
      · intro p hp; rcases Finset.mem_insert.1 hp with e' | e'
        · subst e'; omega
        · exact R.le p e'

lemma dfc_single (s : Bool) (p : Cell) : Dfc s {p} 0 :=
  ⟨fd s p, fd s p, ⟨⟨p, by simp, rfl⟩, ⟨p, by simp, rfl⟩, by simp, by simp⟩, by simp⟩

lemma Grown.dfc {s : Bool} {F : Finset Cell} (hF : Grown F) : ∃ d, 0 ≤ d ∧ Dfc s F d := by
  induction hF with
  | single p => exact ⟨0, le_refl _, dfc_single s p⟩
  | leaf hF u v hu hv h ih =>
    obtain ⟨d, h0, hd⟩ := ih
    rcases dfc_step hF hu hv h hd with h' | h'
    · exact ⟨d, h0, h'.1⟩
    · exact ⟨d + 1, by omega, h'.1⟩

lemma Dfc.unique {s : Bool} {F : Finset Cell} {d d' : ℤ} (h : Dfc s F d) (h' : Dfc s F d') : d = d' := by
  obtain ⟨a, b, R, e⟩ := h; obtain ⟨a', b', R', e'⟩ := h'
  obtain ⟨h1, h2⟩ := R.unique R'; rw [e, e', h1, h2]

/-- two cells differ in the other diagonal function by at most twice the deficit plus their difference -/
lemma spread {s : Bool} {F : Finset Cell} (hF : Grown F) : ∀ d, Dfc s F d → ∀ a ∈ F, ∀ b ∈ F,
    |fd (!s) a - fd (!s) b| ≤ 2 * d + |fd s a - fd s b| := by
  induction hF with
  | single p =>
    intro d hd a ha b hb
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb, hd.unique (dfc_single s p)]; simp
  | @leaf F hF u v hu hv h ih =>
    intro d hd a ha b hb
    obtain ⟨d0, _, hd0⟩ := hF.dfc (s := s)
    have IH := ih d0 hd0
    -- the new cell against an old one
    have new : ∀ b ∈ F, |fd (!s) v - fd (!s) b| ≤ 2 * d + |fd s v - fd s b| := by
      intro b hb
      have i1 := IH u hu b hb
      have n1 := nb_fd (s := s) h; have n2 := nb_fd (s := !s) h
      rcases dfc_step hF hu hv h hd0 with ⟨h', hne⟩ | ⟨h', -⟩
      · have e := hd.unique h'; subst e
        have hb' := hne b hb
        -- f(v) is a new value, so it is not between f(u) and f(b)
        have nb : ¬ (fd s b ≤ fd s v ∧ fd s v ≤ fd s u) ∧ ¬ (fd s u ≤ fd s v ∧ fd s v ≤ fd s b) := by
          constructor
          · rintro ⟨c1, c2⟩; obtain ⟨r, hr, hr'⟩ := hF.ivt (s := s) b hb u hu _ c1 c2; exact hne r hr hr'
          · rintro ⟨c1, c2⟩; obtain ⟨r, hr, hr'⟩ := hF.ivt (s := s) u hu b hb _ c1 c2; exact hne r hr hr'
        rcases abs_cases (fd (!s) u - fd (!s) b) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
        rcases abs_cases (fd (!s) v - fd (!s) b) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases (fd s u - fd s b) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (fd s v - fd s b) with ⟨a4, _⟩ | ⟨a4, _⟩ <;>
        rw [a1, a3] at i1 <;> rw [a2, a4] <;> omega
      · have e := hd.unique h'; subst e
        rcases abs_cases (fd (!s) u - fd (!s) b) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
        rcases abs_cases (fd (!s) v - fd (!s) b) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases (fd s u - fd s b) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        rcases abs_cases (fd s v - fd s b) with ⟨a4, _⟩ | ⟨a4, _⟩ <;>
        rw [a1, a3] at i1 <;> rw [a2, a4] <;> omega
    have mono : d0 ≤ d := by
      rcases dfc_step hF hu hv h hd0 with ⟨h', _⟩ | ⟨h', _⟩ <;> have e := hd.unique h' <;> omega
    rcases Finset.mem_insert.1 ha with ea | ea <;> rcases Finset.mem_insert.1 hb with eb | eb
    · obtain ⟨d', p, q⟩ := (Grown.leaf hF u v hu hv h).dfc (s := s)
      rw [ea, eb, hd.unique q]; simpa using p
    · rw [ea]; exact new b eb
    · rw [eb, abs_sub_comm, abs_sub_comm (fd s a)]; exact new a ea
    · have := IH a ea b eb; omega

/-! ### The repetition lemma -/

lemma fd_le_ds (s : Bool) (p q : Cell) : |fd s p - fd s q| ≤ ds p q := by
  unfold fd ds
  have h1 := abs_add_le (p.2 - q.2) (p.1 - q.1)
  have h2 := abs_sub (p.2 - q.2) (p.1 - q.1)
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    calc |p.2 - p.1 - (q.2 - q.1)| = |(p.2 - q.2) - (p.1 - q.1)| := by congr 1; ring
      _ ≤ _ := by linarith
  · simp only [ite_true]
    calc |p.2 + p.1 - (q.2 + q.1)| = |(p.2 - q.2) + (p.1 - q.1)| := by congr 1; ring
      _ ≤ _ := by linarith

lemma ds_le_of {p q : Cell} {c : ℤ} (s : Bool) (h1 : |fd s p - fd s q| ≤ c) (h2 : |fd (!s) p - fd (!s) q| ≤ c) : ds p q ≤ c := by
  unfold fd at h1 h2; unfold ds
  cases s <;> simp at h1 h2 <;> rw [abs_le] at h1 h2 <;>
  rcases abs_cases (p.1 - q.1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (p.2 - q.2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega

/-- the `i`-th cell on the side of the ball of `v` in direction `t = ±1` of `fd s` -/
def sideCell (k : ℕ) (s : Bool) (t : Bool) (v : Cell) (i : ℤ) : Cell :=
  match s, t with
  | true, true => (v.1 + k - i, v.2 + i)
  | true, false => (v.1 - i, v.2 + i - k)
  | false, true => (v.1 + i - k, v.2 + i)
  | false, false => (v.1 + i, v.2 + i - k)

def sg (t : Bool) : ℤ := if t then 1 else -1

lemma side_fd (k : ℕ) (s t : Bool) (v : Cell) (i : ℤ) :
    fd s (sideCell k s t v i) = fd s v + sg t * k ∧ fd (!s) (sideCell k s t v i) = fd (!s) v + (2 * i - k) := by
  cases s <;> cases t <;> simp [sideCell, fd, sg] <;> constructor <;> ring

lemma side_inj (k : ℕ) (s t : Bool) (v : Cell) : Function.Injective (sideCell k s t v) := by
  intro i j h
  have h1 := (side_fd k s t v i).2; have h2 := (side_fd k s t v j).2
  rw [h] at h1; omega

/-- a repetition `w` of the value of `v`: many cells of the side are already covered by `w` -/
lemma side_count {k : ℕ} {s t : Bool} {v w : Cell} {d : ℤ} (hw : fd s w = fd s v) (h : |fd (!s) v - fd (!s) w| ≤ 2 * d) :
    ∃ J : Finset Cell, (∀ z ∈ J, ds v z ≤ k ∧ ds w z ≤ k ∧ fd s z = fd s v + sg t * k) ∧ (k : ℤ) + 1 - d ≤ J.card := by
  have hpar : ∃ c, fd (!s) v - fd (!s) w = 2 * c := by
    unfold fd at hw ⊢; cases s <;> simp at hw ⊢
    · exact ⟨v.2 - w.2, by linarith⟩
    · exact ⟨v.2 - w.2, by linarith⟩
  obtain ⟨c, hc⟩ := hpar
  rw [hc, abs_le] at h
  refine ⟨(Finset.Icc (max 0 (-c)) (min (k : ℤ) (k - c))).image (sideCell k s t v), ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hi
    obtain ⟨e1, e2⟩ := side_fd k s t v i
    have hs : |sg t * (k : ℤ)| ≤ k := by cases t <;> simp [sg]
    refine ⟨ds_le_of s ?_ ?_, ds_le_of s ?_ ?_, e1⟩
    · rw [e1]; simpa [abs_neg, sub_eq_add_neg, abs_sub_comm] using hs
    · rw [e2, abs_le]; constructor <;> omega
    · rw [e1, hw]; simpa [abs_neg, sub_eq_add_neg, abs_sub_comm] using hs
    · rw [e2, abs_le]; constructor <;> omega
  · rw [Finset.card_image_of_injective _ (side_inj k s t v), Int.card_Icc]
    have : (k : ℤ) + 1 - d ≤ min (k : ℤ) (k - c) + 1 - max 0 (-c) := by
      rcases le_total 0 (-c) with a | a <;> rcases le_total (k : ℤ) (k - c) with b | b <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, a, b] <;> omega
    calc _ ≤ _ := this
      _ ≤ _ := Int.self_le_toNat _

/-- a new cell brings at most `2k+1` new cells -/
lemma new_cells {k : ℕ} {u v : Cell} (h : Nb u v) : ((ball k v) \ (ball k u)).card ≤ 2 * k + 1 := by
  have key : ∀ g : Cell → ℤ, (∀ z ∈ (ball k v) \ (ball k u), g z ∈ Finset.Icc (-(k : ℤ)) k) →
      (∀ z ∈ (ball k v) \ (ball k u), ∀ z' ∈ (ball k v) \ (ball k u), g z = g z' → z = z') → ((ball k v) \ (ball k u)).card ≤ 2 * k + 1 := by
    intro g h1 h2
    have := Finset.card_le_card_of_injOn g h1 (fun a ha b hb => h2 a ha b hb)
    rw [Int.card_Icc] at this; omega
  have ab : ∀ z, z ∈ (ball k v) \ (ball k u) ↔ (|v.1 - z.1| + |v.2 - z.2| ≤ k ∧ (k : ℤ) < |u.1 - z.1| + |u.2 - z.2|) := by
    intro z; rw [Finset.mem_sdiff, mem_ball, mem_ball]; unfold ds; rw [not_le]
  rcases h with ⟨e, h'⟩ | ⟨e, h'⟩
  · apply key (fun z => z.1 - v.1)
    · intro z hz; rw [ab] at hz; rw [Finset.mem_Icc]
      rcases abs_cases (v.1 - z.1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (v.2 - z.2) with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
    · intro z hz z' hz' he; rw [ab] at hz hz'
      have e1 : z.1 = z'.1 := by omega
      refine Prod.ext e1 ?_
      rw [e, e1] at hz; rw [e] at hz'
      rcases abs_cases (v.2 - z.2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rcases abs_cases (u.2 - z.2) with ⟨c, _⟩ | ⟨c, _⟩ <;>
      rcases abs_cases (v.2 - z'.2) with ⟨b', _⟩ | ⟨b', _⟩ <;> rcases abs_cases (u.2 - z'.2) with ⟨c', _⟩ | ⟨c', _⟩ <;>
      rw [b, c] at hz <;> rw [b', c'] at hz' <;> omega
  · apply key (fun z => z.2 - v.2)
    · intro z hz; rw [ab] at hz; rw [Finset.mem_Icc]
      rcases abs_cases (v.1 - z.1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (v.2 - z.2) with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
    · intro z hz z' hz' he; rw [ab] at hz hz'
      have e1 : z.2 = z'.2 := by omega
      refine Prod.ext ?_ e1
      rw [e, e1] at hz; rw [e] at hz'
      rcases abs_cases (v.1 - z.1) with ⟨b, _⟩ | ⟨b, _⟩ <;> rcases abs_cases (u.1 - z.1) with ⟨c, _⟩ | ⟨c, _⟩ <;>
      rcases abs_cases (v.1 - z'.1) with ⟨b', _⟩ | ⟨b', _⟩ <;> rcases abs_cases (u.1 - z'.1) with ⟨c', _⟩ | ⟨c', _⟩ <;>
      rw [b, c] at hz <;> rw [b', c'] at hz' <;> omega

/-- cells of the ball of `v`, not in the ball of its parent `u`, that were covered before, are gained -/
lemma ex_step {k : ℕ} {F : Finset Cell} {u v : Cell} (hu : u ∈ F) (hv : v ∉ F) (h : Nb u v) (J : Finset Cell)
    (hJ : ∀ z ∈ J, ds v z ≤ k ∧ (∃ w ∈ F, ds w z ≤ k) ∧ (k : ℤ) < ds u z) : ex k F + J.card ≤ ex k (insert v F) := by
  have e : nbh k (insert v F) = nbh k F ∪ (ball k v \ nbh k F) := by
    ext z; simp only [mem_nbh, Finset.mem_union, Finset.mem_sdiff, mem_ball, Finset.mem_insert]
    constructor
    · rintro ⟨p, hp | hp, h'⟩
      · subst hp; by_cases c : ∃ p ∈ F, ds p z ≤ k
        · exact Or.inl c
        · exact Or.inr ⟨h', c⟩
      · exact Or.inl ⟨p, hp, h'⟩
    · rintro (⟨p, hp, h'⟩ | ⟨h', _⟩)
      · exact ⟨p, Or.inr hp, h'⟩
      · exact ⟨v, Or.inl rfl, h'⟩
  have sub : (ball k v \ nbh k F) ∪ J ⊆ ball k v \ ball k u := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · rw [Finset.mem_sdiff] at hz ⊢
      refine ⟨hz.1, fun c => hz.2 ?_⟩
      rw [mem_nbh]; exact ⟨u, hu, mem_ball.1 c⟩
    · obtain ⟨a, _, c⟩ := hJ z hz
      rw [Finset.mem_sdiff, mem_ball, mem_ball]; exact ⟨a, not_le.2 c⟩
  have dj : Disjoint (ball k v \ nbh k F) J := by
    rw [Finset.disjoint_left]; intro z hz hz'
    rw [Finset.mem_sdiff] at hz; exact hz.2 (mem_nbh.2 (hJ z hz').2.1)
  have c1 := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dj] at c1
  have c2 := new_cells (k := k) h
  have c3 : (nbh k (insert v F)).card = (nbh k F).card + (ball k v \ nbh k F).card := by
    rw [e]; exact Finset.card_union_of_disjoint Finset.disjoint_sdiff
  unfold ex
  rw [c3, Finset.card_insert_of_notMem hv]
  have c4 : ((ball k v \ nbh k F).card : ℤ) + J.card ≤ 2 * k + 1 := by exact_mod_cast c1.trans c2
  push_cast; linarith

lemma ball_card (k : ℕ) (p : Cell) : (ball k p).card = 2 * k ^ 2 + 2 * k + 1 := by
  let A : Finset (ℤ × ℤ) := (Finset.Icc 0 (k : ℤ)) ×ˢ (Finset.Icc 0 (k : ℤ))
  let B : Finset (ℤ × ℤ) := (Finset.Icc 0 ((k : ℤ) - 1)) ×ˢ (Finset.Icc 0 ((k : ℤ) - 1))
  let g : ℤ → ℤ × ℤ → Cell := fun c q => (p.1 + q.1 + q.2 - c, p.2 + q.1 - q.2)
  have gi : ∀ c, Function.Injective (g c) := by
    intro c a b h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [g] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have e : ball k p = A.image (g k) ∪ B.image (g (k - 1)) := by
    ext z
    rw [mem_ball, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    unfold ds
    constructor
    · intro h
      have hh : (z.1 - p.1 + (z.2 - p.2) ≤ k ∧ z.1 - p.1 - (z.2 - p.2) ≤ k) ∧ (-(k : ℤ) ≤ z.1 - p.1 + (z.2 - p.2) ∧ -(k : ℤ) ≤ z.1 - p.1 - (z.2 - p.2)) := by
        rcases abs_cases (p.1 - z.1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (p.2 - z.2) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at h <;> omega
      rcases Int.even_or_odd' (z.1 - p.1 + (z.2 - p.2) + k) with ⟨a, ha | ha⟩
      · left; refine ⟨(a, z.1 - p.1 + k - a), ?_, ?_⟩
        · simp only [A, Finset.mem_product, Finset.mem_Icc]; omega
        · simp only [g]; exact Prod.ext (by dsimp only; ring) (by dsimp only; omega)
      · right; refine ⟨(a, z.1 - p.1 + (k - 1) - a), ?_, ?_⟩
        · simp only [B, Finset.mem_product, Finset.mem_Icc]; omega
        · simp only [g]; exact Prod.ext (by dsimp only; ring) (by dsimp only; omega)
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simp only [A, Finset.mem_product, Finset.mem_Icc] at hq; simp only [g]
        rcases abs_cases (p.1 - (p.1 + q.1 + q.2 - k)) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (p.2 - (p.2 + q.1 - q.2)) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega
      · simp only [B, Finset.mem_product, Finset.mem_Icc] at hq; simp only [g]
        rcases abs_cases (p.1 - (p.1 + q.1 + q.2 - (k - 1))) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (p.2 - (p.2 + q.1 - q.2)) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] <;> omega
  have dj : Disjoint (A.image (g k)) (B.image (g (k - 1))) := by
    rw [Finset.disjoint_left]; intro z hz hz'
    obtain ⟨q, _, e1⟩ := Finset.mem_image.1 hz; obtain ⟨q', _, e2⟩ := Finset.mem_image.1 hz'
    rw [← e2] at e1
    have h1 := congrArg Prod.fst e1; have h2 := congrArg Prod.snd e1
    simp only [g] at h1 h2; omega
  rw [e, Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ (gi _), Finset.card_image_of_injective _ (gi _)]
  simp only [A, B, Finset.card_product, Int.card_Icc]
  have h1 : ((k : ℤ) + 1 - 0).toNat = k + 1 := by omega
  have h2 : ((k : ℤ) - 1 + 1 - 0).toNat = k := by omega
  rw [h1, h2]; ring

/-- **Repetition lemma**: `2 E(F) ≥ m (2k+1-m)` for every `m ≤ min(k, d(F))`. -/
theorem repetition {k : ℕ} {F : Finset Cell} (hF : Grown F) : ∀ d1 d2, Dfc true F d1 → Dfc false F d2 →
    ∀ m : ℤ, 0 ≤ m → m ≤ k → m ≤ d1 + d2 → m * (2 * k + 1 - m) ≤ 2 * ex k F := by
  induction hF with
  | single p =>
    intro d1 d2 h1 h2 m m0 mk md
    have := h1.unique (dfc_single true p); have := h2.unique (dfc_single false p)
    have hm : m = 0 := by omega
    have e : (nbh k {p}).card = (ball k p).card := by simp [nbh]
    unfold ex; rw [hm, e, Finset.card_singleton, ball_card]; push_cast; linarith
  | @leaf F hF u v hu hv h ih =>
    intro d1 d2 h1 h2 m m0 mk md
    obtain ⟨a1, a10, ha1⟩ := hF.dfc (s := true)
    obtain ⟨a2, a20, ha2⟩ := hF.dfc (s := false)
    have IH := ih a1 a2 ha1 ha2
    have hN := Grown.leaf hF u v hu hv h
    have mono : ex k F ≤ ex k (insert v F) := by
      have := ex_step (k := k) hu hv h ∅ (by simp); simpa using this
    by_cases hm : m ≤ a1 + a2
    · have := IH m m0 mk hm; linarith
    -- the cells gained on one side
    have gain : ∀ s : Bool, ∀ d : ℤ, Dfc s (insert v F) d → d ≤ k → (∃ w ∈ F, fd s w = fd s v) →
        ∃ J : Finset Cell, (∀ z ∈ J, ds v z ≤ k ∧ (∃ w ∈ F, ds w z ≤ k) ∧ (k : ℤ) < ds u z) ∧ (k : ℤ) + 1 - d ≤ J.card ∧
          ∃ c, ∀ z ∈ J, fd s z = c := by
      intro s d hd hdk hw
      obtain ⟨w, hw, ew⟩ := hw
      have sp := spread hN d hd v (by simp) w (by simp [hw])
      rw [ew, sub_self, abs_zero, add_zero] at sp
      have hu' := nb_fd (s := s) h
      have ht : ∃ t : Bool, fd s v = fd s u + sg t := by
        rcases hu' with h' | h'
        · exact ⟨true, by simp [sg, h']⟩
        · exact ⟨false, by simp [sg, h']; ring⟩
      obtain ⟨t, ht⟩ := ht
      obtain ⟨J, hJ, hc⟩ := side_count (k := k) (t := t) ew sp
      refine ⟨J, fun z hz => ?_, hc, _, fun z hz => (hJ z hz).2.2⟩
      obtain ⟨z1, z2, z3⟩ := hJ z hz
      refine ⟨z1, ⟨w, hw, z2⟩, ?_⟩
      have := fd_le_ds s u z
      rw [z3, ht] at this
      have e : |fd s u - (fd s u + sg t + sg t * k)| = k + 1 := by
        cases t <;> simp [sg]
        · rw [show fd s u - (fd s u + -1 + -(k : ℤ)) = k + 1 by ring]; exact abs_of_nonneg (by positivity)
        · rw [show fd s u - (fd s u + 1 + (k : ℤ)) = -(k + 1) by ring, abs_neg]; exact abs_of_nonneg (by positivity)
      rw [e] at this; linarith
    rcases dfc_step hF hu hv h ha1 with ⟨b1, n1⟩ | ⟨b1, w1⟩ <;> rcases dfc_step hF hu hv h ha2 with ⟨b2, n2⟩ | ⟨b2, w2⟩ <;>
    have e1 := h1.unique b1 <;> have e2 := h2.unique b2
    · exfalso; omega
    · have hm' : m = a1 + a2 + 1 := by omega
      obtain ⟨J, hJ, hc, _⟩ := gain false _ b2 (by omega) w2
      have s1 := ex_step hu hv h J hJ
      have s2 := IH (a1 + a2) (by omega) (by omega) le_rfl
      rw [hm']; nlinarith
    · have hm' : m = a1 + a2 + 1 := by omega
      obtain ⟨J, hJ, hc, _⟩ := gain true _ b1 (by omega) w1
      have s1 := ex_step hu hv h J hJ
      have s2 := IH (a1 + a2) (by omega) (by omega) le_rfl
      rw [hm']; nlinarith
    · obtain ⟨J1, hJ1, hc1, c1, hs1⟩ := gain true _ b1 (by omega) w1
      obtain ⟨J2, hJ2, hc2, c2, hs2⟩ := gain false _ b2 (by omega) w2
      have s2 := IH (a1 + a2) (by omega) (by omega) le_rfl
      have hi : (J1 ∩ J2).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_inter] at ha hb
        have x1 := hs1 a ha.1; have x2 := hs2 a ha.2; have y1 := hs1 b hb.1; have y2 := hs2 b hb.2
        unfold fd at x1 x2 y1 y2; simp at x1 x2 y1 y2
        exact Prod.ext (by omega) (by omega)
      have s1 := ex_step hu hv h (J1 ∪ J2) (by
        intro z hz; rcases Finset.mem_union.1 hz with hz | hz
        · exact hJ1 z hz
        · exact hJ2 z hz)
      have cu := Finset.card_union_add_card_inter J1 J2
      have cu' : ((J1 ∪ J2).card : ℤ) + (J1 ∩ J2).card = J1.card + J2.card := by exact_mod_cast cu
      have hi' : ((J1 ∩ J2).card : ℤ) ≤ 1 := by exact_mod_cast hi
      rcases (show m = a1 + a2 + 1 ∨ m = a1 + a2 + 2 by omega) with hm' | hm'
      · rw [hm']; nlinarith
      · rw [hm']; nlinarith

end WF
