import WF.Queue

/-! Edges inside a band of rows; trees that span a cover; reflection of the rows. -/

namespace WF
open Finset Relation
open scoped Classical

/-- edges in the rows `≤ r`, and in the rows `≥ i` -/
def Le (r : ℤ) (F : Finset Edge) : Finset Edge := F.filter (fun e => (tip e).2 ≤ r)
def Ge (i : ℤ) (F : Finset Edge) : Finset Edge := F.filter (fun e => i ≤ e.1.2)

lemma mem_Le {r : ℤ} {F : Finset Edge} {e : Edge} : e ∈ Le r F ↔ e ∈ F ∧ (tip e).2 ≤ r := by simp [Le]
lemma mem_Ge {r : ℤ} {F : Finset Edge} {e : Edge} : e ∈ Ge r F ↔ e ∈ F ∧ r ≤ e.1.2 := by simp [Ge]
lemma Le_sub (r : ℤ) (F : Finset Edge) : Le r F ⊆ F := filter_subset _ _
lemma Ge_sub (r : ℤ) (F : Finset Edge) : Ge r F ⊆ F := filter_subset _ _
lemma Le_mono {r r' : ℤ} (h : r ≤ r') (F : Finset Edge) : Le r F ⊆ Le r' F := fun e he => by rw [mem_Le] at *; exact ⟨he.1, he.2.trans h⟩
lemma Ge_mono {r r' : ℤ} (h : r' ≤ r) (F : Finset Edge) : Ge r F ⊆ Ge r' F := fun e he => by rw [mem_Ge] at *; exact ⟨he.1, h.trans he.2⟩
lemma Le_mono' (r : ℤ) {F F' : Finset Edge} (h : F ⊆ F') : Le r F ⊆ Le r F' := filter_subset_filter _ h
lemma Ge_mono' (r : ℤ) {F F' : Finset Edge} (h : F ⊆ F') : Ge r F ⊆ Ge r F' := filter_subset_filter _ h

lemma tip_h (x y : ℤ) : tip ((x, y), true) = (x + 1, y) := rfl
lemma tip_v (x y : ℤ) : tip ((x, y), false) = (x, y + 1) := rfl
lemma src_le_tip (e : Edge) : e.1.2 ≤ (tip e).2 ∧ (tip e).2 ≤ e.1.2 + 1 := by obtain ⟨⟨x, y⟩, b⟩ := e; cases b <;> simp [tip]
lemma ends_v (x y : ℤ) : Ends ((x, y), false) (x, y) (x, y + 1) := Or.inl ⟨rfl, rfl⟩

lemma In_le (r : ℤ) (F : Finset Edge) : In (fun p => p.2 ≤ r) F ⊆ Le r F := fun e he => by rw [mem_In] at he; exact mem_Le.2 ⟨he.1, he.2.2⟩
lemma In_ge (r : ℤ) (F : Finset Edge) : In (fun p => r ≤ p.2) F ⊆ Ge r F := fun e he => by rw [mem_In] at he; exact mem_Ge.2 ⟨he.1, he.2.1⟩

lemma ends_down {e : Edge} {u v : Cell} {r : ℤ} (h : Ends e u v) (h1 : u.2 ≤ r) (h2 : ¬ v.2 ≤ r) : e = ((u.1, r), false) ∧ u = (u.1, r) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip] at h1 h2 ⊢ <;> omega

lemma ends_up {e : Edge} {u v : Cell} {r : ℤ} (h : Ends e u v) (h1 : r ≤ u.2) (h2 : ¬ r ≤ v.2) : e = ((u.1, r - 1), false) ∧ u = (u.1, r) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tip] at h1 h2 ⊢ <;> omega

lemma exit_dn {F : Finset Edge} {a b : Cell} {r : ℤ} (h : Joins F a b) (ha : a.2 ≤ r) (hb : r < b.2) :
    ∃ x, ((x, r), false) ∈ F ∧ Joins (Le r F) a (x, r) := by
  obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit h (fun p => p.2 ≤ r) ha (by simpa using hb)
  obtain ⟨h1, h2⟩ := ends_down hE hu hv
  exact ⟨u.1, h1 ▸ he, h2 ▸ hj.mono (In_le _ _)⟩

lemma exit_up {F : Finset Edge} {a b : Cell} {r : ℤ} (h : Joins F a b) (ha : r ≤ a.2) (hb : b.2 < r) :
    ∃ x, ((x, r - 1), false) ∈ F ∧ Joins (Ge r F) a (x, r) := by
  obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit h (fun p => r ≤ p.2) ha (by simpa using hb)
  obtain ⟨h1, h2⟩ := ends_up hE hu hv
  exact ⟨u.1, h1 ▸ he, h2 ▸ hj.mono (In_ge _ _)⟩

/-- two cells that are joined, but not above the cut, leave through different edges -/
lemma two_cross {F : Finset Edge} {a b : Cell} {r : ℤ} (h : Joins F a b) (ha : a.2 ≤ r) (hb : b.2 ≤ r) (hn : ¬ Joins (Le r F) a b) :
    ∃ x y, x ≠ y ∧ ((x, r), false) ∈ F ∧ ((y, r), false) ∈ F ∧ Joins (Le r F) a (x, r) ∧ Joins (Le r F) b (y, r) := by
  have one : ∀ a b : Cell, Joins F a b → a.2 ≤ r → ¬ Joins (Le r F) a b → ∃ x, ((x, r), false) ∈ F ∧ Joins (Le r F) a (x, r) := by
    intro a b h ha hn
    obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit h (fun p => p.2 ≤ r ∧ Joins (Le r F) a p) ⟨ha, .refl _ _⟩ (fun hh => hn hh.2)
    have hv2 : ¬ v.2 ≤ r := by
      intro hv2
      have : e ∈ Le r F := mem_Le.2 ⟨he, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv2; exact hu.1]⟩
      exact hv ⟨hv2, hu.2.trans (.edge this hE)⟩
    obtain ⟨h1, h2⟩ := ends_down hE hu.1 hv2
    exact ⟨u.1, h1 ▸ he, h2 ▸ hu.2⟩
  obtain ⟨x, h1, h2⟩ := one a b h ha hn
  obtain ⟨y, h3, h4⟩ := one b a h.symm hb (fun hh => hn hh.symm)
  exact ⟨x, y, fun hh => hn (h2.trans (hh ▸ h4.symm)), h1, h3, h2, h4⟩

/-- `T` is a spanning tree of the cover `S` of the floor `[0,m) x [0,n)`, at most two edges at every cut -/
structure Tree (k : ℕ) (m n : ℤ) (S : Finset Cell) (T : Finset Edge) : Prop where
  bd : ∀ p ∈ S, (0 ≤ p.1 ∧ p.1 < m) ∧ 0 ≤ p.2 ∧ p.2 < n
  cov : ∀ x y : ℤ, 0 ≤ x → x < m → 0 ≤ y → y < n → ∃ p ∈ S, |p.1 - x| + |p.2 - y| ≤ k
  ends : ∀ e ∈ T, e.1 ∈ S ∧ tip e ∈ S
  conn : ∀ p ∈ S, ∀ q ∈ S, Joins T p q
  acy : Acy T
  two : ∀ r, vr T r ≤ 2

/-- all cells in the rows `≤ r` are joined there; the same for the rows `≥ i` -/
def FU (S : Finset Cell) (T : Finset Edge) (r : ℤ) : Prop := ∀ p ∈ S, ∀ q ∈ S, p.2 ≤ r → q.2 ≤ r → Joins (Le r T) p q
def FD (S : Finset Cell) (T : Finset Edge) (i : ℤ) : Prop := ∀ p ∈ S, ∀ q ∈ S, i ≤ p.2 → i ≤ q.2 → Joins (Ge i T) p q

variable {k : ℕ} {m n : ℤ} {S : Finset Cell} {T : Finset Edge}

lemma Tree.joins_mem (t : Tree k m n S T) {p q : Cell} (hp : p ∈ S) (h : Joins T p q) : q ∈ S := by
  rcases ReflTransGen.cases_tail h with h | ⟨c, _, e, he, hE⟩
  · exact h ▸ hp
  · rcases hE with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (t.ends e he).2
    · exact (t.ends e he).1

lemma Tree.top (t : Tree k m n S T) {x r : ℤ} (h : ((x, r), false) ∈ T) : (x, r) ∈ S ∧ (x, r + 1) ∈ S := t.ends _ h

lemma Tree.third (t : Tree k m n S T) {x y z r : ℤ} (hx : ((x, r), false) ∈ T) (hy : ((y, r), false) ∈ T) (hz : ((z, r), false) ∈ T) (h : x ≠ y) :
    z = x ∨ z = y := by
  by_contra hh
  push Not at hh
  have := vr_three hx hy hz h (Ne.symm hh.1) (Ne.symm hh.2)
  have := t.two r
  omega

lemma Tree.inter (t : Tree k m n S T) {i j : ℤ} {p q : Cell} (h1 : Joins (Ge i T) p q) (h2 : Joins (Le j T) p q) : Joins (Ge i (Le j T)) p q := by
  refine (t.acy.inter (Ge_sub _ _) (Le_sub _ _) h1 h2).mono (fun e he => ?_)
  rw [mem_inter, mem_Ge, mem_Le] at he
  exact mem_Ge.2 ⟨mem_Le.2 he.2, he.1.2⟩

/-- the parts above and below a cut with two edges cannot both be connected -/
lemma Tree.no_both (t : Tree k m n S T) {r x y : ℤ} (hx : ((x, r), false) ∈ T) (hy : ((y, r), false) ∈ T) (h : x ≠ y)
    (h1 : Joins (Le r T) (x, r) (y, r)) (h2 : Joins (Ge (r + 1) T) (x, r + 1) (y, r + 1)) : False := by
  set F : Finset Edge := insert ((x, r), false) (insert ((y, r), false) (Ge (r + 1) T)) with hF
  have hs : F ⊆ T := insert_subset hx (insert_subset hy (Ge_sub _ _))
  have j : Joins F (x, r) (y, r) := by
    refine Joins.trans (.edge (e := ((x, r), false)) (by simp [hF]) (ends_v _ _)) (Joins.trans (h2.mono ?_) (.edge (e := ((y, r), false)) (by simp [hF]) (ends_v _ _).symm))
    exact (subset_insert _ _).trans (subset_insert _ _)
  have := t.acy.inter (Le_sub r T) hs h1 j
  have e : Le r T ∩ F = ∅ := by
    ext f; simp only [mem_inter, mem_Le, hF, mem_insert, mem_Ge, notMem_empty, iff_false, not_and, and_imp]
    rintro - h3 (rfl | rfl | ⟨-, h4⟩)
    · simp [tip] at h3
    · simp [tip] at h3
    · have := src_le_tip f; omega
  rw [e] at this
  exact h (by simpa using joins_empty this)

/-- if the rows above the cut fall apart, the rows below are connected -/
lemma Tree.fu_or_fd (t : Tree k m n S T) (r : ℤ) (h : ¬ FU S T r) (hr : ∃ z ∈ S, z.2 ≤ r) : FD S T (r + 1) := by
  unfold FU at h
  push Not at h
  obtain ⟨p, hp, q, hq, p1, q1, hn⟩ := h
  obtain ⟨x, y, hxy, hx, hy, jx, jy⟩ := two_cross (t.conn p hp q hq) p1 q1 hn
  have hb : Joins (Ge (r + 1) T) (x, r + 1) (y, r + 1) := by
    by_contra hb
    -- the set of cells joined to `p` above or to the lower end of `x` below is closed
    let A : Cell → Prop := fun v => (v.2 ≤ r ∧ Joins (Le r T) p v) ∨ (r < v.2 ∧ Joins (Ge (r + 1) T) (x, r + 1) v)
    obtain ⟨e, he, u, v, hE, hu, hv, -⟩ := exit (t.conn p hp q hq) A (Or.inl ⟨p1, .refl _ _⟩) (by
      rintro (h | h)
      · exact hn h.2
      · omega)
    by_cases hu2 : u.2 ≤ r <;> by_cases hv2 : v.2 ≤ r
    · have hj : Joins (Le r T) p u := by rcases hu with h | h <;> [exact h.2; omega]
      have : e ∈ Le r T := mem_Le.2 ⟨he, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption⟩
      exact hv (Or.inl ⟨hv2, hj.trans (.edge this hE)⟩)
    · have hj : Joins (Le r T) p u := by rcases hu with h | h <;> [exact h.2; omega]
      obtain ⟨h1, h2⟩ := ends_down hE hu2 hv2
      have hev : v = (u.1, r + 1) := by
        rw [h1] at hE; rcases hE with ⟨_, rfl⟩ | ⟨_, h3⟩
        · rfl
        · rw [h2] at h3; simp [tip] at h3
      rcases t.third hx hy (h1 ▸ he) hxy with h3 | h3
      · exact hv (Or.inr ⟨by omega, by rw [hev, h3]; exact .refl _ _⟩)
      · rw [h2, h3] at hj; exact hn (hj.trans jy.symm)
    · have hj : Joins (Ge (r + 1) T) (x, r + 1) u := by rcases hu with h | h <;> [omega; exact h.2]
      obtain ⟨h1, h2⟩ := ends_down hE.symm hv2 hu2
      have hev : u = (v.1, r + 1) := by
        rw [h1] at hE; rcases hE with ⟨h3, _⟩ | ⟨_, h3⟩
        · rw [h3] at hu2; simp at hu2
        · exact h3
      rcases t.third hx hy (h1 ▸ he) hxy with h3 | h3
      · exact hv (Or.inl ⟨by omega, by rw [h2, h3]; exact jx⟩)
      · rw [hev, h3] at hj; exact hb hj
    · have hj : Joins (Ge (r + 1) T) (x, r + 1) u := by rcases hu with h | h <;> [omega; exact h.2]
      have : e ∈ Ge (r + 1) T := mem_Ge.2 ⟨he, by rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega⟩
      exact hv (Or.inr ⟨by omega, hj.trans (.edge this hE)⟩)
  have all : ∀ z ∈ S, r + 1 ≤ z.2 → Joins (Ge (r + 1) T) (x, r + 1) z := by
    intro z hz h1
    obtain ⟨w, h2, h3⟩ := exit_up (t.conn z hz p hp) h1 (by omega)
    rw [show r + 1 - 1 = r by ring] at h2
    rcases t.third hx hy h2 hxy with rfl | rfl
    · exact h3.symm
    · exact hb.trans h3.symm
  exact fun z hz w hw h1 h2 => (all z hz h1).symm.trans (all w hw h2)

/-! ### Reflection -/

def fl (n : ℤ) (p : Cell) : Cell := (p.1, n - 1 - p.2)
def fe (n : ℤ) (e : Edge) : Edge := if e.2 then ((e.1.1, n - 1 - e.1.2), true) else ((e.1.1, n - 2 - e.1.2), false)

lemma fl_fl (n : ℤ) (p : Cell) : fl n (fl n p) = p := by simp [fl]
lemma fe_fe (n : ℤ) (e : Edge) : fe n (fe n e) = e := by obtain ⟨⟨x, y⟩, b⟩ := e; cases b <;> simp [fe]
lemma fl_inj (n : ℤ) : Function.Injective (fl n) := Function.LeftInverse.injective (fl_fl n)
lemma fe_inj (n : ℤ) : Function.Injective (fe n) := Function.LeftInverse.injective (fe_fe n)

lemma ends_fe {n : ℤ} {e : Edge} {u v : Cell} (h : Ends e u v) : Ends (fe n e) (fl n u) (fl n v) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases b <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; constructor <;> simp [fe, fl, tip] <;> ring
  · left; constructor <;> simp [fe, fl, tip] <;> ring
  · left; constructor <;> simp [fe, fl, tip]
  · right; constructor <;> simp [fe, fl, tip]

lemma mem_fe {n : ℤ} {F : Finset Edge} {e : Edge} : e ∈ F.image (fe n) ↔ fe n e ∈ F := by
  rw [mem_image]; constructor
  · rintro ⟨f, hf, rfl⟩; rwa [fe_fe]
  · intro h; exact ⟨_, h, fe_fe n e⟩

lemma mem_fl {n : ℤ} {A : Finset Cell} {p : Cell} : p ∈ A.image (fl n) ↔ fl n p ∈ A := by
  rw [mem_image]; constructor
  · rintro ⟨f, hf, rfl⟩; rwa [fl_fl]
  · intro h; exact ⟨_, h, fl_fl n p⟩

lemma image_fe_fe (n : ℤ) (F : Finset Edge) : (F.image (fe n)).image (fe n) = F := by ext e; rw [mem_fe, mem_fe, fe_fe]
lemma image_fl_fl (n : ℤ) (F : Finset Cell) : (F.image (fl n)).image (fl n) = F := by ext e; rw [mem_fl, mem_fl, fl_fl]

lemma Joins.flip {F : Finset Edge} {a b : Cell} (n : ℤ) (h : Joins F a b) : Joins (F.image (fe n)) (fl n a) (fl n b) := by
  unfold Joins at *
  induction h with
  | refl => exact .refl
  | tail _ h2 ih => obtain ⟨e, he, hE⟩ := h2; exact ih.tail ⟨_, mem_image_of_mem _ he, ends_fe hE⟩

lemma Joins.flip_iff {F : Finset Edge} {a b : Cell} (n : ℤ) : Joins (F.image (fe n)) (fl n a) (fl n b) ↔ Joins F a b := by
  constructor
  · intro h; have := h.flip n; rwa [image_fe_fe, fl_fl, fl_fl] at this
  · exact Joins.flip n

lemma tip_fe_h (n : ℤ) (e : Edge) (h : e.2 = true) : (fe n e).1 = fl n e.1 ∧ tip (fe n e) = fl n (tip e) := by
  obtain ⟨⟨x, y⟩, b⟩ := e; simp only at h; subst h; simp [fe, fl, tip]
lemma tip_fe_v (n : ℤ) (e : Edge) (h : e.2 = false) : (fe n e).1 = fl n (tip e) ∧ tip (fe n e) = fl n e.1 := by
  obtain ⟨⟨x, y⟩, b⟩ := e; simp only at h; subst h; simp [fe, fl, tip]; constructor <;> ring

lemma fe_rows (n : ℤ) (e : Edge) : (fe n e).1.2 = n - 1 - (tip e).2 ∧ (tip (fe n e)).2 = n - 1 - e.1.2 := by
  obtain ⟨⟨x, y⟩, b⟩ := e; cases b <;> simp [fe, tip]; constructor <;> ring

lemma Le_flip (n r : ℤ) (F : Finset Edge) : Le r (F.image (fe n)) = (Ge (n - 1 - r) F).image (fe n) := by
  ext e; rw [mem_fe, mem_Le, mem_Ge, mem_fe]
  have := fe_rows n e
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
lemma Ge_flip (n r : ℤ) (F : Finset Edge) : Ge r (F.image (fe n)) = (Le (n - 1 - r) F).image (fe n) := by
  ext e; rw [mem_fe, mem_Le, mem_Ge, mem_fe]
  have := fe_rows n e
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma fe_snd (n : ℤ) (e : Edge) : (fe n e).2 = e.2 := by obtain ⟨⟨x, y⟩, b⟩ := e; cases b <;> rfl

lemma card_flip (n : ℤ) (F : Finset Edge) : (F.image (fe n)).card = F.card := card_image_of_injective _ (fe_inj n)

lemma card_filter_flip (n : ℤ) (F : Finset Edge) (P Q : Edge → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ e, P (fe n e) ↔ Q e) :
    ((F.image (fe n)).filter P).card = (F.filter Q).card := by
  rw [← card_flip n (F.filter Q)]
  congr 1; ext e; simp only [mem_filter, mem_fe]
  rw [← h, fe_fe]

lemma hz_flip (n : ℤ) (F : Finset Edge) : hz (F.image (fe n)) = hz F := by
  unfold hz; congr 1; refine card_filter_flip _ _ _ _ ?_; intro e; rw [fe_snd]
lemma vt_flip (n : ℤ) (F : Finset Edge) : vt (F.image (fe n)) = vt F := by
  unfold vt; congr 1; refine card_filter_flip _ _ _ _ ?_; intro e; rw [fe_snd]
lemma hr_flip (n r : ℤ) (F : Finset Edge) : hr (F.image (fe n)) r = hr F (n - 1 - r) := by
  unfold hr; congr 1; refine card_filter_flip _ _ _ _ ?_; rintro ⟨⟨x, y⟩, b⟩; cases b <;> simp [fe]; omega
lemma vr_flip (n r : ℤ) (F : Finset Edge) : vr (F.image (fe n)) r = vr F (n - 2 - r) := by
  unfold vr; congr 1; refine card_filter_flip _ _ _ _ ?_; rintro ⟨⟨x, y⟩, b⟩; cases b <;> simp [fe]; omega

lemma Acy.flip {T : Finset Edge} (n : ℤ) (h : Acy T) : Acy (T.image (fe n)) := by
  intro e he hj
  rw [mem_fe] at he
  have e1 : (T.image (fe n)).erase e = (T.erase (fe n e)).image (fe n) := by
    ext f; rw [mem_erase, mem_fe, mem_fe, mem_erase]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun hh => h1 ?_, h2⟩
    · exact fe_inj n hh
    · rw [hh]
  rw [e1] at hj
  have := hj.flip n
  rw [image_fe_fe] at this
  exact h.ends he (ends_fe (n := n) (Or.inl ⟨rfl, rfl⟩)) this

lemma Tree.flip (t : Tree k m n S T) : Tree k m n (S.image (fl n)) (T.image (fe n)) := by
  refine ⟨?_, ?_, ?_, ?_, t.acy.flip n, ?_⟩
  · intro p hp; have := t.bd _ (mem_fl.1 hp); simp only [fl] at this; omega
  · intro x y h1 h2 h3 h4
    obtain ⟨p, hp, h⟩ := t.cov x (n - 1 - y) h1 h2 (by omega) (by omega)
    refine ⟨fl n p, mem_image_of_mem _ hp, ?_⟩
    simp only [fl]
    rw [show n - 1 - p.2 - y = -(p.2 - (n - 1 - y)) by ring, abs_neg]; exact h
  · intro e he
    have := t.ends _ (mem_fe.1 he)
    rw [mem_fl, mem_fl]
    cases h : e.2
    · have h2 := tip_fe_v n e h; rw [h2.1, h2.2] at this; exact ⟨this.2, this.1⟩
    · have h2 := tip_fe_h n e h; rw [h2.1, h2.2] at this; exact this
  · intro p hp q hq
    have := (t.conn _ (mem_fl.1 hp) _ (mem_fl.1 hq)).flip n
    rwa [fl_fl, fl_fl] at this
  · intro r; rw [vr_flip]; exact t.two _

lemma FU_flip {n r : ℤ} : FU (S.image (fl n)) (T.image (fe n)) r ↔ FD S T (n - 1 - r) := by
  unfold FU FD
  rw [Le_flip]
  constructor
  · intro h p hp q hq h1 h2
    exact (Joins.flip_iff n).1 (h _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) (by simp [fl]; omega) (by simp [fl]; omega))
  · intro h p hp q hq h1 h2
    have := (h _ (mem_fl.1 hp) _ (mem_fl.1 hq) (by simp [fl]; omega) (by simp [fl]; omega)).flip n
    rwa [fl_fl, fl_fl] at this

lemma FD_flip {n r : ℤ} : FD (S.image (fl n)) (T.image (fe n)) r ↔ FU S T (n - 1 - r) := by
  have := FU_flip (S := S.image (fl n)) (T := T.image (fe n)) (n := n) (r := n - 1 - r)
  rw [image_fl_fl, image_fe_fe] at this
  rw [this]; ring_nf

end WF
