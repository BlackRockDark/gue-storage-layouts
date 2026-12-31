import WF.Grow

/-! Exceptional cuts of a tree are at most its deficit. -/

namespace WF

/-- a parent map towards the root `o` -/
structure Rooted (F : Finset Cell) (o : Cell) (par : Cell → Cell) (dep : Cell → ℕ) : Prop where
  mem : o ∈ F
  zero : dep o = 0
  up : ∀ v ∈ F, v ≠ o → par v ∈ F ∧ Nb (par v) v ∧ dep v = dep (par v) + 1

lemma Nb.symm {p q : Cell} (h : Nb p q) : Nb q p := by unfold Nb at *; omega

lemma Grown.rooted {F : Finset Cell} (hF : Grown F) : ∀ o ∈ F, ∃ par dep, Rooted F o par dep := by
  induction hF with
  | single p => intro o ho; rw [Finset.mem_singleton] at ho; exact ⟨id, fun _ => 0, by simp [ho], rfl, fun v hv h => by rw [Finset.mem_singleton] at hv; exact absurd (hv.trans ho.symm) h⟩
  | @leaf F hF u v hu hv h ih =>
    intro o ho
    by_cases ov : o = v
    · obtain ⟨par, dep, R⟩ := ih u hu
      refine ⟨Function.update par u v, fun w => if w = v then 0 else dep w + 1, by simp [ov], by simp [ov], ?_⟩
      intro w hw hwo
      have hwF : w ∈ F := by
        rcases Finset.mem_insert.1 hw with e | e
        · exact absurd (e.trans ov.symm) hwo
        · exact e
      have hwv : w ≠ v := fun e => hv (e ▸ hwF)
      by_cases wu : w = u
      · subst wu
        refine ⟨by simp, by simpa using h.symm, ?_⟩
        simp [hwv, R.zero]
      · obtain ⟨a, b, c⟩ := R.up w hwF wu
        have : par w ≠ v := fun e => hv (e ▸ a)
        simp only [Function.update_of_ne wu, hwv, this, ite_false]
        exact ⟨Finset.mem_insert_of_mem a, b, by omega⟩
    · have hoF : o ∈ F := by
        rcases Finset.mem_insert.1 ho with e | e
        · exact absurd e ov
        · exact e
      obtain ⟨par, dep, R⟩ := ih o hoF
      refine ⟨Function.update par v u, Function.update dep v (dep u + 1), ho, by rw [Function.update_of_ne ov]; exact R.zero, ?_⟩
      intro w hw hwo
      by_cases wv : w = v
      · subst wv
        have : u ≠ w := fun e => hv (e ▸ hu)
        simp [this, hu, h]
      · have hwF : w ∈ F := by
          rcases Finset.mem_insert.1 hw with e | e
          · exact absurd e wv
          · exact e
        obtain ⟨a, b, c⟩ := R.up w hwF hwo
        have : par w ≠ v := fun e => hv (e ▸ a)
        simp only [Function.update_of_ne wv, Function.update_of_ne this]
        exact ⟨Finset.mem_insert_of_mem a, b, c⟩

/-- `a` is an ancestor of `b` (or equal) -/
def Anc (F : Finset Cell) (o : Cell) (par : Cell → Cell) : Cell → Cell → Prop :=
  Relation.ReflTransGen (fun x y => y ∈ F ∧ y ≠ o ∧ par y = x)

variable {F : Finset Cell} {o : Cell} {par : Cell → Cell} {dep : Cell → ℕ}

lemma Rooted.anc (R : Rooted F o par dep) : ∀ n, ∀ b ∈ F, dep b = n → Anc F o par o b := by
  intro n
  induction n with
  | zero => intro b hb h; by_cases e : b = o
            · rw [e]; exact .refl
            · have := (R.up b hb e).2.2; omega
  | succ n ih =>
    intro b hb h
    by_cases e : b = o
    · rw [e]; exact .refl
    · obtain ⟨a, _, c⟩ := R.up b hb e
      exact (ih _ a (by omega)).tail ⟨hb, e, rfl⟩

lemma Rooted.anc' (R : Rooted F o par dep) {b : Cell} (hb : b ∈ F) : Anc F o par o b := R.anc _ b hb rfl

/-- a function with steps at most one -/
def Slow (h : Cell → ℤ) : Prop := ∀ u v, Nb u v → |h v - h u| ≤ 1

lemma slow_fd (s : Bool) : Slow (fd s) := by
  intro u v h; rcases nb_fd (s := s) h with e | e <;> rw [e] <;> simp

lemma slow_y : Slow (fun p => p.2) := by
  intro u v h; rw [abs_le]; unfold Nb at h; constructor <;> (show (_:ℤ) ≤ _) <;> beta_reduce <;> omega

lemma Slow.neg {h : Cell → ℤ} (H : Slow h) : Slow (fun p => -h p) := by
  intro u v huv
  have := H u v huv
  rw [abs_le] at *
  beta_reduce
  constructor <;> linarith [this.1, this.2]

/-- going down from `a` to `b` the function passes from `≤ c` to `≥ c+1` -/
lemma Rooted.cross_up (R : Rooted F o par dep) {h : Cell → ℤ} (H : Slow h) {a b : Cell} (hab : Anc F o par a b) (c : ℤ)
    (h1 : h a ≤ c) (h2 : c + 1 ≤ h b) :
    ∃ v ∈ F, v ≠ o ∧ Anc F o par a (par v) ∧ Anc F o par v b ∧ h (par v) = c ∧ h v = c + 1 := by
  induction hab with
  | refl => omega
  | @tail x y hx hy ih =>
    obtain ⟨yF, yo, yp⟩ := hy
    by_cases hc : c + 1 ≤ h x
    · obtain ⟨v, a1, a2, a3, a4, a5, a6⟩ := ih hc
      exact ⟨v, a1, a2, a3, a4.tail ⟨yF, yo, yp⟩, a5, a6⟩
    · have := H _ _ (R.up y yF yo).2.1
      rw [yp, abs_le] at this
      exact ⟨y, yF, yo, by rw [yp]; exact hx, .refl, by rw [yp]; omega, by omega⟩

lemma Rooted.cross_down (R : Rooted F o par dep) {h : Cell → ℤ} (H : Slow h) {a b : Cell} (hab : Anc F o par a b) (c : ℤ)
    (h1 : c + 1 ≤ h a) (h2 : h b ≤ c) :
    ∃ v ∈ F, v ≠ o ∧ Anc F o par a (par v) ∧ Anc F o par v b ∧ h (par v) = c + 1 ∧ h v = c := by
  obtain ⟨v, a1, a2, a3, a4, a5, a6⟩ := R.cross_up H.neg hab (-(c + 1)) (by linarith) (by linarith)
  exact ⟨v, a1, a2, a3, a4, by linarith, by linarith⟩

/-- two ancestors of the same cell are comparable -/
lemma anc_comp {a b t : Cell} (ha : Anc F o par a t) (hb : Anc F o par b t) : Anc F o par a b ∨ Anc F o par b a := by
  induction ha with
  | refl => exact Or.inr hb
  | @tail x y hx hy ih =>
    rcases Relation.ReflTransGen.cases_tail hb with e | ⟨w, hw, hw'⟩
    · subst e; exact Or.inl (hx.tail hy)
    · have : w = x := by rw [← hw'.2.2, ← hy.2.2]
      subst this; exact ih hw

/-- the edge above `v` crosses the level pair `c, c+1` of `h` -/
def Cr (par : Cell → Cell) (h : Cell → ℤ) (c : ℤ) (v : Cell) : Prop :=
  (h (par v) = c ∧ h v = c + 1) ∨ (h (par v) = c + 1 ∧ h v = c)

/-- **Exceptional cuts** (Lemma 3(b)). -/
theorem exceptional (hF : Grown F) {d1 d2 : ℤ} (D1 : Dfc true F d1) (D2 : Dfc false F d2) (C : Finset ℤ)
    (hC : ∀ r ∈ C, (∃ a ∈ F, a.2 ≤ r) ∧ (∃ b ∈ F, r < b.2) ∧
      ∃ q ∈ F, ∀ p, (p, r) ∈ F → (p, r + 1) ∈ F → |q.2 - r| < |q.1 - p|) : (C.card : ℤ) ≤ d1 + d2 := by
  classical
  obtain ⟨o, ho, homin⟩ := Finset.exists_min_image F (fun p => p.2) hF.nonempty
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image F (fun p => p.2) hF.nonempty
  obtain ⟨par, dep, R⟩ := hF.rooted o ho
  -- the selected edge of each cut
  have sel : ∀ r ∈ C, ∃ v ∈ F, v ≠ o ∧ Anc F o par v t ∧ par v ∈ F ∧ (par v).2 = r ∧ v.2 = r + 1 ∧ (par v).1 = v.1 := by
    intro r hr
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, _⟩ := hC r hr
    have h1 := homin a ha; have h2 := htmax b hb
    obtain ⟨v, v1, v2, _, v4, v5, v6⟩ := R.cross_up slow_y (R.anc' ht) r (by omega) (by omega)
    obtain ⟨p1, p2, _⟩ := R.up v v1 v2
    refine ⟨v, v1, v2, v4, p1, v5, v6, ?_⟩
    unfold Nb at p2; omega
  choose! e he1 he2 he3 he4 he5 he6 he7 using sel
  -- a second edge at the same level of one of the two functions
  have second : ∀ r ∈ C, ∃ s : Bool, ∃ v ∈ F, v ≠ o ∧ v ≠ e r ∧ Cr par (fd s) (fd s (par (e r))) v := by
    intro r hr
    obtain ⟨_, _, q, hq, hq'⟩ := hC r hr
    have hw := hq' (e r).1 (by
      have : ((e r).1, r) = par (e r) := Prod.ext (he7 r hr).symm (he5 r hr).symm
      rw [this]; exact he4 r hr) (by
      have : ((e r).1, r + 1) = e r := Prod.ext rfl (he6 r hr).symm
      rw [this]; exact he1 r hr)
    have E5 := he5 r hr; have E6 := he6 r hr; have E7 := he7 r hr
    have eval : ∀ s, fd s (e r) = fd s (par (e r)) + 1 := by intro s; unfold fd; cases s <;> simp <;> omega
    by_cases hd : Anc F o par (e r) q
    · -- `q` is beyond the edge
      have : ∃ s : Bool, fd s q ≤ fd s (par (e r)) := by
        rcases abs_cases (q.1 - (e r).1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (q.2 - r) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at hw
        · exact ⟨false, by unfold fd; simp; omega⟩
        · exact ⟨false, by unfold fd; simp; omega⟩
        · exact ⟨true, by unfold fd; simp; omega⟩
        · exact ⟨true, by unfold fd; simp; omega⟩
      obtain ⟨s, hs⟩ := this
      obtain ⟨v, v1, v2, v3, _, v5, v6⟩ := R.cross_down (slow_fd s) hd (fd s (par (e r))) (by rw [eval]) hs
      refine ⟨s, v, v1, v2, ?_, Or.inr ⟨v5, v6⟩⟩
      intro c; rw [c, eval] at v6; omega
    · have : ∃ s : Bool, fd s (par (e r)) + 1 ≤ fd s q := by
        rcases abs_cases (q.1 - (e r).1) with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (q.2 - r) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a, b] at hw
        · exact ⟨true, by unfold fd; simp; omega⟩
        · exact ⟨true, by unfold fd; simp; omega⟩
        · exact ⟨false, by unfold fd; simp; omega⟩
        · exact ⟨false, by unfold fd; simp; omega⟩
      obtain ⟨s, hs⟩ := this
      by_cases hr' : fd s o ≤ fd s (par (e r))
      · obtain ⟨v, v1, v2, _, v4, v5, v6⟩ := R.cross_up (slow_fd s) (R.anc' hq) _ hr' hs
        exact ⟨s, v, v1, v2, fun c => hd (c ▸ v4), Or.inl ⟨v5, v6⟩⟩
      · obtain ⟨v, v1, v2, _, _, v5, v6⟩ := R.cross_down (slow_fd s) (R.anc' (he4 r hr)) (fd s (par (e r))) (by omega) le_rfl
        refine ⟨s, v, v1, v2, ?_, Or.inr ⟨v5, v6⟩⟩
        intro c; rw [c, eval] at v6; omega
  choose! S hS using second
  -- count for one function
  have count : ∀ s : Bool, ∀ d, Dfc s F d → ((C.filter (fun r => S r = s)).card : ℤ) ≤ d := by
    intro s d ⟨lo, hi, Rg, hd⟩
    set Cs := C.filter (fun r => S r = s) with hCs
    have up : ∀ r ∈ C, fd s (e r) = fd s (par (e r)) + 1 := by
      intro r hr
      have E5 := he5 r hr; have E6 := he6 r hr; have E7 := he7 r hr
      unfold fd; cases s <;> simp <;> omega
    have free : ∀ a ∈ Finset.Ico lo hi, ∃ v ∈ F, v ≠ o ∧ Cr par (fd s) a v ∧ ∀ r ∈ Cs, v ≠ e r := by
      intro a ha
      rw [Finset.mem_Ico] at ha
      obtain ⟨pl, hpl, el⟩ := Rg.lo_mem; obtain ⟨ph, hph, eh⟩ := Rg.hi_mem
      have base : ∃ v ∈ F, v ≠ o ∧ Cr par (fd s) a v := by
        by_cases c : fd s o ≤ a
        · obtain ⟨v, v1, v2, _, _, v5, v6⟩ := R.cross_up (slow_fd s) (R.anc' hph) a c (by omega)
          exact ⟨v, v1, v2, Or.inl ⟨v5, v6⟩⟩
        · obtain ⟨v, v1, v2, _, _, v5, v6⟩ := R.cross_down (slow_fd s) (R.anc' hpl) a (by omega) (by omega)
          exact ⟨v, v1, v2, Or.inr ⟨v5, v6⟩⟩
      obtain ⟨v0, a1, a2, a3⟩ := base
      by_cases c0 : ∀ r ∈ Cs, v0 ≠ e r
      · exact ⟨v0, a1, a2, a3, c0⟩
      push Not at c0
      obtain ⟨r0, hr0, e0⟩ := c0
      have hr0' := (Finset.mem_filter.1 hr0)
      have lev : ∀ r ∈ C, Cr par (fd s) a (e r) → fd s (par (e r)) = a := by
        intro r hr h; have := up r hr; rcases h with h | h <;> omega
      have l0 := lev r0 hr0'.1 (e0 ▸ a3)
      obtain ⟨v1, b1, b2, b3, b4⟩ := hS r0 hr0'.1
      rw [hr0'.2, l0] at b4
      by_cases c1 : ∀ r ∈ Cs, v1 ≠ e r
      · exact ⟨v1, b1, b2, b4, c1⟩
      push Not at c1
      obtain ⟨r1, hr1, e1⟩ := c1
      have hr1' := (Finset.mem_filter.1 hr1)
      have l1 := lev r1 hr1'.1 (e1 ▸ b4)
      -- two selected edges of the same level: a crossing in the other direction lies between them
      have two : ∀ r ∈ C, ∀ r' ∈ C, e r ≠ e r' → fd s (par (e r)) = a → fd s (par (e r')) = a → Anc F o par (e r) (e r') →
          ∃ v ∈ F, v ≠ o ∧ fd s (par v) = a + 1 ∧ fd s v = a := by
        intro r hr r' hr' hne f1 f2 han
        rcases Relation.ReflTransGen.cases_tail han with x | ⟨w, hw, hw'⟩
        · exact absurd x.symm hne
        · rw [← hw'.2.2] at hw
          obtain ⟨v, v1, v2, _, _, v5, v6⟩ := R.cross_down (slow_fd s) hw a (by rw [up r hr, f1]) (by rw [f2])
          exact ⟨v, v1, v2, v5, v6⟩
      have hne : e r0 ≠ e r1 := by rw [← e1]; exact fun c => b3 c.symm
      have : ∃ v ∈ F, v ≠ o ∧ fd s (par v) = a + 1 ∧ fd s v = a := by
        rcases anc_comp (he3 r0 hr0'.1) (he3 r1 hr1'.1) with h | h
        · exact two r0 hr0'.1 r1 hr1'.1 hne l0 l1 h
        · exact two r1 hr1'.1 r0 hr0'.1 hne.symm l1 l0 h
      obtain ⟨v, v1, v2, v3, v4⟩ := this
      refine ⟨v, v1, v2, Or.inr ⟨v3, v4⟩, ?_⟩
      intro r hr c
      have := up r (Finset.mem_filter.1 hr).1
      rw [← c] at this; omega
    choose! w w1 w2 w3 w4 using free
    -- all these edges are different
    have dj : Disjoint (Cs.image e) ((Finset.Ico lo hi).image w) := by
      rw [Finset.disjoint_left]; intro x hx hx'
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨a, ha, h⟩ := Finset.mem_image.1 hx'
      exact w4 a ha r hr h
    have sub : Cs.image e ∪ (Finset.Ico lo hi).image w ⊆ F.erase o := by
      intro x hx
      rw [Finset.mem_erase]
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
        have := (Finset.mem_filter.1 hr).1
        exact ⟨he2 r this, he1 r this⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨w2 a ha, w1 a ha⟩
    have k1 : (Cs.image e).card = Cs.card := by
      apply Finset.card_image_of_injOn
      intro r hr r' hr' h
      have a1 := he6 r (Finset.mem_filter.1 hr).1; have a2 := he6 r' (Finset.mem_filter.1 hr').1
      rw [h] at a1; omega
    have k2 : ((Finset.Ico lo hi).image w).card = (Finset.Ico lo hi).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb h
      have a1 := w3 a ha; have a2 := w3 b hb
      rw [h] at a1; unfold Cr at a1 a2; omega
    have k3 := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dj, k1, k2, Int.card_Ico, Finset.card_erase_of_mem ho] at k3
    have pos : 0 < F.card := Finset.card_pos.2 ⟨o, ho⟩
    omega
  have c1 := count true d1 D1; have c2 := count false d2 D2
  have split : (C.filter (fun r => S r = true)).card + (C.filter (fun r => S r = false)).card = C.card := by
    have := Finset.card_filter_add_card_filter_not (s := C) (fun r => S r = true)
    simpa using this
  have : ((C.filter (fun r => S r = true)).card : ℤ) + (C.filter (fun r => S r = false)).card = C.card := by exact_mod_cast split
  linarith

end WF
