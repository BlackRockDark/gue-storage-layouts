import LB.Cells

/-! Case 2 of the lower bound: in each half one component covers the whole outer column. -/

namespace LB

open Gue Finset

/-- the graph of steps satisfying a symmetric relation `R` -/
def stepG (R : Cell → Cell → Prop) (hs : ∀ a b, R a b → R b a) (hr : ∀ a b, R a b → Adj a b) :
    SimpleGraph Cell where
  Adj := R
  symm := ⟨fun a b h => hs a b h⟩
  loopless := ⟨fun a h => by have := hr _ _ h; unfold Adj Gue.dist at this; omega⟩

section walks
variable {G : SimpleGraph Cell}

/-- horizontal and vertical steps -/
def hor : {p q : Cell} → G.Walk p q → ℕ
  | _, _, .nil => 0
  | p, _, .cons (v := v) _ w => (if p.1 = v.1 then 1 else 0) + hor w

def ver : {p q : Cell} → G.Walk p q → ℕ
  | _, _, .nil => 0
  | p, _, .cons (v := v) _ w => (if p.1 = v.1 then 0 else 1) + ver w

lemma hor_add_ver {p q : Cell} (w : G.Walk p q) : hor w + ver w = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [hor, ver, SimpleGraph.Walk.length_cons]; split_ifs <;> omega

lemma ends (hG : ∀ a b, G.Adj a b → Adj a b) {p q : Cell} (w : G.Walk p q) :
    |(p.2 : ℤ) - q.2| ≤ hor w ∧ |(p.1 : ℤ) - q.1| ≤ ver w := by
  induction w with
  | nil => simp [hor, ver]
  | @cons a b c h w ih =>
    have := adj_iff.1 (hG _ _ h)
    obtain ⟨i1, i2⟩ := ih
    rw [abs_le] at i1 i2 ⊢
    rw [abs_le]
    simp only [hor, ver]
    split_ifs <;> push_cast <;> omega

lemma through (hG : ∀ a b, G.Adj a b → Adj a b) {p q : Cell} (w : G.Walk p q) :
    ∀ c ∈ w.support, |(p.2 : ℤ) - c.2| + |(c.2 : ℤ) - q.2| ≤ hor w ∧
      |(p.1 : ℤ) - c.1| + |(c.1 : ℤ) - q.1| ≤ ver w := by
  induction w with
  | nil => intro c hc; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc; subst hc
           simp [hor, ver]
  | @cons a b c h w ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := ends hG (SimpleGraph.Walk.cons h w)
      simpa using this
    · have h1 := adj_iff.1 (hG _ _ h)
      obtain ⟨i1, i2⟩ := ih x hx
      have t1 := abs_sub_abs_le_abs_sub ((a.2 : ℤ) - x.2) (b.2 - x.2)
      have t2 := abs_sub_abs_le_abs_sub ((a.1 : ℤ) - x.1) (b.1 - x.1)
      have e1 : (a.2 : ℤ) - x.2 - (b.2 - x.2) = a.2 - b.2 := by ring
      have e2 : (a.1 : ℤ) - x.1 - (b.1 - x.1) = a.1 - b.1 := by ring
      rw [e1] at t1
      rw [e2] at t2
      have f1 : |(a.2 : ℤ) - b.2| = if a.1 = b.1 then 1 else 0 := by
        split_ifs
        · rcases abs_cases ((a.2 : ℤ) - b.2) with h | h <;> omega
        · rcases abs_cases ((a.2 : ℤ) - b.2) with h | h <;> omega
      have f2 : |(a.1 : ℤ) - b.1| = if a.1 = b.1 then 0 else 1 := by
        split_ifs
        · rcases abs_cases ((a.1 : ℤ) - b.1) with h | h <;> omega
        · rcases abs_cases ((a.1 : ℤ) - b.1) with h | h <;> omega
      rw [f1] at t1
      rw [f2] at t2
      simp only [hor, ver]
      split_ifs at * <;> push_cast <;> constructor <;> linarith

lemma columns (hG : ∀ a b, G.Adj a b → Adj a b) {p q : Cell} (w : G.Walk p q) (j : ℤ)
    (h1 : p.2 ≤ j) (h2 : j ≤ q.2) : ∃ c ∈ w.support, (c.2 : ℤ) = j := by
  induction w with
  | @nil a => exact ⟨a, by simp, by omega⟩
  | @cons a b c h w ih =>
    have := adj_iff.1 (hG _ _ h)
    by_cases hj : (a.2 : ℤ) = j
    · exact ⟨a, by simp, hj⟩
    · obtain ⟨x, hx, e⟩ := ih (by omega) h2
      exact ⟨x, by simp [hx], e⟩

lemma support_of (P : Cell → Prop) (hP : ∀ a b, G.Adj a b → P b) {p q : Cell} (w : G.Walk p q)
    (hp : P p) : ∀ c ∈ w.support, P c := by
  induction w with
  | nil => intro c hc; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
           exact hc ▸ hp
  | @cons a b c h w ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hp
    · exact ih (hP _ _ h) x hx

lemma of_refl {R : Cell → Cell → Prop} (hs : ∀ a b, R a b → R b a) (hr : ∀ a b, R a b → Adj a b)
    {p q : Cell} (h : Relation.ReflTransGen R p q) : (stepG R hs hr).Reachable p q := by
  induction h with
  | refl => exact .refl _
  | @tail b c _ h2 ih => exact ih.trans (SimpleGraph.Adj.reachable (show (stepG R hs hr).Adj b c from h2))

end walks

/-- The path `P_i` in one half, with `t = h_i` and `E = E_i`. -/
lemma half_path {k H : ℕ} {S : Finset Cell} (h : Net k H S) (hH : 1 ≤ H) {p q : Cell} (hp : p ∈ S)
    (hpq : Half k S p q) (h1 : (p.1 : ℤ) - U k p ≤ 1) (h2 : (H : ℤ) ≤ q.1 + U k q) :
    ∃ A ⊆ S, A.Nonempty ∧ ∃ t E : ℤ, 0 ≤ E ∧ (A.card : ℤ) = H - 2 * t + E ∧
      ∀ c ∈ A, lf k c = lf k p ∧ t ≤ U k c ∧ t - E ≤ c.1 - 1 ∧ t - E ≤ H - c.1 := by
  classical
  let R : Cell → Cell → Prop := fun a b => (a ∈ S ∧ b ∈ S ∧ Adj a b) ∧ lf k a = lf k b
  have hs : ∀ a b, R a b → R b a := fun a b h => ⟨⟨h.1.2.1, h.1.1, adj_symm h.1.2.2⟩, h.2.symm⟩
  have hr : ∀ a b, R a b → Adj a b := fun a b h => h.1.2.2
  obtain ⟨w, hw⟩ := (of_refl (R := R) hs hr hpq).exists_isPath
  have hS : ∀ c ∈ w.support, c ∈ S := support_of (· ∈ S) (fun a b (h : R a b) => h.1.2.1) w hp
  have hL : ∀ {a b : Cell} (w : (stepG R hs hr).Walk a b), ∀ c ∈ w.support, lf k c = lf k a := by
    intro a b w
    induction w with
    | nil => intro c hc; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc; rw [hc]
    | @cons a b c h w ih =>
      intro x hx
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact (ih x hx).trans h.2.symm
  set A := w.support.toFinset with hA
  have hcard : A.card = w.length + 1 := by
    rw [hA, List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support]
  have hpA : p ∈ A := by rw [hA, List.mem_toFinset]; exact w.start_mem_support
  obtain ⟨x, hx, hmin⟩ := exists_min_image A (U k) ⟨p, hpA⟩
  have hxw := List.mem_toFinset.1 hx
  have tx := (through hr w x hxw).1
  have hq := w.end_mem_support
  have hv := hor_add_ver w
  -- horizontal steps
  have hh : U k p - U k x + (U k q - U k x) ≤ hor w := by
    have l1 := lf_eq.1 (hL w x hxw)
    have l2 := lf_eq.1 (hL w q hq)
    have a1 := le_abs_self ((p.2 : ℤ) - x.2)
    have a2 := neg_abs_le ((p.2 : ℤ) - x.2)
    have a3 := le_abs_self ((x.2 : ℤ) - q.2)
    have a4 := neg_abs_le ((x.2 : ℤ) - q.2)
    unfold U
    split_ifs <;> omega
  have hvert : ∀ c ∈ w.support, (c.1 : ℤ) - p.1 ≤ ver w ∧ (q.1 : ℤ) - c.1 ≤ ver w := by
    intro c hc
    have := (through hr w c hc).2
    have a1 := le_abs_self ((p.1 : ℤ) - c.1)
    have a2 := neg_abs_le ((p.1 : ℤ) - c.1)
    have a3 := le_abs_self ((c.1 : ℤ) - q.1)
    have a4 := neg_abs_le ((c.1 : ℤ) - q.1)
    omega
  have hp1 := h.mem hp
  refine ⟨A, fun c hc => hS c (List.mem_toFinset.1 hc), ⟨p, hpA⟩, U k x,
    (A.card : ℤ) - H + 2 * U k x, ?_, by ring, ?_⟩
  · have := hvert p w.start_mem_support
    omega
  · intro c hc
    have hc' := List.mem_toFinset.1 hc
    have a1 := hvert c hc'
    have a2 := hmin c hc
    have a3 := hmin p hpA
    have a4 := hmin q (List.mem_toFinset.2 hq)
    exact ⟨hL w c hc', a2, by omega, by omega⟩

/-- The connecting path `Q`. -/
lemma connecting {k H : ℕ} {S : Finset Cell} (h : Net k H S) {A B : Finset Cell} (hA : A ⊆ S)
    (hB : B ⊆ S) (nA : A.Nonempty) (nB : B.Nonempty) (hd : Disjoint A B) :
    ∃ G : SimpleGraph Cell, (∀ a b, G.Adj a b → Adj a b) ∧ ∃ a ∈ A, ∃ z ∈ B, ∃ w : G.Walk a z,
      (∀ c ∈ w.support, c ∈ S) ∧ w.length ≤ (w.support.toFinset \ (A ∪ B)).card + 1 := by
  classical
  let R : Cell → Cell → Prop := fun a b => a ∈ S ∧ b ∈ S ∧ Adj a b
  have hs : ∀ a b, R a b → R b a := fun a b h => ⟨h.2.1, h.1, adj_symm h.2.2⟩
  have hr : ∀ a b, R a b → Adj a b := fun a b h => h.2.2
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ z ∈ B, ∃ w : (stepG R hs hr).Walk a z, w.length = n
  have hP : ∃ n, P n := by
    obtain ⟨a, ha⟩ := nA
    obtain ⟨z, hz⟩ := nB
    obtain ⟨w⟩ := of_refl (R := R) hs hr (h.conn a (hA ha) z (hB hz))
    exact ⟨_, a, ha, z, hz, w, rfl⟩
  obtain ⟨a, ha, z, hz, w0, hw0⟩ := Nat.find_spec hP
  have hmin : ∀ a' ∈ A, ∀ z' ∈ B, ∀ w : (stepG R hs hr).Walk a' z', Nat.find hP ≤ w.length :=
    fun a' ha' z' hz' w => Nat.find_min' hP ⟨a', ha', z', hz', w, rfl⟩
  set w := w0.bypass with hw
  have hpath : w.IsPath := w0.bypass_isPath
  have hlen : w.length = Nat.find hP :=
    le_antisymm (hw0 ▸ w0.length_bypass_le_length) (hmin a ha z hz w)
  refine ⟨_, hr, a, ha, z, hz, w, support_of (· ∈ S) (fun a b (h : R a b) => h.2.1) w (hA ha), ?_⟩
  have hsub : (w.support.toFinset.erase a).erase z ⊆ w.support.toFinset \ (A ∪ B) := by
    intro c hc
    rw [mem_erase, mem_erase] at hc
    obtain ⟨hcz, hca, hcs⟩ := hc
    have hcs' := List.mem_toFinset.1 hcs
    have hl := congrArg SimpleGraph.Walk.length (w.take_spec hcs')
    rw [SimpleGraph.Walk.length_append] at hl
    rw [mem_sdiff, mem_union]
    refine ⟨hcs, ?_⟩
    rintro (hcA | hcB)
    · have := hmin c hcA z hz (w.dropUntil c hcs')
      exact hca (SimpleGraph.Walk.eq_of_length_eq_zero (p := w.takeUntil c hcs') (by omega)).symm
    · have := hmin a ha c hcB (w.takeUntil c hcs')
      exact hcz (SimpleGraph.Walk.eq_of_length_eq_zero (p := w.dropUntil c hcs') (by omega))
  have h1 := card_le_card hsub
  have h2 : w.support.toFinset.card = w.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, SimpleGraph.Walk.length_support]
  have h3 := pred_card_le_card_erase (s := w.support.toFinset) (a := a)
  have h4 := pred_card_le_card_erase (s := w.support.toFinset.erase a) (a := z)
  omega

end LB
