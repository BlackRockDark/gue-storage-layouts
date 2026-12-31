import WF.Near
import LB.Quartet

/-! Four corners, the bound for a tree, and the way from covers to trees. -/

namespace WF
open Finset Relation
open scoped Classical

/-! ### Two disjoint joins among four points -/

def sy (e : Edge) : Sym2 Cell := s(e.1, tip e)

lemma sy_ends {e : Edge} {u v : Cell} (h : sy e = s(u, v)) : Ends e u v := by
  unfold sy at h; rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

lemma ends_sy {e : Edge} {u v : Cell} (h : Ends e u v) : sy e = s(u, v) := by
  unfold sy; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

lemma to_LB {F : Finset Edge} {a b : Cell} (h : Joins F a b) : LB.Joins (F.image sy) a b :=
  ReflTransGen.mono (fun _ _ ⟨e, he, hE⟩ => mem_image.2 ⟨e, he, ends_sy hE⟩) _ _ h

lemma of_LB {T : Finset Edge} {F : Finset (Sym2 Cell)} (hF : F ⊆ T.image sy) {a b : Cell} (h : LB.Joins F a b) : Joins (T.filter (fun e => sy e ∈ F)) a b := by
  refine ReflTransGen.mono (fun u v h => ?_) _ _ h
  obtain ⟨e, he, h2⟩ := mem_image.1 (hF h)
  exact ⟨e, mem_filter.2 ⟨he, h2 ▸ h⟩, sy_ends h2⟩

theorem quartet {T : Finset Edge} {p q x y : Cell} (h1 : Joins T p q) (h2 : Joins T x p) (h3 : Joins T y p) :
    ∃ F₁ F₂ : Finset Edge, F₁ ⊆ T ∧ F₂ ⊆ T ∧ Disjoint F₁ F₂ ∧ ((Joins F₁ p q ∧ Joins F₂ x y) ∨ (Joins F₁ p x ∧ Joins F₂ y q) ∨ (Joins F₁ p y ∧ Joins F₂ x q)) := by
  obtain ⟨G₁, s1, G₂, s2, d, h⟩ := LB.quartet (to_LB h1) (to_LB h2) (to_LB h3)
  refine ⟨T.filter (fun e => sy e ∈ G₁), T.filter (fun e => sy e ∈ G₂), filter_subset _ _, filter_subset _ _, ?_, ?_⟩
  · rw [disjoint_left]; intro e h1 h2
    exact (disjoint_left.1 d) (mem_filter.1 h1).2 (mem_filter.1 h2).2
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨of_LB s1 a, of_LB s2 b⟩
    · exact Or.inr (Or.inl ⟨of_LB s1 a, of_LB s2 b⟩)
    · exact Or.inr (Or.inr ⟨of_LB s1 a, of_LB s2 b⟩)

variable {k : ℕ} {m n e : ℤ} {S : Finset Cell} {T : Finset Edge}

/-- **The bound for a tree with at most two edges at every cut.** -/
theorem tree_bound (t : Tree k m n S T) (hm : m = 4 * k + 2 + e) (he : 1 ≤ e) (ek : 2 * e ≤ k) (hmn : m ≤ n)
    (hR : 2 * k + 1 ≤ (T.card : ℤ) + 1 - (2 * n + 2 * k + 2 * e) → e * (n - 4 * k - 2 + k) ≤ (2 * k + 1) * (T.card + 1 - (2 * n + 2 * k + 2 * e))) :
    e * (n - 4 * k - 2 + k) ≤ (2 * k + 1) * (T.card + 1 - (2 * n + 2 * k + 2 * e)) := by
  obtain ⟨w₁, m1, d1⟩ := t.cov 0 0 le_rfl (by omega) le_rfl (by omega)
  obtain ⟨w₂, m2, d2⟩ := t.cov (m - 1) 0 (by omega) (by omega) le_rfl (by omega)
  obtain ⟨v₁, m3, d3⟩ := t.cov 0 (n - 1) le_rfl (by omega) (by omega) (by omega)
  obtain ⟨v₂, m4, d4⟩ := t.cov (m - 1) (n - 1) (by omega) (by omega) (by omega) (by omega)
  have co : Corners k m n S w₁ w₂ v₁ v₂ := by
    refine ⟨m1, m2, m3, m4, ?_, ?_, ?_, ?_⟩
    · have := le_abs_self (w₁.1 - 0); have := le_abs_self (w₁.2 - 0); omega
    · have := neg_abs_le (w₂.1 - (m - 1)); have := le_abs_self (w₂.2 - 0); omega
    · have := le_abs_self (v₁.1 - 0); have := neg_abs_le (v₁.2 - (n - 1)); omega
    · have := neg_abs_le (v₂.1 - (m - 1)); have := neg_abs_le (v₂.2 - (n - 1)); omega
  have nw : w₁ ≠ w₂ := by rintro rfl; have := co.da; have := co.db; have := t.bd _ m1; omega
  have nv : v₁ ≠ v₂ := by rintro rfl; have := co.dc; have := co.dd; have := t.bd _ m3; omega
  obtain ⟨a, ja, ha⟩ : ∃ a : ℤ, Joins (Le a T) w₁ w₂ ∧ ¬ Joins (Le (a - 1) T) w₁ w₂ := by
    obtain ⟨a, h1, h2⟩ := Int.exists_least_of_bdd (P := fun a => Joins (Le a T) w₁ w₂)
      ⟨0, fun z hz => by have := joins_le_row' hz nw; have := t.bd _ m1; omega⟩
      ⟨n - 1, (t.conn _ m1 _ m2).mono (fun f hf => mem_Le.2 ⟨hf, by have := t.bd _ (t.ends f hf).2; omega⟩)⟩
    exact ⟨a, h1, fun h => by have := h2 _ h; omega⟩
  obtain ⟨b, jb, hb⟩ : ∃ b : ℤ, Joins (Ge b T) v₁ v₂ ∧ ¬ Joins (Ge (b + 1) T) v₁ v₂ := by
    obtain ⟨b, h1, h2⟩ := Int.exists_greatest_of_bdd (P := fun b => Joins (Ge b T) v₁ v₂)
      ⟨n - 1, fun z hz => by have := joins_ge_row' hz nv; have := t.bd _ m3; omega⟩
      ⟨0, (t.conn _ m3 _ m4).mono (fun f hf => mem_Ge.2 ⟨hf, by have := t.bd _ (t.ends f hf).1; omega⟩)⟩
    exact ⟨b, h1, fun h => by have := h2 _ h; omega⟩
  by_cases ab : a < b
  · obtain ⟨A, rfl, rfl⟩ := exists_arc t hm he ek ab co ja jb ha hb
    by_cases hz : 2 * (k : ℤ) + 1 < A.b - A.a
    · exact A.far hz
    · exact A.near (by omega) (by omega)
  push Not at ab
  obtain ⟨P, Q, sP, sQ, dis, h⟩ := quartet (t.conn _ m1 _ m2) (t.conn _ m3 _ m1) (t.conn _ m4 _ m1)
  rcases h with ⟨j1, j2⟩ | ⟨j1, j2⟩ | ⟨j1, j2⟩
  · refine hR ?_
    have l1 := arch j1 (joins_le_row' ja nw) (joins_le_row' ja.symm nw.symm) (fun h => ha (h.mono (Le_mono' _ sP)))
    have l2 := arch (j2.flip n) (a := n - 1 - b) (by have := joins_ge_row' jb nv; simp only [fl]; omega) (by have := joins_ge_row' jb.symm nv.symm; simp only [fl]; omega)
      (fun h => by
        rw [Le_flip, Joins.flip_iff, show n - 1 - (n - 1 - b - 1) = b + 1 by ring] at h
        exact hb (h.mono (Ge_mono' _ sQ)))
    rw [card_flip] at l2
    simp only [fl] at l2
    have c := card_le_card (union_subset sP sQ)
    rw [card_union_of_disjoint dis] at c
    have := co.da; have := co.db; have := co.dc; have := co.dd
    omega
  · have := lr t hm (d' := n - 4 * k - 2) (by ring) he (by omega) (by omega) co ⟨sP, sQ, dis, Or.inl ⟨j1, j2.symm⟩⟩
    exact this
  · have := lr t hm (d' := n - 4 * k - 2) (by ring) he (by omega) (by omega) co ⟨sP, sQ, dis, Or.inr ⟨j1, j2.symm⟩⟩
    exact this

/-! ### From covers to trees -/

theorem tree_of_cov {k m n : ℕ} {S : Finset Cell} (h : Cov k m n S) (two : ∀ r : ℤ, (cut S r).card ≤ 2) :
    ∃ S' T, Tree k m n S' T ∧ S'.card = S.card := by
  set g : Cell → Cell := fun p => (p.1 - 1, p.2 - 1) with hg
  have ginj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [hg, Prod.mk.injEq] at h ⊢; omega
  set S' := S.image g with hS'
  have mS : ∀ p : Cell, p ∈ S' ↔ (p.1 + 1, p.2 + 1) ∈ S := by
    intro p; rw [hS', mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩; simpa [hg] using hq
    · intro h; exact ⟨_, h, by simp [hg]⟩
  set E : Finset Edge := (S' ×ˢ univ).filter (fun f => tip f ∈ S') with hE
  have mE : ∀ f : Edge, f ∈ E ↔ f.1 ∈ S' ∧ tip f ∈ S' := fun f => by simp [hE]
  obtain ⟨T, sT, acy, sp⟩ := spanning E
  refine ⟨S', T, ⟨?_, ?_, fun f hf => (mE f).1 (sT hf), ?_, acy, ?_⟩, card_image_of_injective _ ginj⟩
  · intro p hp
    have := mem_rect.1 (h.sub ((mS p).1 hp)); simp only at this; omega
  · intro x y x0 x1 y0 y1
    obtain ⟨p, hp, hd⟩ := h.cover (x + 1, y + 1) (mem_rect.2 ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega⟩)
    refine ⟨g p, mem_image_of_mem _ hp, ?_⟩
    unfold ds at hd; simp only [hg] at hd ⊢
    rw [show p.1 - 1 - x = p.1 - (x + 1) by ring, show p.2 - 1 - y = p.2 - (y + 1) by ring]; exact hd
  · intro p hp q hq
    have key : ∀ q, ReflTransGen (StepIn S) (p.1 + 1, p.2 + 1) q → Joins T p (g q) := by
      intro q hq
      induction hq with
      | refl => simp only [hg, add_sub_cancel_right]; exact .refl _ _
      | @tail c d _ hcd ih =>
        obtain ⟨hc, hd, hn⟩ := hcd
        have hc' := mem_image_of_mem g hc
        have hd' := mem_image_of_mem g hd
        refine ih.trans ?_
        have use : ∀ f : Edge, Ends f (g c) (g d) → Joins T (g c) (g d) := by
          intro f hf
          have := sp f ((mE f).2 ((hf.in_iff (· ∈ S')).2 ⟨hc', hd'⟩))
          rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact this
          · rw [h1, h2]; exact this.symm
        obtain ⟨c1, c2⟩ := c
        obtain ⟨d1, d2⟩ := d
        simp only [Nb] at hn
        rcases hn with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · exact use (g (d1, d2), false) (Or.inr ⟨rfl, by simp [tip, hg]; omega⟩)
        · exact use (g (c1, c2), false) (Or.inl ⟨rfl, by simp [tip, hg]; omega⟩)
        · exact use (g (d1, d2), true) (Or.inr ⟨rfl, by simp [tip, hg]; omega⟩)
        · exact use (g (c1, c2), true) (Or.inl ⟨rfl, by simp [tip, hg]; omega⟩)
    have := key _ (h.conn _ ((mS p).1 hp) _ ((mS q).1 hq))
    simpa [hg] using this
  · intro r
    have h1 : (T.filter (fun f => f.2 = false ∧ f.1.2 = r)).card ≤ (cut S (r + 1)).card := by
      refine card_le_card_of_injOn (fun f => f.1.1 + 1) ?_ ?_
      · rintro ⟨⟨x, y⟩, b⟩ hf
        simp only [coe_filter, Set.mem_ofPred_eq] at hf
        obtain ⟨hf, rfl, rfl⟩ := hf
        have := (mE _).1 (sT hf)
        rw [mS, mS] at this
        exact mem_coe.2 (mem_cut.2 this)
      · rintro ⟨⟨x, y⟩, b⟩ hf ⟨⟨x', y'⟩, b'⟩ hf' he
        simp only [coe_filter, Set.mem_ofPred_eq] at hf hf'
        obtain ⟨-, rfl, rfl⟩ := hf
        obtain ⟨-, rfl, rfl⟩ := hf'
        simp only at he ⊢
        have : x = x' := by omega
        rw [this]
    have := two (r + 1)
    unfold vr; omega

end WF
