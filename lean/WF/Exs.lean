import WF.Upper

/-! The excess of a tree with many horizontal and many vertical edges (compare the lemma on the excess in Section A.3). -/

namespace WF
open Finset Relation
open scoped Classical

/-- lower and upper end of an edge for `x+y` (`s = true`) and `y-x` (`s = false`) -/
def lo (s : Bool) (e : Edge) : Cell := if s ∨ e.2 = false then e.1 else tip e
def hi (s : Bool) (e : Edge) : Cell := if s ∨ e.2 = false then tip e else e.1

lemma fd_hi (s : Bool) (e : Edge) : fd s (hi s e) = fd s (lo s e) + 1 := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases s <;> cases b <;> simp [fd, lo, hi, tip] <;> ring

lemma ends_lo (s : Bool) (e : Edge) : Ends e (lo s e) (hi s e) := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  cases s <;> cases b <;> simp [lo, hi, Ends]

lemma ends_eq {s : Bool} {e : Edge} {u v : Cell} (h : Ends e u v) (hl : fd s u < fd s v) : u = lo s e ∧ v = hi s e := by
  have h1 := ends_lo s e
  have h2 := fd_hi s e
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact ⟨h3.trans h5.symm, h4.trans h6.symm⟩
  · rw [h3, h4, ← h5, ← h6] at hl; omega
  · rw [h3, h4, ← h5, ← h6] at hl; omega
  · exact ⟨h4.trans h6.symm, h3.trans h5.symm⟩

/-- the edge `e` is crossed upwards on the way from `p` to `q` -/
def Upw (F : Finset Edge) (s : Bool) (p q : Cell) (e : Edge) : Prop := Joins (F.erase e) p (lo s e) ∧ Joins (F.erase e) (hi s e) q

lemma upw_exists {F : Finset Edge} (hF : Acy F) (s : Bool) {p q : Cell} (h : Joins F p q) {c : ℤ} (h1 : fd s p ≤ c) (h2 : c < fd s q) :
    ∃ e ∈ F, Upw F s p q e ∧ fd s (lo s e) = c := by
  obtain ⟨e, he, u, v, hE, hu, hv, hj⟩ := exit (hF.pth h) (fun z => fd s z ≤ c) h1 (by simpa using h2)
  push Not at hv
  obtain ⟨rfl, rfl⟩ := ends_eq (s := s) hE (by omega)
  have heF : e ∈ F := (mem_filter.1 he).1
  have hn := (mem_filter.1 he).2
  have hpu : Joins (F.erase e) p (lo s e) := by
    refine hj.mono (fun f hf => mem_erase.2 ⟨?_, (mem_filter.1 (In_sub _ _ hf)).1⟩)
    rintro rfl
    have := ((hE.in_iff (fun z => fd s z ≤ c)).1 (mem_In.1 hf).2).2
    omega
  refine ⟨e, heF, ⟨hpu, ?_⟩, by have := fd_hi s e; omega⟩
  rw [← insert_erase heF] at h
  rcases use_edge h with h | ⟨u, v, h3, h4, h5⟩
  · exact absurd h hn
  · rcases h3 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rcases ends_lo s e with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · rw [h9, ← h7]; exact h5
    · exact absurd (hpu.trans (by rw [h9, ← h7]; exact h5)) hn
    · exact absurd (hpu.trans (by rw [h8, ← h6]; exact h5)) hn
    · rw [h8, ← h6]; exact h5

lemma upw_card {F : Finset Edge} (hF : Acy F) (s : Bool) {p q : Cell} (h : Joins F p q) :
    fd s q - fd s p ≤ (F.filter (Upw F s p q)).card := by
  have : Ico (fd s p) (fd s q) ⊆ (F.filter (Upw F s p q)).image (fun e => fd s (lo s e)) := by
    intro c hc
    rw [mem_Ico] at hc
    obtain ⟨e, he, hu, hh⟩ := upw_exists hF s h hc.1 hc.2
    exact mem_image.2 ⟨e, mem_filter.2 ⟨he, hu⟩, hh⟩
  have := (card_le_card this).trans card_image_le
  rw [Int.card_Ico] at this; omega

/-- a vertical and a horizontal edge cannot both be used by both paths -/
lemma upw_mixed {F : Finset Edge} (hF : Acy F) {p q p' q' : Cell} {e h : Edge} (he : e ∈ F) (hh : h ∈ F) (be : e.2 = false) (bh : h.2 = true)
    (e1 : Upw F true p q e) (e2 : Upw F false p' q' e) (h1 : Upw F true p q h) (h2 : Upw F false p' q' h) : False := by
  have hne : h ≠ e := by rintro rfl; rw [be] at bh; exact Bool.noConfusion bh
  simp only [Upw, lo, hi, be, bh, ite_true, true_or, or_true, Bool.false_eq_true, false_or, Bool.true_eq_false, ite_false] at e1 e2 h1 h2
  have hhe : h ∈ F.erase e := mem_erase.2 ⟨hne, hh⟩
  have hs : (F.erase e).erase h ⊆ F.erase h := erase_subset_erase _ (erase_subset _ _)
  have hs' : (F.erase e).erase h ⊆ F.erase e := erase_subset _ _
  have key : ∀ a b : Cell, Joins (F.erase e) a b → ¬ Joins (F.erase h) a b → Joins (F.erase e) a h.1 := by
    intro a b hj hn
    rw [← insert_erase hhe] at hj
    rcases use_edge hj with hj | ⟨u, v, hE, h4, -⟩
    · exact absurd (hj.mono hs) hn
    · rcases hE with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact h4.mono hs'
      · exact (h4.mono hs').trans (Joins.edge' hhe).symm
  have n := hF h hh
  have a1 := key p p' (e1.1.trans e2.1.symm) (fun hj => n (h1.1.symm.trans (hj.trans h2.1)))
  have a2 := key q q' (e1.2.symm.trans e2.2) (fun hj => n ((h1.2.trans (hj.trans h2.2.symm)).symm))
  exact hF e he (e1.1.symm.trans (a1.trans (a2.symm.trans e1.2.symm)))

/-- **Excess of a component with many horizontal and vertical edges.** -/
theorem spread_ge {F : Finset Edge} (hF : Acy F) {r : Cell} (hr : ∀ f ∈ F, Joins F r f.1) {d1 d2 : ℤ} (D1 : Dfc true (cmp F r) d1) (D2 : Dfc false (cmp F r) d2) :
    min (hz F) (vt F) ≤ d1 + d2 := by
  obtain ⟨a, b, ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, -, -⟩, rfl⟩ := D1
  obtain ⟨a', b', ⟨⟨p', hp', rfl⟩, ⟨q', hq', rfl⟩, -, -⟩, rfl⟩ := D2
  rw [mem_cmp] at hp hq hp' hq'
  have c1 := upw_card hF true (hp.symm.trans hq)
  have c2 := upw_card hF false (hp'.symm.trans hq')
  set A := F.filter (Upw F true p q)
  set B := F.filter (Upw F false p' q')
  have c3 := card_union_add_card_inter A B
  have c4 : (A ∪ B).card ≤ F.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have c5 : F.card + 1 ≤ (cmp F r).card := hF.card_lt _ F rfl (cmp F r) ⟨r, mem_cmp.2 (.refl _ _)⟩
    (fun f hf => ⟨mem_cmp.2 (hr f hf), mem_cmp.2 ((hr f hf).trans (.edge' hf))⟩)
  have c6 := hz_add_vt F
  have c7 : ((A ∩ B).card : ℤ) ≤ vt F ∨ ((A ∩ B).card : ℤ) ≤ hz F := by
    by_cases h : ∃ e ∈ A ∩ B, e.2 = false
    · left
      obtain ⟨e, he, be⟩ := h
      unfold vt
      refine Int.ofNat_le.2 (card_le_card (fun f hf => ?_))
      have hf' := hf
      simp only [A, B, mem_inter, mem_filter] at he hf'
      refine mem_filter.2 ⟨hf'.1.1, ?_⟩
      by_contra hb
      exact upw_mixed hF he.1.1 hf'.1.1 be (by simpa using hb) he.1.2 he.2.2 hf'.1.2 hf'.2.2
    · right
      push Not at h
      unfold hz
      refine Int.ofNat_le.2 (card_le_card (fun f hf => mem_filter.2 ⟨?_, by simpa using h f hf⟩))
      exact (mem_filter.1 (mem_inter.1 hf).1).1
  omega

lemma grown_cmp (F : Finset Edge) (r : Cell) : Grown (cmp F r) := by
  obtain ⟨F', -, h, -⟩ := grow (F := F) (r := r) (fun C _ => Grown C) (.single r) (fun C F' u v e ih _ _ _ hu hv _ _ hE => .leaf ih u v hu hv hE.nb)
  exact h

theorem ex_ge {k : ℕ} {F : Finset Edge} (hF : Acy F) {r : Cell} (hr : ∀ f ∈ F, Joins F r f.1) (hv : (k : ℤ) ≤ vt F) :
    ((k : ℤ) + 1) * min (k : ℤ) (hz F) ≤ 2 * ex k (cmp F r) := by
  have hg := grown_cmp F r
  obtain ⟨d1, -, D1⟩ := hg.dfc (s := true)
  obtain ⟨d2, -, D2⟩ := hg.dfc (s := false)
  have h1 := spread_ge hF hr D1 D2
  have h0 := hz_nonneg F
  have h2 := repetition (k := k) hg d1 d2 D1 D2 (min (k : ℤ) (hz F)) (by omega) (by omega) (by omega)
  nlinarith [mul_nonneg (by omega : 0 ≤ min (k : ℤ) (hz F)) (by omega : 0 ≤ (k : ℤ) - min (k : ℤ) (hz F))]

end WF
