import WF.Tr

/-! The counting lemma for a queue (Section A.3 of the paper): `h r` jobs arrive in row `r`, one job is done per busy row. -/

namespace WF
open Finset

/-- work left after row `r` -/
def Aq (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Aq h r + h r - 1

def Busy (h : ℕ → ℕ) (r : ℕ) : Prop := 1 ≤ Aq h r + h r

instance (h : ℕ → ℕ) : DecidablePred (Busy h) := fun _ => inferInstanceAs (Decidable (_ ≤ _))

lemma busy_sum (h : ℕ → ℕ) : ∀ v, ((range v).filter (Busy h)).card + Aq h v = ∑ r ∈ range v, h r := by
  intro v
  induction v with
  | zero => simp [Aq]
  | succ v ih =>
    rw [range_add_one, filter_insert, sum_insert (by simp), Aq]
    split_ifs with hb
    · rw [card_insert_of_notMem (by simp)]; unfold Busy at hb; omega
    · unfold Busy at hb; omega

lemma busy_of_back (h : ℕ → ℕ) (r : ℕ) : ∀ i ≤ r, i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j → Busy h r := by
  have key : ∀ i ≤ r, ∑ j ∈ Icc (r - i) r, h j ≤ Aq h r + h r + i := by
    intro i
    induction r generalizing i with
    | zero => intro hi; have : i = 0 := by omega
              subst this; simp
    | succ r ih =>
      intro hi
      rcases i with _ | i
      · simp
      · have := ih i (by omega)
        have e : Icc (r + 1 - (i + 1)) (r + 1) = insert (r + 1) (Icc (r - i) r) := by ext x; simp only [mem_insert, mem_Icc]; omega
        rw [e, sum_insert (by simp), Aq]; omega
  intro i hi hs
  have := key i hi
  unfold Busy; omega

/-- rows with a backward window -/
lemma back_count (h : ℕ → ℕ) (q : ℕ) (J : Finset ℕ) (hJ : ∀ r ∈ J, r < q ∧ ∃ i ≤ r, i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j) :
    J.card ≤ ∑ r ∈ range q, h r := by
  have h1 : J ⊆ (range q).filter (Busy h) := by
    intro r hr
    obtain ⟨h1, i, hi, h2⟩ := hJ r hr
    exact mem_filter.2 ⟨mem_range.2 h1, busy_of_back h r i hi h2⟩
  have := card_le_card h1
  have := busy_sum h q
  omega

/-- rows with a forward window inside `[0, q)` -/
lemma fwd_count (h : ℕ → ℕ) (q : ℕ) (J : Finset ℕ) (hJ : ∀ r ∈ J, ∃ i, r + i < q ∧ i + 1 ≤ ∑ j ∈ Icc r (r + i), h j) :
    J.card ≤ ∑ r ∈ range q, h r := by
  have h1 := back_count (fun j => h (q - 1 - j)) q (J.image (fun r => q - 1 - r)) (by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
    obtain ⟨i, h1, h2⟩ := hJ s hs
    refine ⟨by omega, i, by omega, h2.trans (le_of_eq ?_)⟩
    refine sum_bij (fun j _ => q - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro j hj j' hj' he; rw [mem_Icc] at hj hj'; omega
    · intro j hj; rw [mem_Icc] at hj; exact ⟨q - 1 - j, by rw [mem_Icc]; omega, by omega⟩
    · intro j hj; rw [mem_Icc] at hj; congr 1; omega)
  rw [card_image_of_injOn (by
    intro a ha b hb he
    obtain ⟨i, h1, _⟩ := hJ a ha
    obtain ⟨i', h1', _⟩ := hJ b hb
    simp only at he; omega)] at h1
  refine h1.trans (le_of_eq ?_)
  exact sum_range_reflect h q

/-- **Counting lemma.** -/
theorem queue (h : ℕ → ℕ) (k N : ℕ) (H : ∀ r, k ≤ r → r + k < N → ∃ i ≤ k, i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j ∨ i + 1 ≤ ∑ j ∈ Icc r (r + i), h j) :
    ∃ M, N ≤ 2 * M + 2 * k ∧ ∀ v ≤ N, M ≤ ∑ r ∈ range v, h r + (N - v) := by
  refine ⟨((range N).filter (Busy h)).card, ?_, ?_⟩
  · obtain ⟨q, hq, hmax⟩ := exists_max_image ((range (N + 1)).filter (fun q => Aq h q = 0)) id ⟨0, by simp [Aq]⟩
    simp only [mem_filter, mem_range, id] at hq hmax
    have hall : ∀ r, q ≤ r → r < N → Busy h r := by
      intro r h1 h2
      by_contra hb
      have := hmax (r + 1) ⟨by omega, by simp only [Aq]; unfold Busy at hb; omega⟩
      omega
    have hM : ((range N).filter (Busy h)).card = ∑ r ∈ range q, h r + (N - q) := by
      have e : (range N).filter (Busy h) = (range q).filter (Busy h) ∪ Ico q N := by
        ext r; simp only [mem_filter, mem_range, mem_union, mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩; by_cases h3 : r < q
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr ⟨by omega, h1⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨h2, hall r h1 h2⟩
      rw [e, card_union_of_disjoint, Nat.card_Ico]
      · have := busy_sum h q; omega
      · rw [disjoint_left]; intro r h1 h2; simp at h1 h2; omega
    let J := Ico k (N - k)
    let Jb := J.filter (Busy h)
    let Jf := J.filter (fun r => ¬ Busy h r)
    have c1 : Jb.card + Jf.card = J.card := card_filter_add_card_filter_not _
    have c2 : J.card = N - k - k := Nat.card_Ico _ _
    have c3 : Jb.card ≤ ((range N).filter (Busy h)).card := by
      refine card_le_card (fun r hr => ?_)
      simp only [Jb, J, mem_filter, mem_Ico, mem_range] at hr ⊢
      exact ⟨by omega, hr.2⟩
    have hf : ∀ r ∈ Jf, ∃ i ≤ k, i + 1 ≤ ∑ j ∈ Icc r (r + i), h j := by
      intro r hr
      simp only [Jf, J, mem_filter, mem_Ico] at hr
      obtain ⟨i, hi, h1 | h1⟩ := H r hr.1.1 (by omega)
      · exact absurd (busy_of_back h r i (by omega) h1) hr.2
      · exact ⟨i, hi, h1⟩
    have c4 : (Jf.filter (fun r => r + k < q)).card ≤ ∑ r ∈ range q, h r := by
      refine fwd_count h q _ (fun r hr => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      obtain ⟨i, hi, h3⟩ := hf r h1
      exact ⟨i, by omega, h3⟩
    have c5 : (Jf.filter (fun r => ¬ r + k < q)).card ≤ N - q := by
      have : Jf.filter (fun r => ¬ r + k < q) ⊆ Ico (q - k) (N - k) := by
        intro r hr
        simp only [Jf, J, mem_filter, mem_Ico] at hr ⊢; omega
      have := card_le_card this
      rw [Nat.card_Ico] at this
      by_cases hk : k ≤ q
      · omega
      · have h2 : Jf.filter (fun r => ¬ r + k < q) ⊆ Ico k (N - k) := by
          intro r hr
          simp only [Jf, J, mem_filter, mem_Ico] at hr ⊢; omega
        have := card_le_card h2
        rw [Nat.card_Ico] at this; omega
    have c6 := card_filter_add_card_filter_not (s := Jf) (fun r => r + k < q)
    omega
  · intro v hv
    have h1 : (range N).filter (Busy h) ⊆ (range v).filter (Busy h) ∪ Ico v N := by
      intro r; simp only [mem_filter, mem_range, mem_union, mem_Ico]
      rintro ⟨h1, h2⟩; by_cases h3 : r < v
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨by omega, h1⟩
    have := (card_le_card h1).trans (card_union_le _ _)
    rw [Nat.card_Ico] at this
    have := busy_sum h v
    omega

lemma sum_shift_Icc (f : ℤ → ℤ) (l : ℤ) (a b : ℕ) : ∑ j ∈ Icc a b, f (l + j) = ∑ r ∈ Icc (l + a) (l + b), f r := by
  refine sum_bij (fun j _ => l + (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; rw [mem_Icc] at *; omega
  · intro a _ b _ h; omega
  · intro r hr; rw [mem_Icc] at hr; exact ⟨(r - l).toNat, by rw [mem_Icc]; omega, by omega⟩

/-- the counting lemma for rows `l..u` of a floor -/
theorem queueZ (h : ℤ → ℤ) (h0 : ∀ r, 0 ≤ h r) (k : ℕ) (l u : ℤ)
    (H : ∀ r, l + k ≤ r → r + k ≤ u → ∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ (i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j ∨ i + 1 ≤ ∑ j ∈ Icc r (r + i), h j)) :
    ∃ M : ℤ, 0 ≤ M ∧ u - l + 1 ≤ 2 * M + 2 * k ∧ ∀ v, l ≤ v → v ≤ u + 1 → M ≤ ∑ r ∈ Icc l (v - 1), h r + (u + 1 - v) := by
  by_cases hlu : u + 1 ≤ l
  · exact ⟨0, le_rfl, by linarith [Int.natCast_nonneg k], fun v h1 h2 => by have := sum_nonneg (fun r (_ : r ∈ Icc l (v - 1)) => h0 r); omega⟩
  push Not at hlu
  have cst : ∀ a b : ℕ, ((∑ j ∈ Icc a b, (h (l + j)).toNat : ℕ) : ℤ) = ∑ r ∈ Icc (l + a) (l + b), h r := by
    intro a b
    rw [← sum_shift_Icc, Nat.cast_sum]
    exact sum_congr rfl (fun j _ => by have := h0 (l + j); omega)
  obtain ⟨M, h1, h2⟩ := queue (fun j => (h (l + j)).toNat) k (u + 1 - l).toNat (by
    intro r hr1 hr2
    obtain ⟨i, i0, ik, hi⟩ := H (l + r) (by omega) (by omega)
    refine ⟨i.toNat, by omega, ?_⟩
    rcases hi with hi | hi
    · left
      have := cst (r - i.toNat) r
      rw [show l + ((r - i.toNat : ℕ) : ℤ) = l + r - i by omega] at this
      omega
    · right
      have := cst r (r + i.toNat)
      rw [show l + ((r + i.toNat : ℕ) : ℤ) = l + r + i by push_cast; omega] at this
      omega)
  refine ⟨M, by positivity, by omega, fun v hv1 hv2 => ?_⟩
  have := h2 (v - l).toNat (by omega)
  by_cases hv : v = l
  · subst hv
    rw [Icc_eq_empty (by omega)]
    simp at this ⊢; omega
  · have e : range (v - l).toNat = Icc 0 (v - 1 - l).toNat := by ext x; simp only [mem_range, mem_Icc]; omega
    have c := cst 0 (v - 1 - l).toNat
    rw [← e] at c
    rw [show l + ((0 : ℕ) : ℤ) = l by simp, show l + (((v - 1 - l).toNat : ℕ) : ℤ) = v - 1 by omega] at c
    omega

lemma sum_flip (f : ℤ → ℤ) (c a b : ℤ) : ∑ r ∈ Icc a b, f (c - r) = ∑ r ∈ Icc (c - b) (c - a), f r := by
  refine sum_bij (fun j _ => c - j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj; rw [mem_Icc] at *; omega
  · intro a _ b _ h; omega
  · intro r hr; rw [mem_Icc] at hr; exact ⟨c - r, by rw [mem_Icc]; omega, by omega⟩

/-- the same, counted from below -/
theorem queueZ' (h : ℤ → ℤ) (h0 : ∀ r, 0 ≤ h r) (k : ℕ) (l u : ℤ)
    (H : ∀ r, l + k ≤ r → r + k ≤ u → ∃ i : ℤ, 0 ≤ i ∧ i ≤ k ∧ (i + 1 ≤ ∑ j ∈ Icc (r - i) r, h j ∨ i + 1 ≤ ∑ j ∈ Icc r (r + i), h j)) :
    ∃ M : ℤ, 0 ≤ M ∧ u - l + 1 ≤ 2 * M + 2 * k ∧ ∀ v, l - 1 ≤ v → v ≤ u → M ≤ ∑ r ∈ Icc (v + 1) u, h r + (v + 1 - l) := by
  obtain ⟨M, h1, h2, h3⟩ := queueZ (fun r => h (l + u - r)) (fun _ => h0 _) k l u (by
    intro r hr1 hr2
    obtain ⟨i, i0, ik, hi⟩ := H (l + u - r) (by omega) (by omega)
    refine ⟨i, i0, ik, ?_⟩
    rw [sum_flip h, sum_flip h]
    rcases hi with hi | hi
    · right; rwa [show l + u - (r + i) = l + u - r - i by ring]
    · left; rwa [show l + u - (r - i) = l + u - r + i by ring])
  refine ⟨M, h1, h2, fun v hv1 hv2 => ?_⟩
  have := h3 (l + u - v) (by omega) (by omega)
  rw [sum_flip h, show l + u - (l + u - v - 1) = v + 1 by ring, show l + u - l = u by ring] at this
  omega

end WF
