import AL.Comb

/-! Fill-and-Rotate on longer floors: its number of aisle cells grows by the same amount as the
minimum when a side `2k+2` stays and the other side grows by `2k+1`; and its number on floors with
a side that is a multiple of `2k+1`. The function `fillAndRotate` only counts aisle cells, see
`Gue.lean`. -/

namespace LB

open Gue Finset

/-- more fuel than the length needs changes nothing -/
lemma loop1_fuel (k m' : ℕ) : ∀ l f g, l < f → l < g → loop1 k m' f l = loop1 k m' g l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro f g hf hg
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt hf
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt hg
    simp only [loop1]
    split_ifs with h
    · rw [ih (l - (2 * k + 1)) (by omega) (l + f) (l + g) (by omega) (by omega)]
    · rfl
    · rfl

lemma tail1_fuel (k l1 : ℕ) : ∀ l f g, l < f → l < g → tail1 k l1 f l = tail1 k l1 g l := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro f g hf hg
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt hf
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_lt hg
    simp only [tail1]
    split_ifs with h
    · rw [ih (l - (2 * k + 1)) (by omega) (l + f) (l + g) (by omega) (by omega)]
    · rfl
    · rfl

/-- one more round of the first loop -/
lemma loop1_step (k m' l f : ℕ) (hf : l < f) :
    loop1 k m' (f + (2 * k + 1)) (l + (2 * k + 1)) = m' + loop1 k m' f l := by
  rw [show f + (2 * k + 1) = (f + 2 * k) + 1 by ring]
  have h : 2 * k + 1 ≤ l + (2 * k + 1) := by omega
  simp only [loop1, h, ite_true, Nat.add_sub_cancel]
  rw [loop1_fuel k m' l (f + 2 * k) f (by omega) hf]

/-- side `H` at the bottom: `2k+1` more columns cost `3k+2` more aisle cells -/
theorem far_step {k H : ℕ} (h1 : 2 * k + 2 ≤ H) :
    fillAndRotate k (2 * k + 2) (H + (2 * k + 1)) = fillAndRotate k (2 * k + 2) H + (3 * k + 2) := by
  unfold fillAndRotate
  rw [show H + (2 * k + 1) - (k + 1) = (H - (k + 1)) + (2 * k + 1) by omega,
    show H + (2 * k + 1) + 1 = (H + 1) + (2 * k + 1) by ring, loop1_step _ _ _ _ (by omega)]
  omega

/-- side `2k+2` at the bottom: `2k+1` more rows cost `3k+2` more aisle cells -/
theorem far_step' {k H : ℕ} (h1 : 2 * k + 2 ≤ H) :
    fillAndRotate k (H + (2 * k + 1)) (2 * k + 2) = fillAndRotate k H (2 * k + 2) + (3 * k + 2) := by
  have e : 2 * k + 2 - (k + 1) = k + 1 := by omega
  have c1 : ¬ (2 * k + 1 ≤ k + 1 ∧ 1 ≤ k) := by omega
  unfold fillAndRotate
  rw [e]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [loop1, tail1]; simp; omega
  · have c2 : ¬ (2 * k + 1 ≤ k + 1) := by omega
    have c3 : ¬ (k + 1 ≤ k) := by omega
    simp only [loop1, c2, c3, ite_false]
    rw [show H + (2 * k + 1) - (k + 1) - k = (H - (k + 1) - k) + (2 * k + 1) by omega,
      show H + (2 * k + 1) - (k + 1) + 1 = (H - (k + 1) + 2 * k + 1) + 1 by omega]
    have c4 : 2 * k + 1 < H - (k + 1) - k + (2 * k + 1) := by omega
    conv_lhs => rw [tail1]
    simp only [c4, ite_true, Nat.add_sub_cancel]
    rw [tail1_fuel k (k + 1) (H - (k + 1) - k) (H - (k + 1) + 2 * k + 1) (H - (k + 1) + 1)
      (by omega) (by omega)]
    omega

/-- **Theorem 1.2.** Let `H = q(2k+1) + r` with `q ≥ 1` and `1 ≤ r ≤ 2k+1`, so that `H` is any
number from `2k+2` on. Then in both orientations Fill-and-Rotate uses `⌊(r-1)/2⌋` aisle cells more
than the minimum if `r ≤ k`, and `⌊(2k+1-r)/2⌋` more if `r > k`. -/
theorem far_loss {k r : ℕ} (hk : 1 ≤ k) (r1 : 1 ≤ r) (r2 : r ≤ 2 * k + 1) : ∀ q, 1 ≤ q →
    fillAndRotate k (2 * k + 2) (q * (2 * k + 1) + r) =
      ((3 * k + 2) * (q * (2 * k + 1) + r) + 2 * k) / (2 * k + 1) +
        (if r ≤ k then (r - 1) / 2 else (2 * k + 1 - r) / 2) ∧
    fillAndRotate k (q * (2 * k + 1) + r) (2 * k + 2) =
      ((3 * k + 2) * (q * (2 * k + 1) + r) + 2 * k) / (2 * k + 1) +
        (if r ≤ k then (r - 1) / 2 else (2 * k + 1 - r) / 2) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    rw [far_side k _ hk (by omega) (by omega), far_side' k _ hk (by omega) (by omega)]
    have e : ((3 * k + 2) * (1 * (2 * k + 1) + r) + 2 * k) / (2 * k + 1) =
        (2 * k + 1 + r) + (2 * k + 1 + r + 1) / 2 + 1 := by
      have a := (minimum_long hk (show 2 * k + 2 ≤ 2 * k + 1 + r by omega)).unique
        (minimum hk (show 2 * k + 2 ≤ 2 * k + 1 + r by omega) (by omega))
      rw [Nat.one_mul]; exact a
    rw [e]
    constructor <;> split_ifs <;> omega
  | succ q hq ih =>
    have e : (q + 1) * (2 * k + 1) + r = (q * (2 * k + 1) + r) + (2 * k + 1) := by ring
    have h1 : 2 * k + 2 ≤ q * (2 * k + 1) + r := by
      have := Nat.mul_le_mul_right (2 * k + 1) hq; omega
    have e2 : ((3 * k + 2) * ((q * (2 * k + 1) + r) + (2 * k + 1)) + 2 * k) / (2 * k + 1) =
        ((3 * k + 2) * (q * (2 * k + 1) + r) + 2 * k) / (2 * k + 1) + (3 * k + 2) := by
      rw [show (3 * k + 2) * ((q * (2 * k + 1) + r) + (2 * k + 1)) + 2 * k =
        ((3 * k + 2) * (q * (2 * k + 1) + r) + 2 * k) + (3 * k + 2) * (2 * k + 1) by ring,
        Nat.add_mul_div_right _ _ (by omega)]
    rw [e, far_step h1, far_step' h1, e2, ih.1, ih.2]
    constructor <;> ring

/-- For `k ≥ 2` and `3 ≤ r ≤ 2k-1` some layout has fewer aisle cells than both results of
Fill-and-Rotate. -/
theorem beaten_long {k q r : ℕ} (hq : 1 ≤ q) (r1 : 3 ≤ r) (r2 : r + 1 ≤ 2 * k) :
    ∃ S, Layout k (q * (2 * k + 1) + r) (2 * k + 2) S ∧
      S.card < fillAndRotate k (2 * k + 2) (q * (2 * k + 1) + r) ∧
      S.card < fillAndRotate k (q * (2 * k + 1) + r) (2 * k + 2) := by
  have h1 : 2 * k + 2 ≤ q * (2 * k + 1) + r := by
    have := Nat.mul_le_mul_right (2 * k + 1) hq; omega
  obtain ⟨S, hS, _, hc⟩ := layout_exists_long k (by omega) _ h1
  obtain ⟨f1, f2⟩ := far_loss (k := k) (r := r) (by omega) (by omega) (by omega) q hq
  refine ⟨S, hS, ?_, ?_⟩
  · rw [f1, hc]; split_ifs <;> omega
  · rw [f2, hc]; split_ifs <;> omega

/-- the first loop when `l1 = i(2k+1) + k` -/
lemma loop1_full (k m' : ℕ) : ∀ i f, i * (2 * k + 1) + k < f →
    loop1 k m' f (i * (2 * k + 1) + k) = i * m' := by
  intro i
  induction i with
  | zero =>
    intro f hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt hf
    have : ¬ (2 * k + 1 ≤ 0 * (2 * k + 1) + k) := by omega
    simp [loop1]; omega
  | succ i ih =>
    intro f hf
    have e : (i + 1) * (2 * k + 1) + k = (i * (2 * k + 1) + k) + (2 * k + 1) := by ring
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k + 1 ≤ f by rw [e] at hf; omega)
    rw [e, Nat.add_comm (2 * k + 1) f, loop1_step _ _ _ _ (by rw [e] at hf; omega),
      ih f (by rw [e] at hf; omega)]
    ring

/-- side `q(2k+1)` at the bottom, `m` rows: Fill-and-Rotate uses `q(m+k)` aisle cells. For
`2k+2 ≤ m ≤ 3k+2`, `q ≥ 2` this is the minimum (`minimumC`), and for `q = 2` and all `m ≥ 2k+2`
as well (`minimumE`). -/
theorem far_comb {k q m : ℕ} (hq : 1 ≤ q) (hm : k + 1 ≤ m) :
    fillAndRotate k m (q * (2 * k + 1)) = q * (m + k) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hq
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  have e : (i + 1) * (2 * k + 1) - (k + 1) = i * (2 * k + 1) + k := by
    rw [Nat.add_mul]; omega
  unfold fillAndRotate
  rw [e, loop1_full _ _ _ _ (by rw [Nat.add_mul]; omega), Nat.add_sub_cancel_left]
  ring

end LB

#print axioms LB.far_loss
#print axioms LB.beaten_long
#print axioms LB.far_comb
