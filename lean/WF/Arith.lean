import Mathlib

/-! The arithmetic of the far case. -/

namespace WF
open Finset

/-- `t(q) = sum of (q - 2i)^+` for `i = 0..k` -/
def tt (k : ℕ) (q : ℤ) : ℤ := ∑ i ∈ range (k + 1), max (q - 2 * i) 0

lemma tt_succ (k : ℕ) (q : ℤ) : tt (k + 1) q = max q 0 + tt k (q - 2) := by
  unfold tt; rw [sum_range_succ']
  rw [add_comm]; congr 1
  · simp
  · exact sum_congr rfl (fun i _ => by push_cast; congr 1; ring)

lemma tt_neg (k : ℕ) {q : ℤ} (h : q ≤ 0) : tt k q = 0 := by
  unfold tt; exact sum_eq_zero (fun i _ => by omega)

lemma tt_le (k : ℕ) : ∀ q : ℤ, 0 ≤ q → 4 * tt k q ≤ (q + 1) ^ 2 := by
  induction k with
  | zero => intro q hq; simp [tt]; rw [max_eq_left hq]; nlinarith [sq_nonneg (q - 1)]
  | succ k ih =>
    intro q hq
    rw [tt_succ, max_eq_left hq]
    by_cases h : 2 ≤ q
    · have := ih (q - 2) (by omega); nlinarith
    · rw [tt_neg k (by omega)]; nlinarith [sq_nonneg (q - 1)]

lemma le_tt (k : ℕ) : ∀ q : ℤ, 0 ≤ q → q ≤ 2 * k + 1 → q * (q + 2) ≤ 4 * tt k q := by
  induction k with
  | zero => intro q hq h; have : q = 0 ∨ q = 1 := by push_cast at h; omega
            rcases this with rfl | rfl <;> simp [tt]
  | succ k ih =>
    intro q hq h'
    rw [tt_succ, max_eq_left hq]
    by_cases h : 2 ≤ q
    · have := ih (q - 2) (by omega) (by push_cast at h'; omega); nlinarith
    · rw [tt_neg k (by omega)]; nlinarith

/-- `S = sum of min(2i, q)` -/
def SS (k : ℕ) (q : ℤ) : ℤ := ∑ i ∈ range (k + 1), min (2 * (i : ℤ)) q

lemma SS_tt (k : ℕ) (q : ℤ) : SS k q + tt k q = (k + 1) * q := by
  unfold SS tt; rw [← sum_add_distrib]
  have : ∀ i ∈ range (k + 1), min (2 * (i : ℤ)) q + max (q - 2 * i) 0 = q := fun i _ => by omega
  rw [sum_congr rfl this]; simp

lemma SS_ge (k : ℕ) {q : ℤ} (h : 0 ≤ q) : 4 * k * q - (q - 1) ^ 2 ≤ 4 * SS k q := by
  have := SS_tt k q; have := tt_le k q h; nlinarith

lemma SS_big (k : ℕ) {q : ℤ} (h : 2 * k ≤ q) : (k : ℤ) * (k + 1) ≤ SS k q := by
  have : ∀ k : ℕ, ∑ i ∈ range (k + 1), 2 * (i : ℤ) = k * (k + 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← this]; unfold SS
  refine sum_le_sum (fun i hi => ?_)
  rw [mem_range] at hi; omega

/-- **The Claim of Section A.7** (the lemma with parts (a), (b), (c)). `f i` is the surplus in row `a+i`, `l` the width covered by the branch, `q = l+1`. -/
theorem claim {k : ℕ} {e s G al q : ℤ} {f : ℕ → ℤ} (e1 : 1 ≤ e) (ek : 2 * e ≤ k) (al0 : 0 ≤ al) (q0 : 0 ≤ q)
    (f1 : ∀ i ≤ k, min (2 * (i : ℤ)) (q) ≤ f i)
    (hs : 0 < s → 0 ≤ G ∧ G ≤ k ∧ (∀ i : ℕ, i ≤ k → G - s < i → ∃ M : ℤ, 0 ≤ M ∧ s + i - 1 - G - 2 * k ≤ 2 * M ∧ e + G - al + M ≤ f i) ∧
      (k + G + 2 ≤ s → e + G ≤ al ∧ s - 2 * k - 2 - G ≤ 2 * (al - e - G))) :
    let Q := (2 * k + 1) * al + ∑ i ∈ range (k + 1), f i - e * s
    SS k (q) - e * (k + 1) ≤ Q ∧ 0 ≤ Q ∧ (2 ≤ q → e ≤ q → q ≤ 2 * e → (q - e) ^ 2 ≤ 4 * Q) := by
  intro Q
  have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hS : SS k (q) ≤ ∑ i ∈ range (k + 1), f i := sum_le_sum (fun i hi => f1 i (by rw [mem_range] at hi; omega))
  have hS2 := SS_ge k (q := q) (by omega)
  have hS0 : 0 ≤ SS k (q) := sum_nonneg (fun i _ => by omega)
  -- the estimate S ≥ (q-e)²/4 + something for q ≤ 2e ≤ k
  have hc : 2 ≤ q → e ≤ q → q ≤ 2 * e → (q - e) ^ 2 + 4 * e ≤ 4 * SS k q := by
    intro h0 h1 h2
    have : 0 ≤ (k - q) * q := mul_nonneg (by omega) (by omega)
    nlinarith [mul_nonneg (by omega : 0 ≤ q - e) (by omega : 0 ≤ 2 * e - q), mul_nonneg (by omega : 0 ≤ q - 2) (by omega : 0 ≤ k - 2 * e)]
  have eall : e ≤ e * (k + 1) := by nlinarith
  by_cases s0 : s ≤ 0
  · have h1 : 0 ≤ (2 * k + 1) * al := by positivity
    have h2 : e * s ≤ 0 := by nlinarith
    have h3 : SS k q ≤ Q := by simp only [Q]; linarith
    refine ⟨by nlinarith, by linarith, fun h3' h4 h5 => by have := hc h3' h4 h5; linarith⟩
  obtain ⟨G0, Gk, h9, h5⟩ := hs (by omega)
  by_cases sl : k + G + 2 ≤ s
  · obtain ⟨b1, b2⟩ := h5 sl
    by_cases hbad : e * s ≤ (2 * k + 1) * al
    · have h3 : SS k q ≤ Q := by simp only [Q]; linarith
      refine ⟨by nlinarith, by linarith, fun h3' h4 h5 => by have := hc h3' h4 h5; linarith⟩
    · have hes : e * s ≤ e * (2 * (al - e - G) + 2 * k + 2 + G) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have G00 : G = 0 := by
        by_contra hG
        have := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ al - e - G)
        have := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - e) (by omega : 0 ≤ G - 1)
        nlinarith
      subst G00
      have ae : al = e := by
        by_contra ha
        have := mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1 - 2 * e) (by omega : 0 ≤ al - e - 1)
        nlinarith
      subst ae
      have hs2 : s = 2 * k + 2 := by
        by_contra ha
        have : s ≤ 2 * k + 1 := by omega
        nlinarith
      subst hs2
      have hM : ∀ N : ℕ, N ≤ k → ((N : ℤ) + 1) * (N + 2) ≤ 4 * ∑ i ∈ range (N + 1), f i := by
        intro N
        induction N with
        | zero => intro _; obtain ⟨M, h1, h2, h3⟩ := h9 0 (by omega) (by omega); simp at h2 h3 ⊢; omega
        | succ N ih =>
          intro hN
          obtain ⟨M, h1, h2, h3⟩ := h9 (N + 1) hN (by omega)
          have := ih (by omega)
          rw [sum_range_succ]; push_cast at h2 h3 ⊢; nlinarith
      have := hM k le_rfl
      have hQ : Q = ∑ i ∈ range (k + 1), f i - al := by simp only [Q]; ring
      rw [hQ]
      refine ⟨by linarith, by nlinarith, fun h3' h4 h5 => by have := hc h3' h4 h5; linarith⟩
  push Not at sl s0
  -- now 0 < s ≤ k + G + 1
  have hsum : ∑ i ∈ range (k + 1), (f i + al) = ∑ i ∈ range (k + 1), f i + (k + 1) * al := by rw [sum_add_distrib]; simp
  have R1 : ∀ i ≤ k, 0 ≤ f i := fun i hi => le_trans (by omega) (f1 i hi)
  by_cases sG : s ≤ G
  · have h1 : SS k q - e * s ≤ Q := by simp only [Q]; nlinarith [mul_nonneg (by omega : 0 ≤ 2 * (k : ℤ) + 1) al0]
    have cnt : ((k : ℤ) - G + s) * (e + G) ≤ ∑ i ∈ range (k + 1), f i + (k + 1) * al := by
      have h2 : ∑ i ∈ range (k + 1), (if G - s < (i : ℤ) then e + G else 0) ≤ ∑ i ∈ range (k + 1), (f i + al) := by
        refine sum_le_sum (fun i hi => ?_)
        rw [mem_range] at hi
        split_ifs with h
        · obtain ⟨M, h1, h2, h3⟩ := h9 i (by omega) h; linarith
        · have := R1 i (by omega); linarith
      rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul] at h2
      have h3 : (range (k + 1)).filter (fun i : ℕ => G - s < (i : ℤ)) = Ico (G - s + 1).toNat (k + 1) := by
        ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [h3, Nat.card_Ico] at h2
      have h4 : ((k + 1 - (G - s + 1).toNat : ℕ) : ℤ) = k - G + s := by omega
      rw [h4] at h2; exact h2
    have h2 : s ^ 2 ≤ Q := by
      have h3 : ((k : ℤ) - G + s) * (e + G) - e * s ≤ Q := by simp only [Q]; nlinarith [mul_nonneg k0 al0]
      nlinarith [mul_nonneg (by omega : 0 ≤ (k : ℤ) - G) (by omega : 0 ≤ e + G), mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ G - s)]
    refine ⟨?_, by nlinarith [sq_nonneg s], fun h3' h4 h5 => ?_⟩
    · have : e * s ≤ e * (k + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    · by_cases hh : 2 * s ≤ k
      · have h6 : 2 * (e * s) ≤ e * k := by nlinarith
        nlinarith [mul_nonneg (by omega : 0 ≤ q - e) (by omega : 0 ≤ 2 * e - q), mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (by omega : 0 ≤ q - e), mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (by omega : 0 ≤ e)]
      · have : e < s := by omega
        nlinarith
  push Not at sG
  have hR : ∀ i ≤ k, max (min (2 * (i : ℤ)) q) (e + G) ≤ f i + al := by
    intro i hi
    obtain ⟨M, h1, h2, h3⟩ := h9 i hi (by omega)
    have := f1 i hi
    omega
  have T1 : ((k : ℤ) + 1) * (e + G) ≤ ∑ i ∈ range (k + 1), f i + (k + 1) * al := by
    have : ∑ i ∈ range (k + 1), (e + G) ≤ ∑ i ∈ range (k + 1), (f i + al) := sum_le_sum (fun i hi => by
      have := hR i (by rw [mem_range] at hi; omega); omega)
    rw [hsum, sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this; linarith
  have T2 : SS k q + tt k (e + G) ≤ ∑ i ∈ range (k + 1), f i + (k + 1) * al := by
    have : SS k q + tt k (e + G) ≤ ∑ i ∈ range (k + 1), (f i + al) := by
      unfold SS tt; rw [← sum_add_distrib]
      exact sum_le_sum (fun i hi => by have := hR i (by rw [mem_range] at hi; omega); omega)
    rwa [hsum] at this
  have T3 := le_tt k (e + G) (by omega) (by omega)
  have hes : e * s ≤ e * (k + G + 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hal : 0 ≤ (k : ℤ) * al := mul_nonneg k0 al0
  have Q1 : (k + 1) * (e + G) - e * (k + G + 1) ≤ Q := by simp only [Q]; linarith
  have Q2 : SS k q + tt k (e + G) - e * (k + G + 1) ≤ Q := by simp only [Q]; linarith
  have q1 : 0 ≤ ((k : ℤ) + 1 - e) * G := mul_nonneg (by omega) G0
  refine ⟨by nlinarith [sq_nonneg (e - G)], by linarith, fun h3' h4 h5 => ?_⟩
  by_cases hh : q ≤ e + G
  · have h6 : ((k : ℤ) + 1 - e) * (q - e) ≤ (k + 1 - e) * G := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith [mul_nonneg (by omega : 0 ≤ (k : ℤ) + 1 - e - (q - e)) (by omega : 0 ≤ q - e), sq_nonneg (q - e)]
  · push Not at hh
    -- `G ≤ q - 1 - e`
    nlinarith [mul_nonneg (by omega : 0 ≤ q - 1 - e - G) (by omega : 0 ≤ 2 * e - q), mul_nonneg (by omega : 0 ≤ q - 1 - e - G) (by omega : 0 ≤ e - G), mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) (by omega : 0 ≤ q - e), sq_nonneg (q - 1 - e - G), sq_nonneg (q - e), mul_nonneg (by omega : 0 ≤ q - e) (by omega : 0 ≤ 2 * e - q)]

lemma last_step {k : ℕ} {e Y i j Q₁ Q₂ Ex : ℤ} (e1 : 1 ≤ e) (ek : 2 * e ≤ k) (Y0 : 0 ≤ Y) (h1 : Y < k) (i1 : 1 ≤ j) (i2 : j ≤ i) (i3 : i ≤ 2 * k - 2 * e) (i4 : i + j ≤ 2 * k - 1 - e + Y)
    (hE : ((k : ℤ) + 1) * Y ≤ 2 * Ex) (h₁ : 4 * (k * ((k : ℤ) + 1)) - i ^ 2 - 4 * (e * (k + 1)) ≤ 4 * Q₁) (h₂ : 4 * (k * ((k : ℤ) + 1)) - j ^ 2 - 4 * (e * (k + 1)) ≤ 4 * Q₂) :
    e * k ≤ Ex + Q₁ + Q₂ := by
  have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  generalize (k : ℤ) = K at *
  have p1 := mul_nonneg (by omega : 0 ≤ K - 2 * e) k0
  have p2 := mul_nonneg (by omega : 0 ≤ K - 2 * e) (by omega : 0 ≤ e)
  by_cases h5 : Y + e - 1 ≤ 2 * K - 2 * e
  · have hsq : i ^ 2 + j ^ 2 ≤ (2 * K - 2 * e) ^ 2 + (Y + e - 1) ^ 2 := by
      by_cases h6 : Y + e - 1 ≤ i
      · have h7 : j ^ 2 ≤ (2 * K - 2 * e + (Y + e - 1) - i) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
        have h8 := mul_nonneg (by omega : 0 ≤ 2 * K - 2 * e - i) (by omega : 0 ≤ i - (Y + e - 1))
        linarith
      · have h7 : j ^ 2 ≤ (Y + e - 1) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
        have h8 : i ^ 2 ≤ (2 * K - 2 * e) ^ 2 := pow_le_pow_left₀ (by omega) i3 2
        linarith
    have p3 := mul_nonneg Y0 (by omega : 0 ≤ 2 * K + 4 - 2 * e - Y)
    have p4 := mul_nonneg (by omega : 0 ≤ e) (by omega : 0 ≤ e)
    have p5 := mul_nonneg k0 k0
    nlinarith
  · have h6 : i ^ 2 ≤ (2 * K - 2 * e) ^ 2 := pow_le_pow_left₀ (by omega) i3 2
    have h7 : j ^ 2 ≤ (2 * K - 2 * e) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
    have p6 := mul_nonneg (by omega : 0 ≤ K + 1) Y0
    nlinarith

/-- **End of the case of a long gap, Section A.7.** `Y` = horizontal edges of the connector, `l₁`, `l₂` the widths covered by the branches. -/
theorem conclude {k : ℕ} {e Y l₁ l₂ Q₁ Q₂ Ex : ℤ} (e1 : 1 ≤ e) (ek : 2 * e ≤ k) (Y0 : 0 ≤ Y) (p1 : 0 ≤ l₁) (p2 : 0 ≤ l₂)
    (hE : ((k : ℤ) + 1) * min (k : ℤ) Y ≤ 2 * Ex) (F7 : 2 * k + 1 + e ≤ Y + l₁ + l₂)
    (a1 : 1 ≤ l₁ → SS k (l₁ + 1) - e * (k + 1) ≤ Q₁) (b1 : 0 ≤ Q₁) (c1 : 1 ≤ l₁ → e ≤ l₁ + 1 → l₁ + 1 ≤ 2 * e → (l₁ + 1 - e) ^ 2 ≤ 4 * Q₁)
    (a2 : 1 ≤ l₂ → SS k (l₂ + 1) - e * (k + 1) ≤ Q₂) (b2 : 0 ≤ Q₂) (c2 : 1 ≤ l₂ → e ≤ l₂ + 1 → l₂ + 1 ≤ 2 * e → (l₂ + 1 - e) ^ 2 ≤ 4 * Q₂) :
    e * k ≤ Ex + Q₁ + Q₂ := by
  wlog hle : l₁ ≤ l₂ generalizing l₁ l₂ Q₁ Q₂
  · have := this p2 p1 (by omega) a2 b2 c2 a1 b1 c1 (by omega); linarith
  have k0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hke : e * k ≤ (k + 1) * (k - e) := by nlinarith [mul_nonneg (by omega : 0 ≤ (k : ℤ) - 2 * e) k0]
  by_cases h1 : k ≤ Y
  · rw [min_eq_left h1] at hE; nlinarith
  push Not at h1
  rw [min_eq_right h1.le] at hE
  have hE0 : 0 ≤ Ex := by nlinarith
  have l21 : 1 ≤ l₂ := by omega
  have A2 := a2 l21
  by_cases h2 : 2 * k ≤ l₂
  · have := SS_big k (q := l₂ + 1) (by omega); nlinarith
  push Not at h2
  have B2 := SS_ge k (q := l₂ + 1) (by omega)
  rw [show l₂ + 1 - 1 = l₂ by ring] at B2
  obtain ⟨j, hj⟩ : ∃ j, j = 2 * k - l₂ := ⟨_, rfl⟩
  have hl2 : l₂ = 2 * k - j := by omega
  subst hl2
  have B2' : 4 * (k * (k + 1)) - j ^ 2 ≤ 4 * SS k (2 * k - j + 1) := by nlinarith
  by_cases h3 : l₁ + 1 ≤ 2 * e
  · obtain ⟨q, hq⟩ : ∃ q, q = max (l₁ + 1 - e) 0 := ⟨_, rfl⟩
    have q0 : 0 ≤ q := by omega
    have qe : q ≤ e := by omega
    have C1 : q ^ 2 ≤ 4 * Q₁ := by
      by_cases h4 : 1 ≤ l₁ ∧ e ≤ l₁ + 1
      · have := c1 h4.1 h4.2 h3
        rw [max_eq_left (by omega)] at hq; rw [hq]; exact this
      · have : q = 0 := by omega
        rw [this]; linarith
    have hjY : j ≤ Y + q := by omega
    have j2 : j ^ 2 ≤ (Y + q) ^ 2 := by nlinarith
    nlinarith [mul_nonneg Y0 (by omega : 0 ≤ 2 * (k : ℤ) + 2 - 2 * q - Y)]
  · push Not at h3
    have A1 := a1 (by omega)
    have B1 := SS_ge k (q := l₁ + 1) (by omega)
    rw [show l₁ + 1 - 1 = l₁ by ring] at B1
    obtain ⟨i, hi⟩ : ∃ i, i = 2 * k - l₁ := ⟨_, rfl⟩
    have hl1 : l₁ = 2 * k - i := by omega
    subst hl1
    have B1' : 4 * (k * (k + 1)) - i ^ 2 ≤ 4 * SS k (2 * k - i + 1) := by nlinarith
    exact last_step (i := i) (j := j) e1 ek Y0 h1 (by omega) (by omega) (by omega) (by omega) (by linarith) (by linarith) (by linarith)

end WF
