/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Order.Interval.Set.Union
public import Percolation.Giant.CrossingRate.Scalar.ScoreSums
public import Percolation.Tools.Probability.ExpChernoff

/-!
# Mean excess of the stopped exponential score

For a measurable scan bracket, layer cake represents the excess above `27` of the squared
score as a weighted integral of its tail. The small, medium and large indices contribute at
most `2.70`, `0.07` and `1.1`, respectively. See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Score deviations at the first 99 arrivals -/

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Percolation.CrossingRate

/-- A bracketed score deviation forces a one-sided deviation at one of the two endpoints. -/
theorem bracketed_score_deviation {W : ℕ → ℝ} {k : ℕ} {I r : ℝ} (hk : 1 ≤ k)
    (hlo : waitSum (k - 1) W ≤ I) (hhi : I ≤ waitSum k W)
    (hr : r ≤ |I - (k : ℝ)| / √k) :
    r * √k ≤ waitSum k W - (k : ℝ) ∨
      r * √k - 1 ≤ ((k - 1 : ℕ) : ℝ) - waitSum (k - 1) W := by
  have hs : 0 < √(k : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  rcases le_abs.mp ((le_div_iff₀ hs).mp hr) with h | h
  · exact Or.inl (h.trans (sub_le_sub_right hhi _))
  · right
    rw [Nat.cast_sub hk, Nat.cast_one]
    linarith only [h, hlo]

/-- The optimizing positive tilt is `u / (1 + u)`, with `u = r / √k`. -/
private theorem upper_deviation_le {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    expSeqLaw 1 {W | r * √k ≤ waitSum k W - (k : ℝ)} ≤
      ENNReal.ofReal (exp (-((k : ℝ) * (r / √k - log (1 + r / √k))))) := by
  have hs : 0 < √(k : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  let u := r / √k
  have hu : 0 < u := div_pos hr hs
  have hp : 0 < 1 + u := by positivity
  have hθ : u / (1 + u) < 1 := (div_lt_one hp).mpr (by linarith)
  have hscale : (k : ℝ) * u = r * √k := by
    unfold u
    conv_lhs => lhs; rw [← sq_sqrt (Nat.cast_nonneg k)]
    field_simp
  refine le_trans
    (le_trans (measure_mono ?_) (chernoff_waitSum hθ k (exp_pos ((k : ℝ) * u)))) ?_
  · intro W hW
    apply exp_le_exp.mpr
    calc (k : ℝ) * u = u / (1 + u) * ((k : ℝ) * u + k) := by field_simp; ring
      _ ≤ u / (1 + u) * waitSum k W := by
        rw [hscale]
        exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp hW) (by positivity)
  · have hinv : (1 - u / (1 + u))⁻¹ = 1 + u := by
      rw [show 1 - u / (1 + u) = (1 + u)⁻¹ by field_simp; ring, inv_inv]
    rw [hinv, show (1 + u) ^ k = exp (k * log (1 + u)) by rw [exp_natCast_mul, exp_log hp],
      ← exp_sub, ← neg_sub, ← mul_sub]

/-- A negative tilt gives a Gaussian bound for the centered lower deviation. -/
private theorem lower_deviation_le {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    expSeqLaw 1 {W | x * √m ≤ (m : ℝ) - waitSum m W} ≤ ENNReal.ofReal (exp (-(x ^ 2 / 2))) := by
  have hs : 0 < √(m : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  let t := x / √m
  have ht : 0 < t := div_pos hx hs
  have htx : t * √m = x := div_mul_cancel₀ _ hs.ne'
  have hθ : -t < 1 := (neg_neg_of_pos ht).trans one_pos
  refine le_trans (le_trans (measure_mono ?_)
    (chernoff_waitSum hθ m (exp_pos (-t * ((m : ℝ) - x * √m))))) ?_
  · intro W hW
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_sub_comm.mp hW) (neg_nonpos.mpr ht.le))
  · have hinv : (1 - -t)⁻¹ = exp (-log (1 + t)) := by
      rw [sub_neg_eq_add, exp_neg, exp_log (by positivity)]
    rw [hinv, ← exp_natCast_mul, ← exp_sub]
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    have hsq : (m : ℝ) * t ^ 2 = x ^ 2 := by
      rw [← sq_sqrt (Nat.cast_nonneg m), ← mul_pow, mul_comm, htx]
    have hlog := mul_le_mul_of_nonneg_left (sub_half_sq_le_log_one_add ht.le) (Nat.cast_nonneg m)
    linear_combination hlog + hsq / 2 - x * htx

/-- A downward excursion of more than five standard deviations requires `k > 25`. -/
private theorem lower_deviation_index {W : ℕ → ℝ} (hW : ∀ i, 0 < W i) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 5 < r) (h : r * √k - 1 ≤ ((k - 1 : ℕ) : ℝ) - waitSum (k - 1) W) :
    26 ≤ k := by
  have hS : 0 ≤ waitSum (k - 1) W := sum_nonneg fun i _ => (hW i).le
  rw [Nat.cast_sub hk, Nat.cast_one] at h
  have hs : 0 < √(k : ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hle : r ≤ √(k : ℝ) := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_self_sqrt (Nat.cast_nonneg k)]
    linarith only [h, hS]
  have hsq := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 5)).mp (hr.trans_le hle)
  norm_num at hsq
  exact hsq

private theorem shifted_lower_deviation_le {k : ℕ} (hk : 26 ≤ k) {r : ℝ} (hr : 5 < r) :
    expSeqLaw 1 {W | r * √k - 1 ≤ ((k - 1 : ℕ) : ℝ) - waitSum (k - 1) W} ≤
      ENNReal.ofReal (exp (-((r - 1 / 5) ^ 2 / 2))) := by
  have hs : 5 ≤ √(k : ℝ) := by
    apply le_sqrt_of_sq_le
    norm_num
    exact le_trans (by norm_num) hk
  refine le_trans (measure_mono ?_)
    (lower_deviation_le (m := k - 1) (by omega) (x := r - 1 / 5) (by linarith))
  intro W hW
  simp only [Set.mem_ofPred_eq] at hW ⊢
  refine le_trans ?_ hW
  calc (r - 1 / 5) * √((k - 1 : ℕ) : ℝ) ≤ (r - 1 / 5) * √k := by
        exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _)))
          (by linarith)
    _ ≤ r * √k - 1 := by linarith only [hs]

/-- The upper and lower contributions to the score tail for indices below `100`. -/
theorem measure_small_score_le {I : (ℕ → ℝ) → ℝ} {y : (ℕ → ℝ) → ℕ}
    (hbr : ∀ᵐ W ∂expSeqLaw 1, 1 ≤ y W ∧ waitSum (y W - 1) W ≤ I W ∧ I W ≤ waitSum (y W) W)
    {r : ℝ} (hr : 5 < r) :
    expSeqLaw 1 {W | (y W : ℝ) < 100 ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal (0.18 * exp (-(5 / 6 * (r - 5)))) +
        ENNReal.ofReal (74 * exp (-((r - 1 / 5) ^ 2 / 2))) := by
  let U := fun k : ℕ => {W | r * √k ≤ waitSum k W - (k : ℝ)}
  let L := fun k : ℕ => {W | r * √k - 1 ≤ ((k - 1 : ℕ) : ℝ) - waitSum (k - 1) W}
  have hsub : {W | (y W : ℝ) < 100 ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤ᵐ[expSeqLaw 1]
      (⋃ k ∈ Ico 1 100, U k) ∪ (⋃ k ∈ Ico 26 100, L k) := by
    filter_upwards [hbr, ae_expSeqLaw_pos one_pos] with W hW hp
    rintro ⟨hk, hd⟩
    have hk' : y W < 100 := by exact_mod_cast hk
    rcases bracketed_score_deviation hW.1 hW.2.1 hW.2.2 hd with h | h
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨y W, mem_Ico.mpr ⟨hW.1, hk'⟩, h⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr
        ⟨y W, mem_Ico.mpr ⟨lower_deviation_index hp hW.1 hr h, hk'⟩, h⟩)
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_biUnion_finset_le _ _).trans ?_) ((measure_biUnion_finset_le _ _).trans ?_)))
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (small_score_upper_sum_le hr.le))
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
    exact sum_le_sum fun _ hk => upper_deviation_le (mem_Ico.mp hk).1 (by linarith)
  · refine le_trans (sum_le_card_nsmul _ _ (ENNReal.ofReal (exp (-((r - 1 / 5) ^ 2 / 2))))
      (fun _ hk => shifted_lower_deviation_le (mem_Ico.mp hk).1 hr)) ?_
    rw [Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    norm_num

end Percolation.CrossingRate

/-! ### Maximal score bounds on geometric bins -/

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Percolation.CrossingRate

variable {I : (ℕ → ℝ) → ℝ} {y : (ℕ → ℝ) → ℕ}
  (hbr : ∀ᵐ W ∂expSeqLaw 1, 1 ≤ y W ∧ waitSum (y W - 1) W ≤ I W ∧ I W ≤ waitSum (y W) W)

include hbr in
/-- It suffices to check the smaller linear term and the larger variance penalty. -/
private theorem measure_score_bin_le {lo hi r t b : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hbin : ∀ k : ℕ, (k : ℝ) ∈ Set.Ico lo hi →
      b ≤ t * (r * √k - 1) - (k : ℝ) * t ^ 2 / (2 * (1 - t))) :
    expSeqLaw 1 {W | (y W : ℝ) ∈ Set.Ico lo hi ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal (2 * exp (-b)) := by
  have hp := ENNReal.ofReal_le_ofReal (expSeqLaw_sup_martingale_le (b := b) ht ht' ⌈hi⌉₊ true)
  have hm := ENNReal.ofReal_le_ofReal (expSeqLaw_sup_martingale_le (b := b) ht ht' ⌈hi⌉₊ false)
  rw [ofReal_measureReal] at hp hm
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, neg_sub] at hp hm
  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add hp hm))
  filter_upwards [hbr] with W hW
  rintro ⟨hk, hr⟩
  have hN : y W ≤ ⌈hi⌉₊ := Nat.cast_le.mp (hk.2.le.trans (Nat.le_ceil hi))
  have hb := hbin (y W) hk
  rcases bracketed_score_deviation hW.1 hW.2.1 hW.2.2 hr with h | h
  · exact Or.inl ⟨y W, hN, hb.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left
      ((sub_le_self _ zero_le_one).trans h) ht.le) _)⟩
  · refine Or.inr ⟨y W - 1, (Nat.sub_le _ _).trans hN, hb.trans (sub_le_sub
      (mul_le_mul_of_nonneg_left h ht.le) ?_)⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg t))
      (mul_nonneg zero_le_two (sub_nonneg.mpr ht'.le))

/-- Sum a common two-sided bound over consecutive bins. The index count stays symbolic. -/
private theorem measure_score_bins_le (q : ℕ → ℝ) (n : ℕ) {r b : ℝ}
    (hbin : ∀ j, expSeqLaw 1 {W | (y W : ℝ) ∈ Set.Ico (q j) (q (j + 1)) ∧
      r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤ ENNReal.ofReal (2 * exp (-b))) :
    expSeqLaw 1 {W | (y W : ℝ) ∈ Set.Ico (q 0) (q n) ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal ((n : ℝ) * 2 * exp (-b)) := by
  let A := fun j => {W | (y W : ℝ) ∈ Set.Ico (q j) (q (j + 1)) ∧
    r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)}
  refine le_trans (measure_mono (t := ⋃ j ∈ range n, A j) ?_)
    ((measure_biUnion_finset_le _ _).trans ?_)
  · rintro W ⟨hk, hr⟩
    obtain ⟨j, hj, hjk⟩ := Set.mem_iUnion₂.mp (Ico_subset_biUnion_Ico n q hk)
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hjk, hr⟩
  · refine le_trans (sum_le_card_nsmul _ _ _ fun j _ => hbin j) ?_
    rw [card_range, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]

/-- Normalize a tilt `t / s` at the reference scale `s`. Replacing it by its cap `ε` in the
correction terms loses the same amount on either side of the bracket. -/
private theorem normalized_exponent_le {s t ε r k : ℝ} (hs : 0 < s) (hk : 0 ≤ k)
    (ht : t / s ≤ ε) (hε : ε < 1) :
    t * (r * (√k / s)) - ε - t ^ 2 * (√k / s) ^ 2 / (2 * (1 - ε)) ≤
      t / s * (r * √k - 1) - k * (t / s) ^ 2 / (2 * (1 - t / s)) := by
  apply sub_le_sub
  · rw [mul_sub, mul_one, show t / s * (r * √k) = t * (r * (√k / s)) by ring]
    exact sub_le_sub_left ht _
  · rw [div_pow, div_pow, sq_sqrt hk, show k * (t ^ 2 / s ^ 2) = t ^ 2 * (k / s ^ 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos (sub_pos.mpr hε))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) zero_le_two)

include hbr in
private theorem measure_dyadic_score_bin_le {r : ℝ} (hr : 5 ≤ r) (j : ℕ) :
    expSeqLaw 1 {W | (y W : ℝ) ∈ Set.Ico (100 * 2 ^ j) (100 * 2 ^ (j + 1)) ∧
      r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤ ENNReal.ofReal (2 * exp (-(7.9 + 3 * (r - 5)))) := by
  let s := √((100 : ℝ) * 2 ^ j)
  have hs : 10 ≤ s := le_sqrt_of_sq_le (by
    rw [show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
  have hs' : 0 < s := by linarith
  have hs2 : s ^ 2 = 100 * 2 ^ j := sq_sqrt (by positivity)
  have ht : 3 / s ≤ 0.3 := (div_le_iff₀ hs').mpr (by linarith)
  refine measure_score_bin_le hbr (div_pos (by norm_num : (0 : ℝ) < 3) hs')
    (ht.trans_lt (by norm_num)) ?_
  intro k hk
  have hu : 1 ≤ √(k : ℝ) / s := (one_le_div hs').mpr (sqrt_le_sqrt hk.1)
  have hu' : √(k : ℝ) / s ≤ √2 := by
    apply le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt (Nat.cast_nonneg k), div_le_iff₀ (by positivity), hs2]
    exact hk.2.le.trans_eq (by ring)
  exact (medium_score_exponent_le hu hu' hr).trans
    (normalized_exponent_le hs' (Nat.cast_nonneg k) ht (by norm_num))

include hbr in
/-- Twenty-four dyadic bins control both deviations for indices from `100` to `exp 20`. -/
theorem measure_medium_score_le {r : ℝ} (hr : 5 ≤ r) :
    expSeqLaw 1 {W | 100 ≤ (y W : ℝ) ∧ (y W : ℝ) < exp 20 ∧
        r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal (48 * exp (-(7.9 + 3 * (r - 5)))) := by
  have h := measure_score_bins_le (fun j => 100 * 2 ^ j) 24 (measure_dyadic_score_bin_le hbr hr)
  rw [show ((24 : ℕ) : ℝ) * 2 = 48 by norm_num] at h
  refine le_trans (measure_mono ?_) h
  rintro W ⟨hlo, hhi, hd⟩
  exact ⟨⟨by simpa only [pow_zero, mul_one] using hlo, hhi.trans medium_score_bins_cover⟩, hd⟩

/-- In logarithmic bins, the normalized square root is within `exp (±0.2)` of one. -/
private theorem log_bin_scale {k : ℝ} (j : ℕ)
    (hk : k ∈ Set.Ico (exp (20 + 0.8 * j)) (exp (20 + 0.8 * ((j + 1 : ℕ) : ℝ)))) :
    exp (-0.2) ≤ √k / exp (10.2 + 0.4 * j) ∧ √k / exp (10.2 + 0.4 * j) ≤ exp 0.2 := by
  constructor
  · rw [le_div_iff₀ (exp_pos _), ← exp_add]
    apply le_sqrt_of_sq_le
    rw [sq, ← exp_add]
    exact le_trans (exp_le_exp.mpr (by linarith)) hk.1
  · rw [div_le_iff₀ (exp_pos _), ← exp_add, sqrt_le_iff, sq, ← exp_add]
    refine ⟨(exp_pos _).le, hk.2.le.trans (exp_le_exp.mpr ?_)⟩
    push_cast
    linarith

/-- The tilt `t / s` gives a quadratic cost at `t` and at least linear growth thereafter. -/
private theorem log_bin_exponent_le {t r u : ℝ} (ht : 5 ≤ t) (hr : t ≤ r)
    (hu : exp (-0.2) ≤ u) (hu' : u ≤ exp 0.2) :
    0.47 * t ^ 2 + 0.8 * t * (r - t) ≤
      t * (r * u) - 0.001 - t ^ 2 * u ^ 2 / (2 * (1 - 0.001)) := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have ht2 : 25 ≤ t ^ 2 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) ht 2
  have hu0 : 0.8 ≤ u := by linarith only [hu, add_one_le_exp (-0.2)]
  have hg := mul_le_mul_of_nonneg_left (large_score_exponent_le hu hu') (sq_nonneg t)
  have hl := mul_le_mul_of_nonneg_left hu0 (mul_nonneg ht0 (sub_nonneg.mpr hr))
  linear_combination hg + hl + 0.001 / 25 * ht2

include hbr in
private theorem measure_log_score_bin_le {r t : ℝ} (ht : 5 ≤ t) (ht' : t ≤ 20) (hr : t ≤ r)
    (j : ℕ) :
    expSeqLaw 1 {W | (y W : ℝ) ∈ Set.Ico (exp (20 + 0.8 * j))
        (exp (20 + 0.8 * ((j + 1 : ℕ) : ℝ))) ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal (2 * exp (-(0.47 * t ^ 2 + 0.8 * t * (r - t)))) := by
  let s := exp (10.2 + 0.4 * j)
  have hs : 20000 ≤ s := score_scale_le_exp_ten.trans (exp_le_exp.mpr (by
    linarith only [Nat.cast_nonneg (α := ℝ) j]))
  have hs' : 0 < s := exp_pos _
  have hcap : t / s ≤ 0.001 := (div_le_iff₀ hs').mpr (by linarith only [hs, ht'])
  refine measure_score_bin_le hbr (div_pos (by linarith only [ht] : 0 < t) hs')
    (hcap.trans_lt (by norm_num)) ?_
  intro k hk
  obtain ⟨hu, hu'⟩ := log_bin_scale j hk
  exact (log_bin_exponent_le ht hr hu hu').trans
    (normalized_exponent_le hs' (Nat.cast_nonneg k) hcap (by norm_num))

include hbr in
/-- The large-index bound is Gaussian up to `r = 20` and exponential beyond it. -/
theorem measure_large_score_le {r : ℝ} (hr : 5 ≤ r) :
    expSeqLaw 1 {W | exp 20 ≤ (y W : ℝ) ∧ (y W : ℝ) ≤ exp 60030 ∧
        r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ENNReal.ofReal (if r ≤ 20 then 152000 * exp (-(0.47 * r ^ 2))
        else 152000 * exp (-(188 + 16 * (r - 20)))) := by
  have ht : 5 ≤ min r 20 := le_min hr (by norm_num)
  have h := measure_score_bins_le (fun j => exp (20 + 0.8 * j)) 76000
    (measure_log_score_bin_le hbr ht (min_le_right _ _) (min_le_left _ _))
  rw [show ((76000 : ℕ) : ℝ) * 2 = 152000 by norm_num] at h
  refine le_trans (measure_mono ?_) (h.trans_eq ?_)
  · rintro W ⟨hlo, hhi, hd⟩
    exact ⟨⟨by simpa only [Nat.cast_zero, mul_zero, add_zero] using hlo,
      hhi.trans_lt (exp_lt_exp.mpr (by norm_num))⟩, hd⟩
  · split_ifs with h20
    · rw [min_eq_left h20, sub_self, mul_zero, add_zero]
    · rw [min_eq_right (not_le.mp h20).le, show (0.47 : ℝ) * 20 ^ 2 = 188 by norm_num,
        show (0.8 : ℝ) * 20 = 16 by norm_num]

end Percolation.CrossingRate

/-! ### Mean excess of the bracketed score -/

open MeasureTheory ProbabilityTheory Real
open ENNReal (ofReal)
open scoped ENNReal

namespace Percolation.CrossingRate

private noncomputable def scoreIntegral (p : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (√27), ofReal (2 * r) * p r

private theorem scoreIntegral_add {p q : ℝ → ℝ≥0∞} (hp : Measurable p) :
    scoreIntegral (fun r => p r + q r) = scoreIntegral p + scoreIntegral q := by
  unfold scoreIntegral
  simp_rw [mul_add]
  exact lintegral_add_left (f := fun r => ofReal (2 * r) * p r) (by fun_prop) _

private theorem five_le_sqrt_cutoff : (5 : ℝ) ≤ √27 := le_sqrt_of_sq_le (by norm_num)

/-- Integral of the linear-exponent bound, including its prefactor and initial cost. -/
private theorem linear_score_integral {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d) :
    ∫⁻ r in Set.Ioi a, ofReal (2 * r) * ofReal (c * exp (-(b + d * (r - a)))) =
      ofReal (c * exp (-b) * (2 * a / d + 2 / d ^ 2)) := by
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c * exp (-b)), ← lintegral_exp_linear ha hd,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro r
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity),
    neg_add, exp_add]
  congr 1
  ring

private theorem small_gaussian_integral_le :
    scoreIntegral (fun r => ofReal (74 * exp (-((r - 1 / 5) ^ 2 / 2)))) ≤
      ofReal (74 * (10 / 4.8) * exp (-(4.8 ^ 2 / 2))) := by
  rw [show (4.8 : ℝ) = 5 - 1 / 5 by norm_num,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 74 * (10 / (5 - 1 / 5))),
    ← lintegral_exp_shift (by norm_num : (1 : ℝ) / 5 ≤ 5),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono_set (Set.Ioi_subset_Ioi five_le_sqrt_cutoff)) ?_
  apply setLIntegral_mono' measurableSet_Ioi
  intro r hr
  have h : 2 * r ≤ 10 / (5 - 1 / 5) * (r - 1 / 5) := by linarith only [hr.out]
  rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

private theorem small_score_integral_le :
    scoreIntegral (fun r => ofReal (0.18 * exp (-(5 / 6 * (r - 5)))) +
      ofReal (74 * exp (-((r - 1 / 5) ^ 2 / 2)))) ≤ ofReal 2.70 := by
  have hl : scoreIntegral (fun r => ofReal (0.18 * exp (-(5 / 6 * (r - 5))))) ≤
      ofReal (0.18 * (12 + 72 / 25)) := by
    have h := linear_score_integral (b := 0) (by norm_num : (0 : ℝ) ≤ 5)
      (by norm_num : (0 : ℝ) ≤ 0.18) (by norm_num : (0 : ℝ) < 5 / 6)
    rw [show (2 : ℝ) * 5 / (5 / 6) + 2 / (5 / 6) ^ 2 = 12 + 72 / 25 by norm_num] at h
    simp only [zero_add, neg_zero, exp_zero, mul_one] at h
    exact (lintegral_mono_set (Set.Ioi_subset_Ioi five_le_sqrt_cutoff)).trans_eq h
  rw [scoreIntegral_add]
  · refine (add_le_add hl small_gaussian_integral_le).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal small_score_integral_lt.le
  · fun_prop

private theorem medium_score_integral_le :
    scoreIntegral (fun r => ofReal (48 * exp (-(7.9 + 3 * (r - 5))))) ≤ ofReal 0.07 := by
  refine le_trans (lintegral_mono_set (Set.Ioi_subset_Ioi five_le_sqrt_cutoff)) ?_
  rw [linear_score_integral (by norm_num) (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  convert medium_score_integral_lt.le using 1
  ring

/-- Extend the Gaussian part to the whole half-line; only pay for the linear part above 20. -/
private theorem large_score_integral_le :
    scoreIntegral (fun r => ofReal (if r ≤ 20 then 152000 * exp (-(0.47 * r ^ 2))
      else 152000 * exp (-(188 + 16 * (r - 20))))) ≤ ofReal 1.1 := by
  have hgauss := lintegral_exp_gaussian (sqrt_nonneg 27) (by norm_num : (0 : ℝ) < 0.47)
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)] at hgauss
  refine le_trans (lintegral_mono_set (Set.Ioi_subset_Ioc_union_Ioi (b := (20 : ℝ))))
    ((lintegral_union_le _ _ _).trans ?_)
  refine le_trans (add_le_add (b := ofReal 152000 * ofReal (exp (-(0.47 * 27)) / 0.47))
    (d := ofReal (152000 * exp (-188) * (2 * 20 / 16 + 2 / 16 ^ 2))) ?_ ?_) ?_
  · rw [← hgauss, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set (s := Set.Ioc (√27) 20) Set.Ioc_subset_Ioi_self)
    apply le_of_eq
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [hr.2, ↓reduceIte]
    rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_left_comm]
  · rw [← linear_score_integral (by norm_num) (by norm_num) (by norm_num)]
    apply le_of_eq
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [not_le.mpr hr, ↓reduceIte]
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      mul_assoc 152000 (exp (-188)), ← mul_add, show (2 : ℝ) * 20 = 40 by norm_num]
    exact ENNReal.ofReal_le_ofReal large_score_integral_lt.le

/-- Layer cake on the cutoff event, with no stopping-time hypothesis on the index. -/
private theorem scoreIntegral_eq {Z Y : (ℕ → ℝ) → ℝ} (hZ : Measurable Z) (hY : Measurable Y)
    (hZ₀ : ∀ W, 0 ≤ Z W) :
    (∫⁻ W, ofReal (if Y W ≤ exp 60030 then max (Z W ^ 2 - 27) 0 else 0) ∂expSeqLaw 1) =
      scoreIntegral (fun r => expSeqLaw 1 {W | Y W ≤ exp 60030 ∧ r ≤ Z W}) := by
  have hpt : ∀ W, ofReal (if Y W ≤ exp 60030 then max (Z W ^ 2 - 27) 0 else 0) =
      ∫⁻ r in Set.Ioi (√27), if Y W ≤ exp 60030 ∧ r ≤ Z W then ofReal (2 * r) else 0 := by
    intro W
    by_cases h : Y W ≤ exp 60030
    · simpa only [h, true_and, ↓reduceIte] using lintegral_truncated_sq (hZ₀ W)
    · simp only [h, false_and, ↓reduceIte, ENNReal.ofReal_zero, lintegral_zero]
  rw [lintegral_congr hpt, lintegral_lintegral_swap]
  · apply lintegral_congr
    intro r
    have hA : MeasurableSet {W | Y W ≤ exp 60030 ∧ r ≤ Z W} :=
      (measurableSet_le hY measurable_const).inter (measurableSet_le measurable_const hZ)
    simpa only [Set.indicator_apply, Set.mem_ofPred_eq] using
      lintegral_indicator_const (μ := expSeqLaw 1) hA (ofReal (2 * r))
  · apply Measurable.aemeasurable
    exact Measurable.ite ((measurableSet_le (hY.comp measurable_fst) measurable_const).inter
      (measurableSet_le measurable_snd (hZ.comp measurable_fst)))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)) measurable_const

private theorem score_tail_bound {I : (ℕ → ℝ) → ℝ} {y : (ℕ → ℝ) → ℕ}
    (hbr : ∀ᵐ W ∂expSeqLaw 1, 1 ≤ y W ∧ waitSum (y W - 1) W ≤ I W ∧ I W ≤ waitSum (y W) W)
    {r : ℝ} (hr : 5 < r) :
    expSeqLaw 1 {W | (y W : ℝ) ≤ exp 60030 ∧ r ≤ |I W - (y W : ℝ)| / √(y W : ℝ)} ≤
      ofReal (0.18 * exp (-(5 / 6 * (r - 5)))) + ofReal (74 * exp (-((r - 1 / 5) ^ 2 / 2))) +
      (ofReal (48 * exp (-(7.9 + 3 * (r - 5)))) + ofReal (if r ≤ 20 then
        152000 * exp (-(0.47 * r ^ 2)) else 152000 * exp (-(188 + 16 * (r - 20))))) := by
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
    (measure_small_score_le hbr hr) ((measure_union_le _ _).trans
      (add_le_add (measure_medium_score_le hbr hr.le) (measure_large_score_le hbr hr.le)))))
  rintro W ⟨hy, hd⟩
  rcases lt_or_ge (y W : ℝ) 100 with h | h
  · exact Or.inl ⟨h, hd⟩
  rcases lt_or_ge (y W : ℝ) (exp 20) with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', hd⟩)
  · exact Or.inr (Or.inr ⟨h', hy, hd⟩)

/-- The expected excess above `27` of the squared score is at most `3.87` on the event
`y ≤ exp 60030`, for any measurable pair satisfying the arrival-time bracket almost surely. -/
theorem lintegral_bracketed_score_excess_le {I : (ℕ → ℝ) → ℝ} {y : (ℕ → ℝ) → ℕ}
    (hIm : Measurable I) (hym : Measurable y)
    (hbr : ∀ᵐ W ∂expSeqLaw 1, 1 ≤ y W ∧ waitSum (y W - 1) W ≤ I W ∧ I W ≤ waitSum (y W) W) :
    ∫⁻ W, ENNReal.ofReal (if (y W : ℝ) ≤ Real.exp 60030 then
        max ((|I W - (y W : ℝ)| / √(y W : ℝ)) ^ 2 - 27) 0
      else 0) ∂expSeqLaw 1 ≤ ENNReal.ofReal 3.87 := by
  have hy : Measurable fun W => (y W : ℝ) := measurable_from_nat.comp hym
  have hz : Measurable fun W => |I W - (y W : ℝ)| / √(y W : ℝ) :=
    (continuous_abs.measurable.comp (hIm.sub hy)).div (continuous_sqrt.measurable.comp hy)
  rw [scoreIntegral_eq hz hy (fun _ => by positivity)]
  refine le_trans ?_ (le_trans (add_le_add small_score_integral_le
    (add_le_add medium_score_integral_le large_score_integral_le)) ?_)
  · rw [← scoreIntegral_add (p := fun r => ofReal (48 * exp (-(7.9 + 3 * (r - 5)))))
        (by fun_prop), ← scoreIntegral_add]
    · apply setLIntegral_mono' measurableSet_Ioi
      intro r hr
      exact mul_le_mul_of_nonneg_left (score_tail_bound hbr (five_le_sqrt_cutoff.trans_lt hr))
        zero_le
    · fun_prop
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Percolation.CrossingRate
