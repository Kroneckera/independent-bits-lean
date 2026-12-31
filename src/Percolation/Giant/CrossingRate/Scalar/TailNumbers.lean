/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Percolation.Giant.CrossingRate.Basic
public import Percolation.Tools.Analysis.ExpEstimates

/-!
# Integral and numerical bounds for the tail factor

The exponential cutoff makes the loss from small endpoint counts negligible. The first two
integrals of the scale weight control the passing probability. A comparison of logarithmic
derivatives then bounds the loss in the tail factor on passing to a child network.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Integrating the reciprocal tail factor -/

open MeasureTheory

namespace Percolation.CrossingRate

/-- The two branches of the reciprocal tail factor meet continuously. -/
@[fun_prop]
theorem continuous_crossingTailPsi : Continuous crossingTailPsi := by
  unfold crossingTailPsi
  fun_prop

/-- On a compact interval the ratio to a fixed initial tail factor is integrable. -/
theorem intervalIntegrable_crossingTailPsi_ratio (n a b : ℝ) :
    IntervalIntegrable (fun v => crossingTailPsi n / crossingTailPsi v) volume a b :=
  (continuous_const.div continuous_crossingTailPsi
    (fun v => (crossingTailPsi_pos v).ne')).intervalIntegrable a b

/-- Above the cutoff the ratio is bounded by the profile at the smallest initial level
when the ratio of the two levels is fixed. -/
theorem crossingTailPsi_ratio_le_exp {n v : ℝ} (hn : 9800 ≤ n) (hv : n ≤ v) :
    crossingTailPsi n / crossingTailPsi v ≤ Real.exp (-(5 * ((v / n) ^ (3 / 5 : ℝ) - 1))) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hb : 1 ≤ n / 9800 := (one_le_div (by norm_num)).mpr hn
  have hx : 1 ≤ v / n := (one_le_div hn0).mpr hv
  have hb' := Real.one_le_rpow hb (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have hx' := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have hsplit : v / 9800 = n / 9800 * (v / n) := by field_simp
  rw [crossingTailPsi, crossingTailPsi, ← Real.exp_sub, Real.exp_le_exp,
    max_eq_left (sub_nonneg.mpr hb'), hsplit,
    Real.mul_rpow (zero_le_one.trans hb) (zero_le_one.trans hx)]
  linarith only [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hx'),
    le_max_left ((n / 9800) ^ (3 / 5 : ℝ) * (v / n) ^ (3 / 5 : ℝ) - 1) 0]

/-- The tangent inequality `z^(2/3) ≤ (1 + 2z)/3` with `z = x^(3/5)`. -/
private theorem two_fifths_le_tangent {x : ℝ} (hx : 0 ≤ x) :
    x ^ (2 / 5 : ℝ) ≤ (1 + 2 * x ^ (3 / 5 : ℝ)) / 3 := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ x ^ (3 / 5 : ℝ) - 1 by linarith only [Real.rpow_nonneg hx (3 / 5)])
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  rw [add_sub_cancel, ← Real.rpow_mul hx, show (3 / 5 * (2 / 3) : ℝ) = 2 / 5 by norm_num] at h
  linarith only [h]

/-- An upper primitive for the rescaled profile, with a nonpositive upper endpoint term. -/
private noncomputable def tailPrimitive (x : ℝ) : ℝ :=
  -((10 * x ^ (3 / 5 : ℝ) + 7) / 45) * Real.exp (-(5 * (x ^ (3 / 5 : ℝ) - 1)))

private noncomputable def tangentProfile (x : ℝ) : ℝ :=
  ((1 + 2 * x ^ (3 / 5 : ℝ)) / 3 / x ^ (2 / 5 : ℝ)) *
    Real.exp (-(5 * (x ^ (3 / 5 : ℝ) - 1)))

private theorem hasDerivAt_tailPrimitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt tailPrimitive (tangentProfile x) x := by
  have hz := (hasDerivAt_id' x).rpow_const (p := 3 / 5) (Or.inl hx.ne')
  have ha := (((hz.const_mul 10).add_const 7).div_const 45).neg
  have hb := (((hz.sub_const 1).const_mul 5).neg).exp
  refine (ha.mul hb).congr_deriv ?_
  unfold tangentProfile
  simp only [Pi.neg_apply]
  rw [show (3 / 5 - 1 : ℝ) = -(2 / 5) by norm_num, Real.rpow_neg hx.le]
  ring

private theorem exp_le_tangentProfile {x : ℝ} (hx : 0 < x) :
    Real.exp (-(5 * (x ^ (3 / 5 : ℝ) - 1))) ≤ tangentProfile x := by
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    ((one_le_div (Real.rpow_pos_of_pos hx _)).mpr (two_fifths_le_tangent hx.le))

private theorem hasDerivAt_scaled_tailPrimitive {n v : ℝ} (hn : 0 < n) (hv : n ≤ v) :
    HasDerivAt (fun u => n * tailPrimitive (u / n)) (tangentProfile (v / n)) v := by
  have hx := div_pos (hn.trans_le hv) hn
  have h := (hasDerivAt_tailPrimitive hx).comp v ((hasDerivAt_id' v).div_const n)
  refine (h.const_mul n).congr_deriv ?_
  field_simp

private theorem scaled_tailPrimitive_sub_le {n U : ℝ} (hn : 0 < n) (hnU : n ≤ U) :
    n * tailPrimitive (U / n) - n * tailPrimitive (n / n) ≤ 17 / 45 * n := by
  have hU := div_pos (hn.trans_le hnU) hn
  have hneg : tailPrimitive (U / n) ≤ 0 := by
    unfold tailPrimitive
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hstart : tailPrimitive 1 = -(17 / 45) := by norm_num [tailPrimitive]
  rw [div_self hn.ne', hstart]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hn.le hneg]

/-- Integrated tail ratio above the cutoff. The estimate is uniform in the upper limit. -/
theorem integral_crossingTailPsi_ratio_le {n U : ℝ} (hn : 9800 ≤ n) (hnU : n ≤ U) :
    (∫ v in n..U, crossingTailPsi n / crossingTailPsi v) ≤ 17 / 45 * n := by
  have hn0 : 0 < n := by linarith only [hn]
  have hcont : ContinuousOn (fun v => n * tailPrimitive (v / n)) (Set.Icc n U) :=
    fun _ hv => (hasDerivAt_scaled_tailPrimitive hn0 hv.1).continuousAt.continuousWithinAt
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hnU).mp
    (intervalIntegrable_crossingTailPsi_ratio n n U)
  refine le_trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hnU hcont
    (g' := fun v => tangentProfile (v / n))
    (fun v hv => (hasDerivAt_scaled_tailPrimitive hn0 hv.1.le).hasDerivWithinAt) hint ?_)
    (scaled_tailPrimitive_sub_le hn0 hnU)
  exact fun v hv => (crossingTailPsi_ratio_le_exp hn hv.1.le).trans
    (exp_le_tangentProfile (div_pos (hn0.trans hv.1) hn0))

end Percolation.CrossingRate

/-! ### Numerical bounds for the crossing-rate tail -/

namespace Percolation.CrossingRate

/-- At the upper cutoff the reciprocal factor is less than nine parts in a thousand. -/
theorem inv_crossingTailPsi_30000_lt : 1 / crossingTailPsi 30000 < 0.009 := by
  have hx : (1.95 : ℝ) < (30000 / 9800 : ℝ) ^ (3 / 5 : ℝ) := by
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    rw [← Real.rpow_natCast ((30000 / 9800 : ℝ) ^ (3 / 5 : ℝ)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 30000 / 9800)]
    norm_num
  have he : (113 : ℝ) < Real.exp 4.75 := by
    have hm : (0.875 : ℝ) ≤ Real.exp (-0.125) := by
      linarith only [Real.add_one_le_exp (-0.125)]
    have h5 : (2.718 : ℝ) ^ 5 ≤ Real.exp 5 := by exact_mod_cast Real.pow_le_exp_natCast 5
    calc
      (113 : ℝ) < 2.718 ^ 5 * 0.875 ^ 2 := by norm_num
      _ ≤ Real.exp 5 * Real.exp (-0.125) ^ 2 := by gcongr
      _ = Real.exp 4.75 := by rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hψ : Real.exp 4.75 ≤ crossingTailPsi 30000 := by
    apply Real.exp_le_exp.mpr
    linarith only [hx, le_max_left ((30000 / 9800 : ℝ) ^ (3 / 5 : ℝ) - 1) 0]
  rw [div_lt_iff₀ (crossingTailPsi_pos _)]
  linarith only [he.trans_le hψ]

/-- The two endpoint losses together cost less than `0.001 * 32 / ψ(n)`. -/
theorem truncation_loss_lt {n u : ℝ} (hn : 9800 ≤ n) (hu : Real.exp n ≤ u) :
    2 * u * Real.exp (-(u / 4)) < 0.001 * 32 / crossingTailPsi n := by
  have hn0 : 0 ≤ n := by linarith only [hn]
  have hu' : 25000 < u := by
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9800)
    exact lt_of_lt_of_le (by norm_num at h; linarith only [h] : (25000 : ℝ) < Real.exp 9800)
      ((Real.exp_le_exp.mpr hn).trans hu)
  have hu0 : 0 < u := by linarith only [hu']
  have hψ : crossingTailPsi n ≤ u := by
    refine le_trans ((Real.log_le_iff_le_exp (crossingTailPsi_pos n)).mp ?_) hu
    exact (log_crossingTailPsi_le hn0).trans (by linarith only [hn0])
  have hc := Real.pow_div_factorial_le_exp (u / 4) (by positivity) 3
  norm_num [Nat.factorial] at hc
  rw [lt_div_iff₀ (crossingTailPsi_pos n), Real.exp_neg, mul_right_comm, ← div_eq_mul_inv,
    div_lt_iff₀ (Real.exp_pos _)]
  calc
    2 * u * crossingTailPsi n ≤ 2 * u * u := by gcongr
    _ < 0.001 * 32 * Real.exp (u / 4) := by
      rw [div_pow] at hc
      have hu24 : 24000 < u := lt_trans (by norm_num) hu'
      linarith only [hc, mul_lt_mul_of_pos_right hu24 (sq_pos_of_pos hu0)]

private theorem integral_shifted_pow {D : ℝ} (hD : 0 < D) (k : ℕ) (a b : ℝ) :
    (∫ L in a..b, (1 - (L + 10) / (2 * D)) ^ k) =
      2 * D * (((1 - (a + 10) / (2 * D)) ^ (k + 1) -
        (1 - (b + 10) / (2 * D)) ^ (k + 1)) / ((k : ℝ) + 1)) := by
  rw [intervalIntegral.integral_comp_add_right (fun x => (1 - x / (2 * D)) ^ k) 10,
    intervalIntegral.integral_comp_sub_div (fun x : ℝ => x ^ k) (by positivity : 2 * D ≠ 0) 1,
    integral_pow, smul_eq_mul]

private theorem scale_endpoint_bounds {q : ℝ} (hq : 1 ≤ q) :
    let D := 9800 * q
    (1 - (12 + Real.log q + 10) / (2 * D)) ∈ Set.Icc (1 - 11 / 9800) 1 ∧
    (1 - (0.44 * D + 10) / (2 * D)) ∈ Set.Icc 0.7794 0.78 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hD : 0 < 2 * (9800 * q) := by positivity
  refine ⟨⟨sub_le_sub_left ?_ _, sub_le_self _ ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hD]
    linarith only [hq, Real.log_le_sub_one_of_pos hq0]
  · exact div_nonneg (by linarith only [Real.log_nonneg hq]) hD.le
  · rw [le_sub_comm, div_le_iff₀ hD]
    linarith only [hq]
  · rw [sub_le_comm, le_div_iff₀ hD]
    linarith

private theorem scale_first_moment_lower {a b : ℝ} (ha : 1 - 11 / 9800 ≤ a)
    (hb : b ∈ Set.Icc 0.7794 0.78) : 0.2329 / 2 ≤ (a ^ 7 - b ^ 7) / 7 := by
  have hlo := pow_le_pow_left₀ (by norm_num) ha 7
  have hhi := pow_le_pow_left₀ (le_trans (by norm_num) hb.1) hb.2 7
  exact le_trans (by norm_num) (div_le_div_of_nonneg_right (sub_le_sub hlo hhi) (by norm_num))

private theorem scale_second_moment_upper {a b : ℝ} (ha : a ∈ Set.Icc (1 - 11 / 9800) 1)
    (hb : 0.7794 ≤ b) : (a ^ 13 - b ^ 13) / 13 ≤ 0.148 / 2 := by
  have hlo := pow_le_pow_left₀ (by norm_num) hb 13
  have hhi : a ^ 13 ≤ 1 := pow_le_one₀ (le_trans (by norm_num) ha.1) ha.2
  exact (div_le_div_of_nonneg_right (sub_le_sub hhi hlo) (by norm_num)).trans (by norm_num)

/-- The averaging interval is nonempty; the integral of its scale weight is at least
`0.2329 D`, and the integral of the square is at most `0.148 D`. -/
theorem scaleWeight_integrals {q : ℝ} (hq : 1 ≤ q) :
    let D := 9800 * q
    let L₀ := 12 + Real.log q
    let L₁ := 0.44 * D
    let w : ℝ → ℝ := fun L => (1 - (L + 10) / (2 * D)) ^ 6
    L₀ < L₁ ∧ 0.2329 * D ≤ (∫ L in L₀..L₁, w L) ∧
      (∫ L in L₀..L₁, w L ^ 2) ≤ 0.148 * D := by
  intro D L₀ L₁ w
  have hq0 := zero_lt_one.trans_le hq
  have hD : 0 < D := by unfold D; positivity
  have ⟨ha, hb⟩ := scale_endpoint_bounds hq
  let a := 1 - (L₀ + 10) / (2 * D)
  let b := 1 - (L₁ + 10) / (2 * D)
  change a ∈ Set.Icc (1 - 11 / 9800) 1 at ha
  change b ∈ Set.Icc 0.7794 0.78 at hb
  have hc : 0 ≤ 2 * D := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold L₀ L₁ D
    linarith only [hq, Real.log_le_sub_one_of_pos hq0]
  · unfold w
    rw [integral_shifted_pow hD, show (6 : ℕ) + 1 = 7 by norm_num,
      show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num]
    calc
      0.2329 * D = 2 * D * (0.2329 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (scale_first_moment_lower ha.1 hb) hc
  · unfold w
    simp_rw [← pow_mul, show (6 : ℕ) * 2 = 12 by norm_num]
    rw [integral_shifted_pow hD, show (12 : ℕ) + 1 = 13 by norm_num,
      show ((12 : ℕ) : ℝ) + 1 = 13 by norm_num]
    calc
      _ ≤ 2 * D * (0.148 / 2) := mul_le_mul_of_nonneg_left (scale_second_moment_upper ha hb.1) hc
      _ = 0.148 * D := by ring

/-- The entropy cost is below `0.098`, giving a two-endpoint pass probability above `0.812`. -/
theorem pass_prob_bounds :
    √(4.0002 * 1.381 * (1 / 1600 : ℝ) * 0.148) / 0.2329 + 0.51 / 1600 < 0.098 ∧
      (0.812 : ℝ) < 2 * Real.exp (-0.098) - 1 := by
  constructor
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  · have h : (0.9902 : ℝ) ≤ Real.exp (-0.0098) := by
      linarith only [Real.add_one_le_exp (-0.0098)]
    have hpow := pow_le_pow_left₀ (by norm_num) h 10
    rw [← Real.exp_natCast_mul, show (↑(10 : ℕ) : ℝ) * -0.0098 = -0.098 by norm_num] at hpow
    norm_num at hpow
    linarith only [hpow]

/-- The chord of `z ↦ z ^ p` from `1` to `1 - x`, evaluated at `1 - t x`. -/
private theorem rpow_chord {p x t : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hx : x ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - t * x) ^ p ≤ t * (1 - (1 - x) ^ p) := by
  have h := (Real.concaveOn_rpow hp.1 hp.2).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (sub_nonneg.mpr hx)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at h
  rw [show 1 - t + t * (1 - x) = 1 - t * x by ring] at h
  linarith only [h]

private theorem half_shift_le_rpow {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 0.442) :
    1 - y / 2 ≤ (1 - y) ^ (2 / 5 : ℝ) := by
  have hb : 1 - (0.442 : ℝ) / 2 ≤ (1 - (0.442 : ℝ)) ^ (2 / 5 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (5 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((1 - (0.442 : ℝ)) ^ (2 / 5 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  have ht : y / 0.442 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy.1 (by norm_num), (div_le_one (by norm_num)).mpr hy.2⟩
  have h := rpow_chord (p := 2 / 5) (by constructor <;> norm_num) (by norm_num : (0.442 : ℝ) ≤ 1) ht
  rw [div_mul_cancel₀ _ (by norm_num : (0.442 : ℝ) ≠ 0)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) ht.1)
  rw [show y / 0.442 * (1 - (1 - 0.442 / 2)) = y / 2 by ring] at h'
  exact sub_le_comm.mp h'

private theorem log_one_sub_half_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 0.442) :
    6 * Real.log (1 - x / 2) ≤ -(5 * (1 - (1 - x) ^ (3 / 5 : ℝ))) := by
  let f (y : ℝ) := -6 * Real.log (1 - y / 2) - 5 * (1 - (1 - y) ^ (3 / 5 : ℝ))
  let d (y : ℝ) := 3 / (1 - y / 2) - 3 * (1 - y) ^ (3 / 5 - 1 : ℝ)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 0.442) : HasDerivAt f (d y) y := by
    have ha : 0 < 1 - y / 2 := by linarith only [hy.2]
    have hb : 0 < 1 - y := by linarith only [hy.2]
    have hlog := (((hasDerivAt_id' y).div_const 2).const_sub 1).log ha.ne'
    have hpow := ((hasDerivAt_id' y).const_sub 1).rpow_const (p := 3 / 5) (Or.inl hb.ne')
    refine ((hlog.const_mul (-6 : ℝ)).sub ((hpow.const_sub 1).const_mul (5 : ℝ))).congr_deriv ?_
    unfold d
    ring
  have hmono : MonotoneOn f (Set.Icc 0 0.442) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' := interior_subset hy
    have ha : 0 < 1 - y / 2 := by linarith only [hy'.2]
    have hb : 0 ≤ 1 - y := by linarith only [hy'.2]
    unfold d
    rw [sub_nonneg, show (3 / 5 - 1 : ℝ) = -(2 / 5) by norm_num, Real.rpow_neg hb,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (half_shift_le_rpow hy')) (by norm_num)
  have h := hmono (Set.left_mem_Icc.mpr (by norm_num)) hx hx.1
  norm_num [f] at h
  linarith only [h]

/-- The scale weight is a lower bound for the fraction of the tail factor retained
when the log threshold drops by `L + 10`. -/
theorem psi_ratio_ge {n L : ℝ} (hn : 9800 ≤ n) (hL0 : 0 ≤ L)
    (hL1 : L ≤ 0.44 * (9800 * (n / 9800) ^ (2 / 5 : ℝ))) :
    (1 - (L + 10) / (2 * (9800 * (n / 9800) ^ (2 / 5 : ℝ)))) ^ 6 ≤
      crossingTailPsi (n - L - 10) / crossingTailPsi n := by
  have hn' : 1 ≤ n / 9800 := (one_le_div (by norm_num)).mpr hn
  have hn0 := zero_lt_one.trans_le hn'
  set s := (n / 9800) ^ (3 / 5 : ℝ)
  set q := (n / 9800) ^ (2 / 5 : ℝ)
  have hs : 1 ≤ s := Real.one_le_rpow hn' (by norm_num)
  have hq : 1 ≤ q := Real.one_le_rpow hn' (by norm_num)
  have hs0 := zero_lt_one.trans_le hs
  have hq0 := zero_lt_one.trans_le hq
  let x := (L + 10) / (9800 * q)
  have hx : x ∈ Set.Icc (0 : ℝ) 0.442 := by
    refine ⟨by unfold x; positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [hL1, hq]
  have hx1 : x ≤ 1 := hx.2.trans (by norm_num)
  have hchord := rpow_chord (p := 3 / 5) (by constructor <;> norm_num) hx1
    (show s⁻¹ ∈ Set.Icc (0 : ℝ) 1 from ⟨by positivity, inv_le_one_of_one_le₀ hs⟩)
  have hscale := mul_le_mul_of_nonneg_left hchord hs0.le
  rw [mul_inv_cancel_left₀ hs0.ne'] at hscale
  have hv : (n - L - 10) / 9800 = n / 9800 * (1 - s⁻¹ * x) := by
    have hsq : s * q = n / 9800 := by
      unfold s q
      rw [← Real.rpow_add hn0]
      norm_num
    rw [mul_sub, mul_one, ← mul_assoc, ← hsq, mul_right_comm s q, mul_inv_cancel₀ hs0.ne',
      one_mul, hsq]
    unfold x
    field_simp
    ring
  have hx' : 0 ≤ 1 - s⁻¹ * x := by
    rw [sub_nonneg, ← div_eq_inv_mul, div_le_one hs0]
    exact hx1.trans hs
  have ha : 0 < 1 - x / 2 := by linarith only [hx1]
  rw [show (L + 10) / (2 * (9800 * q)) = x / 2 by unfold x; ring, crossingTailPsi,
    crossingTailPsi, hv, Real.mul_rpow hn0.le hx', max_eq_left (sub_nonneg.mpr hs),
    ← Real.exp_sub, ← Real.log_le_iff_le_exp (pow_pos ha 6), Real.log_pow]
  change (↑(6 : ℕ) : ℝ) * Real.log (1 - x / 2) ≤
    5 * max (s * (1 - s⁻¹ * x) ^ (3 / 5 : ℝ) - 1) 0 - 5 * (s - 1)
  push_cast
  linarith only [log_one_sub_half_le hx, hscale,
    le_max_left (s * (1 - s⁻¹ * x) ^ (3 / 5 : ℝ) - 1) 0]

/-- The available candidate budget is strictly smaller than the tilted second-moment demand. -/
theorem candidate_budget_lt :
    (0.2 : ℝ) * 0.44 + 610 / 9800 < 0.998 * (0.812 ^ 2 - Real.exp (-20)) * 0.2329 := by
  have he : Real.exp (-20) < 0.001 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_of_lt_of_le (by norm_num [Nat.factorial])
      (Real.pow_div_factorial_le_exp 20 (by norm_num) 3)
  linarith only [he]

end Percolation.CrossingRate
