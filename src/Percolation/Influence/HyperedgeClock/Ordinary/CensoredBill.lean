/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ChargeInsertion
public import Percolation.Influence.HyperedgeClock.Ordinary.MarkElimination

/-!
# The ordinary fixed-age bill at censoring

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

open Real (exp sqrt)

private theorem insertion_budget {s P M : ℝ} (hs : 1 ≤ s) (hsM : s ≤ M)
    (hp : P ≤ M) :
    P * (1 + 4 * (1 + sqrt s)) + s * (sqrt P / 2) ≤ 10 * sqrt s * M := by
  have hM := zero_le_one.trans (hs.trans hsM)
  have hs0 := zero_le_one.trans hs
  have hs1 := Real.one_le_sqrt.mpr hs
  have hmain := mul_le_mul hp (show 1 + 4 * (1 + sqrt s) ≤ 9 * sqrt s by
    linarith only [hs1]) (by positivity) hM
  have hbonus : s * (sqrt P / 2) ≤ sqrt s * M := by
    calc
      _ ≤ s * sqrt M := mul_le_mul_of_nonneg_left
        ((half_le_self (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt hp)) hs0
      _ = sqrt s * (sqrt s * sqrt M) := by rw [← mul_assoc, Real.mul_self_sqrt hs0]
      _ ≤ sqrt s * (sqrt M * sqrt M) := by gcongr
      _ = sqrt s * M := by rw [Real.mul_self_sqrt hM]
  linarith only [hmain, hbonus]

private theorem censored_sqrt {n : ℝ} (hn : 1 ≤ n) (L : ℝ) :
    sqrt (stepThresh n L true) * n ^ 4 = exp L := by
  have hn0 := zero_lt_one.trans_le hn
  rw [stepThresh_true, zpow_neg, zpow_ofNat, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), two_mul, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 4 hn0.ne'), one_mul]

private theorem censored_threshold_le {n L : ℝ} (hn : 1 ≤ n) (hL : L ≤ 32 + stepCutoff n) :
    stepThresh n L true ≤ stopThreshold n := by
  have hpow : 1 ≤ n ^ 4 := one_le_pow₀ hn
  rw [stepThresh_true, zpow_neg, zpow_ofNat]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hpow)) (inv_le_one_of_one_le₀ hpow))).trans ?_
  exact Real.exp_le_exp.mpr (by linarith only [hL])

private theorem bill_algebra {Q s M N U : ℝ} (hs : 1 ≤ s) (hm : 0 < M) (hn : 0 ≤ N)
    (hu : sqrt s * N = U) (h : s * Q ≤ 10 * sqrt s * M) : U / M * Q ≤ 10 * N := by
  have hpos := Real.sqrt_pos.mpr (zero_lt_one.trans_le hs)
  rw [← hu, div_mul_eq_mul_div, div_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ = N * (s * Q) := by
      rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hs)]
      ring
    _ ≤ N * (10 * sqrt s * M) := mul_le_mul_of_nonneg_left h hn
    _ = _ := by ring

variable (G : Network V E) (a b : V) (s : ClockState V E)

open scoped Classical in
private theorem censored_scaled_rate (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    (n : ℝ) {L : ℝ} (hL : 0 < L) :
    let q := fun e => (1 - exp (-L)) * s.rate e
    fixedAgeBill G a b s n L true = 1 + exp L / s.totalRate *
      markedPoissonExp q (fun _ π _ _ =>
        ∑ e, if isQualOcc G s.eqv a b (stepThresh n L true) π e then q e else 0) := by
  intro q
  have h : exp L - 1 = exp L * (1 - exp (-L)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [fixedAgeBill_true_markElim G a b s hs hM n hL, h, mul_div_right_comm, mul_assoc]
  congr 2
  rw [← markedPoissonExp_const_mul]
  congr 1
  funext m π _ _
  simp only [q, mul_sum, mul_ite, mul_zero]

/-- Censoring pays one unit for the retention floor. The qualified part costs at most
`10 n⁴` throughout the ordinary age window, including the endpoints. -/
theorem censored_fixedAgeBill_le (hs : ∀ e, 0 ≤ s.rate e) {n L : ℝ}
    (hn : 10 ^ 5 ≤ n) (hL : 12 ≤ L) (hLub : L ≤ 32 + stepCutoff n)
    (hM : stopThreshold n ≤ s.totalRate) :
    fixedAgeBill G a b s n L true ≤ 1 + 10 * n ^ 4 := by
  have hm := (stopThreshold_pos n).trans_le hM
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hscale := censored_sqrt hn1 L
  rcases le_total (stepThresh n L true) 1 with h | h
  · have hb : exp L ≤ n ^ 4 := hscale.ge.trans
      (mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr h))
    exact (fixedAgeBill_bounds G a b s hs hm n hL0.le true).2.trans
      (hb.trans (by linarith only [show 0 ≤ n ^ 4 by positivity]))
  let q := fun e => (1 - exp (-L)) * s.rate e
  have hq (e : E) : 0 ≤ q e := mul_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL0.le))) (hs e)
  have hqM : ∑ e, q e ≤ s.totalRate := sum_le_sum fun e _ =>
    mul_le_of_le_one_left (hs e) (sub_le_self _ (Real.exp_pos _).le)
  have hSM := (censored_threshold_le hn1 hLub).trans hM
  rw [censored_scaled_rate G a b s hs hm n hL0]
  exact add_le_add (le_refl _) (bill_algebra h hm (by positivity) hscale
    ((qualified_rate_mul_le G s.eqv a b hq h).trans (insertion_budget h hSM hqM)))

end Percolation.Influence.HyperedgeClock
