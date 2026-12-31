/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ReverseHypercontractivity
public import BernoulliCube.Tools.Analysis.IntegralRpow

/-!
# How strongly increasing events of fair bits are correlated

For increasing events `A` and `B` of fair bits let `z j` be the product of the influences of bit `j`
on `A` and on `B`. The covariance of the two events is at least

`(1 / 8) ∑ j, z j / (1 + log (1 / z j))`

(`sum_influence_mul_div_le_bernCov`; a bit with `z j = 0` contributes `0`). In the covariance
formula `bernCov_eq_sum_intervalIntegral` the term of bit `j` is the integral over `t` of the mean
of `E(D_j 1_A | R) E(D_j 1_B | R)`, where `R` contains every bit with probability `t`. For
`t ≤ 1 / 2` the two factors share few bits, and by reverse hypercontractivity
(`rpow_mul_le_meanProdCondOn`) the mean is at least `z j ^ (1 / (1 - t)) ≥ z j ^ (1 + 2 t)`. The
integral of the last function over `[0, 1 / 2]` is at least `z j / (2 (1 + log (1 / z j)))`
(`Real.div_le_integral_rpow`).
-/

@[expose] public section

open Finset Real

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Adding over the coins.** For increasing events `A` and `B` of fair bits let `z j` be the
product of the influences of bit `j` on the two events. The covariance of `A` and `B` is at least
`1 / 8` of the sum over `j` of `z j / (1 + log (1 / z j))`. -/
theorem sum_influence_mul_div_le_bernCov {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) :
    1 / 8 * ∑ j, influence (fun _ => 1 / 2) (A.indicator 1) j *
        influence (fun _ => 1 / 2) (B.indicator 1) j /
          (1 - log (influence (fun _ => 1 / 2) (A.indicator 1) j *
            influence (fun _ => 1 / 2) (B.indicator 1) j)) ≤
      bernCov (fun _ => 1 / 2) (A.indicator 1) (B.indicator 1) := by
  have hhalf : IsBias fun _ : ι => (1 / 2 : ℝ) := fun _ => ⟨by norm_num, by norm_num⟩
  have h01 : ∀ {A : Set (ι → Bool)}, IsUpperSet A → ∀ j x,
      coordDeriv (A.indicator (1 : (ι → Bool) → ℝ)) j x = 0 ∨
        coordDeriv (A.indicator (1 : (ι → Bool) → ℝ)) j x = 1 := fun {A} hA j x => by
    have h := coordDeriv_indicator_sq hA j x
    rcases eq_or_ne (coordDeriv (A.indicator (1 : (ι → Bool) → ℝ)) j x) 0 with h0 | h0
    · exact .inl h0
    · exact .inr (mul_left_cancel₀ h0 (by rw [← sq, h, mul_one]))
  rw [bernCov_eq_sum_intervalIntegral, mul_sum]
  refine sum_le_sum fun j _ => ?_
  set z := influence (fun _ => 1 / 2) (A.indicator 1) j *
    influence (fun _ => 1 / 2) (B.indicator 1) j with hz
  set I : ℝ → ℝ := fun t => bernExp (fun _ => t) fun r =>
    meanProdCondOn (fun _ => 1 / 2) (coordDeriv (A.indicator 1) j) (coordDeriv (B.indicator 1) j)
      {i | r i = true} with hI
  have hz0 : 0 ≤ z := mul_nonneg (influence_nonneg hhalf hA.monotone_indicator_one j)
    (influence_nonneg hhalf hB.monotone_indicator_one j)
  have hle1 : ∀ {A : Set (ι → Bool)}, IsUpperSet A →
      influence (fun _ => 1 / 2) (A.indicator 1) j ≤ 1 := fun hA => by
    rw [influence_indicator_eq_bernProb _ hA]
    exact bernProb_le_one hhalf _
  have hz1 : z ≤ 1 := by
    rw [← one_mul (1 : ℝ)]
    exact mul_le_mul (hle1 hA) (hle1 hB) (influence_nonneg hhalf hB.monotone_indicator_one j)
      zero_le_one
  have hcont : Continuous I := (continuous_bernExp _).comp (continuous_pi fun _ => continuous_id)
  have hInn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ I t := fun t ht =>
    bernExp_nonneg (fun _ => ht) fun r => meanProdCondOn_nonneg hhalf
      (coordDeriv_nonneg hA.monotone_indicator_one j)
      (coordDeriv_nonneg hB.monotone_indicator_one j) _
  -- the integral of the term of bit `j`
  have hint : z / (2 * (1 - log z)) ≤ ∫ t in (0 : ℝ)..1, I t := by
    rcases hz0.eq_or_lt with h | hzpos
    · rw [← h, zero_div]
      exact intervalIntegral.integral_nonneg zero_le_one hInn
    calc z / (2 * (1 - log z)) ≤ ∫ t in (0 : ℝ)..(1 / 2), z ^ (1 + 2 * t) :=
          div_le_integral_rpow hzpos hz1
      _ ≤ ∫ t in (0 : ℝ)..(1 / 2), I t := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ (hcont.intervalIntegrable _ _)
          fun t ht => ?_
        · exact (continuous_const.rpow (by fun_prop) fun _ => .inl hzpos.ne').intervalIntegrable _ _
        · have ht1 : 0 < 1 - t := by linarith [ht.2]
          refine le_trans ?_ (rpow_mul_le_meanProdCondOn ht.1 (by linarith [ht.2]) (h01 hA j)
            (h01 hB j))
          refine rpow_le_rpow_of_exponent_ge hzpos hz1 ?_
          rw [div_le_iff₀ ht1]
          have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
          linarith
      _ ≤ ∫ t in (0 : ℝ)..1, I t := by
        refine intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num) ?_
          (hcont.intervalIntegrable _ _)
        exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
          (.of_forall fun t ht => hInn t ⟨ht.1.le, ht.2⟩)
  calc 1 / 8 * (z / (1 - log z)) = 1 / 2 * (1 - 1 / 2) * (z / (2 * (1 - log z))) := by
        rw [mul_comm 2 (1 - log z), ← div_div]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (by norm_num)

end BernoulliCube
