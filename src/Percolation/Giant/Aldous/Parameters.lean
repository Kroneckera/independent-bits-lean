/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Parameters of the counterexample to Aldous's conjecture

Outline: `GUIDE.md` §8.7; mathematical source: catalog Theorem 5.6
(`docs/05-giant-component-concentration-and-aldous.md`), the flat-level counterexample.

The tree `G_{ℓ,A}` has `ℓ` legs of length `ℓ` and a special leg of length
`k = ℓ (⌊√ℓ⌋ + 1)` (`AldousTree.specialLength`), so `ℓ^{3/2} < k ≤ 2 ℓ^{3/2}` and `N = ℓ² + k + 1`
vertices. This file collects the real bounds of the counterexample and their limits as `ℓ → ∞`:

* `AldousTree.secondBound ℓ = k / N → 0`, the bound for the second largest cluster;
* `AldousTree.earlyBound t ℓ → 0` for `t < 1 / 2` and `AldousTree.lateBound t ℓ → 0` for `t > 6`,
  the bounds for the mean curve and its distance to `1`;
* `AldousTree.probLow ℓ → 1 - e⁻¹` and `AldousTree.probHigh ℓ → e^{-3/2}`, the lower bounds for
  `P(T(s) ≤ 1)` and `P(T(s) ≥ 3 / 2)` at a tuned level, and
  `AldousTree.one_div_twentyFive_lt`: the limit `c₀ = (1 - e⁻¹) e^{-3/2} / (4 (1 - e⁻¹ + e^{-3/2}))`
  of the variance bound exceeds `1 / 25`;
* `AldousTree.IsTuned s ℓ A`: the level `s` is tuned to `G_{ℓ,A}`, and
  `AldousTree.eventually_isTuned`: every level `s ∈ (0, 1)` is tuned to `G_{ℓ, tunedCount s ℓ}` for
  large `ℓ`.
-/

@[expose] public section

open Filter Topology

namespace Percolation

namespace AldousTree

/-- The length `k = ℓ (⌊√ℓ⌋ + 1)` of the special leg, between `ℓ^{3/2}` and `2 ℓ^{3/2}`. -/
def specialLength (ℓ : ℕ) : ℕ :=
  ℓ * (Nat.sqrt ℓ + 1)

/-- The special leg is at least as long as the other legs. -/
theorem le_specialLength (ℓ : ℕ) : ℓ ≤ specialLength ℓ :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The bound `k / N` for the second largest fraction. -/
noncomputable def secondBound (ℓ : ℕ) : ℝ :=
  specialLength ℓ / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)

/-- The bound for the mean fraction of the largest cluster at early times. -/
noncomputable def earlyBound (t : ℝ) (ℓ : ℕ) : ℝ :=
  (1 + ℓ * Real.exp (2 * Real.log ℓ * t) + 2 * specialLength ℓ) /
    ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)

/-- The bound for the mean fraction outside the largest cluster at late times. -/
noncomputable def lateBound (t : ℝ) (ℓ : ℕ) : ℝ :=
  (ℓ ^ 3 * Real.exp (-(Real.log ℓ / 6 * t)) + specialLength ℓ) /
    ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)

/-- The lower bound of `P(T(s) ≤ 1)` at a tuned level. -/
noncomputable def probLow (ℓ : ℕ) : ℝ :=
  1 - Real.exp (-1) - 8 * ℓ / specialLength ℓ - specialLength ℓ * Real.exp (-ℓ)

/-- The lower bound of `P(T(s) ≥ 3 / 2)` at a tuned level. -/
noncomputable def probHigh (ℓ : ℕ) : ℝ :=
  Real.exp (-(3 / 2)) - 8 * ℓ * Real.exp (Real.log ℓ / 4) / specialLength ℓ

/-- The level `s` is tuned to `G_{ℓ,A}`: the gap `g = s N - 1 - A ℓ` lies in `[k / 4, 3 k / 4]`,
and `k < s N`. -/
structure IsTuned (s : ℝ) (ℓ A : ℕ) : Prop where
  /-- There are at most `ℓ` core legs. -/
  le : A ≤ ℓ
  /-- The special leg is shorter than the level: `k < s N`. -/
  lt : (specialLength ℓ : ℝ) < s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)
  /-- The gap is at least `k / 4`. -/
  le_gap : (specialLength ℓ : ℝ) / 4 ≤ s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) - 1 - A * ℓ
  /-- The gap is at most `3 k / 4`. -/
  gap_le : s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) - 1 - A * ℓ ≤ 3 * specialLength ℓ / 4

/-- The number of core legs tuned to the level `s`. -/
noncomputable def tunedCount (s : ℝ) (ℓ : ℕ) : ℕ :=
  min ⌊(s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) - 1 - specialLength ℓ / 2) / ℓ⌋₊ ℓ

/-! ### Limits -/

private theorem tendsto_rpow_nat {c : ℝ} (hc : c < 0) :
    Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp tendsto_natCast_atTop_atTop
  rw [neg_neg] at h
  exact h

private theorem tendsto_exp_log_mul {c : ℝ} (hc : c < 0) :
    Tendsto (fun ℓ : ℕ => Real.exp (Real.log ℓ * c)) atTop (𝓝 0) := by
  refine (tendsto_rpow_nat hc).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  change (ℓ : ℝ) ^ c = Real.exp (Real.log ℓ * c)
  rw [Real.rpow_def_of_pos hpos]

private theorem tendsto_inv_sqrt_nat :
    Tendsto (fun ℓ : ℕ => (√(ℓ : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem specialLength_cast (ℓ : ℕ) :
    (specialLength ℓ : ℝ) = (ℓ : ℝ) * ((Nat.sqrt ℓ : ℝ) + 1) := by
  unfold specialLength
  push_cast
  ring

private theorem secondBound_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    secondBound ℓ ≤ 2 * (√(ℓ : ℝ))⁻¹ := by
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < ℓ := by linarith
  set s := √(ℓ : ℝ) with hs_def
  have hsq : s ^ 2 = (ℓ : ℝ) := Real.sq_sqrt hpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hsne : s ≠ 0 := hs0.ne'
  have hs1 : 1 ≤ s := by nlinarith
  have hm : (Nat.sqrt ℓ : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hk : (specialLength ℓ : ℝ) ≤ 2 * (ℓ : ℝ) * s := by
    rw [specialLength_cast]
    nlinarith [mul_nonneg hpos.le (sub_nonneg.2 hs1)]
  have hD : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 + specialLength ℓ + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (specialLength ℓ)
    linarith
  unfold secondBound
  calc (specialLength ℓ : ℝ) / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)
      ≤ (specialLength ℓ : ℝ) / (ℓ : ℝ) ^ 2 := by gcongr
    _ ≤ 2 * (ℓ : ℝ) * s / (ℓ : ℝ) ^ 2 := by gcongr
    _ = 2 * s⁻¹ := by
      rw [← hsq]
      field_simp

/-- The second largest fraction is at most `k / N → 0`. -/
theorem tendsto_secondBound : Tendsto secondBound atTop (𝓝 0) := by
  have h := tendsto_inv_sqrt_nat.const_mul 2
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
  · unfold secondBound
    positivity
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using secondBound_le hℓ

private theorem earlyBound_le (t : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    earlyBound t ℓ ≤ (ℓ : ℝ) ^ (2 * t - 1) + 3 * secondBound ℓ := by
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hE : Real.exp (2 * Real.log ℓ * t) = (ℓ : ℝ) ^ (2 * t) := by
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hk1 : (1 : ℝ) ≤ specialLength ℓ := by
    have h0 : 0 < specialLength ℓ := Nat.mul_pos (by omega) (Nat.succ_pos _)
    have h1 : 1 ≤ specialLength ℓ := h0
    exact_mod_cast h1
  have hD : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 + specialLength ℓ + 1 := by linarith
  have hD0 : (0 : ℝ) < (ℓ : ℝ) ^ 2 + specialLength ℓ + 1 := by positivity
  unfold earlyBound secondBound
  rw [hE]
  calc (1 + (ℓ : ℝ) * (ℓ : ℝ) ^ (2 * t) + 2 * specialLength ℓ) /
        ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)
      ≤ ((ℓ : ℝ) * (ℓ : ℝ) ^ (2 * t) + 3 * specialLength ℓ) /
        ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) := by
        gcongr ?_ / _
        linarith
    _ = (ℓ : ℝ) * (ℓ : ℝ) ^ (2 * t) / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)
          + 3 * (specialLength ℓ / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)) := by ring
    _ ≤ (ℓ : ℝ) * (ℓ : ℝ) ^ (2 * t) / (ℓ : ℝ) ^ 2
          + 3 * (specialLength ℓ / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)) := by gcongr
    _ = (ℓ : ℝ) ^ (2 * t - 1)
          + 3 * (specialLength ℓ / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)) := by
        congr 1
        rw [Real.rpow_sub hpos, Real.rpow_one]
        field_simp

/-- **The mean curve vanishes before the time `1 / 2`.** -/
theorem tendsto_earlyBound {t : ℝ} (ht : t < 1 / 2) : Tendsto (earlyBound t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_nat (c := 2 * t - 1) (by linarith)).add
    (tendsto_secondBound.const_mul 3)
  rw [mul_zero, zero_add] at h
  refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
  · unfold earlyBound
    positivity
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using earlyBound_le t hℓ

private theorem lateBound_le (t : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    lateBound t ℓ ≤ Real.exp (Real.log ℓ * (1 - t / 6)) + secondBound ℓ := by
  have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hD : (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 + specialLength ℓ + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (specialLength ℓ)
    linarith
  have hexp : Real.exp (Real.log ℓ * (1 - t / 6))
      = (ℓ : ℝ) * Real.exp (-(Real.log ℓ / 6 * t)) := by
    rw [show Real.log ℓ * (1 - t / 6) = Real.log ℓ + -(Real.log ℓ / 6 * t) by ring,
      Real.exp_add, Real.exp_log hpos]
  unfold lateBound secondBound
  rw [hexp, add_div]
  refine add_le_add ?_ le_rfl
  calc (ℓ : ℝ) ^ 3 * Real.exp (-(Real.log ℓ / 6 * t)) / ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1)
      ≤ (ℓ : ℝ) ^ 3 * Real.exp (-(Real.log ℓ / 6 * t)) / (ℓ : ℝ) ^ 2 := by gcongr
    _ = (ℓ : ℝ) * Real.exp (-(Real.log ℓ / 6 * t)) := by
        rw [div_eq_iff (pow_ne_zero 2 hpos.ne')]
        ring

/-- **The mean curve tends to one after the time `6`.** -/
theorem tendsto_lateBound {t : ℝ} (ht : 6 < t) : Tendsto (lateBound t) atTop (𝓝 0) := by
  have h := (tendsto_exp_log_mul (c := 1 - t / 6) (by linarith)).add tendsto_secondBound
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
  · unfold lateBound
    positivity
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ using lateBound_le t hℓ

/-- The bound `probLow ℓ` tends to `P(E ≤ 1) = 1 - e⁻¹` for the first edge `E` of the special
leg. -/
theorem tendsto_probLow : Tendsto probLow atTop (𝓝 (1 - Real.exp (-1))) := by
  have h1 : Tendsto (fun ℓ : ℕ => 8 * (ℓ : ℝ) / specialLength ℓ) atTop (𝓝 0) := by
    have h := tendsto_inv_sqrt_nat.const_mul 8
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
    · positivity
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have hs : (0 : ℝ) < √(ℓ : ℝ) := Real.sqrt_pos.mpr hpos
      have hsm : √(ℓ : ℝ) ≤ (Nat.sqrt ℓ : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ.le
      have hm1 : (0 : ℝ) < (Nat.sqrt ℓ : ℝ) + 1 := by positivity
      rw [specialLength_cast]
      calc 8 * (ℓ : ℝ) / ((ℓ : ℝ) * ((Nat.sqrt ℓ : ℝ) + 1))
          = 8 / ((Nat.sqrt ℓ : ℝ) + 1) := by
            rw [div_eq_div_iff (mul_ne_zero hpos.ne' hm1.ne') hm1.ne']
            ring
        _ ≤ 8 / √(ℓ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hs hsm
        _ = 8 * (√(ℓ : ℝ))⁻¹ := by ring
  have h2 : Tendsto (fun ℓ : ℕ => (specialLength ℓ : ℝ) * Real.exp (-(ℓ : ℝ))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      tendsto_natCast_atTop_atTop).const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
    · positivity
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
      have hm : (Nat.sqrt ℓ : ℝ) ≤ ℓ := by exact_mod_cast Nat.sqrt_le_self ℓ
      have hk : (specialLength ℓ : ℝ) ≤ 2 * (ℓ : ℝ) ^ 2 := by
        rw [specialLength_cast]
        nlinarith [mul_nonneg hℓ0 (sub_nonneg.2 hm), mul_nonneg hℓ0 (sub_nonneg.2 hℓ1)]
      calc (specialLength ℓ : ℝ) * Real.exp (-(ℓ : ℝ))
          ≤ 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ℓ : ℝ)) := by gcongr
        _ = 2 * ((ℓ : ℝ) ^ 2 * Real.exp (-(ℓ : ℝ))) := by ring
  have hc : Tendsto (fun _ : ℕ => 1 - Real.exp (-1)) atTop (𝓝 (1 - Real.exp (-1))) :=
    tendsto_const_nhds
  have h := (hc.sub h1).sub h2
  rw [sub_zero, sub_zero] at h
  unfold probLow
  exact h

/-- The bound `probHigh ℓ` tends to `P(E > 3 / 2) = e^{-3/2}`. -/
theorem tendsto_probHigh : Tendsto probHigh atTop (𝓝 (Real.exp (-(3 / 2)))) := by
  have h1 : Tendsto (fun ℓ : ℕ => 8 * (ℓ : ℝ) * Real.exp (Real.log ℓ / 4) / specialLength ℓ)
      atTop (𝓝 0) := by
    have h := (tendsto_exp_log_mul (c := -1 / 4) (by norm_num)).const_mul 8
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun ℓ => ?_) ?_ h
    · positivity
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have hpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
      have hs : (0 : ℝ) < √(ℓ : ℝ) := Real.sqrt_pos.mpr hpos
      have hsm : √(ℓ : ℝ) ≤ (Nat.sqrt ℓ : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ.le
      have hm1 : (0 : ℝ) < (Nat.sqrt ℓ : ℝ) + 1 := by positivity
      have hsexp : √(ℓ : ℝ) = Real.exp (Real.log ℓ * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
      have hneg : Real.exp (Real.log ℓ * (-1 / 4)) = Real.exp (Real.log ℓ / 4) / √(ℓ : ℝ) := by
        rw [hsexp, ← Real.exp_sub]
        congr 1
        ring
      rw [specialLength_cast]
      calc 8 * (ℓ : ℝ) * Real.exp (Real.log ℓ / 4) / ((ℓ : ℝ) * ((Nat.sqrt ℓ : ℝ) + 1))
          = 8 * Real.exp (Real.log ℓ / 4) / ((Nat.sqrt ℓ : ℝ) + 1) := by
            rw [div_eq_div_iff (mul_ne_zero hpos.ne' hm1.ne') hm1.ne']
            ring
        _ ≤ 8 * Real.exp (Real.log ℓ / 4) / √(ℓ : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hs hsm
        _ = 8 * Real.exp (Real.log ℓ * (-1 / 4)) := by
            rw [hneg]
            ring
  have hc : Tendsto (fun _ : ℕ => Real.exp (-(3 / 2))) atTop (𝓝 (Real.exp (-(3 / 2)))) :=
    tendsto_const_nhds
  have h := hc.sub h1
  rw [sub_zero] at h
  unfold probHigh
  exact h

/-- The constant `c₀ = (1 - e⁻¹) e^{-3/2} / (4 (1 - e⁻¹ + e^{-3/2})) ≈ 0.0412` exceeds `1 / 25`. -/
theorem one_div_twentyFive_lt :
    1 / 25 < (1 - Real.exp (-1)) * Real.exp (-(3 / 2)) / 4 /
      ((1 - Real.exp (-1)) + Real.exp (-(3 / 2))) := by
  have hx : Real.exp (-1) < 3679 / 10000 := Real.exp_neg_one_lt_d9.trans_le (by norm_num)
  -- `exp (3 / 2) < 4.4867`, since `exp (3 / 2) ^ 2 = exp 1 ^ 3 < 2.72 ^ 3`
  have he : Real.exp (3 / 2) ^ 2 < (44867 / 10000) ^ 2 := by
    calc Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          norm_num
      _ < (272 / 100) ^ 3 := by
          gcongr
          exact Real.exp_one_lt_d9.trans_le (by norm_num)
      _ < _ := by norm_num
  have hy : 2228 / 10000 < Real.exp (-(3 / 2)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) he).trans (by norm_num)
  have ha : 6321 / 10000 < 1 - Real.exp (-1) := by linarith
  rw [div_div, lt_div_iff₀ (by linarith)]
  linarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hy)]

/-- **Every level can be tuned**: for large `ℓ`, the level `s ∈ (0, 1)` is tuned to
`G_{ℓ, tunedCount s ℓ}`. -/
theorem eventually_isTuned {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ∀ᶠ ℓ in atTop, IsTuned s ℓ (tunedCount s ℓ) := by
  obtain ⟨hs₀, hs₁⟩ := hs
  set σ := min s (1 - s)
  have hσ : 0 < σ := lt_min hs₀ (sub_pos.2 hs₁)
  filter_upwards [(tendsto_order.1 tendsto_secondBound).2 (σ / 2) (half_pos hσ),
    eventually_ge_atTop 9, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / σ)]
    with ℓ hsm h9 hbig
  have hℓ : (9 : ℝ) ≤ ℓ := by exact_mod_cast h9
  have hm : (3 : ℝ) ≤ Nat.sqrt ℓ := by exact_mod_cast Nat.le_sqrt.2 (by omega)
  have hK4 : 4 * (ℓ : ℝ) ≤ specialLength ℓ := by
    rw [specialLength, Nat.cast_mul, Nat.cast_succ]
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ Nat.sqrt ℓ + 1 by linarith)
      (show (0 : ℝ) ≤ ℓ by linarith)
    linarith only [this]
  set K : ℝ := ((specialLength ℓ : ℕ) : ℝ) with hKdef
  set N : ℝ := (ℓ : ℝ) ^ 2 + K + 1 with hN
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hN₀ : 0 < N := by positivity
  rw [secondBound, div_lt_iff₀ hN₀] at hsm
  have hσN : 2 ≤ σ * N := by
    have hℓN : (ℓ : ℝ) ≤ N := by
      have := le_self_pow₀ (show (1 : ℝ) ≤ ℓ by linarith) two_ne_zero
      linarith only [this, hK, hN]
    calc (2 : ℝ) ≤ ℓ * σ := (div_le_iff₀ hσ).1 hbig
      _ ≤ N * σ := mul_le_mul_of_nonneg_right hℓN hσ.le
      _ = σ * N := mul_comm _ _
  have h₁ : σ * N ≤ s * N := mul_le_mul_of_nonneg_right (min_le_left _ _) hN₀.le
  have h₂ : σ * N ≤ (1 - s) * N := mul_le_mul_of_nonneg_right (min_le_right _ _) hN₀.le
  set x : ℝ := s * N - 1 - K / 2 with hx
  have hx₀ : 0 ≤ x := by linarith only [hsm, hσN, h₁, hx]
  have hxℓ : x < (ℓ : ℝ) ^ 2 := by linarith only [hsm, hσN, h₂, hN, hx]
  have hℓ₀ : (0 : ℝ) < ℓ := by linarith
  set F := ⌊x / ℓ⌋₊
  have hF₁ : (F : ℝ) * ℓ ≤ x := (le_div_iff₀ hℓ₀).1 (Nat.floor_le (div_nonneg hx₀ hℓ₀.le))
  have hF₂ : x < (F + 1) * ℓ := (div_lt_iff₀ hℓ₀).1 (Nat.lt_floor_add_one _)
  have hFℓ : F ≤ ℓ := by
    have : (F : ℝ) * ℓ < ℓ * ℓ := hF₁.trans_lt (hxℓ.trans_eq (sq _))
    exact_mod_cast (lt_of_mul_lt_mul_right this hℓ₀.le).le
  have hA : tunedCount s ℓ = F := min_eq_left hFℓ
  rw [hA]
  exact ⟨hFℓ, by linarith only [hsm, h₁, hσN], by linarith only [hF₁, hK, hx],
    by linarith only [hF₂, hK4, hx]⟩

end AldousTree

end Percolation
