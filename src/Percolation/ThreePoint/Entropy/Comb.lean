/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Percolation.ThreePoint.Entropy.Fan

/-!
# Combs

The comb with `n ≥ 2` rails is the fan over a path with `n` edges, its *rails*, without the two
outer spokes. The `n - 1` other spokes are its *teeth*. Let the rails be open with probability `β`
and the teeth with probability `τ`, and let `θ = β (1 - τ)`. The law of the partition of the root
and the two ends of the path is `combLaw β τ m`, where `n = m + 2`; it is the law of the bond
network `Network.fan (m + 1)`, in which the two outer spokes have probability zero.

* `combLaw_alone_zero`, `rootCov_combLaw`: **the defect and the covariance**,
  `δ = β θ ^ (n - 1)` and
  `v / δ = (n - 1) τ (1 - β) / (1 - θ) + β τ ^ 2 (1 - θ ^ (n - 1)) / (1 - θ) ^ 2`.
* `combLaw_fair`: for fair edges `δ = 2 / 4 ^ n` and
  `v / δ = n / 3 - 1 / 9 - (2 / 9) / 4 ^ (n - 1)`.
* `tendsto_rootCov_combLaw_div`: for fixed `β, τ` and `n → ∞` the quotient `v / (δ log (1 / δ))`
  tends to `combLimit β τ = τ (1 - β) / ((1 - θ) log (1 / θ))`.
* `combLimit_lt`, `tendsto_combLimit`: this limit is less than `1 / 4`, and it tends to `1 / 4` for
  `τ = 1 - β → 0`.
-/

@[expose] public section

open BernoulliCube Filter Topology Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The network and its law -/

/-- The law of the partition of the root `0` and the ends `1`, `2` of the path of the comb with
`m + 2` rails of probability `β` and `m + 1` teeth of probability `τ`: the fan whose two outer
spokes are closed. -/
noncomputable def combLaw (β τ : ℝ) (m : ℕ) : Setoid (Fin 3) → ℝ :=
  (Network.fan (m + 1)).termLaw Sum.inl
    (Sum.elim (fun i => if i = 0 ∨ i = Fin.last _ then 0 else τ) fun _ => β)

/-- Without the edge `{0, 1}` the triangle consists of two edges. -/
private theorem lawJoin_hyperedgeLaw_zero (S : Finset (Fin 3)) (μ : Setoid (Fin 3) → ℝ) :
    lawJoin (hyperedgeLaw S 0) μ = μ := by
  funext π
  rw [lawJoin_apply, sum_eq_single_of_mem ⊥ (mem_univ _) fun σ _ hσ => by
    simp [hyperedgeLaw_apply, hσ.symm]]
  simp [hyperedgeLaw_apply]

/-- The fan without its first spoke is a series of equal pieces. -/
private theorem termLaw_fan_eq_seriesPow (β τ : ℝ) (m : ℕ) :
    (Network.fan m).termLaw Sum.inl (Sum.elim (fun i => if i = 0 then 0 else τ) fun _ => β) =
      seriesPow (twoEdgeLaw β τ) m := by
  induction m with
  | zero => simp [Network.termLaw_fan_zero, lawJoin_hyperedgeLaw_zero]
  | succ m ih =>
    have h1 : (fun i : Fin (m + 3) => if i = 0 then 0 else τ) ∘ Fin.castSucc =
        fun i => if i = 0 then 0 else τ := funext fun i => by simp
    have h2 : (if Fin.last (m + 2) = 0 then 0 else τ) = τ := by simp
    rw [Network.termLaw_fan_succ_of_bias, seriesPow_succ, ← ih, h1, h2]
    rfl

/-- The comb is a series of `m + 1` equal pieces, each with one rail and one tooth, and of a last
rail. -/
theorem combLaw_eq (β τ : ℝ) (m : ℕ) :
    combLaw β τ m = lawSeries (seriesPow (twoEdgeLaw β τ) m) (twoEdgeLaw β 0) := by
  have h1 : (fun i : Fin (m + 3) => if i = 0 ∨ i = Fin.last _ then 0 else τ) ∘ Fin.castSucc =
      fun i => if i = 0 then 0 else τ := funext fun i => by simp [i.castSucc_lt_last.ne]
  have h2 : (if Fin.last (m + 2) = 0 ∨ Fin.last (m + 2) = Fin.last _ then 0 else τ) = 0 := by simp
  rw [combLaw, Network.termLaw_fan_succ_of_bias, ← termLaw_fan_eq_seriesPow, h1, h2]
  rfl

/-- The law of the comb is the law of a bond network. -/
theorem combLaw_mem_bondLaws {β τ : ℝ} (hβ : β ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1) (m : ℕ) :
    combLaw β τ m ∈ bondLaws (Fin 3) :=
  combLaw_eq β τ m ▸ lawSeries_mem_bondLaws
    (seriesPow_mem_bondLaws (twoEdgeLaw_mem_bondLaws hβ hτ) m)
    (twoEdgeLaw_mem_bondLaws hβ ⟨le_rfl, zero_le_one⟩)

/-! ### The formulas -/

section Formulas

variable {β τ : ℝ}

/-- **The defect of the comb** with `m + 2` rails: all rails are open and all teeth are closed. -/
theorem combLaw_alone_zero (β τ : ℝ) (m : ℕ) :
    combLaw β τ m (alone 0) = β * (β * (1 - τ)) ^ (m + 1) := by
  rw [combLaw_eq, lawSeries_alone_zero, seriesPow_alone_zero, twoEdgeLaw_alone_zero,
    twoEdgeLaw_alone_zero]
  ring

/-- **The covariance of the comb** with `m + 2` rails, for `θ = β (1 - τ) ≠ 1`. -/
theorem rootCov_combLaw (hθ : β * (1 - τ) ≠ 1) (m : ℕ) :
    rootCov (combLaw β τ m) 0 1 2 = combLaw β τ m (alone 0) *
      ((m + 1) * (τ * (1 - β) / (1 - β * (1 - τ))) +
        β * τ ^ 2 * (1 - (β * (1 - τ)) ^ (m + 1)) / (1 - β * (1 - τ)) ^ 2) := by
  rw [combLaw_alone_zero, combLaw_eq, rootCov_lawSeries (sum_seriesPow (sum_twoEdgeLaw β τ) m)
    (sum_twoEdgeLaw β 0), rootCov_seriesPow_twoEdgeLaw hθ, rootCov_twoEdgeLaw,
    twoEdgeLaw_alone_zero, connProb_twoEdgeLaw_zero_one]
  ring

/-- **The comb with fair edges** and `n = m + 2` rails: `δ = 2 / 4 ^ n` and
`v / δ = n / 3 - 1 / 9 - (2 / 9) / 4 ^ (n - 1)`. -/
theorem combLaw_fair (m : ℕ) : combLaw (1 / 2) (1 / 2) m (alone 0) = 2 / 4 ^ (m + 2) ∧
    rootCov (combLaw (1 / 2) (1 / 2) m) 0 1 2 / combLaw (1 / 2) (1 / 2) m (alone 0) =
      ((m + 2 : ℕ) : ℝ) / 3 - 1 / 9 - 2 / 9 / 4 ^ (m + 1) := by
  have h4 : (1 / 2 * (1 - 1 / 2) : ℝ) ^ (m + 1) = 1 / 4 ^ (m + 1) := by
    rw [← one_div_pow]
    norm_num
  have h0 : combLaw (1 / 2) (1 / 2) m (alone 0) = 2 / 4 ^ (m + 2) := by
    rw [combLaw_alone_zero, h4]
    field_simp
    ring
  refine ⟨h0, ?_⟩
  rw [rootCov_combLaw (by norm_num), mul_div_cancel_left₀ _ (by rw [h0]; positivity), h4]
  push_cast
  ring

end Formulas

/-! ### The limit -/

/-- The limit of `v / (δ log (1 / δ))` for combs with more and more rails of probability `β` and
teeth of probability `τ`. -/
noncomputable def combLimit (β τ : ℝ) : ℝ :=
  τ * (1 - β) / ((1 - β * (1 - τ)) * Real.log (1 / (β * (1 - τ))))

/-- **Long combs.** For fixed `β, τ ∈ (0, 1)` the quotient `v / (δ log (1 / δ))` tends to
`combLimit β τ` as the number of rails tends to infinity. -/
theorem tendsto_rootCov_combLaw_div {β τ : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    Tendsto (fun m => rootCov (combLaw β τ m) 0 1 2 /
      (combLaw β τ m (alone 0) * Real.log (1 / combLaw β τ m (alone 0)))) atTop
        (𝓝 (combLimit β τ)) := by
  set θ := β * (1 - τ) with hθ
  have hθ0 : 0 < θ := mul_pos hβ.1 (sub_pos.2 hτ.2)
  have hθ1 : θ < 1 := (mul_lt_of_lt_one_right hβ.1 (sub_lt_self 1 hτ.1)).trans hβ.2
  have hlog : 0 < Real.log (1 / θ) := Real.log_pos ((one_lt_div hθ0).2 hθ1)
  have hδ : ∀ m, 0 < combLaw β τ m (alone 0) := fun m => by
    rw [combLaw_alone_zero]
    exact mul_pos hβ.1 (pow_pos hθ0 _)
  set A := τ * (1 - β) / (1 - θ) with hA
  -- divide numerator and denominator by `m + 1`
  have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun m : ℕ => θ ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun m : ℕ => A + β * τ ^ 2 * (1 - θ ^ (m + 1)) / (1 - θ) ^ 2 *
      (1 / ((m : ℝ) + 1))) atTop (𝓝 A) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (β * τ ^ 2)).div_const
      ((1 - θ) ^ 2) |>.mul hinv |>.const_add A
    simpa using h
  have hden : Tendsto (fun m : ℕ => Real.log (1 / θ) + Real.log (1 / β) * (1 / ((m : ℝ) + 1)))
      atTop (𝓝 (Real.log (1 / θ))) := by
    simpa using (hinv.const_mul (Real.log (1 / β))).const_add (Real.log (1 / θ))
  have h := hnum.div hden hlog.ne'
  rw [combLimit, ← hθ, ← div_div]
  refine h.congr fun m => ?_
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hL : Real.log (1 / combLaw β τ m (alone 0)) =
      (m + 1) * Real.log (1 / θ) + Real.log (1 / β) := by
    rw [combLaw_alone_zero, ← hθ, one_div, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_inv, Real.log_mul hβ.1.ne' (pow_pos hθ0 _).ne', Real.log_pow]
    push_cast
    ring
  rw [rootCov_combLaw (hθ ▸ hθ1.ne), ← hθ, mul_div_mul_left _ _ (hδ m).ne', hL, Pi.div_apply,
    ← mul_div_mul_left _ _ hm.ne']
  refine congrArg₂ (· / ·) ?_ ?_
  · rw [hA]
    field_simp
  · field_simp

/-- **Combs stay below `1 / 4`**: the limit of `v / (δ log (1 / δ))` is less than `1 / 4`. -/
theorem combLimit_lt {β τ : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) :
    combLimit β τ < 1 / 4 := by
  set θ := β * (1 - τ) with hθ
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ.2
  have hθ0 : 0 < θ := mul_pos hβ.1 h1τ
  have hθ1 : θ < 1 := (mul_lt_of_lt_one_right hβ.1 (sub_lt_self 1 hτ.1)).trans hβ.2
  -- `x = √θ`
  set x := √θ with hx
  have hx0 : 0 < x := Real.sqrt_pos.2 hθ0
  have hxx : x * x = θ := Real.mul_self_sqrt hθ0.le
  have hx1 : x < 1 := by
    rw [hx, Real.sqrt_lt' one_pos]
    simpa using hθ1
  -- `τ (1 - β) ≤ (1 - x) ^ 2`
  have hnum : τ * (1 - β) ≤ (1 - x) ^ 2 := by
    have h := two_mul_le_add_sq (√β) (√(1 - τ))
    rw [Real.sq_sqrt hβ.1.le, Real.sq_sqrt h1τ.le, mul_assoc, ← Real.sqrt_mul hβ.1.le, ← hθ,
      ← hx] at h
    linarith
  -- `log (1 / x) > 2 (1 - x) / (1 + x)`
  have hlog : 2 * (1 - x) / (1 + x) < Real.log (1 / x) := by
    have h := Real.lt_log_one_add_of_pos (x := (1 - x) / x) (div_pos (sub_pos.2 hx1) hx0)
    have e1 : 1 + (1 - x) / x = 1 / x := by
      field_simp
      ring
    have e2 : 2 * ((1 - x) / x) / ((1 - x) / x + 2) = 2 * (1 - x) / (1 + x) := by
      field_simp
      ring
    rwa [e1, e2] at h
  have hlogθ : Real.log (1 / θ) = 2 * Real.log (1 / x) := by
    rw [← hxx, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hx0.ne' hx0.ne']
    ring
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hL : 0 < Real.log (1 / θ) := Real.log_pos ((one_lt_div hθ0).2 hθ1)
  rw [combLimit, ← hθ, div_lt_iff₀ (mul_pos h1θ hL), hlogθ]
  rw [div_lt_iff₀ (by linarith)] at hlog
  have h2 := mul_lt_mul_of_pos_left hlog (sub_pos.2 hx1)
  rw [← hxx]
  linarith

/-- **Combs come close to `1 / 4`**: for `τ = 1 - β` the limit tends to `1 / 4` as `τ → 0`. -/
theorem tendsto_combLimit : Tendsto (fun τ => combLimit (1 - τ) τ) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  -- `log (1 - τ) / τ → -1`
  have hderiv : HasDerivAt (fun τ : ℝ => Real.log (1 - τ)) (-1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by simp)
    simpa using h
  have hslope : Tendsto (fun τ : ℝ => τ⁻¹ * Real.log (1 - τ)) (𝓝[>] 0) (𝓝 (-1)) := by
    have h := hderiv.tendsto_slope_zero_right
    simpa using h
  have hlin : Tendsto (fun τ : ℝ => -(2 * (2 - τ))) (𝓝[>] 0) (𝓝 (-(2 * (2 - 0)))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := (hslope.mul hlin).inv₀ (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  have h1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have hlog : Real.log (1 / ((1 - τ) * (1 - τ))) = -(2 * Real.log (1 - τ)) := by
    rw [one_div, Real.log_inv, Real.log_mul h1.ne' h1.ne']
    ring
  have hL : Real.log (1 - τ) ≠ 0 := (Real.log_neg h1 (by linarith [hτ.1])).ne
  have h2 : 1 - (1 - τ) * (1 - τ) = τ * (2 - τ) := by ring
  have h3 : 2 - τ ≠ 0 := by linarith [hτ.2]
  have h4 := hτ.1.ne'
  rw [combLimit, hlog, h2, sub_sub_cancel]
  field_simp

end Percolation
