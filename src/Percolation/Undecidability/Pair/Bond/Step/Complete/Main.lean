/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Complete.SideRatios

/-!
# Completeness of the chart for one arity step

Fix the value leaf at the normalized value on a perturbed old law. The old readings
converge to those of that law as the path scale tends to zero. All the other costs tend
to zero as well, and nonsingular scales occur arbitrarily close to zero from the right.
See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open PosetLaws Filter Topology Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate

variable {G : StepGeom} (T : StepTemplate G) {μ : Setoid (Fin G.n) → ℝ}
  (hμ : μ ∈ bondLaws (Fin G.n)) (hblock : ∀ S, 0 < μ (Setoid.block S))

include hμ

private theorem tendsto_endSum (v : ℝ) :
    Tendsto (fun τ => G.endSum (T.cleanLaw μ v τ)) (𝓝[>] 0) (𝓝 0) := by
  have h (a : G.PPath) := ((T.tendsto_cleanCore_end μ a).const_mul 32).pow 2
  simp only [mul_zero, zero_pow two_ne_zero] at h
  have he := tendsto_finsetSum (a := fun _ => (0 : ℝ)) univ (fun a _ => h a)
  simp only [sum_const_zero] at he
  simp only [StepGeom.endSum, StepGeom.quad, Function.comp_apply, T.cleanLaw_conn hμ,
    quadEmb_zero, quadEmb_three]
  exact he

include hblock in
private theorem tendsto_rateSum (v : ℝ) :
    Tendsto (fun τ => T.rateSum (T.cleanLaw μ v τ)) (𝓝[>] 0) (𝓝 0) := by
  let F (τ : ℝ) := ∑ w, (4 * ∑ i, T.rate w τ i) ^ 2
  let p (τ : ℝ) := G.p0Val (T.cleanLaw μ v τ)
  have hp : Continuous p := by
    unfold p StepGeom.p0Val
    exact continuous_finsetProd _ fun _ _ =>
      (continuous_connProb _ _).comp (T.continuous_cleanLaw μ v)
  have hf : Continuous F := by unfold F rate bias; fun_prop
  have hz : F 0 = 0 := by
    simp only [F, rate_apply, mul_zero, zero_pow (by decide : 3 ≠ 0), zero_pow two_ne_zero,
      sum_const_zero]
  have h := (hf.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.div
    ((hp.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.pow 2)
    (pow_ne_zero _ (T.p0Val_cleanLaw_zero_pos hμ hblock v).ne')
  rw [hz, zero_div] at h
  simp only [rateSum, T.tau_cleanLaw hμ]
  exact h

include hblock in
/-- The common part of the budget tends to zero for every fixed value leaf. -/
theorem tendsto_fixedSum_cleanLaw (ε : ℚ) (v : ℝ) :
    Tendsto (fun τ => T.fixedSum ε (T.cleanLaw μ v τ)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((T.tendsto_sideSum_cleanLaw hμ hblock v).add (T.tendsto_endSum hμ v)).add
    (T.tendsto_rateSum hμ hblock v)
  rw [add_zero, add_zero] at h
  apply h.congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ
  have ht : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  simp only [fixedSum, T.pathError_cleanLaw hμ, T.calibration_cleanLaw hμ v ht,
    zero_pow two_ne_zero, sum_const_zero, add_zero, zero_div]

private theorem tendsto_value_cost (D : ℕ) (P : PolyList (MargVar G.msIn)) (v : ℝ)
    (hv : v = P.eval (evalMarg G.msIn μ) / (normScale D P : ℝ)) :
    Tendsto (fun τ => 4 * (v - P.eval (evalMarg G.msIn (lawComap G.oldEmb (T.cleanLaw μ v τ))) /
        (normScale D P : ℝ)) ^ 2 / v ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hc := (P.continuous_eval (R := ℝ)).comp ((continuous_evalMarg G.msIn).comp
    ((continuous_lawComap G.oldEmb).comp (T.continuous_cleanLaw μ v)))
  simp only [Function.comp_def] at hc
  have he := ((hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.div_const
    (normScale D P : ℝ)).const_sub v
  rw [T.cleanLaw_old_zero hμ, ← hv, sub_self] at he
  simpa only [zero_pow two_ne_zero, mul_zero, zero_div] using
    ((he.pow 2).const_mul 4).div_const (v ^ 2)

include hblock in
private theorem eventually_passes (ε : ℚ) (D : ℕ) (P : PolyList (MargVar G.msIn)) {v : ℝ}
    (hv : 0 < v) (he : v = P.eval (evalMarg G.msIn μ) / (normScale D P : ℝ)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), T.det τ ≠ 0 → T.PassesChart ε D P (T.cleanLaw μ v τ) := by
  have hc := (T.tendsto_fixedSum_cleanLaw hμ hblock ε v).add
    (T.tendsto_value_cost hμ D P v he)
  rw [add_zero] at hc
  filter_upwards [T.eventually_cleanLaw_domain hμ hblock hv, Ioc_mem_nhdsGT zero_lt_one,
    hc.eventually_lt_const one_pos] with τ hdom hτ hbudget hd
  refine ⟨hdom hd, ?_⟩
  rw [T.valLeaf_cleanLaw hμ, T.evalMargHat_eq (T.estimate_cleanLaw hμ v ⟨hτ.1.le, hτ.2⟩ hd)]
  exact hbudget

omit hμ in
/-- A strict input witness yields an exact pre-monitor witness for the chart. -/
theorem step_complete (ε : ℚ) (D : ℕ) {P : PolyList (MargVar G.msIn)}
    (hp : IsPosSomewhere G.msIn P) :
    ∃ μ ∈ bondLaws (Fin G.n₀), T.pathError μ = 0 ∧ T.PassesChart ε D P μ := by
  obtain ⟨μ, hμ, hb, hP⟩ := hp.exists_block_pos
  let v := P.eval (evalMarg G.msIn μ) / (normScale D P : ℝ)
  have hn : (0 : ℝ) < normScale D P := Nat.cast_pos.mpr (normScale_pos D P)
  have hv : 0 < v := div_pos hP hn
  have hv' : v < 1 := by
    apply (div_lt_one hn).mpr
    apply (le_abs_self _).trans_lt
    apply abs_eval_lt_normScale
    intro i
    obtain ⟨hl, hu⟩ := evalMarg_mem_Icc G.msIn (bondLaws_subset_bondClosure _ hμ) i
    rwa [abs_of_nonneg hl]
  have hf := T.eventually_det_ne_zero.and
    ((T.eventually_passes hμ hb ε D P hv rfl).and (Ioc_mem_nhdsGT zero_lt_one))
  obtain ⟨τ, hdet, hchart, hτ⟩ := hf.exists
  exact ⟨T.cleanLaw μ v τ, T.cleanLaw_mem hμ ⟨hv.le, hv'.le⟩ ⟨hτ.1.le, hτ.2⟩,
    T.pathError_cleanLaw hμ v τ, hchart hdet⟩

end Percolation.BondPair.StepTemplate
