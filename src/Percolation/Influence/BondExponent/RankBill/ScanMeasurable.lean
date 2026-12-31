/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.BlockTerms

/-!
# Bounded observables of a scan at a random age

The age parameter and first marks vary together. We need a bound only on the age ray,
including for marks off the unit cube. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Real (exp exp_pos exp_le_exp)

namespace Percolation.Influence.BondExponent.RankBill

/-- Joint measurability and a uniform bound on the ordinary age ray. -/
structure AgeBound {E : Type*} (F : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ)
    (C : ℝ) : Prop where
  /-- The bound is nonnegative, also for an empty sum. -/
  nonneg : 0 ≤ C
  /-- The discrete placement is held fixed. -/
  meas : ∀ n (π : Fin n → E), Measurable fun p : ℝ × (Fin n → ℝ) => F p.1 n π p.2
  /-- The same constant works for every placement and every choice of marks. -/
  bound : ∀ L ∈ Set.Ioi bL0, ∀ n π s, |F L n π s| ≤ C

/-- Positivity of the reference density. -/
theorem dens_nonneg (L : ℝ) : 0 ≤ bDens L := by
  rw [bDens_apply]
  exact mul_nonneg (by unfold bAlpha; positivity) (exp_pos _).le

/-- The density is a measurable function of age. -/
theorem measurable_dens : Measurable bDens := by
  unfold bDens
  fun_prop

/-- A bound on the ray suffices for integration against the ordinary density. -/
theorem integrable_dens_mul {f : ℝ → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioi bL0)))
    (hb : ∀ L ∈ Set.Ioi bL0, |f L| ≤ C) :
    IntegrableOn (fun L => bDens L * f L) (Set.Ioi bL0) := by
  refine ((integrableOn_bDens_Ioi bL0).mul_const C).mono'
    (measurable_dens.aestronglyMeasurable.mul hm) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun L hL => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dens_nonneg L)]
  exact mul_le_mul_of_nonneg_left (hb L hL) (dens_nonneg L)

namespace AgeBound

variable {E : Type*} {F H : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C D : ℝ}

/-- Fixing the placement and marks gives an integrable density-weighted scan. -/
theorem integrable (h : AgeBound F C) {n : ℕ} (π : Fin n → E) (s : Fin n → ℝ) :
    IntegrableOn (fun L => bDens L * F L n π s) (Set.Ioi bL0) :=
  integrable_dens_mul ((h.meas n π).comp (measurable_id.prodMk measurable_const)
    |>.aestronglyMeasurable) (fun L hL => h.bound L hL n π s)

/-- A sum of two bounded observables. -/
theorem add (h : AgeBound F C) (k : AgeBound H D) :
    AgeBound (fun L n π s => F L n π s + H L n π s) (C + D) :=
  ⟨add_nonneg h.nonneg k.nonneg, fun n π => (h.meas n π).add (k.meas n π), fun L hL n π s =>
    (abs_add_le _ _).trans (add_le_add (h.bound L hL n π s) (k.bound L hL n π s))⟩

/-- Scaling by a signed coefficient. -/
theorem const_mul (h : AgeBound F C) (d : ℝ) :
    AgeBound (fun L n π s => d * F L n π s) (|d| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, fun n π => measurable_const.mul (h.meas n π),
    fun L hL n π s => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound L hL n π s) (abs_nonneg _)

/-- Truncation at the last short age. -/
theorem cut (h : AgeBound F C) (d : ℝ) :
    AgeBound (fun L n π s => if L ≤ d then F L n π s else 0) C := by
  refine ⟨h.nonneg, fun n π => Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (h.meas n π) measurable_const, fun L hL n π s => ?_⟩
  split
  · exact h.bound L hL n π s
  · rw [abs_zero]; exact h.nonneg

/-- Summing a uniformly bounded family over a finite index type. -/
theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ}
    (h : ∀ i, AgeBound (f i) C) (hC : 0 ≤ C) :
    AgeBound (fun L n π s => ∑ i, f i L n π s) (Fintype.card ι * C) := by
  refine ⟨by positivity, fun n π => Finset.measurable_sum _ fun i _ => (h i).meas n π,
    fun L hL n π s => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (h i).bound L hL n π s).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

end AgeBound

/-- Both the ordinary and the enlarged thinning parameter are below one. -/
theorem tilt_lt_one {L d : ℝ} (hL : L ∈ Set.Ioi bL0) (hd : d ≤ 120) : d * exp (-L) < 1 := by
  have he := (exp_le_exp.mpr (neg_le_neg (le_of_lt hL))).trans exp_neg_bL0_le
  exact (mul_le_mul hd he (exp_pos _).le (by norm_num)).trans_lt (by norm_num)

/-- The rank kernel is nonnegative and bounded independently of rank. -/
theorem kernel_mem (x : ℝ) : bKernel x ∈ Set.Icc 0 70 := by
  have h : 0 < bThresh := by unfold bThresh; positivity
  rw [bKernel_apply]
  exact ⟨by positivity, (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ h.le (le_max_left bThresh x) 2)).trans (by norm_num [bThresh])⟩

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) {r : E → ℝ} (v : V)

/-- Reparameterize the scan likelihood by age, uniformly in the placement. -/
theorem likelihood_bound (hr : ∀ e, 0 ≤ r e) {d : ℝ} (hd : d ∈ Set.Icc 0 120) :
    AgeBound (fun L _ π s => bondScanLikelihood G eqv r π s v (d * exp (-L)))
      (exp (∑ e, r e)) := by
  refine ⟨(exp_pos _).le, fun n π => (measurable_bondScanLikelihood G eqv r π v).comp
    ((measurable_const.mul (Real.measurable_exp.comp measurable_fst.neg)).prodMk measurable_snd),
    fun L hL n π s => ?_⟩
  have ht := (tilt_lt_one hL hd.2).le
  have h := bondScanLikelihood_mem_Icc G eqv hr π s v (mul_nonneg hd.1 (exp_pos _).le) ht
  rw [abs_of_nonneg h.1]
  exact h.2.trans (exp_le_exp.mpr (mul_le_of_le_one_left (sum_nonneg fun e _ => hr e) ht))

/-- Uniform domination of the signed kernel excess of a single scan. -/
theorem excess_bound (hr : ∀ e, 0 ≤ r e) :
    AgeBound (fun L _ π s => bKernel (exp (-L) * √(bondCompRank G eqv π v)) *
      (bondScanLikelihood G eqv r π s v (exp (-L)) - 1)) (70 * (exp (∑ e, r e) + 1)) := by
  have h := likelihood_bound G eqv v hr (d := 1) (by norm_num [Set.mem_Icc])
  simp only [one_mul] at h
  refine ⟨by positivity, fun n π => ?_, fun L hL n π s => ?_⟩
  · refine Measurable.mul ?_ ((h.meas n π).sub measurable_const)
    unfold bKernel
    fun_prop
  · rw [abs_mul, abs_of_nonneg (kernel_mem _).1]
    refine mul_le_mul (kernel_mem _).2 ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
    rw [abs_one]
    exact add_le_add (h.bound L hL n π s) le_rfl

end Percolation.Influence.BondExponent.RankBill
