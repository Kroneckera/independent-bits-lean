/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Percolation.Law.Lipschitz
public import Percolation.Law.StarCenter

/-!
# Stability of the independent star operator

Joining with a star changes a signed law by at most twice the total arm rate times
its absolute mass. For total rate at most a quarter, the inverse has norm at most two
and varies Lipschitz continuously with the arm rates. The determinant formula and
positivity used for inversion belong to `Percolation.Law.StarCenter`.

See `GUIDE.md` §3.5 for the star law and §10 for reductions with terminal laws.
-/

@[expose] public section

open BernoulliCube Finset Matrix
open scoped Percolation.Partitions

namespace Percolation

section SignedMass

variable {Ω : Type*} [Fintype Ω]

/-- Bound a signed average by the total absolute mass times a uniform bound. -/
theorem abs_sum_mul_le_l1Norm_mul (μ : Ω → ℝ) {f : Ω → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) :
    |∑ x, μ x * f x| ≤ l1Norm μ * b := by
  rw [l1Norm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

/-- To bound total absolute mass it suffices to test against functions valued in `[-1,1]`. -/
theorem l1Norm_le_iff_forall_sum_mul_le {μ : Ω → ℝ} {b : ℝ} :
    l1Norm μ ≤ b ↔ ∀ f : Ω → ℝ, (∀ x, |f x| ≤ 1) → ∑ x, μ x * f x ≤ b := by
  constructor
  · intro h f hf
    exact (le_abs_self _).trans ((abs_sum_mul_le_l1Norm_mul μ hf).trans (by rwa [mul_one]))
  · intro h
    let f (x : Ω) : ℝ := if 0 ≤ μ x then 1 else -1
    have he (x : Ω) : μ x * f x = |μ x| := by
      dsimp only [f]
      split_ifs with hx
      · rw [mul_one, abs_of_nonneg hx]
      · rw [mul_neg_one, abs_of_neg (not_le.mp hx)]
    simpa only [he, l1Norm] using h f (fun x => by dsimp [f]; split_ifs <;> simp)

end SignedMass

/-- The join of two signed laws has absolute mass at most the product of their masses. -/
theorem l1Norm_lawJoin_le_mul {V : Type*} [Finite V] (μ ν : Setoid V → ℝ) :
    l1Norm (lawJoin μ ν) ≤ l1Norm μ * l1Norm ν := by
  refine l1Norm_le_iff_forall_sum_mul_le.mpr fun f hf => ?_
  rw [sum_lawJoin_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  refine (le_abs_self _).trans (abs_sum_mul_le_l1Norm_mul μ fun σ => ?_)
  exact (abs_sum_mul_le_l1Norm_mul ν (f := fun τ => f (σ ⊔ τ)) fun _ => hf _).trans_eq
    (mul_one _)

section Trace

variable {A B : Type*} [Finite A] [Finite B]

private theorem sum_lawJoin_traces_mul (f : A → B) (μ ν : Setoid B → ℝ) (φ : Setoid A → ℝ) :
    ∑ π, lawJoin (lawComap f μ) (lawComap f ν) π * φ π =
      ∑ σ, μ σ * ∑ τ, ν τ * φ (σ.comap f ⊔ τ.comap f) := by
  rw [sum_lawJoin_mul]
  simp only [mul_assoc, ← Finset.mul_sum, sum_lawComap_mul]

omit [Finite A] in
private theorem trace_test_error_le (f : A → B) {ν : Setoid B → ℝ} (hν : ∀ τ, 0 ≤ ν τ)
    (hsum : ∑ τ, ν τ = 1) (φ : Setoid A → ℝ) (hφ : ∀ π, |φ π| ≤ 1) (σ : Setoid B) :
    ∑ τ, ν τ * (φ ((σ ⊔ τ).comap f) - φ (σ.comap f ⊔ τ.comap f)) ≤ 2 * (1 - ν ⊥) := by
  rw [← sum_erase_add _ _ (mem_univ ⊥), Setoid.comap_sup_of_le_block_range bot_le,
    sub_self, mul_zero, add_zero]
  have hmass : ∑ τ ∈ univ.erase ⊥, ν τ = 1 - ν ⊥ := by
    rw [sum_erase_eq_sub (mem_univ _), hsum]
  rw [← hmass, mul_comm, Finset.sum_mul]
  refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (hν τ)
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add (hφ _) (hφ _)).trans_eq one_add_one_eq_two))

/-- Tracing a join agrees with joining the traces unless the first partition uses a point
outside the trace and the second partition is nontrivial. The error in absolute mass is at
most twice the probability of this joint exception. -/
theorem l1Norm_lawComap_lawJoin_sub_le (f : A → B) {μ ν : Setoid B → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (hν : ∀ τ, 0 ≤ ν τ) (hsum : ∑ τ, ν τ = 1) {E : Set (Setoid B)}
    (hE : ∀ σ, σ ∉ E → σ ≤ Setoid.block (Set.range f)) :
    l1Norm (lawComap f (lawJoin μ ν) - lawJoin (lawComap f μ) (lawComap f ν)) ≤
      2 * (1 - ν ⊥) * lawProb μ E := by
  refine l1Norm_le_iff_forall_sum_mul_le.mpr fun φ hφ => ?_
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  rw [sum_lawComap_mul, sum_lawJoin_mul, sum_lawJoin_traces_mul, lawProb_def, Finset.mul_sum,
    ← sum_sub_distrib]
  refine sum_le_sum fun σ _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub, ← sum_sub_distrib]
  by_cases hσ : σ ∈ E
  · rw [Set.indicator_of_mem hσ, ← mul_assoc (2 : ℝ) (1 - ν ⊥), mul_comm _ (μ σ)]
    exact mul_le_mul_of_nonneg_left (trace_test_error_le f hν hsum φ hφ σ) (hμ σ)
  · have he (τ : Setoid B) : (σ ⊔ τ).comap f = σ.comap f ⊔ τ.comap f := by
      rw [sup_comm σ, Setoid.comap_sup_of_le_block_range (hE σ hσ), sup_comm]
    simp only [he, sub_self, mul_zero, sum_const_zero, Set.indicator_of_notMem hσ, le_refl]

end Trace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding an independent star means joining with its terminal law. -/
theorem starOp_def (t : V → ℝ) (η : Setoid V → ℝ) : starOp t η = lawJoin η (starLaw t) :=
  rfl

/-- The entry in row `π` and column `σ` is the mass of star partitions taking `σ` to `π`. -/
theorem starMat_apply (t : V → ℝ) (π σ : Setoid V) :
    starMat t π σ = ∑ τ : Setoid V, if σ ⊔ τ = π then starLaw t τ else 0 :=
  rfl

/-- Expand the law with the centre retained by the set of open arms. -/
theorem starCenterLaw_apply (t : V → ℝ) (π : Setoid (Option V)) :
    starCenterLaw t π = ∑ S : Finset V,
      if Setoid.block (insert (none : Option V) (S.image some : Set (Option V))) = π then
        (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i) else 0 :=
  rfl

/-- No arms open at zero rates, even when the centre is retained. -/
@[simp] theorem starCenterLaw_zero : starCenterLaw (0 : V → ℝ) = Pi.single ⊥ 1 := by
  funext π
  rw [starCenterLaw_eq_pushMass, pushMass_eq_sum_ite, Finset.sum_eq_single_of_mem ⊥ (mem_univ _)]
  · simp [show (0 : V → ℝ) = fun _ => 0 from rfl, bernWeight_zero, Setoid.block_singleton,
      Pi.single_apply, eq_comm]
  · intro ω _ hω
    simp only [show (0 : V → ℝ) = fun _ => 0 from rfl, bernWeight_zero, ite_eq_right hω,
      ite_self]

/-- At zero rates the terminal partition is discrete. -/
@[simp] theorem starLaw_zero : starLaw (0 : V → ℝ) = Pi.single ⊥ 1 := by
  have hb : (⊥ : Setoid (Option V)).comap some = ⊥ := by
    exact Setoid.ext fun _ _ => ⟨Option.some.inj, congrArg some⟩
  funext π
  rw [← lawComap_some_starCenterLaw, starCenterLaw_zero, lawComap_apply_eq_lawProb,
    lawProb_single]
  simp [Set.indicator_apply, hb, Pi.single_apply, eq_comm]

/-- A star with all rates zero acts as the identity. -/
@[simp] theorem starOp_zero (η : Setoid V → ℝ) : starOp 0 η = η := by
  refine lowerSum_injective (P := Setoid V) (funext fun π => ?_)
  change lowerSum π (starOp 0 η) = lowerSum π η
  rw [starOp_def, starLaw_zero, lowerSum_apply, lawProb_Iic_lawJoin, lawProb_single,
    Set.indicator_of_mem (Set.mem_Iic.mpr bot_le), Pi.one_apply, mul_one, lowerSum_apply]

/-- The zero-rate star has the identity matrix. -/
@[simp] theorem starMat_zero : starMat (0 : V → ℝ) = 1 := by
  refine Matrix.ext_of_mulVec_single fun σ => ?_
  rw [starMat_mulVec, starOp_zero, Matrix.one_mulVec]

/-- Joining with a star preserves total mass, also for signed laws. -/
@[simp] theorem sum_starOp (t : V → ℝ) (η : Setoid V → ℝ) : ∑ π, starOp t η π = ∑ π, η π := by
  rw [starOp_def, sum_lawJoin, sum_starLaw, mul_one]

namespace BondPair

/-- The variation of the operator is bounded by twice the variation of the rates. -/
theorem l1Norm_starOp_sub_starOp_le {t t' : V → ℝ} (ht : IsBias t) (ht' : IsBias t')
    (η : Setoid V → ℝ) :
    l1Norm (starOp t η - starOp t' η) ≤ 2 * (∑ i, |t i - t' i|) * l1Norm η := by
  have hd : starOp t η - starOp t' η = lawJoin η (starLaw t - starLaw t') := by
    rw [sub_eq_iff_eq_add, starOp_def, starOp_def, ← lawJoin_add_right, sub_add_cancel]
  rw [hd, lawJoin_comm]
  exact (l1Norm_lawJoin_le_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l1Norm_starLaw_sub_le ht ht') (l1Norm_nonneg η))

/-- Deviation from the identity in the absolute mass norm. -/
theorem l1Norm_starOp_sub_le {t : V → ℝ} (ht : IsBias t) (η : Setoid V → ℝ) :
    l1Norm (starOp t η - η) ≤ 2 * (∑ i, t i) * l1Norm η := by
  have h0 : IsBias (0 : V → ℝ) := fun _ => ⟨le_rfl, zero_le_one⟩
  simpa only [starOp_zero, Pi.zero_apply, sub_zero, abs_of_nonneg (ht _).1] using
    l1Norm_starOp_sub_starOp_le ht h0 η

/-- For total rate at most a quarter the star retains at least half the absolute mass. -/
theorem l1Norm_le_two_mul_starOp {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4)
    (η : Setoid V → ℝ) : l1Norm η ≤ 2 * l1Norm (starOp t η) := by
  have h := l1Norm_sub_le η (starOp t η) 0
  rw [sub_zero, sub_zero, l1Norm_sub_eq, PosetLaws.Laws.tvDist_comm, ← l1Norm_sub_eq] at h
  have hsmall := mul_le_mul_of_nonneg_right hT (l1Norm_nonneg η)
  linarith only [h, hsmall, l1Norm_starOp_sub_le ht η]

/-- A small total rate puts each rate below one, so the determinant does not vanish. -/
theorem starMat_det_ne_zero_of_sum_le {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4) :
    (starMat t).det ≠ 0 := by
  refine (starMat_det_pos (fun i => (ht i).1) fun i => ?_).ne'
  exact (Finset.single_le_sum (f := t) (fun j _ => (ht j).1) (mem_univ i)).trans_lt
    (hT.trans_lt (by norm_num))

/-- Removing a star and adding it back recovers the given law whenever the matrix is invertible. -/
theorem starOp_inv_mulVec {t : V → ℝ} (hd : (starMat t).det ≠ 0) (lam : Setoid V → ℝ) :
    starOp t ((starMat t)⁻¹ *ᵥ lam) = lam := by
  rw [← starMat_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- Removing a star from its actual output recovers the input law. -/
theorem inv_mulVec_starOp {t : V → ℝ} (hd : (starMat t).det ≠ 0) (η : Setoid V → ℝ) :
    (starMat t)⁻¹ *ᵥ starOp t η = η := by
  rw [← starMat_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

/-- The inverse star operator has norm at most two for total rate at most a quarter. -/
theorem l1Norm_starMat_inv_mulVec_le {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4)
    (lam : Setoid V → ℝ) : l1Norm ((starMat t)⁻¹ *ᵥ lam) ≤ 2 * l1Norm lam := by
  have h := l1Norm_le_two_mul_starOp ht hT ((starMat t)⁻¹ *ᵥ lam)
  rwa [starOp_inv_mulVec (starMat_det_ne_zero_of_sum_le ht hT)] at h

/-- A residual in the star equation controls the error of the recovered law. -/
theorem l1Norm_inv_mulVec_sub_le {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4)
    (lam η : Setoid V → ℝ) :
    l1Norm ((starMat t)⁻¹ *ᵥ lam - η) ≤ 2 * l1Norm (lam - starOp t η) := by
  have h := l1Norm_starMat_inv_mulVec_le ht hT (lam - starOp t η)
  rwa [Matrix.mulVec_sub, inv_mulVec_starOp (starMat_det_ne_zero_of_sum_le ht hT)] at h

/-- The inverse changes by at most eight times the total change in rates, in operator norm. -/
theorem l1Norm_starMat_inv_sub_le {t t' : V → ℝ} (ht : IsBias t) (ht' : IsBias t')
    (hT : ∑ i, t i ≤ 1 / 4) (hT' : ∑ i, t' i ≤ 1 / 4) (lam : Setoid V → ℝ) :
    l1Norm ((starMat t)⁻¹ *ᵥ lam - (starMat t')⁻¹ *ᵥ lam) ≤
      8 * (∑ i, |t i - t' i|) * l1Norm lam := by
  let η := (starMat t')⁻¹ *ᵥ lam
  have h := l1Norm_starOp_sub_starOp_le ht' ht η
  rw [show starOp t' η = lam from starOp_inv_mulVec (starMat_det_ne_zero_of_sum_le ht' hT') _,
    Finset.sum_congr rfl fun i _ => abs_sub_comm (t' i) (t i)] at h
  refine (l1Norm_inv_mulVec_sub_le ht hT lam η).trans ?_
  calc 2 * l1Norm (lam - starOp t η)
      ≤ 2 * (2 * (∑ i, |t i - t' i|) * (2 * l1Norm lam)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left (l1Norm_starMat_inv_mulVec_le ht' hT' lam) (by positivity)
    _ = _ := by ring

end BondPair

end Percolation
