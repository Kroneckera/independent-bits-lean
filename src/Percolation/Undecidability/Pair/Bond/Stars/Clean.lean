/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.Calibration

/-!
# Exact calibration at an isolated centre

When the centre has no previous contacts, the terminal trace is obtained by applying
`starOp` to the old trace. Inverting this operator recovers both the sum of hit
probabilities on any subset and the probability of missing any specified terminal.

See `GUIDE.md` §3.5 for the star law and §10 for reductions with terminal laws.
-/

@[expose] public section

open BernoulliCube Finset Matrix
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The predicted probability that the centre misses terminal `a`, computed from the
observed terminal trace `lam`. -/
noncomputable def starPhi (a : V) (t : V → ℝ) (lam : Setoid V → ℝ) : ℝ :=
  ∑ τ, ((starMat t)⁻¹ *ᵥ lam) τ * starMiss t a τ

/-- Expansion of the miss reading over the recovered terminal partitions. -/
theorem starPhi_def (a : V) (t : V → ℝ) (lam : Setoid V → ℝ) :
    starPhi a t lam = ∑ τ, ((starMat t)⁻¹ *ᵥ lam) τ * starMiss t a τ := rfl

/-- At zero rates all the mass contributes to the miss reading. -/
@[simp] theorem starPhi_zero (a : V) (lam : Setoid V → ℝ) :
    starPhi a 0 lam = ∑ τ, lam τ := by
  simp only [starPhi_def, starMat_zero, inv_one, Matrix.one_mulVec, starMiss_zero, mul_one]

/-- For an invertible star, each predicted hit is the total mass minus the predicted miss. -/
theorem starPsi_eq_sum_sub_starPhi (S : Finset V) {t : V → ℝ} (hd : (starMat t).det ≠ 0)
    (lam : Setoid V → ℝ) :
    starPsi S t lam = ∑ i ∈ S, ((∑ π, lam π) - starPhi i t lam) := by
  have hmass := sum_starOp t ((starMat t)⁻¹ *ᵥ lam)
  rw [starOp_inv_mulVec hd] at hmass
  simp only [starPsi_def, starPhi_def, mul_sub, mul_one, sum_sub_distrib, ← hmass]

/-- At an isolated centre the post-addition trace is precisely the independent star
operator applied to the old trace, with no restriction on the total rate. -/
theorem lawComap_some_lawJoin_starCenterLaw {ρ : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ σ) (hiso : lawProb ρ {σ | ∃ v : V, σ none (some v)} = 0)
    {t : V → ℝ} (ht : IsBias t) :
    lawComap some (lawJoin ρ (starCenterLaw t)) = starOp t (lawComap some ρ) := by
  have h := l1Norm_star_trace_sub_le hnn ht
  rw [hiso, mul_zero] at h
  exact sub_eq_zero.mp (l1Norm_eq_zero_iff.mp (le_antisymm h (l1Norm_nonneg _)))

/-- With an initially isolated centre, the miss probability is the average of the
block miss probabilities under the **old** trace. No matrix inversion is required. -/
theorem one_sub_connProb_star_of_isolated {ρ : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ σ) (hsum : ∑ σ, ρ σ = 1)
    (hiso : lawProb ρ {σ | ∃ v : V, σ none (some v)} = 0) (t : V → ℝ) (z : V) :
    1 - connProb (lawJoin ρ (starCenterLaw t)) none (some z) =
      ∑ τ, lawComap some ρ τ * starMiss t z τ := by
  rw [one_sub_connProb_lawJoin_starCenterLaw ρ hsum, sub_eq_self]
  refine sum_eq_zero fun σ _ => ?_
  by_cases hz : σ none (some z)
  · rw [Set.indicator_of_mem (show σ ∈ {π : Setoid (Option V) | π none (some z)} from hz),
      (lawProb_eq_zero_iff hnn).mp hiso σ ⟨z, hz⟩, zero_mul]
  · rw [Set.indicator_of_notMem (show σ ∉ {π : Setoid (Option V) | π none (some z)} from hz),
      zero_mul]

/-- **Exact readings at an isolated centre.** The only inversion hypothesis is a nonzero
star determinant; in particular, `starMat_det_pos` covers all rates in `[0,1)`. -/
theorem star_clean_equalities_of_det_ne_zero {ρ_pre : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ_pre σ) (hsum : ∑ σ, ρ_pre σ = 1)
    (hiso : lawProb ρ_pre {σ | ∃ v : V, σ none (some v)} = 0)
    {t : V → ℝ} (ht : IsBias t) (hd : (starMat t).det ≠ 0) (S : Finset V) (a : V) :
    let ρ_post := lawJoin ρ_pre (starCenterLaw t)
    let lam := lawComap Option.some ρ_post
    (∑ i ∈ S, connProb ρ_post none (some i)) = starPsi S t lam ∧
    1 - connProb ρ_post none (some a) = starPhi a t lam := by
  intro ρ_post lam
  have htrace : lam = starOp t (lawComap some ρ_pre) :=
    lawComap_some_lawJoin_starCenterLaw hnn hiso ht
  have hmass : ∑ π, lam π = 1 := by rw [htrace, sum_starOp, sum_lawComap, hsum]
  have hmiss (z : V) : 1 - connProb ρ_post none (some z) = starPhi z t lam := by
    rw [starPhi_def, htrace, inv_mulVec_starOp hd]
    exact one_sub_connProb_star_of_isolated hnn hsum hiso t z
  refine ⟨?_, hmiss a⟩
  rw [starPsi_eq_sum_sub_starPhi S hd]
  exact sum_congr rfl fun i _ => by rw [hmass, ← hmiss i, sub_sub_cancel]

/-- The exact hit and miss readings in the small-rate regime of star calibration. -/
theorem star_clean_equalities {ρ_pre : Setoid (Option V) → ℝ}
    (hnn : ∀ σ, 0 ≤ ρ_pre σ) (hsum : ∑ σ, ρ_pre σ = 1)
    (hiso : lawProb ρ_pre {σ | ∃ v : V, σ none (some v)} = 0)
    {t : V → ℝ} (ht : IsBias t) (hT : ∑ i, t i ≤ 1 / 4) (S : Finset V) (a : V) :
    let ρ_post := lawJoin ρ_pre (starCenterLaw t)
    let lam := lawComap Option.some ρ_post
    (∑ i ∈ S, connProb ρ_post none (some i)) = starPsi S t lam ∧
    1 - connProb ρ_post none (some a) = starPhi a t lam :=
  star_clean_equalities_of_det_ne_zero hnn hsum hiso ht (starMat_det_ne_zero_of_sum_le ht hT) S a

end Percolation.BondPair
