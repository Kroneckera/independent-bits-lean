/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableProduct
public import BernoulliCube.Measure

/-!
# The Bernoulli measure on an arbitrary product

See `GUIDE.md`, section 21.

`bernMeasure p` is the law of independent bits indexed by a type `ι` of any size, where the bit `i`
is `true` with probability `p i`. On a finite index type its real values are `bernProb`
(`measureReal_bernMeasure`), and events that depend on finitely many coordinates have the
probabilities of the finite cube (`bernMeasure_real_restrict_preimage`). An event that is the union
of its finite certificates has the limit of the finite probabilities
(`tendsto_bernProb_certifying`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace BernoulliCube

variable {ι : Type*}

/-- The law of independent bits, where the bit `i` is `true` with probability `p i`. -/
noncomputable def bernMeasure (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.infinitePi fun i => Ber(true, false, p i)

/-- Unfolding of `bernMeasure`. -/
theorem bernMeasure_def (p : ι → unitInterval) :
    bernMeasure p = Measure.infinitePi fun i => Ber(true, false, p i) :=
  rfl

instance (p : ι → unitInterval) : IsProbabilityMeasure (bernMeasure p) := by
  rw [bernMeasure_def]; infer_instance

/-- On a finite index type the Bernoulli measure is given by the weights `bernWeight`. -/
theorem measureReal_bernMeasure [Fintype ι] [DecidableEq ι] (p : ι → unitInterval)
    (A : Set (ι → Bool)) : (bernMeasure p).real A = bernProb (fun i => (p i : ℝ)) A := by
  rw [bernProb_eq_measureReal, bernMeasure_def, Measure.infinitePi_eq_pi]

/-- An event that depends only on the coordinates in a finite set `F` has its probability on the
cube over `F`. -/
theorem bernMeasure_real_restrict_preimage [DecidableEq ι] (p : ι → unitInterval) (F : Finset ι)
    (A : Set (F → Bool)) :
    (bernMeasure p).real (F.restrict ⁻¹' A) = bernProb (fun i : F => (p i : ℝ)) A := by
  rw [bernProb_eq_measureReal fun i : F => p i, bernMeasure_def, Measure.real, Measure.real]
  exact congrArg _ (Measure.infinitePi_cylinder _ .of_discrete)

/-- If every point of `A` has a finite certificate, the probability of `A` is the limit of the
probabilities, on finite cubes, that the coordinates in `F` force `A`. -/
theorem tendsto_bernProb_certifying [Countable ι] [DecidableEq ι] (p : ι → unitInterval)
    {A : Set (ι → Bool)} (hA : ∀ x ∈ A, ∃ K : Finset ι, Certifies A K x) :
    Tendsto (fun F : Finset ι => bernProb (fun i : F => (p i : ℝ)) (certifying A F)) atTop
      (𝓝 ((bernMeasure p).real A)) := by
  have hpre : ∀ F : Finset ι, F.restrict ⁻¹' certifying A F = {x | Certifies A F x} := fun F =>
    Set.ext fun x => restrict_mem_certifying_iff
  have hmono : Monotone fun F : Finset ι => {x | Certifies A F x} := fun _ _ hF _ hx =>
    Certifies.mono hx subset_rfl hF
  have hunion : ⋃ F : Finset ι, {x | Certifies A F x} = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hF⟩ => hF.mem, hA x⟩
  have h := tendsto_measure_iUnion_atTop (μ := bernMeasure p) hmono
  rw [hunion] at h
  simp only [← bernMeasure_real_restrict_preimage, hpre]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

end BernoulliCube
