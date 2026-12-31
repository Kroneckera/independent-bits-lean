/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableHarris

/-!
# Replicas of a decreasing event

See `GUIDE.md`, section 21.

`BernoulliCube.measureReal_pow_le_of_replicas`: let `W j`, `j ∈ s`, be increasing events with the
same probability `π > 0`, and suppose that the number of those that occur has a relative variance at
most `v`. Let `D` be a decreasing event with replicas `T j ψ ⁻¹' D`, `ψ ∈ Ψ`, under monotone maps
that preserve the law and the event `W j`, such that all replicas for `j` never occur together with
`W j`. Then `P(D) ^ #Ψ ≤ #Ψ √v`.

For decreasing `E` the covariance defect `c j E = π P(E) - P(E ∩ W j)` is nonnegative and, on
intersections of decreasing events, subadditive. For the intersection `E` of the replicas for `j` it
equals `π P(E) ≥ π P(D) ^ #Ψ` by Harris' inequality, and it is at most `#Ψ c j D`. The sum of the
numbers `c j D` over `j` is a covariance of `1_D` with `∑ 1_{W j}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BernoulliCube

variable {ι J Ψ : Type*}

/-- By the Cauchy–Schwarz inequality the covariance of an event `D` with the number of the events
`W j` that occur is at most the standard deviation of this number. -/
private theorem sum_mul_sub_measureReal_inter_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Finset J} {W : J → Set Ω} (hmW : ∀ j ∈ s, MeasurableSet (W j))
    {D : Set Ω} (hmD : MeasurableSet D) {π v : ℝ} (hπ : 0 ≤ π) (hWπ : ∀ j ∈ s, μ.real (W j) = π)
    (hv : ∑ i ∈ s, ∑ j ∈ s, μ.real (W i ∩ W j) ≤ (1 + v) * (s.card * π) ^ 2) :
    ∑ j ∈ s, (π * μ.real D - μ.real (D ∩ W j)) ≤ √v * (s.card * π) := by
  have hind : ∀ {A : Set Ω}, MeasurableSet A → MemLp (A.indicator (1 : Ω → ℝ)) 2 μ := fun hA =>
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr (measure_ne_top μ _))
  -- the number `Y` of the events that occur, its mean and its variance
  let Y : Ω → ℝ := ∑ j ∈ s, (W j).indicator 1
  have hW := fun j hj => hind (hmW j hj)
  have hY : MemLp Y 2 μ := memLp_finsetSum' s hW
  have hInt : ∀ {A : Set Ω}, MeasurableSet A →
      ∫ ω in A, Y ω ∂μ = ∑ j ∈ s, μ.real (A ∩ W j) := fun hA => by
    simp only [Y, Finset.sum_apply]
    rw [integral_finsetSum _ fun j hj => ((hW j hj).integrable one_le_two).integrableOn]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_indicator_one (hmW j hj), measureReal_restrict_apply (hmW j hj), Set.inter_comm]
  have hmean : ∫ ω, Y ω ∂μ = s.card * π := by
    rw [← setIntegral_univ, hInt .univ, Finset.sum_congr rfl fun j hj => by
      rw [Set.univ_inter, hWπ j hj], Finset.sum_const, nsmul_eq_mul]
  have hvar : ∫ ω, (Y ω - s.card * π) ^ 2 ∂μ ≤ v * (s.card * π) ^ 2 := by
    rw [← hmean, ← variance_eq_integral hY.aemeasurable, variance_sum' hW, hmean]
    calc ∑ i ∈ s, ∑ j ∈ s, cov[(W i).indicator 1, (W j).indicator 1; μ]
        = ∑ i ∈ s, ∑ j ∈ s, (μ.real (W i ∩ W j) - π ^ 2) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
            rw [covariance_eq_sub (hW i hi) (hW j hj), ← Set.inter_indicator_one,
              integral_indicator_one ((hmW i hi).inter (hmW j hj)),
              integral_indicator_one (hmW i hi), integral_indicator_one (hmW j hj), hWπ i hi,
              hWπ j hj, sq]
      _ = ∑ i ∈ s, ∑ j ∈ s, μ.real (W i ∩ W j) - (s.card * π) ^ 2 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ v * (s.card * π) ^ 2 := by linarith
  -- the square of the mean of `Z = 1_D (Y - E Y)` is at most the mean of its square
  let Z : Ω → ℝ := D.indicator fun ω => Y ω - s.card * π
  have hYc : MemLp (fun ω => Y ω - s.card * π) 2 μ := hY.sub (memLp_const _)
  have hZ : MemLp Z 2 μ := hYc.indicator hmD.nullMeasurableSet
  have hZ1 : ∫ ω, Z ω ∂μ = -∑ j ∈ s, (π * μ.real D - μ.real (D ∩ W j)) := by
    rw [integral_indicator hmD, integral_sub (hY.integrable one_le_two).integrableOn
      (integrable_const _), hInt hmD, setIntegral_const, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, smul_eq_mul]
    ring
  have hZ2 : ∫ ω, (Z ^ 2) ω ∂μ ≤ ∫ ω, (Y ω - s.card * π) ^ 2 ∂μ :=
    integral_mono hZ.integrable_sq hYc.integrable_sq fun ω => by
      by_cases hω : ω ∈ D <;> simp [Z, hω, sq_nonneg]
  have h := variance_nonneg Z μ
  rw [variance_eq_sub hZ, sub_nonneg, hZ1, neg_sq] at h
  have h := (le_abs_self _).trans (Real.abs_le_sqrt ((h.trans hZ2).trans hvar))
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)] at h

variable [Countable ι] [Fintype Ψ]

/-- The covariance defect `π P(E) - P(E ∩ W)` is subadditive on intersections of decreasing
events. -/
private theorem mul_sub_measureReal_iInter_le (p : ι → unitInterval) {W : Set (ι → Bool)}
    (hW : IsUpperSet W) (hmW : MeasurableSet W) {E : Ψ → Set (ι → Bool)}
    (hE : ∀ ψ, IsLowerSet (E ψ)) (hmE : ∀ ψ, MeasurableSet (E ψ)) :
    (bernMeasure p).real W * (bernMeasure p).real (⋂ ψ, E ψ) -
        (bernMeasure p).real ((⋂ ψ, E ψ) ∩ W) ≤
      ∑ ψ, ((bernMeasure p).real W * (bernMeasure p).real (E ψ) -
        (bernMeasure p).real (E ψ ∩ W)) := by
  classical
  suffices key : ∀ t : Finset Ψ, (bernMeasure p).real W * (bernMeasure p).real (⋂ ψ ∈ t, E ψ) -
        (bernMeasure p).real ((⋂ ψ ∈ t, E ψ) ∩ W) ≤
      ∑ ψ ∈ t, ((bernMeasure p).real W * (bernMeasure p).real (E ψ) -
        (bernMeasure p).real (E ψ ∩ W)) by simpa using key Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biInter_insert]
    set F := ⋂ ψ ∈ t, E ψ
    have hF : IsLowerSet F := isLowerSet_iInter₂ fun ψ _ => hE ψ
    have hmF : MeasurableSet F := t.measurableSet_biInter fun ψ _ => hmE ψ
    -- the defect of the union is nonnegative by Harris' inequality
    have hU := bernMeasure_inter_le_mul p hW ((hE a).union hF) hmW ((hmE a).union hmF)
    have h1 := measureReal_union_add_inter (μ := bernMeasure p) (s := E a) hmF
    have h2 := measureReal_union_add_inter (μ := bernMeasure p) (s := E a ∩ W) (hmF.inter hmW)
    rw [← Set.union_inter_distrib_right, ← Set.inter_inter_distrib_right] at h2
    rw [Set.inter_comm] at hU
    linear_combination ih + hU + (bernMeasure p).real W * h1 - h2

/-- **Replicas of a decreasing event.** See the module docstring. -/
theorem measureReal_pow_le_of_replicas (p : ι → unitInterval) {s : Finset J} (hs : s.Nonempty)
    {W : J → Set (ι → Bool)} (hW : ∀ j ∈ s, IsUpperSet (W j)) (hmW : ∀ j ∈ s, MeasurableSet (W j))
    {D : Set (ι → Bool)} (hD : IsLowerSet D) (hmD : MeasurableSet D)
    {T : J → Ψ → (ι → Bool) → ι → Bool}
    (hT : ∀ j ∈ s, ∀ ψ, MeasurePreserving (T j ψ) (bernMeasure p) (bernMeasure p))
    (hT' : ∀ j ∈ s, ∀ ψ, Monotone (T j ψ)) (hTW : ∀ j ∈ s, ∀ ψ, T j ψ ⁻¹' W j = W j)
    (hTD : ∀ j ∈ s, ∀ ω ∈ W j, ∃ ψ, T j ψ ω ∉ D) {π v : ℝ} (hπ : 0 < π)
    (hWπ : ∀ j ∈ s, (bernMeasure p).real (W j) = π)
    (hv : ∑ i ∈ s, ∑ j ∈ s, (bernMeasure p).real (W i ∩ W j) ≤ (1 + v) * (s.card * π) ^ 2) :
    (bernMeasure p).real D ^ Fintype.card Ψ ≤ Fintype.card Ψ * √v := by
  set μ := bernMeasure p
  have hj : ∀ j ∈ s, π * μ.real D ^ Fintype.card Ψ ≤
      Fintype.card Ψ * (π * μ.real D - μ.real (D ∩ W j)) := fun j hj => by
    have hE : ∀ ψ, IsLowerSet (T j ψ ⁻¹' D) := fun ψ => hD.preimage (hT' j hj ψ)
    have hmE : ∀ ψ, MeasurableSet (T j ψ ⁻¹' D) := fun ψ => (hT j hj ψ).measurable hmD
    have hP : ∀ ψ, μ.real (T j ψ ⁻¹' D) = μ.real D := fun ψ =>
      (hT j hj ψ).measureReal_preimage hmD.nullMeasurableSet
    have hPW : ∀ ψ, μ.real (T j ψ ⁻¹' D ∩ W j) = μ.real (D ∩ W j) := fun ψ => by
      conv_lhs => rw [← hTW j hj ψ, ← Set.preimage_inter]
      exact (hT j hj ψ).measureReal_preimage (hmD.inter (hmW j hj)).nullMeasurableSet
    have hempty : (⋂ ψ, T j ψ ⁻¹' D) ∩ W j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
      let ⟨ψ, hψ⟩ := hTD j hj ω hω.2
      hψ (Set.mem_iInter.1 hω.1 ψ)
    have h1 := prod_le_bernMeasure_biInter_of_isLowerSet p Finset.univ (fun ψ _ => hE ψ)
      fun ψ _ => hmE ψ
    have h2 := mul_sub_measureReal_iInter_le p (hW j hj) (hmW j hj) hE hmE
    simp only [Finset.mem_univ, Set.iInter_true] at h1
    simp only [hP, hPW, hempty, hWπ j hj, measureReal_empty, sub_zero, Finset.prod_const,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ] at h1 h2
    exact (mul_le_mul_of_nonneg_left h1 hπ.le).trans h2
  have hsum := Finset.sum_le_sum hj
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hN : 0 < s.card * π := mul_pos (Nat.cast_pos.2 hs.card_pos) hπ
  refine le_of_mul_le_mul_left ?_ hN
  calc s.card * π * μ.real D ^ Fintype.card Ψ
      ≤ Fintype.card Ψ * ∑ j ∈ s, (π * μ.real D - μ.real (D ∩ W j)) := by rwa [mul_assoc]
    _ ≤ Fintype.card Ψ * (√v * (s.card * π)) := by
      gcongr
      exact sum_mul_sub_measureReal_inter_le μ hmW hmD hπ.le hWπ hv
    _ = s.card * π * (Fintype.card Ψ * √v) := by ring

end BernoulliCube
