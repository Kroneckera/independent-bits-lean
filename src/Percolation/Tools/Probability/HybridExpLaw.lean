/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpSequence

/-!
# Changing only a finite prefix of exponential waits

The hybrid law admits a finite likelihood ratio. A coordinatewise rescaling identifies
its prefix integrals with those of the constant-rate law.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Hybrid inter-arrival law: first `k` waits are `Exp(1 - u)`, subsequent waits are `Exp(1)`. -/
noncomputable def hybridExpLaw (u : ℝ) (k : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun i : ℕ => if i < k then expMeasure (1 - u) else expMeasure 1

/-- Likelihood of a prefix of length `k` and total waiting time `B` at rate `1 - u`. -/
noncomputable def prefixLikelihood (u B : ℝ) (k : ℕ) : ℝ :=
  Real.exp (u * B) * (1 - u) ^ k

/-- Changing the tail by a measurable equivalence does not change any prefix integral.
The integrand need not be measurable. -/
theorem lintegral_expSeqLaw_eq_hybridExpLaw {u : ℝ} (hu1 : u < 1) (k : ℕ)
    {Φ : (ℕ → ℝ) → ℝ≥0∞}
    (hdep : ∀ W₁ W₂ : ℕ → ℝ, (∀ i < k, W₁ i = W₂ i) → Φ W₁ = Φ W₂) :
    ∫⁻ W, Φ W ∂expSeqLaw (1 - u) = ∫⁻ W, Φ W ∂hybridExpLaw u k := by
  have h1u : 0 < 1 - u := by linarith
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure (1 - u)) := isProbabilityMeasure_expMeasure h1u
  let S : (ℕ → ℝ) ≃ᵐ (ℕ → ℝ) := MeasurableEquiv.piCongrRight fun i =>
    if i < k then MeasurableEquiv.refl ℝ else MeasurableEquiv.mulLeft₀ (1 - u) h1u.ne'
  have hS : (expSeqLaw (1 - u)).map S = hybridExpLaw u k := by
    unfold expSeqLaw hybridExpLaw
    have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => expMeasure (1 - u))
      (f := fun i x => (if i < k then MeasurableEquiv.refl ℝ
        else MeasurableEquiv.mulLeft₀ (1 - u) h1u.ne') x) fun i => MeasurableEquiv.measurable _
    refine h.trans (congrArg _ (funext fun i => ?_))
    split_ifs with hi
    · exact Measure.map_id
    · exact map_mul_expMeasure h1u
  rw [← hS, lintegral_map_equiv]
  refine lintegral_congr fun W => hdep _ _ fun i hi => ?_
  simp [S, MeasurableEquiv.piCongrRight, hi]

/-- Single-coordinate density change: reweighting `Exp(1)` by `(1 - u) exp (u y)` produces
`Exp(1 - u)`. -/
theorem expMeasure_one_withDensity {u : ℝ} :
    (expMeasure 1).withDensity (fun y : ℝ => ENNReal.ofReal ((1 - u) * Real.exp (u * y))) =
      expMeasure (1 - u) := by
  have hpdf : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal ((1 - u) * Real.exp (u * y)) := by fun_prop
  change (volume.withDensity (exponentialPDF 1)).withDensity
      (fun y : ℝ => ENNReal.ofReal ((1 - u) * Real.exp (u * y))) =
    volume.withDensity (exponentialPDF (1 - u))
  rw [← withDensity_mul volume hpdf hφ]
  congr 1; funext y; rw [Pi.mul_apply]
  rcases lt_or_ge y 0 with hy | hy
  · rw [exponentialPDF_of_neg hy, zero_mul, exponentialPDF_of_neg hy]
  · rw [exponentialPDF_of_nonneg hy, exponentialPDF_of_nonneg hy,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.exp (-((1 - u) * y)) = Real.exp (u * y) * Real.exp (-(1 * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1]; ring

/-- **Exact Radon–Nikodym density of `hybridExpLaw u k` against `expSeqLaw 1`**:
for `u < 1`, `k : ℕ`, and measurable `Φ : (ℕ → ℝ) → ℝ≥0∞`,
`∫⁻ W, Φ W ∂hybridExpLaw u k =`
`∫⁻ W, Φ W * ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) ∂expSeqLaw 1`. -/
theorem lintegral_hybridExpLaw_eq {u : ℝ} (hu1 : u < 1) (k : ℕ)
    {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ W, Φ W ∂hybridExpLaw u k =
      ∫⁻ W, Φ W * ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) ∂expSeqLaw 1 := by
  have h1u : 0 < 1 - u := by linarith
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure (1 - u)) := isProbabilityMeasure_expMeasure h1u
  have : ∀ i : ℕ, IsProbabilityMeasure (if i < k then expMeasure (1 - u) else expMeasure 1) :=
    fun i => by split_ifs <;> infer_instance
  have hws : Measurable (waitSum k) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hDm : Measurable fun W : ℕ → ℝ =>
      ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) := by
    unfold prefixLikelihood; fun_prop
  have hD : ∀ W : ℕ → ℝ, ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) =
      ∏ i ∈ Finset.range k, ENNReal.ofReal ((1 - u) * Real.exp (u * W i)) := fun W => by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => mul_nonneg h1u.le (Real.exp_pos _).le)]
    congr 1
    unfold prefixLikelihood waitSum
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
      Finset.mul_sum, mul_comm]
  have hν : (expSeqLaw 1).withDensity (fun W : ℕ → ℝ =>
      ENNReal.ofReal (prefixLikelihood u (waitSum k W) k)) = hybridExpLaw u k := by
    unfold hybridExpLaw
    refine Measure.eq_infinitePi (fun i => if i < k then expMeasure (1 - u) else expMeasure 1) ?_
    intro s T hT
    have hSm : MeasurableSet (Set.pi (↑s) T) := MeasurableSet.pi s.countable_toSet hT
    rw [withDensity_apply _ hSm, ← lintegral_indicator hSm]
    set F : Finset ℕ := s ∪ Finset.range k
    set A : ℕ → Set ℝ := fun i => if i ∈ s then T i else Set.univ
    have hAm : ∀ i, MeasurableSet (A i) := fun i => by
      by_cases hi : i ∈ s
      · simp [A, hi, hT i hi]
      · simp [A, hi]
    set g : ℕ → ℝ → ℝ≥0∞ := fun i y => (A i).indicator (1 : ℝ → ℝ≥0∞) y *
      (if i < k then ENNReal.ofReal ((1 - u) * Real.exp (u * y)) else 1)
    have hgm : ∀ i, Measurable (g i) := fun i =>
      (measurable_const.indicator (hAm i)).mul (by split_ifs <;> fun_prop)
    have hpt : ∀ W : ℕ → ℝ, (Set.pi (↑s) T).indicator (fun W : ℕ → ℝ =>
        ENNReal.ofReal (prefixLikelihood u (waitSum k W) k)) W = ∏ i ∈ F, g i (W i) := by
      intro W
      have hψ : ∏ i ∈ F, (if i < k then ENNReal.ofReal ((1 - u) * Real.exp (u * W i)) else 1) =
          ∏ i ∈ Finset.range k, ENNReal.ofReal ((1 - u) * Real.exp (u * W i)) := by
        rw [← Finset.prod_subset Finset.subset_union_right (fun x _ hx => by
          have : ¬ x < k := fun h => hx (Finset.mem_range.2 h); simp [this])]
        exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_range.1 hi]
      have hgprod : ∏ i ∈ F, g i (W i) = (∏ i ∈ F, (A i).indicator (1 : ℝ → ℝ≥0∞) (W i)) *
          ∏ i ∈ F, (if i < k then ENNReal.ofReal ((1 - u) * Real.exp (u * W i)) else 1) := by
        rw [← Finset.prod_mul_distrib]
      by_cases hW : W ∈ Set.pi (↑s) T
      · rw [Set.indicator_of_mem hW, hgprod, hψ, ← hD W]
        have h1 : ∏ i ∈ F, (A i).indicator (1 : ℝ → ℝ≥0∞) (W i) = 1 :=
          Finset.prod_eq_one fun i _ => by
            by_cases hi : i ∈ s
            · simp [A, hi, Set.mem_pi.1 hW i hi]
            · simp [A, hi]
        rw [h1, one_mul]
      · rw [Set.indicator_of_notMem hW]
        obtain ⟨i₀, hi₀, hWi₀⟩ : ∃ i ∈ s, W i ∉ T i := by
          by_contra h; push Not at h; exact hW fun i hi => h i hi
        symm
        refine Finset.prod_eq_zero (Finset.subset_union_left hi₀) ?_
        simp [g, A, hi₀, hWi₀]
    rw [lintegral_congr hpt]
    have hX : iIndepFun (fun (i : ℕ) (W : ℕ → ℝ) => g i (W i)) (expSeqLaw 1) := by
      unfold expSeqLaw; exact ProbabilityTheory.iIndepFun_infinitePi fun i => hgm i
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun F
      (fun (i : ℕ) (W : ℕ → ℝ) => g i (W i)) hX
      (fun i => (hgm i).comp (measurable_pi_apply i))]
    have hmap : ∀ i, ∫⁻ W, g i (W i) ∂expSeqLaw 1 = ∫⁻ y, g i y ∂expMeasure 1 := fun i => by
      have hm_eval : (expSeqLaw 1).map (fun W : ℕ → ℝ => W i) = expMeasure 1 :=
        Measure.infinitePi_map_eval (fun _ => expMeasure 1) i
      rw [← hm_eval, lintegral_map (hgm i) (measurable_pi_apply i)]
    simp_rw [hmap]
    have heval : ∀ i, ∫⁻ y, g i y ∂expMeasure 1 =
        (if i < k then expMeasure (1 - u) else expMeasure 1) (A i) := fun i => by
      dsimp only [g]
      split_ifs with hik
      · have hind : ∀ y, (A i).indicator (1 : ℝ → ℝ≥0∞) y *
            ENNReal.ofReal ((1 - u) * Real.exp (u * y)) =
            (A i).indicator (fun y => ENNReal.ofReal ((1 - u) * Real.exp (u * y))) y := fun y => by
          by_cases hy : y ∈ A i <;> simp [hy]
        rw [lintegral_congr hind, lintegral_indicator (hAm i),
          ← expMeasure_one_withDensity, withDensity_apply _ (hAm i)]
      · simp only [mul_one]; exact lintegral_indicator_one (hAm i)
    simp_rw [heval]
    rw [← Finset.prod_subset Finset.subset_union_left (fun i _ hi => by
      have hAi : A i = Set.univ := by simp [A, hi]
      rw [hAi]; split_ifs <;> exact measure_univ)]
    refine Finset.prod_congr rfl fun i hi => by simp [A, hi]
  rw [← hν, lintegral_withDensity_eq_lintegral_mul _ hDm hΦ]
  congr 1; funext W; simp only [Pi.mul_apply]; exact mul_comm _ _
/-- Glue a block `x` on the indices `range m` to a tail `y`, the tail read after index `m`. -/
def glueBlock (m : ℕ) (x : (Finset.range m) → ℝ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if h : k ∈ Finset.range m then x ⟨k, h⟩ else y (k - m)

private theorem glueBlock_self (m : ℕ) (W : ℕ → ℝ) :
    glueBlock m (fun i : Finset.range m => W i) (fun k => W (k + m)) = W := by
  funext k
  unfold glueBlock
  by_cases h : k ∈ Finset.range m
  · simp only [h, ↓reduceDIte]
  · have hk : m ≤ k := by simpa [Finset.mem_range] using h
    simp only [h, ↓reduceDIte]
    congr 1
    omega

/-- **Splitting an infinite product at index `m`**: the first `m` coordinates form a finite
product law, the tail (shifted by `m`) is an independent infinite product. -/
theorem lintegral_infinitePi_split (μ : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    (m : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ W, F W ∂(Measure.infinitePi μ) =
      ∫⁻ x, ∫⁻ y, F (glueBlock m x y) ∂(Measure.infinitePi fun k => μ (k + m))
        ∂(Measure.pi fun i : Finset.range m => μ i) := by
  set P := Measure.infinitePi μ with hPdef
  have hiid : iIndepFun (fun (i : ℕ) (W : ℕ → ℝ) => W i) P :=
    iIndepFun_infinitePi (P := μ) (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) P :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun (i : ℕ) (W : ℕ → ℝ) => W i) P).1 hiid
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance ≤
      MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint ((↑(Finset.range m) : Set ℕ)) (Set.Ici m) := by
    rw [Set.disjoint_left]
    intro k hk hk'
    simp only [Finset.coe_range, Set.mem_Iio, Set.mem_Ici] at hk hk'
    omega
  have hI := indep_iSup_of_disjoint hle hind hdisj
  -- measurability of the block and of the tail with respect to the two σ-algebras
  have hX : Measurable (fun W : ℕ → ℝ => fun i : Finset.range m => W i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hY : Measurable (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have hXs : Measurable[⨆ i ∈ (↑(Finset.range m) : Set ℕ),
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
      (fun W : ℕ → ℝ => fun i : Finset.range m => W i) := by
    refine @Measurable.of_eval (ℕ → ℝ) (Finset.range m) (fun _ => ℝ)
      (⨆ i ∈ (↑(Finset.range m) : Set ℕ), MeasurableSpace.comap (fun W : ℕ → ℝ => W i)
        inferInstance) (fun _ => inferInstance) _ fun i => ?_
    exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ (↑(Finset.range m) : Set ℕ)) =>
      MeasurableSpace.comap (fun W : ℕ → ℝ => W j) inferInstance) i.val
      (Finset.mem_coe.2 i.property))
  have hYs : Measurable[⨆ i ∈ Set.Ici m,
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
      (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)) := by
    refine @Measurable.of_eval (ℕ → ℝ) ℕ (fun _ => ℝ) (⨆ i ∈ Set.Ici m,
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) (fun _ => inferInstance) _
      fun k => ?_
    exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Set.Ici m) =>
      MeasurableSpace.comap (fun W : ℕ → ℝ => W j) inferInstance) (k + m)
      (Set.mem_Ici.2 (Nat.le_add_left m k)))
  have hindep : ProbabilityTheory.IndepFun (fun W : ℕ → ℝ => fun i : Finset.range m => W i)
      (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)) P := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hXs.comap_le) hYs.comap_le
  have hjoint := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    hX.aemeasurable hY.aemeasurable).1 hindep
  have hmapX : P.map (fun W : ℕ → ℝ => fun i : Finset.range m => W i) =
      Measure.pi fun i : Finset.range m => μ i :=
    Measure.infinitePi_map_restrict μ
  have hmapY : P.map (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)) =
      Measure.infinitePi fun k => μ (k + m) :=
    Measure.map_infinitePi_infinitePi_of_inj (add_left_injective m)
  have hg : Measurable (fun p : (Finset.range m → ℝ) × (ℕ → ℝ) => glueBlock m p.1 p.2) := by
    refine Measurable.of_eval fun k => ?_
    by_cases h : k ∈ Finset.range m
    · have e : (fun p : (Finset.range m → ℝ) × (ℕ → ℝ) => glueBlock m p.1 p.2 k) =
          fun p => p.1 ⟨k, h⟩ := by
        funext p
        simp only [glueBlock, h, ↓reduceDIte]
      rw [e]
      exact (measurable_pi_apply _).comp measurable_fst
    · have e : (fun p : (Finset.range m → ℝ) × (ℕ → ℝ) => glueBlock m p.1 p.2 k) =
          fun p => p.2 (k - m) := by
        funext p
        simp only [glueBlock, h, ↓reduceDIte]
      rw [e]
      exact (measurable_pi_apply _).comp measurable_snd
  have hFg : Measurable (fun p : (Finset.range m → ℝ) × (ℕ → ℝ) => F (glueBlock m p.1 p.2)) :=
    hF.comp hg
  calc ∫⁻ W, F W ∂P
      = ∫⁻ W, F (glueBlock m (fun i : Finset.range m => W i) (fun k => W (k + m))) ∂P :=
        lintegral_congr fun W => by rw [glueBlock_self]
    _ = ∫⁻ p, F (glueBlock m p.1 p.2) ∂(P.map (fun W : ℕ → ℝ =>
          ((fun i : Finset.range m => W i), (fun k : ℕ => W (k + m))))) :=
        (lintegral_map hFg (hX.prodMk hY)).symm
    _ = ∫⁻ p, F (glueBlock m p.1 p.2)
        ∂((P.map (fun W : ℕ → ℝ => fun i : Finset.range m => W i)).prod
          (P.map (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)))) := by rw [hjoint]
    _ = ∫⁻ x, ∫⁻ y, F (glueBlock m x y) ∂(P.map (fun W : ℕ → ℝ => fun k : ℕ => W (k + m)))
          ∂(P.map (fun W : ℕ → ℝ => fun i : Finset.range m => W i)) :=
        lintegral_prod _ hFg.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, F (glueBlock m x y) ∂(Measure.infinitePi fun k => μ (k + m))
          ∂(Measure.pi fun i : Finset.range m => μ i) := by rw [hmapX, hmapY]

end ProbabilityTheory
