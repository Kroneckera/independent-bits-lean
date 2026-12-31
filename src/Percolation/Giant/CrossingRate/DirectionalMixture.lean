/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Percolation.Giant.CrossingRate.ExteriorScan
public import Percolation.Giant.CrossingRate.HybridScan
public import Percolation.Giant.CrossingRate.WeightEntropy
public import Percolation.Tools.Probability.ExpMoments

/-!
# The mixture for one endpoint

Choose a road with probability proportional to its rate and expose the cluster at its far
endpoint. The hybrid scan from the near endpoint in the exterior gives a mixture of functions
of independent exponential waits. It preserves the entire law of the designated weight, not
just its mean, and bounds the tilted prefix integral by the one-endpoint passing expectation.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

/-- Use singleton masses to transport signed tests, including the entropy integrand. -/
private theorem integral_scan_eq_poissonExp {I : Type*} [Fintype I] {r : I → ℝ}
    (hr : ∀ e, 0 ≤ r e) {g : (ℕ → ℝ) → (I → ℕ)} (hg : Measurable g)
    (hlaw : ∀ φ : (I → ℕ) → ℝ≥0∞, (∫⁻ W, φ (g W) ∂expSeqLaw 1) =
      ∑' k, ENNReal.ofReal (poissonWeight 1 r k) * φ k)
    (F : (I → ℕ) → ℝ) {C : ℝ} (hF : ∀ k, |F k| ≤ C) :
    (∫ W, F (g W) ∂expSeqLaw 1) = poissonExp 1 r F := by
  classical
  let μ := (expSeqLaw 1).map g
  have hm := (measurable_of_countable F).stronglyMeasurable
  have hi : Integrable F μ := Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun k => (Real.norm_eq_abs _).trans_le (hF k))
  rw [← integral_map_of_stronglyMeasurable hg hm, integral_countable hi, poissonExp_def]
  refine tsum_congr fun k => ?_
  have hk : μ {k} = ENNReal.ofReal (poissonWeight 1 r k) := by
    have hind : Measurable (({k} : Set (I → ℕ)).indicator (1 : (I → ℕ) → ℝ≥0∞)) :=
      measurable_const.indicator (measurableSet_singleton k)
    unfold μ
    rw [← lintegral_indicator_one (measurableSet_singleton k), lintegral_map hind hg, hlaw]
    simp [Set.indicator, mul_ite]
  rw [smul_eq_mul, measureReal_def, hk,
    ENNReal.toReal_ofReal (poissonWeight_nonneg zero_le_one hr k)]

private theorem exp_prefix_score {t : ℝ} (ht : t < 1) {j N : ℕ} (hj : j ≤ N) (W : ℕ → ℝ) :
    Real.exp (-((j : ℝ) * (-Real.log (1 - t) - t)) -
      ∑ k ∈ range N, (if k < j then t else 0) * (1 - W k)) =
      (1 - t) ^ j * Real.exp (t * waitSum j W) := by
  have hs : ∑ k ∈ range N, (if k < j then t else 0) * (1 - W k) =
      t * ((j : ℝ) - waitSum j W) := by
    rw [← sum_subset (range_mono hj) (fun k _ hk => by
      rw [ite_eq_right (mt mem_range.mpr hk), zero_mul])]
    rw [sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)], ← mul_sum,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, waitSum]
  rw [hs, show -((j : ℝ) * (-Real.log (1 - t) - t)) - t * ((j : ℝ) - waitSum j W) =
    (j : ℝ) * Real.log (1 - t) + t * waitSum j W by ring, Real.exp_add,
    Real.exp_natCast_mul, Real.exp_log (sub_pos.mpr ht)]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

private theorem desigWeight_mem_total (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n : ℝ)
    (e : E) (k : E → ℕ) : desigWeight G r n e k ∈ Set.Icc 0 (∑ f, r f) :=
  ⟨desigWeight_nonneg G r n e k, (desigWeight_le_edgeCrossingRate G hr n e k).trans
    (edgeCrossingRate_le_sum G hr _ _)⟩

private theorem bounded_desigWeight_test (G : Network V E) (r : E → ℝ) (n : ℝ) (F : ℝ → ℝ) :
    ∃ C, ∀ e k, |F (desigWeight G r n e k)| ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_range_desigWeight G r n).image fun x => |F x|).exists_le
  exact ⟨C, fun e k => hC _ ⟨_, ⟨(e, k), rfl⟩, rfl⟩⟩

variable [DecidableEq E]

private abbrev Label (G : Network V E) := Σ A : Finset V, {f // f ∈ incEdges G A} → ℕ

open Classical in
private noncomputable def labelMass (G : Network V E) (r : E → ℝ) (x : V) (p : Label G) : ℝ :=
  if IsExposure G x p.1 p.2 then exposureWeight G r p.1 p.2 else 0

private noncomputable def mixtureMass (G : Network V E) (r : E → ℝ) (τ : E → V)
    (i : E × Label G) : ℝ := (∑ e, r e)⁻¹ * r i.1 * labelMass G r (τ i.1) i.2

section

omit [Fintype V]

private theorem labelMass_total [Finite V] (G : Network V E) (hr : ∀ e, 0 ≤ r e) (x : V) :
    ∑' p, labelMass G r x p = 1 := by
  classical
  let _ := Fintype.ofFinite V
  have h := poissonExp_eq_sum_exposures (G := G) hr x (fun _ => 1) (C := 1) (by simp)
  simpa only [poissonExp_const, mul_one, labelMass] using h.symm

private theorem mixtureMass_nonneg (G : Network V E) (hr : ∀ e, 0 ≤ r e) (τ : E → V)
    (i : E × Label G) : 0 ≤ mixtureMass G r τ i := by
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr (sum_nonneg fun e _ => hr e)) (hr _)) ?_
  unfold labelMass
  split
  · exact poissonWeight_nonneg zero_le_one (fun f : {f // f ∈ incEdges G i.2.1} => hr f.val)
      i.2.2
  · exact le_rfl

private theorem summable_mixtureMass [Finite V] (G : Network V E) (hr : ∀ e, 0 ≤ r e) (τ : E → V) :
    Summable (mixtureMass G r τ) := by
  refine (summable_prod_of_nonneg (mixtureMass_nonneg G hr τ)).mpr ⟨fun e => ?_, .of_finite⟩
  exact (expWait_summable_of_tsum_eq_one _ (labelMass_total G hr (τ e))).mul_left
    ((∑ f, r f)⁻¹ * r e)

open Classical in
private theorem sum_mixtureMass_mul [Finite V] (hr : ∀ e, 0 ≤ r e) (τ : E → V) (X : E × Label G → ℝ)
    {C : ℝ} (hX : ∀ i, |X i| ≤ C) :
    ∑' i, mixtureMass G r τ i * X i = (∑ e, r e)⁻¹ * ∑ e, r e * ∑' p : Label G,
      if IsExposure G (τ e) p.1 p.2 then exposureWeight G r p.1 p.2 * X (e, p) else 0 := by
  have hs : Summable fun i => mixtureMass G r τ i * X i := by
    refine Summable.of_norm_bounded ((summable_mixtureMass G hr τ).mul_right C) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mixtureMass_nonneg G hr τ i)]
    exact mul_le_mul_of_nonneg_left (hX i) (mixtureMass_nonneg G hr τ i)
  rw [hs.tsum_prod, tsum_fintype, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [mixtureMass, labelMass, mul_assoc, ite_mul, zero_mul]

private theorem sum_mixtureMass_mono [Finite V] (hr : ∀ e, 0 ≤ r e) (τ : E → V)
    (X Y : E × Label G → ℝ) {C : ℝ} (hX : ∀ i, 0 ≤ X i) (hY : ∀ i, Y i ∈ Set.Icc 0 C)
    (hscan : ∀ i, IsExposure G (τ i.1) i.2.1 i.2.2 → X i ≤ Y i) :
    ∑' i, mixtureMass G r τ i * X i ≤ ∑' i, mixtureMass G r τ i * Y i := by
  classical
  have hρ := mixtureMass_nonneg G hr τ
  have hxy (i) : mixtureMass G r τ i * X i ≤ mixtureMass G r τ i * Y i := by
    by_cases hp : IsExposure G (τ i.1) i.2.1 i.2.2
    · exact mul_le_mul_of_nonneg_left (hscan i hp) (hρ i)
    · simp only [mixtureMass, labelMass, ite_eq_right hp, mul_zero, zero_mul, le_refl]
  have hs : Summable fun i => mixtureMass G r τ i * Y i :=
    .of_nonneg_of_le (fun i => mul_nonneg (hρ i) (hY i).1)
      (fun i => mul_le_mul_of_nonneg_left (hY i).2 (hρ i))
      ((summable_mixtureMass G hr τ).mul_right C)
  have hs' := Summable.of_nonneg_of_le (fun i => mul_nonneg (hρ i) (hX i)) hxy hs
  exact hs'.tsum_le_tsum hxy hs

private theorem mixtureMass_total [Finite V] (G : Network V E) (hr : ∀ e, 0 ≤ r e)
    (hM : 0 < ∑ e, r e) (τ : E → V) : ∑' i, mixtureMass G r τ i = 1 := by
  rw [(summable_mixtureMass G hr τ).tsum_prod, tsum_fintype]
  simp only [mixtureMass, tsum_mul_left, labelMass_total G hr, mul_one, ← mul_sum,
    inv_mul_cancel₀ hM.ne']

end

/-- One scan suffices for every prefix length and thinning probability. -/
private theorem exists_label_score (hG : G.IsBond) (hG₂ : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (n : ℝ) {e : E} {x y : V} (hm : G.members e = {x, y}) (hne : x ≠ y)
    (p : Label G) :
    ∃ Φ : (ℕ → ℝ) → ℝ, Measurable Φ ∧ (∀ W, Φ W ∈ Set.Icc 0 (∑ e, r e)) ∧
      (∀ W, ∃ k, Φ W = desigWeight G r n e k) ∧
      (∀ F : ℝ → ℝ, (∫ W, F (Φ W) ∂expSeqLaw 1) =
        poissonExp 1 (fun f : {f // f ∉ incEdges G p.1} => r f.val)
          (fun ξ => F (desigWeight G r n e (glueCounts G p.1 p.2 ξ)))) ∧
      (IsExposure G y p.1 p.2 → ∀ {h L : ℝ} {N : ℕ}, 0 < h → 0 < L →
        h ^ 2 / Real.exp (-L) ^ 2 ≤ Real.exp n / 4 → ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ ≤ N →
        (∫ W, Φ W * Real.exp (-prefixPenalty h L -
          ∑ k ∈ range N, prefixCoeff h L k * (1 - W k)) ∂expSeqLaw 1) ≤
          exteriorExp G r n h L x e p.1 p.2) := by
  have hr₀ := fun e => (hr e).le
  obtain ⟨g, hg, hlaw, hscan⟩ := exists_hybrid_scan_coupling (exterior G p.1)
    (fun f => hG f.val) (fun f => hG₂ f.val) (fun f => hr f.val) x
  let B := fun ξ => desigWeight G r n e (glueCounts G p.1 p.2 ξ)
  refine ⟨fun W => B (g W), (measurable_of_countable B).comp hg,
    fun W => desigWeight_mem_total G hr₀ n e (glueCounts G p.1 p.2 (g W)),
    fun W => ⟨glueCounts G p.1 p.2 (g W), rfl⟩, ?_, ?_⟩
  · intro F
    obtain ⟨C, hC⟩ := bounded_desigWeight_test G r n F
    exact integral_scan_eq_poissonExp (r := fun f : {f // f ∉ incEdges G p.1} => r f.val)
      (fun f => hr₀ f.val) hg hlaw (fun ξ => F (B ξ)) (C := C)
      (fun ξ => hC e (glueCounts G p.1 p.2 ξ))
  · intro hp h L N hh hL hcut hN
    have ht := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)
    obtain ⟨hmono, hlarge⟩ := desigWeight_exterior_mono (n := n) hG hG₂ hr hm hne hp
    have hpos : 1 ≤ ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hs := hscan B (∑ e, r e) (sum_nonneg fun e _ => hr₀ e)
      (fun ξ => desigWeight_mem_total G hr₀ n e (glueCounts G p.1 p.2 ξ)) hmono
      (Real.exp (-L)) ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ (Real.exp_pos _) ht hpos
      (fun ξ hξ => by
        by_contra hne'
        exact hξ.not_ge (Nat.ceil_le.mpr (hcut.trans (hlarge ξ hne'))))
    simp only [prefixPenalty, prefixCoeff, exp_prefix_score ht hN, exteriorExp]
    simpa only [Nat.ceil_le, B] using hs

private theorem exteriorExp_mem_total (hr : ∀ e, 0 ≤ r e) (n h : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (x : V) (e : E) (p : Label G) : exteriorExp G r n h L x e p.1 p.2 ∈ Set.Icc 0 (∑ f, r f) := by
  let R := fun f : {f // f ∉ incEdges G p.1} => r f.val
  have hR : ∀ f, 0 ≤ R f := fun f => hr f.val
  have hM : 0 ≤ ∑ f, r f := sum_nonneg fun f _ => hr f
  have avg {v : ℝ} (hv : 0 ≤ v) {F : ({f // f ∉ incEdges G p.1} → ℕ) → ℝ}
      (hF : ∀ ξ, F ξ ∈ Set.Icc 0 (∑ f, r f)) : poissonExp v R F ∈ Set.Icc 0 (∑ f, r f) := by
    refine ⟨poissonExp_nonneg hv hR fun ξ => (hF ξ).1, ?_⟩
    have hg := polyGrowth_of_bdd (f := F) hM fun ξ => by
      rw [abs_of_nonneg (hF ξ).1]; exact (hF ξ).2
    exact (poissonExp_mono hv hR hg (polyGrowth_of_bdd hM fun _ => (abs_of_nonneg hM).le)
      (fun ξ => (hF ξ).2)).trans_eq (poissonExp_const _ _ _)
  unfold exteriorExp
  refine avg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))) fun ξ =>
    avg (Real.exp_pos _).le fun η => ?_
  split
  · exact desigWeight_mem_total G hr n e _
  · exact ⟨le_rfl, hM⟩

private theorem mixture_integral_eq (hr : ∀ e, 0 ≤ r e) (τ : E → V) (n : ℝ)
    (Φ : E × Label G → (ℕ → ℝ) → ℝ) (F : ℝ → ℝ)
    (hval : ∀ i W, ∃ k, Φ i W = desigWeight G r n i.1 k)
    (hlaw : ∀ i, (∫ W, F (Φ i W) ∂expSeqLaw 1) =
      poissonExp 1 (fun f : {f // f ∉ incEdges G i.2.1} => r f.val)
        (fun ξ => F (desigWeight G r n i.1 (glueCounts G i.2.1 i.2.2 ξ)))) :
    ∑' i, mixtureMass G r τ i * ∫ W, F (Φ i W) ∂expSeqLaw 1 =
      seededExp r (fun e k => F (desigWeight G r n e k)) := by
  classical
  obtain ⟨C, hC⟩ := bounded_desigWeight_test G r n F
  have hbd (i : E × Label G) : |∫ W, F (Φ i W) ∂expSeqLaw 1| ≤ C := by
    have hb (W) : ‖F (Φ i W)‖ ≤ C := by
      obtain ⟨k, hk⟩ := hval i W
      rw [hk, Real.norm_eq_abs]
      exact hC i.1 k
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (ae_of_all (expSeqLaw 1) hb)
  rw [sum_mixtureMass_mul hr τ _ hbd, seededExp]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [poissonExp_eq_sum_exposures (G := G) hr (τ e) _ (hC e)]
  simp only [hlaw]

private theorem mixture_score_le (hG : G.IsBond) (hG₂ : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) {σ τ : E → V} (hm : ∀ e, G.members e = {σ e, τ e})
    (hne : ∀ e, σ e ≠ τ e) {n h L : ℝ} (hL : 0 ≤ L) (X : E × Label G → ℝ)
    (hX : ∀ i, 0 ≤ X i) (hscan : ∀ i, IsExposure G (τ i.1) i.2.1 i.2.2 →
      X i ≤ exteriorExp G r n h L (σ i.1) i.1 i.2.1 i.2.2) :
    ∑' i, mixtureMass G r τ i * X i ≤
      (∑ e, r e)⁻¹ * ∑ e, r e * endpointExp G r n h L (σ e) e := by
  classical
  have hr₀ := fun e => (hr e).le
  let Y (i : E × Label G) := exteriorExp G r n h L (σ i.1) i.1 i.2.1 i.2.2
  have hY (i) : Y i ∈ Set.Icc 0 (∑ f, r f) :=
    exteriorExp_mem_total (G := G) hr₀ n h hL (σ i.1) i.1 i.2
  have hstep := sum_mixtureMass_mono (G := G) hr₀ τ X Y hX hY hscan
  have hbd (i) : |Y i| ≤ ∑ f, r f := (abs_of_nonneg (hY i).1).trans_le (hY i).2
  have hsplit := sum_mixtureMass_mul (G := G) hr₀ τ Y hbd
  have hrow (e : E) := sum_exteriorExp_le (n := n) (h := h) hG hG₂ hr hL (hm e) (hne e)
  have hall := sum_le_sum (s := univ) fun e _ => mul_le_mul_of_nonneg_left (hrow e) (hr₀ e)
  have hM : 0 ≤ ∑ e, r e := sum_nonneg fun e _ => hr₀ e
  have hu := mul_le_mul_of_nonneg_left hall (inv_nonneg.mpr hM)
  exact (hstep.trans_eq hsplit).trans hu

omit [DecidableEq E] in
/-- Exposing the far endpoint `τ` gives a probability mixture preserving all tests of the
weight. Its prefix tilt is dominated by the passing expectation at the near endpoint `σ`. -/
theorem exists_endpoint_mixture (hG : G.IsBond) (hG₂ : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) (n : ℝ) {σ τ : E → V}
    (hm : ∀ e, G.members e = {σ e, τ e}) (hne : ∀ e, σ e ≠ τ e) :
    let ι := E × (Σ A : Finset V, {f // f ∈ incEdges G A} → ℕ)
    ∃ (ρ : ι → ℝ) (Φ : ι → (ℕ → ℝ) → ℝ),
      (∀ i, 0 ≤ ρ i) ∧ (∑' i, ρ i) = 1 ∧ (∀ i, Measurable (Φ i)) ∧
      (∀ i W, Φ i W ∈ Set.Icc 0 (∑ e, r e)) ∧
      (∀ F : ℝ → ℝ, (∑' i, ρ i * ∫ W, F (Φ i W) ∂expSeqLaw 1) =
        seededExp r (fun e k => F (desigWeight G r n e k))) ∧
      ∀ {h L : ℝ} {N : ℕ}, 0 < h → 0 < L → h ^ 2 / Real.exp (-L) ^ 2 ≤ Real.exp n / 4 →
        ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ ≤ N →
        (∑' i, ρ i * ∫ W, Φ i W * Real.exp (-prefixPenalty h L -
          ∑ k ∈ range N, prefixCoeff h L k * (1 - W k)) ∂expSeqLaw 1) ≤
          (∑ e, r e)⁻¹ * ∑ e, r e * endpointExp G r n h L (σ e) e := by
  classical
  intro ι
  have hr₀ := fun e => (hr e).le
  choose Φ hmeas hb hval hlaw hs using fun i : ι =>
    exists_label_score hG hG₂ hr n (hm i.1) (hne i.1) i.2
  refine ⟨mixtureMass G r τ, Φ, mixtureMass_nonneg G hr₀ τ, mixtureMass_total G hr₀ hM τ,
    hmeas, hb, fun F => mixture_integral_eq hr₀ τ n Φ F hval (fun i => hlaw i F), ?_⟩
  intro h L N hh hL hcut hN
  exact mixture_score_le hG hG₂ hr hm hne hL.le _
    (fun i => integral_nonneg fun W => mul_nonneg (hb i W).1 (Real.exp_pos _).le)
    (fun i hp => hs i hp hh hL hcut hN)

end Percolation.CrossingRate
