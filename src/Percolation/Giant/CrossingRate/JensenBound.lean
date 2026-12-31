/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.DesignatedRoad
public import Percolation.Giant.CrossingRate.GoodPairs

/-!
# A square tangent bound for thinned pair moments

Integrate one tangent to the square, at the lower bound for the mean candidate fraction.
The error for discarded pairs is proportional to the unthinned designated weight and so
has the same scale integral as the main term. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Pair moments under Poisson thinning -/

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

variable {E : Type*} [Fintype E] {r : E → ℝ}

private theorem polyGrowth_of_mem_Icc {C : ℝ} {f : (E → ℕ) → ℝ}
    (hf : ∀ k, f k ∈ Set.Icc 0 C) : PolyGrowth f := by
  refine polyGrowth_of_bdd ((hf 0).1.trans (hf 0).2) fun k => ?_
  rw [abs_of_nonneg (hf k).1]
  exact (hf k).2

private theorem poissonExp_mem_Icc {v : ℝ} (hv : 0 ≤ v) (hr : ∀ e, 0 ≤ r e) {C : ℝ}
    {f : (E → ℕ) → ℝ} (hf : ∀ k, f k ∈ Set.Icc 0 C) : poissonExp v r f ∈ Set.Icc 0 C := by
  refine ⟨poissonExp_nonneg hv hr fun k => (hf k).1, ?_⟩
  have hC : 0 ≤ C := (hf 0).1.trans (hf 0).2
  calc
    poissonExp v r f ≤ poissonExp v r (fun _ => C) := poissonExp_mono hv hr
      (polyGrowth_of_mem_Icc hf) (polyGrowth_of_mem_Icc fun _ => ⟨hC, le_rfl⟩) fun k => (hf k).2
    _ = C := poissonExp_const _ _ _

/-- Take one expectation in the tangent inequality, leaving the sums over edges outside. -/
private theorem poissonExp_weighted_sum_le_add {v : ℝ} (hv : 0 ≤ v) (hr : ∀ e, 0 ≤ r e)
    {a b : ℝ} {F W : E → (E → ℕ) → ℝ} {Z : (E → ℕ) → ℝ}
    (hF : ∀ e, PolyGrowth (F e)) (hW : ∀ e, PolyGrowth (W e)) (hZ : PolyGrowth Z)
    (h : ∀ k, a * (∑ e, r e * F e k) ≤ Z k + b * ∑ e, r e * W e k) :
    a * (∑ e, r e * poissonExp v r (F e)) ≤
      poissonExp v r Z + b * ∑ e, r e * poissonExp v r (W e) := by
  have hf (e : E) (_ : e ∈ univ) := (hF e).const_mul (r e)
  have hw (e : E) (_ : e ∈ univ) := (hW e).const_mul (r e)
  have hsum := (PolyGrowth.finset_sum univ hw).const_mul b
  have hle := poissonExp_mono hv hr ((PolyGrowth.finset_sum univ hf).const_mul a)
    (hZ.add hsum) h
  rw [poissonExp_const_mul, poissonExp_add hv hr hZ hsum, poissonExp_const_mul,
    poissonExp_finset_sum univ hv hr hf, poissonExp_finset_sum univ hv hr hw] at hle
  simpa only [poissonExp_const_mul] using hle

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Network V E}

/-- At each nonnegative scale the square tangent bounds the total candidate designation
by the thinned pair moment and a multiple of the original seeded mean. -/
theorem candidateExp_tangent (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e)
    (n h c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    2 * c * (∑ e, r e * candidateExp G r n h L e) ≤
      poissonExp (1 - Real.exp (-L)) r (fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
        pairMoment G r n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂)) +
      (c ^ 2 + Real.exp (-20)) * ((∑ e, r e) * seededExp r (desigWeight G r n)) := by
  classical
  let t := Real.exp (-L)
  let s := h ^ 2 / t ^ 2
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hu : 0 ≤ 1 - t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))
  let F (e : E) (k₁ k₂ : E → ℕ) :=
    if IsCandidate G s e k₁ then desigWeight G r n e (k₁ + k₂) else 0
  let W (e : E) (k₁ k₂ : E → ℕ) := desigWeight G r n e (k₁ + k₂)
  let Z (k₁ k₂ : E → ℕ) := pairMoment G r n s k₁ (k₁ + k₂)
  have hd (e : E) (k : E → ℕ) : desigWeight G r n e k ∈ Set.Icc 0 (∑ i, r i) :=
    ⟨desigWeight_nonneg _ _ _ _ _, (desigWeight_le_edgeCrossingRate G hr n e k).trans
      (edgeCrossingRate_le_sum G hr _ e)⟩
  have hF (e : E) (k₁ k₂ : E → ℕ) : F e k₁ k₂ ∈ Set.Icc 0 (∑ i, r i) := by
    unfold F
    split
    · exact hd e _
    · exact ⟨le_rfl, hM.le⟩
  have hW (e : E) (k₁ k₂ : E → ℕ) : W e k₁ k₂ ∈ Set.Icc 0 (∑ i, r i) := hd e _
  have hZ (k₁ k₂ : E → ℕ) : Z k₁ k₂ ∈ Set.Icc 0 ((∑ i, r i) ^ 2) :=
    pairMoment_mem hG hr n s k₁ _
  have havg := poissonExp_weighted_sum_le_add hu hr
    (a := 2 * c) (b := c ^ 2 + Real.exp (-20))
    (F := fun e k₁ => poissonExp t r (F e k₁)) (W := fun e k₁ => poissonExp t r (W e k₁))
    (Z := fun k₁ => poissonExp t r (Z k₁))
    (fun e => polyGrowth_of_mem_Icc fun k₁ => poissonExp_mem_Icc ht hr (hF e k₁))
    (fun e => polyGrowth_of_mem_Icc fun k₁ => poissonExp_mem_Icc ht hr (hW e k₁))
    (polyGrowth_of_mem_Icc fun k₁ => poissonExp_mem_Icc ht hr (hZ k₁)) fun k₁ =>
      poissonExp_weighted_sum_le_add ht hr
        (fun e => polyGrowth_of_mem_Icc (hF e k₁)) (fun e => polyGrowth_of_mem_Icc (hW e k₁))
        (polyGrowth_of_mem_Icc (hZ k₁)) fun k₂ => candidate_sum_le_pairMoment_add hG hr n s c k₁ _
  have hthin (e : E) : poissonExp (1 - t) r (fun k₁ => poissonExp t r (W e k₁)) =
      poissonExp 1 r (desigWeight G r n e) := by
    unfold W
    rw [poissonExp_thinning hu ht hr (polyGrowth_of_mem_Icc (hd e)), sub_add_cancel]
  simp_rw [hthin] at havg
  rw [seededExp, mul_inv_cancel_left₀ hM.ne']
  exact havg

private theorem measurable_thinned_pairMoment (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n h : ℝ) :
    Measurable fun L => poissonExp (1 - Real.exp (-L)) r fun k₁ =>
      poissonExp (Real.exp (-L)) r fun k₂ =>
        pairMoment G r n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂) := by
  have hm : Monotone fun L : ℝ => h ^ 2 / Real.exp (-L) ^ 2 := by
    intro x y hxy
    exact div_le_div_of_nonneg_left (sq_nonneg h) (by positivity)
      (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hxy)) _)
  unfold poissonExp
  refine Measurable.tsum fun k₁ => Measurable.mul ?_ (Measurable.tsum fun k₂ =>
    Measurable.mul ?_ ((pairMoment_antitone G hr n k₁ (k₁ + k₂)).comp_monotone hm).measurable)
  all_goals
    apply Continuous.measurable
    unfold poissonWeight
    fun_prop

/-- The weighted expectation of the truncated pair moment is interval integrable on every
ordered interval of nonnegative scales. -/
theorem intervalIntegrable_scaleWeight_pairMoment (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    {n h D L₀ L₁ : ℝ} (hL0 : 0 ≤ L₀) (hL01 : L₀ ≤ L₁) :
    IntervalIntegrable (fun L => scaleWeight D L *
      poissonExp (1 - Real.exp (-L)) r (fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
        pairMoment G r n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂))) volume L₀ L₁ := by
  have hw : Continuous (scaleWeight D) := by unfold scaleWeight; fun_prop
  refine IntervalIntegrable.continuousOn_mul ?_ hw.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL01]
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    (measurable_thinned_pairMoment G hr n h).aestronglyMeasurable (M := (∑ e, r e) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with L hL
  have h₁ : 0 ≤ 1 - Real.exp (-L) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL0.trans hL.1.le)))
  have hb := poissonExp_mem_Icc h₁ hr fun k₁ => poissonExp_mem_Icc (Real.exp_pos (-L)).le hr
    fun k₂ => pairMoment_mem hG hr n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂)
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

end Percolation.CrossingRate

/-! ### A lower bound on the thinned pair moment -/

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

/-- A strict lower bound on the weighted first moment gives its integrability as well:
if the integral were undefined it would be zero. -/
private theorem integrated_sq_tangent {a b c M A δ : ℝ} {w F Z : ℝ → ℝ}
    (hab : a ≤ b) (hc : 0 ≤ c) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (hZ : IntervalIntegrable (fun x => w x * Z x) volume a b)
    (ht : ∀ x ∈ Set.Icc a b, 2 * c * (M * F x) ≤ Z x + (c ^ 2 + δ) * (M * A))
    (hF : c * (A * ∫ x in a..b, w x) < ∫ x in a..b, w x * F x) :
    M * A * (c ^ 2 - δ) * (∫ x in a..b, w x) ≤ ∫ x in a..b, w x * Z x := by
  let K := (c ^ 2 + δ) * (M * A)
  have hwint := hw.intervalIntegrable a b (μ := volume)
  have hJ : 0 ≤ ∫ x in a..b, w x := intervalIntegral.integral_nonneg_of_forall hab hw₀
  have hint := intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (lt_of_le_of_lt (mul_nonneg hc (mul_nonneg hA hJ)) hF).ne'
  have hle := intervalIntegral.integral_mono_on hab (hint.const_mul (2 * c * M))
    (hZ.add (hwint.const_mul K)) fun x hx => by
      calc
        2 * c * M * (w x * F x) = w x * (2 * c * (M * F x)) := by
          rw [mul_left_comm, mul_assoc (2 * c)]
        _ ≤ w x * (Z x + K) := mul_le_mul_of_nonneg_left (ht x hx) (hw₀ x)
        _ = w x * Z x + K * w x := by rw [mul_add, mul_comm (w x) K]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hZ (hwint.const_mul K),
    intervalIntegral.integral_const_mul] at hle
  refine le_of_add_le_add_right (a := K * ∫ x in a..b, w x) ?_
  calc
    _ = 2 * c * M * (c * (A * ∫ x in a..b, w x)) := by unfold K; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hF.le (by positivity : 0 ≤ 2 * c * M)).trans hle

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- If more than `0.812` of the tilted designated mass passes the candidate test on average,
the ordinary scale integral of the truncated pair moment retains a factor of at least
`0.812 ^ 2 - exp (-20)` of the total designated mass. -/
theorem jensen_lower_bound {G : Network V E} (hG : G.IsBond)
    {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {n : ℝ} (hn : 9800 < n) (hA_pos : 0 < seededExp r (desigWeight G r n))
    (hpass : let q := (n / 9800) ^ (2 / 5 : ℝ)
      let D := 9800 * q
      let h := q ^ (-(3 / 4 : ℝ)) / 40
      let L₀ := 12 + Real.log q
      let L₁ := 0.44 * D
      let J := ∫ L in L₀..L₁, scaleWeight D L
      0.812 * (seededExp r (desigWeight G r n) * J) <
        ∫ L in L₀..L₁, scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e * candidateExp G r n h L e)) :
    let q := (n / 9800) ^ (2 / 5 : ℝ)
    let D := 9800 * q
    let h := q ^ (-(3 / 4 : ℝ)) / 40
    let L₀ := 12 + Real.log q
    let L₁ := 0.44 * D
    let J := ∫ L in L₀..L₁, scaleWeight D L
    (∑ e, r e) * seededExp r (desigWeight G r n) * (0.812 ^ 2 - Real.exp (-20)) * J ≤
      ∫ L in L₀..L₁, scaleWeight D L *
        poissonExp (1 - Real.exp (-L)) r (fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
          pairMoment G r n (h ^ 2 / Real.exp (-L) ^ 2) k₁ (k₁ + k₂)) := by
  intro q D h L₀ L₁ J
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  have hq : 1 ≤ q := Real.one_le_rpow ((one_le_div (by norm_num)).mpr hn.le) (by norm_num)
  have hL₀ : 0 ≤ L₀ := add_nonneg (by norm_num) (Real.log_nonneg hq)
  have hL : L₀ ≤ L₁ := (scaleWeight_integrals hq).1.le
  refine integrated_sq_tangent (F := fun L => (∑ e, r e)⁻¹ * ∑ e, r e * candidateExp G r n h L e)
    hL (by norm_num) hM.le hA_pos.le (by unfold scaleWeight; fun_prop) (scaleWeight_nonneg D)
    (intervalIntegrable_scaleWeight_pairMoment hG hr₀ hL₀ hL) ?_ hpass
  intro L hmem
  rw [mul_inv_cancel_left₀ hM.ne']
  exact candidateExp_tangent hG hr₀ hM n h _ (hL₀.trans hmem.1)

end Percolation.CrossingRate
