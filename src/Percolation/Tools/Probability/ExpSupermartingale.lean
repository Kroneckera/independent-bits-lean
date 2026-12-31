/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ExpSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Maximal bounds for centered exponential sums

We stop the exponential process at the first crossing of a linear boundary,
for either sign of the centered arrival times.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Second-order bound for `-log (1 - x)`. -/
private theorem neg_log_one_sub_sub_le {lam x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hx : |x| = lam) : -Real.log (1 - x) - x ≤ lam ^ 2 / (2 * (1 - lam)) := by
  have hS := Real.hasSum_pow_div_log_of_abs_lt_one (hx ▸ hlam1 : |x| < 1)
  have hS' : HasSum (fun n : ℕ => x ^ (n + 1 + 1) / ((n : ℝ) + 1 + 1))
      (-Real.log (1 - x) - x) := by
    have h := (hasSum_nat_add_iff' 1).2 hS
    simpa [Finset.sum_range_one] using h
  have hG : HasSum (fun n : ℕ => lam ^ 2 / 2 * lam ^ n) (lam ^ 2 / 2 * (1 - lam)⁻¹) :=
    (hasSum_geometric_of_lt_one hlam0.le hlam1).mul_left _
  have hle : ∀ n : ℕ, x ^ (n + 1 + 1) / ((n : ℝ) + 1 + 1) ≤ lam ^ 2 / 2 * lam ^ n := by
    intro n
    have h1 : x ^ (n + 1 + 1) ≤ lam ^ (n + 1 + 1) := by
      have := le_abs_self (x ^ (n + 1 + 1))
      rwa [abs_pow, hx] at this
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc x ^ (n + 1 + 1) / ((n : ℝ) + 1 + 1)
        ≤ lam ^ (n + 1 + 1) / ((n : ℝ) + 1 + 1) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ lam ^ (n + 1 + 1) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = lam ^ 2 / 2 * lam ^ n := by ring
  have key := hasSum_le hle hS' hG
  have heq : lam ^ 2 / 2 * (1 - lam)⁻¹ = lam ^ 2 / (2 * (1 - lam)) := by
    have : (1 - lam) ≠ 0 := by linarith
    field_simp
  linarith [key, heq]

/-- Exponential integral with unit rate: `∫⁻ exp (a (x - 1) - κ) dExp(1) = exp (-a - κ)/(1 - a)`. -/
theorem lintegral_expMeasure_one_exp (a κ : ℝ) (ha : a < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * (x - 1) - κ)) ∂expMeasure 1 =
      ENNReal.ofReal (Real.exp (-a - κ) / (1 - a)) := by
  have hpos : (0 : ℝ) < 1 - a := by linarith
  have hdens : ∀ x : ℝ, 0 ≤ x → gammaPDF 1 1 x = ENNReal.ofReal (Real.exp (-x)) := by
    intro x hx
    simp [gammaPDF_of_nonneg hx]
  have hmeasD : Measurable (gammaPDF 1 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 1)
  have hmeasg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * (x - 1) - κ))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeasD hmeasg]
  have hfun : ∀ x : ℝ, (gammaPDF 1 1 * fun x : ℝ => ENNReal.ofReal (Real.exp (a * (x - 1) - κ))) x
      = Set.indicator (Set.Ici 0)
          (fun x : ℝ => ENNReal.ofReal (Real.exp (-a - κ) * Real.exp (-((1 - a) * x)))) x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 hx)]
      simp only [Pi.mul_apply]
      rw [hdens x hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.1 h))]
      simp only [Pi.mul_apply]
      rw [gammaPDF_of_neg (not_le.1 hx), zero_mul]
  rw [lintegral_congr hfun, lintegral_indicator measurableSet_Ici,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) (r := 1 - a) one_pos hpos
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at hI
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, hI, mul_one_div]
  · have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(1 - a) * x)) (Set.Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 hpos
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(1 - a) * x)) (Set.Ici 0) :=
      h1.congr_set_ae Ioi_ae_eq_Ici.symm
    have h3 : IntegrableOn (fun x : ℝ => Real.exp (-a - κ) * Real.exp (-(1 - a) * x))
        (Set.Ici 0) := h2.const_mul _
    refine h3.congr_fun (fun x _ => ?_) measurableSet_Ici
    simp only [neg_mul]
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

/-- Coordinates `W i` for `i < n` and the `n`-th coordinate are independent under `expSeqLaw 1`,
so a function of the first `n` coordinates times a function of `W n` integrates to a product. -/
theorem lintegral_mul_coord_eq (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable[⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance]
      F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ W, F W * g (W n) ∂expSeqLaw 1 = (∫⁻ W, F W ∂expSeqLaw 1) * ∫⁻ x, g x ∂expMeasure 1 := by
  have hP1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hPi : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure 1) := fun _ => hP1
  have hiid : iIndepFun (fun (i : ℕ) (W : ℕ → ℝ) => W i)
      (Measure.infinitePi fun _ : ℕ => expMeasure 1) := by
    have : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ => expMeasure 1) i) := hPi
    exact iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ : ℕ => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  have hind : iIndep (fun i : ℕ => MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance)
      (expSeqLaw 1) :=
    (iIndepFun_iff_iIndep (fun _ : ℕ => (inferInstance : MeasurableSpace ℝ))
      (fun (i : ℕ) (W : ℕ → ℝ) => W i) (expSeqLaw 1)).1 hiid
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance ≤
      MeasurableSpace.pi := fun i => (measurable_pi_apply i).comap_le
  have hdisj : Disjoint (Set.Iio n) ({n} : Set ℕ) :=
    Set.disjoint_singleton_right.2 (lt_irrefl n)
  have hI := indep_iSup_of_disjoint hle hind hdisj
  have hMf : (⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) ≤
      MeasurableSpace.pi := iSup₂_le fun i _ => hle i
  have hMg : (⨆ i ∈ ({n} : Set ℕ), MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) ≤
      MeasurableSpace.pi := iSup₂_le fun i _ => hle i
  have hG : Measurable[⨆ i ∈ ({n} : Set ℕ),
      MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance] (fun W : ℕ → ℝ => g (W n)) :=
    (hg.comp (comap_measurable (fun W : ℕ → ℝ => W n))).mono
      (le_iSup₂ (f := fun i (_ : i ∈ ({n} : Set ℕ)) =>
        MeasurableSpace.comap (fun W : ℕ → ℝ => W i) inferInstance) n rfl) le_rfl
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hMf hMg hI hF hG]
  congr 1
  have hmap : (expSeqLaw 1).map (fun W : ℕ → ℝ => W n) = expMeasure 1 := by
    have : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ => expMeasure 1) i) := hPi
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => expMeasure 1) n
  calc ∫⁻ W, g (W n) ∂expSeqLaw 1
      = ∫⁻ x, g x ∂((expSeqLaw 1).map (fun W : ℕ → ℝ => W n)) :=
        (lintegral_map hg (measurable_pi_apply n)).symm
    _ = ∫⁻ x, g x ∂expMeasure 1 := by rw [hmap]

/-- Sets of the form `{ω | ∀ j < n, f j ω < c}` are measurable when each `f j`, `j < n`, is. -/
private theorem measurableSet_forall_lt_aux {Ω : Type*} {m : MeasurableSpace Ω} (f : ℕ → Ω → ℝ)
    (c : ℝ) (n : ℕ) (hf : ∀ j < n, Measurable[m] (f j)) :
    MeasurableSet[m] {ω | ∀ j < n, f j ω < c} := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : {ω | ∀ j < k + 1, f j ω < c} =
        {ω | ∀ j < k, f j ω < c} ∩ {ω | f k ω < c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · exact h2
    rw [hk]
    exact (ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))).inter
      (measurableSet_lt (hf k (Nat.lt_succ_self k)) measurable_const)

/-- **Stopped supermartingale maximal bound** on a probability space. -/
private theorem prob_exists_le_of_stepwise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : ℕ → Ω → ℝ) (hM : ∀ n, Measurable (M n))
    (hM0 : ∀ ω, M 0 ω = 1) {c : ℝ}
    (hstep : ∀ n : ℕ, ∫⁻ ω, {ω | ∀ j < n + 1, M j ω < c}.indicator
        (fun ω => ENNReal.ofReal (M (n + 1) ω)) ω ∂μ ≤
      ∫⁻ ω, {ω | ∀ j < n + 1, M j ω < c}.indicator (fun ω => ENNReal.ofReal (M n ω)) ω ∂μ)
    (N : ℕ) :
    ENNReal.ofReal c * μ {ω | ∃ j ≤ N, c ≤ M j ω} ≤ 1 := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Set Ω, R = fun n => {ω | ∀ j < n, M j ω < c} := ⟨_, rfl⟩
  have hRdef : ∀ n, R n = {ω | ∀ j < n, M j ω < c} := fun n => by rw [hR]
  have hmemR : ∀ n ω, ω ∈ R n ↔ ∀ j < n, M j ω < c := fun n ω => by rw [hRdef]; rfl
  have hRm : ∀ n, MeasurableSet (R n) := fun n => by
    rw [hRdef]; exact measurableSet_forall_lt_aux M c n (fun j _ => hM j)
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → Ω → ℝ≥0∞, Y = fun n ω =>
      (R n).indicator (fun ω => ENNReal.ofReal (M n ω)) ω +
        (R n)ᶜ.indicator (fun _ => ENNReal.ofReal c) ω := ⟨_, rfl⟩
  have hYdef : ∀ n ω, Y n ω = (R n).indicator (fun ω => ENNReal.ofReal (M n ω)) ω +
      (R n)ᶜ.indicator (fun _ => ENNReal.ofReal c) ω := fun n ω => by rw [hY]
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    have : Y n = fun ω => (R n).indicator (fun ω => ENNReal.ofReal (M n ω)) ω +
        (R n)ᶜ.indicator (fun _ => ENNReal.ofReal c) ω := funext (hYdef n)
    rw [this]
    exact ((ENNReal.measurable_ofReal.comp (hM n)).indicator (hRm n)).add
      (measurable_const.indicator (hRm n).compl)
  -- one-step inequality for the stopped process
  have hD1 : ∀ n : ℕ, ∫⁻ ω, Y (n + 1) ω ∂μ ≤ ∫⁻ ω, Y n ω ∂μ := by
    intro n
    have hA : MeasurableSet (R (n + 1)) := hRm (n + 1)
    have hsub : R (n + 1) ⊆ R n := fun ω hω => (hmemR n ω).2 fun j hj =>
      (hmemR (n + 1) ω).1 hω j (Nat.lt_succ_of_lt hj)
    have hstep' := hstep n
    rw [← hRdef (n + 1)] at hstep'
    have hAm1 : Measurable ((R (n + 1)).indicator (fun ω => ENNReal.ofReal (M (n + 1) ω))) :=
      (ENNReal.measurable_ofReal.comp (hM (n + 1))).indicator hA
    have hAm0 : Measurable ((R (n + 1)).indicator (fun ω => ENNReal.ofReal (M n ω))) :=
      (ENNReal.measurable_ofReal.comp (hM n)).indicator hA
    have hY1 : ∀ ω, Y (n + 1) ω = (R (n + 1)).indicator (fun ω => ENNReal.ofReal (M (n + 1) ω)) ω +
        (R (n + 1))ᶜ.indicator (fun _ => ENNReal.ofReal c) ω := fun ω => hYdef (n + 1) ω
    have hpt2 : ∀ ω, (R (n + 1)).indicator (fun ω => ENNReal.ofReal (M n ω)) ω +
        (R (n + 1))ᶜ.indicator (Y n) ω = Y n ω := by
      intro ω
      by_cases h : ω ∈ R (n + 1)
      · have hn : ω ∈ R n := hsub h
        rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show ω ∉ (R (n + 1))ᶜ from
            fun h' => h' h), hYdef, Set.indicator_of_mem hn,
          Set.indicator_of_notMem (show ω ∉ (R n)ᶜ from fun h' => h' hn), add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show ω ∈ (R (n + 1))ᶜ from h),
          zero_add]
    have hpt3 : ∀ ω, (R (n + 1))ᶜ.indicator (fun _ => ENNReal.ofReal c) ω ≤
        (R (n + 1))ᶜ.indicator (Y n) ω := by
      intro ω
      by_cases h : ω ∈ R (n + 1)
      · rw [Set.indicator_of_notMem (show ω ∉ (R (n + 1))ᶜ from fun h' => h' h),
          Set.indicator_of_notMem (show ω ∉ (R (n + 1))ᶜ from fun h' => h' h)]
      · rw [Set.indicator_of_mem (show ω ∈ (R (n + 1))ᶜ from h),
          Set.indicator_of_mem (show ω ∈ (R (n + 1))ᶜ from h), hYdef]
        by_cases hn : ω ∈ R n
        · rw [Set.indicator_of_mem hn, Set.indicator_of_notMem (show ω ∉ (R n)ᶜ from
            fun h' => h' hn), add_zero]
          apply ENNReal.ofReal_le_ofReal
          by_contra hlt
          have hlt' : M n ω < c := not_le.1 hlt
          apply h
          rw [hmemR] at hn
          rw [hmemR]
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
          · exact hn j hj'
          · exact hlt'
        · rw [Set.indicator_of_notMem hn, zero_add, Set.indicator_of_mem (show ω ∈ (R n)ᶜ from hn)]
    calc ∫⁻ ω, Y (n + 1) ω ∂μ
        = ∫⁻ ω, ((R (n + 1)).indicator (fun ω => ENNReal.ofReal (M (n + 1) ω)) ω +
            (R (n + 1))ᶜ.indicator (fun _ => ENNReal.ofReal c) ω) ∂μ := lintegral_congr hY1
      _ = ∫⁻ ω, (R (n + 1)).indicator (fun ω => ENNReal.ofReal (M (n + 1) ω)) ω ∂μ +
            ∫⁻ ω, (R (n + 1))ᶜ.indicator (fun _ => ENNReal.ofReal c) ω ∂μ :=
          lintegral_add_left hAm1 _
      _ ≤ ∫⁻ ω, (R (n + 1)).indicator (fun ω => ENNReal.ofReal (M n ω)) ω ∂μ +
            ∫⁻ ω, (R (n + 1))ᶜ.indicator (Y n) ω ∂μ :=
          add_le_add hstep' (lintegral_mono hpt3)
      _ = ∫⁻ ω, ((R (n + 1)).indicator (fun ω => ENNReal.ofReal (M n ω)) ω +
            (R (n + 1))ᶜ.indicator (Y n) ω) ∂μ := (lintegral_add_left hAm0 _).symm
      _ = ∫⁻ ω, Y n ω ∂μ := lintegral_congr hpt2
  have hY0 : ∫⁻ ω, Y 0 ω ∂μ = 1 := by
    have h0 : ∀ ω, Y 0 ω = 1 := fun ω => by
      have hω : ω ∈ R 0 := (hmemR 0 ω).2 fun j hj => absurd hj (Nat.not_lt_zero j)
      rw [hYdef, Set.indicator_of_mem hω, Set.indicator_of_notMem (show ω ∉ (R 0)ᶜ from
        fun h' => h' hω), add_zero, hM0 ω, ENNReal.ofReal_one]
    simp only [h0, lintegral_const, measure_univ, mul_one]
  have hmono : ∫⁻ ω, Y (N + 1) ω ∂μ ≤ ∫⁻ ω, Y 0 ω ∂μ :=
    (antitone_nat_of_succ_le (f := fun n => ∫⁻ ω, Y n ω ∂μ) hD1) (Nat.zero_le _)
  have hMark : ENNReal.ofReal c * μ {ω | ∃ j ≤ N, c ≤ M j ω} ≤ ∫⁻ ω, Y (N + 1) ω ∂μ := by
    have hsub : {ω | ∃ j ≤ N, c ≤ M j ω} ⊆ {ω | ENNReal.ofReal c ≤ Y (N + 1) ω} := by
      intro ω hω
      obtain ⟨j, hj, hcj⟩ := hω
      have hnot : ω ∉ R (N + 1) := fun h => by
        rw [hmemR] at h
        exact absurd (h j (Nat.lt_succ_of_le hj)) (not_lt.2 hcj)
      change ENNReal.ofReal c ≤ Y (N + 1) ω
      rw [hYdef, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem (show ω ∈ (R (N + 1))ᶜ from hnot), zero_add]
    calc ENNReal.ofReal c * μ {ω | ∃ j ≤ N, c ≤ M j ω}
        ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ Y (N + 1) ω} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ ω, Y (N + 1) ω ∂μ :=
          mul_meas_ge_le_lintegral₀ (hYm (N + 1)).aemeasurable (ENNReal.ofReal c)
  calc ENNReal.ofReal c * μ {ω | ∃ j ≤ N, c ≤ M j ω} ≤ ∫⁻ ω, Y (N + 1) ω ∂μ := hMark
    _ ≤ ∫⁻ ω, Y 0 ω ∂μ := hmono
    _ = 1 := hY0

/-- **Stopped supermartingale bound (§3)**: for `0 < λ < 1`, `b : ℝ`, horizon `N : ℕ`, and sign
`σ ∈ {1, -1}` (parametrized as `bSign : Bool`),
`P(∃ j ≤ N, λ * (σ * (T_j - j)) - j * λ^2 / (2 * (1 - λ)) ≥ b) ≤ exp (-b)`. -/
theorem expSeqLaw_sup_martingale_le {lam b : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (N : ℕ) (pos : Bool) :
    let σ : ℝ := if pos then 1 else -1
    (expSeqLaw 1).real {W | ∃ j ≤ N,
      b ≤ lam * (σ * (waitSum j W - (j : ℝ))) - (j : ℝ) * lam ^ 2 / (2 * (1 - lam))} ≤
      Real.exp (-b) := by
  intro σ
  have hσabs : |σ| = 1 := by
    cases pos <;> simp [σ]
  clear_value σ
  have ha_abs : |lam * σ| = lam := by rw [abs_mul, hσabs, abs_of_pos hlam0, mul_one]
  have ha1 : lam * σ < 1 := by
    have := le_abs_self (lam * σ)
    rw [ha_abs] at this
    linarith
  have hpos1 : (0 : ℝ) < 1 - lam * σ := by linarith
  -- the one-step integral bound
  have hint : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * σ * (x - 1) - lam ^ 2 / (2 * (1 - lam))))
      ∂expMeasure 1 ≤ 1 := by
    rw [lintegral_expMeasure_one_exp (lam * σ) (lam ^ 2 / (2 * (1 - lam))) ha1,
      ENNReal.ofReal_le_one, div_le_one hpos1]
    have hlog := neg_log_one_sub_sub_le (x := lam * σ) hlam0 hlam1 ha_abs
    calc Real.exp (-(lam * σ) - lam ^ 2 / (2 * (1 - lam)))
        ≤ Real.exp (Real.log (1 - lam * σ)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 - lam * σ := Real.exp_log hpos1
  -- the exponential supermartingale
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ → (ℕ → ℝ) → ℝ, M = fun j W => Real.exp
      (lam * (σ * (waitSum j W - (j : ℝ))) - (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) :=
    ⟨_, rfl⟩
  have hMval : ∀ j W, M j W = Real.exp
      (lam * (σ * (waitSum j W - (j : ℝ))) - (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) :=
    fun j W => by rw [hM_def]
  have hMnonneg : ∀ j W, 0 ≤ M j W := fun j W => by
    rw [hMval]
    exact (Real.exp_pos _).le
  have hws : ∀ j : ℕ, Measurable (fun W : ℕ → ℝ => waitSum j W) := fun j =>
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hMm : ∀ j : ℕ, Measurable (M j) := fun j => by
    have h1 : Measurable (fun W : ℕ → ℝ => lam * (σ * (waitSum j W - (j : ℝ))) -
        (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) := by
      have h2 : Measurable (fun W : ℕ → ℝ => σ * (waitSum j W - (j : ℝ))) :=
        ((hws j).sub_const _).const_mul σ
      exact (h2.const_mul lam).sub_const _
    have hfun : M j = fun W => Real.exp (lam * (σ * (waitSum j W - (j : ℝ))) -
        (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) := funext (hMval j)
    rw [hfun]
    exact Real.measurable_exp.comp h1
  have hM0 : ∀ W, M 0 W = 1 := fun W => by
    rw [hMval]
    simp [waitSum_zero]
  have hstep_eq : ∀ (n : ℕ) (W : ℕ → ℝ), M (n + 1) W =
      M n W * Real.exp (lam * σ * (W n - 1) - lam ^ 2 / (2 * (1 - lam))) := by
    intro n W
    rw [hMval, hMval, ← Real.exp_add]
    congr 1
    rw [waitSum_succ]
    push_cast
    ring
  -- one-step inequality for the indicator-stopped process
  have hstep_main : ∀ n : ℕ,
      ∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
        (fun W => ENNReal.ofReal (M (n + 1) W)) W ∂expSeqLaw 1 ≤
      ∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
        (fun W => ENNReal.ofReal (M n W)) W ∂expSeqLaw 1 := by
    intro n
    have hcoord : ∀ i, i < n → Measurable[⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance] (fun W : ℕ → ℝ => W i) :=
      fun i hi => Measurable.of_comap_le (le_iSup₂ (f := fun k (_ : k ∈ Set.Iio n) =>
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance) i hi)
    have hwsP : ∀ j, j ≤ n → Measurable[⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance]
        (fun W : ℕ → ℝ => waitSum j W) := fun j hj =>
      Finset.measurable_sum _ fun i hi => hcoord i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj)
    have hMP : ∀ j, j ≤ n → Measurable[⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance] (M j) := by
      intro j hj
      have h2 : Measurable[⨆ k ∈ Set.Iio n,
          MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance]
          (fun W : ℕ → ℝ => σ * (waitSum j W - (j : ℝ))) :=
        ((hwsP j hj).sub_const _).const_mul σ
      have h1 : Measurable[⨆ k ∈ Set.Iio n,
          MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance]
          (fun W : ℕ → ℝ => lam * (σ * (waitSum j W - (j : ℝ))) -
            (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) :=
        (h2.const_mul lam).sub_const _
      have hfun : M j = fun W => Real.exp (lam * (σ * (waitSum j W - (j : ℝ))) -
          (j : ℝ) * lam ^ 2 / (2 * (1 - lam))) := funext (hMval j)
      rw [hfun]
      exact Real.measurable_exp.comp h1
    have hAS : MeasurableSet[⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance]
        {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b} :=
      measurableSet_forall_lt_aux (m := ⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance) M (Real.exp b) (n + 1)
        (fun j hj => hMP j (Nat.lt_succ_iff.1 hj))
    have hF : Measurable[⨆ k ∈ Set.Iio n,
        MeasurableSpace.comap (fun W : ℕ → ℝ => W k) inferInstance]
        ({W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
          (fun W => ENNReal.ofReal (M n W))) :=
      (ENNReal.measurable_ofReal.comp (hMP n le_rfl)).indicator hAS
    have hpt : ∀ W : ℕ → ℝ,
        {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
          (fun W => ENNReal.ofReal (M (n + 1) W)) W =
        {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
          (fun W => ENNReal.ofReal (M n W)) W *
          ENNReal.ofReal (Real.exp (lam * σ * (W n - 1) - lam ^ 2 / (2 * (1 - lam)))) := by
      intro W
      by_cases hW : W ∈ {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}
      · rw [Set.indicator_of_mem hW, Set.indicator_of_mem hW, hstep_eq,
          ENNReal.ofReal_mul (hMnonneg n W)]
      · rw [Set.indicator_of_notMem hW, Set.indicator_of_notMem hW, zero_mul]
    have hg : Measurable (fun x : ℝ =>
        ENNReal.ofReal (Real.exp (lam * σ * (x - 1) - lam ^ 2 / (2 * (1 - lam))))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
    calc ∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
          (fun W => ENNReal.ofReal (M (n + 1) W)) W ∂expSeqLaw 1
        = ∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
            (fun W => ENNReal.ofReal (M n W)) W *
            ENNReal.ofReal (Real.exp (lam * σ * (W n - 1) - lam ^ 2 / (2 * (1 - lam))))
          ∂expSeqLaw 1 := lintegral_congr hpt
      _ = (∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
            (fun W => ENNReal.ofReal (M n W)) W ∂expSeqLaw 1) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (lam * σ * (x - 1) - lam ^ 2 / (2 * (1 - lam))))
            ∂expMeasure 1 := lintegral_mul_coord_eq n hF hg
      _ ≤ ∫⁻ W, {W : ℕ → ℝ | ∀ j < n + 1, M j W < Real.exp b}.indicator
            (fun W => ENNReal.ofReal (M n W)) W ∂expSeqLaw 1 := mul_le_of_le_one_right' hint
  -- the maximal bound
  have hP1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hPi : ∀ i : ℕ, IsProbabilityMeasure ((fun _ : ℕ => expMeasure 1) i) := fun _ => hP1
  have : IsProbabilityMeasure (expSeqLaw 1) := by
    unfold expSeqLaw
    infer_instance
  have hfin := prob_exists_le_of_stepwise (expSeqLaw 1) M (fun j => hMm j) hM0 hstep_main N
  have hset : {W : ℕ → ℝ | ∃ j ≤ N,
      b ≤ lam * (σ * (waitSum j W - (j : ℝ))) - (j : ℝ) * lam ^ 2 / (2 * (1 - lam))} =
      {ω | ∃ j ≤ N, Real.exp b ≤ M j ω} := by
    ext W
    simp only [Set.mem_ofPred_eq, hMval, Real.exp_le_exp]
  rw [Measure.real, hset]
  have hμ : (expSeqLaw 1) {ω | ∃ j ≤ N, Real.exp b ≤ M j ω} ≤
      ENNReal.ofReal (Real.exp (-b)) := by
    have h0 : ENNReal.ofReal (Real.exp b) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact Real.exp_pos b
    have htop : ENNReal.ofReal (Real.exp b) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc (expSeqLaw 1) {ω | ∃ j ≤ N, Real.exp b ≤ M j ω}
        = (ENNReal.ofReal (Real.exp b))⁻¹ *
            (ENNReal.ofReal (Real.exp b) * (expSeqLaw 1) {ω | ∃ j ≤ N, Real.exp b ≤ M j ω}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp b))⁻¹ * 1 := mul_le_mul_of_nonneg_left hfin zero_le
      _ = ENNReal.ofReal (Real.exp (-b)) := by
          rw [mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos b), ← Real.exp_neg]
  calc ((expSeqLaw 1) {ω | ∃ j ≤ N, Real.exp b ≤ M j ω}).toReal
      ≤ (ENNReal.ofReal (Real.exp (-b))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    _ = Real.exp (-b) := ENNReal.toReal_ofReal (Real.exp_pos _).le

end ProbabilityTheory
