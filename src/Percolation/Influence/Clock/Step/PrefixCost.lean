/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Tools.Analysis.ExpBounds
public import Percolation.Tools.Probability.DonskerVaradhan
public import Percolation.Tools.Probability.WaitScore
public import Percolation.Influence.Clock.Scan.PrefixTransfer
public import Percolation.Influence.Clock.Scan.PrefixExhaust
public import Percolation.Influence.Clock.Node

/-!
# Cost of thinning a successful prefix

The success probability conditional on the waits is a fractional test, not an event on
wait sequences. The entropy conjugate bounds its signed mean score. See `GUIDE.md` §11.6.
-/

@[expose] public section

section

open Finset MeasureTheory Real
open scoped ENNReal

namespace ProbabilityTheory

/-- A test with values in `[0,1]` and mass `p` can shift a sub-Gaussian mean by at most
`sqrt (2 * -log p)`. The estimate is stated without normalizing the test. -/
theorem subgaussian_test_mean_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g X : α → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hg : Integrable g μ) (h01 : ∀ᵐ x ∂μ, g x ∈ Set.Icc 0 1) (hm : ∫ x, g x ∂μ = p)
    (hi : Integrable (fun x => g x * X x) μ)
    (he : ∀ z : ℝ, 0 ≤ z → Integrable (fun x => exp (z * X x)) μ ∧
      ∫ x, exp (z * X x) ∂μ ≤ exp (z ^ 2 / 2)) :
    ∫ x, g x * X x ∂μ ≤ p * √(2 * -log p) := by
  have hh := neg_nonneg.mpr (log_nonpos hp.le hp1)
  rw [mul_comm p, ← div_le_iff₀ hp]
  have key : ∀ z : ℝ, 0 < z → (∫ x, g x * X x ∂μ) / p ≤ 1 / 2 * z + -log p / z := by
    intro z hz
    obtain ⟨hI, hE⟩ := he z hz.le
    let C := z ^ 2 / 2 - log p - 1
    let A := p / exp (z ^ 2 / 2)
    have h : (∫ x, z * (g x * X x) ∂μ) ≤
        ∫ x, C * g x + A * exp (z * X x) ∂μ := by
      refine integral_mono_ae (hi.const_mul z) ((hg.const_mul C).add (hI.const_mul A)) ?_
      filter_upwards [h01] with x hx
      have hy := mul_le_mul_log_sub_add_exp hx.1 (b := log p - z ^ 2 / 2 + z * X x)
      rw [exp_add, exp_sub, exp_log hp] at hy
      have hlog := mul_nonpos_of_nonneg_of_nonpos hx.1 (log_nonpos hx.1 hx.2)
      dsimp only [C, A]
      linarith only [hy, hlog]
    rw [integral_const_mul, integral_add (hg.const_mul C) (hI.const_mul A),
      integral_const_mul, integral_const_mul, hm] at h
    have ha := (mul_le_mul_of_nonneg_left hE (show 0 ≤ A by unfold A; positivity)).trans_eq
      (div_mul_cancel₀ p (exp_pos _).ne')
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ hz
    refine (h.trans (add_le_add le_rfl ha)).trans_eq ?_
    unfold C
    field_simp
    ring
  refine (le_two_mul_sqrt_of_forall_pos (by norm_num) hh key).trans_eq ?_
  rw [show 2 * -log p = 2 ^ 2 * (1 / 2 * -log p) by ring,
    sqrt_mul (sq_nonneg _), sqrt_sq zero_le_two]

/-- Signed linearization of the prefix cost. Evaluating the logarithmic bound at the
mean arrival time isolates its quadratic remainder without discarding negative scores. -/
theorem one_sub_prefixLikelihood_le {u : ℝ} {k : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4)
    (hk : 1 ≤ k) (W : ℕ → ℝ) :
    1 - prefixLikelihood u (waitSum k W) k ≤
      u * √k * waitScore k W + (1 / 2 + u) * (u * √k) ^ 2 := by
  have h1 : 0 < 1 - u := by linarith only [hu']
  have h := neg_log_prefixLikelihood_le (B := k) hu hu' hk le_rfl le_rfl
  simp only [sub_self, zero_div, max_self, mul_zero, zero_add] at h
  have hs : 0 < √k := sqrt_pos.mpr (by exact_mod_cast hk)
  have hl (x : ℝ) : log (prefixLikelihood u x k) = u * x + log ((1 - u) ^ k) := by
    rw [prefixLikelihood, log_mul (exp_pos _).ne' (pow_pos h1 _).ne', log_exp]
  have hb := log_le_sub_one_of_pos (show 0 < prefixLikelihood u (waitSum k W) k from
    mul_pos (exp_pos _) (pow_pos h1 _))
  rw [hl] at hb h
  rw [waitScore_apply, mul_assoc, mul_div_cancel₀ _ hs.ne']
  linarith only [hb, h]

private theorem integrable_test_waitScore {g : (ℕ → ℝ) → ℝ} (hg : Measurable g)
    (h01 : ∀ᵐ W ∂expSeqLaw 1, g W ∈ Set.Icc 0 1) (k : ℕ) :
    Integrable (fun W => g W * waitScore k W) (expSeqLaw 1) := by
  have hs : Integrable (waitScore k) (expSeqLaw 1) := by
    have h := (integrable_finsetSum (range k) fun i _ => expWait_one_sub_integrable i).div_const
      (√k)
    change Integrable (fun W => ((k : ℝ) - ∑ i ∈ range k, W i) / √k) (expSeqLaw 1)
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] using h
  refine hs.mono (hg.mul (measurable_waitScore k)).aestronglyMeasurable ?_
  filter_upwards [h01] with W hW
  rw [norm_mul, Real.norm_of_nonneg hW.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hW.2

/-- If the tilted success mass is bounded by `q`, its deficit from the original mass `p`
is bounded by the signed score estimate. This also covers null success events. -/
theorem prefixLikelihood_deficit_le {u p q : ℝ} {k : ℕ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4)
    (hk : 1 ≤ k) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) {g : (ℕ → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (hg1 : ∀ᵐ W ∂expSeqLaw 1, g W ≤ 1)
    (hm : ∫⁻ W, g W ∂expSeqLaw 1 = ENNReal.ofReal p)
    (ht : ∫⁻ W, ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) * g W ∂expSeqLaw 1 ≤
      ENNReal.ofReal q) :
    p - q ≤ p * (u * √k * √(2 * -log p) + (1 / 2 + u) * (u * √k) ^ 2) := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_mul]; exact sub_nonpos.mpr hq
  let f := fun W => (g W).toReal
  let t := fun W => ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) * g W
  have h01 : ∀ᵐ W ∂expSeqLaw 1, f W ∈ Set.Icc 0 1 := by
    filter_upwards [hg1] with W hW
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hW)⟩
  have hf : Integrable f (expSeqLaw 1) :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable (by rw [hm]; finiteness)
  have hfp : ∫ W, f W ∂expSeqLaw 1 = p := by
    rw [show f = fun W => (g W).toReal from rfl,
      integral_toReal hg.aemeasurable (hg1.mono fun _ h => h.trans_lt ENNReal.one_lt_top),
      hm, ENNReal.toReal_ofReal hp.le]
  have ht' : (∫⁻ W, t W ∂expSeqLaw 1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
  have htm : Measurable t := by
    have hw := measurable_waitSum k
    unfold t prefixLikelihood
    fun_prop
  have hti := integrable_toReal_of_lintegral_ne_top htm.aemeasurable ht'
  have htq : ∫ W, (t W).toReal ∂expSeqLaw 1 ≤ q := by
    rw [integral_toReal htm.aemeasurable (ae_lt_top htm ht')]
    exact ENNReal.toReal_le_of_le_ofReal hq ht
  have hi := integrable_test_waitScore hg.ennreal_toReal h01 k
  have hs := subgaussian_test_mean_le hp hp1 hf h01 hfp hi fun z hz =>
    ⟨integrable_exp_mul_waitScore one_pos k hz, integral_exp_mul_waitScore_le hk hz⟩
  let c := u * √k
  let d := (1 / 2 + u) * c ^ 2
  have h : (∫ W, f W - (t W).toReal ∂expSeqLaw 1) ≤
      ∫ W, c * (f W * waitScore k W) + d * f W ∂expSeqLaw 1 := by
    refine integral_mono (hf.sub hti)
      ((hi.const_mul c).add (hf.const_mul d)) fun W => ?_
    have hpos : 0 ≤ prefixLikelihood u (waitSum k W) k :=
      mul_nonneg (exp_pos _).le (pow_nonneg (by linarith only [hu']) _)
    dsimp only [t, f, c, d]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos]
    linarith only [mul_le_mul_of_nonneg_right (one_sub_prefixLikelihood_le hu hu' hk W)
      (ENNReal.toReal_nonneg (a := g W))]
  rw [integral_sub hf hti, integral_add (hi.const_mul c) (hf.const_mul d),
    integral_const_mul, integral_const_mul, hfp] at h
  refine ((sub_le_sub_left htq p).trans h).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ c by unfold c; positivity)) le_rfl).trans_eq ?_)
  dsimp only [c, d]; ring

end ProbabilityTheory

end

open Finset ProbabilityTheory

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V)

/-- An incident-edge rule emits only atoms on nonempty edges, with marks in the input range. -/
theorem scanPrefix_incident_marks (chooseNext : Finset V → Finset E → Option E)
    (hi : ∀ S D e, chooseNext S D = some e → ∃ x ∈ G.members e, x ∈ S)
    (allAtoms : Bool) (N k : ℕ) (r : E → ℝ) (S : Finset V) (D : Finset E)
    (W M : ℕ → ℝ) {A : Set ℝ} (hM : ∀ i, M i ∈ A) :
    ∀ p ∈ (scanPrefix G eqv chooseNext allAtoms N k r S D W M).1,
      (G.members p.1).Nonempty ∧ p.2 ∈ A := by
  unfold scanPrefix
  induction k generalizing r S D W M with
  | zero => simp
  | succ k ih =>
    suffices ∀ s r D W, ∀ p ∈ (scanPrefixWithFuel G eqv chooseNext allAtoms N
        (k + 1) s r S D W M).1, (G.members p.1).Nonempty ∧ p.2 ∈ A from this N r D W
    intro s
    induction s with
    | zero => simp
    | succ s retry =>
      intro r D W
      rw [scanPrefixWithFuel_step]
      split
      · simp
      · rename_i e he
        split
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · obtain ⟨x, hx, _⟩ := hi S D e he
            exact ⟨⟨x, hx⟩, hM 0⟩
          · exact ih _ _ _ _ (fun i => M (i + 1)) (fun i => hM _) p hp
        · exact retry _ _ _

end Percolation.Influence.Clock

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Deficit of a promoted event relative to a successful prefix test. The two Poisson
integrals are the unconditioned probabilities before and after promotion. -/
theorem scanPrefix_deficit_le (G : Network V E) (eqv : Setoid V)
    (ch : Finset V → Finset E → Option E) (allAtoms : Bool) (N : ℕ) (S : Finset V) (D : Finset E)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {u : ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) (hk : 1 ≤ k)
    {F H : List (E × ℝ) → ℝ≥0∞} (hF : ∀ w, F w ≤ 1)
    (hFp : ∀ w z, w.Perm z → F w = F z) (hHp : ∀ w z, w.Perm z → H w = H z)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun x : Fin m → ℝ => F (List.ofFn fun i => (π i, x i)))
    (hHm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun x : Fin m → ℝ => H (List.ofFn fun i => (π i, x i)))
    {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : 0 ≤ q)
    (hP : poissonLIntegral r F = ENNReal.ofReal p) (hQ : poissonLIntegral r H = ENNReal.ofReal q)
    (hpt : ∀ (W M : ℕ → ℝ), (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let res := scanPrefix G eqv ch allAtoms N k r S D W M
      ∀ lo rem : List (E × ℝ), (∀ p ∈ rem, 0 < res.2.1 p.1) →
        F (res.1 ++ rem) ≤ H (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
          lo.map (fun p => (p.1, u * p.2)) ++ rem)) :
    p - q ≤ p * (u * Real.sqrt k * Real.sqrt (2 * -Real.log p) +
      (1 / 2 + u) * (u * Real.sqrt k) ^ 2) := by
  let g := fun W => ∫⁻ M,
    let res := scanPrefix G eqv ch allAtoms N k r S D W M
    poissonLIntegral res.2.1 (fun w => F (res.1 ++ w)) ∂unitSeqLaw
  have hgm : Measurable g := by
    refine Measurable.lintegral_prod_right' (ν := unitSeqLaw) (f := fun p =>
      let res := scanPrefix G eqv ch allAtoms N k r S D p.1 p.2
      poissonLIntegral res.2.1 (fun w => F (res.1 ++ w))) ?_
    refine measurable_scanPrefixWithFuel G eqv ch allAtoms N k N S D
      (measurable_const (a := r)) measurable_fst measurable_snd
      (fun _ w t => poissonLIntegral t (fun z => F (w ++ z))) ?_
    intro m π x t hx ht
    exact measurable_poissonLIntegral ht fun _ ρ =>
      measurable_marks_append hFm π ρ (hx.comp measurable_fst) measurable_snd
  have hu1 : u < 1 := by linarith only [hu']
  refine prefixLikelihood_deficit_le hu hu' hk hp.1 hp.2 hq hgm ?_ ?_ ?_
  · filter_upwards [ae_expSeqLaw_pos one_pos] with W hW
    refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun M => ?_).trans (by simp)
    let res := scanPrefix G eqv ch allAtoms N k r S D W M
    have hr' : ∀ e, 0 ≤ res.2.1 e := fun e =>
      (scanPrefix_r_rem_bounds G eqv ch allAtoms N k r S D W M hr (fun i => (hW i).le) e).1
    exact (poissonLIntegral_mono (fun w => hF (res.1 ++ w))).trans_eq (poissonLIntegral_one hr')
  · rw [← hP]
    simpa only [one_mul, g] using
      (scanPrefix_poisson_law G eqv ch allAtoms N k one_pos hr S D hFp hFm).symm
  · rw [← hQ, scanPrefix_hybrid_full_law G eqv ch allAtoms N k hu hu1 hr S D hHp hHm]
    have h := scanPrefix_monotone_transfer G eqv ch allAtoms N k hu hu1 hr S D
      (C := 1) ENNReal.one_ne_top (Ψ := fun _ => F) (Φ := fun _ => H) hgm
      (fun _ _ _ _ => rfl) fun W M hW hM lo rem _ hrem => by
        rw [one_mul]
        exact hpt W M hW hM lo rem (fun p hp => (hrem p hp).1)
    rwa [one_mul] at h

end Percolation.Influence.Clock

