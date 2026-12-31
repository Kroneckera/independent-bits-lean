/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Percolation.Tools.Analysis.LogSum
public import Percolation.Tools.Probability.FiniteLaw

/-!
# Relative entropy on a finite type

Mathlib-only tool. Outline: `GUIDE.md` §1.9 and §11.6.

Finite measures on a finite type are given by their weights `a b : α → ℝ`.

* `relEntropy a b = ∑ₓ b x klFun (a x / b x)` is the relative entropy. For the weights of two finite
  measures `μ ≪ ν` it is Mathlib's Kullback–Leibler divergence (`toReal_klDiv_eq_relEntropy`). For
  `a ≪ b` it is `∑ₓ a x log (a x / b x) + ∑ b - ∑ a` (`relEntropy_eq_sum_mul_log`).
* `relEntropy_map_le`, `relEntropy_partialMap_le`: **data processing** under a map and under a
  partial map; `mul_relEntropy_le`: common factors of the two weights.
* `sum_mul_log_sub_eq_relEntropy`: the log-sum inequality (`Real.mul_log_sum_div_le`) as an
  identity, `∑ a log (a / b) - A log (A / B) = D(a ‖ (A / B) b)`.
* `sum_mul_le_log_sum_exp_add_relEntropy`: **transport** (Donsker–Varadhan),
  `E_a W ≤ (log E_b e^{z W} + D(a ‖ b)) / z`. Hence a set `A` with `b(A) ≤ e^{-c}` has
  `a(A) ≤ (D(a ‖ b) + log 2) / c` (`lawProb_le_of_le_exp_neg`).
* `eventInfo P A S = E[1_A log (1 / P(A | S))]`: the information of an event given a variable. It
  lies between `0` and `P(A) log (P(Ω) / P(A))` (`eventInfo_nonneg`, `eventInfo_le`). **Chain rule**
  (`eventInfo_sub_sum_eventInfo`): for a mixture `P = ∑ₜ Qₜ`, `I_P - ∑ₜ I_{Qₜ}` is a sum of relative
  entropies of the mixing weights given `A` and `S` against those given `S`, hence nonnegative
  (`sum_eventInfo_le`).
-/

@[expose] public section

open Finset Real InformationTheory

namespace Percolation

variable {α β τ Ω σ : Type*} [Fintype α] [Fintype β]

/-! ### Relative entropy -/

/-- The relative entropy `D(a ‖ b) = ∑ₓ b x klFun (a x / b x)` of the finite measure with weights
`a` with respect to the one with weights `b`. -/
noncomputable def relEntropy (a b : α → ℝ) : ℝ :=
  ∑ x, b x * klFun (a x / b x)

/-- Unfolding of `relEntropy`. -/
theorem relEntropy_def (a b : α → ℝ) : relEntropy a b = ∑ x, b x * klFun (a x / b x) :=
  rfl

open MeasureTheory in
/-- **The relative entropy is Mathlib's Kullback–Leibler divergence**: for finite measures `μ ≪ ν`
on a finite type, `klDiv μ ν` is the relative entropy of their weights. -/
theorem toReal_klDiv_eq_relEntropy [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν) :
    (klDiv μ ν).toReal = relEntropy (fun x => μ.real {x}) fun x => ν.real {x} := by
  rw [toReal_klDiv_eq_integral_klFun h, integral_fintype .of_finite]
  refine sum_congr rfl fun x _ => ?_
  -- the density at `x` is the ratio of the weights, if the weight of `ν` does not vanish
  have hx : μ {x} = μ.rnDeriv ν x * ν {x} := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
    rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  rcases eq_or_ne (ν.real {x}) 0 with h0 | h0
  · simp [h0]
  · have hx' : μ.real {x} = (μ.rnDeriv ν x).toReal * ν.real {x} := by
      rw [measureReal_def, hx, ENNReal.toReal_mul, ← measureReal_def]
    simp only [smul_eq_mul, hx', mul_div_cancel_right₀ _ h0]

/-- The relative entropy of finite measures is nonnegative. -/
theorem relEntropy_nonneg {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    0 ≤ relEntropy a b :=
  sum_nonneg fun x _ => mul_nonneg (hb x) (klFun_nonneg (div_nonneg (ha x) (hb x)))

/-- For `a ≪ b`, `D(a ‖ b) = ∑ₓ a x log (a x / b x) + ∑ b - ∑ a`. -/
theorem relEntropy_eq_sum_mul_log {a b : α → ℝ} (hab : ∀ x, b x = 0 → a x = 0) :
    relEntropy a b = ∑ x, a x * log (a x / b x) + ∑ x, b x - ∑ x, a x := by
  rw [relEntropy, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hb : b x = 0
  · simp [hb, hab x hb]
  · rw [klFun_apply]
    field_simp

/-- **Data processing** under a map `f`: the image measures have smaller relative entropy. -/
theorem relEntropy_map_le [DecidableEq β] {a b : α → ℝ} (f : α → β) (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, b x = 0 → a x = 0) :
    relEntropy (fun y => ∑ x with f x = y, a x) (fun y => ∑ x with f x = y, b x) ≤
      relEntropy a b := by
  have hab' : ∀ y, ∑ x with f x = y, b x = 0 → ∑ x with f x = y, a x = 0 := fun y h =>
    sum_eq_zero fun x hx => hab x ((sum_eq_zero_iff_of_nonneg fun x _ => hb x).1 h x hx)
  rw [relEntropy_eq_sum_mul_log hab, relEntropy_eq_sum_mul_log hab', sum_fiberwise,
    sum_fiberwise, ← sum_fiberwise univ f fun x => a x * log (a x / b x)]
  gcongr with y
  exact mul_log_sum_div_le _ (fun x _ => ha x) (fun x _ => hb x) fun x _ => hab x

/-- **Data processing** under a partial map `f`: the images on the values of `f` have smaller
relative entropy. -/
theorem relEntropy_partialMap_le [DecidableEq β] {a b : α → ℝ} (f : α → Option β)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, b x = 0 → a x = 0) :
    relEntropy (fun y => ∑ x, if f x = some y then a x else 0)
      (fun y => ∑ x, if f x = some y then b x else 0) ≤ relEntropy a b := by
  refine le_trans ?_ (relEntropy_map_le f ha hb hab)
  simp only [relEntropy_def, Fintype.sum_option, ← sum_filter]
  exact le_add_of_nonneg_left (mul_nonneg (sum_nonneg fun x _ => hb x)
    (klFun_nonneg (div_nonneg (sum_nonneg fun x _ => ha x) (sum_nonneg fun x _ => hb x))))

/-- Multiplying both weights by factors `c x ≥ c₀`, where the second weight does not vanish,
multiplies the relative entropy by at least `c₀`. -/
theorem mul_relEntropy_le {a b c : α → ℝ} {c₀ : ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hc : ∀ x, b x ≠ 0 → c₀ ≤ c x) :
    c₀ * relEntropy a b ≤ relEntropy (fun x => c x * a x) fun x => c x * b x := by
  have h0 : ∀ x, 0 ≤ b x * klFun (a x / b x) := fun x =>
    mul_nonneg (hb x) (klFun_nonneg (div_nonneg (ha x) (hb x)))
  rw [relEntropy_def, relEntropy_def, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases eq_or_ne (b x) 0 with hbx | hbx
  · simp [hbx]
  rcases eq_or_ne (c x) 0 with hcx | hcx
  · simpa [hcx] using mul_nonpos_of_nonpos_of_nonneg ((hc x hbx).trans_eq hcx) (h0 x)
  · rw [mul_div_mul_left _ _ hcx, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc x hbx) (h0 x)

/-- **The log-sum inequality as an identity**: for `a ≪ b` with total masses `A` and `B`,
`∑ₓ a x log (a x / b x) - A log (A / B) = D(a ‖ (A / B) b)`. -/
theorem sum_mul_log_sub_eq_relEntropy {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : ∀ x, b x = 0 → a x = 0) :
    ∑ x, a x * log (a x / b x) - (∑ x, a x) * log ((∑ x, a x) / ∑ x, b x) =
      relEntropy a (fun x => (∑ y, a y) / (∑ y, b y) * b x) := by
  by_cases hA : ∑ x, a x = 0
  · have h0 : ∀ x, a x = 0 := fun x =>
      (sum_eq_zero_iff_of_nonneg fun x _ => ha x).1 hA x (mem_univ x)
    simp [relEntropy, h0]
  have hB : ∑ x, b x ≠ 0 := fun h => hA <| sum_eq_zero fun x hx =>
    hab x ((sum_eq_zero_iff_of_nonneg fun x _ => hb x).1 h x hx)
  have hr : (∑ x, a x) / ∑ x, b x ≠ 0 := div_ne_zero hA hB
  rw [relEntropy_eq_sum_mul_log fun x h => hab x ((mul_eq_zero.1 h).resolve_left hr), ← mul_sum,
    div_mul_cancel₀ _ hB, add_sub_cancel_right, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : a x = 0
  · simp [hx]
  · rw [div_mul_eq_div_div_swap, log_div (div_ne_zero hx fun h => hx (hab x h)) hr, mul_sub]

/-- **Transport inequality** (Donsker–Varadhan): for probability vectors `a ≪ b`, a function `W`
and `z > 0`, `E_a W ≤ (log E_b e^{z W} + D(a ‖ b)) / z`. -/
theorem sum_mul_le_log_sum_exp_add_relEntropy {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, 0 ≤ b x) (hab : ∀ x, b x = 0 → a x = 0) (ha1 : ∑ x, a x = 1)
    (hb1 : ∑ x, b x = 1) (W : α → ℝ) {z : ℝ} (hz : 0 < z) :
    ∑ x, a x * W x ≤ (log (∑ x, b x * exp (z * W x)) + relEntropy a b) / z := by
  -- the log-sum inequality for `a` against the tilted weights `b e^{z W}`
  have h := mul_log_sum_div_le univ (b := fun x => b x * exp (z * W x)) (fun x _ => ha x)
    (fun x _ => mul_nonneg (hb x) (exp_pos _).le)
    fun x _ h => hab x ((mul_eq_zero.1 h).resolve_right (exp_ne_zero _))
  have hterm : ∀ x, a x * log (a x / (b x * exp (z * W x))) =
      a x * log (a x / b x) - z * (a x * W x) := fun x => by
    by_cases hx : a x = 0
    · simp [hx]
    · rw [← div_div, log_div (div_ne_zero hx fun h => hx (hab x h)) (exp_ne_zero _), log_exp]
      ring
  simp only [hterm, sum_sub_distrib, ← mul_sum, ha1, one_mul, one_div, log_inv] at h
  rw [le_div_iff₀ hz, relEntropy_eq_sum_mul_log hab, ha1, hb1]
  linarith

/-! ### Rare sets -/

/-- **Rare sets under a change of measure.** For probability vectors `a ≪ b` and a set `A` with
`b(A) ≤ e^{-c}`, `c > 0`: `a(A) ≤ (D(a ‖ b) + log 2) / c`. -/
theorem lawProb_le_of_le_exp_neg {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hab : ∀ x, b x = 0 → a x = 0) (ha1 : ∑ x, a x = 1) (hb1 : ∑ x, b x = 1) (A : Set α)
    {c : ℝ} (hc : 0 < c) (hA : lawProb b A ≤ exp (-c)) :
    lawProb a A ≤ (relEntropy a b + log 2) / c := by
  classical
  -- transport for the indicator of `A`: `E_b e^{c 1_A} ≤ 1 + e^c b(A) ≤ 2`
  have h := sum_mul_le_log_sum_exp_add_relEntropy ha hb hab ha1 hb1 (A.indicator 1) hc
  have hexp : ∑ x, b x * exp (c * A.indicator 1 x) ≤ 2 :=
    calc ∑ x, b x * exp (c * A.indicator 1 x) ≤ ∑ x, (b x + exp c * A.indicator b x) :=
          sum_le_sum fun x _ => by
            by_cases hx : x ∈ A
            · simpa [hx, mul_comm (b x)] using hb x
            · simp [hx]
      _ = 1 + exp c * lawProb b A := by rw [sum_add_distrib, hb1, ← mul_sum, lawProb_def]
      _ ≤ 1 + exp c * exp (-c) := by gcongr
      _ = 2 := by rw [← exp_add, add_neg_cancel, exp_zero]; norm_num
  have hpos : 0 < ∑ x, b x * exp (c * A.indicator 1 x) :=
    lt_of_lt_of_le (hb1.symm ▸ one_pos) <| sum_le_sum fun x _ =>
      le_mul_of_one_le_right (hb x) <| one_le_exp <|
        mul_nonneg hc.le (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  rw [← lawProb_eq_sum_mul] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hc.le)
  linarith [log_le_log hpos hexp]

/-! ### The information of an event given a variable -/

section EventInfo

variable [Fintype Ω]

/-- The information `E[1_A log (1 / P(A | S))]` of the event `A` given the variable `S`, under the
weights `P`: `∑_{ω ∈ A} P ω log (P(S = S ω) / P(A, S = S ω))`. -/
noncomputable def eventInfo (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) : ℝ :=
  ∑ ω, A.indicator P ω * log (lawProb P (S ⁻¹' {S ω}) / lawProb P (A ∩ S ⁻¹' {S ω}))

/-- Unfolding of `eventInfo`. -/
theorem eventInfo_def (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) :
    eventInfo P A S =
      ∑ ω, A.indicator P ω * log (lawProb P (S ⁻¹' {S ω}) / lawProb P (A ∩ S ⁻¹' {S ω})) :=
  rfl

/-- A sum over `A` of a function of `S`, regrouped by the values of `S`. -/
private theorem sum_indicator_mul_comp (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) {T : Finset σ}
    (hS : ∀ ω, S ω ∈ T) (g : σ → ℝ) :
    ∑ ω, A.indicator P ω * g (S ω) = ∑ s ∈ T, lawProb P (A ∩ S ⁻¹' {s}) * g s := by
  simp only [lawProb_def, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single_of_mem (S ω) (hS ω) fun s _ hs => ?_]
  · by_cases h : ω ∈ A <;> simp [h]
  · have hω : ω ∉ A ∩ S ⁻¹' {s} := fun h => hs h.2.symm
    rw [Set.indicator_of_notMem hω, zero_mul]

/-- The masses of the parts of `A` over the values of `S` add up to the mass of `A`. -/
private theorem sum_lawProb_inter (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) {T : Finset σ}
    (hS : ∀ ω, S ω ∈ T) : ∑ s ∈ T, lawProb P (A ∩ S ⁻¹' {s}) = lawProb P A := by
  simpa [lawProb_def] using (sum_indicator_mul_comp P A S hS fun _ => 1).symm

/-- The information of `A`, regrouped by the values of `S`, with the quotient inverted. -/
private theorem eventInfo_eq_neg_sum (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) {T : Finset σ}
    (hS : ∀ ω, S ω ∈ T) :
    eventInfo P A S = -∑ s ∈ T, lawProb P (A ∩ S ⁻¹' {s}) *
      log (lawProb P (A ∩ S ⁻¹' {s}) / lawProb P (S ⁻¹' {s})) := by
  rw [eventInfo, sum_indicator_mul_comp P A S hS fun s =>
    log (lawProb P (S ⁻¹' {s}) / lawProb P (A ∩ S ⁻¹' {s})), ← sum_neg_distrib]
  exact sum_congr rfl fun s _ => by rw [← inv_div, log_inv, mul_neg]

/-- A part of a set of mass zero has mass zero. -/
private theorem lawProb_inter_eq_zero {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A B : Set Ω}
    (h : lawProb P B = 0) : lawProb P (A ∩ B) = 0 :=
  le_antisymm (h ▸ lawProb_mono hP Set.inter_subset_right) (lawProb_nonneg hP _)

/-- The information of an event is nonnegative. -/
theorem eventInfo_nonneg {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (A : Set Ω) (S : Ω → σ) :
    0 ≤ eventInfo P A S := by
  classical
  rw [eventInfo_eq_neg_sum P A S fun ω => mem_image_of_mem S (mem_univ ω), neg_nonneg]
  exact sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (lawProb_nonneg hP _) <|
    log_nonpos (div_nonneg (lawProb_nonneg hP _) (lawProb_nonneg hP _)) <|
      div_le_one_of_le₀ (lawProb_mono hP Set.inter_subset_right) (lawProb_nonneg hP _)

/-- **The information of an event is at most its entropy**:
`I_P(A | S) ≤ P(A) log (P(Ω) / P(A))`. -/
theorem eventInfo_le {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (A : Set Ω) (S : Ω → σ) :
    eventInfo P A S ≤ lawProb P A * log (lawProb P Set.univ / lawProb P A) := by
  classical
  have hS : ∀ ω, S ω ∈ univ.image S := fun ω => mem_image_of_mem S (mem_univ ω)
  have h := mul_log_sum_div_le (univ.image S) (fun s _ => lawProb_nonneg hP (A ∩ S ⁻¹' {s}))
    (fun s _ => lawProb_nonneg hP (S ⁻¹' {s})) fun s _ => lawProb_inter_eq_zero hP
  have hB := sum_lawProb_inter P Set.univ S hS
  simp only [Set.univ_inter] at hB
  rw [sum_lawProb_inter P A S hS, hB] at h
  rw [eventInfo_eq_neg_sum P A S hS, ← inv_div, log_inv, mul_neg]
  exact neg_le_neg h

/-- Scaling the weights scales the information. -/
theorem eventInfo_const_mul {c : ℝ} (hc : 0 ≤ c) (P : Ω → ℝ) (A : Set Ω) (S : Ω → σ) :
    eventInfo (fun ω => c * P ω) A S = c * eventInfo P A S := by
  have hm : ∀ (X : Set Ω) ω, X.indicator (fun ω => c * P ω) ω = c * X.indicator P ω := fun X ω =>
    by by_cases h : ω ∈ X <;> simp [h]
  rcases hc.eq_or_lt with rfl | hc
  · simp [eventInfo]
  · simp only [eventInfo, lawProb_def, hm, ← mul_sum, mul_div_mul_left _ _ hc.ne', mul_assoc]

/-- An event of mass `0` carries no information. -/
theorem eventInfo_eq_zero {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {A : Set Ω} (hA : lawProb P A = 0)
    (S : Ω → σ) : eventInfo P A S = 0 :=
  le_antisymm ((eventInfo_le hP A S).trans_eq (by rw [hA, zero_mul])) (eventInfo_nonneg hP A S)

/-- **Chain rule for the information of an event.** For a mixture `P = ∑ₜ Qₜ` of nonnegative
weights, `I_P(A | S) - ∑ₜ I_{Qₜ}(A | S)` is the sum over the values `s` of `S` of the relative
entropy of the mixing weights `t ↦ Qₜ(A, S = s)` against `t ↦ r_s Qₜ(S = s)`, where
`r_s = P(A, S = s) / P(S = s)`. -/
theorem eventInfo_sub_sum_eventInfo [Fintype τ] [Fintype σ] (Q : τ → Ω → ℝ)
    (hQ : ∀ t ω, 0 ≤ Q t ω) (A : Set Ω) (S : Ω → σ) :
    eventInfo (fun ω => ∑ t, Q t ω) A S - ∑ t, eventInfo (Q t) A S =
      ∑ s, relEntropy (fun t => lawProb (Q t) (A ∩ S ⁻¹' {s}))
        (fun t => lawProb (fun ω => ∑ t', Q t' ω) (A ∩ S ⁻¹' {s}) /
          lawProb (fun ω => ∑ t', Q t' ω) (S ⁻¹' {s}) * lawProb (Q t) (S ⁻¹' {s})) := by
  have hS : ∀ ω, S ω ∈ (univ : Finset σ) := fun ω => mem_univ _
  have hsum : ∀ X : Set Ω, lawProb (fun ω => ∑ t, Q t ω) X = ∑ t, lawProb (Q t) X := fun X => by
    simp only [lawProb_def]
    rw [sum_comm]
    exact sum_congr rfl fun ω _ => by by_cases h : ω ∈ X <;> simp [h]
  simp only [eventInfo_eq_neg_sum _ A S hS, hsum]
  rw [sum_neg_distrib, sum_comm, sub_neg_eq_add, neg_add_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => sum_mul_log_sub_eq_relEntropy (fun t => lawProb_nonneg (hQ t) _)
    (fun t => lawProb_nonneg (hQ t) _) fun t => lawProb_inter_eq_zero (hQ t)

/-- **Mixing loses information**: `∑ₜ I_{Qₜ}(A | S) ≤ I_{∑ₜ Qₜ}(A | S)`. -/
theorem sum_eventInfo_le [Fintype τ] [Finite σ] (Q : τ → Ω → ℝ) (hQ : ∀ t ω, 0 ≤ Q t ω)
    (A : Set Ω) (S : Ω → σ) :
    ∑ t, eventInfo (Q t) A S ≤ eventInfo (fun ω => ∑ t, Q t ω) A S := by
  have := Fintype.ofFinite σ
  have hsum : ∀ ω, 0 ≤ ∑ t, Q t ω := fun ω => sum_nonneg fun t _ => hQ t ω
  rw [← sub_nonneg, eventInfo_sub_sum_eventInfo Q hQ A S]
  exact sum_nonneg fun s _ => relEntropy_nonneg (fun t => lawProb_nonneg (hQ t) _) fun t =>
    mul_nonneg (div_nonneg (lawProb_nonneg hsum _) (lawProb_nonneg hsum _))
      (lawProb_nonneg (hQ t) _)

end EventInfo

end Percolation
