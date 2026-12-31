/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Finner's inequality and the functional Loomis–Whitney inequality

Mathlib-only tool. Outline: `GUIDE.md` §15.

Let `f j`, for `j` in a finite set, be nonnegative functions on a finite product of σ-finite measure
spaces, such that `f j` depends only on the coordinates in a set `S j`. Finner's inequality bounds
the integral of `∏ j, f j ^ p j` by the product of the powers `(∫ f j) ^ p j`, provided that for
every coordinate `i` the exponents `p j` with `i ∈ S j` add up to one. It contains Hölder's
inequality (one coordinate) and the functional form of the Loomis–Whitney inequality (`S j` is the
complement of `j` among `K` coordinates, and `p j = 1 / (K - 1)`).

* `lmarginal_prod_rpow_le`: the inequality after integration over some of the coordinates, by
  induction over these coordinates with Hölder's inequality in each step.
* `lintegral_prod_restrict_rpow_le`: Finner's inequality.
* `sum_prod_restrict_rpow_le`: its form for finite sums.
* `sum_prod_pow_le_prod_sum_pow`: the functional Loomis–Whitney inequality for finite sums, in terms
  of integer powers.

Reference: H. Finner, *A generalization of Hölder's inequality and some probability inequalities*,
Ann. Probab. 20 (1992), 1893–1901.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace BernoulliCube

section Measure

variable {ι J : Type*} [DecidableEq ι] [Fintype J] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **Finner's inequality**, with the coordinates of a finite set `T` integrated out. Each `f j`
depends only on the coordinates in `S j`, and the exponents `p j` of the functions that depend on a
coordinate `i ∈ T` add up to one. -/
theorem lmarginal_prod_rpow_le (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {S : J → Finset ι} {f : J → (∀ i, X i) → ℝ≥0∞} (hf : ∀ j, Measurable (f j))
    (hfS : ∀ j, DependsOn (f j) (S j)) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {T : Finset ι}
    (hpS : ∀ i ∈ T, ∑ j with i ∈ S j, p j = 1) (x : ∀ i, X i) :
    (∫⋯∫⁻_T, (fun x => ∏ j, f j x ^ p j) ∂μ) x ≤
      ∏ j, (∫⋯∫⁻_(T ∩ S j), f j ∂μ) x ^ p j := by
  induction T using Finset.induction_on generalizing x with
  | empty => simp
  | insert i T hi ih =>
    have hmem : ∀ j, i ∈ S j → (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x =
        ∫⁻ y, (∫⋯∫⁻_(T ∩ S j), f j ∂μ) (Function.update x i y) ∂μ i := fun j hj => by
      rw [insert_inter_of_mem hj, lmarginal_insert _ (hf j) fun h => hi (mem_inter.1 h).1]
    have hnotMem : ∀ j, i ∉ S j → ∀ y, (∫⋯∫⁻_(T ∩ S j), f j ∂μ) (Function.update x i y) =
        (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x := fun j hj y => by
      rw [insert_inter_of_notMem hj,
        lmarginal_update_of_notMem (hf j) fun h => hi (mem_inter.1 h).1]
      exact congrArg (fun g => (∫⋯∫⁻_(T ∩ S j), g ∂μ) x) <| funext fun z =>
        hfS j fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hj) _ _
    have hupdate : ∀ j, Measurable fun y => (∫⋯∫⁻_(T ∩ S j), f j ∂μ) (Function.update x i y) :=
      fun j => ((hf j).lmarginal μ).comp (measurable_update x)
    calc (∫⋯∫⁻_(insert i T), (fun x => ∏ j, f j x ^ p j) ∂μ) x
        = ∫⁻ y, (∫⋯∫⁻_T, (fun x => ∏ j, f j x ^ p j) ∂μ) (Function.update x i y) ∂μ i :=
          lmarginal_insert _ (univ.measurable_fun_prod fun j _ => (hf j).pow_const _) hi x
      _ ≤ ∫⁻ y, ∏ j, (∫⋯∫⁻_(T ∩ S j), f j ∂μ) (Function.update x i y) ^ p j ∂μ i :=
          lintegral_mono fun y => ih (fun k hk => hpS k (mem_insert_of_mem hk)) _
      _ = (∫⁻ y, ∏ j with i ∈ S j, (∫⋯∫⁻_(T ∩ S j), f j ∂μ) (Function.update x i y) ^ p j ∂μ i) *
            ∏ j with i ∉ S j, (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x ^ p j := by
          rw [← lintegral_mul_const _ (Finset.measurable_fun_prod _ fun j _ =>
            (hupdate j).pow_const _)]
          refine lintegral_congr fun y => ?_
          rw [← prod_filter_mul_prod_filter_not univ fun j => i ∈ S j]
          congr 1
          exact prod_congr rfl fun j hj => by rw [hnotMem j (mem_filter.1 hj).2]
      _ ≤ (∏ j with i ∈ S j, (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x ^ p j) *
            ∏ j with i ∉ S j, (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x ^ p j := by
          gcongr
          refine (ENNReal.lintegral_prod_norm_pow_le _ (fun j _ => (hupdate j).aemeasurable)
            (hpS i (mem_insert_self i T)) fun j _ => hp j).trans_eq ?_
          exact prod_congr rfl fun j hj => by rw [hmem j (mem_filter.1 hj).2]
      _ = ∏ j, (∫⋯∫⁻_(insert i T ∩ S j), f j ∂μ) x ^ p j :=
          prod_filter_mul_prod_filter_not univ _ _

/-- **Finner's inequality** for a finite product of σ-finite measure spaces: if `f j` is a function
of the coordinates in `S j`, and the exponents `p j` of the functions that depend on any given
coordinate add up to one, then the integral of `∏ j, f j ^ p j` is at most the product of the powers
`(∫ f j) ^ p j`. Hölder's inequality is the case of one coordinate. -/
theorem lintegral_prod_restrict_rpow_le [Fintype ι] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] {S : J → Finset ι} {f : ∀ j, (∀ i : S j, X i) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hpS : ∀ i, ∑ j with i ∈ S j, p j = 1) :
    ∫⁻ x, ∏ j, f j ((S j).restrict x) ^ p j ∂Measure.pi μ ≤
      ∏ j, (∫⁻ y, f j y ∂Measure.pi fun i : S j => μ i) ^ p j := by
  rcases isEmpty_or_nonempty (∀ i, X i) with h | ⟨⟨x⟩⟩
  · simp
  rw [lintegral_eq_lmarginal_univ x]
  have hfS : ∀ j, DependsOn (fun x => f j ((S j).restrict x)) (S j) := fun j y z hyz =>
    congrArg (f j) (funext fun i => hyz i i.property)
  refine (lmarginal_prod_rpow_le μ (fun j => (hf j).comp (S j).measurable_restrict) hfS hp
    (fun i _ => hpS i) x).trans_eq (prod_congr rfl fun j _ => ?_)
  rw [univ_inter]
  exact congrArg (· ^ p j) <| lintegral_congr fun y =>
    congrArg (f j) (Function.restrict_updateFinset x y)

end Measure

/-- **Finner's inequality** for finite sums. -/
theorem sum_prod_restrict_rpow_le {ι J : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]
    {X : ι → Type*} [∀ i, Fintype (X i)] {S : J → Finset ι} (f : ∀ j, (∀ i : S j, X i) → ℝ≥0∞)
    {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hpS : ∀ i, ∑ j with i ∈ S j, p j = 1) :
    ∑ x : ∀ i, X i, ∏ j, f j ((S j).restrict x) ^ p j ≤ ∏ j, (∑ y, f j y) ^ p j := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ => ⊤
  have h := lintegral_prod_restrict_rpow_le (fun i => (Measure.count : Measure (X i)))
    (f := f) (fun j => measurable_of_finite _) hp hpS
  simpa only [lintegral_fintype, Measure.pi_singleton, Measure.count_singleton, prod_const_one,
    mul_one] using h

/-- The **functional Loomis–Whitney inequality** for finite sums: if `f j` is a nonnegative
function of all coordinates except the `j`-th, then
`(∑ x, ∏ j, f j x) ^ (K - 1) ≤ ∏ j, ∑ y, f j y ^ (K - 1)`, where `K` is the number of
coordinates. -/
theorem sum_prod_pow_le_prod_sum_pow {J : Type*} [Fintype J] [DecidableEq J] {X : J → Type*}
    [∀ j, Fintype (X j)] {f : ∀ j, (∀ i : {i // i ≠ j}, X i) → ℝ} (hf : ∀ j y, 0 ≤ f j y) :
    (∑ x : ∀ j, X j, ∏ j, f j fun i => x i.val) ^ (Fintype.card J - 1) ≤
      ∏ j, ∑ y, f j y ^ (Fintype.card J - 1) := by
  obtain hn | hn := (Fintype.card J - 1).eq_zero_or_pos
  · simp only [hn, pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.cast_prod, Nat.one_le_cast]
    refine Finset.prod_pos fun j _ => Fintype.card_pos_iff.2 ⟨fun i => absurd ?_ i.property⟩
    exact Fintype.card_le_one_iff.1 (Nat.sub_eq_zero_iff_le.1 hn) _ _
  set n := Fintype.card J - 1 with hn'
  let e : ∀ j, (∀ i : {i // i ≠ j}, X i) ≃ ∀ i : ({j}ᶜ : Finset J), X i := fun j =>
    { toFun := fun y i => y ⟨i, fun h => mem_compl.1 i.property (mem_singleton.2 h)⟩
      invFun := fun y i => y ⟨i, by simpa using i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := sum_prod_restrict_rpow_le (S := fun j : J => {j}ᶜ) (p := fun _ => (n : ℝ)⁻¹)
    (fun j y => ENNReal.ofReal (f j ((e j).symm y)) ^ n) (fun _ => by positivity) fun i => by
      simp only [mem_compl, mem_singleton, sum_const, filter_ne, nsmul_eq_mul]
      rw [card_erase_of_mem (mem_univ i), card_univ, ← hn', mul_inv_cancel₀ (by positivity)]
  have hsum : ∀ j, ∑ y, ENNReal.ofReal (f j ((e j).symm y)) ^ n =
      ENNReal.ofReal (∑ y, f j y ^ n) := fun j => by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => pow_nonneg (hf j y) n,
      ← (e j).symm.sum_comp fun y => ENNReal.ofReal (f j y ^ n)]
    exact sum_congr rfl fun y _ => (ENNReal.ofReal_pow (hf j _) n).symm
  simp only [ENNReal.pow_rpow_inv_natCast hn.ne', hsum] at h
  rw [ENNReal.prod_rpow_of_nonneg (by positivity), ENNReal.le_rpow_inv_iff (by positivity),
    ENNReal.rpow_natCast, ← ENNReal.ofReal_prod_of_nonneg fun j _ =>
      sum_nonneg fun y _ => pow_nonneg (hf j y) n] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (prod_nonneg fun j _ =>
      sum_nonneg fun y _ => pow_nonneg (hf j y) n), ENNReal.ofReal_pow (sum_nonneg fun x _ =>
      prod_nonneg fun j _ => hf j _), ENNReal.ofReal_sum_of_nonneg fun x _ =>
      prod_nonneg fun j _ => hf j _]
  simp only [ENNReal.ofReal_prod_of_nonneg fun j _ => hf j _]
  exact h

end BernoulliCube
