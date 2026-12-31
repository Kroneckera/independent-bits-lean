/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Palm
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Scaling the intensity of a marked process

We extract a distinguished occurrence of one label and differentiate the expectation
of a bounded functional with respect to the common intensity scale.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

section SplitFirstEdge

variable {E : Type*} [Fintype E]

/-- The placement formula for a functional independent of both marks. -/
theorem split_poissonTerm_free (r : E → ℝ) (G : ∀ m : ℕ, (Fin m → E) → ℝ) (n : ℕ) :
    poissonTerm r (fun m π _ _ => G m π) n =
      Real.exp (-∑ f, r f) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * G n π := by
  simp only [poissonTerm, integral_const, probReal_univ, one_smul]

/-- A uniform bound gives a termwise majorant for the unmarked series. -/
theorem split_poissonTerm_bounds {r : E → ℝ} (hr : ∀ f, 0 ≤ r f)
    {G : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) (n : ℕ) :
    0 ≤ poissonTerm r (fun m π _ _ => G m π) n ∧
      poissonTerm r (fun m π _ _ => G m π) n ≤
        Real.exp (-∑ f, r f) * C * ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by
  rw [split_poissonTerm_free]
  have hw : ∀ π : Fin n → E, 0 ≤ ∏ k, r (π k) := fun π =>
    Finset.prod_nonneg fun k _ => hr (π k)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hdiv : 0 ≤ Real.exp (-∑ f, r f) / (n.factorial : ℝ) :=
    div_nonneg (Real.exp_pos _).le hfac.le
  refine ⟨mul_nonneg hdiv (Finset.sum_nonneg fun π _ => mul_nonneg (hw π) (hG n π).1), ?_⟩
  have hsum : ∑ π : Fin n → E, (∏ k, r (π k)) * G n π ≤ C * (∑ f, r f) ^ n := by
    rw [Fintype.sum_pow r n, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hG n π).2 (hw π)
  calc Real.exp (-∑ f, r f) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * G n π
      ≤ Real.exp (-∑ f, r f) / (n.factorial : ℝ) * (C * (∑ f, r f) ^ n) :=
        mul_le_mul_of_nonneg_left hsum hdiv
    _ = Real.exp (-∑ f, r f) * C * ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by ring

/-- The series for a bounded nonnegative placement functional converges. -/
theorem split_summable_poissonTerm {r : E → ℝ} (hr : ∀ f, 0 ≤ r f)
    {G : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) :
    Summable fun n => poissonTerm r (fun m π _ _ => G m π) n :=
  Summable.of_nonneg_of_le (fun n => (split_poissonTerm_bounds hr hG n).1)
    (fun n => (split_poissonTerm_bounds hr hG n).2)
    ((Real.summable_pow_div_factorial (∑ f, r f)).mul_left (Real.exp (-∑ f, r f) * C))

/-- Additivity for bounded nonnegative functionals of placements. -/
theorem split_markedPoissonExp_add {r : E → ℝ} (hr : ∀ f, 0 ≤ r f)
    {G H : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ}
    (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) (hH : ∀ m π, 0 ≤ H m π ∧ H m π ≤ C) :
    markedPoissonExp r (fun m π _ _ => G m π + H m π) =
      markedPoissonExp r (fun m π _ _ => G m π) + markedPoissonExp r (fun m π _ _ => H m π) := by
  unfold markedPoissonExp
  rw [← Summable.tsum_add (split_summable_poissonTerm hr hG)
    (split_summable_poissonTerm hr hH)]
  refine tsum_congr fun n => ?_
  simp only [split_poissonTerm_free, mul_add, Finset.sum_add_distrib]

private theorem split_sum_update [DecidableEq E] (r : E → ℝ) (e : E) (x : ℝ) :
    ∑ f, Function.update r e x f = ∑ f, r f - r e + x := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ e), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ r (Finset.mem_univ e)]
  ring

omit [Fintype E] in
private theorem split_prod_update [DecidableEq E] (r : E → ℝ) (e : E) (a : ℝ)
    {n : ℕ} (π : Fin n → E) :
    ∏ k, Function.update r e ((1 - a) * r e) (π k) =
      (∏ k, r (π k)) * (1 - a) ^ (∑ k : Fin n, if π k = e then 1 else 0 : ℕ) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : π k = e
  · rw [hk, Function.update_self, ite_eq_left rfl, pow_one]; ring
  · rw [Function.update_of_ne hk, ite_eq_right hk, pow_zero, mul_one]

private theorem split_integral_one_sub_pow (N : ℕ) :
    ∫ a in Set.Ioo (0 : ℝ) 1, (1 - a) ^ N = 1 / ((N : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ N) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero, integral_pow] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, h]
  simp

private theorem split_integrable_tilt (c : ℝ) (k : ℕ) :
    Integrable (fun a : ℝ => c * (1 - a) ^ k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ((continuous_const.mul ((continuous_const.sub continuous_id).pow k)).integrableOn_Icc).mono_set
    Set.Ioo_subset_Icc_self

private theorem split_poissonTerm_tilt [DecidableEq E] (r : E → ℝ) (e : E) (a : ℝ) (n : ℕ)
    (G : ∀ m : ℕ, (Fin m → E) → ℝ) :
    Real.exp (-(a * r e)) * poissonTerm (Function.update r e ((1 - a) * r e))
        (fun m π _ _ => G m π) n =
      ∑ π : Fin n → E,
        (Real.exp (-∑ f, r f) / (n.factorial : ℝ) * (∏ k, r (π k)) * G n π) *
          (1 - a) ^ (∑ k : Fin n, if π k = e then 1 else 0 : ℕ) := by
  have hexp : Real.exp (-(a * r e)) * Real.exp (-(∑ f, r f - r e + (1 - a) * r e)) =
      Real.exp (-∑ f, r f) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [split_poissonTerm_free, split_sum_update]
  simp only [split_prod_update, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  linear_combination
    ((∏ k, r (π k)) * (1 - a) ^ (∑ k : Fin n, if π k = e then 1 else 0 : ℕ) * G n π /
      (n.factorial : ℝ)) * hexp

private theorem split_integral_poissonTerm_tilt [DecidableEq E] (r : E → ℝ) (e : E) (n : ℕ)
    (G : ∀ m : ℕ, (Fin m → E) → ℝ) :
    ∫ a in Set.Ioo (0 : ℝ) 1, Real.exp (-(a * r e)) *
        poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n =
      poissonTerm r (fun m π _ _ => G m π /
        (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) n := by
  simp only [split_poissonTerm_tilt]
  rw [integral_finsetSum, split_poissonTerm_free, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [integral_const_mul, split_integral_one_sub_pow]; ring
  · intro π _; exact split_integrable_tilt _ _

private theorem split_tilt_bounds [DecidableEq E] {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (e : E)
    {G : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) (n : ℕ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.exp (-(a * r e)) * poissonTerm (Function.update r e ((1 - a) * r e))
        (fun m π _ _ => G m π) n ∧
      Real.exp (-(a * r e)) * poissonTerm (Function.update r e ((1 - a) * r e))
        (fun m π _ _ => G m π) n ≤
        Real.exp (-∑ f, r f) * C * ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by
  rw [split_poissonTerm_tilt]
  have ha0 : 0 ≤ 1 - a := by linarith [ha.2]
  have ha1 : 1 - a ≤ 1 := by linarith [ha.1]
  have hw : ∀ π : Fin n → E, 0 ≤ ∏ k, r (π k) := fun π =>
    Finset.prod_nonneg fun k _ => hr (π k)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hdiv : 0 ≤ Real.exp (-∑ f, r f) / (n.factorial : ℝ) :=
    div_nonneg (Real.exp_pos _).le hfac.le
  have hX : ∀ π : Fin n → E,
      0 ≤ Real.exp (-∑ f, r f) / (n.factorial : ℝ) * ∏ k, r (π k) :=
    fun π => mul_nonneg hdiv (hw π)
  refine ⟨Finset.sum_nonneg fun π _ => mul_nonneg (mul_nonneg (hX π) (hG n π).1)
    (pow_nonneg ha0 _), ?_⟩
  calc ∑ π : Fin n → E,
        (Real.exp (-∑ f, r f) / (n.factorial : ℝ) * (∏ k, r (π k)) * G n π) *
          (1 - a) ^ (∑ k : Fin n, if π k = e then 1 else 0 : ℕ)
      ≤ ∑ π : Fin n → E,
        (Real.exp (-∑ f, r f) / (n.factorial : ℝ) * ∏ k, r (π k)) * C :=
        Finset.sum_le_sum fun π _ =>
          (mul_le_of_le_one_right (mul_nonneg (hX π) (hG n π).1) (pow_le_one₀ ha0 ha1)).trans
            (mul_le_mul_of_nonneg_left (hG n π).2 (hX π))
    _ = Real.exp (-∑ f, r f) / (n.factorial : ℝ) * C *
        ∑ π : Fin n → E, ∏ k, r (π k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => by ring
    _ = Real.exp (-∑ f, r f) * C * ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by
        rw [← Fintype.sum_pow r n]; ring

private theorem split_markedPoissonExp_tilt [DecidableEq E] {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (e : E)
    {G : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ} (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) :
    markedPoissonExp r (fun m π _ _ => G m π /
        (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) =
      ∫ a in Set.Ioo (0 : ℝ) 1, Real.exp (-(a * r e)) *
        markedPoissonExp (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) := by
  have hint : ∀ n : ℕ, Integrable (fun a : ℝ => Real.exp (-(a * r e)) *
      poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro n; simp only [split_poissonTerm_tilt]
    exact integrable_finsetSum _ fun π _ => split_integrable_tilt _ _
  have hsum : Summable fun n : ℕ => ∫ a in Set.Ioo (0 : ℝ) 1, ‖Real.exp (-(a * r e)) *
      poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun a => norm_nonneg _)
      (fun n => ?_) ((Real.summable_pow_div_factorial (∑ f, r f)).mul_left
        (Real.exp (-∑ f, r f) * C))
    calc ∫ a in Set.Ioo (0 : ℝ) 1, ‖Real.exp (-(a * r e)) *
          poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n‖
        ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, Real.exp (-∑ f, r f) * C *
          ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun a => norm_nonneg _)
            (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
          rw [Real.norm_of_nonneg (split_tilt_bounds hr e hG n ha).1]
          exact (split_tilt_bounds hr e hG n ha).2
      _ = Real.exp (-∑ f, r f) * C * ((∑ f, r f) ^ n / (n.factorial : ℝ)) := by simp
  have hL : markedPoissonExp r (fun m π _ _ => G m π /
      (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) =
      ∑' n : ℕ, ∫ a in Set.Ioo (0 : ℝ) 1, Real.exp (-(a * r e)) *
        poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n := by
    unfold markedPoissonExp
    exact tsum_congr fun n => (split_integral_poissonTerm_tilt r e n G).symm
  have hR : ∀ a : ℝ, Real.exp (-(a * r e)) *
      markedPoissonExp (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) =
      ∑' n : ℕ, Real.exp (-(a * r e)) *
        poissonTerm (Function.update r e ((1 - a) * r e)) (fun m π _ _ => G m π) n := by
    intro a; unfold markedPoissonExp; rw [tsum_mul_left]
  simp only [hR]; rw [hL]
  exact integral_tsum_of_summable_integral_norm hint hsum

omit [Fintype E] in
private theorem split_frac_bounds [DecidableEq E] {n : ℕ} (e : E) (π : Fin n → E) (k : Fin n) :
    0 ≤ (if π k = e then (1 : ℝ) else 0) /
        ((∑ j : Fin n, if π j = e then 1 else 0 : ℕ) : ℝ) ∧
      (if π k = e then (1 : ℝ) else 0) /
        ((∑ j : Fin n, if π j = e then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
  by_cases hk : π k = e
  · have h1 : 1 ≤ ∑ j : Fin n, if π j = e then 1 else 0 := by
      have h := Finset.single_le_sum (f := fun j : Fin n => if π j = e then 1 else 0)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      simpa [hk] using h
    have h2 : (1 : ℝ) ≤ ((∑ j : Fin n, if π j = e then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [ite_eq_left hk]
    exact ⟨div_nonneg zero_le_one (zero_le_one.trans h2),
      (div_le_one (zero_lt_one.trans_le h2)).2 h2⟩
  · rw [ite_eq_right hk, zero_div]; exact ⟨le_refl 0, zero_le_one⟩

omit [Fintype E] in
private theorem split_count_perm [DecidableEq E] {n : ℕ} (e : E) (σ : Equiv.Perm (Fin n))
    (π : Fin n → E) :
    (∑ j : Fin n, if (π ∘ σ) j = e then 1 else 0 : ℕ) =
      ∑ j : Fin n, if π j = e then 1 else 0 :=
  Equiv.sum_comp σ (fun j => if π j = e then 1 else 0)

private theorem split_markedPoissonExp_palm [DecidableEq E] {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (e : E)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C : ℝ} (hΦ : ∀ m π, 0 ≤ Φ m π ∧ Φ m π ≤ C)
    (hΦsym : ∀ m (σ : Equiv.Perm (Fin m)) (π : Fin m → E), Φ m (π ∘ σ) = Φ m π) :
    markedPoissonExp r (fun m π _ _ => if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then 0
        else Φ m π) =
      r e * markedPoissonExp r (fun m π _ _ => Φ (m + 1) (Fin.cons e π) /
        (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) := by
  obtain ⟨F, hF⟩ :
      ∃ F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ,
      ∀ n π s u k, F n π s u k = Φ n π * ((if π k = e then (1 : ℝ) else 0) /
        ((∑ j : Fin n, if π j = e then 1 else 0 : ℕ) : ℝ)) :=
    ⟨fun n π _ _ k => Φ n π * ((if π k = e then (1 : ℝ) else 0) /
        ((∑ j : Fin n, if π j = e then 1 else 0 : ℕ) : ℝ)), fun _ _ _ _ _ => rfl⟩
  have hFbd : ∀ n π s u k, 0 ≤ F n π s u k ∧ F n π s u k ≤ C := by
    intro n π s u k; rw [hF]
    obtain ⟨h0, h1⟩ := split_frac_bounds e π k
    exact ⟨mul_nonneg (hΦ n π).1 h0,
      (mul_le_of_le_one_right (hΦ n π).1 h1).trans (hΦ n π).2⟩
  have hsym : ∀ n (σ : Equiv.Perm (Fin n)) (π : Fin n → E) (s u : Fin n → ℝ) (k : Fin n),
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k := by
    intro n σ π s u k
    rw [hF, hF, split_count_perm, hΦsym]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hmeas : ∀ n (π : Fin n → E) k, AEStronglyMeasurable
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)) := fun _ _ _ => by
    simp only [hF]; exact aestronglyMeasurable_const
  have hpalm := markedPoissonExp_palm hr F hFbd hsym hmeas
  have hL : (fun n π (s : Fin n → ℝ) (u : Fin n → ℝ) => ∑ k : Fin n, F n π s u k) =
      fun n π (_ : Fin n → ℝ) (_ : Fin n → ℝ) =>
        if (∑ k : Fin n, if π k = e then 1 else 0 : ℕ) = 0 then 0 else Φ n π := by
    funext n π s u
    simp only [hF, ← Finset.mul_sum]
    split_ifs with hN
    · simp only [hN, Nat.cast_zero, div_zero, Finset.sum_const_zero, mul_zero]
    · have hN' : ((∑ k : Fin n, if π k = e then 1 else 0 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
      have hcast : ∑ k : Fin n, (if π k = e then (1 : ℝ) else 0) =
          ((∑ k : Fin n, if π k = e then 1 else 0 : ℕ) : ℝ) := by push_cast; rfl
      rw [← Finset.sum_div, hcast, div_self hN', mul_one]
  rw [hL] at hpalm
  have hint : ∀ e' : E, (∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1,
      markedPoissonExp r
        (fun n π s u => F (n + 1) (Fin.cons e' π) (Fin.cons s₀ s) (Fin.cons u₀ u) 0)) =
      if e' = e then markedPoissonExp r (fun m π _ _ => Φ (m + 1) (Fin.cons e π) /
        (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) else 0 := by
    intro e'
    have hcons : ∀ n (π : Fin n → E) (s₀ u₀ : ℝ) (s u : Fin n → ℝ),
        F (n + 1) (Fin.cons e' π) (Fin.cons s₀ s) (Fin.cons u₀ u) 0 =
          if e' = e then Φ (n + 1) (Fin.cons e' π) /
            (((∑ k : Fin n, if π k = e then 1 else 0 : ℕ) : ℝ) + 1) else 0 := by
      intro n π s₀ u₀ s u; rw [hF]
      simp only [Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ]
      split_ifs with h
      · push_cast; ring
      · simp
    simp only [hcons]
    by_cases h : e' = e
    · simp only [h, ite_true]; simp
    · simp only [h, ite_false]; simp [markedPoissonExp_const]
  simp only [hint] at hpalm
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hpalm
  exact hpalm

private theorem split_poissonTerm_zero [DecidableEq E] (r : E → ℝ) (e : E)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) (n : ℕ) :
    poissonTerm r (fun m π _ _ => if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then
        Φ m π else 0) n =
      Real.exp (-r e) * poissonTerm (Function.update r e 0) (fun m π _ _ => Φ m π) n := by
  have hR : Real.exp (-∑ f, r f) =
      Real.exp (-r e) * Real.exp (-∑ f, Function.update r e 0 f) := by
    rw [← Real.exp_add, split_sum_update]; congr 1; ring
  rw [split_poissonTerm_free, split_poissonTerm_free, hR]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hN : (∑ k : Fin n, if π k = e then 1 else 0 : ℕ) = 0
  · have hne : ∀ k, π k ≠ e := fun k h => by
      have := (Finset.sum_eq_zero_iff.mp hN) k (Finset.mem_univ k); simp [h] at this
    have hprod : ∏ k, Function.update r e 0 (π k) = ∏ k, r (π k) :=
      Finset.prod_congr rfl fun k _ => Function.update_of_ne (hne k) _ _
    rw [ite_eq_left hN, hprod]; ring
  · obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    have hek : π k = e := by by_contra h; exact hk (ite_eq_right h)
    have h0 : ∏ j, Function.update r e 0 (π j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hek])
    rw [ite_eq_right hN, h0]; ring

/-- Support congruence for mark-free Poisson expectations. -/
theorem markedPoissonExp_markFree_congr (r : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    {F G : ∀ m : ℕ, (Fin m → E) → ℝ}
    (h : ∀ m (π : Fin m → E), (∀ j, 0 < r (π j)) → F m π = G m π) :
    markedPoissonExp r (fun m π _ _ => F m π) = markedPoissonExp r (fun m π _ _ => G m π) := by
  unfold markedPoissonExp
  refine tsum_congr fun n => ?_
  rw [split_poissonTerm_free, split_poissonTerm_free]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hpos : ∀ j, 0 < r (π j)
  · rw [h n π hpos]
  · obtain ⟨j, hj⟩ := not_forall.mp hpos
    have hz : r (π j) = 0 := le_antisymm (not_lt.mp hj) (hr _)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul, zero_mul]

/-- Monotonicity for bounded nonnegative mark-free Poisson expectations. -/
theorem markedPoissonExp_markFree_mono (r : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    {F G : ∀ m : ℕ, (Fin m → E) → ℝ} {C : ℝ}
    (hF : ∀ m π, 0 ≤ F m π) (hFG : ∀ m π, F m π ≤ G m π)
    (hG : ∀ m π, 0 ≤ G m π ∧ G m π ≤ C) :
    markedPoissonExp r (fun m π _ _ => F m π) ≤ markedPoissonExp r (fun m π _ _ => G m π) := by
  have hFb : ∀ m π, 0 ≤ F m π ∧ F m π ≤ C := fun m π =>
    ⟨hF m π, (hFG m π).trans (hG m π).2⟩
  unfold markedPoissonExp
  refine Summable.tsum_le_tsum (fun n => ?_) (split_summable_poissonTerm hr hFb)
    (split_summable_poissonTerm hr hG)
  rw [split_poissonTerm_free, split_poissonTerm_free]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => ?_)
    (div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (hFG n π) (Finset.prod_nonneg fun k _ => hr (π k))

/-- First-arrival split of a symmetric bounded mark-free Poisson expectation on edge `e`:
either `e` receives zero atoms (probability `e^{-r e}`), or its first arrival occurs at time
`a ∈ (0, 1)` with remaining rate `(1 - a) r e` on `e`. -/
theorem markedPoissonExp_split_first_edge [DecidableEq E] (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (e : E)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C : ℝ} (hΦ : ∀ m π, 0 ≤ Φ m π ∧ Φ m π ≤ C)
    (hΦsym : ∀ m (σ : Equiv.Perm (Fin m)) (π : Fin m → E), Φ m (π ∘ σ) = Φ m π) :
    markedPoissonExp r (fun m π _ _ => Φ m π) =
      Real.exp (-r e) * markedPoissonExp (Function.update r e 0) (fun m π _ _ => Φ m π) +
        r e * ∫ a in Set.Ioo (0 : ℝ) 1, Real.exp (-(a * r e)) *
          markedPoissonExp (Function.update r e ((1 - a) * r e))
            (fun m π _ _ => Φ (m + 1) (Fin.cons e π)) := by
  have hG0 : ∀ m (π : Fin m → E),
      0 ≤ (if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then Φ m π else 0) ∧
        (if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then Φ m π else 0) ≤ C := by
    intro m π; split_ifs
    · exact hΦ m π
    · exact ⟨le_rfl, (hΦ m π).1.trans (hΦ m π).2⟩
  have hG1 : ∀ m (π : Fin m → E),
      0 ≤ (if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then 0 else Φ m π) ∧
        (if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then 0 else Φ m π) ≤ C := by
    intro m π; split_ifs
    · exact ⟨le_rfl, (hΦ m π).1.trans (hΦ m π).2⟩
    · exact hΦ m π
  have hsplit : markedPoissonExp r (fun m π _ _ => Φ m π) =
      markedPoissonExp r (fun m π _ _ => if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then
        Φ m π else 0) +
      markedPoissonExp r (fun m π _ _ => if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0 then
        0 else Φ m π) := by
    refine Eq.trans ?_ (split_markedPoissonExp_add hr hG0 hG1)
    congr 1; funext m π _ _; split_ifs <;> simp
  have hzero : markedPoissonExp r (fun m π _ _ => if (∑ k : Fin m, if π k = e then 1 else 0 : ℕ) = 0
      then Φ m π else 0) =
      Real.exp (-r e) * markedPoissonExp (Function.update r e 0) (fun m π _ _ => Φ m π) := by
    unfold markedPoissonExp; rw [← tsum_mul_left]
    exact tsum_congr fun n => split_poissonTerm_zero r e Φ n
  have hG2 : ∀ m (π : Fin m → E), 0 ≤ Φ (m + 1) (Fin.cons e π) ∧
      Φ (m + 1) (Fin.cons e π) ≤ C := fun m π => hΦ (m + 1) _
  have htilt : markedPoissonExp r (fun m π _ _ => Φ (m + 1) (Fin.cons e π) /
      (((∑ k : Fin m, if π k = e then 1 else 0 : ℕ) : ℝ) + 1)) =
      ∫ a in Set.Ioo (0 : ℝ) 1, Real.exp (-(a * r e)) *
        markedPoissonExp (Function.update r e ((1 - a) * r e))
          (fun m π _ _ => Φ (m + 1) (Fin.cons e π)) :=
    split_markedPoissonExp_tilt hr e hG2
  rw [hsplit, hzero, split_markedPoissonExp_palm hr e Φ hΦ hΦsym, htilt]

end SplitFirstEdge

section ScaleDeriv

variable {E : Type*} [Fintype E]

private theorem summable_scaled_coeff {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦbd : ∀ m π, |Φ m π| ≤ C₁ * (m : ℝ) + C₂) (R : ℝ) (hR : 0 ≤ R) :
    let a : ℕ → ℝ := fun m => ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π
    Summable (fun m : ℕ => ((m : ℝ) * |a m| / (m.factorial : ℝ)) * R ^ (m - 1)) ∧
    Summable (fun m : ℕ => (|a m| / (m.factorial : ℝ)) * R ^ m) := by
  intro a
  set M := ∑ e, r e
  have hM : 0 ≤ M := sum_nonneg fun e _ => hr e
  have ha : ∀ m : ℕ, |a m| ≤ (C₁ * (m : ℝ) + C₂) * M ^ m := fun m => by
    calc |a m| ≤ ∑ π : Fin m → E, |(∏ k, r (π k)) * Φ m π| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ π : Fin m → E, (∏ k, r (π k)) * (C₁ * (m : ℝ) + C₂) := by
          refine sum_le_sum fun π _ => ?_
          rw [abs_mul, abs_of_nonneg (prod_nonneg fun k _ => hr _)]
          exact mul_le_mul_of_nonneg_left (hΦbd m π) (prod_nonneg fun k _ => hr _)
      _ = (C₁ * (m : ℝ) + C₂) * M ^ m := by
          rw [← sum_mul, ← Fintype.sum_pow]; ring
  have hlin : ∀ m : ℕ, (C₁ * (m : ℝ) + C₂) ≤ (C₁ + C₂) * (2 : ℝ) ^ m := fun m => by
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  constructor
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (4 * M * R)).mul_left ((C₁ + C₂) * (4 * M)))
    have h1 : ((n + 1 : ℕ) : ℝ) * |a (n + 1)| / ((n + 1).factorial : ℝ) * R ^ (n + 1 - 1) =
        (|a (n + 1)| / (n.factorial : ℝ)) * R ^ n := by
      rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [h1]
    have h2 : |a (n + 1)| ≤ (C₁ + C₂) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1) :=
      (ha (n + 1)).trans (mul_le_mul_of_nonneg_right (hlin (n + 1)) (pow_nonneg hM _))
    have h3 : (2 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h4 : |a (n + 1)| ≤ (C₁ + C₂) * (4 * M) * (4 * M) ^ n := by
      calc |a (n + 1)| ≤ (C₁ + C₂) * (4 : ℝ) ^ (n + 1) * M ^ (n + 1) :=
            h2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (by positivity)) (pow_nonneg hM _))
        _ = (C₁ + C₂) * (4 * M) * (4 * M) ^ n := by rw [pow_succ', pow_succ', mul_pow]; ring
    calc (|a (n + 1)| / (n.factorial : ℝ)) * R ^ n
        ≤ ((C₁ + C₂) * (4 * M) * (4 * M) ^ n / (n.factorial : ℝ)) * R ^ n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h4 (Nat.cast_nonneg _)) (pow_nonneg hR _)
      _ = (C₁ + C₂) * (4 * M) * ((4 * M * R) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]; ring
  · refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((Real.summable_pow_div_factorial (2 * M * R)).mul_left (C₁ + C₂))
    have h1 : |a m| ≤ (C₁ + C₂) * (2 * M) ^ m := by
      calc |a m| ≤ (C₁ * (m : ℝ) + C₂) * M ^ m := ha m
        _ ≤ ((C₁ + C₂) * (2 : ℝ) ^ m) * M ^ m :=
            mul_le_mul_of_nonneg_right (hlin m) (pow_nonneg hM _)
        _ = (C₁ + C₂) * (2 * M) ^ m := by rw [mul_pow]; ring
    calc (|a m| / (m.factorial : ℝ)) * R ^ m
        ≤ ((C₁ + C₂) * (2 * M) ^ m / (m.factorial : ℝ)) * R ^ m :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) (pow_nonneg hR _)
      _ = (C₁ + C₂) * ((2 * M * R) ^ m / (m.factorial : ℝ)) := by rw [mul_pow]; ring

private theorem coeff_succ_sum (r : E → ℝ) (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) (m : ℕ) :
    (∑ π : Fin (m + 1) → E, (∏ k, r (π k)) * Φ (m + 1) π) =
      ∑ e : E, r e * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π) := by
  rw [(Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => E)
    (fun x : E × (Fin m → E) =>
      (∏ k, r ((Fin.cons x.1 x.2 : Fin (m + 1) → E) k)) * Φ (m + 1) (Fin.cons x.1 x.2))
    (fun π => (∏ k, r (π k)) * Φ (m + 1) π) (fun _ => rfl)).symm,
    Fintype.sum_prod_type' (fun e π =>
      (∏ k, r ((Fin.cons e π : Fin (m + 1) → E) k)) * Φ (m + 1) (Fin.cons e π))]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

private theorem abs_coeff_div_fac (x : ℝ) (m : ℕ) :
    |x / (m.factorial : ℝ)| = |x| / (m.factorial : ℝ) := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]

private theorem abs_mul_nat_div_fac (x : ℝ) (m : ℕ) :
    |(m : ℝ) * x / (m.factorial : ℝ)| = (m : ℝ) * |x| / (m.factorial : ℝ) := by
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]

private theorem summable_scaled_piece {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦbd : ∀ m π, |Φ m π| ≤ C₁ * (m : ℝ) + C₂) (q : ℝ) (e : E) :
    Summable (fun m : ℕ => poissonTerm (fun e' => q * r e')
      (fun m π _ _ => Φ (m + 1) (Fin.cons e π) - Φ m π) m) := by
  set M : ℝ := ∑ e', r e'
  have hbd_e : ∀ m (π : Fin m → E),
      |Φ (m + 1) (Fin.cons e π) - Φ m π| ≤ (2 * C₁) * (m : ℝ) + (C₁ + 2 * C₂) := fun m π => by
    calc |Φ (m + 1) (Fin.cons e π) - Φ m π|
        ≤ |Φ (m + 1) (Fin.cons e π)| + |Φ m π| := abs_sub _ _
      _ ≤ (C₁ * ((m + 1 : ℕ) : ℝ) + C₂) + (C₁ * (m : ℝ) + C₂) :=
          add_le_add (hΦbd _ _) (hΦbd _ _)
      _ = (2 * C₁) * (m : ℝ) + (C₁ + 2 * C₂) := by push_cast; ring
  have hS := (summable_scaled_coeff hr (fun m π => Φ (m + 1) (Fin.cons e π) - Φ m π)
    (by positivity) (by positivity) hbd_e |q| (abs_nonneg q)).2
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
    (hS.mul_left (Real.exp (-(q * M))))
  simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← mul_sum, M]
  have hprod' : ∀ π : Fin m → E, (∏ k : Fin m, (q * r (π k))) = q ^ m * ∏ k, r (π k) := by
    intro π; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hprod', mul_assoc, ← mul_sum]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial), abs_mul, abs_pow]
  exact le_of_eq (by ring)

/-- Derivative of `q ↦ markedPoissonExp (q • r) Φ` as a rate-weighted insertion-gain sum. -/
theorem hasDerivAt_markedPoissonExp_scale {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦbd : ∀ m π, |Φ m π| ≤ C₁ * (m : ℝ) + C₂) (q : ℝ) :
    HasDerivAt (fun s : ℝ => markedPoissonExp (fun e => s * r e) (fun m π _ _ => Φ m π))
      (∑ e : E, r e * markedPoissonExp (fun e' => q * r e')
        (fun m π _ _ => Φ (m + 1) (Fin.cons e π) - Φ m π)) q := by
  set M : ℝ := ∑ e, r e
  set a : ℕ → ℝ := fun m => ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π
  have hrew : (fun s : ℝ => markedPoissonExp (fun e => s * r e) (fun m π _ _ => Φ m π)) =
      fun s => Real.exp (-(s * M)) * ∑' m : ℕ, (a m / (m.factorial : ℝ)) * s ^ m := by
    funext s; unfold markedPoissonExp; rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← mul_sum, M, a]
    have hprod : ∀ π : Fin m → E, (∏ k : Fin m, (s * r (π k))) = s ^ m * ∏ k, r (π k) := by
      intro π; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    simp_rw [hprod, mul_assoc, ← mul_sum]; ring
  rw [hrew]
  set R : ℝ := |q| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨hsum_d, hsum_0⟩ := summable_scaled_coeff hr Φ hC₁ hC₂ hΦbd R hR
  have hsum_q0 : Summable (fun m : ℕ => (a m / (m.factorial : ℝ)) * q ^ m) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hsum_0
    rw [Real.norm_eq_abs, abs_mul, abs_coeff_div_fac, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg q) (by dsimp [R]; linarith) m) (by positivity)
  have hdg : HasDerivAt (fun s : ℝ => ∑' m : ℕ, (a m / (m.factorial : ℝ)) * s ^ m)
      (∑' m : ℕ, ((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1)) q := by
    refine hasDerivAt_tsum_of_isPreconnected (α := ℕ)
      (g := fun (m : ℕ) (s : ℝ) => (a m / (m.factorial : ℝ)) * s ^ m)
      (g' := fun (m : ℕ) (s : ℝ) => ((m : ℝ) * a m / (m.factorial : ℝ)) * s ^ (m - 1))
      (u := fun m => ((m : ℝ) * |a m| / (m.factorial : ℝ)) * R ^ (m - 1))
      (t := Metric.ball q 1)
      hsum_d Metric.isOpen_ball (convex_ball q 1).isPreconnected
      (fun m s _ => by
        have hp := (hasDerivAt_pow m s).const_mul (a m / (m.factorial : ℝ))
        convert hp using 1; ring)
      (fun m s hs => by
        have hsq : |s| ≤ R := by
          rw [Metric.mem_ball, Real.dist_eq] at hs
          dsimp [R]; linarith [abs_sub_abs_le_abs_sub s q]
        rw [Real.norm_eq_abs, abs_mul, abs_mul_nat_div_fac, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hsq _) (by positivity))
      (Metric.mem_ball_self zero_lt_one) hsum_q0 (Metric.mem_ball_self zero_lt_one)
  have hde : HasDerivAt (fun s : ℝ => Real.exp (-(s * M)))
      (-M * Real.exp (-(q * M))) q := by
    have h1 : HasDerivAt (fun s : ℝ => -(s * M)) (-M) q :=
      (by simpa using (hasDerivAt_id q).mul_const M : HasDerivAt (fun s : ℝ => s * M) M q).neg
    simpa [mul_comm] using h1.exp
  have hprod := hde.mul hdg
  convert hprod using 1
  have hsum_qd : Summable (fun m : ℕ => ((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) hsum_d
    rw [Real.norm_eq_abs, abs_mul, abs_mul_nat_div_fac, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg q) (by dsimp [R]; linarith) _) (by positivity)
  have hshift_sum : Summable (fun m : ℕ => (a (m + 1) / (m.factorial : ℝ)) * q ^ m) := by
    refine (hsum_qd.comp_injective Nat.succ_injective).congr fun m => ?_
    change ((m + 1 : ℕ) : ℝ) * a (m + 1) / ((m + 1).factorial : ℝ) * q ^ ((m + 1) - 1) = _
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hshift : (∑' m : ℕ, ((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1)) =
      ∑' m : ℕ, (a (m + 1) / (m.factorial : ℝ)) * q ^ m := by
    rw [hsum_qd.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    refine tsum_congr fun m => ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hRHS : (∑ e : E, r e * markedPoissonExp (fun e' => q * r e')
      (fun m π _ _ => Φ (m + 1) (Fin.cons e π) - Φ m π)) =
      ∑' m : ℕ, ∑ e : E, r e * poissonTerm (fun e' => q * r e')
        (fun m π _ _ => Φ (m + 1) (Fin.cons e π) - Φ m π) m := by
    unfold markedPoissonExp; simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun e _ =>
      (summable_scaled_piece hr Φ hC₁ hC₂ hΦbd q e).mul_left (r e))]
  rw [hRHS, hshift, ← tsum_mul_left, ← tsum_mul_left,
    ← (hsum_q0.mul_left (-M * Real.exp (-(q * M)))).tsum_add
      (hshift_sum.mul_left (Real.exp (-(q * M))))]
  refine tsum_congr fun m => ?_
  simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← mul_sum, M]
  have hprod' : ∀ π : Fin m → E, (∏ k : Fin m, (q * r (π k))) = q ^ m * ∏ k, r (π k) := by
    intro π; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hprod', mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  have hL : (∑ e : E, r e * (Real.exp (-(q * M)) / (m.factorial : ℝ) *
      (q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π) -
        q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π))) =
      Real.exp (-(q * M)) / (m.factorial : ℝ) * q ^ m *
        ((∑ e : E, r e * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π)) -
          M * a m) := by
    have h1 : ∀ e : E, r e * (Real.exp (-(q * M)) / (m.factorial : ℝ) *
        (q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π) -
          q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π)) =
        Real.exp (-(q * M)) / (m.factorial : ℝ) * q ^ m *
          (r e * (∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π)) - r e * a m) := by
      intro e; dsimp [a]; ring
    rw [Finset.sum_congr rfl fun e _ => h1 e, ← mul_sum, sum_sub_distrib, ← sum_mul]
  rw [hL, ← coeff_succ_sum r Φ m]
  change Real.exp (-(q * M)) / (m.factorial : ℝ) * q ^ m * (a (m + 1) - M * a m) = _
  ring

/-- Score-form derivative of `q ↦ markedPoissonExp (q • r) Φ` for `q ≠ 0`:
`d/dq E_{q•r}[Φ] = E_{q•r}[((m / q) - M) * Φ]`. -/
theorem hasDerivAt_markedPoissonExp_scale_score {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (Φ : ∀ m : ℕ, (Fin m → E) → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hΦbd : ∀ m π, |Φ m π| ≤ C₁ * (m : ℝ) + C₂) {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun s : ℝ => markedPoissonExp (fun e => s * r e) (fun m π _ _ => Φ m π))
      (markedPoissonExp (fun e' => q * r e')
        (fun m π _ _ => ((m : ℝ) / q - ∑ e, r e) * Φ m π)) q := by
  have hd := hasDerivAt_markedPoissonExp_scale hr Φ hC₁ hC₂ hΦbd q
  convert hd using 1
  set M : ℝ := ∑ e, r e
  set a : ℕ → ℝ := fun m => ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π
  obtain ⟨hsum_d, hsum_0⟩ := summable_scaled_coeff hr Φ hC₁ hC₂ hΦbd |q| (abs_nonneg q)
  have hsum_q0 : Summable (fun m : ℕ =>
      Real.exp (-(q * M)) * ((a m / (m.factorial : ℝ)) * q ^ m)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (hsum_0.mul_left (Real.exp (-(q * M))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_mul,
      abs_coeff_div_fac, abs_pow]
  have hsum_qd : Summable (fun m : ℕ => Real.exp (-(q * M)) *
      (((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      (hsum_d.mul_left (Real.exp (-(q * M))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_mul,
      abs_mul_nat_div_fac, abs_pow]
  have hshift : (∑' m : ℕ, Real.exp (-(q * M)) *
        (((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1))) =
      ∑' m : ℕ, Real.exp (-(q * M)) * ((a (m + 1) / (m.factorial : ℝ)) * q ^ m) := by
    rw [hsum_qd.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero, zero_add]
    refine tsum_congr fun m => ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hL : markedPoissonExp (fun e' => q * r e') (fun m π _ _ => ((m : ℝ) / q - M) * Φ m π) =
      (∑' m : ℕ, Real.exp (-(q * M)) * (((m : ℝ) * a m / (m.factorial : ℝ)) * q ^ (m - 1))) -
      M * (∑' m : ℕ, Real.exp (-(q * M)) * ((a m / (m.factorial : ℝ)) * q ^ m)) := by
    rw [← tsum_mul_left, ← hsum_qd.tsum_sub (hsum_q0.mul_left M)]
    unfold markedPoissonExp
    refine tsum_congr fun m => ?_
    simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← mul_sum, M]
    have hprod' : ∀ π : Fin m → E, (∏ k : Fin m, (q * r (π k))) = q ^ m * ∏ k, r (π k) := by
      intro π; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    have hsum_eq : (∑ π : Fin m → E, (∏ k, q * r (π k)) * (((m : ℝ) / q - M) * Φ m π)) =
        (((m : ℝ) / q - M) * q ^ m) * a m := by
      dsimp only [a]; rw [mul_sum]
      refine sum_congr rfl fun π _ => ?_; rw [hprod' π]; ring
    rw [hsum_eq]
    change Real.exp (-(q * M)) / (m.factorial : ℝ) * ((((m : ℝ) / q - M) * q ^ m) * a m) = _
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_div, zero_sub, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, mul_one, zero_mul]; ring
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have hshift_sum : Summable (fun m : ℕ => Real.exp (-(q * M)) *
      ((a (m + 1) / (m.factorial : ℝ)) * q ^ m)) := by
    refine (hsum_qd.comp_injective Nat.succ_injective).congr fun m => ?_
    change Real.exp (-(q * M)) * (((m + 1 : ℕ) : ℝ) * a (m + 1) / ((m + 1).factorial : ℝ) *
      q ^ ((m + 1) - 1)) = _
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hL, hshift, ← tsum_mul_left, ← hshift_sum.tsum_sub (hsum_q0.mul_left M)]
  unfold markedPoissonExp; simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun e _ =>
    (summable_scaled_piece hr Φ hC₁ hC₂ hΦbd q e).mul_left (r e))]
  refine tsum_congr fun m => ?_
  simp only [poissonTerm, integral_const, probReal_univ, one_smul, ← mul_sum, M]
  have hprod' : ∀ π : Fin m → E, (∏ k : Fin m, (q * r (π k))) = q ^ m * ∏ k, r (π k) := by
    intro π; rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  simp_rw [hprod', mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  have h1 : ∀ e : E, r e * (Real.exp (-(q * M)) / (m.factorial : ℝ) *
      (q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π) -
        q ^ m * ∑ π : Fin m → E, (∏ k, r (π k)) * Φ m π)) =
      Real.exp (-(q * M)) / (m.factorial : ℝ) * q ^ m *
        (r e * (∑ π : Fin m → E, (∏ k, r (π k)) * Φ (m + 1) (Fin.cons e π)) - r e * a m) := by
    intro e; dsimp [a]; ring
  rw [Finset.sum_congr rfl fun e _ => h1 e, ← mul_sum, sum_sub_distrib, ← sum_mul]
  rw [← coeff_succ_sum r Φ m]
  change Real.exp (-(q * M)) * (a (m + 1) / (m.factorial : ℝ) * q ^ m) -
      M * (Real.exp (-(q * M)) * (a m / (m.factorial : ℝ) * q ^ m)) =
      Real.exp (-(q * M)) / (m.factorial : ℝ) * q ^ m * (a (m + 1) - M * a m)
  ring

end ScaleDeriv

end ProbabilityTheory
