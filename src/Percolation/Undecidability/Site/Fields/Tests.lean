/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LipschitzOver
public import Percolation.Undecidability.Site.Fields.PortGuards

/-!
# Tests and Lipschitz tests

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

A *test* on a set `A` of ports (`IsTest`) is an increasing `[0, 1]`-valued function whose covariance
with every guard outside `A` is at most a tolerance `δ`. The tolerances of products and maxima add
(`IsTest.mul`, `IsTest.max`), convex combinations keep the tolerance (`convex_setOf_isTest`), and
the product of the guards of `A` is a test on `A` (`isTest_guards`).

A *Lipschitz test* on `A` with the constant `M` (`IsLipTest`) has values in `[-1, 1]` and
increments at most `M` times those of a test on `A`; this is the class `LipschitzOver` of the convex
set of tests. The constants add under products and the tolerance does not change, so a product of
`k` differences of tests has the constant `2 k`. Conversely, a Lipschitz test is `2 (M + 1)` times
a difference of two tests with the same tolerance (`IsLipTest.exists_eq_mul_sub`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

/-! ### Tests -/

/-- `φ` is an increasing `[0, 1]`-valued function whose covariance with every guard outside `A` is
at most `δ`. -/
structure IsTest (σ : Setup) (A : Finset Port) (δ : ℝ) (φ : (Fin σ.n → Bool) → ℝ) : Prop where
  monotone : Monotone φ
  mem_Icc : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1
  cov_le : ∀ y ∉ A, bernCov σ.p φ (σ.ev (guard y)) ≤ δ

variable {σ : Setup} {A B : Finset Port} {δ δ' M M' : ℝ} {φ ψ f g V : (Fin σ.n → Bool) → ℝ}

namespace IsTest

/-- A test is nonnegative. -/
theorem nonneg (h : σ.IsTest A δ φ) (ω : Fin σ.n → Bool) : 0 ≤ φ ω := (h.mem_Icc ω).1

/-- A test is at most one. -/
theorem le_one (h : σ.IsTest A δ φ) (ω : Fin σ.n → Bool) : φ ω ≤ 1 := (h.mem_Icc ω).2

/-- A test has absolute value at most one. -/
theorem abs_le_one (h : σ.IsTest A δ φ) (ω : Fin σ.n → Bool) : |φ ω| ≤ 1 :=
  (abs_of_nonneg (h.nonneg ω)).trans_le (h.le_one ω)

/-- A test stays a test for a larger set of ports and a larger tolerance. -/
theorem mono (h : σ.IsTest A δ φ) (hA : A ⊆ B) (hδ : δ ≤ δ') : σ.IsTest B δ' φ :=
  ⟨h.monotone, h.mem_Icc, fun y hy => (h.cov_le y fun hy' => hy (hA hy')).trans hδ⟩

/-- A constant is a test. -/
theorem const {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) : σ.IsTest A δ fun _ => c :=
  ⟨monotone_const, fun _ => hc, fun _ _ => by rwa [bernCov_const_left]⟩

/-- Products of tests are tests, and the tolerances add. -/
protected theorem mul (hφ : σ.IsTest A δ φ) (hψ : σ.IsTest A δ' ψ) :
    σ.IsTest A (δ + δ') fun ω => φ ω * ψ ω where
  monotone := hφ.monotone.mul hψ.monotone hφ.nonneg hψ.nonneg
  mem_Icc ω := ⟨mul_nonneg (hφ.nonneg ω) (hψ.nonneg ω),
    (mul_le_of_le_one_left (hψ.nonneg ω) (hφ.le_one ω)).trans (hψ.le_one ω)⟩
  cov_le y hy :=
    (bernCov_mul_le σ.isBias hφ.monotone hψ.monotone (σ.monotone_ev_guard y) hφ.mem_Icc
      hψ.mem_Icc).trans (add_le_add (hφ.cov_le y hy) (hψ.cov_le y hy))

/-- Maxima of tests are tests, and the tolerances add. -/
protected theorem max (hφ : σ.IsTest A δ φ) (hψ : σ.IsTest A δ' ψ) :
    σ.IsTest A (δ + δ') fun ω => max (φ ω) (ψ ω) where
  monotone := hφ.monotone.max hψ.monotone
  mem_Icc ω := ⟨(hφ.nonneg ω).trans (le_max_left _ _), max_le (hφ.le_one ω) (hψ.le_one ω)⟩
  cov_le y hy :=
    (bernCov_max_le σ.isBias hφ.monotone hψ.monotone (σ.monotone_ev_guard y)).trans
      (add_le_add (hφ.cov_le y hy) (hψ.cov_le y hy))

end IsTest

/-- The product of the guards of `A` is a test on `A`. -/
theorem isTest_guards (ht : σ.t ≤ 1 / 1000) (A : Finset Port) :
    σ.IsTest A (σ.t ^ 1000) (σ.guards A) :=
  ⟨σ.monotone_guards A, fun ω => σ.guards_mem_Icc ω A, fun _ hy => bernCov_guards_le ht hy⟩

/-- Convex combinations of tests are tests with the same tolerance. -/
theorem convex_setOf_isTest (σ : Setup) (A : Finset Port) (δ : ℝ) :
    Convex ℝ {V | σ.IsTest A δ V} := by
  refine convex_iff_forall_pos.2 fun V hV W hW a b ha hb hab => ⟨?_, fun ω => ?_, fun y hy => ?_⟩
  · exact (hV.monotone.const_smul ha.le).add (hW.monotone.const_smul hb.le)
  · exact convex_Icc (0 : ℝ) 1 (hV.mem_Icc ω) (hW.mem_Icc ω) ha.le hb.le hab
  · have h : bernCov σ.p (a • V + b • W) (σ.ev (guard y)) = a * bernCov σ.p V (σ.ev (guard y)) +
        b * bernCov σ.p W (σ.ev (guard y)) := by
      rw [← bernCov_const_mul_left, ← bernCov_const_mul_left, ← bernCov_add_left]
      rfl
    rw [h, ← one_mul δ, ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hV.cov_le y hy) ha.le)
      (mul_le_mul_of_nonneg_left (hW.cov_le y hy) hb.le)

/-- There are tests for every nonnegative tolerance. -/
theorem nonempty_setOf_isTest (σ : Setup) (A : Finset Port) (hδ : 0 ≤ δ) :
    {V | σ.IsTest A δ V}.Nonempty :=
  ⟨_, IsTest.const ⟨le_rfl, zero_le_one⟩ hδ⟩

/-- **A function with increments bounded by a test** becomes a test after adding a multiple of the
test and normalizing. -/
theorem IsTest.of_incrementLE (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hV : σ.IsTest A δ V)
    (hf1 : ∀ ω, |f ω| ≤ 1) (hf : IncrementLE f fun ω => M * V ω) :
    σ.IsTest A δ fun ω => (2 * (M + 1))⁻¹ * (1 + (M * V ω + f ω)) := by
  have hC : 0 < 2 * (M + 1) := by linarith
  refine ⟨fun a b hab => ?_, fun ω => ?_, fun y hy => ?_⟩
  · exact mul_le_mul_of_nonneg_left (add_le_add_right (hf.monotone_add hab) 1) (inv_nonneg.2 hC.le)
  · have h₁ := abs_le.1 (hf1 ω)
    have h₂ := mul_nonneg hM (hV.nonneg ω)
    have h₃ := mul_le_of_le_one_right hM (hV.le_one ω)
    exact ⟨mul_nonneg (inv_nonneg.2 hC.le) (by linarith), (inv_mul_le_one₀ hC).2 (by linarith)⟩
  · have h₁ := (le_abs_self _).trans
      (hf.abs_bernCov_le_of_monotone σ.isBias (σ.monotone_ev_guard y))
    have h₂ := mul_le_mul_of_nonneg_left (hV.cov_le y hy) hM
    simp only [bernCov_const_mul_left, bernCov_add_left, bernCov_const_left, zero_add] at h₁ ⊢
    rw [inv_mul_le_iff₀ hC]
    linarith

/-! ### Lipschitz tests -/

/-- A *Lipschitz test* on `A` with the constant `M`: a function with values in `[-1, 1]` whose
increments are at most `M` times those of a test on `A`. -/
def IsLipTest (σ : Setup) (A : Finset Port) (δ M : ℝ) (f : (Fin σ.n → Bool) → ℝ) : Prop :=
  LipschitzOver {V | σ.IsTest A δ V} M f

/-- A test is a Lipschitz test with the constant one. -/
theorem IsTest.isLipTest (hφ : σ.IsTest A δ φ) : σ.IsLipTest A δ 1 φ :=
  .of_mem hφ hφ.monotone hφ.mem_Icc

/-- The complement of a test. -/
theorem IsTest.one_sub (hφ : σ.IsTest A δ φ) : σ.IsLipTest A δ 1 fun ω => 1 - φ ω :=
  LipschitzOver.one_sub hφ.isLipTest hφ.nonneg

/-- The difference of two tests. -/
protected theorem IsTest.sub (hφ : σ.IsTest A δ φ) (hψ : σ.IsTest A δ ψ) :
    σ.IsLipTest A δ 2 fun ω => φ ω - ψ ω :=
  .sub_of_mem (σ.convex_setOf_isTest A δ) hφ hψ hφ.monotone hψ.monotone hφ.mem_Icc hψ.mem_Icc

namespace IsLipTest

/-- A Lipschitz test stays one for a larger set of ports, tolerance and constant. -/
theorem mono (hf : σ.IsLipTest A δ M f) (hA : A ⊆ B) (hδ : δ ≤ δ') (hM : M ≤ M') :
    σ.IsLipTest B δ' M' f :=
  (LipschitzOver.mono_set hf fun _ hV => hV.mono hA hδ).mono (fun _ hV => hV.monotone) hM

/-- Products of Lipschitz tests: the constants add, the tolerance stays. -/
protected theorem mul (hf : σ.IsLipTest A δ M f) (hg : σ.IsLipTest A δ M' g) :
    σ.IsLipTest A δ (M + M') fun ω => f ω * g ω :=
  LipschitzOver.mul (σ.convex_setOf_isTest A δ) hf hg

/-- The covariance of a Lipschitz test with a guard outside its ports. -/
theorem abs_bernCov_le (hf : σ.IsLipTest A δ M f) {y : Port} (hy : y ∉ A) :
    |bernCov σ.p f (σ.ev (guard y))| ≤ M * δ := by
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem
  refine (hfV.abs_bernCov_le_of_monotone σ.isBias (σ.monotone_ev_guard y)).trans ?_
  rw [bernCov_const_mul_left]
  exact mul_le_mul_of_nonneg_left (hV.cov_le y hy) hf.nonneg

/-- Half of the distance of two Lipschitz tests. -/
theorem abs_sub_div_two (hf : σ.IsLipTest A δ M f) (hg : σ.IsLipTest A δ M' g) :
    σ.IsLipTest A δ ((M + M') / 2) fun ω => |f ω - g ω| / 2 := by
  obtain ⟨V, hV, hfV⟩ := hf.exists_mem
  obtain ⟨W, hW, hgW⟩ := hg.exists_mem
  have hM : 0 ≤ M := hf.nonneg
  have hM' : 0 ≤ M' := hg.nonneg
  rw [add_div]
  refine LipschitzOver.of_add (σ.convex_setOf_isTest A δ) hV hW (by positivity) (by positivity)
    (fun ω => ?_) fun a b hab => ?_
  · rw [abs_div, abs_abs, abs_two, div_le_one two_pos]
    linarith [abs_sub (f ω) (g ω), hf.abs_le_one ω, hg.abs_le_one ω]
  · have h := (hfV.sub hgW).abs hab
    dsimp only at h ⊢
    rw [← sub_div, abs_div, abs_two]
    linarith

/-- A Lipschitz test is a multiple of a difference of two tests with the same tolerance. -/
theorem exists_eq_mul_sub (hf : σ.IsLipTest A δ M f) (hδ : 0 ≤ δ) :
    ∃ V W, σ.IsTest A δ V ∧ σ.IsTest A δ W ∧ ∀ ω, f ω = 2 * (M + 1) * (V ω - W ω) := by
  obtain ⟨hf1, hM, V, hV, hfV⟩ := hf
  refine ⟨_, _, .of_incrementLE hδ hM hV hf1 hfV, .of_incrementLE (f := fun _ => 0) hδ hM hV
    (by simp) ((incrementLE_const 0).mono ?_), fun ω => ?_⟩
  · simpa using hfV.monotone
  · have hC : 2 * (M + 1) ≠ 0 := by linarith
    field_simp
    ring

end IsLipTest

end Percolation.SiteRegister.Setup
