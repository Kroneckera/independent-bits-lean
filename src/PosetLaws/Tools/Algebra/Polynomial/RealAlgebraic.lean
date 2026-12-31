/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Basic.Real.Basic

/-!
# Real algebraic numbers through polynomials with integer coefficients

Mathlib-only tool. Outline: GUIDE.md §8, the completeness of the certificates of real feasibility.

Statements in words:
* a polynomial with rational coefficients has a nonzero integer multiple with integer
  coefficients (`exists_map_eq_C_mul`), and finitely many such polynomials have a
  common positive multiple (`exists_pos_map_eq_C_mul`);
* finitely many real algebraic numbers are values of polynomials with rational coefficients at
  one real algebraic number (`exists_isAlgebraic_forall_exists_aeval_eq`; the primitive element
  theorem for the field they generate);
* an integer polynomial proportional to the minimal polynomial of a real algebraic number `θ`
  vanishes at `θ` and its derivative does not
  (`aeval_derivative_ne_zero_of_map_eq_C_mul_minpoly`; the minimal polynomial is irreducible,
  hence separable in characteristic zero);
* a real polynomial changes sign at a simple root: at points close enough to the root on its
  two sides, its values have opposite signs
  (`exists_mul_neg_of_eval_derivative_ne_zero`).
-/

@[expose] public section

namespace PosetLaws.Tools

open Polynomial

/-! ### Clearing denominators -/

/-- A polynomial with rational coefficients has a nonzero integer multiple with integer
coefficients. -/
theorem exists_map_eq_C_mul (f : ℚ[X]) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = C (k : ℚ) * f := by
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors ℤ) f,
    ?_⟩
  rw [hq, zsmul_eq_mul, ← Polynomial.C_eq_intCast]

/-- Finitely many polynomials with rational coefficients have a common positive multiple with
integer coefficients. -/
theorem exists_pos_map_eq_C_mul {n : ℕ} (f : Fin n → ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ q : ℤ[X], q.map (algebraMap ℤ ℚ) = C (d : ℚ) * f i := by
  choose k hk0 q hq using fun i => exists_map_eq_C_mul (f i)
  have hdpos : 0 < ∏ i, (k i).natAbs := Finset.prod_pos fun i _ => Int.natAbs_pos.2 (hk0 i)
  refine ⟨∏ i, (k i).natAbs, hdpos, fun i => ?_⟩
  have hdvd : (k i : ℤ) ∣ ((∏ i, (k i).natAbs : ℕ) : ℤ) := by
    have h1 : (k i).natAbs ∣ ∏ i, (k i).natAbs := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h1)
  obtain ⟨e, he⟩ := hdvd
  have hcast : algebraMap ℤ ℚ e * (k i : ℚ) = ((∏ i, (k i).natAbs : ℕ) : ℚ) := by
    rw [algebraMap_int_eq, eq_intCast]
    have := congrArg (Int.cast (R := ℚ)) he
    rw [Int.cast_natCast, Int.cast_mul] at this
    linarith
  refine ⟨C e * q i, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, hq i, ← mul_assoc, ← Polynomial.C_mul, hcast]

/-! ### Primitive element -/

/-- **Primitive element**: finitely many real algebraic numbers are values of polynomials with
rational coefficients at one real algebraic number. -/
theorem exists_isAlgebraic_forall_exists_aeval_eq {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ θ : ℝ, IsAlgebraic ℚ θ ∧ ∀ i, ∃ f : ℚ[X], aeval θ f = x i := by
  set K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range x)
  have hint : ∀ y ∈ Set.range x, IsIntegral ℚ y := by
    rintro _ ⟨i, rfl⟩
    exact (hx i).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hint
  have : Algebra.IsSeparable ℚ K := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hαalg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  refine ⟨(α : ℝ), IsAlgebraic.algHom K.val hαalg, fun i => ?_⟩
  have hy : (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : K) ∈
      IntermediateField.adjoin ℚ {α} := by
    rw [hα]
    exact IntermediateField.mem_top
  have hmem : (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : K) ∈
      (IntermediateField.adjoin ℚ {α}).toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαalg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨f, hf⟩ := hmem
  refine ⟨f, ?_⟩
  calc aeval (α : ℝ) f = K.val (aeval α f) := Polynomial.aeval_algHom_apply K.val α f
    _ = x i := by
      have hf' : aeval α f = (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : K) := hf
      rw [hf']
      rfl

/-! ### Simple roots -/

/-- An integer polynomial proportional to the minimal polynomial of a real algebraic number `θ`
vanishes at `θ`, and its derivative does not. -/
theorem aeval_derivative_ne_zero_of_map_eq_C_mul_minpoly {θ : ℝ} (hθ : IsAlgebraic ℚ θ)
    {F : ℤ[X]} {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (hF : F.map (algebraMap ℤ ℚ) = C (d₀ : ℚ) * minpoly ℚ θ) :
    aeval θ F = 0 ∧ aeval θ (derivative F) ≠ 0 := by
  have hmin : aeval θ (minpoly ℚ θ) = 0 := minpoly.aeval ℚ θ
  have hsep : (minpoly ℚ θ).Separable := (minpoly.irreducible hθ.isIntegral).separable
  have hder : aeval θ (derivative (minpoly ℚ θ)) ≠ 0 := hsep.aeval_derivative_ne_zero hmin
  constructor
  · rw [← aeval_map_algebraMap ℚ θ F, hF, map_mul, aeval_C, hmin, mul_zero]
  · rw [← aeval_map_algebraMap ℚ θ (derivative F), ← derivative_map, hF, derivative_C_mul,
      map_mul, aeval_C]
    exact mul_ne_zero (by simp [hd₀]) hder

/-- A real polynomial changes sign at a simple root. -/
theorem exists_mul_neg_of_eval_derivative_ne_zero {F : ℝ[X]} {θ : ℝ}
    (h₀ : F.eval θ = 0) (h₁ : (derivative F).eval θ ≠ 0) :
    ∃ δ > 0, ∀ a b : ℝ, θ - δ < a → a < θ → θ < b → b < θ + δ → F.eval a * F.eval b < 0 := by
  obtain ⟨Q, hFQ⟩ : ∃ Q : ℝ[X], (X - C θ) * Q = F :=
    ⟨F /ₘ (X - C θ), mul_divByMonic_eq_iff_isRoot.2 h₀⟩
  subst hFQ
  have hQθ : Q.eval θ ≠ 0 := by
    intro h
    apply h₁
    simp [derivative_mul, derivative_sub, h]
  -- near `θ`, `Q` keeps the sign of `Q θ`
  obtain ⟨δ, hδ, key⟩ := Metric.eventually_nhds_iff.1 <|
    continuousAt_const.eventually_lt (Q.continuous.mul continuous_const).continuousAt
      (mul_self_pos.2 hQθ)
  have key' : ∀ x : ℝ, θ - δ < x → x < θ + δ → 0 < Q.eval x * Q.eval θ := fun x h₁ h₂ =>
    key (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith)
  refine ⟨δ, hδ, fun a b ha1 ha2 hb1 hb2 => ?_⟩
  have hpa := key' a ha1 (by linarith)
  have hpb := key' b (by linarith) hb2
  have hθθ : 0 < Q.eval θ * Q.eval θ := mul_self_pos.2 hQθ
  have hQab : 0 < Q.eval a * Q.eval b := by nlinarith [mul_pos hpa hpb]
  have hneg : (a - θ) * (b - θ) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have hprod : ((X - C θ) * Q).eval a * ((X - C θ) * Q).eval b
      = ((a - θ) * (b - θ)) * (Q.eval a * Q.eval b) := by
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [hprod]
  exact mul_neg_of_neg_of_pos hneg hQab

end PosetLaws.Tools
