/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Analysis.MvPolynomial
public import PosetLaws.Undecidability.Compactness.Statements
public import PosetLaws.Laws.Reading

/-!
# The objective is Lipschitz in total variation

A rational polynomial `f` in the atom masses of a law on a finite poset `P` is Lipschitz in total
variation on `U(P)`, with the explicit constant `2 ∑ₛ |cₛ| deg(s)`
(`abs_aeval_sub_aeval_le_tvDist`). The laws of `U(P)` have masses in `[0,1]`, so this is the
`ℓ¹` bound of `MvPolynomial.abs_eval_sub_eval_le`, and the `ℓ¹` distance is twice the total
variation. In particular the constant is a nonnegative rational (`exists_tvLipschitz_aeval`):
this is the hypothesis `|F μ - F ν| ≤ B TV(μ, ν)` of the cap modulus (`capMax_sub_capMax_le`).

Outline: GUIDE.md §11.9.
-/

@[expose] public section

open Set Finset PosetLaws.Laws

namespace PosetLaws.Undecidability

variable {P : Type*} [PartialOrder P] [Fintype P] [MeasurableSpace P]

/-- **A rational polynomial in the atom masses is Lipschitz in total variation on `U(P)`**, with
the constant `2 ∑ₛ |cₛ| deg(s)`. -/
theorem abs_aeval_sub_aeval_le_tvDist (f : MvPolynomial P ℚ) {μ ν : P → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws P)) (hν : ν ∈ closure (finiteImageLaws P)) :
    |MvPolynomial.aeval μ f - MvPolynomial.aeval ν f| ≤
      ((2 * ∑ s ∈ f.support, |f.coeff s| * s.degree : ℚ) : ℝ) * tvDist μ ν := by
  have hμI : ∀ i, μ i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨nonneg_of_mem_closure hμ i, le_one_of_mem_closure hμ i⟩
  have hνI : ∀ i, ν i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨nonneg_of_mem_closure hν i, le_one_of_mem_closure hν i⟩
  have hae : ∀ ρ : P → ℝ, MvPolynomial.aeval ρ f
      = MvPolynomial.eval ρ (MvPolynomial.map (algebraMap ℚ ℝ) f) := fun ρ => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  have hsupp : (MvPolynomial.map (algebraMap ℚ ℝ) f).support = f.support :=
    MvPolynomial.support_map_of_injective f (algebraMap ℚ ℝ).injective
  have hcoeff : ∀ s, (MvPolynomial.map (algebraMap ℚ ℝ) f).coeff s = ((f.coeff s : ℚ) : ℝ) :=
    fun s => by rw [MvPolynomial.coeff_map]; simp
  have hb := MvPolynomial.abs_eval_sub_eval_le (MvPolynomial.map (algebraMap ℚ ℝ) f) hμI hνI
  rw [hsupp] at hb
  simp only [hcoeff] at hb
  rw [hae μ, hae ν, tvDist]
  push_cast at hb ⊢
  linarith

/-- A rational polynomial in the atom masses is Lipschitz in total variation on `U(P)`, with a
nonnegative rational constant. -/
theorem exists_tvLipschitz_aeval (f : MvPolynomial P ℚ) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ μ ∈ closure (finiteImageLaws P), ∀ ν ∈ closure (finiteImageLaws P),
      |MvPolynomial.aeval μ f - MvPolynomial.aeval ν f| ≤ B * tvDist μ ν :=
  ⟨_, mul_nonneg zero_le_two (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)),
    fun _ hμ _ hν => abs_aeval_sub_aeval_le_tvDist f hμ hν⟩

end PosetLaws.Undecidability
