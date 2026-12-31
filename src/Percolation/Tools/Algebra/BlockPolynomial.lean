/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Percolation.Tools.Order.Blocks

/-!
# Multiaffine block polynomials

See `GUIDE.md` §10. Separating a variable from one block leaves a polynomial with a
nonzero constant coefficient, coprime to the remaining monomial of that block.
-/

@[expose] public section

open Finset MvPolynomial

namespace Percolation

section BlockExp

variable {S : Type*}

/-- Indicator exponent vector `∑ i ∈ L, single i 1 : S →₀ ℕ` of a finset `L`. -/
noncomputable def blockExp (L : Finset S) : S →₀ ℕ :=
  ∑ i ∈ L, Finsupp.single i 1

/-- Coordinate of `blockExp L` at `i`. -/
theorem blockExp_apply [DecidableEq S] (L : Finset S) (i : S) :
    blockExp L i = if i ∈ L then 1 else 0 := by
  rw [blockExp]
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, Finsupp.single_apply, ih]
    by_cases hia : i = a
    · subst hia; simp [ha]
    · simp [hia]

/-- Support of `blockExp L` is `L`. -/
theorem support_blockExp (L : Finset S) : (blockExp L).support = L := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, blockExp_apply]
  split_ifs with h <;> simp [h]

/-- `blockExp L = 0` iff `L = ∅`. -/
theorem blockExp_eq_zero_iff (L : Finset S) : blockExp L = 0 ↔ L = ∅ := by
  rw [← Finsupp.support_eq_empty, support_blockExp]

/-- `blockExp` is injective. -/
theorem blockExp_injective : Function.Injective (blockExp (S := S)) := fun L₁ L₂ h => by
  have := congrArg Finsupp.support h
  simpa only [support_blockExp] using this

/-- The multiaffine block monomial `∏ i ∈ L, X i` in `MvPolynomial S ℝ`. -/
noncomputable def starBlockMono (L : Finset S) : MvPolynomial S ℝ :=
  ∏ i ∈ L, MvPolynomial.X i

/-- `starBlockMono L` equals `monomial (blockExp L) 1`. -/
theorem starBlockMono_eq_monomial (L : Finset S) :
    starBlockMono L = MvPolynomial.monomial (blockExp L) (1 : ℝ) := by
  classical
  rw [starBlockMono, blockExp]
  induction L using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Evaluation of `starBlockMono L`. -/
theorem eval_starBlockMono (L : Finset S) (z : S → ℝ) :
    MvPolynomial.eval z (starBlockMono L) = ∏ i ∈ L, z i := by
  rw [starBlockMono, map_prod]; simp

end BlockExp

section Polynomials

variable {S : Type*} [Fintype S] [DecidableEq S]
/-- The star denominator polynomial `D_σ = 1 - |σ| + ∑_{L ∈ σ} ∏_{i ∈ L} X_i`. -/
noncomputable def starDenom (σ : Setoid S) : MvPolynomial S ℝ :=
  MvPolynomial.C (1 - ((blockSet σ).card : ℝ)) + ∑ L ∈ blockSet σ, starBlockMono L

/-- Evaluation of `starDenom σ`. -/
theorem eval_starDenom (σ : Setoid S) (z : S → ℝ) :
    MvPolynomial.eval z (starDenom σ) =
      1 - ((blockSet σ).card : ℝ) + ∑ L ∈ blockSet σ, ∏ i ∈ L, z i := by
  simp only [starDenom, map_add, MvPolynomial.eval_C, map_sum, eval_starBlockMono]

/-- Evaluating `starDenom σ` at the all-ones vector gives `1`. -/
theorem eval_one_starDenom (σ : Setoid S) :
    MvPolynomial.eval (fun _ : S => (1 : ℝ)) (starDenom σ) = 1 := by
  rw [eval_starDenom]
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- `starDenom σ` is nonzero. -/
theorem starDenom_ne_zero (σ : Setoid S) : starDenom σ ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval fun _ : S => (1 : ℝ)) h
  rw [eval_one_starDenom, map_zero] at this
  exact one_ne_zero this

/-- For nonempty `S`, `starDenom ⊤ = ∏ i : S, X i`. -/
theorem starDenom_top [Nonempty S] :
    starDenom (⊤ : Setoid S) = ∏ i : S, MvPolynomial.X i := by
  rw [starDenom, blockSet_top, Finset.card_singleton, Finset.sum_singleton]
  simp [starBlockMono]

/-- Exact coefficients of `starDenom σ`. -/
theorem coeff_starDenom (σ : Setoid S) (m : S →₀ ℕ) :
    (starDenom σ).coeff m =
      (if m = 0 then (1 - ((blockSet σ).card : ℝ)) else 0) +
      ∑ L ∈ blockSet σ, if blockExp L = m then (1 : ℝ) else 0 := by
  rw [starDenom, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C,
    MvPolynomial.coeff_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hm : m = 0 <;> simp [hm]
  · refine Finset.sum_congr rfl fun L _ => ?_
    rw [starBlockMono_eq_monomial, MvPolynomial.coeff_monomial]
    simp only [eq_comm]

/-- Constant coefficient of `starDenom σ` is `1 - |σ|`. -/
theorem constantCoeff_starDenom (σ : Setoid S) :
    MvPolynomial.constantCoeff (starDenom σ) = 1 - ((blockSet σ).card : ℝ) := by
  rw [MvPolynomial.constantCoeff_eq, coeff_starDenom]
  simp only [↓reduceIte]
  have hz : ∑ L ∈ blockSet σ, (if blockExp L = 0 then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun L hL => by
      have hne : blockExp L ≠ 0 := by
        rw [Ne, blockExp_eq_zero_iff]; exact (nonempty_of_mem_blockSet hL).ne_empty
      simp [hne]
  rw [hz, add_zero]

/-- With at least two blocks the denominator is irreducible. -/
theorem irreducible_starDenom {σ : Setoid S} (hcard : 2 ≤ (blockSet σ).card) :
    Irreducible (starDenom σ) := by
  obtain ⟨L, hL⟩ := Finset.card_pos.1 (by omega : 0 < (blockSet σ).card)
  obtain ⟨i, hi⟩ := nonempty_of_mem_blockSet hL
  set f : MvPolynomial S ℝ := ∏ j ∈ L.erase i, X j
  set g : MvPolynomial S ℝ :=
    C (1 - ((blockSet σ).card : ℝ)) + ∑ K ∈ (blockSet σ).erase L, starBlockMono K
  have hD : starDenom σ = f * X i + g := by
    rw [starDenom, ← Finset.add_sum_erase _ _ hL, starBlockMono, ← Finset.prod_erase_mul _ _ hi]
    ring
  have hfm : f = monomial (blockExp (L.erase i)) 1 := starBlockMono_eq_monomial _
  have hmono (K : Finset S) : (starBlockMono K).vars ⊆ K := by
    rw [starBlockMono_eq_monomial, vars_monomial one_ne_zero, support_blockExp]
  have hg0 : constantCoeff g ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (blockSet σ).card := Nat.ofNat_le_cast.2 hcard
    have : constantCoeff g = 1 - ((blockSet σ).card : ℝ) := by
      simp only [g, map_add, constantCoeff_C, map_sum, starBlockMono, map_prod, constantCoeff_X]
      rw [Finset.sum_eq_zero, add_zero]
      exact fun K hK => Finset.prod_eq_zero_iff.2
        ⟨_, (nonempty_of_mem_blockSet (Finset.mem_of_mem_erase hK)).choose_spec, rfl⟩
    rw [this]; linarith
  rw [hD]
  refine irreducible_mul_X_add f g i (hfm ▸ by simp) (fun h => ?_) (fun h => ?_) ?_
  · exact Finset.notMem_erase i L (hmono _ h)
  · rcases Finset.mem_union.1 (vars_add_subset _ _ h) with h | h
    · rw [vars_C] at h; exact absurd h (Finset.notMem_empty _)
    · obtain ⟨K, hK, hiK⟩ := Finset.mem_biUnion.1 (vars_sum_subset _ _ h)
      exact Finset.ne_of_mem_erase hK
        (eq_of_mem_blockSet_of_mem (Finset.mem_of_mem_erase hK) hL (hmono K hiK) hi)
  · intro d hdf hdg
    obtain ⟨m, b, -, hb, rfl⟩ := (dvd_monomial_iff_exists one_ne_zero).1 (hfm ▸ hdf)
    have hm : m = 0 := by
      by_contra hm
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hm
      obtain ⟨q, hq⟩ := (X_dvd_monomial.2 (.inr hj)).trans hdg
      exact hg0 (by rw [hq, map_mul, constantCoeff_X, zero_mul])
    subst hm
    exact (isUnit_of_dvd_one hb).map C
end Polynomials

end Percolation
