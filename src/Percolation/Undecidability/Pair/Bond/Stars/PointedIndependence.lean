/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Algebra.BlockPolynomial
public import Percolation.Tools.LinearAlgebra.Sampling
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Pointed star readings

A block can be marked by the nonempty open arms of a star. The resulting rational functions
are linearly independent on any product of infinite rate sets in `[0, 1)`. See `GUIDE.md` §10.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Relative weight of a nonempty set of open arms contained in the marked block. -/
noncomputable def starPointedVal (σ : Setoid B) (L : Finset B) (t : B → ℝ) : ℝ :=
  ((∏ i ∈ L, (1 - t i)⁻¹) - 1) / (1 + ∑ K ∈ blockSet σ, ((∏ i ∈ K, (1 - t i)⁻¹) - 1))

/-- Numerator and denominator in the original rate coordinates. -/
theorem starPointedVal_def (σ : Setoid B) (L : Finset B) (t : B → ℝ) :
    starPointedVal σ L t = ((∏ i ∈ L, (1 - t i)⁻¹) - 1) /
      (1 + ∑ K ∈ blockSet σ, ((∏ i ∈ K, (1 - t i)⁻¹) - 1)) := rfl

/-- No arm can mark the empty set. -/
@[simp] theorem starPointedVal_empty (σ : Setoid B) (t : B → ℝ) :
    starPointedVal σ ∅ t = 0 := by simp [starPointedVal]

/-- A star with all rates zero gives no marks. -/
@[simp] theorem starPointedVal_zero (σ : Setoid B) (L : Finset B) :
    starPointedVal σ L 0 = 0 := by simp [starPointedVal]

/-- At the one-block partition the reading is the probability of any open arm. -/
theorem starPointedVal_top [Nonempty B] {t : B → ℝ} (ht : ∀ i, t i ≠ 1) :
    starPointedVal ⊤ univ t = 1 - ∏ i, (1 - t i) := by
  have hn : (∏ i, (1 - t i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i).symm
  rw [starPointedVal, blockSet_top, sum_singleton, prod_inv_distrib, add_sub_cancel,
    sub_div, div_self (inv_ne_zero hn), one_div, inv_inv]

/-- The block sum in reciprocal coordinates is the denominator polynomial. -/
theorem one_add_sum_sub_one_eq_eval_starDenom (σ : Setoid B) (z : B → ℝ) :
    1 + ∑ K ∈ blockSet σ, ((∏ i ∈ K, z i) - 1) = eval z (starDenom σ) := by
  rw [eval_starDenom, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- The reading as a quotient of evaluations at reciprocal closed-arm probabilities. -/
theorem starPointedVal_eq_eval (σ : Setoid B) (L : Finset B) (t : B → ℝ) :
    starPointedVal σ L t = eval (fun i => (1 - t i)⁻¹) (starBlockMono L - 1) /
      eval (fun i => (1 - t i)⁻¹) (starDenom σ) := by
  rw [starPointedVal, one_add_sum_sub_one_eq_eval_starDenom, map_sub, map_one, eval_starBlockMono]

omit [Fintype B] [DecidableEq B] in
/-- The numerator of a pointed reading is nonnegative on the half-open cube. -/
theorem starPointedVal_num_nonneg {t : B → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (K : Finset B) : 0 ≤ (∏ i ∈ K, (1 - t i)⁻¹) - 1 :=
  sub_nonneg.mpr (one_le_prod₀ fun i _ =>
    (one_le_inv₀ (sub_pos.mpr (ht1 i))).mpr (sub_le_self _ (ht0 i)))

/-- On the half-open cube the denominator is at least one. -/
theorem one_le_eval_starDenom {t : B → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (σ : Setoid B) : 1 ≤ eval (fun i => (1 - t i)⁻¹) (starDenom σ) := by
  rw [← one_add_sum_sub_one_eq_eval_starDenom]
  exact le_add_of_nonneg_right (sum_nonneg fun K _ => starPointedVal_num_nonneg ht0 ht1 K)

/-- The denominator of a pointed reading is positive for arm rates in `[0, 1)`. -/
theorem starPointedVal_den_pos {t : B → ℝ} (ht : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1) (σ : Setoid B) :
    0 < 1 + ∑ K ∈ blockSet σ, ((∏ i ∈ K, (1 - t i)⁻¹) - 1) := by
  rw [one_add_sum_sub_one_eq_eval_starDenom]
  exact zero_lt_one.trans_le (one_le_eval_starDenom (fun i => (ht i).1) (fun i => (ht i).2) σ)

/-- The coefficient of a nonconstant squarefree monomial detects blocks. -/
private theorem coeff_block (σ : Setoid B) {L : Finset B} (h : L.Nonempty) :
    (starDenom σ).coeff (blockExp L) = if L ∈ blockSet σ then 1 else 0 := by
  rw [coeff_starDenom, ite_eq_right (mt (blockExp_eq_zero_iff _).mp h.ne_empty), zero_add]
  simp only [blockExp_injective.eq_iff, sum_ite_eq']

private theorem degree_denom (σ : Setoid B) (i : B) : (starDenom σ).degreeOf i = 1 := by
  refine le_antisymm ?_ ?_
  · rw [starDenom]
    refine (degreeOf_add_le _ _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le _) ?_)
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun L _ => ?_)
    rw [starBlockMono_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, blockExp_apply]
    split <;> simp
  · obtain ⟨L, ⟨hL, hi⟩, -⟩ := existsUnique_mem_blockSet σ i
    have hm : blockExp L ∈ (starDenom σ).support := by
      rw [mem_support_iff, coeff_block σ ⟨i, hi⟩, ite_eq_left hL]; exact one_ne_zero
    rw [degreeOf_eq_sup, ← ite_eq_left hi (t := 1) (e := 0), ← blockExp_apply]
    exact Finset.le_sup (f := fun m : B →₀ ℕ => m i) hm

-- Every variable already occurs in the divisor, leaving only a scalar quotient.
private theorem eq_of_denom_dvd {σ : Setoid B} {P : MvPolynomial B ℝ}
    (h : starDenom σ ∣ P) (hd : ∀ i, P.degreeOf i ≤ 1) :
    P = starDenom σ * C (eval (fun _ => 1) P) := by
  obtain ⟨Q, rfl⟩ := h
  have hc : Q = C (Q.coeff 0) := by
    refine vars_eq_empty_iff_eq_C.mp (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    have hQ := mem_vars_iff_degreeOf_ne_zero.mp hi
    have hn : Q ≠ 0 := fun hz => hQ (by rw [hz]; simp)
    have hle := hd i
    rw [degreeOf_mul_eq (starDenom_ne_zero _) hn, degree_denom] at hle
    exact hQ (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hle))
  rw [map_mul, eval_one_starDenom, one_mul, hc, eval_C]

variable [Nonempty B]

private theorem coprime_denoms {σ τ : Setoid B} (hst : σ ≠ τ) :
    IsRelPrime (starDenom σ) (starDenom τ) := by
  have hz {π ρ : Setoid B} (hne : π ≠ ρ) (hn : π ≠ ⊤) :
      IsRelPrime (starDenom π) (starDenom ρ) := by
    apply (irreducible_starDenom ((two_le_card_blockSet_iff _).mpr hn)).isRelPrime_iff_not_dvd.mpr
    intro hd
    have he := eq_of_denom_dvd hd (fun i => (degree_denom ρ i).le)
    rw [eval_one_starDenom, map_one, mul_one] at he
    apply hne
    refine eq_of_blockSet_eq (Finset.ext fun L => ?_)
    by_cases hL : L.Nonempty
    · have hc := congrArg (fun p : MvPolynomial B ℝ => p.coeff (blockExp L)) he
      simp only [coeff_block _ hL] at hc
      split_ifs at hc <;> simp_all only [one_ne_zero, zero_ne_one, iff_self]
    · exact iff_of_false (mt nonempty_of_mem_blockSet hL) (mt nonempty_of_mem_blockSet hL)
  by_cases hσ : σ = ⊤
  · exact (hz hst.symm (hσ ▸ hst.symm)).symm
  exact hz hst hσ

private theorem numerator_zero (P : Setoid B → MvPolynomial B ℝ)
    (hd : ∀ σ i, (P σ).degreeOf i ≤ 1) (h1 : ∀ σ, eval (fun _ => 1) (P σ) = 0)
    (hz : ∑ σ, P σ * ∏ τ ∈ univ.erase σ, starDenom τ = 0) (σ : Setoid B) : P σ = 0 := by
  rw [← add_sum_erase _ _ (mem_univ σ)] at hz
  have hrest : starDenom σ ∣ ∑ π ∈ univ.erase σ, P π * ∏ τ ∈ univ.erase π, starDenom τ :=
    dvd_sum fun π hp => dvd_mul_of_dvd_right
      (dvd_prod_of_mem _ (mem_erase.mpr ⟨(ne_of_mem_erase hp).symm, mem_univ _⟩)) _
  have hc : IsRelPrime (starDenom σ) (∏ τ ∈ univ.erase σ, starDenom τ) :=
    IsRelPrime.prod_right fun _ h => coprime_denoms (ne_of_mem_erase h).symm
  have hdvd := hc.dvd_of_dvd_mul_right ((dvd_add_left hrest).mp (hz ▸ dvd_zero _))
  rw [eq_of_denom_dvd hdvd (hd σ), h1, map_zero, mul_zero]

/-- Pointed readings are independent even on a product of arbitrary infinite rate sets. -/
theorem linearIndependent_starPointedVal {S : B → Set ℝ} (hS : ∀ b, (S b).Infinite)
    (hS₁ : ∀ b, S b ⊆ Set.Ico 0 1) :
    LinearIndependent ℝ
      fun (p : {p : Setoid B × Finset B // p.2 ∈ blockSet p.1}) (t : Set.univ.pi S) =>
        starPointedVal p.val.1 p.val.2 t.val := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c (σ : Setoid B) (L : Finset B) := if h : L ∈ blockSet σ then g ⟨(σ, L), h⟩ else 0
  let P (σ : Setoid B) := ∑ L ∈ blockSet σ, C (c σ L) * (starBlockMono L - 1)
  have hd (σ : Setoid B) (i : B) : (P σ).degreeOf i ≤ 1 := by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun L _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans (max_le ?_ (by simp)))
    rw [starBlockMono_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, blockExp_apply]
    split <;> simp
  have h1 (σ) : eval (fun _ => 1) (P σ) = 0 := by
    simp only [P, map_sum, map_mul, map_sub, map_one, eval_starBlockMono, prod_const_one,
      sub_self, mul_zero, sum_const_zero]
  have hz : ∑ σ, P σ * ∏ τ ∈ univ.erase σ, starDenom τ = 0 := by
    let f : ℝ → ℝ := fun x => (1 - x)⁻¹
    have hfi : Function.Injective f := fun _ _ h => sub_right_injective (inv_injective h)
    refine MvPolynomial.funext_set (fun i => f '' S i) (fun i => (hS i).image hfi.injOn) ?_
    intro z hz
    choose t ht he using fun i => hz i (Set.mem_univ i)
    obtain rfl : (fun i => f (t i)) = z := funext he
    have h := congrFun hg ⟨t, fun i _ => ht i⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    let F (p : Setoid B × Finset B) := c p.1 p.2 * starPointedVal p.1 p.2 t
    have hsum : ∑ σ, ∑ L ∈ blockSet σ, c σ L * starPointedVal σ L t = 0 := by
      let M := univ.filter fun p : Setoid B × Finset B => p.2 ∈ blockSet p.1
      have hm : ∀ p, p ∈ M ↔ p.2 ∈ blockSet p.1 := fun p => by simp [M]
      have heq : ∑ p ∈ M, F p = 0 := by
        rw [sum_subtype M hm]
        exact Eq.trans (sum_congr rfl fun p _ => by rw [show F p.val =
          g p * starPointedVal p.val.1 p.val.2 t from by simp [F, c, p.property]]) h
      simp only [M, sum_filter, Fintype.sum_prod_type, Fintype.sum_ite_mem, F] at heq
      exact heq
    rw [map_sum, map_zero, ← zero_mul (∏ σ : Setoid B, eval (fun i => f (t i)) (starDenom σ)),
      ← hsum, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    have hn := (zero_lt_one.trans_le (one_le_eval_starDenom (fun i => (hS₁ i (ht i)).1)
      (fun i => (hS₁ i (ht i)).2) σ)).ne'
    rw [map_mul, map_prod, ← mul_prod_erase _ _ (mem_univ σ), ← mul_assoc]
    simp only [P, map_sum, map_mul, eval_C, sum_mul, starPointedVal_eq_eval, f, mul_assoc,
      div_mul_cancel₀ _ hn]
  rintro ⟨⟨σ, L⟩, hL⟩
  have h := congrArg (fun p : MvPolynomial B ℝ => p.coeff (blockExp L))
    (numerator_zero P hd h1 hz σ)
  have hn := mt (blockExp_eq_zero_iff L).mp (nonempty_of_mem_blockSet hL).ne_empty
  simpa only [P, coeff_sum, coeff_C_mul, AddMonoidAlgebra.coeff_sub_apply,
    starBlockMono_eq_monomial, coeff_monomial,
    coeff_one, ite_eq_right hn, sub_zero, blockExp_injective.eq_iff, mul_ite, mul_one, mul_zero,
    sum_ite_eq, sum_ite_eq', ite_eq_left hL, c, dite_eq_left hL,
    AddMonoidAlgebra.coeff_zero, zero_apply] using h

end Percolation.BondPair
