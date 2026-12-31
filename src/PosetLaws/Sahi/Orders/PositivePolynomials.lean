/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import PosetLaws.Sahi.Orders.ChainProducts
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Sahi's inequalities of all orders for polynomials with nonnegative coefficients

Let `f₁, …, fₙ` be polynomials with nonnegative coefficients in independent bits. Then
`Eₙ(f₁, …, fₙ) ≥ 0`, where `Eₙ` is Sahi's functional of order `n`
(`sahi_bernWeight_nonneg_of_coeff_nonneg`).

By linearity it is enough to consider products `∏ e ∈ R_j, x_e` of bits
(`sahi_bernWeight_prod_nonneg`). Such a product is the indicator of the event that all bits of `R_j`
are one, and for a single bit the conditions "the bit is one" and "no condition" are nested. So the
theorem on products of chains applies (`sahiSum_prod_inf_nonneg`).

The theorem is due to Sahi. The mathematics is in *Monotone Functions of Independent Bits*, the
chapter on more than three increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube Finset unitInterval PosetLaws.Laws

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {p : κ → ℝ}

/-- The mean of a product of bits is the product of their biases. -/
theorem mean_bernWeight_prod_bitInd (p : κ → ℝ) (R : Finset κ) :
    mean (bernWeight p) (fun x => ∏ e ∈ R, bitInd (x e)) = ∏ e ∈ R, p e := by
  rw [← bernProb_forall_mem, ← bernExp_ite_one, mean_bernWeight]
  refine bernExp_congr p fun x => ?_
  simp only [bitInd, prod_boole]
  congr

/-- Sahi's functional is nonnegative for the functions `∏ e ∈ R j, x_e` of independent bits. -/
theorem sahi_bernWeight_prod_nonneg [Nonempty ι] (hp : IsBias p) (R : ι → Finset κ) :
    0 ≤ sahi (bernWeight p) fun j x => ∏ e ∈ R j, bitInd (x e) := by
  let a : ι → κ → I := fun j e => if e ∈ R j then ⟨p e, hp e⟩ else 1
  refine (sahiSum_prod_inf_nonneg a univ univ_nonempty).trans_eq (sahiSum_congr fun B _ hB => ?_)
  have h1 : ∀ x : κ → Bool, (∏ j ∈ B, fun x : κ → Bool => ∏ e ∈ R j, bitInd (x e)) x =
      ∏ e ∈ B.biUnion R, bitInd (x e) := by
    intro x
    rw [Finset.prod_apply]
    by_cases h : ∀ e ∈ B.biUnion R, x e = true
    · have h1 : ∀ e ∈ B.biUnion R, bitInd (x e) = 1 := fun e he => by rw [h e he, bitInd_true]
      rw [prod_eq_one h1]
      exact prod_eq_one fun j hj => prod_eq_one fun e he => h1 e (mem_biUnion.2 ⟨j, hj, he⟩)
    · push Not at h
      obtain ⟨e, he, hxe⟩ := h
      have h0 : bitInd (x e) = 0 := by rw [Bool.eq_false_iff.2 hxe, bitInd_false]
      obtain ⟨j, hj, hej⟩ := mem_biUnion.1 he
      rw [prod_eq_zero he h0, prod_eq_zero hj (prod_eq_zero hej h0)]
  have h2 : ∀ e, ((B.inf fun j => a j e : I) : ℝ) = if e ∈ B.biUnion R then p e else 1 := by
    intro e
    split_ifs with he
    · obtain ⟨j, hj, hej⟩ := mem_biUnion.1 he
      have : B.inf (fun j => a j e) = ⟨p e, hp e⟩ := by
        refine le_antisymm ((inf_le hj).trans_eq (ite_eq_left hej)) (Finset.le_inf fun k _ => ?_)
        by_cases hk : e ∈ R k
        · exact (ite_eq_left hk).ge
        · exact le_one'.trans_eq (ite_eq_right hk).symm
      rw [this]
    · have : B.inf (fun j => a j e) = 1 := le_antisymm le_one' (Finset.le_inf fun j hj =>
        (ite_eq_right fun h => he (mem_biUnion.2 ⟨j, hj, h⟩)).ge)
      rw [this, Set.Icc.coe_one]
  rw [show (∏ j ∈ B, fun x : κ → Bool => ∏ e ∈ R j, bitInd (x e)) =
    fun x => ∏ e ∈ B.biUnion R, bitInd (x e) from funext h1, mean_bernWeight_prod_bitInd]
  simp only [h2]
  rw [prod_ite_mem, univ_inter]

omit [Fintype κ] [DecidableEq κ] in
/-- A polynomial in bits is a linear combination of products of different bits. -/
theorem eval_bitInd (P : MvPolynomial κ ℝ) (x : κ → Bool) :
    MvPolynomial.eval (fun e => bitInd (x e)) P =
      ∑ d ∈ P.support, P.coeff d * ∏ e ∈ d.support, bitInd (x e) := by
  rw [MvPolynomial.eval_eq]
  refine sum_congr rfl fun d _ => congrArg _ (prod_congr rfl fun e he => ?_)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 he)
  rw [hk]
  cases x e <;> simp

/-- **Polynomials with nonnegative coefficients in independent bits** satisfy Sahi's inequalities of
all orders. -/
theorem sahi_bernWeight_nonneg_of_coeff_nonneg [Nonempty ι] (hp : IsBias p)
    {f : ι → MvPolynomial κ ℝ} (hf : ∀ j d, 0 ≤ (f j).coeff d) :
    0 ≤ sahi (bernWeight p) fun j x => MvPolynomial.eval (fun e => bitInd (x e)) (f j) := by
  have h1 : (fun j x => MvPolynomial.eval (fun e => bitInd (x e)) (f j)) =
      fun j => ∑ d ∈ (f j).support,
        (f j).coeff d • fun x : κ → Bool => ∏ e ∈ d.support, bitInd (x e) := by
    funext j x
    rw [eval_bitInd, Finset.sum_apply]
    rfl
  rw [h1, ← sahiMultilinear_apply, MultilinearMap.map_sum_finset]
  refine sum_nonneg fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  exact mul_nonneg (prod_nonneg fun j _ => hf j _) (sahi_bernWeight_prod_nonneg hp _)

end PosetLaws.Sahi
