/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.RingTheory.MvPolynomial.SignProduct
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The weighted total degree under ring operations and substitution

For weights `w : σ → ℕ`, Mathlib's `MvPolynomial.weightedTotalDegree w p` is the largest weight
`∑ m i * w i` of a monomial `m` of `p`. This file proves its basic bounds (a sum has weighted
degree at most the maximum, a product at most the sum, and so on) and two transfer statements:

* the total degree of a substitution `aeval f p` is at most the weighted degree of `p` with the
  weights `deg (f i)` (`MvPolynomial.totalDegree_aeval_le_weightedTotalDegree`);
* squaring the variables of a set `s` (`MvPolynomial.squareVars s`) turns weights `2 w i` on `s`
  into weights `w i` (`MvPolynomial.weightedTotalDegree_le_weightedTotalDegree_squareVars`).

Together they bound the degree of a polynomial that is only known through the polynomial obtained
from it by squaring some variables, such as the relation-combining polynomial of Matijasevič and
Robinson (`Dioph.totalDegree_aeval_relationCombiningPoly_le`).
-/

@[expose] public section

open Finset Finsupp

namespace MvPolynomial

variable {σ τ R : Type*}

section CommSemiring

variable [CommSemiring R] (w : σ → ℕ)

/-- The weighted degree of a sum is at most the maximum of the weighted degrees. -/
theorem weightedTotalDegree_add_le (p q : MvPolynomial σ R) :
    weightedTotalDegree w (p + q) ≤ max (weightedTotalDegree w p) (weightedTotalDegree w q) := by
  classical
  calc (p + q).support.sup (weight w) ≤ (p.support ∪ q.support).sup (weight w) :=
        sup_mono support_add
    _ = _ := sup_union

/-- The weighted degree of a product is at most the sum of the weighted degrees. -/
theorem weightedTotalDegree_mul_le (p q : MvPolynomial σ R) :
    weightedTotalDegree w (p * q) ≤ weightedTotalDegree w p + weightedTotalDegree w q := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hm)
  rw [map_add]
  exact add_le_add (le_weightedTotalDegree w ha) (le_weightedTotalDegree w hb)

/-- Constants have weighted degree `0`. -/
theorem weightedTotalDegree_C (a : R) : weightedTotalDegree w (C a : MvPolynomial σ R) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  rw [support_C] at hm
  split_ifs at hm
  · simp at hm
  · rw [Finset.mem_singleton.1 hm, map_zero]

/-- The polynomial `1` has weighted degree `0`. -/
theorem weightedTotalDegree_one_right : weightedTotalDegree w (1 : MvPolynomial σ R) = 0 :=
  weightedTotalDegree_C w 1

/-- A variable has weighted degree at most its weight. -/
theorem weightedTotalDegree_X_le (i : σ) :
    weightedTotalDegree w (X i : MvPolynomial σ R) ≤ w i := by
  classical
  refine Finset.sup_le fun m hm => ?_
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (X i : MvPolynomial σ R) 0, support_zero] at hm
    simp at hm
  · rw [support_X, Finset.mem_singleton] at hm
    rw [hm, weight_single, one_smul]

/-- The weighted degree of an `n`-th power is at most `n` times the weighted degree. -/
theorem weightedTotalDegree_pow_le (p : MvPolynomial σ R) (n : ℕ) :
    weightedTotalDegree w (p ^ n) ≤ n * weightedTotalDegree w p := by
  induction n with
  | zero => simp [weightedTotalDegree_one_right]
  | succ n ih =>
    rw [pow_succ, add_one_mul]
    exact (weightedTotalDegree_mul_le w _ _).trans (by omega)

/-- A sum of polynomials of weighted degree at most `d` has weighted degree at most `d`. -/
theorem weightedTotalDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) {d : ℕ}
    (h : ∀ i ∈ s, weightedTotalDegree w (f i) ≤ d) : weightedTotalDegree w (∑ i ∈ s, f i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (weightedTotalDegree_add_le w _ _).trans
      (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

/-- The weighted degree of a finite product is at most the sum of bounds of the factors. -/
theorem weightedTotalDegree_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R)
    {d : ι → ℕ} (h : ∀ i ∈ s, weightedTotalDegree w (f i) ≤ d i) :
    weightedTotalDegree w (∏ i ∈ s, f i) ≤ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedTotalDegree_one_right]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (weightedTotalDegree_mul_le w _ _).trans
      (add_le_add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

/-- **Degree of a substitution.** If every `f i` has total degree at most `d i`, then `aeval f p`
has total degree at most the weighted total degree of `p` with the weights `d`. -/
theorem totalDegree_aeval_le_weightedTotalDegree (f : σ → MvPolynomial τ R) (d : σ → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ weightedTotalDegree d p := by
  classical
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_weightedTotalDegree d hm)
  rw [weight_apply, Finsupp.sum]
  exact sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by rw [smul_eq_mul]; gcongr; exact hf i)

end CommSemiring

section CommRing

variable [CommRing R] (w : σ → ℕ)

/-- Negation does not change the weighted degree. -/
theorem weightedTotalDegree_neg (p : MvPolynomial σ R) :
    weightedTotalDegree w (-p) = weightedTotalDegree w p := by
  have h : (-p).support = p.support := by ext; simp
  rw [weightedTotalDegree, weightedTotalDegree, h]

/-- The weighted degree of a difference is at most the maximum of the weighted degrees. -/
theorem weightedTotalDegree_sub_le (p q : MvPolynomial σ R) :
    weightedTotalDegree w (p - q) ≤ max (weightedTotalDegree w p) (weightedTotalDegree w q) := by
  rw [sub_eq_add_neg, ← weightedTotalDegree_neg w q]
  exact weightedTotalDegree_add_le w _ _

/-! ### Squaring some variables -/

variable (s : Set σ) [DecidablePred (· ∈ s)]

/-- The exponent vector of a monomial after `squareVars s`: doubled on `s`. -/
noncomputable def doubleOn (m : σ →₀ ℕ) : σ →₀ ℕ := m + m.filter (· ∈ s)

/-- The entries of `doubleOn s m`. -/
theorem doubleOn_apply (m : σ →₀ ℕ) (i : σ) : doubleOn s m i = if i ∈ s then 2 * m i else m i := by
  simp only [doubleOn, add_apply, Finsupp.filter_apply]
  split_ifs <;> ring

/-- Doubling exponents does not change the support. -/
theorem support_doubleOn (m : σ →₀ ℕ) : (doubleOn s m).support = m.support := by
  ext i
  simp only [Finsupp.mem_support_iff, doubleOn_apply]
  split_ifs <;> omega

/-- Doubling the exponents on `s` is injective. -/
theorem doubleOn_injective : Function.Injective (doubleOn s) := by
  intro m n h
  ext i
  have := congrArg (· i) h
  simp only [doubleOn_apply] at this
  split_ifs at this <;> omega

/-- Squaring the variables of `s` doubles their exponents in a monomial. -/
theorem squareVars_monomial (m : σ →₀ ℕ) (c : R) :
    squareVars s (monomial m c) = monomial (doubleOn s m) c := by
  classical
  rw [squareVars, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq, Finsupp.prod,
    Finsupp.prod, support_doubleOn]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [doubleOn_apply]
  split_ifs <;> simp [← pow_mul]

/-- Squaring variables keeps the coefficients, at the doubled exponents. -/
theorem coeff_doubleOn_squareVars (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (squareVars s p).coeff (doubleOn s m) = p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [squareVars_monomial, coeff_sum, coeff_monomial, (doubleOn_injective s).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

/-- The weight of doubled exponents is the weight with doubled weights. -/
theorem weight_doubleOn (w' : σ → ℕ) (m : σ →₀ ℕ) :
    weight w' (doubleOn s m) = weight (fun i => if i ∈ s then 2 * w' i else w' i) m := by
  rw [weight_apply, weight_apply, Finsupp.sum, Finsupp.sum, support_doubleOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [doubleOn_apply, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

/-- **Squaring variables halves weights.** If the weights `w` are `2 w'` on `s` and `w'` off `s`,
the weighted total degree of `p` with weights `w` is at most that of `squareVars s p` with
weights `w'`. -/
theorem weightedTotalDegree_le_weightedTotalDegree_squareVars (w' : σ → ℕ)
    (p : MvPolynomial σ R) :
    weightedTotalDegree (fun i => if i ∈ s then 2 * w' i else w' i) p ≤
      weightedTotalDegree w' (squareVars s p) := by
  refine Finset.sup_le fun m hm => ?_
  rw [← weight_doubleOn]
  refine le_weightedTotalDegree w' ?_
  rw [mem_support_iff, coeff_doubleOn_squareVars]
  exact mem_support_iff.1 hm

end CommRing

end MvPolynomial
