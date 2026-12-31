/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Normed.Group.Real
public import Percolation.Tools.Interpolation.FiniteDifference

/-!
# Tensor interpolation on integer boxes

Outline: `GUIDE.md` §1.14.

The interpolation polynomial of a function of `ι → ℤ` at the nodes `{0, …, k - 1}^ι`, and its error
on a box when the pure `k`-th differences of the function are small there.

* `MvPolynomial.tensorInterpolate`: the interpolation polynomial, the sum over the nodes of the
  values times products of univariate Lagrange basis polynomials. Its individual degrees are less
  than `k` (`degreeOf_tensorInterpolate_le`), and its total degree is at most `|ι| (k - 1)`
  (`totalDegree_tensorInterpolate_le`).
* `MvPolynomial.eval_tensorInterpolate`: it agrees with the function at the nodes.
* `MvPolynomial.fwdDiff_iter_eval_eq_zero`: the pure `k`-th difference in the coordinate `i` of a
  polynomial of degree less than `k` in `X i` vanishes.
* `MvPolynomial.abs_sub_eval_tensorInterpolate_le`: if the pure `k`-th differences of `f` are at
  most `E` on a box that contains the nodes, then the error at a point `x` of the box is at most
  `(∏ i, (1 + 2|x i|) ^ k) * E`.
-/

@[expose] public section

open Finset fwdDiff

namespace MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The pure `k`-th forward difference in the coordinate `i` of a polynomial whose degree in `X i`
is less than `k` vanishes. -/
theorem fwdDiff_iter_eval_eq_zero {R : Type*} [CommRing R] {p : MvPolynomial ι R} {i : ι} {k : ℕ}
    (hp : p.degreeOf i < k) : Δ_[Pi.single i (1 : R)]^[k] (fun x => eval x p) = 0 := by
  have hk : 0 < k := (Nat.zero_le _).trans_lt hp
  -- a monomial is a constant times `t ^ (s i)` along the line `t ↦ update x i t`
  have hmono : ∀ s : ι →₀ ℕ, s i < k → ∀ x : ι → R,
      Δ_[Pi.single i (1 : R)]^[k] (fun x => s.prod fun j n => x j ^ n) x = 0 := fun s hs x => by
    have hmap : ∀ t : R, Function.update x i (t + 1) = Function.update x i t + Pi.single i 1 :=
      fun t => funext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simp
        · simp [hj]
    have hline : (fun x : ι → R => s.prod fun j n => x j ^ n) ∘ Function.update x i =
        ((s.erase i).prod fun j n => x j ^ n) • fun t : R => t ^ s i := funext fun t => by
      rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
        ← Finsupp.mul_prod_erase' s i _ fun _ => pow_zero _, Function.update_self]
      congr 1
      exact Finsupp.prod_congr fun j hj => by
        rw [Function.update_of_ne (Finset.mem_erase.1 (Finsupp.support_erase (f := s) ▸ hj)).1]
    have h := congrFun (fwdDiff_iter_comp_of_map_add hmap
      (fun x : ι → R => s.prod fun j n => x j ^ n) k) (x i)
    rw [Function.comp_apply, Function.update_eq_self] at h
    rw [← h, hline, fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt hs, smul_zero,
      Pi.zero_apply]
  have hsum : (fun x => eval x p) =
      ∑ s ∈ p.support, p.coeff s • fun x : ι → R => s.prod fun j n => x j ^ n := by
    ext x
    simp [eval_eq, Finsupp.prod]
  ext x
  rw [hsum, fwdDiff_iter_finsetSum, Finset.sum_apply, Pi.zero_apply]
  refine sum_eq_zero fun s hs => ?_
  rw [fwdDiff_iter_const_smul, Pi.smul_apply, hmono s ((degreeOf_lt_iff hk).1 hp s hs), smul_zero]

omit [Fintype ι] in
/-- The degree in `X i` of a univariate polynomial read in `X j`. -/
theorem degreeOf_toMvPolynomial_le {R : Type*} [CommRing R] (p : Polynomial R) (i j : ι) :
    (p.toMvPolynomial j).degreeOf i ≤ if j = i then p.natDegree else 0 := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim p 0, map_zero, degreeOf_zero]
    exact Nat.zero_le _
  rw [Polynomial.toMvPolynomial, Polynomial.aeval_eq_sum_range]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n hn => ?_)
  rw [smul_eq_C_mul]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  split_ifs with h
  · rw [h, degreeOf_X_self_pow]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  · rw [degreeOf_X_pow_of_ne _ (Ne.symm h)]

omit [Fintype ι] [DecidableEq ι] in
/-- The total degree of a univariate polynomial read in one variable. -/
theorem totalDegree_toMvPolynomial_le {R : Type*} [CommRing R] (p : Polynomial R) (i : ι) :
    (p.toMvPolynomial i).totalDegree ≤ p.natDegree := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim p 0, map_zero, totalDegree_zero]
    exact Nat.zero_le _
  rw [Polynomial.toMvPolynomial, Polynomial.aeval_eq_sum_range]
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)

section Field

variable {K : Type*} [Field K]

/-- The tensor interpolation polynomial of `f` at the nodes `{0, …, k - 1}^ι`. -/
noncomputable def tensorInterpolate (k : ℕ) (f : (ι → ℤ) → K) : MvPolynomial ι K :=
  ∑ x : ι → Fin k, C (f fun i => (x i : ℕ)) *
    ∏ i, (Lagrange.basis univ (fun j : Fin k => ((j : ℕ) : K)) (x i)).toMvPolynomial i

/-- The degree of a basis polynomial at the nodes `0, …, k - 1`. -/
private theorem natDegree_basis_natCast [CharZero K] {k : ℕ} (j : Fin k) :
    (Lagrange.basis univ (fun j : Fin k => ((j : ℕ) : K)) j).natDegree = k - 1 := by
  rw [Lagrange.natDegree_basis (fun i _ j _ h => Fin.ext (Nat.cast_injective h)) (mem_univ j),
    card_univ, Fintype.card_fin]

/-- The degree of the interpolation polynomial in each variable is less than `k`. -/
theorem degreeOf_tensorInterpolate_le [CharZero K] (k : ℕ) (f : (ι → ℤ) → K) (i : ι) :
    (tensorInterpolate k f).degreeOf i ≤ k - 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  refine (sum_le_sum fun j _ => degreeOf_toMvPolynomial_le _ i j).trans_eq ?_
  rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i), natDegree_basis_natCast]

/-- The total degree of the interpolation polynomial is at most `|ι| (k - 1)`. -/
theorem totalDegree_tensorInterpolate_le [CharZero K] (k : ℕ) (f : (ι → ℤ) → K) :
    (tensorInterpolate k f).totalDegree ≤ Fintype.card ι * (k - 1) := by
  refine totalDegree_finsetSum_le fun x _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ =>
    (totalDegree_toMvPolynomial_le _ i).trans_eq (natDegree_basis_natCast _)).trans_eq ?_)
  rw [sum_const, card_univ, smul_eq_mul]

/-- The interpolation polynomial agrees with the function at the nodes. -/
theorem eval_tensorInterpolate [CharZero K] {k : ℕ} (f : (ι → ℤ) → K) {x : ι → ℤ}
    (hx : ∀ i, x i ∈ Set.Ico 0 (k : ℤ)) :
    eval (fun i => (x i : K)) (tensorInterpolate k f) = f x := by
  -- `x` is the node `x'`
  obtain ⟨x', rfl⟩ : ∃ x' : ι → Fin k, x = fun i => ((x' i : ℕ) : ℤ) :=
    ⟨fun i => ⟨(x i).toNat, by have := hx i; simp only [Set.mem_Ico] at this; lia⟩,
      funext fun i => (Int.toNat_of_nonneg (hx i).1).symm⟩
  have hinj : Set.InjOn (fun j : Fin k => ((j : ℕ) : K)) (univ : Finset (Fin k)) :=
    fun i _ j _ h => Fin.ext (Nat.cast_injective h)
  rw [tensorInterpolate, map_sum, Finset.sum_eq_single x' (fun y _ hy => ?_) (by simp)]
  · simp only [map_mul, map_prod, eval_C, eval_toMvPolynomial, Int.cast_natCast]
    rw [prod_eq_one fun i _ => Lagrange.eval_basis_self hinj (mem_univ (x' i)), mul_one]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    simp only [map_mul, map_prod, eval_C, eval_toMvPolynomial, Int.cast_natCast]
    rw [prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne
      (v := fun j : Fin k => ((j : ℕ) : K)) hi (mem_univ (x' i))), mul_zero]

end Field

/-- **The interpolation error on a box.** Let the box `[a, b]` of `ι → ℤ` contain `0` and the nodes
`{0, …, k - 1}^ι`. If the pure `k`-th forward differences of `f` with stencil in the box are at
most `E`, then on the box `f` differs from its interpolation polynomial at the nodes by at most
`(∏ i, (1 + 2|x i|) ^ k) * E`. -/
theorem abs_sub_eval_tensorInterpolate_le {f : (ι → ℤ) → ℝ} {k : ℕ} {a b : ι → ℤ} {E : ℝ}
    (hE : 0 ≤ E) (ha : a ≤ 0) (hb : ∀ i, (k : ℤ) ≤ b i + 1)
    (hdiff : ∀ i, ∀ x ∈ Set.Icc a b, x i + k ≤ b i → |Δ_[Pi.single i 1]^[k] f x| ≤ E)
    {x : ι → ℤ} (hx : x ∈ Set.Icc a b) :
    |f x - eval (fun i => (x i : ℝ)) (tensorInterpolate k f)| ≤
      (∏ i, (1 + 2 * |(x i : ℝ)|) ^ k) * E := by
  set p := tensorInterpolate k f with hp
  -- the pure `k`-th differences of the interpolation polynomial vanish
  have hpoly : ∀ i, Δ_[Pi.single i 1]^[k] (fun x : ι → ℤ => eval (fun i => (x i : ℝ)) p) = 0 :=
    fun i => by
      have hmap : ∀ t : ι → ℤ, (fun j => ((t + Pi.single i 1 : ι → ℤ) j : ℝ)) =
          (fun j => (t j : ℝ)) + Pi.single i 1 := fun t => funext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simp
        · simp [hj]
      refine (fwdDiff_iter_comp_of_map_add hmap (fun x => eval x p) k).trans ?_
      obtain rfl | hk := k.eq_zero_or_pos
      · have : IsEmpty (ι → Fin 0) := ⟨fun x => (x i).elim0⟩
        have h0 : p = 0 := by rw [hp, tensorInterpolate, univ_eq_empty, sum_empty]
        rw [h0]
        exact funext fun x => map_zero _
      · rw [fwdDiff_iter_eval_eq_zero
          ((degreeOf_tensorInterpolate_le k f i).trans_lt (Nat.sub_one_lt hk.ne'))]
        rfl
  have hsub : (fun x : ι → ℤ => f x - eval (fun i => (x i : ℝ)) p) =
      f + (-1 : ℝ) • fun x : ι → ℤ => eval (fun i => (x i : ℝ)) p := by
    ext x
    simp [sub_eq_add_neg]
  refine norm_le_prod_of_norm_fwdDiff_iter_le
    (f := fun x : ι → ℤ => f x - eval (fun i => (x i : ℝ)) p) ha hb (fun y hy => ?_)
    (fun i y hy hyb => ?_) hx
  · rw [hp, eval_tensorInterpolate f hy, sub_self, norm_zero]
    exact hE
  · rw [hsub, fwdDiff_iter_add, fwdDiff_iter_const_smul, hpoly i, smul_zero, add_zero]
    exact hdiff i y hy hyb

end MvPolynomial
