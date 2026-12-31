/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Percolation.Undecidability.Syntax.Digits
public import Percolation.Undecidability.Syntax.RatForm.Complexity

/-!
# Determinants and inverse matrices of rational expressions

Outline: `GUIDE.md` §10.15.

A matrix of rational expressions is a function `A : ℕ → ℕ → RatForm V` with a size `n`; only the
entries `A i j` with `i, j < n` are used, and `n` may depend on the input of an algorithm.

* `detForm n A` is the determinant, written as a sum over all functions `{0, …, n - 1} → {0, …,
  n - 1}` with the sign `0` for functions that are not injective. This is not recursive, so it is
  primitive recursive in `n` and `A` at once (`primrec_detForm`).
* `adjForm n A` is the adjugate matrix, whose entries are determinants, and `invForm n A` the
  inverse matrix `(det A)⁻¹ adj A`.
* Values: `eval_detForm`, `eval_adjForm`, `eval_invForm`. The inverse is defined exactly if the
  entries are defined and the determinant is nonzero (`defined_invForm`).
-/

@[expose] public section

open Finset

namespace Percolation

variable {V : Type*}

/-! ### Signs -/

/-- The sign of the function `{0, …, n - 1} → {0, …, n - 1}` with the number `k`: the product of the
signs of `f j - f i` over `i < j < n`. It is `0` if the function is not injective. -/
def digitSign (n k : ℕ) : ℤ :=
  ((List.range n).map fun j =>
    ((List.range j).map fun i => ((digit n k j : ℤ) - digit n k i).sign).prod).prod

private theorem digitSign_eq_prod (n k : ℕ) :
    digitSign n k = ∏ j ∈ range n, ∏ i ∈ range j, ((digit n k j : ℤ) - digit n k i).sign := by
  simp only [digitSign, List.prod_map_range]

/-- The product of the signs of `f j - f i` over `i < j`. -/
private def funSign {n : ℕ} (f : Fin n → Fin n) : ℤ :=
  ∏ j : Fin n, ∏ i ∈ Iio j, (((f j : ℕ) : ℤ) - (f i : ℕ)).sign

private theorem digitSign_eq_funSign {n : ℕ} (k : Fin (n ^ n)) :
    digitSign n k = funSign (finFunctionFinEquiv.symm k) := by
  rw [digitSign_eq_prod, funSign, ← Fin.prod_univ_eq_prod_range (fun j => ∏ i ∈ range j,
    ((digit n k j : ℤ) - digit n k i).sign)]
  refine prod_congr rfl fun j _ => ?_
  refine Eq.symm (prod_bij (fun i _ => (i : ℕ)) (fun i hi => ?_)
    (fun i _ i' _ h => Fin.val_injective h) (fun i hi => ?_) fun i _ => ?_)
  · exact mem_range.2 (Fin.lt_def.1 (mem_Iio.1 hi))
  · have hij := mem_range.1 hi
    exact ⟨⟨i, hij.trans j.isLt⟩, mem_Iio.2 (Fin.lt_def.2 hij), rfl⟩
  · simp only [finFunctionFinEquiv_symm_apply_eq_digit]

private theorem funSign_eq_zero {n : ℕ} {f : Fin n → Fin n} (hf : ¬Function.Injective f) :
    funSign f = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨a, b, hab, hne⟩ := hf
  wlog h : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne))
  refine prod_eq_zero (mem_univ b) (prod_eq_zero (mem_Iio.2 h) ?_)
  rw [hab, sub_self, Int.sign_zero]

private theorem funSign_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : funSign σ = Equiv.Perm.sign σ := by
  rw [σ.sign_eq_prod_prod_Iio, funSign, Units.coe_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Units.coe_prod]
  refine prod_congr rfl fun i hi => ?_
  have hne : (σ i : ℕ) ≠ σ j := fun h =>
    (mem_Iio.1 hi).ne (σ.injective (Fin.ext h))
  split_ifs with h
  · rw [Units.val_one, Int.sign_eq_one_iff_pos]
    have := Fin.lt_def.1 h
    omega
  · rw [Units.val_neg, Units.val_one, Int.sign_eq_neg_one_iff_neg]
    have := fun h' => h (Fin.lt_def.2 h')
    omega

/-- The Leibniz formula as a sum over all functions. -/
private theorem det_eq_sum_funSign {n : ℕ} (M : Fin n → Fin n → ℝ) :
    (Matrix.of M).det = ∑ f : Fin n → Fin n, (funSign f : ℝ) * ∏ i, M i (f i) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine (sum_subset_zero_on_sdiff (subset_univ (univ.map
    ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n), DFunLike.coe_injective⟩))
    (fun f hf => ?_) fun f _ => rfl).symm.trans ?_ |>.symm
  · have hinj : ¬Function.Injective f := fun h => (mem_sdiff.1 hf).2 <| mem_map.2
      ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 h), mem_univ _, rfl⟩
    rw [funSign_eq_zero hinj, Int.cast_zero, zero_mul]
  · rw [sum_map]
    refine sum_congr rfl fun σ _ => ?_
    rw [Function.Embedding.coeFn_mk, funSign_perm]
    rfl

/-! ### Determinants -/

/-- The determinant of the matrix of rational expressions `A i j`, `i, j < n`. -/
def detForm (n : ℕ) (A : ℕ → ℕ → RatForm V) : RatForm V :=
  ((List.range (n ^ n)).map fun k =>
    .const (digitSign n k) * ((List.range n).map fun i => A i (digit n k i)).prod).sum

/-- The entry `(i, j)` of the adjugate of the matrix of rational expressions `A i j`, `i, j < n`:
the determinant of `A` with the row `j` replaced by the unit vector `eᵢ`. -/
def adjForm (n : ℕ) (A : ℕ → ℕ → RatForm V) (i j : ℕ) : RatForm V :=
  detForm n fun a b => if a = j then if b = i then 1 else 0 else A a b

/-- The entry `(i, j)` of the inverse of the matrix of rational expressions `A i j`, `i, j < n`. -/
def invForm (n : ℕ) (A : ℕ → ℕ → RatForm V) (i j : ℕ) : RatForm V :=
  adjForm n A i j / detForm n A

/-- The matrix of the values of the rational expressions `A i j`, `i, j < n`. -/
noncomputable def evalMatrix (n : ℕ) (A : ℕ → ℕ → RatForm V) (μ : V → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  .of fun i j => (A i j).eval μ

section Eval

variable {n : ℕ} {A : ℕ → ℕ → RatForm V} {μ : V → ℝ}

/-- The entries of the matrix of the values. -/
@[simp]
theorem evalMatrix_apply (n : ℕ) (A : ℕ → ℕ → RatForm V) (μ : V → ℝ) (i j : Fin n) :
    evalMatrix n A μ i j = (A i j).eval μ :=
  rfl

/-- The determinant is defined exactly if all entries are defined. -/
@[simp]
theorem defined_detForm :
    (detForm n A).Defined μ ↔ ∀ i < n, ∀ j < n, (A i j).Defined μ := by
  simp only [detForm, RatForm.defined_list_sum, List.forall_mem_map, List.mem_range,
    RatForm.defined_mul, RatForm.defined_const, true_and, RatForm.defined_list_prod]
  refine ⟨fun h i hi j hj => ?_, fun h k _ i hi => h i hi _ (digit_lt (i.zero_le.trans_lt hi) _ _)⟩
  have hz : ∀ i < n, (fun _ => j) i < n := fun _ _ => hj
  simpa only [digit_gridCode hz hi] using h _ (gridCode_lt hz) i hi

/-- **The value of the determinant** of defined entries is the determinant of the values. -/
theorem eval_detForm (h : ∀ i < n, ∀ j < n, (A i j).Defined μ) :
    (detForm n A).eval μ = (evalMatrix n A μ).det := by
  have hd : ∀ k < n ^ n, (RatForm.const (digitSign n k) *
      ((List.range n).map fun i => A i (digit n k i)).prod).Defined μ := fun k _ => by
    simp only [RatForm.defined_mul, RatForm.defined_const, true_and, RatForm.defined_list_prod,
      List.forall_mem_map, List.mem_range]
    exact fun i hi => h i hi _ (digit_lt (i.zero_le.trans_lt hi) _ _)
  rw [detForm, RatForm.eval_sum_range hd, evalMatrix, det_eq_sum_funSign,
    ← finFunctionFinEquiv.symm.sum_comp, sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [RatForm.eval_mul, RatForm.eval_const, RatForm.eval_prod_range, digitSign_eq_funSign,
    prod_range, Rat.cast_intCast]
  rfl

private theorem defined_updateRow (h : ∀ i < n, ∀ j < n, (A i j).Defined μ) (i j : ℕ) :
    ∀ a < n, ∀ b < n,
      (if a = j then if b = i then 1 else 0 else A a b : RatForm V).Defined μ := by
  intro a ha b hb
  split_ifs
  exacts [RatForm.defined_one, RatForm.defined_zero, h a ha b hb]

/-- The entries of the adjugate matrix are defined if the entries of the matrix are. -/
theorem defined_adjForm (h : ∀ i < n, ∀ j < n, (A i j).Defined μ) (i j : ℕ) :
    (adjForm n A i j).Defined μ :=
  defined_detForm.2 (defined_updateRow h i j)

/-- The value of an entry of the adjugate matrix of defined entries. -/
theorem eval_adjForm (h : ∀ i < n, ∀ j < n, (A i j).Defined μ) (i j : Fin n) :
    (adjForm n A i j).eval μ = (evalMatrix n A μ).adjugate i j := by
  rw [adjForm, eval_detForm (defined_updateRow h i j), Matrix.adjugate_apply]
  congr 1
  ext a b
  rw [evalMatrix_apply, Matrix.updateRow_apply]
  simp only [Fin.val_inj, Pi.single_apply]
  split_ifs <;> simp

/-- An entry of the inverse matrix is defined exactly if the entries of the matrix are defined and
its determinant is nonzero. -/
theorem defined_invForm {i j : ℕ} : (invForm n A i j).Defined μ ↔
    (∀ i < n, ∀ j < n, (A i j).Defined μ) ∧ (evalMatrix n A μ).det ≠ 0 := by
  rw [invForm, RatForm.defined_div, defined_detForm]
  refine ⟨fun h => ⟨h.2.1, eval_detForm h.2.1 ▸ h.2.2⟩, fun h => ⟨defined_adjForm h.1 i j, h.1, ?_⟩⟩
  rw [eval_detForm h.1]
  exact h.2

/-- **The value of the inverse matrix** of defined entries is the inverse of the matrix of the
values. -/
theorem eval_invForm (h : ∀ i < n, ∀ j < n, (A i j).Defined μ) (i j : Fin n) :
    (invForm n A i j).eval μ = (evalMatrix n A μ)⁻¹ i j := by
  rw [invForm, RatForm.eval_div, eval_adjForm h, eval_detForm h, Matrix.inv_def, Matrix.smul_apply,
    Ring.inverse_eq_inv', smul_eq_mul, div_eq_inv_mul]

end Eval

section UsesOnly

variable {n : ℕ} {A : ℕ → ℕ → RatForm V} {S : Set V}

/-- The variables of the determinant. -/
theorem usesOnly_detForm (h : ∀ i < n, ∀ j < n, (A i j).UsesOnly S) :
    (detForm n A).UsesOnly S := by
  refine RatForm.usesOnly_list_sum (List.forall_mem_map.2 fun k _ => (RatForm.usesOnly_const _).mul
    (RatForm.usesOnly_list_prod (List.forall_mem_map.2 fun i hi => ?_)))
  have hi := List.mem_range.1 hi
  exact h i hi _ (digit_lt (i.zero_le.trans_lt hi) _ _)

/-- The variables of an entry of the adjugate matrix. -/
theorem usesOnly_adjForm (h : ∀ i < n, ∀ j < n, (A i j).UsesOnly S) (i j : ℕ) :
    (adjForm n A i j).UsesOnly S :=
  usesOnly_detForm fun a ha b hb => by
    split_ifs
    exacts [RatForm.usesOnly_one, RatForm.usesOnly_zero, h a ha b hb]

/-- The variables of an entry of the inverse matrix. -/
theorem usesOnly_invForm (h : ∀ i < n, ∀ j < n, (A i j).UsesOnly S) (i j : ℕ) :
    (invForm n A i j).UsesOnly S :=
  (usesOnly_adjForm h i j).div (usesOnly_detForm h)

end UsesOnly

section Primrec

variable [Primcodable V] {α : Type*} [Primcodable α]

/-- `digitSign` is primitive recursive. -/
@[fun_prop]
theorem primrec_digitSign {n k : α → ℕ} (hn : Primrec n) (hk : Primrec k) :
    Primrec fun x => digitSign (n x) (k x) := by
  unfold digitSign
  primrec

variable {n : α → ℕ} {A : α → ℕ → ℕ → RatForm V}

/-- **The determinant is primitive recursive** in the size and the entries. -/
@[fun_prop]
theorem primrec_detForm (hn : Primrec n) (hA : Primrec fun y : α × ℕ × ℕ => A y.1 y.2.1 y.2.2) :
    Primrec fun x => detForm (n x) (A x) := by
  unfold detForm
  primrec

/-- `adjForm` is primitive recursive. -/
@[fun_prop]
theorem primrec_adjForm {i j : α → ℕ} (hn : Primrec n)
    (hA : Primrec fun y : α × ℕ × ℕ => A y.1 y.2.1 y.2.2) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => adjForm (n x) (A x) (i x) (j x) := by
  unfold adjForm
  primrec

/-- The entries of the inverse matrix are primitive recursive in the size, the entries of the
matrix, and the position. -/
@[fun_prop]
theorem primrec_invForm {i j : α → ℕ} (hn : Primrec n)
    (hA : Primrec fun y : α × ℕ × ℕ => A y.1 y.2.1 y.2.2) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => invForm (n x) (A x) (i x) (j x) := by
  unfold invForm
  primrec

end Primrec

end Percolation
