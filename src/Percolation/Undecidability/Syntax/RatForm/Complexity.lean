/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Syntax.RatForm

/-!
# Degrees, variables and computability of rational expressions

Outline: `GUIDE.md` §10.15.

For each operation on rational expressions (`RatForm`) this file gives

* a bound for the degree, `RatForm.degree`, which does not involve the coefficients;
* the variables that occur: `RatForm.UsesOnly S` says that all of them lie in `S`;
* primitive recursiveness, in the form used by the tactic `primrec`.
-/

@[expose] public section

open PosetLaws

namespace Percolation

namespace RatForm

variable {V : Type*}

/-! ### Degrees -/

section Degree

/-- The degree of a rational expression: the larger of the degrees of the numerator and the
denominator. -/
def degree (a : RatForm V) : ℕ :=
  max a.num.degree a.den.degree

variable (a b : RatForm V)

/-- The degree of the numerator is at most the degree of the expression. -/
theorem num_degree_le : a.num.degree ≤ a.degree :=
  le_max_left _ _

/-- The degree of the denominator is at most the degree of the expression. -/
theorem den_degree_le : a.den.degree ≤ a.degree :=
  le_max_right _ _

/-- The degree of a constant. -/
@[simp]
theorem degree_const (c : ℚ) : (const c : RatForm V).degree = 0 :=
  rfl

/-- The degree of `0`. -/
@[simp]
theorem degree_zero : (0 : RatForm V).degree = 0 :=
  rfl

/-- The degree of `1`. -/
@[simp]
theorem degree_one : (1 : RatForm V).degree = 0 :=
  rfl

/-- The degree of a variable. -/
@[simp]
theorem degree_var (v : V) : (var v).degree = 1 :=
  rfl

/-- The degree of an opposite. -/
@[simp]
theorem degree_neg : (-a).degree = a.degree := by
  simp [degree, neg_def]

private theorem degree_mul_poly_le {Q Q' : PolyList V} {m n : ℕ} (hQ : Q.degree ≤ m)
    (hQ' : Q'.degree ≤ n) : (Q.mul Q').degree ≤ m + n :=
  (PolyList.degree_mul_le _ _).trans (add_le_add hQ hQ')

/-- A bound for the degree of a sum. -/
theorem degree_add_le : (a + b).degree ≤ a.degree + b.degree := by
  rw [degree, add_def, PolyList.degree_append, max_le_iff, max_le_iff]
  refine ⟨⟨degree_mul_poly_le a.num_degree_le b.den_degree_le, ?_⟩,
    degree_mul_poly_le a.den_degree_le b.den_degree_le⟩
  rw [add_comm]
  exact degree_mul_poly_le b.num_degree_le a.den_degree_le

/-- A bound for the degree of a difference. -/
theorem degree_sub_le : (a - b).degree ≤ a.degree + b.degree := by
  simpa [sub_def] using degree_add_le a (-b)

/-- A bound for the degree of a product. -/
theorem degree_mul_le : (a * b).degree ≤ a.degree + b.degree :=
  max_le (degree_mul_poly_le a.num_degree_le b.num_degree_le)
    (degree_mul_poly_le a.den_degree_le b.den_degree_le)

/-- A bound for the degree of an inverse. -/
theorem degree_inv_le : a⁻¹.degree ≤ 2 * a.degree := by
  rw [two_mul]
  exact max_le (degree_mul_poly_le a.den_degree_le a.den_degree_le)
    (degree_mul_poly_le a.num_degree_le a.den_degree_le)

/-- A bound for the degree of a quotient. -/
theorem degree_div_le : (a / b).degree ≤ a.degree + 2 * b.degree :=
  (degree_mul_le _ _).trans (Nat.add_le_add_left b.degree_inv_le _)

/-- A bound for the degree of a power. -/
theorem degree_pow_le (n : ℕ) : (a ^ n).degree ≤ n * a.degree :=
  max_le ((PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left _ a.num_degree_le))
    ((PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left _ a.den_degree_le))

/-- A bound for the degree of the sum of a list. -/
theorem degree_list_sum_le (l : List (RatForm V)) : l.sum.degree ≤ (l.map degree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (degree_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A bound for the degree of the product of a list. -/
theorem degree_list_prod_le (l : List (RatForm V)) : l.prod.degree ≤ (l.map degree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (degree_mul_le _ _).trans (Nat.add_le_add_left ih _)

variable {n D : ℕ} {f : ℕ → RatForm V}

private theorem sum_map_degree_range_le (h : ∀ i < n, (f i).degree ≤ D) :
    (((List.range n).map f).map degree).sum ≤ n * D := by
  refine (List.sum_le_length_nsmul _ D fun m hm => ?_).trans_eq (by simp)
  simp only [List.map_map, List.mem_map, List.mem_range] at hm
  obtain ⟨i, hi, rfl⟩ := hm
  exact h i hi

/-- A sum of `n` expressions of degree at most `D` has degree at most `n D`. -/
theorem degree_sum_range_le (h : ∀ i < n, (f i).degree ≤ D) :
    ((List.range n).map f).sum.degree ≤ n * D :=
  (degree_list_sum_le _).trans (sum_map_degree_range_le h)

end Degree

/-! ### Variables -/

section UsesOnly

/-- Every variable that occurs in the rational expression `a` lies in `S`. -/
def UsesOnly (S : Set V) (a : RatForm V) : Prop :=
  a.num.UsesOnly S ∧ a.den.UsesOnly S

variable {S : Set V} {a b : RatForm V}

/-- The variables of a constant. -/
theorem usesOnly_const (c : ℚ) : UsesOnly S (const c) :=
  ⟨PolyList.usesOnly_const _, PolyList.usesOnly_const _⟩

/-- The variables of `0`. -/
theorem usesOnly_zero : UsesOnly S 0 :=
  usesOnly_const 0

/-- The variables of `1`. -/
theorem usesOnly_one : UsesOnly S 1 :=
  usesOnly_const 1

/-- The variables of a variable. -/
theorem usesOnly_var {v : V} (hv : v ∈ S) : UsesOnly S (var v) :=
  ⟨PolyList.usesOnly_var hv, PolyList.usesOnly_const _⟩

/-- Enlarging the set of variables. -/
theorem UsesOnly.mono {S' : Set V} (h : UsesOnly S a) (hS : S ⊆ S') : UsesOnly S' a :=
  ⟨h.1.mono hS, h.2.mono hS⟩

/-- The variables of an opposite. -/
theorem UsesOnly.neg (h : UsesOnly S a) : UsesOnly S (-a) :=
  ⟨h.1.smul _, h.2⟩

/-- The variables of a sum. -/
theorem UsesOnly.add (ha : UsesOnly S a) (hb : UsesOnly S b) : UsesOnly S (a + b) :=
  ⟨(ha.1.mul hb.2).append (hb.1.mul ha.2), ha.2.mul hb.2⟩

/-- The variables of a difference. -/
theorem UsesOnly.sub (ha : UsesOnly S a) (hb : UsesOnly S b) : UsesOnly S (a - b) :=
  ha.add hb.neg

/-- The variables of a product. -/
theorem UsesOnly.mul (ha : UsesOnly S a) (hb : UsesOnly S b) : UsesOnly S (a * b) :=
  ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩

/-- The variables of an inverse. -/
theorem UsesOnly.inv (ha : UsesOnly S a) : UsesOnly S a⁻¹ :=
  ⟨ha.2.mul ha.2, ha.1.mul ha.2⟩

/-- The variables of a quotient. -/
theorem UsesOnly.div (ha : UsesOnly S a) (hb : UsesOnly S b) : UsesOnly S (a / b) :=
  ha.mul hb.inv

/-- The variables of a power. -/
theorem UsesOnly.pow (ha : UsesOnly S a) (n : ℕ) : UsesOnly S (a ^ n) :=
  ⟨ha.1.pow n, ha.2.pow n⟩

/-- The variables of the sum of a list. -/
theorem usesOnly_list_sum {l : List (RatForm V)} (h : ∀ a ∈ l, UsesOnly S a) :
    UsesOnly S l.sum := by
  induction l with
  | nil => exact usesOnly_zero
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.add (ih h.2)

/-- The variables of the product of a list. -/
theorem usesOnly_list_prod {l : List (RatForm V)} (h : ∀ a ∈ l, UsesOnly S a) :
    UsesOnly S l.prod := by
  induction l with
  | nil => exact usesOnly_one
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

/-- The value of a rational expression depends only on the values of its variables. -/
theorem UsesOnly.eval_congr (h : UsesOnly S a) {μ ν : V → ℝ} (hμ : ∀ v ∈ S, μ v = ν v) :
    a.eval μ = a.eval ν := by
  rw [eval, eval, h.1.eval_congr hμ, h.2.eval_congr hμ]

end UsesOnly

/-! ### Computability -/

section Primrec

variable [Primcodable V] {α : Type*} [Primcodable α]

/-- A rational expression as the pair of its numerator and its denominator. -/
def equivProd : RatForm V ≃ PolyList V × PolyList V where
  toFun a := (a.num, a.den)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (RatForm V) :=
  Primcodable.ofEquiv _ equivProd

/-- `num` is primitive recursive. -/
@[fun_prop]
theorem primrec_num {a : α → RatForm V} (ha : Primrec a) : Primrec fun x => (a x).num :=
  Primrec.fst.comp (Primrec.of_equiv.comp ha)

/-- `den` is primitive recursive. -/
@[fun_prop]
theorem primrec_den {a : α → RatForm V} (ha : Primrec a) : Primrec fun x => (a x).den :=
  Primrec.snd.comp (Primrec.of_equiv.comp ha)

/-- `mk` is primitive recursive. -/
@[fun_prop]
theorem primrec_mk {N M : α → PolyList V} (hN : Primrec N) (hM : Primrec M) :
    Primrec fun x => RatForm.mk (N x) (M x) :=
  Primrec.of_equiv_symm.comp (hN.pair hM)

variable {a b : α → RatForm V}

/-- `const` is primitive recursive. -/
@[fun_prop]
theorem primrec_const {c : α → ℚ} (hc : Primrec c) :
    Primrec fun x => (const (c x) : RatForm V) := by
  unfold const
  primrec

/-- `var` is primitive recursive. -/
@[fun_prop]
theorem primrec_var {v : α → V} (hv : Primrec v) : Primrec fun x => var (v x) := by
  unfold var
  primrec

/-- `neg` is primitive recursive. -/
@[fun_prop]
theorem primrec_neg (ha : Primrec a) : Primrec fun x => -a x := by
  simp only [neg_def]
  primrec

/-- `add` is primitive recursive. -/
@[fun_prop]
theorem primrec_add (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x + b x := by
  simp only [add_def]
  primrec

/-- `sub` is primitive recursive. -/
@[fun_prop]
theorem primrec_sub (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x - b x := by
  simp only [sub_def]
  primrec

/-- `mul` is primitive recursive. -/
@[fun_prop]
theorem primrec_mul (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x * b x := by
  simp only [mul_def]
  primrec

/-- `inv` is primitive recursive. -/
@[fun_prop]
theorem primrec_inv (ha : Primrec a) : Primrec fun x => (a x)⁻¹ := by
  simp only [inv_def]
  primrec

/-- `div` is primitive recursive. -/
@[fun_prop]
theorem primrec_div (ha : Primrec a) (hb : Primrec b) : Primrec fun x => a x / b x := by
  simp only [div_def]
  primrec

/-- `pow` is primitive recursive. -/
@[fun_prop]
theorem primrec_pow {n : α → ℕ} (ha : Primrec a) (hn : Primrec n) :
    Primrec fun x => a x ^ n x := by
  simp only [pow_def]
  primrec

/-- `list_sum` is primitive recursive. -/
@[fun_prop]
theorem primrec_list_sum {l : α → List (RatForm V)} (hl : Primrec l) :
    Primrec fun x => (l x).sum :=
  (Primrec.list_sum_of_add (by primrec)).comp hl

/-- `list_prod` is primitive recursive. -/
@[fun_prop]
theorem primrec_list_prod {l : α → List (RatForm V)} (hl : Primrec l) :
    Primrec fun x => (l x).prod :=
  (Primrec.list_prod_of_mul (by primrec)).comp hl

/-- `degree` is primitive recursive. -/
@[fun_prop]
theorem primrec_degree (ha : Primrec a) : Primrec fun x => (a x).degree := by
  unfold degree
  primrec

end Primrec

end RatForm

end Percolation
