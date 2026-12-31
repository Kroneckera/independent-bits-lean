/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Logic.Equiv.Nat

/-!
# Polynomial expressions with integer coefficients

`Mrdp.PolyExpr` is the syntax of polynomials with integer coefficients in the variables
`x 0, x 1, x 2, …`: a variable, an integer constant, a sum or a product of two expressions.
`PolyExpr.eval x p` is the value of `p` at a point `x : ℕ → R` of any commutative ring `R` (the
integer coefficients act through `Int.cast`), `PolyExpr.vars p` is the set of indices of the
variables occurring in `p`, `PolyExpr.subst σ p` substitutes the expressions `σ i` for the
variables of `p`, and `PolyExpr.pow p m` is the power `p ^ m`.

Polynomial expressions are coded by natural numbers (`PolyExpr.encodeExpr`, `PolyExpr.ofNatExpr`)
in the way Mathlib codes `Nat.Partrec.Code`: the residue modulo 4 gives the constructor, and the
quotient by 4 codes its arguments (a variable index, an integer by `Equiv.intEquivNat`, or a pair
of codes by `Nat.pair`). This bijection makes `PolyExpr` `Denumerable`, hence `Primcodable`, so
that the computability of predicates on polynomial expressions is defined. The constructors and
`PolyExpr.pow` are primitive recursive.

This is the syntax in which Hilbert's tenth problem is posed: an equation with "rational integral
numerical coefficients" in any number of unknowns (D. Hilbert, *Mathematische Probleme*, 1900,
Problem 10).
-/

@[expose] public section

namespace Mrdp

/-- Polynomial expressions with integer coefficients in the variables `x 0, x 1, …`. -/
inductive PolyExpr : Type
  /-- The variable `x i`. -/
  | var (i : ℕ) : PolyExpr
  /-- An integer constant. -/
  | const (c : ℤ) : PolyExpr
  /-- The sum of two expressions. -/
  | add (p q : PolyExpr) : PolyExpr
  /-- The product of two expressions. -/
  | mul (p q : PolyExpr) : PolyExpr

namespace PolyExpr

section eval

variable {R : Type*} [CommRing R]

/-- The value of a polynomial expression at a point `x : ℕ → R` of a commutative ring. -/
def eval (x : ℕ → R) : PolyExpr → R
  | var i => x i
  | const c => c
  | add p q => p.eval x + q.eval x
  | mul p q => p.eval x * q.eval x

/-- A variable evaluates to its value. -/
@[simp] theorem eval_var (x : ℕ → R) (i : ℕ) : (var i).eval x = x i := rfl

/-- A constant evaluates to its cast. -/
@[simp] theorem eval_const (x : ℕ → R) (c : ℤ) : (const c).eval x = c := rfl

/-- `eval` of a sum is the sum of the evaluations. -/
@[simp] theorem eval_add (x : ℕ → R) (p q : PolyExpr) :
    (add p q).eval x = p.eval x + q.eval x := rfl

/-- `eval` of a product is the product of the evaluations. -/
@[simp] theorem eval_mul (x : ℕ → R) (p q : PolyExpr) :
    (mul p q).eval x = p.eval x * q.eval x := rfl

/-- Evaluation commutes with ring homomorphisms. -/
theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (x : ℕ → R) (p : PolyExpr) :
    f (p.eval x) = p.eval (f ∘ x) := by
  induction p with
  | var i => rfl
  | const c => exact map_intCast f c
  | add p q hp hq => simp [hp, hq]
  | mul p q hp hq => simp [hp, hq]

/-- Evaluation at a point with natural-number coordinates is the cast of the evaluation over `ℤ`. -/
theorem eval_natCast_eq (p : PolyExpr) (x : ℕ → ℕ) :
    (p.eval fun i => (x i : R)) = ((p.eval fun i => (x i : ℤ) : ℤ) : R) := by
  simpa [Function.comp_def] using (map_eval (Int.castRingHom R) (fun i => (x i : ℤ)) p).symm

end eval

/-- The indices of the variables occurring in a polynomial expression. -/
def vars : PolyExpr → Finset ℕ
  | var i => {i}
  | const _ => ∅
  | add p q => p.vars ∪ q.vars
  | mul p q => p.vars ∪ q.vars

/-- The value of an expression depends only on its variables. -/
theorem eval_congr {R : Type*} [CommRing R] {p : PolyExpr} {x y : ℕ → R}
    (h : ∀ i ∈ p.vars, x i = y i) : p.eval x = p.eval y := by
  induction p with
  | var i => exact h i (by simp [vars])
  | const c => rfl
  | add p q hp hq | mul p q hp hq =>
    simp only [vars, Finset.mem_union] at h
    simp only [eval_add, eval_mul, hp fun i hi => h i (Or.inl hi), hq fun i hi => h i (Or.inr hi)]

/-- Substitution of expressions for the variables of an expression. -/
def subst (σ : ℕ → PolyExpr) : PolyExpr → PolyExpr
  | var i => σ i
  | const c => const c
  | add p q => add (p.subst σ) (q.subst σ)
  | mul p q => mul (p.subst σ) (q.subst σ)

/-- Evaluating a substitution is evaluating at the evaluated substitutes. -/
theorem eval_subst {R : Type*} [CommRing R] (σ : ℕ → PolyExpr) (p : PolyExpr) (x : ℕ → R) :
    (p.subst σ).eval x = p.eval fun i => (σ i).eval x := by
  induction p with
  | var i => rfl
  | const c => rfl
  | add p q hp hq => simp [subst, hp, hq]
  | mul p q hp hq => simp [subst, hp, hq]

/-- The variables of `p.subst σ` lie in `s` if those of every `σ i`, `i ∈ p.vars`, do. -/
theorem vars_subst_subset {σ : ℕ → PolyExpr} {p : PolyExpr} {s : Finset ℕ}
    (h : ∀ i ∈ p.vars, (σ i).vars ⊆ s) : (p.subst σ).vars ⊆ s := by
  induction p with
  | var i => exact h i (by simp [vars])
  | const c => simp [subst, vars]
  | add p q hp hq | mul p q hp hq =>
    simp only [vars, Finset.mem_union] at h
    exact Finset.union_subset (hp fun i hi => h i (Or.inl hi)) (hq fun i hi => h i (Or.inr hi))

/-- The power `p ^ m` as an expression. -/
def pow (p : PolyExpr) : ℕ → PolyExpr
  | 0 => const 1
  | m + 1 => mul (p.pow m) p

/-- `eval` of a power is the power of the evaluation. -/
theorem eval_pow {R : Type*} [CommRing R] (p : PolyExpr) (m : ℕ) (x : ℕ → R) :
    (p.pow m).eval x = p.eval x ^ m := by
  induction m with
  | zero => simp [pow]
  | succ m ih => simp [pow, ih, pow_succ]

/-- A power has no variables other than those of its base. -/
theorem vars_pow_subset (p : PolyExpr) (m : ℕ) : (p.pow m).vars ⊆ p.vars := by
  induction m with
  | zero => simp [pow, vars]
  | succ m ih => simpa only [pow, vars] using Finset.union_subset ih subset_rfl

/-! ### Coding by natural numbers -/

/-- The code of a polynomial expression. -/
def encodeExpr : PolyExpr → ℕ
  | var i => 4 * i
  | const c => 4 * Equiv.intEquivNat c + 1
  | add p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 2
  | mul p q => 4 * Nat.pair (encodeExpr p) (encodeExpr q) + 3

/-- The polynomial expression with a given code; the inverse of `encodeExpr`. -/
def ofNatExpr (n : ℕ) : PolyExpr :=
  if h0 : n % 4 = 0 then var (n / 4)
  else if h1 : n % 4 = 1 then const (Equiv.intEquivNat.symm (n / 4))
  else
    have h : n / 4 < n := Nat.div_lt_self (by omega) (by decide)
    have _h1 : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _h2 : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    if n % 4 = 2 then add (ofNatExpr (n / 4).unpair.1) (ofNatExpr (n / 4).unpair.2)
    else mul (ofNatExpr (n / 4).unpair.1) (ofNatExpr (n / 4).unpair.2)

/-- Decoding a code `≡ 0 (mod 4)` gives a variable. -/
theorem ofNatExpr_of_mod_four_eq_zero {n : ℕ} (h : n % 4 = 0) : ofNatExpr n = var (n / 4) := by
  rw [ofNatExpr, dite_eq_left h]

/-- Decoding a code `≡ 1 (mod 4)` gives a constant. -/
theorem ofNatExpr_of_mod_four_eq_one {n : ℕ} (h : n % 4 = 1) :
    ofNatExpr n = const (Equiv.intEquivNat.symm (n / 4)) := by
  rw [ofNatExpr, dite_eq_right (by omega), dite_eq_left h]

/-- Decoding a code `≡ 2 (mod 4)` gives a sum. -/
theorem ofNatExpr_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    ofNatExpr n = add (ofNatExpr (n / 4).unpair.1) (ofNatExpr (n / 4).unpair.2) := by
  rw [ofNatExpr, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_left h]

/-- Decoding a code `≡ 3 (mod 4)` gives a product. -/
theorem ofNatExpr_of_mod_four_eq_three {n : ℕ} (h : n % 4 = 3) :
    ofNatExpr n = mul (ofNatExpr (n / 4).unpair.1) (ofNatExpr (n / 4).unpair.2) := by
  rw [ofNatExpr, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]

/-- The codes of the arguments of a sum or a product are smaller than its code. -/
theorem unpair_div_four_lt {n : ℕ} (h : 0 < n) :
    (n / 4).unpair.1 < n ∧ (n / 4).unpair.2 < n := by
  have hlt : n / 4 < n := Nat.div_lt_self h (by decide)
  exact ⟨lt_of_le_of_lt (Nat.unpair_left_le _) hlt, lt_of_le_of_lt (Nat.unpair_right_le _) hlt⟩

/-- The codes of the summands are smaller than the code of the sum. -/
theorem encodeExpr_lt_add (p q : PolyExpr) :
    encodeExpr p < encodeExpr (add p q) ∧ encodeExpr q < encodeExpr (add p q) := by
  have := Nat.left_le_pair (encodeExpr p) (encodeExpr q)
  have := Nat.right_le_pair (encodeExpr p) (encodeExpr q)
  simp only [encodeExpr]
  omega

/-- The codes of the factors are smaller than the code of the product. -/
theorem encodeExpr_lt_mul (p q : PolyExpr) :
    encodeExpr p < encodeExpr (mul p q) ∧ encodeExpr q < encodeExpr (mul p q) := by
  have := Nat.left_le_pair (encodeExpr p) (encodeExpr q)
  have := Nat.right_le_pair (encodeExpr p) (encodeExpr q)
  simp only [encodeExpr]
  omega

/-- `ofNatExpr` is a left inverse of `encodeExpr`. -/
theorem ofNatExpr_encodeExpr (p : PolyExpr) : ofNatExpr (encodeExpr p) = p := by
  induction p with
  | var i => rw [encodeExpr, ofNatExpr_of_mod_four_eq_zero (by omega), show 4 * i / 4 = i by omega]
  | const c =>
    rw [encodeExpr, ofNatExpr_of_mod_four_eq_one (by omega), Nat.mul_add_div four_pos]
    simp
  | add p q hp hq =>
    rw [encodeExpr, ofNatExpr_of_mod_four_eq_two (by omega), Nat.mul_add_div four_pos]
    simp [hp, hq]
  | mul p q hp hq =>
    rw [encodeExpr, ofNatExpr_of_mod_four_eq_three (by omega), Nat.mul_add_div four_pos]
    simp [hp, hq]

/-- `ofNatExpr` is a right inverse of `encodeExpr`. -/
theorem encodeExpr_ofNatExpr (n : ℕ) : encodeExpr (ofNatExpr n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [ofNatExpr_of_mod_four_eq_zero h, encodeExpr]
    omega
  · rw [ofNatExpr_of_mod_four_eq_one h, encodeExpr, Equiv.apply_symm_apply]
    omega
  · obtain ⟨h₁, h₂⟩ := unpair_div_four_lt (n := n) (by omega)
    rw [ofNatExpr_of_mod_four_eq_two h, encodeExpr, ih _ h₁, ih _ h₂, Nat.pair_unpair]
    omega
  · obtain ⟨h₁, h₂⟩ := unpair_div_four_lt (n := n) (by omega)
    rw [ofNatExpr_of_mod_four_eq_three h, encodeExpr, ih _ h₁, ih _ h₂, Nat.pair_unpair]
    omega

/-- Polynomial expressions are coded bijectively by natural numbers. -/
instance : Denumerable PolyExpr :=
  Denumerable.mk'
    { toFun := encodeExpr
      invFun := ofNatExpr
      left_inv := ofNatExpr_encodeExpr
      right_inv := encodeExpr_ofNatExpr }

/-- The `Encodable` encoding of `PolyExpr` is `encodeExpr`. -/
theorem encode_eq_encodeExpr : (Encodable.encode : PolyExpr → ℕ) = encodeExpr := rfl

/-- The `Denumerable` decoding of `PolyExpr` is `ofNatExpr`. -/
theorem ofNat_eq_ofNatExpr (n : ℕ) : Denumerable.ofNat PolyExpr n = ofNatExpr n := rfl

/-! ### Primitive recursive constructions -/

/-- The constructor `var` is primitive recursive. -/
theorem primrec_var : Primrec var := by
  refine Primrec.encode_iff.1 ?_
  exact (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).of_eq fun i => rfl

/-- The constructor `add` is primitive recursive. -/
theorem primrec₂_add : Primrec₂ add := by
  refine Primrec₂.encode_iff.1 ?_
  have h : Primrec₂ fun p q : PolyExpr =>
      4 * Nat.pair (Encodable.encode p) (Encodable.encode q) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 2)
  exact h.of_eq fun p q => rfl

/-- The constructor `mul` is primitive recursive. -/
theorem primrec₂_mul : Primrec₂ mul := by
  refine Primrec₂.encode_iff.1 ?_
  have h : Primrec₂ fun p q : PolyExpr =>
      4 * Nat.pair (Encodable.encode p) (Encodable.encode q) + 3 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const 3)
  exact h.of_eq fun p q => rfl

/-- The integer `-a`, for `a : ℕ`, is sent by `Equiv.intEquivNat` to `2 * a - 1`. -/
theorem intEquivNat_neg_natCast_eq (a : ℕ) : Equiv.intEquivNat (-(a : ℤ)) = 2 * a - 1 := by
  cases a with
  | zero => rfl
  | succ n =>
    have h : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := by
      rw [Int.negSucc_eq]
      push_cast
      rfl
    rw [h]
    simp [Equiv.intEquivNat, Equiv.intEquivNatSumNat]
    omega

/-- The constant `c` depends primitive recursively on `c : ℤ`. -/
theorem primrec_const : Primrec fun c : ℤ => const c := by
  refine Primrec.encode_iff.1 ?_
  have h : Primrec fun c : ℤ => 4 * Encodable.encode c + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 1)
  exact h.of_eq fun c => rfl

/-- The constant `-a`, for `a : ℕ`, depends primitive recursively on `a`. -/
theorem primrec_const_neg_natCast : Primrec fun a : ℕ => const (-(a : ℤ)) := by
  refine Primrec.encode_iff.1 ?_
  have h : Primrec fun a : ℕ => 4 * (2 * a - 1) + 1 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
          (Primrec.const 1)))
      (Primrec.const 1)
  refine h.of_eq fun a => ?_
  change 4 * (2 * a - 1) + 1 = 4 * Equiv.intEquivNat (-(a : ℤ)) + 1
  rw [intEquivNat_neg_natCast_eq]

/-- `pow` as a `Nat.rec`, the form used to show it is primitive recursive. -/
theorem pow_eq_rec (p : PolyExpr) (m : ℕ) :
    pow p m = m.rec (motive := fun _ => PolyExpr) (const 1) (fun _ IH => mul IH p) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow, ih]

/-- `pow` is primitive recursive. -/
theorem primrec₂_pow : Primrec₂ pow := by
  have h : Primrec₂ fun (q : PolyExpr × ℕ) (s : ℕ × PolyExpr) => mul s.2 q.1 :=
    primrec₂_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h2 := Primrec.nat_rec' (f := fun q : PolyExpr × ℕ => q.2) (g := fun _ => const 1)
    (h := fun q s => mul s.2 q.1) Primrec.snd (Primrec.const _) h
  exact Primrec₂.mk (h2.of_eq fun q => (pow_eq_rec q.1 q.2).symm)

end PolyExpr

end Mrdp
