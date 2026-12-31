/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Logic.Equiv.Nat

/-!
# First-order formulas of ordered rings

`Tarski.Term` is the syntax of polynomial expressions with integer coefficients in the variables
`var 0, var 1, …`: a variable, an integer constant, a sum or a product of two terms (`-t` is
`mul (const (-1)) t`). `Tarski.Formula` is the syntax of first-order formulas of ordered rings:
the atoms `t = 0` and `0 < t`, negation, conjunction, and the existential quantifier `ex`, which
binds the variable `var 0` of its body (de Bruijn indices: inside `ex φ`, `var (i + 1)` is the
variable `var i` outside). Disjunction, implication and the universal quantifier are derived.

The semantics is taken in any commutative ring `K` with an order relation, under an environment
`env : ℕ → K` assigning a value to every variable: `Term.eval env t`, and `Formula.Holds env φ`
(written `φ.Holds env`), where `ex φ` holds iff `φ` holds for some value of `var 0`, the other
variables shifted (`Tarski.consEnv`). `Formula.IsQF φ` says that `φ` has no quantifier.

Terms and formulas are coded by natural numbers in the way Mathlib codes `Nat.Partrec.Code`: the
residue of the code modulo the number of constructors (4 for terms, 5 for formulas) gives the
constructor, and the quotient codes its arguments (a variable index, an integer by
`Equiv.intEquivNat`, the code of one argument, or a pair of codes by `Nat.pair`). These codings are
bijections, so terms and formulas are `Denumerable`, hence `Primcodable`; this fixes what a
computable function on formulas is.

## Main definitions

* `Tarski.Term`, `Tarski.Term.eval`.
* `Tarski.Formula`, `Tarski.consEnv`, `Tarski.Formula.Holds`, `Tarski.Formula.IsQF`.
* `Tarski.Term.encode`, `Tarski.Term.decode`, `Tarski.Formula.encode`, `Tarski.Formula.decode`,
  and the `Denumerable` instances.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1
  (the language of ordered fields, formulas and quantifier elimination).
* The problem `rcf_quantifier_elimination` of `leanprover/lean-eval` (de Bruijn formulas of
  ordered rings with a total environment), whose design this file follows.
-/

@[expose] public section

namespace Tarski

/-- Terms of the language of ordered rings with integer constants: polynomial expressions with
integer coefficients in the variables `var 0, var 1, …`. -/
inductive Term : Type
  /-- The variable with de Bruijn index `n`. -/
  | var (n : ℕ) : Term
  /-- An integer constant. -/
  | const (c : ℤ) : Term
  /-- The sum of two terms. -/
  | add (s t : Term) : Term
  /-- The product of two terms. -/
  | mul (s t : Term) : Term
  deriving DecidableEq

/-- First-order formulas of ordered rings with integer constants, with de Bruijn variables. -/
inductive Formula : Type
  /-- The atom `t = 0`. -/
  | eqZero (t : Term) : Formula
  /-- The atom `0 < t`. -/
  | pos (t : Term) : Formula
  /-- Negation. -/
  | not (φ : Formula) : Formula
  /-- Conjunction. -/
  | and (φ ψ : Formula) : Formula
  /-- Existential quantification; it binds the variable `var 0` of its body. -/
  | ex (φ : Formula) : Formula
  deriving DecidableEq

namespace Term

/-- The value of a term in a commutative ring `K` under the environment `env : ℕ → K`. -/
def eval {K : Type*} [CommRing K] (env : ℕ → K) : Term → K
  | var n => env n
  | const c => c
  | add s t => s.eval env + t.eval env
  | mul s t => s.eval env * t.eval env

end Term

/-- The environment `env` extended by `x` as the value of the variable `var 0`; the variable
`var (n + 1)` takes the value `env n`. -/
def consEnv {K : Type*} (x : K) (env : ℕ → K) : ℕ → K
  | 0 => x
  | n + 1 => env n

namespace Formula

/-- `φ.Holds env`: the formula `φ` holds in the ordered ring `K` under the environment
`env : ℕ → K`. -/
def Holds {K : Type*} [CommRing K] [LT K] (env : ℕ → K) : Formula → Prop
  | eqZero t => t.eval env = 0
  | pos t => 0 < t.eval env
  | not φ => ¬φ.Holds env
  | and φ ψ => φ.Holds env ∧ ψ.Holds env
  | ex φ => ∃ x : K, φ.Holds (consEnv x env)

/-- A formula is quantifier free if it contains no `ex`. -/
def IsQF : Formula → Prop
  | eqZero _ => True
  | pos _ => True
  | not φ => φ.IsQF
  | and φ ψ => φ.IsQF ∧ ψ.IsQF
  | ex _ => False

end Formula

/-! ### Coding by natural numbers -/

namespace Term

/-- The code of a term. -/
def encode : Term → ℕ
  | var n => 4 * n
  | const c => 4 * Equiv.intEquivNat c + 1
  | add s t => 4 * Nat.pair s.encode t.encode + 2
  | mul s t => 4 * Nat.pair s.encode t.encode + 3

/-- The term with a given code; the inverse of `Term.encode`. -/
def decode (n : ℕ) : Term :=
  if h₀ : n % 4 = 0 then var (n / 4)
  else if h₁ : n % 4 = 1 then const (Equiv.intEquivNat.symm (n / 4))
  else
    have h : n / 4 < n := Nat.div_lt_self (by omega) (by decide)
    have _ : (n / 4).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _ : (n / 4).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    if n % 4 = 2 then add (decode (n / 4).unpair.1) (decode (n / 4).unpair.2)
    else mul (decode (n / 4).unpair.1) (decode (n / 4).unpair.2)

theorem decode_of_mod_four_eq_zero {n : ℕ} (h : n % 4 = 0) : decode n = var (n / 4) := by
  rw [decode, dite_eq_left h]

theorem decode_of_mod_four_eq_one {n : ℕ} (h : n % 4 = 1) :
    decode n = const (Equiv.intEquivNat.symm (n / 4)) := by
  rw [decode, dite_eq_right (by omega), dite_eq_left h]

theorem decode_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    decode n = add (decode (n / 4).unpair.1) (decode (n / 4).unpair.2) := by
  rw [decode, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_left h]

theorem decode_of_mod_four_eq_three {n : ℕ} (h : n % 4 = 3) :
    decode n = mul (decode (n / 4).unpair.1) (decode (n / 4).unpair.2) := by
  rw [decode, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]

theorem decode_encode (t : Term) : decode t.encode = t := by
  induction t with
  | var n => rw [encode, decode_of_mod_four_eq_zero (by omega)]; congr 1; omega
  | const c =>
    rw [encode, decode_of_mod_four_eq_one (by omega), Nat.mul_add_div four_pos]
    simp
  | add s t hs ht =>
    rw [encode, decode_of_mod_four_eq_two (by omega), Nat.mul_add_div four_pos]
    simp [hs, ht]
  | mul s t hs ht =>
    rw [encode, decode_of_mod_four_eq_three (by omega), Nat.mul_add_div four_pos]
    simp [hs, ht]

theorem encode_decode (n : ℕ) : (decode n).encode = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [decode_of_mod_four_eq_zero h, encode]
    omega
  · rw [decode_of_mod_four_eq_one h, encode, Equiv.apply_symm_apply]
    omega
  all_goals
    have hlt : n / 4 < n := Nat.div_lt_self (by omega) (by decide)
    have h₁ := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
    have h₂ := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
  · rw [decode_of_mod_four_eq_two h, encode, ih _ h₁, ih _ h₂, Nat.pair_unpair]
    omega
  · rw [decode_of_mod_four_eq_three h, encode, ih _ h₁, ih _ h₂, Nat.pair_unpair]
    omega

/-- Terms are coded bijectively by natural numbers. -/
instance : Denumerable Term :=
  Denumerable.mk' ⟨encode, decode, decode_encode, encode_decode⟩

end Term

namespace Formula

/-- The code of a formula. -/
def encode : Formula → ℕ
  | eqZero t => 5 * t.encode
  | pos t => 5 * t.encode + 1
  | not φ => 5 * φ.encode + 2
  | and φ ψ => 5 * Nat.pair φ.encode ψ.encode + 3
  | ex φ => 5 * φ.encode + 4

/-- The formula with a given code; the inverse of `Formula.encode`. -/
def decode (n : ℕ) : Formula :=
  if h₀ : n % 5 = 0 then eqZero (Term.decode (n / 5))
  else if h₁ : n % 5 = 1 then pos (Term.decode (n / 5))
  else
    have h : n / 5 < n := Nat.div_lt_self (by omega) (by decide)
    have _ : (n / 5).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _ : (n / 5).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    if n % 5 = 2 then not (decode (n / 5))
    else if n % 5 = 3 then and (decode (n / 5).unpair.1) (decode (n / 5).unpair.2)
    else ex (decode (n / 5))

theorem decode_of_mod_five_eq_zero {n : ℕ} (h : n % 5 = 0) :
    decode n = eqZero (Term.decode (n / 5)) := by
  rw [decode, dite_eq_left h]

theorem decode_of_mod_five_eq_one {n : ℕ} (h : n % 5 = 1) :
    decode n = pos (Term.decode (n / 5)) := by
  rw [decode, dite_eq_right (by omega), dite_eq_left h]

theorem decode_of_mod_five_eq_two {n : ℕ} (h : n % 5 = 2) : decode n = not (decode (n / 5)) := by
  rw [decode, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_left h]

theorem decode_of_mod_five_eq_three {n : ℕ} (h : n % 5 = 3) :
    decode n = and (decode (n / 5).unpair.1) (decode (n / 5).unpair.2) := by
  rw [decode, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem decode_of_mod_five_eq_four {n : ℕ} (h : n % 5 = 4) : decode n = ex (decode (n / 5)) := by
  rw [decode, dite_eq_right (by omega), dite_eq_right (by omega)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem decode_encode (φ : Formula) : decode φ.encode = φ := by
  induction φ with
  | eqZero t =>
    rw [encode, decode_of_mod_five_eq_zero (by omega), Nat.mul_div_cancel_left _ (by decide),
      Term.decode_encode]
  | pos t =>
    rw [encode, decode_of_mod_five_eq_one (by omega), Nat.mul_add_div (by decide)]
    simp [Term.decode_encode]
  | not φ hφ =>
    rw [encode, decode_of_mod_five_eq_two (by omega), Nat.mul_add_div (by decide)]
    simp [hφ]
  | and φ ψ hφ hψ =>
    rw [encode, decode_of_mod_five_eq_three (by omega), Nat.mul_add_div (by decide)]
    simp [hφ, hψ]
  | ex φ hφ =>
    rw [encode, decode_of_mod_five_eq_four (by omega), Nat.mul_add_div (by decide)]
    simp [hφ]

theorem encode_decode (n : ℕ) : (decode n).encode = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
    h | h | h | h | h
  · rw [decode_of_mod_five_eq_zero h, encode, Term.encode_decode]
    omega
  · rw [decode_of_mod_five_eq_one h, encode, Term.encode_decode]
    omega
  · rw [decode_of_mod_five_eq_two h, encode, ih _ (by omega)]
    omega
  · have hlt : n / 5 < n := Nat.div_lt_self (by omega) (by decide)
    rw [decode_of_mod_five_eq_three h, encode, ih _ (lt_of_le_of_lt (Nat.unpair_left_le _) hlt),
      ih _ (lt_of_le_of_lt (Nat.unpair_right_le _) hlt), Nat.pair_unpair]
    omega
  · rw [decode_of_mod_five_eq_four h, encode, ih _ (by omega)]
    omega

/-- Formulas are coded bijectively by natural numbers. -/
instance : Denumerable Formula :=
  Denumerable.mk' ⟨encode, decode, decode_encode, encode_decode⟩

end Formula

end Tarski
