/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.RealClosed.Decidable
public import Tarski.RealAlgebraicGeometry.Semialgebraic.FiniteType

/-!
# Formulas with a set of real vectors

Let `V` be a set of real vectors on a finite type `P`. A *formula with `V`* is built from polynomial
equations and inequalities with integer coefficients and from statements "the vector with these
coordinates lies in `V`", by means of "and", "or", "not" and quantifiers over real numbers.

* `SetFormula`: such formulas as syntax. As in `Tarski.Formula` the variables are numbered by
  de Bruijn indices; a formula of ordered rings without `V` is one constructor, so that polynomial
  conditions need no second syntax. Formulas are coded bijectively by natural numbers, and the
  constructors are primitive recursive.
* `SetFormula.Holds V`: truth under an assignment of real numbers to the variables.
* `IsDefinableFrom V X`: some formula with `V` and one free variable describes the set `X` of real
  numbers.
* `isSemialgebraicSet_of_isDefinableFrom`: if `V` is semialgebraic, then so is every set of real
  numbers that is definable from `V`.
-/

@[expose] public section

open Tarski

namespace Percolation

/-! ### Syntax -/

/-- Formulas with a set `V` of real vectors. -/
inductive SetFormula : Type
  /-- A formula of ordered rings, without `V`. -/
  | real (φ : Formula) : SetFormula
  /-- The vector whose coordinate number `i` is the variable `l[i]` lies in `V`. -/
  | mem (l : List ℕ) : SetFormula
  /-- Negation. -/
  | not (φ : SetFormula) : SetFormula
  /-- Conjunction. -/
  | and (φ ψ : SetFormula) : SetFormula
  /-- "There is a real number `x`"; `x` becomes the variable `0`, the other variables are
  shifted. -/
  | ex (φ : SetFormula) : SetFormula

namespace SetFormula

/-- The code of a formula. -/
def encode : SetFormula → ℕ
  | real φ => 5 * Encodable.encode φ
  | mem l => 5 * Encodable.encode l + 1
  | not φ => 5 * φ.encode + 2
  | and φ ψ => 5 * Nat.pair φ.encode ψ.encode + 3
  | ex φ => 5 * φ.encode + 4

/-- The formula with a given code; the inverse of `SetFormula.encode`. -/
def decode (n : ℕ) : SetFormula :=
  if h₀ : n % 5 = 0 then real (Denumerable.ofNat _ (n / 5))
  else if h₁ : n % 5 = 1 then mem (Denumerable.ofNat _ (n / 5))
  else
    have h : n / 5 < n := Nat.div_lt_self (by omega) (by decide)
    have _ : (n / 5).unpair.1 < n := lt_of_le_of_lt (Nat.unpair_left_le _) h
    have _ : (n / 5).unpair.2 < n := lt_of_le_of_lt (Nat.unpair_right_le _) h
    if n % 5 = 2 then not (decode (n / 5))
    else if n % 5 = 3 then and (decode (n / 5).unpair.1) (decode (n / 5).unpair.2)
    else ex (decode (n / 5))

/-- Decoding inverts encoding. -/
theorem decode_encode (φ : SetFormula) : decode φ.encode = φ := by
  induction φ with
  | real φ =>
    rw [encode, decode, dite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide),
      Denumerable.ofNat_encode]
  | mem l =>
    rw [encode, decode, dite_eq_right (by omega), dite_eq_left (by omega),
      show (5 * Encodable.encode l + 1) / 5 = Encodable.encode l by omega,
      Denumerable.ofNat_encode]
  | not φ ih =>
    rw [encode, decode, dite_eq_right (by omega), dite_eq_right (by omega),
      ite_eq_left (by omega), show (5 * φ.encode + 2) / 5 = φ.encode by omega, ih]
  | and φ ψ ih₁ ih₂ =>
    rw [encode, decode, dite_eq_right (by omega), dite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega),
      show (5 * Nat.pair φ.encode ψ.encode + 3) / 5 = Nat.pair φ.encode ψ.encode by omega,
      Nat.unpair_pair, ih₁, ih₂]
  | ex φ ih =>
    rw [encode, decode, dite_eq_right (by omega), dite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      show (5 * φ.encode + 4) / 5 = φ.encode by omega, ih]

/-- Encoding inverts decoding. -/
theorem encode_decode (n : ℕ) : (decode n).encode = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [decode]
  rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
    h | h | h | h | h
  · rw [dite_eq_left h, encode, Denumerable.encode_ofNat]
    omega
  · rw [dite_eq_right (by omega), dite_eq_left h, encode, Denumerable.encode_ofNat]
    omega
  all_goals
    have hlt : n / 5 < n := Nat.div_lt_self (by omega) (by decide)
    have h₁ := lt_of_le_of_lt (Nat.unpair_left_le _) hlt
    have h₂ := lt_of_le_of_lt (Nat.unpair_right_le _) hlt
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  · rw [ite_eq_left h, encode, ih _ hlt]
    omega
  · rw [ite_eq_right (by omega), ite_eq_left h, encode, ih _ h₁, ih _ h₂, Nat.pair_unpair]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), encode, ih _ hlt]
    omega

/-- Formulas with a set are coded bijectively by natural numbers. -/
instance : Denumerable SetFormula :=
  Denumerable.mk' ⟨encode, decode, decode_encode, encode_decode⟩

/-- The embedding of the formulas without `V` is primitive recursive. -/
theorem primrec_real : Primrec real :=
  Primrec.encode_iff.1 <| (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode).of_eq
    fun _ => rfl

/-- Conjunction is primitive recursive. -/
theorem primrec₂_and : Primrec₂ and :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5)
    (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))
    (Primrec.const 3)).of_eq fun _ => rfl

/-- The quantifier is primitive recursive. -/
theorem primrec_ex : Primrec ex :=
  Primrec.encode_iff.1 <| (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.encode) (Primrec.const 4)).of_eq fun _ => rfl

/-! ### Truth -/

variable {P : Type*} [Fintype P]

/-- `φ.Holds V env`: the formula `φ` is true for the set `V` when the variable number `i` has the
value `env i`. -/
def Holds (V : Set (P → ℝ)) : SetFormula → (ℕ → ℝ) → Prop
  | real φ, env => φ.Holds env
  | mem l, env => (fun a => env (l.getD (Fintype.equivFin P a) 0)) ∈ V
  | not φ, env => ¬φ.Holds V env
  | and φ ψ, env => φ.Holds V env ∧ ψ.Holds V env
  | ex φ, env => ∃ x : ℝ, φ.Holds V (consEnv x env)

variable {V : Set (P → ℝ)} {env : ℕ → ℝ}

@[simp] theorem holds_real (φ : Formula) : (real φ).Holds V env ↔ φ.Holds env := Iff.rfl

@[simp] theorem holds_mem (l : List ℕ) : (mem l).Holds V env ↔
    (fun a => env (l.getD (Fintype.equivFin P a) 0)) ∈ V := Iff.rfl

@[simp] theorem holds_not (φ : SetFormula) : φ.not.Holds V env ↔ ¬φ.Holds V env := Iff.rfl

@[simp] theorem holds_and (φ ψ : SetFormula) :
    (φ.and ψ).Holds V env ↔ φ.Holds V env ∧ ψ.Holds V env := Iff.rfl

@[simp] theorem holds_ex (φ : SetFormula) :
    φ.ex.Holds V env ↔ ∃ x, φ.Holds V (consEnv x env) := Iff.rfl

/-- Several quantifiers "there is a real number"; the new variables are `0, …, n - 1`. -/
def exN : ℕ → SetFormula → SetFormula
  | 0, φ => φ
  | n + 1, φ => exN n φ.ex

/-- Truth of a formula with several quantifiers. -/
theorem holds_exN (n : ℕ) (φ : SetFormula) :
    (exN n φ).Holds V env ↔ ∃ x : Fin n → ℝ, φ.Holds V (joinEnv x env) := by
  induction n generalizing φ with
  | zero =>
    have h (x : Fin 0 → ℝ) : joinEnv x env = env := funext fun i => by simp [joinEnv]
    simp [exN, h]
  | succ n ih =>
    simp only [exN, ih, holds_ex, consEnv_joinEnv]
    exact ⟨fun ⟨x, y, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩

/-- Several quantifiers are primitive recursive in the formula. -/
theorem primrec_exN (n : ℕ) : Primrec (exN n) := by
  induction n with
  | zero => exact Primrec.id
  | succ n ih => exact ih.comp primrec_ex

/-- "For all real numbers". -/
def all (φ : SetFormula) : SetFormula :=
  φ.not.ex.not

@[simp] theorem holds_all (φ : SetFormula) :
    φ.all.Holds V env ↔ ∀ x, φ.Holds V (consEnv x env) := by
  simp [all]

/-- Disjunction. -/
def or (φ ψ : SetFormula) : SetFormula :=
  (φ.not.and ψ.not).not

@[simp] theorem holds_or (φ ψ : SetFormula) :
    (φ.or ψ).Holds V env ↔ φ.Holds V env ∨ ψ.Holds V env := by
  simp [or, or_iff_not_imp_left]

/-! ### Definable sets -/

/-- **Tarski–Seidenberg for formulas with a semialgebraic set**: if `V` is semialgebraic, a formula
with `V` describes a semialgebraic set of the values of its first `n` variables, when the other
variables are zero. -/
theorem isSemialgebraicSet_setOf_holds (hV : IsSemialgebraicSet ℝ V) (φ : SetFormula) (n : ℕ) :
    IsSemialgebraicSet ℝ {x : Fin n → ℝ | φ.Holds V (joinEnv x 0)} := by
  induction φ generalizing n with
  | real φ =>
    -- quantifier elimination
    obtain ⟨qe, -, hqe⟩ := effectiveQE.{0}
    obtain ⟨hQF, hiff⟩ := hqe φ
    simp only [holds_real, ← hiff ℝ]
    rw [isSemialgebraicSet_fin_iff]
    convert IsSemialgebraicIn.setOf_holds (K := ℝ) hQF (0 : ℕ → ℝ) using 1
    simp only [show ⇑(algebraMap ℝ ℝ) ∘ (0 : ℕ → ℝ) = 0 from funext fun _ => map_zero _]
  | mem l =>
    let q : P → MvPolynomial (Fin n) ℝ := fun a =>
      if h : l.getD (Fintype.equivFin P a) 0 < n then MvPolynomial.X ⟨_, h⟩ else 0
    convert hV.preimage_aeval q using 1
    ext x
    refine iff_of_eq (congrArg (· ∈ V) (funext fun a => ?_))
    by_cases h : l.getD (Fintype.equivFin P a) 0 < n
    · simp only [q, dite_eq_left h, MvPolynomial.aeval_X, joinEnv_of_lt x 0 h]
    · simp only [q, dite_eq_right h, map_zero, joinEnv, Pi.zero_apply]
  | not φ ih => exact (ih n).compl
  | and φ ψ ih₁ ih₂ => exact (ih₁ n).inter (ih₂ n)
  | ex φ ih =>
    -- the new variable is the last coordinate `Sum.inr ()`
    let q : Fin (n + 1) → MvPolynomial (Fin n ⊕ Unit) ℝ :=
      Fin.cons (MvPolynomial.X (.inr ())) fun i => MvPolynomial.X (.inl i)
    convert ((ih (n + 1)).preimage_aeval q).setOf_exists_sumElim using 1
    ext x
    have hq (y : Unit → ℝ) : (fun i => MvPolynomial.aeval (Sum.elim x y) (q i)) =
        (Fin.cons (y ()) x : Fin (n + 1) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [q]
    simp only [Set.mem_ofPred_eq, holds_ex, consEnv_joinEnv, Set.mem_preimage, hq]
    exact ⟨fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩, fun ⟨y, hy⟩ => ⟨y (), hy⟩⟩

end SetFormula

variable {P : Type*} [Fintype P]

/-- A set `X` of real numbers is **definable from** `V` if some formula with `V` that has one free
variable is true exactly for the numbers in `X`. -/
def IsDefinableFrom (V : Set (P → ℝ)) (X : Set ℝ) : Prop :=
  ∃ φ : SetFormula, ∀ (x : ℝ) (env : ℕ → ℝ), φ.Holds V (consEnv x env) ↔ x ∈ X

/-- If `V` is semialgebraic, then so is every set of real numbers that is definable from `V`. -/
theorem isSemialgebraicSet_of_isDefinableFrom {V : Set (P → ℝ)} (hV : IsSemialgebraicSet ℝ V)
    {X : Set ℝ} (hX : IsDefinableFrom V X) : IsSemialgebraicSet ℝ {x : Fin 1 → ℝ | x 0 ∈ X} := by
  obtain ⟨φ, hφ⟩ := hX
  convert SetFormula.isSemialgebraicSet_setOf_holds hV φ 1 using 1
  ext x
  have h : joinEnv x 0 = consEnv (x 0) 0 := by
    funext i
    rcases i with _ | i
    · exact joinEnv_of_lt x 0 one_pos
    · simp [joinEnv, consEnv]
  simp only [Set.mem_ofPred_eq, h, hφ]

end Percolation
