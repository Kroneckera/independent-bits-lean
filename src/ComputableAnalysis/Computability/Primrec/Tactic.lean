/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.Nat
public import ComputableAnalysis.Computability.Rat.Arith
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FunProp

/-!
# Primitive recursiveness by a tactic

The tactic `primrec` proves `Primrec fun a => t a` for terms `t` built from arithmetic of `ℕ`, `ℤ`
and `ℚ`, pairs, case distinctions on equalities, and lists (`List.range`, `map`, `flatMap`,
concatenation, sums and products). Bound variables of `map` and `flatMap` become components of the
argument, so nested lists indexed by ranges need no work:

`Primrec fun n => (List.range n).flatMap fun i => (List.range i).map fun j => i * j + n`.

A function `F` of several variables enters through its uncurried form: with the hypothesis
`Primrec fun x : α × ℕ => F x.1 x.2`, the tactic proves `Primrec fun a => F (f a) (g a)`.

The tactic is `fun_prop` for the property `Primrec`, with the unifier restricted to reducible
definitions; without the restriction it compares the codes of different types and is slow. The
lemmas below state known facts of Mathlib and of this library in the compositional form that
`fun_prop` needs. A new operation `foo` takes part after a lemma
`Primrec f → Primrec g → Primrec fun a => foo (f a) (g a)` is tagged `@[fun_prop]`.
-/

@[expose] public section

attribute [fun_prop] Primrec Primrec.comp Primrec.const Primrec.pair Primrec.fst Primrec.snd
  Primrec.succ Primrec.list_range Primrec.list_length Primrec.int_natAbs Primrec.int_natCast
  Primrec.int_toNat Primrec.int_sign Primrec.rat_num Primrec.rat_den Primrec.rat_intCast
  Primrec.rat_natCast

/-- `primrec` proves goals `Primrec fun a => t a` by `fun_prop`, up to reducible unfolding. -/
macro "primrec" : tactic => `(tactic| with_reducible_and_instances fun_prop)

namespace Primrec

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- The identity is primitive recursive. -/
@[fun_prop]
theorem fun_id : Primrec fun a : α => a :=
  Primrec.id

section Nat

variable {f g : α → ℕ}

/-- Sums of natural numbers. -/
@[fun_prop]
theorem fun_natAdd (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  nat_add.comp hf hg

/-- Products of natural numbers. -/
@[fun_prop]
theorem fun_natMul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  nat_mul.comp hf hg

/-- Truncated differences of natural numbers. -/
@[fun_prop]
theorem fun_natSub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  nat_sub.comp hf hg

/-- Powers of natural numbers. -/
@[fun_prop]
theorem fun_natPow (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  nat_pow.comp hf hg

/-- Quotients of natural numbers. -/
@[fun_prop]
theorem fun_natDiv (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a / g a :=
  nat_div.comp hf hg

/-- Remainders of natural numbers. -/
@[fun_prop]
theorem fun_natMod (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a % g a :=
  nat_mod.comp hf hg

/-- Minima of natural numbers. -/
@[fun_prop]
theorem fun_natMin (hf : Primrec f) (hg : Primrec g) : Primrec fun a => min (f a) (g a) :=
  nat_min.comp hf hg

/-- Maxima of natural numbers. -/
@[fun_prop]
theorem fun_natMax (hf : Primrec f) (hg : Primrec g) : Primrec fun a => max (f a) (g a) :=
  nat_max.comp hf hg

/-- Factorials. -/
@[fun_prop]
theorem fun_factorial (hf : Primrec f) : Primrec fun a => (f a).factorial := by
  have h : Primrec fun x : ℕ × ℕ => (x.1 + 1) * x.2 := by primrec
  refine Primrec.comp (f := Nat.factorial) ((nat_rec₁ 1 h.to₂).of_eq fun n => ?_) hf
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

end Nat

section Int

variable {f g : α → ℤ}

/-- Sums of integers. -/
@[fun_prop]
theorem fun_intAdd (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  int_add.comp hf hg

/-- Differences of integers. -/
@[fun_prop]
theorem fun_intSub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  int_sub.comp hf hg

/-- Opposites of integers. -/
@[fun_prop]
theorem fun_intNeg (hf : Primrec f) : Primrec fun a => -f a :=
  int_neg.comp hf

/-- Products of integers. -/
@[fun_prop]
theorem fun_intMul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  int_mul.comp hf hg

end Int

section Rat

variable {f g : α → ℚ}

/-- Sums of rational numbers. -/
@[fun_prop]
theorem fun_ratAdd (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  rat_add.comp hf hg

/-- Differences of rational numbers. -/
@[fun_prop]
theorem fun_ratSub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  rat_sub.comp hf hg

/-- Opposites of rational numbers. -/
@[fun_prop]
theorem fun_ratNeg (hf : Primrec f) : Primrec fun a => -f a :=
  rat_neg.comp hf

/-- Products of rational numbers. -/
@[fun_prop]
theorem fun_ratMul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  rat_mul.comp hf hg

/-- Inverses of rational numbers. -/
@[fun_prop]
theorem fun_ratInv (hf : Primrec f) : Primrec fun a => (f a)⁻¹ :=
  rat_inv.comp hf

/-- Quotients of rational numbers. -/
@[fun_prop]
theorem fun_ratDiv (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a / g a :=
  rat_div.comp hf hg

/-- Absolute values of rational numbers. -/
@[fun_prop]
theorem fun_ratAbs (hf : Primrec f) : Primrec fun a => |f a| :=
  rat_abs.comp hf

/-- Integers above rational numbers. -/
@[fun_prop]
theorem fun_ratCeil (hf : Primrec f) : Primrec fun a => ⌈f a⌉ :=
  rat_ceil.comp hf

/-- Powers of rational numbers. -/
@[fun_prop]
theorem fun_ratPow {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a :=
  rat_pow.comp hf hg

end Rat

section List

variable {f : α → List β}

/-- Prepending an element. -/
@[fun_prop]
theorem fun_listCons {g : α → β} (hg : Primrec g) (hf : Primrec f) : Primrec fun a => g a :: f a :=
  list_cons.comp hg hf

/-- Concatenation of lists. -/
@[fun_prop]
theorem fun_listAppend {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ++ g a :=
  list_append.comp hf hg

/-- The image of a list under a function with parameters. -/
@[fun_prop]
theorem fun_listMap {g : α → β → γ} (hf : Primrec f) (hg : Primrec fun x : α × β => g x.1 x.2) :
    Primrec fun a => (f a).map (g a) :=
  list_map hf hg

/-- The concatenation of a family of lists with parameters. -/
@[fun_prop]
theorem fun_listFlatMap {g : α → β → List γ} (hf : Primrec f)
    (hg : Primrec fun x : α × β => g x.1 x.2) : Primrec fun a => (f a).flatMap (g a) :=
  list_flatMap hf hg

/-- Sums of lists of natural numbers. -/
@[fun_prop]
theorem fun_natListSum {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).sum :=
  list_sum hf

/-- Products of lists of natural numbers. -/
@[fun_prop]
theorem fun_natListProd {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).prod :=
  (list_prod_of_mul (by primrec)).comp hf

/-- Sums of lists of integers. -/
@[fun_prop]
theorem fun_intListSum {f : α → List ℤ} (hf : Primrec f) : Primrec fun a => (f a).sum :=
  int_list_sum.comp hf

/-- Sums of lists of rational numbers. -/
@[fun_prop]
theorem fun_ratListSum {f : α → List ℚ} (hf : Primrec f) : Primrec fun a => (f a).sum :=
  rat_list_sum.comp hf

/-- Products of lists of integers. -/
@[fun_prop]
theorem fun_intListProd {f : α → List ℤ} (hf : Primrec f) : Primrec fun a => (f a).prod :=
  int_list_prod.comp hf

/-- The number of occurrences of an entry in a list is primitive recursive. -/
@[fun_prop]
theorem fun_listCount [DecidableEq β] {l : α → List β} {x : α → β} (hl : Primrec l)
    (hx : Primrec x) : Primrec fun a => (l a).count (x a) :=
  list_count.comp hl hx

end List

/-- Case distinctions on an equality. -/
@[fun_prop]
theorem fun_ite_eq [DecidableEq β] {f g : α → β} {h k : α → γ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) (hk : Primrec k) : Primrec fun a => if f a = g a then h a else k a :=
  Primrec.ite (Primrec.eq.comp hf hg) hh hk

end Primrec
