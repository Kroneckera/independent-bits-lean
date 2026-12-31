/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic

/-!
# The polynomial `H` of a map into the star, by profiles

Let `f` be a map from the subsets of a finite set `C` to the star `Mₖ`. The *profile* of a pair of
subsets says for every element in how many of the two sets it lies. If the elements are independent
bits with the biases `p`, then two independent copies of the random set have a given pair of values
with a probability that depends only on the profile `μ` of the pair,
`∏ c, p c ^ μ c * (1 - p c) ^ (2 - μ c)` (`profileWeight`).

Definitions:
* `pairH f μ` is the number of the pairs of the profile `μ` with the values `(⊥, ⊤)` minus the
  number of those with two colors in increasing order (`AtomLT`);
* `evalPair p φ` is the sum of the products of the coefficients `φ μ` and the probabilities of the
  profiles `μ`.

So `evalPair p (pairH f)` is `H = o w - e₂` for the law of `f` under the biases `p`; this is
`evalPair_pairH` in `Mk/Cubic/ProfileEval`.
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ}

/-! ### Two colors in increasing order -/

/-- The values `x` and `y` are two colors in increasing order. -/
def AtomLT (x y : Mk k) : Prop := ∃ i j : Fin k, i < j ∧ x = .atom i ∧ y = .atom j

/-- It is decidable whether two values are colors in increasing order. -/
instance : DecidableRel (AtomLT (k := k)) := fun x y =>
  inferInstanceAs (Decidable (∃ i j : Fin k, i < j ∧ x = .atom i ∧ y = .atom j))

/-- The order of two colors is that of their indices. -/
@[simp] theorem atomLT_atom_atom {i j : Fin k} : AtomLT (.atom i) (.atom j) ↔ i < j := by
  simp [AtomLT]

/-- The bottom is not a color. -/
@[simp] theorem not_atomLT_bot_left (x : Mk k) : ¬AtomLT .bot x := by simp [AtomLT]

/-- The top is not a color. -/
@[simp] theorem not_atomLT_top_left (x : Mk k) : ¬AtomLT .top x := by simp [AtomLT]

/-- The bottom is not a color. -/
@[simp] theorem not_atomLT_bot_right (x : Mk k) : ¬AtomLT x .bot := by simp [AtomLT]

/-- The top is not a color. -/
@[simp] theorem not_atomLT_top_right (x : Mk k) : ¬AtomLT x .top := by simp [AtomLT]

/-- Two values are different colors if they are colors in increasing order, one way or the other. -/
theorem atomLT_or_atomLT_iff {x y : Mk k} :
    AtomLT x y ∨ AtomLT y x ↔ ∃ i j : Fin k, i ≠ j ∧ x = .atom i ∧ y = .atom j := by
  cases x <;> cases y <;> simp [lt_or_lt_iff_ne]

/-! ### Pairs of a profile -/

section Pairs

variable {C : Type*} [DecidableEq C]

/-- The profile of two sets: in how many of them an element lies. -/
def pairProfile (x y : Finset C) (c : C) : ℕ :=
  (if c ∈ x then 1 else 0) + if c ∈ y then 1 else 0

variable [Fintype C]

/-- The number of the pairs of a profile with the values `(⊥, ⊤)`. -/
def pairPoleCount (f : Finset C → Mk k) (μ : C → ℕ) : ℕ :=
  #{q : Finset C × Finset C | pairProfile q.1 q.2 = μ ∧ f q.1 = .bot ∧ f q.2 = .top}

/-- The number of the pairs of a profile with two colors in increasing order. -/
def pairColorCount (f : Finset C → Mk k) (μ : C → ℕ) : ℕ :=
  #{q : Finset C × Finset C | pairProfile q.1 q.2 = μ ∧ AtomLT (f q.1) (f q.2)}

/-- The coefficient of `H = o w - e₂` at the profile `μ`: the pairs with the values `(⊥, ⊤)` minus
the pairs with two colors in increasing order. -/
def pairH (f : Finset C → Mk k) (μ : C → ℕ) : ℝ :=
  pairPoleCount f μ - pairColorCount f μ

end Pairs

/-! ### Evaluation at the biases -/

section Evaluation

variable {ι : Type*} [Fintype ι]

/-- The probability of one tuple of `n` independent copies of the bits with the profile `γ`, for the
biases `p`. -/
def profileWeight (n : ℕ) (p : ι → ℝ) (γ : ι → ℕ) : ℝ :=
  ∏ c, p c ^ γ c * (1 - p c) ^ (n - γ c)

variable (ι) in
/-- The profiles of `n` copies: the functions with values at most `n`. -/
def profilesOf [DecidableEq ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range (n + 1)

variable [DecidableEq ι]

/-- Membership in `profilesOf`. -/
theorem mem_profilesOf {n : ℕ} {γ : ι → ℕ} : γ ∈ profilesOf ι n ↔ ∀ c, γ c ≤ n := by
  simp [profilesOf]

/-- The value at the biases `p` of the polynomial with the coefficients `φ μ`, for the profiles `μ`
of pairs. -/
def evalPair (p : ι → ℝ) (φ : (ι → ℕ) → ℝ) : ℝ :=
  ∑ μ ∈ profilesOf ι 2, φ μ * profileWeight 2 p μ

end Evaluation

end PosetLaws.Mk
