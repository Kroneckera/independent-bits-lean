/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Influence
public import BernoulliCube.Product

/-!
# Bits of an option type and of a sum type

* `bernExp_option`: the mean over the bits of `Option β`, with the bit `none` taken out.
* `bernExp_ite_inr`: the mean of a function that depends on one more bit.
* `bernProb_forall_inr`: a second family of independent bits is `false` on a set that depends on the
  first one.
-/

@[expose] public section

open Finset

namespace BernoulliCube

/-- The expectation over the bits of an option type: first the bit `none`, then the others. -/
theorem bernExp_option {β : Type*} [Fintype β] [DecidableEq β] (p : Option β → ℝ)
    (F : Bool → (β → Bool) → ℝ) :
    bernExp p (fun ω => F (ω none) fun e => ω (some e)) =
      p none * bernExp (fun e => p (some e)) (F true) +
        (1 - p none) * bernExp (fun e => p (some e)) (F false) := by
  rw [bernExp_split p _ none]
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
  exact congrArg₂ (· + ·) (congrArg _ (bernExp_comp_embedding Function.Embedding.some p (F true)))
    (congrArg _ (bernExp_comp_embedding Function.Embedding.some p (F false)))

/-- One more bit `inr ()` decides which one of two functions of the bits `inl e` is taken. -/
theorem bernExp_ite_inr {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) (q : ℝ)
    (A B : (E → Bool) → ℝ) :
    bernExp (Sum.elim p fun _ : Unit => q)
        (fun ω => if ω (.inr ()) = true then A (ω ∘ .inl) else B (ω ∘ .inl)) =
      q * bernExp p A + (1 - q) * bernExp p B := by
  rw [bernExp_sumElim, ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add]
  refine bernExp_congr p fun x => ?_
  have h := bernExp_prod_apply (fun _ : Unit => q) fun _ b => if b = true then A x else B x
  refine (bernExp_congr _ fun z => ?_).trans (h.trans ((Fintype.prod_unique _).trans ?_))
  · exact (Fintype.prod_unique fun i : Unit => if z i = true then A x else B x).symm
  · simp

/-- **The new edges.** Let the bits `inr a` be `true` with probability `q`, independently of the
bits `inl e`. The probability that the bit `inr a` is `false` for all `a` in a set that depends on
the bits `inl e` is the mean of `(1 - q)` to the power of the size of this set. -/
theorem bernProb_forall_inr {E L : Type*} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (p : E → ℝ) (q : ℝ) (J : (E → Bool) → L → Prop) [∀ x, DecidablePred (J x)] :
    bernProb (Sum.elim p fun _ : L => q) {ω | ∀ a, J (ω ∘ .inl) a → ω (.inr a) = false} =
      bernExp p fun x => ∏ a, if J x a then 1 - q else 1 := by
  classical
  rw [bernProb_def, bernExp_sumElim]
  refine bernExp_congr p fun x => ?_
  have h := bernExp_prod_apply (fun _ : L => q) fun a b => if J x a → b = false then (1 : ℝ) else 0
  refine Eq.trans (bernExp_congr _ fun z => ?_) (h.trans (prod_congr rfl fun a _ => ?_))
  · rw [prod_ite_zero, prod_const_one]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mem_univ, true_implies]
    rfl
  · by_cases hJ : J x a <;> simp [hJ]

end BernoulliCube
