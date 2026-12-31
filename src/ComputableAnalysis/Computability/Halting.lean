/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.PartrecCode.Enum
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# The halting sets of natural numbers

Mathlib states the halting problem for codes (`ComputablePred.halting_problem`,
`ComputablePred.halting_problem_re`, `ComputablePred.halting_problem_not_re`). This file states it
for two sets of natural numbers: the numbers of the programs that stop on `0`
(`Nat.Partrec.Code.haltSet`), the usual reference set of many-one reductions, and the numbers of the
programs that stop on their own number (`Nat.Partrec.Code.diagonalHaltSet`). Both are computably
enumerable, their complements are not, and they are not decidable. Both are complete: every
computably enumerable predicate `p` on a `Primcodable` type reduces to them, since to `a` one
assigns a program that forgets its input and searches for a confirmation of `p a`.

## Main definitions

* `Nat.Partrec.Code.haltSet c`: the code numbered `c` halts on `0`.
* `Nat.Partrec.Code.diagonalHaltSet e`: the code numbered `e` halts on `e`.

## Main statements

* `Nat.Partrec.Code.rePred_haltSet`, `Nat.Partrec.Code.not_rePred_not_haltSet`,
  `Nat.Partrec.Code.not_computablePred_haltSet`, and the same for `diagonalHaltSet`.
* `REPred.manyOneReducible_haltSet`, `REPred.manyOneReducible_diagonalHaltSet`: **the halting
  problem is complete**.
* `Nat.Partrec.Code.not_rePred_of_manyOneReducible`,
  `Nat.Partrec.Code.not_computablePred_of_manyOneReducible`: a predicate to which the complement of
  the halting set reduces is not computably enumerable, and one to which the halting set reduces is
  not decidable.

## References

* E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316.
* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §5.2 (the set `K` is recursively enumerable and not recursive) and §7.1 (many-one
  reducibility).
* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter I, §4.
-/

@[expose] public section

namespace Nat.Partrec.Code

/-- The halting set: the numbers `c` whose code halts on `0`. -/
def haltSet (c : ℕ) : Prop :=
  (eval (Denumerable.ofNat Code c) 0).Dom

/-- The halting set is computably enumerable. -/
theorem rePred_haltSet : REPred haltSet :=
  (ComputablePred.halting_problem_re 0).preimage (Computable.ofNat _)

/-- The complement of the halting set is not computably enumerable. -/
theorem not_rePred_not_haltSet : ¬REPred fun c => ¬haltSet c := fun h =>
  ComputablePred.halting_problem_not_re 0
    (REPred.of_eq (h.preimage Computable.encode) fun c => by
      simp only [haltSet, Denumerable.ofNat_encode])

/-- The halting set is not decidable. -/
theorem not_computablePred_haltSet : ¬ComputablePred haltSet := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible
      ⟨Encodable.encode, Computable.encode, fun c => by simp [haltSet, Denumerable.ofNat_encode]⟩
      h)

/-- A predicate to which the complement of the halting set reduces is not computably
enumerable. -/
theorem not_rePred_of_manyOneReducible {α : Type*} [Primcodable α] {q : α → Prop}
    (h : (fun c => ¬haltSet c) ≤₀ q) : ¬REPred q := fun hq => by
  obtain ⟨g, hg, hgq⟩ := h
  exact not_rePred_not_haltSet ((hq.preimage hg).of_eq fun c => (hgq c).symm)

/-- A predicate to which the halting set reduces is not decidable. -/
theorem not_computablePred_of_manyOneReducible {α : Type*} [Primcodable α] {q : α → Prop}
    (h : haltSet ≤₀ q) : ¬ComputablePred q := fun hq =>
  not_computablePred_haltSet (ComputablePred.computable_of_manyOneReducible h hq)

/-- The diagonal halting set: the numbers `e` such that program `e` stops on the input `e`. -/
def diagonalHaltSet (e : ℕ) : Prop :=
  (eval (Denumerable.ofNat Code e) e).Dom

/-- The diagonal halting set is computably enumerable. -/
theorem rePred_diagonalHaltSet : REPred diagonalHaltSet :=
  (eval_part.comp (Computable.ofNat Code) Computable.id).dom_re

/-- **The complement of the diagonal halting set is not computably enumerable**: a program that
stops exactly on this complement would stop on its own number if and only if it does not. -/
theorem not_rePred_not_diagonalHaltSet : ¬REPred fun e => ¬diagonalHaltSet e := fun h => by
  obtain ⟨c, hc⟩ := h.exists_code
  have := hc (Encodable.encode c)
  simp only [diagonalHaltSet, Denumerable.ofNat_encode, Encodable.encode_nat] at this
  exact (iff_not_self this.symm).elim

/-- The diagonal halting set is not decidable. -/
theorem not_computablePred_diagonalHaltSet : ¬ComputablePred diagonalHaltSet := fun h =>
  not_rePred_not_diagonalHaltSet h.not.to_re

/-- For a computably enumerable predicate `p` there is a computable family of programs `g a` that
do not look at their input: `g a` stops on every input if `p a` holds, and on no input otherwise. -/
theorem exists_computable_eval_dom_iff_forall {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) : ∃ g : α → Code, Computable g ∧ ∀ a n, ((g a).eval n).Dom ↔ p a := by
  obtain ⟨g, hg, h⟩ := exists_computable_eval_dom_iff (p := fun a (_ : ℕ) => p a)
    (hp.preimage Computable.fst)
  exact ⟨g, hg, fun a n => h a n⟩

end Nat.Partrec.Code

open Nat.Partrec (Code)

variable {α : Type*} [Primcodable α] {p : α → Prop}

/-- **The halting problem is complete**: every computably enumerable predicate reduces to the
diagonal halting set. -/
theorem REPred.manyOneReducible_diagonalHaltSet (hp : REPred p) : p ≤₀ Code.diagonalHaltSet := by
  obtain ⟨g, hg, h⟩ := Code.exists_computable_eval_dom_iff_forall hp
  refine ⟨fun a => Encodable.encode (g a), Computable.encode.comp hg, fun a => ?_⟩
  simp only [Code.diagonalHaltSet, Denumerable.ofNat_encode, h]

/-- Every computably enumerable predicate reduces to the set of the programs that stop on `0`. -/
theorem REPred.manyOneReducible_haltSet (hp : REPred p) : p ≤₀ Code.haltSet := by
  obtain ⟨g, hg, h⟩ := Code.exists_computable_eval_dom_iff_forall hp
  refine ⟨fun a => Encodable.encode (g a), Computable.encode.comp hg, fun a => ?_⟩
  simp only [Code.haltSet, Denumerable.ofNat_encode, h]
