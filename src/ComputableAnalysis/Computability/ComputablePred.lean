/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Partrec
public import Mathlib.Computability.Reduce

/-!
# Closure properties of decidable predicates

A decidable (computable) predicate stays decidable after a computable substitution
(`ComputablePred.comp`), after a conjunction with another decidable predicate
(`ComputablePred.and`), and after an existential quantifier over the members of a list computed
from the input (`ComputablePred.exists_mem_list`): the decisions of the members form a computable
list of Boolean values. The same properties of computably enumerable predicates are in
`ComputableAnalysis.Computability.RE`.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967,
  §5.1.
-/

@[expose] public section

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- A decidable predicate composed with a computable function is decidable. -/
theorem comp {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a => p (f a) :=
  computable_of_manyOneReducible ⟨f, hf, fun _ => Iff.rfl⟩ hp

/-- The conjunction of two decidable predicates is decidable. -/
theorem and {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  obtain ⟨f, hf, rfl⟩ := computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := computable_iff.1 hq
  exact computable_iff.2 ⟨fun a => f a && g a, Primrec.and.to_comp.comp hf hg, by simp⟩

/-- An existential quantifier over the members of a computable list preserves decidability. -/
theorem exists_mem_list {L : α → List β} (hL : Computable L) {p : α → β → Prop}
    (hp : ComputablePred fun x : α × β => p x.1 x.2) :
    ComputablePred fun a => ∃ b ∈ L a, p a b := by
  obtain ⟨f, hf, hpf⟩ := computable_iff.1 hp
  have hp' : ∀ a b, p a b ↔ f (a, b) = true := fun a b => iff_of_eq (congrFun hpf (a, b))
  refine computable_iff.2 ⟨fun a => ((L a).map fun b => f (a, b)).any id, ?_, funext fun a => ?_⟩
  · exact (Primrec.list_any (p := fun (_ : List Bool) (x : Bool) => x) Primrec.id
      Primrec.snd).to_comp.comp (Computable.list_map hL hf)
  · simp [hp']

end ComputablePred
