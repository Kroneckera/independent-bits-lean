/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.Partrec
public import Mathlib.Computability.Halting

/-!
# Hilbert's tenth problem

Some Diophantine set of natural numbers is not decidable (`Dioph.exists_not_computablePred`): the
halting problem is recursively enumerable and not decidable (Mathlib's
`ComputablePred.halting_problem_re`, `ComputablePred.halting_problem`), and every recursively
enumerable set is Diophantine (`Dioph.of_rePred`). Hence no algorithm decides, for each `a`,
whether a fixed polynomial equation with parameter `a` has a solution in natural numbers.

This is Theorem 7.4 of M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80
(1973), §7, which reaches it by a diagonal argument on a universal Diophantine set; here the
undecidable set is the halting problem instead.
-/

@[expose] public section

/-- A recursively enumerable predicate composed with a computable function is recursively
enumerable. -/
theorem REPred.comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop} (hp : REPred p)
    {f : α → β} (hf : Computable f) : REPred fun a => p (f a) :=
  Partrec.comp hp hf

/-- Some recursively enumerable set of natural numbers is not decidable: the halting problem. -/
theorem REPred.exists_not_computablePred :
    ∃ S : Set ℕ, REPred (· ∈ S) ∧ ¬ComputablePred (· ∈ S) := by
  refine ⟨{k : ℕ | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code k) 0).Dom}, ?_, ?_⟩
  · exact (ComputablePred.halting_problem_re 0).comp (Computable.ofNat Nat.Partrec.Code)
  · rintro ⟨d, hc⟩
    apply ComputablePred.halting_problem 0
    have key : ∀ c : Nat.Partrec.Code,
        (Encodable.encode c ∈
          {k : ℕ | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code k) 0).Dom}) ↔
          (Nat.Partrec.Code.eval c 0).Dom := fun c => by
      simp only [Set.mem_ofPred_eq, Denumerable.ofNat_encode]
    refine ⟨fun c => decidable_of_iff _ (key c), ?_⟩
    refine (hc.comp Computable.encode).of_eq fun c => ?_
    exact decide_eq_decide.mpr (key c)

/-- **Hilbert's tenth problem** (negative answer): some Diophantine set of natural numbers is not
decidable. -/
theorem Dioph.exists_not_computablePred :
    ∃ S : Set ℕ, Dioph {v : Fin 1 → ℕ | v 0 ∈ S} ∧ ¬ComputablePred (· ∈ S) := by
  obtain ⟨S, hre, hnc⟩ := REPred.exists_not_computablePred
  refine ⟨S, Dioph.of_rePred ?_, hnc⟩
  exact hre.comp (Computable.fin_app.comp Computable.id (Computable.const 0))
