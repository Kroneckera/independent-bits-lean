/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Decidable.NetworkValidity
public import Percolation.Undecidability.Main

/-!
# No computable bound for the counterexamples

If a polynomial in the masses is negative at the law of some hub network, how many hidden vertices
must this network have? For `n ≥ 36` terminals no computable function of the polynomial is a bound,
not even for polynomials of a fixed degree (`hubNoBoundForCounterexamples`): for a bounded number of
hidden vertices validity is decidable (`computablePred_forall_card_hidden_le_eval_nonneg`), and for
all hub networks together it is not.
-/

@[expose] public section

open BernoulliCube
open scoped Percolation.Codes
open PosetLaws

namespace Percolation

/-- **No bound for the counterexamples.** For some degree bound `D` and every `n ≥ 36`: for every
computable function `β` from polynomials to numbers there is an integer polynomial `Q` of degree at
most `D` in the masses that is negative at the law of some hub network with `n` terminals, but at no
law of a hub network with at most `β Q` hidden vertices. -/
theorem hubNoBoundForCounterexamples : ∃ D : ℕ, ∀ n : ℕ, 36 ≤ n →
    ∀ β : PolyList (Setoid (Fin n)) → ℕ, Computable β →
      ∃ Q : PolyList (Setoid (Fin n)), Q.degree ≤ D ∧ (∃ μ ∈ hubLaws (Fin n), Q.eval μ < 0) ∧
        ∀ (h m : ℕ) (N : Network (Fin n ⊕ Fin h) (Fin m)) (p : Fin m → ℝ), h ≤ β Q → N.IsBond →
          (∀ e, ((N.members e).filter fun v => v.isRight).card ≤ 1) → IsBias p →
            0 ≤ Q.eval (N.termLaw Sum.inl p) := by
  obtain ⟨D, hD⟩ := hubPolynomialComplete
  refine ⟨D, fun n hn β hβ => ?_⟩
  by_contra! hcon
  have hdeg : ComputablePred fun Q : PolyList (Setoid (Fin n)) => Q.degree ≤ D :=
    (Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const D)).computablePred
  have hbounded := ComputablePred.comp
    (computablePred_forall_card_hidden_le_eval_nonneg n) (Computable.id.pair hβ)
  refine (hD n hn).2.2.1 ((ComputablePred.and hdeg hbounded).to_re.of_eq fun Q => ?_)
  refine and_congr_right fun hQ => ⟨fun H μ hμ => ?_, fun H h m N p _ hN hN' hp =>
    H _ ⟨h, m, N, p, hN, hN', hp, rfl⟩⟩
  by_contra! hneg
  obtain ⟨h, m, N, p, hh, hN, hN', hp, hlt⟩ := hcon Q hQ ⟨μ, hμ, hneg⟩
  exact hlt.not_ge (H h m N p hh hN hN' hp)

end Percolation
