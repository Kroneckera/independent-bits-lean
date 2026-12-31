/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.Experiment

/-!
# The pair-support face

See `GUIDE.md` §10. A port consists of two terminals. If the guard is off, both terminals must
be isolated. Encode such partitions by observations and identify the induced law of a contact
experiment.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-! ### Pair-support rule and correspondence with `PortObs m Empty` -/

/-- The forbidden partitions violating the pair support rule on `Fin m × Bool`: some port `i` has
its two terminals disconnected, yet at least one of them connects to another terminal. -/
def pairSupportForbidden (m : ℕ) : Set (Setoid (Fin m × Bool)) :=
  {π | ∃ i : Fin m, ¬π (i, false) (i, true) ∧
    ∃ (b : Bool) (v : Fin m × Bool), v ≠ (i, b) ∧ π (i, b) v}

/-- The exact-guard-pattern event `[S]` on `Fin m × Bool`. -/
def exactGuardEvent {m : ℕ} (S : Finset (Fin m)) : Set (Setoid (Fin m × Bool)) :=
  {π | ∀ i : Fin m, π (i, false) (i, true) ↔ i ∈ S}

open scoped Classical in
/-- Project a partition on `Fin m × Bool` to a `PortObs m Empty` observation. -/
noncomputable def portObsOfPart {m : ℕ} (π : Setoid (Fin m × Bool)) : PortObs m Empty :=
  (fun i => decide (π (i, false) (i, true)),
    π.comap (Sum.elim Empty.elim fun i => (i, false)))

/-- Reconstruct a pair-support partition on `Fin m × Bool` from a `PortObs m Empty` observation:
each active port contracts its two terminals and uses `y.2`, while each inactive port has both
terminals isolated. -/
def partOfPortObs {m : ℕ} (y : PortObs m Empty) : Setoid (Fin m × Bool) where
  r := fun u v => u = v ∨ (y.1 u.1 = true ∧ y.1 v.1 = true ∧ y.2 (.inr u.1) (.inr v.1))
  iseqv :=
    ⟨fun _ => .inl rfl,
     fun h => h.elim (fun he => .inl he.symm)
       (fun ⟨h1, h2, h3⟩ => .inr ⟨h2, h1, y.2.symm' h3⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨hu, hv, huv⟩
       · exact h2
       · rcases h2 with rfl | ⟨_, hw, hvw⟩
         · exact .inr ⟨hu, hv, huv⟩
         · exact .inr ⟨hu, hw, y.2.trans' huv hvw⟩⟩

/-- On any partition obeying the pair support rule, `partOfPortObs (portObsOfPart π) = π`. -/
theorem partOfPortObs_portObsOfPart {m : ℕ} {π : Setoid (Fin m × Bool)}
    (hπ : π ∉ pairSupportForbidden m) : partOfPortObs (portObsOfPart π) = π := by
  classical
  ext ⟨i, bi⟩ ⟨j, bj⟩
  change ((i, bi) = (j, bj) ∨ (decide (π (i, false) (i, true)) = true ∧
      decide (π (j, false) (j, true)) = true ∧ π (i, false) (j, false))) ↔ π (i, bi) (j, bj)
  simp only [decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hi, hj, hij⟩)
    · rw [h]
    · have hbi : π (i, bi) (i, false) := by
        cases bi
        · exact π.refl' _
        · exact π.symm' hi
      have hbj : π (j, false) (j, bj) := by
        cases bj
        · exact π.refl' _
        · exact hj
      exact π.trans' hbi (π.trans' hij hbj)
  · intro h
    by_cases heq : (i, bi) = (j, bj)
    · exact .inl heq
    · right
      have hi : π (i, false) (i, true) := by
        by_contra hni
        exact hπ ⟨i, hni, bi, (j, bj), Ne.symm heq, h⟩
      have hj : π (j, false) (j, true) := by
        by_contra hnj
        exact hπ ⟨j, hnj, bj, (i, bi), heq, π.symm' h⟩
      have hbi : π (i, false) (i, bi) := by cases bi <;> [exact π.refl' _; exact hi]
      have hbj : π (j, bj) (j, false) := by cases bj <;> [exact π.refl' _; exact π.symm' hj]
      exact ⟨hi, hj, π.trans' hbi (π.trans' h hbj)⟩

/-- `partOfPortObs y` always satisfies the pair support rule. -/
theorem partOfPortObs_notMem_forbidden {m : ℕ} (y : PortObs m Empty) :
    partOfPortObs y ∉ pairSupportForbidden m := by
  rintro ⟨i, hni, b, v, hvne, hrel⟩
  rcases hrel with hEq | ⟨hi, _, _⟩
  · exact hvne hEq.symm
  · exact hni (.inr ⟨hi, hi, y.2.refl' (.inr i)⟩)

/-- `portObsOfPart (partOfPortObs y)` agrees with `y` whenever inactive marks are isolated in `y`.
-/
theorem portObsOfPart_partOfPortObs {m : ℕ} {y : PortObs m Empty}
    (hiso : ∀ i j : Fin m, y.1 i = false → y.2 (.inr i) (.inr j) → i = j) :
    portObsOfPart (partOfPortObs y) = y := by
  classical
  refine Prod.ext (funext fun i => ?_) ?_
  · dsimp [portObsOfPart, partOfPortObs]
    have hfalse : ¬((i, false) = (i, true)) := by simp
    have hrefl : y.2 (.inr i) (.inr i) := y.2.refl' _
    simp only [hfalse, hrefl, false_or, and_true, and_self]
    cases y.1 i <;> rfl
  · ext u v
    rcases u with e | i; · exact Empty.elim e
    rcases v with e | j; · exact Empty.elim e
    change ((i, false) = (j, false) ∨ (y.1 i = true ∧ y.1 j = true ∧ y.2 (.inr i) (.inr j))) ↔
      y.2 (.inr i) (.inr j)
    constructor
    · rintro (h | ⟨_, _, h⟩)
      · have : i = j := congrArg Prod.fst h; subst this; exact y.2.refl' _
      · exact h
    · intro h
      by_cases hij : i = j
      · exact .inl (by rw [hij])
      · right
        have hi : y.1 i = true := by
          cases h1 : y.1 i
          · exact absurd (hiso i j h1 h) hij
          · rfl
        have hj : y.1 j = true := by
          cases h2 : y.1 j
          · exact absurd (hiso j i h2 (y.2.symm' h)) (Ne.symm hij)
          · rfl
        exact ⟨hi, hj, h⟩

open scoped Classical in
/-- The terminal partition law on `Fin m × Bool` induced by a `ContactExperiment m Empty t`. -/
noncomputable def pairLaw {m : ℕ} {t : Fin m → ℝ} (ce : ContactExperiment m Empty t)
    (π : Setoid (Fin m × Bool)) : ℝ :=
  ce.exp fun y => if partOfPortObs y = π then 1 else 0

/-- Integrating a function of the terminal partition amounts to observing the experiment. -/
theorem lawExp_pairLaw {m : ℕ} {t : Fin m → ℝ} (ce : ContactExperiment m Empty t)
    (f : Setoid (Fin m × Bool) → ℝ) :
    lawExp (pairLaw ce) f = ce.exp (f ∘ partOfPortObs) := by
  classical
  simp only [lawExp_apply, pairLaw, ContactExperiment.exp, ContactExperiment.envExp_apply,
    ContactExperiment.condExp, bernExp, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single_of_mem (partOfPortObs (ce.obs z σ)) (mem_univ _)
    fun π _ h => by simp [Ne.symm h]]
  simp [Function.comp_apply, mul_assoc]

open scoped Classical in
/-- Expectation of any event `E` under `pairLaw ce` equals `ce.exp` pulled back by `partOfPortObs`.
-/
theorem lawProb_pairLaw {m : ℕ} {t : Fin m → ℝ} (ce : ContactExperiment m Empty t)
    (E : Set (Setoid (Fin m × Bool))) :
    lawProb (pairLaw ce) E = ce.exp fun y => if partOfPortObs y ∈ E then 1 else 0 := by
  rw [← lawExp_indicator_one, lawExp_pairLaw]
  rfl

end Percolation.SmallDefinable
