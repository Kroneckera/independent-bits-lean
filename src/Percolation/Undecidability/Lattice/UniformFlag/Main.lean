/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.NineUnknowns
public import Percolation.Lattice.LeftContinuity
public import Percolation.Undecidability.Lattice.UniformFlag.Compiler

/-!
# One reduction over a set of biases

Outline: `GUIDE.md` §10.18. Strict violation at the upper endpoint persists to the left. At
zero the scale tests reject every placement. Thus solvability can be tested on any subset of
the closed subcritical interval meeting its interior.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.UniformFlag

variable {d b g : ℕ} {P : PolyList ℕ} {p : unitInterval}

/-- Any violation up to and including the critical point gives a positive integer root. -/
theorem hasPosRoot_of_not_valid_uniformFlagPoly (hd : 2 ≤ d) (hb : 1 ≤ b) (hg : 1 ≤ g)
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hpc : p ≤ criticalBias d)
    (hnv : ¬Valid d p (uniformFlagPoly d b g P)) : P.HasPosRoot := by
  rcases hpc.lt_or_eq with hlt | rfl
  · rcases (show 0 ≤ p from p.property.1).eq_or_lt with h0 | hp
    · subst p
      exact (hnv (valid_zero_uniformFlagPoly hd P)).elim
    exact (not_valid_uniformFlagPoly_iff hd hb hg hP hgP hp hlt).mp hnv
  by_contra hno
  exact hnv (valid_criticalBias_of_forall_lt fun q hq hqc =>
    not_not.mp (mt (not_valid_uniformFlagPoly_iff hd hb hg hP hgP hq hqc).mp hno))

end Percolation.Lattice.UniformFlag

namespace Percolation

open Percolation.Lattice Percolation.Lattice.UniformFlag

/-- The label budget in the plane after reduction to nine unknowns. -/
@[simp] theorem uniformLabels_two_nine : uniformLabels 2 9 = 24 := by decide

/-- The label budget in dimension three after reduction to nine unknowns. -/
@[simp] theorem uniformLabels_three_nine : uniformLabels 3 9 = 77 := by decide

/-- A single computable family of inequalities on the whole subcritical interval. -/
theorem uniformPairReduction : UniformPairReduction :=
  ⟨fun a => uniformFlagDegree a.1 a.2.1 a.2.2,
    fun a => uniformFlagPoly a.1 a.2.1 a.2.2.1 a.2.2.2,
    Primrec.to_comp (by primrec), Primrec.to_comp (by primrec), fun _ _ _ hd hb hg _ hP hgP =>
    ⟨usesLabels_uniformFlagPoly hd hP, degree_uniformFlagPoly_le hP hgP,
      fun _ hp hpc => (not_valid_uniformFlagPoly_iff hd hb hg hP hgP hp hpc).mpr,
      fun _ hpc => hasPosRoot_of_not_valid_uniformFlagPoly hd hb hg hP hgP hpc⟩⟩

/-- Validity at all biases of `I` is equivalent to insolubility, provided that `I` lies below
or at the critical bias and contains a positive subcritical bias. -/
theorem uniform_forall_valid_iff {d b g : ℕ} {P : PolyList ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (hg : 1 ≤ g) (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g)
    {I : Set unitInterval} (hI : ∀ p ∈ I, p ≤ criticalBias d)
    (h : ∃ p ∈ I, 0 < p ∧ p < criticalBias d) :
    (∀ p ∈ I, Valid d p (uniformFlagPoly d b g P)) ↔ ¬P.HasPosRoot := by
  obtain ⟨p, hpI, hp, hpc⟩ := h
  exact ⟨fun hv hr => (not_valid_uniformFlagPoly_iff hd hb hg hP hgP hp hpc).mpr hr (hv p hpI),
    fun hn q hq => not_not.mp fun hnv => hn
      (hasPosRoot_of_not_valid_uniformFlagPoly hd hb hg hP hgP (hI q hq) hnv)⟩

/-- A single computable map and degree bound serve all admissible sets of biases, uniformly
also in the dimension. The input may have any number of variables and any degree. -/
theorem exists_uniform_encoding :
    ∃ (D : ℕ → ℕ) (G : ℕ × PolyList ℕ → PolyList (ℕ × ℕ)), Computable D ∧ Computable G ∧
      ∀ d : ℕ, 2 ≤ d → ∀ P : PolyList ℕ,
        Lattice.UsesLabels (uniformLabels d 9) (G (d, P)) ∧ (G (d, P)).degree ≤ D d ∧
        ∀ I : Set unitInterval, (∀ p ∈ I, p ≤ criticalBias d) →
          (∃ p ∈ I, 0 < p ∧ p < criticalBias d) →
            ((∃ p ∈ I, ¬Valid d p (G (d, P))) ↔ P.HasPosRoot) := by
  obtain ⟨g, Q, hQ, h⟩ := PolyList.exists_computable_nine_unknowns
  obtain ⟨D, G, hD, hG, hcomp⟩ := uniformPairReduction
  refine ⟨fun d => D (d, 9, g + 1), fun a => G (a.1, 9, g + 1, Q a.2),
    hD.comp (Computable.id.pair (Computable.const _)),
    hG.comp (Computable.fst.pair ((Computable.const 9).pair ((Computable.const _).pair
      (hQ.comp Computable.snd)))), fun d hd P => ?_⟩
  obtain ⟨hb, hg, hP⟩ := h P
  obtain ⟨hl, hdeg, hc, hs⟩ := hcomp d 9 (g + 1) hd (by decide) (Nat.succ_pos _) _ hb
    (Nat.le_succ_of_le hg)
  refine ⟨hl, hdeg, fun I hI ⟨p, hpI, hp, hpc⟩ => ?_⟩
  exact ⟨fun ⟨q, hq, hnv⟩ => hP.mp (hs q (hI q hq) hnv),
    fun hr => ⟨p, hpI, hc p hp hpc (hP.mpr hr)⟩⟩

/-- For each admissible set of biases the bounded violation problem encodes all equations. -/
theorem encodesEquations_uniform {d : ℕ} (hd : 2 ≤ d) :
    ∃ D, ∀ I : Set unitInterval, (∀ p ∈ I, p ≤ criticalBias d) →
      (∃ p ∈ I, 0 < p ∧ p < criticalBias d) →
        EncodesEquations (uniformLabels d 9) D fun G => ∃ p ∈ I, ¬Valid d p G := by
  obtain ⟨D, G, _, hG, h⟩ := exists_uniform_encoding
  refine ⟨D d, fun I hI hp => ⟨fun P => G (d, P), hG.comp ((Computable.const d).pair
    Computable.id), fun P => ?_⟩⟩
  obtain ⟨hl, hdeg, he⟩ := h d hd P
  exact ⟨hl, hdeg, he I hI hp⟩

end Percolation
