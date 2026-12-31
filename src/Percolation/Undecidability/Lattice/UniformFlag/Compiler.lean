/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Clock
public import Percolation.Undecidability.Lattice.UniformFlag.Phase
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Main

/-!
# The bias-independent polynomial from two flag clocks

Outline: `GUIDE.md` §10.18. The planar scale test uses three labels. In other dimensions the
short chain supplies the scale. Both clocks reuse the origin of the scale test, and the marks
carry `d` coordinates each. Neither the polynomial nor its degree bound uses the bias.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- The degree budget of the substitution with the geometric clock and scale blocks. -/
def uniformFlagDegree (d b g : ℕ) : ℕ :=
  ruleDegree (uniformFlagPhase d) (flagClockSyntax d)
    (ruleMargin d b g (flagClockTimeConst d)) d b g

/-- The pair polynomial testing an equation of degree at most `g` in `b` unknowns. -/
def uniformFlagPoly (d b g : ℕ) (P : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  rulePoly (uniformFlagPhase d) (flagClockSyntax d)
    (ruleMargin d b g (flagClockTimeConst d)) d b g P

/-- Unfold the degree budget without evaluating the scale margin. -/
theorem uniformFlagDegree_def (d b g : ℕ) :
    uniformFlagDegree d b g = ruleDegree (uniformFlagPhase d) (flagClockSyntax d)
      (ruleMargin d b g (flagClockTimeConst d)) d b g := rfl

/-- The compiler specializes the substitution rule. -/
theorem uniformFlagPoly_apply (d b g : ℕ) (P : PolyList ℕ) :
    uniformFlagPoly d b g P = rulePoly (uniformFlagPhase d) (flagClockSyntax d)
      (ruleMargin d b g (flagClockTimeConst d)) d b g P := rfl

section Computation

variable {α : Type*} [Primcodable α] {d b g : α → ℕ}

/-- The degree bound is primitive recursive in the three numerical parameters. -/
@[fun_prop] theorem primrec_uniformFlagDegree (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => uniformFlagDegree (d x) (b x) (g x) := by
  unfold uniformFlagDegree
  exact primrec_ruleDegree (primrec_uniformFlagPhase_labels hd) (primrec_uniformFlagPhase_tests hd)
    (primrec_uniformFlagPhase_scale hd) (show Primrec fun x => 2 * d x by primrec)
    (primrec_flagClockTests (hd.comp Primrec.fst) Primrec.snd)
    (primrec_flagClockTime (hd.comp Primrec.fst) Primrec.snd)
    (primrec_flagClockDists (hd.comp Primrec.fst) Primrec.snd)
    (primrec_ruleMargin hd hb hg (primrec_flagClockTimeConst hd)) hd hb hg

/-- Primitive recursiveness of the compiler, including the input polynomial. -/
@[fun_prop] theorem primrec_uniformFlagPoly {P : α → PolyList ℕ} (hd : Primrec d) (hb : Primrec b)
    (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => uniformFlagPoly (d x) (b x) (g x) (P x) := by
  unfold uniformFlagPoly
  exact primrec_rulePoly (primrec_uniformFlagPhase_labels hd) (primrec_uniformFlagPhase_tests hd)
    (primrec_uniformFlagPhase_scale hd) (show Primrec fun x => 2 * d x by primrec)
    (primrec_flagClockTests (hd.comp Primrec.fst) Primrec.snd)
    (primrec_flagClockTime (hd.comp Primrec.fst) Primrec.snd)
    (primrec_flagClockDists (hd.comp Primrec.fst) Primrec.snd)
    (primrec_ruleMargin hd hb hg (primrec_flagClockTimeConst hd)) hd hb hg hP

end Computation

variable {d b g : ℕ} {P : PolyList ℕ} {p : unitInterval}

/-- Counting the fresh labels in the two blocks and the frame gives the advertised budget. -/
theorem ruleLabels_uniformFlag (d b : ℕ) :
    ruleLabels (uniformFlagPhase d).labels (flagClockSyntax d).extraLabels d b =
      uniformLabels d b := by
  rw [ruleLabels_def, uniformFlagPhase_labels, flagClockSyntax_extraLabels, uniformLabels]
  split_ifs with h
  · subst d; omega
  · rw [shortChainLen_def, show b + 3 + d - 1 = b + d + 2 by omega]
    omega

/-- Only increasing pairs below the computed label budget occur. -/
theorem usesLabels_uniformFlagPoly (hd : 2 ≤ d) (hP : P.UsesOnly {i | i < b}) :
    UsesLabels (uniformLabels d b) (uniformFlagPoly d b g P) := by
  have h1 : 1 ≤ d := one_le_two.trans hd
  rw [← ruleLabels_uniformFlag, uniformFlagPoly_apply]
  exact usesLabels_rulePoly _ _ _ hd (one_le_uniformFlagPhase_labels d)
    (usesOnly_uniformFlagPhase_tests d) (usesOnly_uniformFlagPhase_scale d)
    (fun _ _ => usesOnly_flagClockTests h1) (fun _ _ => usesOnly_flagClockTime h1)
    (fun _ _ => usesOnly_flagClockDists h1) hP

/-- The degree budget does not depend on the coefficients of `P`. -/
theorem degree_uniformFlagPoly_le (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) :
    (uniformFlagPoly d b g P).degree ≤ uniformFlagDegree d b g :=
  degree_rulePoly_le _ _ _ d b g hP hgP

/-- At a positive subcritical bias, strict violation is equivalent to solvability. -/
theorem not_valid_uniformFlagPoly_iff (hd : 2 ≤ d) (hb : 1 ≤ b) (hg : 1 ≤ g)
    (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hp : 0 < p) (hpc : p < criticalBias d) :
    ¬Valid d p (uniformFlagPoly d b g P) ↔ P.HasPosRoot := by
  have h1 : 1 ≤ d := one_le_two.trans hd
  exact not_valid_rulePoly_iff hd hb hg (one_le_uniformFlagPhase_labels d)
    (usesOnly_uniformFlagPhase_scale d) (fun _ _ => usesOnly_flagClockTests h1)
    (fun _ _ => usesOnly_flagClockTime h1) (fun _ _ => usesOnly_flagClockDists h1)
    (uniformFlagPhase_sound hd) (uniformFlagPhase_complete hd) (flagClockSyntax_sound hd)
    (flagClockSyntax_complete hd) hp hpc hP hgP

/-- At zero bias no scale block can accept, even for an equation with a root. -/
theorem valid_zero_uniformFlagPoly (hd : 2 ≤ d) (P : PolyList ℕ) :
    Valid d 0 (uniformFlagPoly d b g P) := by
  by_contra hnv
  rw [uniformFlagPoly_apply, rulePoly, not_valid_testPoly_iff] at hnv
  obtain ⟨x, hx⟩ := hnv
  exact not_accepts_uniformFlagPhase_zero hd x
    (AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left
      (AcceptsWithin.left (AcceptsWithin.left hx))))))

end Percolation.Lattice.UniformFlag
