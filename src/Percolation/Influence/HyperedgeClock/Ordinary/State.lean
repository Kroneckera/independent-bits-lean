/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Label
public import Percolation.Influence.HyperedgeClock.Scalar.Constants

/-!
# Disclosures and retained intervals of the hyperedge clock

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*}

/-- Censoring cutoff `H = 3600 ln n`. -/
noncomputable def stepCutoff (n : ℝ) : ℝ :=
  3600 * Real.log n

/-- Stopping mass threshold `M_stop = exp (2 (H + 32) + 100)`. -/
noncomputable def stopThreshold (n : ℝ) : ℝ :=
  Real.exp (2 * (stepCutoff n + 32) + 100)

/-- Qualification mass threshold `s = h² e^{2L}` (uncensored) or `s = d_c² e^{2L}` (censored). -/
noncomputable def stepThresh (n L : ℝ) (cens : Bool) : ℝ :=
  (if cens then n ^ (-4 : ℤ) else hThresh) ^ 2 * Real.exp (2 * L)

/-- The uncensored threshold uses the fixed mass coefficient. -/
@[simp] theorem stepThresh_false (n L : ℝ) :
    stepThresh n L false = hThresh ^ 2 * Real.exp (2 * L) := rfl

/-- The censored threshold uses the inverse fourth power of the scale. -/
@[simp] theorem stepThresh_true (n L : ℝ) :
    stepThresh n L true = (n ^ (-4 : ℤ)) ^ 2 * Real.exp (2 * L) := rfl

/-- Formula for the duration cutoff. -/
theorem stepCutoff_def (n : ℝ) : stepCutoff n = 3600 * Real.log n := rfl

/-- The stopping threshold is positive at every scale. -/
theorem stopThreshold_pos (n : ℝ) : 0 < stopThreshold n := Real.exp_pos _

variable [DecidableEq E]

/-- Hyperedges that have at least one atom with residual mark strictly above `t`. -/
noncomputable def discOpen {m : ℕ} (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) : E → Bool :=
  fun e => by classical exact decide (∃ k : Fin m, π k = e ∧ t < mark k)

/-- Connected-component partition after disclosing all atoms with residual mark `> t`. -/
noncomputable def discPart (G : Network V E) (eqv : Setoid V) {m : ℕ}
    (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) : Setoid V :=
  eqv ⊔ G.conn (discOpen π mark t)

/-- Number of disclosed atoms (mark `> t`) whose hyperedge lies in `v`'s disclosed component. -/
noncomputable def compMass (G : Network V E) (eqv : Setoid V) {m : ℕ}
    (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) (v : V) : ℕ := by
  classical
  exact #{k : Fin m | t < mark k ∧ ∃ w ∈ G.members (π k), discPart G eqv π mark t v w}

/-- Whether `v`'s disclosed component contains either terminal `a` or `b`. -/
def compHasTerm (G : Network V E) (eqv : Setoid V) (a b : V) {m : ℕ}
    (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) (v : V) : Prop :=
  discPart G eqv π mark t v a ∨ discPart G eqv π mark t v b

/-- Whether `v`'s disclosed component passes the arm test at mass threshold `sThr` (contains a
terminal or has disclosed atom mass at least `sThr`). -/
def compPasses (G : Network V E) (eqv : Setoid V) (a b : V) {m : ℕ}
    (π : Fin m → E) (mark : Fin m → ℝ) (t sThr : ℝ) (v : V) : Prop :=
  compHasTerm G eqv a b π mark t v ∨ sThr ≤ (compMass G eqv π mark t v : ℝ)

/-- Whether hyperedge `e` qualifies at `(t, sThr)`: it meets at least two distinct disclosed
components that both pass the arm test. -/
def isQualified (G : Network V E) (eqv : Setoid V) (a b : V) {m : ℕ}
    (π : Fin m → E) (mark : Fin m → ℝ) (t sThr : ℝ) (e : E) : Prop :=
  ∃ u ∈ G.members e, ∃ v ∈ G.members e,
    ¬discPart G eqv π mark t u v ∧
    compPasses G eqv a b π mark t sThr u ∧
    compPasses G eqv a b π mark t sThr v

/-- Retained rate fraction for hyperedge `e` at age `L` and censoring flag `cens`:
`e^{-L}` if qualified, `e^{-2L}` if censored and unqualified, and `0` if uncensored and
unqualified. -/
noncomputable def retFrac (G : Network V E) (a b : V) (eqv : Setoid V) (n L : ℝ) (cens : Bool)
    {m : ℕ} (π : Fin m → E) (mark : Fin m → ℝ) (e : E) : ℝ := by
  classical
  exact if isQualified G eqv a b π mark (Real.exp (-L)) (stepThresh n L cens) e then
    Real.exp (-L)
  else if cens then Real.exp (-2 * L) else 0

variable {m : ℕ} (G : Network V E) (a b : V)

/-- An edge is disclosed exactly when some atom exceeds the threshold. -/
@[simp] theorem discOpen_eq_true (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) (e : E) :
    discOpen π mark t e = true ↔ ∃ k, π k = e ∧ t < mark k := by
  simp only [discOpen, decide_eq_true_eq]

/-- The disclosed partition extends the initial partition. -/
theorem le_discPart (eqv : Setoid V) (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) :
    eqv ≤ discPart G eqv π mark t := le_sup_left

/-- Each disclosed atom contributes at most one unit of mass. -/
theorem compMass_le (eqv : Setoid V) (π : Fin m → E) (mark : Fin m → ℝ) (t : ℝ) (v : V) :
    compMass G eqv π mark t v ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)

/-- Both branches of the retained fraction are nonnegative. -/
theorem retFrac_nonneg (eqv : Setoid V) (n L : ℝ) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    0 ≤ retFrac G a b eqv n L cens π mark e := by
  unfold retFrac
  split_ifs <;> positivity

/-- No edge retains more than the initially undisclosed fraction at a nonnegative age. -/
theorem retFrac_le_exp_neg (eqv : Setoid V) (n : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (cens : Bool) (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    retFrac G a b eqv n L cens π mark e ≤ Real.exp (-L) := by
  unfold retFrac
  split_ifs
  · exact le_rfl
  · exact Real.exp_le_exp.mpr (by linarith only [hL])
  · exact (Real.exp_pos _).le

/-- A mark equal to the retained fraction stays undisclosed. -/
noncomputable def stepExposure (eqv : Setoid V) (n L : ℝ) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) : Exposure E where
  opened e := discOpen π mark (retFrac G a b eqv n L cens π mark e) e
  keep := retFrac G a b eqv n L cens π mark

/-- The clock contracts exactly the edges disclosed by the two tests. -/
noncomputable def nextState (s : ClockState V E) (n L : ℝ) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) : ClockState V E :=
  (stepExposure G a b s.eqv n L cens π mark).child G s

/-- The disclosed edges of a step are those strictly above their retained fractions. -/
@[simp] theorem stepExposure_opened (eqv : Setoid V) (n L : ℝ) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    (stepExposure G a b eqv n L cens π mark).opened e = true ↔
      ∃ k, π k = e ∧ retFrac G a b eqv n L cens π mark e < mark k :=
  discOpen_eq_true _ _ _ _

/-- The residual intensity is the old intensity times its retained fraction. -/
@[simp] theorem nextState_rate (s : ClockState V E) (n L : ℝ) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) (e : E) :
    (nextState G a b s n L cens π mark).rate e =
      retFrac G a b s.eqv n L cens π mark e * s.rate e := rfl

/-- An ordinary step shrinks total intensity by at least the exponential age factor. -/
theorem nextState_totalRate_le [Fintype E] (s : ClockState V E)
    (hs : ∀ e, 0 ≤ s.rate e) (n : ℝ) {L : ℝ} (hL : 0 ≤ L) (cens : Bool)
    (π : Fin m → E) (mark : Fin m → ℝ) :
    (nextState G a b s n L cens π mark).totalRate ≤ Real.exp (-L) * s.totalRate := by
  rw [ClockState.totalRate_def, ClockState.totalRate_def, mul_sum]
  exact sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_right (retFrac_le_exp_neg G a b s.eqv n hL cens π mark e) (hs e)

end Percolation.Influence.HyperedgeClock
