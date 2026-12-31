/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.Displacement
public import Percolation.Influence.Clock.Step.InteriorScan
public import Percolation.Influence.Clock.Step.ScoreIntegral

/-!
# A common displacement estimate for the selected observation

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}
variable {p : DelayParameters} {h θ τ : ℝ} {all : Bool}
  {miss : Bool → L → ℝ → List (E × ℝ) → ℝ}
  {z : Bool} {γ : ArmState L V E}

/-- A speed with this modulus can be compared at a fixed observation age. -/
def SpeedStable {E : Type*} (u : Speed E) (C : ℝ) : Prop :=
  ∀ (v : ℝ), 0 ≤ v → ∀ pre lo rem : List (E × ℝ),
    (∀ q ∈ pre, q.2 ∈ Set.Ioo (0 : ℝ) 1) → (∀ q ∈ lo, q.2 ∈ Set.Ioo (0 : ℝ) 1) → ∀ r,
    u (pre ++ rem) r ≤ u (promoted v pre lo rem) r ∧
      u (promoted v pre lo rem) r ≤ u (pre ++ rem) r + C * v * Real.exp r

omit [Fintype L] [DecidableEq L] in
/-- Marks on a real prefix are sampled from the supplied uniform sequence. -/
theorem ArmState.run_marks (γ : ArmState L V E) (G : Network V E) (s : ClockState V E)
    (all : Bool) (k : ℕ) (W M : ℕ → ℝ) (hM : ∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ q ∈ ((γ.search G s all).run k W M).1, q.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  let sr := γ.search G s all
  have hi : ∀ S D e, sr.chooseNext S D = some e → ∃ x ∈ sr.network.members e, x ∈ S :=
    fun _ _ _ h => (frontier_some h).2.1
  intro q hq
  exact (scanPrefix_incident_marks sr.network sr.partition sr.chooseNext hi sr.allAtoms
    sr.fuel k sr.rate sr.initial sr.done W M hM q hq).2

omit [DecidableEq V] in
/-- The successful arm completion is a regular test at each positive offset. -/
theorem Selection.regular_armTest (H : Selection t M nd.state U) (z : Bool) (γ : ArmState L V E)
    (hh : 0 < h) {b₀ : ℝ} (hb : 0 < b₀) : (nd.armTest t U h z γ).Regular b₀ :=
  { start := hb
    budget := lt_of_lt_of_le zero_lt_one H.budget
    threshold := hh
    test := γ.test_jointTest G nd.state.eqv (if z then b else a)
    measurable := H.measurable γ.label
    perm := fun w w' hww' => H.perm γ.label w w' hww'
    bounds := fun w l => H.bounds γ.label w l }

/-- Joint success survives promotion, including the prior density of the interior event. -/
theorem ClockNode.joint_le_promoted (nd : ClockNode M G a b) (hγ : 0 < nd.armDensity z γ)
    (t : Timing) (U : L → Speed E) (h : ℝ) (all : Bool) (k : ℕ) (W N : ℕ → ℝ) (u : ℝ)
    (lo rem : List (E × ℝ))
    (hlo : ∀ q ∈ lo, 0 < u * (nd.state.rate q.1 - ((γ.search G nd.state all).run k W N).2.1 q.1)) :
    let pre := ((γ.search G nd.state all).run k W N).1
    let A := nd.armTest t U h z γ
    A.event (pre ++ rem) ≤ A.event (promoted u pre lo rem) := by
  intro pre A
  have hc := (nd.compatible z γ hγ).closed
  have ho := (nd.compatible z γ hγ).positive
  exact γ.jointTest_le_promote G nd.state all k W N hc ho (if z then b else a) u lo rem hlo

end Percolation.Influence.Clock
