/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.TickIntegral
public import Percolation.Influence.Clock.Step.Promotion
public import Percolation.Influence.Clock.Step.Retiming
public import Percolation.Influence.Clock.Step.PrefixCost

/-!
# The one-sided delay of an operational clock

The scan omits revealed coordinates, but the placement law still samples them, so the
unscanned word includes the entire interior. The transfer compares two completions at a
fixed observation age, before averaging over physical ages. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {V E L : Type*}

/-- Suppress incidence on the revealed coordinates, without changing their rates. -/
def ArmState.exterior [DecidableEq E] (γ : ArmState L V E) (G : Network V E) : Network V E :=
  ⟨fun e => if e ∈ γ.revealed then ∅ else G.members e⟩

/-- The exterior graph computes the hidden success event with the original completion. -/
theorem ArmState.conn_exterior [DecidableEq E] (γ : ArmState L V E) (G : Network V E)
    (ω : E → Bool) : (γ.exterior G).conn ω =
      G.conn (fun e => if e ∈ γ.revealed then false else ω e) := by
  refine Network.conn_congr fun x y => exists_congr fun e => ?_
  by_cases he : e ∈ γ.revealed <;> simp [exterior, he]

/-- A choice of unexamined incident edge. In the rank scan an edge must leave the
reached set; the atom scan may also read internal edges. -/
noncomputable def frontier (G : Network V E) (all : Bool) (S : Finset V) (D : Finset E) :
    Option E := by
  classical
  exact if h : ∃ e, e ∉ D ∧ (∃ x ∈ G.members e, x ∈ S) ∧
      (all = true ∨ ∃ y ∈ G.members e, y ∉ S) then some h.choose else none

/-- Both exterior searches start at the seed's class. -/
noncomputable def ArmState.search [Fintype V] [Fintype E] [DecidableEq E]
    (γ : ArmState L V E) (G : Network V E) (s : ClockState V E) (all : Bool) : Search V E := by
  classical
  exact ⟨γ.exterior G, s.eqv, frontier (γ.exterior G) all, all, Fintype.card E, s.rate,
    univ.filter fun x => s.eqv γ.seed x, ∅⟩

/-- The positive score at the threshold for age `l`. -/
noncomputable def score (h l : ℝ) (W : ℕ → ℝ) : ℝ := max (waitScore (threshIdx h l) W) 0

/-- The positive score never charges a negative wait deficit. -/
theorem score_nonneg (h l : ℝ) (W : ℕ → ℝ) : 0 ≤ score h l W := le_max_right _ _

/-- Accumulated observed wait score through an endpoint. -/
noncomputable def scoreIntegral (h : ℝ) (x : Tick) (W : ℕ → ℝ) : ℝ :=
  ∫ l in Set.Ioo x.1 x.age, score h l W

/-- The unnormalized density of an interior history on a full word. -/
noncomputable def ArmState.interiorTest [DecidableEq E] (γ : ArmState L V E)
    (w : List (E × ℝ)) : ℝ≥0∞ := by
  classical
  exact if γ.Interior (wordOccupied w) then 1 else 0

/-- The search succeeds precisely on the intersection of the interior and exterior events. -/
noncomputable def ArmState.jointTest [DecidableEq E] (γ : ArmState L V E)
    (G : Network V E) (π : Setoid V) (tgt : V) (w : List (E × ℝ)) : ℝ≥0∞ := by
  classical
  exact if γ.Interior (wordOccupied w) ∧ γ.Success G π tgt (wordOccupied w) then 1 else 0

/-- Parameters of one arm comparison. The positive surprise and the interior are accounted
for separately. -/
structure ArmTest (E : Type*) where
  /-- The clock's age parameters. -/
  timing : Timing
  /-- Speed of the underlying designation. -/
  speed : Speed E
  /-- The joint success and interior indicator. -/
  event : List (E × ℝ) → ℝ≥0∞
  /-- The mass or rank coefficient in the threshold. -/
  threshold : ℝ

namespace ArmTest

variable (A : ArmTest E)

/-- The selected endpoint density restricted to a successful completion. -/
noncomputable def selected (x : Tick) (w : List (E × ℝ)) : ℝ≥0∞ :=
  A.event w * ENNReal.ofReal (endpointWeight A.timing A.speed x w)

/-- The joint survival weight on a successful completion. -/
noncomputable def alive (b l : ℝ) (w : List (E × ℝ)) : ℝ≥0∞ :=
  A.event w * ENNReal.ofReal (survival A.timing A.speed w b l)

/-- Total one-sided loss, including the probability of the triggering event. -/
noncomputable def missed [Fintype E] (r : E → ℝ) (miss : ℝ → List (E × ℝ) → ℝ)
    (b l : ℝ) : ℝ≥0∞ :=
  poissonLIntegral r fun w => A.alive b l w * ENNReal.ofReal (miss l w)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (s : Search V E)

/-- The observed selected integral at a fixed endpoint. A common prefix through the endpoint
allows simultaneous integration of all earlier scores. -/
noncomputable def observed (x : Tick) (f : (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  let u := Real.exp (-x.age)
  s.mean (1 - u) (threshIdx A.threshold x.age) (s.restore u (A.selected x)) f

/-- Selected score, averaged over the unweighted endpoint base measure. -/
noncomputable def observedScore (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ d, A.observed s (b, d) (fun W => ENNReal.ofReal (scoreIntegral A.threshold (b, d) W))
    ∂durationBase A.timing.cut

/-- The constant part of an affine comparison is proportional to the selected duration. -/
noncomputable def elapsed (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal d.1 * poissonLIntegral s.rate (A.selected (b, d))
    ∂durationBase A.timing.cut

end ArmTest

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- Select a single arm of an observation, without the initial density coefficient. -/
noncomputable def ArmState.test (γ : ArmState L V E) (G : Network V E) (π : Setoid V)
    (tgt : V) (t : Timing) (U : Speed E) (h : ℝ) : ArmTest E :=
  ⟨t, U, γ.jointTest G π tgt, h⟩

end Percolation.Influence.Clock
