/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Mathlib.Tactic.DeriveFintype
public import Percolation.Tools.Probability.MarkedPoisson.Marked
public import Percolation.Network.Operations

/-!
# Rates and labels for the two connection clocks

See `GUIDE.md` §11.6. A constant rate of `log 2` corresponds to fair bits. A label event
reads the final partition, so previously exposed edges can be contracted first.
-/

@[expose] public section

open BernoulliCube Finset

namespace ProbabilityTheory

variable {E : Type*}

/-- Fair bits are the occupied coordinates at constant rate `log 2`. -/
@[simp]
theorem rateBias_const_log_two :
    rateBias (fun _ : E => Real.log 2) = fun _ => (1 / 2 : ℝ) := by
  funext i
  simp only [rateBias_apply, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The derivative with respect to common intensity is an influence sum. -/
theorem rateDeriv_eq_sum_mul_influence [Fintype E] [DecidableEq E] (r : E → ℝ)
    (f : (E → Bool) → ℝ) :
    rateDeriv r f = ∑ e, r e * (1 - rateBias r e) * influence (rateBias r) f e := by
  have key : ∀ e, bernExp (rateBias r) (fun ω => f (Function.update ω e true) - f ω) =
      (1 - rateBias r e) * influence (rateBias r) f e := by
    intro e
    rw [bernExp_split (rateBias r) (fun ω => f (Function.update ω e true) - f ω) e,
      influence_eq_sub]
    simp only [Function.update_idem, sub_self, bernExp_const, bernExp_sub, mul_zero, zero_add]
  rw [rateDeriv]
  exact sum_congr rfl fun e _ => by rw [key e]; ring

/-- At fair bias the common intensity derivative has constant coefficient `log 2 / 2`. -/
theorem rateDeriv_const_log_two [Fintype E] [DecidableEq E] (f : (E → Bool) → ℝ) :
    rateDeriv (fun _ : E => Real.log 2) f =
      Real.log 2 / 2 * ∑ e, influence (fun _ : E => (1 / 2 : ℝ)) f e := by
  rw [rateDeriv_eq_sum_mul_influence, rateBias_const_log_two, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- A configuration has positive probability precisely when it respects all zero rates. -/
theorem bernWeight_rateBias_pos_iff [Fintype E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {ω : E → Bool} : 0 < bernWeight (rateBias r) ω ↔ ∀ e, r e = 0 → ω e = false := by
  rw [bernWeight_pos_iff (isBias_rateBias fun e => hr e)]
  refine forall_congr' fun e => ?_
  have h0 : rateBias r e = 0 ↔ r e = 0 := by
    rw [rateBias_apply, sub_eq_zero, eq_comm, Real.exp_eq_one_iff, neg_eq_zero]
  have h1 : rateBias r e ≠ 1 := by
    rw [rateBias_apply]
    intro h
    have := Real.exp_pos (-r e)
    linarith
  simp only [h0, h1, false_implies, and_true]

end ProbabilityTheory

namespace Percolation

/-- Superposing two open configurations joins their connectivity partitions. -/
theorem Network.conn_sup {V E : Type*} (G : Network V E) (x y : E → Bool) :
    G.conn (x ⊔ y) = G.conn x ⊔ G.conn y := by
  refine le_antisymm (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
    (sup_le (G.conn_mono le_sup_left) (G.conn_mono le_sup_right))
  simp only [Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_true] at he
  rcases he with hx | hy
  · exact (le_sup_left : G.conn x ≤ _) (Network.conn_of_mem_members hx ha hb)
  · exact (le_sup_right : G.conn y ≤ _) (Network.conn_of_mem_members hy ha hb)

namespace Influence.Clock

variable {L V E : Type*}

/-- Public information: the partition already disclosed, and the remaining intensities. -/
structure ClockState (V E : Type*) where
  /-- Current contraction. -/
  eqv : Setoid V
  /-- Residual Poisson intensities. -/
  rate : E → ℝ

/-- The sum of the remaining intensities. -/
noncomputable def ClockState.totalRate [Fintype E] (s : ClockState V E) : ℝ := ∑ e, s.rate e

/-- Total intensity as an edge sum. -/
theorem ClockState.totalRate_def [Fintype E] (s : ClockState V E) :
    s.totalRate = ∑ e, s.rate e := rfl

/-- A fixed disclosure, with the open edges seen and the fraction retained on each edge. -/
structure Exposure (E : Type*) where
  /-- Exposed occupied coordinates. -/
  opened : E → Bool
  /-- Fraction of each interval left uninspected. -/
  keep : E → ℝ

/-- An exposure cannot open a zero-rate edge or enlarge an interval. -/
def Exposure.Valid (d : Exposure E) (s : ClockState V E) : Prop :=
  (∀ e, d.keep e ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ e, s.rate e = 0 → d.opened e = false)

/-- Update the public state by exposure. -/
noncomputable def Exposure.child (d : Exposure E) (G : Network V E) (s : ClockState V E) :
    ClockState V E := ⟨s.eqv ⊔ G.conn d.opened, fun e => d.keep e * s.rate e⟩

variable {G : Network V E} {s : ClockState V E} {d : Exposure E}

/-- The exposed open edges are contracted. -/
@[simp] theorem Exposure.child_eqv (d : Exposure E) (G : Network V E) (s : ClockState V E) :
    (d.child G s).eqv = s.eqv ⊔ G.conn d.opened := rfl

/-- The residual rate is multiplied by the retained fraction. -/
@[simp] theorem Exposure.child_rate (d : Exposure E) (G : Network V E) (s : ClockState V E)
    (e : E) : (d.child G s).rate e = d.keep e * s.rate e := rfl

/-- A valid disclosure preserves nonnegative rates. -/
theorem Exposure.Valid.nonneg (hd : d.Valid s) (hs : ∀ e, 0 ≤ s.rate e) (e : E) :
    0 ≤ (d.child G s).rate e := mul_nonneg (hd.1 e).1 (hs e)

/-- Completion after valid exposure respects the support of the original law. -/
theorem Exposure.Valid.support (hd : d.Valid s) {ω : E → Bool}
    (hω : ∀ e, (d.child G s).rate e = 0 → ω e = false) :
    ∀ e, s.rate e = 0 → (d.opened ⊔ ω) e = false := by
  intro e he
  simp only [Pi.sup_apply, hd.2 e he, hω e (by rw [Exposure.child_rate, he, mul_zero]), sup_idem]

/-- A clock model specifies the ports, a test on the completed partition, and the
exposure attached to a transcript. It does not depend on a choice of law on transcripts. -/
structure ClockModel (L V E T : Type*) where
  /-- Edge designated by a label. -/
  edge : L → E
  /-- Near endpoint for each of the two arms. -/
  port : Bool → L → V
  /-- Label test on the completed partition. -/
  event : L → Setoid V → Prop
  /-- Which edges were exposed and the fraction of each rate that remains. -/
  exposure : ClockState V E → T → Exposure E

variable {T : Type*} (M : ClockModel L V E T)

/-- The event denoted by a label on a completion of the current state. -/
def ClockModel.labelEvent (G : Network V E) (s : ClockState V E) (j : L) (ω : E → Bool) : Prop :=
  M.event j (s.eqv ⊔ G.conn ω)

/-- The label of a completion does not depend on when the exposed edges were contracted. -/
theorem ClockModel.labelEvent_child (G : Network V E) (s : ClockState V E) (d : Exposure E)
    (j : L) (ω : E → Bool) :
    M.labelEvent G (d.child G s) j ω ↔ M.labelEvent G s j (d.opened ⊔ ω) := by
  rw [labelEvent, labelEvent, Exposure.child_eqv, Network.conn_sup, sup_assoc]

section Probability

variable [Fintype E] [DecidableEq E]

/-- Ordinary probability of a label. -/
noncomputable def ClockModel.labelProb (G : Network V E) (s : ClockState V E) (j : L) : ℝ :=
  bernProb (rateBias s.rate) {ω | M.labelEvent G s j ω}

/-- The label probability is computed on the residual cube. -/
theorem ClockModel.labelProb_apply (G : Network V E) (s : ClockState V E) (j : L) :
    M.labelProb G s j = bernProb (rateBias s.rate) {ω | M.event j (s.eqv ⊔ G.conn ω)} := rfl

/-- Intensity of a label, before normalizing. -/
noncomputable def ClockModel.intensity (G : Network V E) (s : ClockState V E) (j : L) : ℝ :=
  s.rate (M.edge j) * M.labelProb G s j

/-- Intensity as the product of rate and probability. -/
theorem ClockModel.intensity_apply (G : Network V E) (s : ClockState V E) (j : L) :
    M.intensity G s j = s.rate (M.edge j) * M.labelProb G s j := rfl

/-- Logarithmic potential of a label distribution. -/
noncomputable def ClockModel.potF [Fintype L] (G : Network V E) (s : ClockState V E)
    (post : L → ℝ) : ℝ := ∑ j, post j * Real.log (M.intensity G s j / post j)

/-- Expansion of the label potential. -/
theorem ClockModel.potF_def [Fintype L] (G : Network V E) (s : ClockState V E)
    (post : L → ℝ) : M.potF G s post =
      ∑ j, post j * Real.log (s.rate (M.edge j) * M.labelProb G s j / post j) := rfl

end Probability

/-- An oriented label, with the two ports held fixed under subsequent contractions. -/
structure PortLabel (V E : Type*) where
  /-- The designated hyperedge. -/
  edge : E
  /-- Its port in the first terminal component. -/
  portA : V
  /-- Its port in the second terminal component. -/
  portB : V
  deriving DecidableEq, Fintype

/-- Select the port belonging to the specified arm. -/
def PortLabel.port (arm : Bool) (j : PortLabel V E) : V := if arm then j.portB else j.portA

/-- The first arm is based at the first port. -/
@[simp] theorem PortLabel.port_false (j : PortLabel V E) : port false j = j.portA := rfl

/-- The second arm is based at the second port. -/
@[simp] theorem PortLabel.port_true (j : PortLabel V E) : port true j = j.portB := rfl

end Influence.Clock
end Percolation
