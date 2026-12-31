/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Product
public import Percolation.Law.Classes
public import Percolation.Law.Probability
public import Percolation.Network.Operations
public import Percolation.Law.Transform

/-!
# Serial stages and their assembly

A stage has two ordered ends, a common set of probes and private hidden vertices.
A chain identifies consecutive ends and the copies of each probe.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- The partition with sole nonsingleton block `{inl false, inl true}`. -/
def serialAnchorBlock (I : Type*) : Setoid (Bool ⊕ I) :=
  Setoid.block ({.inl false, .inl true} : Set (Bool ⊕ I))

/-- A single independent stage of a serial chain: vertices are the two ends (`Bool`), local copies
of the probes (`I`), and private hidden vertices (`Fin numHidden`). -/
structure SerialStage (I : Type*) where
  /-- Number of private hidden vertices in the stage. -/
  numHidden : ℕ
  /-- Number of edges in the stage. -/
  numEdges : ℕ
  /-- Underlying bond network on `Bool ⊕ I ⊕ Fin numHidden`. -/
  net : Network (Bool ⊕ I ⊕ Fin numHidden) (Fin numEdges)
  /-- Independent opening probabilities of the stage edges. -/
  bias : Fin numEdges → ℝ
  /-- Every edge has at most two endpoints. -/
  isBond : net.IsBond
  /-- Edge biases lie in `[0, 1]`. -/
  isBias : IsBias bias

namespace SerialStage

variable {I : Type*} (S : SerialStage I)

/-- The two ends are disconnected within this stage. -/
def breakEvent : Set (Fin S.numEdges → Bool) :=
  {ω | ¬S.net.conn ω (.inl false) (.inl true)}

/-- A probe reaches the indicated end of this stage. -/
def hitEvent (b : Bool) (i : I) : Set (Fin S.numEdges → Bool) :=
  {ω | S.net.conn ω (.inr (.inl i)) (.inl b)}

/-- Membership in the break event is disconnection of the two ends. -/
@[simp] theorem mem_breakEvent {ω : Fin S.numEdges → Bool} :
    ω ∈ S.breakEvent ↔ ¬S.net.conn ω (.inl false) (.inl true) := Iff.rfl

/-- Membership in a hit event is connectivity to the specified end. -/
@[simp] theorem mem_hitEvent {b : Bool} {i : I} {ω : Fin S.numEdges → Bool} :
    ω ∈ S.hitEvent b i ↔ S.net.conn ω (.inr (.inl i)) (.inl b) := Iff.rfl

/-- Probe `i` hits either end within the stage (`Y_{zi}`). -/
def hitsEnd (i : I) (ω : Fin S.numEdges → Bool) : Prop :=
  ω ∈ S.hitEvent false i ∨ ω ∈ S.hitEvent true i

/-- Probes `i ≠ j` form a local free pair: connected to each other, both missing both ends. -/
def isFreePair (i j : I) (ω : Fin S.numEdges → Bool) : Prop :=
  i ≠ j ∧ S.net.conn ω (.inr (.inl i)) (.inr (.inl j)) ∧ ¬S.hitsEnd i ω ∧ ¬S.hitsEnd j ω

/-- Intact with no probe hits. -/
def intactNoHits (ω : Fin S.numEdges → Bool) : Prop :=
  ω ∉ S.breakEvent ∧ ∀ i, ¬S.hitsEnd i ω

/-- A stage is *parallel* if its edges and hidden vertices split into pieces indexed by `Option I`
(meeting only at `{left, right}`) where piece `some i` touches at most probe `i` and piece `none`
touches no probe. -/
def IsParallel : Prop :=
  ∃ (eOwner : Fin S.numEdges → Option I) (vOwner : Fin S.numHidden → Option I),
    (∀ e i, Sum.inr (Sum.inl i) ∈ S.net.members e → eOwner e = some i) ∧
    ∀ e v, Sum.inr (Sum.inr v) ∈ S.net.members e → vOwner v = eOwner e

/-- A stage is *exceptional* if at most two probes have incident bonds. -/
def IsExceptional : Prop :=
  ∃ i₀ j₀ : I, i₀ ≠ j₀ ∧ ∀ k : I, k ≠ i₀ → k ≠ j₀ →
    ∀ e, Sum.inr (Sum.inl k) ∉ S.net.members e

/-- Stage break probability `d_z = Pr(F_z)`. -/
noncomputable def breakProb : ℝ :=
  bernProb S.bias S.breakEvent

/-- Stage hit probability `θ_{zi} = Pr(Y_{zi})`. -/
noncomputable def hitProb (i : I) : ℝ :=
  bernProb S.bias {ω | S.hitsEnd i ω}

/-- Stage miss probability `q_{zi} = 1 - Pr(Y_{zi})`. -/
noncomputable def missProb (i : I) : ℝ :=
  1 - S.hitProb i

/-- Break with no probe hits `B_z = Pr(F_z, ∀ i, ¬Y_{zi})` (counting free pairs as no hits). -/
noncomputable def breakNoHitsProb : ℝ :=
  bernProb S.bias {ω | ω ∈ S.breakEvent ∧ ∀ i, ¬S.hitsEnd i ω}

/-- Product of stage miss probabilities `D_z = ∏_i q_{zi}`. -/
noncomputable def allMissProd [Fintype I] : ℝ :=
  ∏ i : I, S.missProb i

/-- Normalized break weight `α_z = B_z / D_z`. -/
noncomputable def alpha [Fintype I] : ℝ :=
  S.breakNoHitsProb / S.allMissProd

/-- Local free-pair probability `ℓ_{z, ij}`. -/
noncomputable def freePairProb (i j : I) : ℝ :=
  bernProb S.bias {ω | S.isFreePair i j ω}

/-- Local hit covariance `χ_{z, ij} = Cov(1_{Y_{zi}}, 1_{Y_{zj}})`. -/
noncomputable def hitCov (i j : I) : ℝ :=
  bernCov S.bias ({ω | S.hitsEnd i ω}.indicator 1) ({ω | S.hitsEnd j ω}.indicator 1)

/-- Closing edges preserves a break. -/
theorem isLowerSet_breakEvent : IsLowerSet S.breakEvent :=
  fun _ _ h hω hc => hω (S.net.conn_mono h hc)

/-- Opening edges preserves a hit. -/
theorem isUpperSet_hitEvent (b : Bool) (i : I) : IsUpperSet (S.hitEvent b i) :=
  fun _ _ h hω => S.net.conn_mono h hω

/-- Opening edges preserves a connection to at least one end. -/
theorem isUpperSet_hitsEnd (i : I) : IsUpperSet {ω | S.hitsEnd i ω} :=
  (S.isUpperSet_hitEvent false i).union (S.isUpperSet_hitEvent true i)

/-- A break excludes simultaneous hits on opposite sides. -/
theorem not_hit_of_break {ω : Fin S.numEdges → Bool} (h : ω ∈ S.breakEvent) {i : I} {b : Bool}
    (hi : ω ∈ S.hitEvent b i) : ω ∉ S.hitEvent (!b) i := by
  intro hj
  have e := (S.net.conn ω).trans' ((S.net.conn ω).symm' hi) hj
  cases b
  · exact h e
  · exact h ((S.net.conn ω).symm' e)

/-- Decompose a hit by giving priority to the opposite side. -/
theorem hitsEnd_iff_break_hit_or_hit (b : Bool) (i : I) (ω : Fin S.numEdges → Bool) :
    S.hitsEnd i ω ↔ (ω ∈ S.breakEvent ∧ ω ∈ S.hitEvent b i) ∨ ω ∈ S.hitEvent (!b) i := by
  have h : S.hitsEnd i ω ↔ ω ∈ S.hitEvent b i ∨ ω ∈ S.hitEvent (!b) i := by
    cases b
    · exact Iff.rfl
    · exact or_comm
  rw [h]
  by_cases hb : ω ∈ S.breakEvent
  · simp only [hb, true_and]
  · have hc := not_not.mp (S.mem_breakEvent.not.mp hb)
    have hh : ω ∈ S.hitEvent b i → ω ∈ S.hitEvent (!b) i := by
      intro hi
      cases b
      · exact (S.net.conn ω).trans' hi hc
      · exact (S.net.conn ω).trans' hi ((S.net.conn ω).symm' hc)
    exact ⟨fun h' => Or.inr (h'.elim hh id), fun h' => h'.imp And.right id⟩

/-- Harris comparison for a hit on either specified side during a break. -/
theorem bernProb_break_hit_le (b : Bool) (i j : I) :
    bernProb S.bias (S.breakEvent ∩ S.hitEvent b i ∩ {ω | S.hitsEnd j ω}) ≤
      bernProb S.bias (S.breakEvent ∩ S.hitEvent b i) * S.hitProb j + S.hitCov i j := by
  let A := S.breakEvent ∩ S.hitEvent b i
  let B := S.hitEvent (!b) i
  let Y := {ω | S.hitsEnd j ω}
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ ha => S.not_hit_of_break ha.1 ha.2
  have hpart : {ω | S.hitsEnd i ω} = A ∪ B := Set.ext (S.hitsEnd_iff_break_hit_or_hit b i)
  have hcov : S.hitCov i j =
      bernProb S.bias ({ω | S.hitsEnd i ω} ∩ Y) - S.hitProb i * S.hitProb j := by
    rw [hitCov, bernCov_indicator_one]; rfl
  have hsum : S.hitProb i = bernProb S.bias A + bernProb S.bias B := by
    rw [hitProb, hpart, bernProb_union_disjoint S.bias hdisj]
  have hh : bernProb S.bias B * S.hitProb j ≤ bernProb S.bias (B ∩ Y) :=
    bernProb_mul_le_bernProb_inter S.isBias (S.isUpperSet_hitEvent (!b) i) (S.isUpperSet_hitsEnd j)
  rw [hcov, hpart, Set.union_inter_distrib_right, bernProb_union_disjoint S.bias
    (hdisj.mono Set.inter_subset_left Set.inter_subset_left), hsum]
  change bernProb S.bias (A ∩ Y) ≤ bernProb S.bias A * S.hitProb j + _
  linarith only [hh]

open scoped Classical in
/-- Record which side is hit, with priority to the left outside the break event. -/
noncomputable def probeState (ω : Fin S.numEdges → Bool) (i : I) : Option Bool :=
  if ω ∈ S.hitEvent false i then some false else if ω ∈ S.hitEvent true i then some true else none

/-- The missing state means neither end is reached. -/
@[simp] theorem probeState_eq_none {ω : Fin S.numEdges → Bool} {i : I} :
    S.probeState ω i = none ↔ ¬S.hitsEnd i ω := by
  classical
  simp only [probeState, hitsEnd]; split_ifs <;> simp_all

/-- On a break, the state recovers each oriented hit event. -/
theorem probeState_eq_some {ω : Fin S.numEdges → Bool} (h : ω ∈ S.breakEvent) (i : I) (b : Bool) :
    S.probeState ω i = some b ↔ ω ∈ S.hitEvent b i := by
  classical
  by_cases hl : ω ∈ S.hitEvent false i
  · have hr : ω ∉ S.hitEvent true i := S.not_hit_of_break h hl
    cases b <;> simp only [probeState, hl, hr, ↓reduceIte, Option.some.injEq]; decide
  · cases b <;> simp only [probeState, hl, ↓reduceIte] <;> split_ifs <;> simp_all

/-- Weight of an individual state relative to a break with no hits. -/
noncomputable def stateWeight (i : I) : Option Bool → ℝ
  | none => 1
  | some b => bernProb S.bias {ω | ω ∈ S.breakEvent ∧ ω ∈ S.hitEvent b i ∧
      ∀ j, j ≠ i → ¬S.hitsEnd j ω} / S.breakNoHitsProb

/-- Missing is the reference state. -/
@[simp] theorem stateWeight_none (i : I) : S.stateWeight i none = 1 := rfl

end SerialStage

/-- A valid serial chain of `len ≥ 1` stages with the structural and positivity properties forced
by `O > 0, A > 0, Z = 0`. -/
structure SerialChain (I : Type*) [Fintype I] [DecidableEq I] where
  /-- Number of stages in series. -/
  len : ℕ
  /-- At least one stage. -/
  len_pos : 0 < len
  /-- The stages in order from `a = v_0` to `b = v_len`. -/
  stages : Fin len → SerialStage I
  /-- Each stage is parallel or exceptional. -/
  stage_kind : ∀ z, (stages z).IsParallel ∨ (stages z).IsExceptional
  /-- No free pair can occur on an intact stage. -/
  no_freePair_of_intact : ∀ z ω i j, ω ∉ (stages z).breakEvent → ¬(stages z).isFreePair i j ω
  /-- Each stage has a positive-probability intact path avoiding all probes. -/
  intactNoHits_pos : ∀ z, 0 < bernProb (stages z).bias {ω | (stages z).intactNoHits ω}
  /-- Whenever a stage can break, it can break with no probe hits (`d_z > 0 → B_z > 0`). -/
  breakNoHits_pos : ∀ z, 0 < (stages z).breakProb → 0 < (stages z).breakNoHitsProb

namespace SerialChain

variable {I : Type*} [Fintype I] [DecidableEq I] (C : SerialChain I)

/-- Vertex type of the assembled serial network: junctions `Fin (len + 1)`, probes `I`, and
per-stage hidden vertices. -/
abbrev Vert := Fin (C.len + 1) ⊕ I ⊕ Σ z : Fin C.len, Fin (C.stages z).numHidden

/-- Edge type of the assembled serial network: disjoint union of stage edge sets. -/
abbrev Edge := Σ z : Fin C.len, Fin (C.stages z).numEdges

/-- Embedding of stage `z`'s vertices into `C.Vert`. -/
def embedVert (z : Fin C.len) : Bool ⊕ I ⊕ Fin (C.stages z).numHidden → C.Vert
  | .inl false => .inl z.castSucc
  | .inl true => .inl z.succ
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr v) => .inr (.inr ⟨z, v⟩)

/-- The assembled bond network of the serial chain. -/
def toNetwork : Network C.Vert C.Edge where
  members e := ((C.stages e.1).net.members e.2).image (C.embedVert e.1)

/-- The product bias vector of the assembled serial chain. -/
def toBias : C.Edge → ℝ := fun e => (C.stages e.1).bias e.2

/-- The terminal map placing `false ↦ v_0`, `true ↦ v_len`, `i ↦ probe i`. -/
def termMap : Bool ⊕ I → C.Vert
  | .inl false => .inl 0
  | .inl true => .inl (Fin.last C.len)
  | .inr i => .inr (.inl i)

/-- The terminal-partition law of the serial chain. -/
noncomputable def chainLaw : Setoid (Bool ⊕ I) → ℝ :=
  C.toNetwork.termLaw C.termMap C.toBias

/-- The assembled network has only bonds. -/
theorem isBond_toNetwork : C.toNetwork.IsBond := fun e =>
  Finset.card_image_le.trans ((C.stages e.1).isBond e.2)

/-- The assembled bias vector is admissible. -/
theorem isBias_toBias : IsBias C.toBias := fun e => (C.stages e.1).isBias e.2

/-- A probe has a positive chance of missing both ends. -/
theorem missProb_pos (z : Fin C.len) (i : I) : 0 < (C.stages z).missProb i := by
  rw [SerialStage.missProb, SerialStage.hitProb]
  have hcompl : 1 - bernProb (C.stages z).bias {ω | (C.stages z).hitsEnd i ω} =
      bernProb (C.stages z).bias {ω | ¬(C.stages z).hitsEnd i ω} :=
    (bernProb_compl _ _).symm
  rw [hcompl]
  exact (C.intactNoHits_pos z).trans_le
    (bernProb_mono (C.stages z).isBias fun ω hω => hω.2 i)

/-- The product of all miss probabilities is positive. -/
theorem allMissProd_pos (z : Fin C.len) : 0 < (C.stages z).allMissProd :=
  Finset.prod_pos fun i _ => C.missProb_pos z i

end SerialChain

end Percolation
