/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Label

/-!
# The hidden history of a connection arm

The two arms disintegrate the same labelled law. We store densities relative to the
unconditioned completion rather than normalized probabilities. Their masses are obtained
by multiplying by the corresponding event probabilities. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.Clock

/-- The hidden data just before testing the successful port. -/
structure ArmState (L V E : Type*) where
  /-- Designation shared with the public posterior. -/
  label : L
  /-- The coordinates whose states belong to the interior history. -/
  revealed : Finset E
  /-- Coordinates known to be absent. -/
  closed : Finset E
  /-- Coordinates still required to have an atom. -/
  mustOpen : Finset E
  /-- The endpoint from which the exterior search starts. -/
  seed : V
  deriving DecidableEq, Fintype

variable {L V E T : Type*} {M : ClockModel L V E T} {G : Network V E} {a b : V}

namespace ArmState

variable (γ : ArmState L V E)

/-- The event read from the revealed coordinates. -/
def Interior (ω : E → Bool) : Prop :=
  (∀ e ∈ γ.mustOpen, ω e = true) ∧ (∀ e ∈ γ.closed, ω e = false)

/-- The revealed coordinates have their required states. -/
theorem interior_iff (ω : E → Bool) : γ.Interior ω ↔
    (∀ e ∈ γ.mustOpen, ω e = true) ∧ (∀ e ∈ γ.closed, ω e = false) := Iff.rfl

variable [DecidableEq E]

/-- An exterior connection from the seed to the selected terminal. -/
def Success (G : Network V E) (π : Setoid V) (tgt : V) (ω : E → Bool) : Prop :=
  (π ⊔ G.conn (fun e => if e ∈ γ.revealed then false else ω e)) γ.seed tgt

/-- The exterior test uses no revealed coordinates. -/
theorem success_iff (G : Network V E) (π : Setoid V) (tgt : V) (ω : E → Bool) :
    γ.Success G π tgt ω ↔
      (π ⊔ G.conn (fun e => if e ∈ γ.revealed then false else ω e)) γ.seed tgt := Iff.rfl

section

omit [DecidableEq E]

/-- Remove the positive requirements that the disclosure already fulfilled. -/
def advance (x : E → Bool) : ArmState L V E :=
  { γ with mustOpen := γ.mustOpen.filter fun e => !x e }

/-- A disclosure does not change the designated label. -/
@[simp] theorem advance_label (x : E → Bool) : (γ.advance x).label = γ.label := rfl

/-- The remaining positive requirements are precisely the undisclosed ones. -/
@[simp] theorem mem_advance_mustOpen {x : E → Bool} {e : E} :
    e ∈ (γ.advance x).mustOpen ↔ e ∈ γ.mustOpen ∧ x e = false := by simp [advance]

/-- Interior consistency separates into consistency of the disclosure and of the residual word. -/
theorem interior_sup (x y : E → Bool) : γ.Interior (x ⊔ y) ↔
    (∀ e ∈ γ.closed, x e = false) ∧ (γ.advance x).Interior y := by
  simp only [Interior, Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_true, Bool.or_eq_false_iff,
    advance, mem_filter, Bool.not_eq_true', and_imp, forall_and]
  constructor
  · rintro ⟨hp, hx, hy⟩
    exact ⟨hx, fun e he hx' => (hp e he).resolve_left (by simp [hx']), hy⟩
  · rintro ⟨hx, hp, hy⟩
    exact ⟨fun e he => or_iff_not_imp_left.mpr fun hx' => hp e he (by simpa using hx'), hx, hy⟩

end

/-- Compatibility is structural. Impossible residual tests carry zero mass automatically. -/
structure Compatible (M : ClockModel L V E T) (G : Network V E) (π : Setoid V)
    (arm : Bool) (tgt : V) : Prop where
  /-- Negative requirements belong to the interior. -/
  closed : γ.closed ⊆ γ.revealed
  /-- Positive requirements belong to the interior. -/
  positive : γ.mustOpen ⊆ γ.revealed
  /-- Requirements do not conflict. -/
  disjoint : Disjoint γ.closed γ.mustOpen
  /-- The contact edge is closed. -/
  edge : M.edge γ.label ∈ γ.closed
  /-- The chosen seed is the port on this arm. -/
  seed : γ.seed = M.port arm γ.label
  /-- Contracting consistently exposed edges preserves the exterior connection test. -/
  cut : ∀ x y : E → Bool, (∀ e ∈ γ.closed, x e = false) →
    (γ.Success G π tgt (x ⊔ y) ↔ γ.Success G (π ⊔ G.conn x) tgt y)

variable {γ} {π : Setoid V} {arm : Bool} {tgt : V}

/-- A compatible history stays compatible after exposure, even when some rates vanish. -/
theorem Compatible.advance (h : γ.Compatible M G π arm tgt) {x : E → Bool}
    (hx : ∀ e ∈ γ.closed, x e = false) : (γ.advance x).Compatible M G (π ⊔ G.conn x) arm tgt := by
  refine ⟨h.closed, (filter_subset _ _).trans h.positive,
    h.disjoint.mono_right (filter_subset _ _), h.edge, h.seed, ?_⟩
  intro y z hy
  change γ.Success G (π ⊔ G.conn x) tgt (y ⊔ z) ↔ γ.Success G (π ⊔ G.conn x ⊔ G.conn y) tgt z
  rw [← h.cut x _ hx, ← sup_assoc, sup_assoc π, ← G.conn_sup, ← h.cut]
  intro e he
  simp [hx e he, show y e = false from hy e he]

variable [Fintype E] (γ)

/-- Success probability under the unconditioned exterior law. -/
noncomputable def successProb (G : Network V E) (s : ClockState V E) (tgt : V) : ℝ :=
  bernProb (rateBias s.rate) {ω | γ.Success G s.eqv tgt ω}

/-- Probability of the revealed requirements. -/
noncomputable def interiorProb (s : ClockState V E) : ℝ :=
  bernProb (rateBias s.rate) {ω | γ.Interior ω}

/-- Interior and exterior are independent under the unconditioned law. -/
theorem prob_inter (G : Network V E) (s : ClockState V E) (tgt : V)
    (hc : γ.closed ⊆ γ.revealed) (ho : γ.mustOpen ⊆ γ.revealed) :
    bernProb (rateBias s.rate) {ω | γ.Interior ω ∧ γ.Success G s.eqv tgt ω} =
      γ.interiorProb s * γ.successProb G s tgt := by
  have hi : DependsOn ({ω | γ.Interior ω}.indicator (1 : (E → Bool) → ℝ)) (γ.revealed : Set E) := by
    intro x y h
    have he : γ.Interior x ↔ γ.Interior y := by
      unfold Interior
      exact and_congr (forall_congr' fun e => forall_congr' fun he => by rw [h e (ho he)])
        (forall_congr' fun e => forall_congr' fun he => by rw [h e (hc he)])
    by_cases hx : γ.Interior x
    · simp [hx, he.mp hx]
    · simp [hx, mt he.mpr hx]
  have hs : DependsOn ({ω | γ.Success G s.eqv tgt ω}.indicator (1 : (E → Bool) → ℝ))
      (γ.revealed : Set E)ᶜ := by
    intro x y h
    have he : (fun e => if e ∈ γ.revealed then false else x e) =
        fun e => if e ∈ γ.revealed then false else y e := by
      funext e
      split
      · rfl
      · exact h e (by assumption)
    have hxy : γ.Success G s.eqv tgt x ↔ γ.Success G s.eqv tgt y := by
      rw [success_iff, success_iff, he]
    by_cases hx : γ.Success G s.eqv tgt x
    · simp [hx, hxy.mp hx]
    · simp [hx, mt hxy.mpr hx]
  unfold interiorProb successProb bernProb
  rw [← bernExp_mul_of_dependsOn _ disjoint_compl_right hi hs]
  apply bernExp_congr
  intro ω
  by_cases h : γ.Interior ω <;> by_cases hs : γ.Success G s.eqv tgt ω <;> simp [h, hs]

end ArmState

variable [Fintype L] [DecidableEq L] [Fintype V] [Fintype E] [DecidableEq E]

/-- The public and the two hidden distributions of a starred node, given by their densities
on the unconditioned completion. The coupling is only required on the support of the rates. -/
structure ClockNode (M : ClockModel L V E T) (G : Network V E) (a b : V) where
  /-- Current public state. -/
  state : ClockState V E
  /-- Remaining rates are nonnegative. -/
  rate_nonneg : ∀ e, 0 ≤ state.rate e
  /-- Density on each label event. -/
  density : L → ℝ
  /-- Label densities are nonnegative. -/
  density_nonneg : ∀ j, 0 ≤ density j
  /-- The public mass is one. -/
  normalized : ∑ j, density j * M.labelProb G state j = 1
  /-- A positive posterior requires a positive edge rate. -/
  support : ∀ j, 0 < density j * M.labelProb G state j → 0 < state.rate (M.edge j)
  /-- Density on the intersection of each interior and exterior test. -/
  armDensity : Bool → ArmState L V E → ℝ
  /-- Arm densities are nonnegative. -/
  armDensity_nonneg : ∀ arm γ, 0 ≤ armDensity arm γ
  /-- The cuts of the supported histories are compatible with the public partition. -/
  compatible : ∀ arm γ, 0 < armDensity arm γ →
    γ.Compatible M G state.eqv arm (if arm then b else a)
  /-- Conditional densities agree on all completions of positive ordinary probability. -/
  armWeight_coupling : ∀ (arm : Bool) (j : L) (ω : E → Bool),
    (∀ e, state.rate e = 0 → ω e = false) →
    open scoped Classical in
    (if M.labelEvent G state j ω then density j else 0) =
      ∑ γ : ArmState L V E with γ.label = j,
        if γ.Interior ω ∧ γ.Success G state.eqv (if arm then b else a) ω then
          armDensity arm γ else 0

namespace ClockNode

variable (n : ClockNode M G a b)

/-- Posterior probability of a label. -/
noncomputable def post (j : L) : ℝ := n.density j * M.labelProb G n.state j

/-- A label's posterior is its density times its ordinary probability. -/
theorem post_apply (j : L) : n.post j = n.density j * M.labelProb G n.state j := rfl

/-- The label masses sum to one. -/
@[simp] theorem post_sum : ∑ j, n.post j = 1 := n.normalized

/-- Posterior mass of a hidden history. -/
noncomputable def armWeight (arm : Bool) (γ : ArmState L V E) : ℝ :=
  n.armDensity arm γ * (γ.interiorProb n.state * γ.successProb G n.state (if arm then b else a))

/-- The mean negative log of the exterior success probability over the two arms. -/
noncomputable def hbar : ℝ :=
  (∑ arm : Bool, ∑ γ : ArmState L V E,
    n.armWeight arm γ * -Real.log (γ.successProb G n.state (if arm then b else a))) / 2

/-- The public posterior is the marginal of either hidden history. -/
theorem armWeight_marginal (arm : Bool) (j : L) :
    ∑ γ : ArmState L V E with γ.label = j, n.armWeight arm γ = n.post j := by
  classical
  let t := if arm then b else a
  have h := bernExp_congr_of_pinned (p := rateBias n.state.rate) (f := fun ω =>
      if M.labelEvent G n.state j ω then n.density j else 0)
    (g := fun ω => ∑ γ : ArmState L V E with γ.label = j,
      if γ.Interior ω ∧ γ.Success G n.state.eqv t ω then n.armDensity arm γ else 0)
    (fun ω h₀ _ => n.armWeight_coupling arm j ω fun e he => h₀ e (rateBias_eq_zero he))
  have hmean (P : (E → Bool) → Prop) [DecidablePred P] (c : ℝ) :
      bernExp (rateBias n.state.rate) (fun ω => if P ω then c else 0) =
        c * bernProb (rateBias n.state.rate) {ω | P ω} := by
    rw [bernProb_def, ← bernExp_const_mul]
    exact bernExp_congr _ fun ω => by by_cases hω : P ω <;> simp [hω]
  rw [bernExp_finset_sum, hmean] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun γ _ => ?_
  rw [hmean, armWeight]
  rcases (n.armDensity_nonneg arm γ).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · have hc := n.compatible arm γ hp
    rw [γ.prob_inter G n.state t hc.closed hc.positive]

end ClockNode
end Percolation.Influence.Clock
