/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Sharpness.Exploration

/-!
# The Simon–Lieb inequality

Outline: `GUIDE.md` §12.4.

Let `S` be a finite set of vertices of a bond network with countably many bonds, `o ∈ S`, and let
`T` be a set of vertices outside `S`. A connection from `o` to `T` leaves the cluster of `o` inside
`S` for the last time through a bond from a point `x` of this cluster to a point `z ∉ S`, and the
rest of it does not use the bonds at `x`. The bonds that decide the cluster inside `S` and the other
bonds are independent, so

`P(o ↔ T) ≤ ∑_{x ∈ S} P(o ↔ x inside S) P(x steps out of S and goes on to T)`

(`Network.IsBond.measureReal_hitEvent_le_sum`).

* `Network.connProbIn G p S x y`: the probability that `x` and `y` are connected inside `S`.
* `Network.stepEvent G S T A x`: the event that `x` has an open bond to a point outside `S` that is
  joined to `T` without the bonds that meet `A`.
* `Network.measureReal_stepEvent_le`: the second factor is at most `P(x ↔ T)`;
  `Network.measureReal_step_le_mul`: a step through a given bond `e` to `z` has at most the
  probability `pₑ P(z ↔ T)`.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### Measurability -/

/-- The configuration `ω - S` is a measurable function of `ω`. -/
theorem measurable_avoid [DecidableEq V] (S : Finset V) : Measurable (G.avoid (E := E) S) :=
  .of_eval fun e => (measurable_of_countable fun b : Bool =>
    b && decide (Disjoint (G.members e) S)).comp (measurable_pi_apply e)

/-! ### A step out of a set -/

variable [DecidableEq V]

/-- The event that `x` has an open bond to a point `z` outside `S`, and that `z` is joined to `T`
without the bonds that meet `A`. -/
def stepEvent (S T : Set V) (A : Finset V) (x : V) : Set (E → Bool) :=
  {ω | ∃ e, ω e = true ∧ x ∈ G.members e ∧ ∃ z ∉ S, z ∈ G.members e ∧ G.avoid A ω ∈ G.hitEvent T z}

variable {G} in
/-- Unfolding of `Network.stepEvent`. -/
theorem mem_stepEvent {S T : Set V} {A : Finset V} {x : V} {ω : E → Bool} :
    ω ∈ G.stepEvent S T A x ↔ ∃ e, ω e = true ∧ x ∈ G.members e ∧
      ∃ z ∉ S, z ∈ G.members e ∧ G.avoid A ω ∈ G.hitEvent T z :=
  Iff.rfl

/-- A step out of `S` is a measurable event. -/
theorem measurableSet_stepEvent [Countable E] (S T : Set V) (A : Finset V) (x : V) :
    MeasurableSet (G.stepEvent S T A x) := by
  have h : G.stepEvent S T A x = ⋃ e, ⋃ (_ : x ∈ G.members e), {ω : E → Bool | ω e = true} ∩
      ⋃ z ∈ G.members e, ⋃ (_ : z ∉ S), G.avoid A ⁻¹' G.hitEvent T z := by
    ext ω
    simp only [mem_stepEvent, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop,
      Set.mem_preimage]
    exact exists_congr fun e => ⟨fun ⟨h1, h2, z, h3, h4, h5⟩ => ⟨h2, h1, z, h4, h3, h5⟩,
      fun ⟨h2, h1, z, h4, h3, h5⟩ => ⟨h1, h2, z, h3, h4, h5⟩⟩
  rw [h]
  exact .iUnion fun e => .iUnion fun _ => (measurableSet_setOf_apply_eq e true).inter
    (Finset.measurableSet_biUnion _ fun z _ =>
      .iUnion fun _ => G.measurable_avoid A (G.measurableSet_hitEvent T z))

/-- The step event decreases as the set of deleted points grows. -/
theorem stepEvent_anti (S T : Set V) {A A' : Finset V} (h : A ⊆ A') (x : V) :
    G.stepEvent S T A' x ⊆ G.stepEvent S T A x := fun ω ⟨e, he, hx, z, hz, hze, hω⟩ =>
  ⟨e, he, hx, z, hz, hze, G.isUpperSet_hitEvent T z (G.avoid_anti h ω) hω⟩

/-- A step out of `S` towards `T` is a connection to `T`. -/
theorem stepEvent_subset_hitEvent (S T : Set V) (A : Finset V) (x : V) :
    G.stepEvent S T A x ⊆ G.hitEvent T x := fun ω ⟨_, he, hx, z, _, hze, hω⟩ =>
  mem_hitEvent_of_conn (conn_of_mem_members he hx hze)
    (.inr (G.isUpperSet_hitEvent T z (G.avoid_le A ω) hω))

/-- For `x ∈ A` the step event reads no bond inside `S` that meets `A`. -/
theorem dependsOn_stepEvent (S T : Set V) (A : Finset V) (x : V) :
    DependsOn (· ∈ G.stepEvent S T A x)
      {e | (G.members e : Set V) ⊆ S ∧ ¬Disjoint (G.members e) A}ᶜ := by
  have key : ∀ ω ω' : E → Bool,
      (∀ e ∈ {e | (G.members e : Set V) ⊆ S ∧ ¬Disjoint (G.members e) A}ᶜ, ω e = ω' e) →
      ω ∈ G.stepEvent S T A x → ω' ∈ G.stepEvent S T A x := by
    rintro ω ω' h ⟨e, he, hx, z, hz, hze, hω⟩
    refine ⟨e, (h e fun h' => hz (h'.1 hze)).symm.trans he, hx, z, hz, hze, ?_⟩
    rwa [← G.dependsOn_avoid A fun f hf => h f fun h' => h'.2 hf]
  exact fun ω ω' h => propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩

variable {G} [Countable E]

/-- **The Simon–Lieb inequality.** In a bond network let `S` be a finite set of vertices that
contains `o` and no point of `T`. Then `o` is joined to `T` with at most the probability
`∑_{x ∈ S} P(o ↔ x inside S) P(x steps out of S and goes on to T without the bonds at x)`. -/
theorem IsBond.measureReal_hitEvent_le_sum (hG : G.IsBond) (p : E → unitInterval) {S : Finset V}
    {T : Set V} (hT : ∀ y ∈ T, y ∉ S) {o : V} (ho : o ∈ S) :
    (bernMeasure p).real (G.hitEvent T o) ≤
      ∑ x ∈ S, G.connProbIn p S o x * (bernMeasure p).real (G.stepEvent S T {x} x) := by
  set μ := bernMeasure p
  let B : Finset V → Set (E → Bool) := fun A => {ω | G.clusterIn S ω o = A}
  have hBdep : ∀ A, DependsOn (· ∈ B A)
      {e | (G.members e : Set V) ⊆ S ∧ ¬Disjoint (G.members e) A} := G.dependsOn_clusterIn_eq ho
  have hBm : ∀ A, MeasurableSet (B A) := fun A => by
    have h : B A = ⋂ x ∈ S, {ω | x ∈ A ↔ G.conn (G.inside S ω) o x} ∩ {_ω | A ⊆ S} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨?_, fun h => Finset.ext fun x => ?_⟩
      · rintro rfl x hx
        exact ⟨by simp [hx], G.clusterIn_subset S ω o⟩
      · rw [mem_clusterIn]
        exact ⟨fun hx => (h x hx.1).1.2 hx.2,
          fun hx => ⟨(h o ho).2 hx, (h x ((h o ho).2 hx)).1.1 hx⟩⟩
    rw [h]
    refine S.measurableSet_biInter fun x _ => .inter ?_ (.const _)
    exact (MeasurableSet.const _).iff (G.measurableSet_setOf_conn_inside S o x)
  have hsub : G.hitEvent T o ⊆ ⋃ A ∈ S.powerset, ⋃ x ∈ A, B A ∩ G.stepEvent S T A x := by
    rintro ω ⟨y, hy, hoy⟩
    obtain ⟨e, he, x, hxC, hx, z, hz, hze, hzy⟩ := hG.exists_exit ho (hT y hy) hoy
    simp only [Set.mem_iUnion]
    exact ⟨G.clusterIn S ω o, mem_powerset.2 (G.clusterIn_subset S ω o), x, hxC, rfl,
      e, he, hx, z, hz, hze, y, hy, hzy⟩
  have hconn : ∀ x ∈ S, G.connProbIn p S o x = ∑ A ∈ S.powerset with x ∈ A, μ.real (B A) :=
    fun x hx => by
      rw [← measureReal_biUnion_finset (fun A _ A' _ hne => Set.disjoint_left.2
        fun ω (h : _ = A) (h' : _ = A') => hne (h.symm.trans h')) fun A _ => hBm A]
      refine congrArg μ.real (Set.ext fun ω => ?_)
      simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_powerset, exists_prop,
        exists_eq_right', mem_clusterIn]
      exact ⟨fun h => ⟨G.clusterIn_subset S ω o, hx, h⟩, fun h => h.2.2⟩
  calc μ.real (G.hitEvent T o)
      ≤ ∑ A ∈ S.powerset, ∑ x ∈ A, μ.real (B A ∩ G.stepEvent S T A x) :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <|
            sum_le_sum fun A _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ A ∈ S.powerset, ∑ x ∈ A, μ.real (B A) * μ.real (G.stepEvent S T {x} x) := by
        refine sum_le_sum fun A _ => sum_le_sum fun x hx => ?_
        rw [bernMeasure_inter_eq_mul_of_dependsOn p (hBm A) (G.measurableSet_stepEvent _ T A x)
          (hBdep A) (G.dependsOn_stepEvent _ T A x) disjoint_compl_right]
        exact mul_le_mul_of_nonneg_left (measureReal_mono
          (G.stepEvent_anti _ T (singleton_subset_iff.2 hx) x)) measureReal_nonneg
    _ = ∑ x ∈ S, G.connProbIn p S o x * μ.real (G.stepEvent S T {x} x) := by
        rw [sum_comm' (t' := S) (s' := fun x => {A ∈ S.powerset | x ∈ A})]
        · exact sum_congr rfl fun x hx => by rw [hconn x hx, sum_mul]
        · intro A x
          simp only [mem_powerset, mem_filter]
          exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.1 h.2⟩, fun h => h.1⟩

variable (G)

omit [Countable E] in
/-- A step out of `S` towards `T` is at most as probable as a connection to `T`. -/
theorem measureReal_stepEvent_le (p : E → unitInterval) (S T : Set V) (A : Finset V) (x : V) :
    (bernMeasure p).real (G.stepEvent S T A x) ≤ (bernMeasure p).real (G.hitEvent T x) :=
  measureReal_mono (G.stepEvent_subset_hitEvent S T A x)

/-- A step from `x` through the bond `e`, followed by a connection from `z` to `T` without the bonds
at `x`, has at most the probability `pₑ P(z ↔ T)`. -/
theorem measureReal_step_le_mul (p : E → unitInterval) (T : Set V) {e : E} {x : V}
    (hx : x ∈ G.members e) (z : V) :
    (bernMeasure p).real ({ω | ω e = true} ∩ G.avoid {x} ⁻¹' G.hitEvent T z) ≤
      p e * (bernMeasure p).real (G.hitEvent T z) := by
  have h1 : DependsOn (· ∈ {ω : E → Bool | ω e = true}) {e} := fun ω ω' h => by
    simp only [Set.mem_ofPred_eq, h e rfl]
  have h2 : DependsOn (· ∈ G.avoid {x} ⁻¹' G.hitEvent T z) {f | Disjoint (G.members f) {x}} :=
    fun ω ω' h => congrArg (· ∈ G.hitEvent T z) (G.dependsOn_avoid {x} h)
  have hd : Disjoint {e} {f | Disjoint (G.members f) {x}} := by simpa using hx
  rw [bernMeasure_inter_eq_mul_of_dependsOn p (measurableSet_setOf_apply_eq e true)
    (G.measurable_avoid {x} (G.measurableSet_hitEvent T z)) h1 h2 hd, bernMeasure_eq_true]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω =>
    G.isUpperSet_hitEvent T z (G.avoid_le {x} ω) hω) unitInterval.nonneg'

end Percolation.Network
