/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableHarris
public import BernoulliCube.CountableIndependence
public import Percolation.Network.Relabel
public import Percolation.Network.Operations

/-!
# Percolation on networks with countably many hyperedges

Outline: `GUIDE.md` §12.2.

The hyperedges of a network `G : Network V E` are open independently, the hyperedge `e` with
probability `p e`; the law of the configuration is `bernMeasure p`. The vertex set is arbitrary, and
the set of hyperedges is countable where limits are taken.

* `Network.connProb G p x y`: the probability that `x` and `y` lie in one open cluster. Basic API:
  range, symmetry, monotonicity in the biases (`connProb_mono`), the lower bound by the bias of a
  hyperedge (`le_connProb_of_mem`), the upper bound by the hyperedges at a vertex
  (`connProb_le_sum`), and the value on finite networks (`connProb_eq_bernProb`).
* A connection uses finitely many hyperedges (`exists_finset_conn`), so connection events are open
  and measurable (`isOpen_setOf_conn`, `measurableSet_setOf_conn`), and `connProb` is the limit of
  the connection probabilities in the finite subnetworks (`tendsto_connProb_comp`).
* `connProb_le_connProb_of_hom`: monotonicity in the network, for homomorphisms that are injective
  on hyperedges; `connProb_relabel`: invariance under isomorphisms.
* `Network.hitEvent G T o`: the event that `o` is joined to a point of the set `T`.
* `connProb_mul_connProb_le`: **Harris' inequality** for connections.
* `bernMeasure_boxAll_conn_le_prod`: the **van den Berg–Kesten inequality** for connections.

Events that depend on disjoint sets of hyperedges are independent by
`BernoulliCube.bernMeasure_inter_eq_mul_of_dependsOn`.
-/

@[expose] public section

open BernoulliCube Filter MeasureTheory Topology

namespace Percolation.Network

variable {V V' E E' : Type*}

/-- The probability that `x` and `y` lie in one open cluster of the network `G`, when the hyperedges
are open independently with the probabilities `p`. -/
noncomputable def connProb (G : Network V E) (p : E → unitInterval) (x y : V) : ℝ :=
  (bernMeasure p).real {ω | G.conn ω x y}

variable (G : Network V E)

/-! ### Finite certificates -/

/-- A connection uses finitely many open hyperedges. -/
theorem exists_finset_conn [DecidableEq E] {ω : E → Bool} {x y : V} (h : G.conn ω x y) :
    ∃ K : Finset E, (∀ e ∈ K, ω e = true) ∧ G.conn (fun e => decide (e ∈ K)) x y := by
  rw [conn_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨∅, by simp, (G.conn _).refl' x⟩
  | @tail y z _ hyz ih =>
    obtain ⟨K, hK, hxy⟩ := ih
    obtain ⟨e, he, hy, hz⟩ := hyz
    refine ⟨insert e K, by simpa [he] using hK, (G.conn _).trans' (G.conn_mono (fun f => ?_) hxy)
      (conn_of_mem_members (by simp) hy hz)⟩
    exact Bool.le_iff_imp.2 fun hf => by simpa using Or.inr (of_decide_eq_true hf)

/-- A connection has a finite certificate. -/
theorem exists_certifies_conn {ω : E → Bool} {x y : V} (h : G.conn ω x y) :
    ∃ K : Finset E, Certifies {ω | G.conn ω x y} K ω := by
  classical
  obtain ⟨K, hK, hxy⟩ := G.exists_finset_conn h
  refine ⟨K, fun ω' hω' => G.conn_mono (fun e => Bool.le_iff_imp.2 fun he => ?_) hxy⟩
  have he := of_decide_eq_true he
  exact (hω' e he).trans (hK e he)

/-- A connection event is open. -/
theorem isOpen_setOf_conn (x y : V) : IsOpen {ω : E → Bool | G.conn ω x y} :=
  isOpen_iff_exists_certifies.2 fun _ h => G.exists_certifies_conn h

/-! ### Measurability -/

section Measurability

variable [Countable E]

/-- A connection event is measurable. -/
@[measurability]
theorem measurableSet_setOf_conn (x y : V) : MeasurableSet {ω : E → Bool | G.conn ω x y} :=
  (G.isOpen_setOf_conn x y).measurableSet

/-- The open cluster of a vertex is a measurable random set. -/
theorem measurable_setOf_conn (x : V) : Measurable fun ω : E → Bool => {y | G.conn ω x y} :=
  measurable_set_iff.2 fun y => measurable_mem.2 (G.measurableSet_setOf_conn x y)

/-- The event that the open cluster of `x` is the set `S` is measurable. -/
theorem measurableSet_setOf_cluster_eq [Countable V] (x : V) (S : Set V) :
    MeasurableSet {ω : E → Bool | {y | G.conn ω x y} = S} :=
  G.measurable_setOf_conn x (measurableSet_singleton S)

/-- The event that the open cluster of `x` is finite is measurable. -/
theorem measurableSet_setOf_cluster_finite [Countable V] (x : V) :
    MeasurableSet {ω : E → Bool | {y | G.conn ω x y}.Finite} := by
  have h : {ω : E → Bool | {y | G.conn ω x y}.Finite} =
      ⋃ S : Finset V, {ω | {y | G.conn ω x y} = S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h => ⟨h.toFinset, h.coe_toFinset.symm⟩, fun ⟨S, hS⟩ => hS ▸ S.finite_toSet⟩
  rw [h]
  exact .iUnion fun S => G.measurableSet_setOf_cluster_eq x S

/-- The event that the open cluster of `x` is infinite is measurable. -/
theorem measurableSet_setOf_cluster_infinite [Countable V] (x : V) :
    MeasurableSet {ω : E → Bool | {y | G.conn ω x y}.Infinite} :=
  (G.measurableSet_setOf_cluster_finite x).compl

end Measurability

/-! ### The connection probability -/

section ConnProb

variable (p q : E → unitInterval) (x y z : V)

/-- Unfolding of `Network.connProb`. -/
theorem connProb_def : G.connProb p x y = (bernMeasure p).real {ω | G.conn ω x y} :=
  rfl

/-- Connection probabilities are nonnegative. -/
theorem connProb_nonneg : 0 ≤ G.connProb p x y :=
  measureReal_nonneg

/-- Connection probabilities are at most `1`. -/
theorem connProb_le_one : G.connProb p x y ≤ 1 :=
  measureReal_le_one

/-- A vertex is connected to itself. -/
@[simp]
theorem connProb_self : G.connProb p x x = 1 := by
  have h : {ω : E → Bool | G.conn ω x x} = Set.univ :=
    Set.eq_univ_of_forall fun ω => (G.conn ω).refl' x
  rw [connProb_def, h, probReal_univ]

/-- The connection probability is symmetric. -/
theorem connProb_comm : G.connProb p x y = G.connProb p y x :=
  congrArg (bernMeasure p).real (Set.ext fun ω => (G.conn ω).comm')

/-- On a finite network the connection probability is a probability on the finite cube. -/
theorem connProb_eq_bernProb [Fintype E] [DecidableEq E] :
    G.connProb p x y = bernProb (fun e => (p e : ℝ)) {ω | G.conn ω x y} :=
  measureReal_bernMeasure p _

variable {p q x y}

/-- Connection probabilities increase with the biases. -/
theorem connProb_mono [Countable E] (hpq : p ≤ q) (x y : V) :
    G.connProb p x y ≤ G.connProb q x y :=
  bernMeasure_mono_bias hpq (G.isUpperSet_setOf_conn x y) (G.measurableSet_setOf_conn x y)

variable {G}

/-- Two members of a hyperedge are connected with at least the probability of the hyperedge. -/
theorem le_connProb_of_mem {e : E} (hx : x ∈ G.members e) (hy : y ∈ G.members e) :
    (p e : ℝ) ≤ G.connProb p x y := by
  rw [← bernMeasure_eq_true p e]
  exact measureReal_mono fun ω he => conn_of_mem_members he hx hy

/-- A vertex that is connected to another vertex has an open hyperedge with another member. -/
theorem exists_mem_members_of_conn {ω : E → Bool} (h : G.conn ω x y) (hxy : x ≠ y) :
    ∃ e, ω e = true ∧ x ∈ G.members e ∧ ∃ z ∈ G.members e, z ≠ x := by
  rw [conn_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hxy
  | @head a c hac _ ih =>
    obtain ⟨e, he, ha, hc⟩ := hac
    by_cases hca : c = a
    · exact hca ▸ ih (hca ▸ hxy)
    · exact ⟨e, he, ha, c, hc, hca⟩

/-- **Isolation**: if every hyperedge that contains `x` and another vertex belongs to `S`, then `x`
is not connected to `y ≠ x` with at least the probability that all hyperedges in `S` are closed. -/
theorem prod_one_sub_le_one_sub_connProb [Countable E] (p : E → unitInterval) {S : Finset E}
    (hS : ∀ e, x ∈ G.members e → (∃ z ∈ G.members e, z ≠ x) → e ∈ S) (hxy : x ≠ y) :
    ∏ e ∈ S, (1 - p e : ℝ) ≤ 1 - G.connProb p x y := by
  rw [connProb_def, ← probReal_compl_eq_one_sub (G.measurableSet_setOf_conn x y),
    ← bernMeasure_forall_mem_false]
  refine measureReal_mono fun ω hω h => ?_
  obtain ⟨e, he, hx, hz⟩ := exists_mem_members_of_conn h hxy
  simp [hω e (hS e hx hz)] at he

/-- If every hyperedge that contains `x` and another vertex belongs to `S`, then `x` is connected to
`y ≠ x` with at most the sum of the biases of the hyperedges in `S` as probability. -/
theorem connProb_le_sum (p : E → unitInterval) {S : Finset E}
    (hS : ∀ e, x ∈ G.members e → (∃ z ∈ G.members e, z ≠ x) → e ∈ S) (hxy : x ≠ y) :
    G.connProb p x y ≤ ∑ e ∈ S, (p e : ℝ) := by
  simp only [← bernMeasure_eq_true p]
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le S _)
  obtain ⟨e, he, hx, hz⟩ := exists_mem_members_of_conn h hxy
  exact Set.mem_biUnion (hS e hx hz) he

end ConnProb

/-! ### Monotonicity in the network and relabelling -/

section Hom

variable {G} {G' : Network V' E'}

/-- **Monotonicity in the network**: a homomorphism of networks that is injective on hyperedges does
not decrease the connection probabilities. In particular a subnetwork has smaller connection
probabilities. -/
theorem connProb_le_connProb_of_hom [Countable E] (f : V → V') {g : E → E'}
    (hg : Function.Injective g) (h : ∀ e, ∀ v ∈ G.members e, f v ∈ G'.members (g e))
    (p : E' → unitInterval) (x y : V) :
    G.connProb (p ∘ g) x y ≤ G'.connProb p (f x) (f y) := by
  rw [connProb_def, ← (measurePreserving_bernMeasure_comp p hg).measureReal_preimage
    (G.measurableSet_setOf_conn x y).nullMeasurableSet]
  exact measureReal_mono fun ω hω => conn_of_hom f g h hω

/-- **Invariance under relabelling**: an isomorphism of networks preserves the connection
probabilities. -/
theorem connProb_relabel [Countable E] (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (p : E' → unitInterval) (x y : V) :
    G'.connProb p (f x) (f y) = G.connProb (p ∘ g) x y := by
  rw [connProb_def, connProb_def, ← (measurePreserving_bernMeasure_comp p
    g.injective).measureReal_preimage (G.measurableSet_setOf_conn x y).nullMeasurableSet]
  exact congrArg _ (Set.ext fun ω => conn_relabel f g h ω x y)

end Hom

/-- The law of percolation on a Cayley network with one bias for every step is invariant under
translations. -/
theorem measurePreserving_cayley_add_left {Γ ι : Type*} [AddGroup Γ] (q : ι → unitInterval)
    (a : Γ) : MeasurePreserving (fun (ω : Γ × ι → Bool) (e : Γ × ι) => ω (a + e.1, e.2))
      (bernMeasure fun e => q e.2) (bernMeasure fun e => q e.2) :=
  measurePreserving_bernMeasure_comp (fun e : Γ × ι => q e.2)
    ((Equiv.addLeft a).prodCongr (.refl ι)).injective

/-- The connection probabilities of a Cayley network with one bias for every step are invariant
under translations. -/
theorem connProb_cayley_add_left {Γ ι : Type*} [AddGroup Γ] [DecidableEq Γ] [Countable Γ]
    [Countable ι] (s : ι → Γ) (q : ι → unitInterval) (a x y : Γ) :
    (cayley s).connProb (fun e => q e.2) (a + x) (a + y) =
      (cayley s).connProb (fun e => q e.2) x y :=
  connProb_relabel (Equiv.addLeft a) ((Equiv.addLeft a).prodCongr (.refl ι))
    (fun e v => by simp [add_assoc]) _ x y

/-! ### Finite subnetworks -/

/-- The configurations on the finite set `F` of hyperedges that force a connection are those that
connect inside the network of the hyperedges in `F`. -/
theorem certifying_conn (F : Finset E) (x y : V) :
    certifying {ω | G.conn ω x y} F = {ω | (G.comp ((↑) : F → E)).conn ω x y} := by
  classical
  ext ω
  rw [(G.isUpperSet_setOf_conn x y).mem_certifying_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine iff_of_eq (congrArg (fun r : Setoid V => r x y) (conn_congr fun a b => ?_))
  simp only [joins_iff, members_comp, Subtype.exists]
  refine exists_congr fun e => ?_
  by_cases he : e ∈ F <;> simp [he]

/-- **Finite approximation**: the connection probability is the limit of the connection
probabilities in the finite subnetworks. -/
theorem tendsto_connProb_comp [Countable E] (p : E → unitInterval) (x y : V) :
    Tendsto (fun F : Finset E => (G.comp ((↑) : F → E)).connProb (fun e => p e) x y) atTop
      (𝓝 (G.connProb p x y)) := by
  classical
  simp only [connProb_eq_bernProb, ← certifying_conn]
  exact tendsto_bernProb_certifying p fun ω h => G.exists_certifies_conn h

/-! ### Connections to a set -/

/-- The event that `o` is joined to a point of `T`. -/
def hitEvent (T : Set V) (o : V) : Set (E → Bool) :=
  {ω | ∃ y ∈ T, G.conn ω o y}

variable {G} in
/-- Unfolding of `Network.hitEvent`. -/
@[simp]
theorem mem_hitEvent {T : Set V} {o : V} {ω : E → Bool} :
    ω ∈ G.hitEvent T o ↔ ∃ y ∈ T, G.conn ω o y :=
  Iff.rfl

/-- To be joined to `T` is an increasing event. -/
theorem isUpperSet_hitEvent (T : Set V) (o : V) : IsUpperSet (G.hitEvent T o) :=
  fun _ _ h ⟨y, hy, hω⟩ => ⟨y, hy, G.conn_mono h hω⟩

variable {G} in
/-- A point that is joined to a point of `T`, or to a point that is joined to `T`, is joined to
`T`. -/
theorem mem_hitEvent_of_conn {T : Set V} {ω : E → Bool} {x y : V} (h : G.conn ω x y)
    (hy : y ∈ T ∨ ω ∈ G.hitEvent T y) : ω ∈ G.hitEvent T x := by
  rcases hy with hy | ⟨z, hz, hyz⟩
  exacts [⟨y, hy, h⟩, ⟨z, hz, (G.conn ω).trans' h hyz⟩]

/-- To be joined to `T` is an open event. -/
theorem isOpen_hitEvent (T : Set V) (o : V) : IsOpen (G.hitEvent T o) := by
  have h : G.hitEvent T o = ⋃ y ∈ T, {ω | G.conn ω o y} := by
    ext ω
    simp
  exact h ▸ isOpen_biUnion fun y _ => G.isOpen_setOf_conn o y

/-- To be joined to `T` is a measurable event. -/
theorem measurableSet_hitEvent [Countable E] (T : Set V) (o : V) :
    MeasurableSet (G.hitEvent T o) :=
  (G.isOpen_hitEvent T o).measurableSet

/-! ### Correlation inequalities -/

section Correlation

variable [Countable E] (p : E → unitInterval)

/-- **Harris' inequality** for connections: a connection through a given vertex is at least as
probable as if its two parts were independent. -/
theorem connProb_mul_connProb_le (x y z : V) :
    G.connProb p x y * G.connProb p y z ≤ G.connProb p x z :=
  (mul_le_bernMeasure_inter p (G.isUpperSet_setOf_conn x y) (G.isUpperSet_setOf_conn y z)
    (G.measurableSet_setOf_conn x y) (G.measurableSet_setOf_conn y z)).trans
      (measureReal_mono fun ω h => (G.conn ω).trans' h.1 h.2)

/-- The **van den Berg–Kesten inequality** for connections: finitely many connections occur
disjointly with at most the product of their probabilities. -/
theorem bernMeasure_boxAll_conn_le_prod {J : Type*} [Fintype J] (x y : J → V) :
    (bernMeasure p).real (boxAll fun j => {ω | G.conn ω (x j) (y j)}) ≤
      ∏ j, G.connProb p (x j) (y j) :=
  bernMeasure_boxAll_le_prod p _

end Correlation

end Percolation.Network
