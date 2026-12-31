/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Network.Countable

/-!
# Percolation inside a set of vertices

Outline: `GUIDE.md` §12.2.

For a set `W` of vertices of a network, `Network.inside G W ω` is the configuration in which the
hyperedges with a member outside `W` are closed.

* A connection at `G.inside W ω` is a *connection inside `W`*. It is an increasing and measurable
  event that depends only on the hyperedges inside `W` (`isUpperSet_setOf_conn_inside`,
  `measurableSet_setOf_conn_inside`, `dependsOn_conn_inside`).
* `Network.exists_conn_inside_of_le`: a path from `x` to a vertex outside a level set of a function
  that changes by at most one along a hyperedge meets every level in between, and it reaches the
  level without leaving the levels below.
* `Network.exists_conn_inside_of_conn`, `Network.connProbIn_le_sum_mul`,
  `Network.connProb_le_sum_mul`: **the first step of a connection**.
* `Network.conn_inside_relabel`: an isomorphism of networks carries the connections inside a set of
  vertices to the connections inside its image; `Network.conn_inside_comp`: the connections inside
  `W` in the network of finitely many hyperedges.
* `Network.connProbIn G p W x y`: the probability that `x` and `y` are connected inside `W`;
  `Network.connProbIn_mul_connProbIn_le`: Harris' inequality.
* `Network.bernProb_preimage_inside`: percolation inside `W` is percolation with the bias `0` at the
  other hyperedges.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Network

variable {V V' E E' : Type*} (G : Network V E)

/-! ### The configuration inside a set -/

open scoped Classical in
/-- The configuration inside the vertex set `W`: every hyperedge with a member outside `W` is
closed. -/
noncomputable def inside (W : Set V) (ω : E → Bool) : E → Bool :=
  fun e => ω e && decide ((G.members e : Set V) ⊆ W)

variable {G} {W W' : Set V} {ω ω' : E → Bool}

/-- A hyperedge is open inside `W` when it is open and all its members lie in `W`. -/
@[simp]
theorem inside_eq_true {e : E} :
    G.inside W ω e = true ↔ ω e = true ∧ (G.members e : Set V) ⊆ W := by
  simp [inside]

variable (G)

/-- The configuration inside `W` has fewer open hyperedges. -/
theorem inside_le (W : Set V) (ω : E → Bool) : G.inside W ω ≤ ω := fun _ =>
  Bool.le_iff_imp.2 fun h => (inside_eq_true.1 h).1

/-- The configuration inside `W` increases with the configuration. -/
theorem inside_mono (W : Set V) : Monotone (G.inside W) := fun _ _ h e =>
  Bool.le_iff_imp.2 fun he => inside_eq_true.2
    ⟨Bool.le_iff_imp.1 (h e) (inside_eq_true.1 he).1, (inside_eq_true.1 he).2⟩

/-- The configuration inside `W` increases with `W`. -/
theorem inside_mono_left (h : W ⊆ W') (ω : E → Bool) : G.inside W ω ≤ G.inside W' ω := fun _ =>
  Bool.le_iff_imp.2 fun he => inside_eq_true.2
    ⟨(inside_eq_true.1 he).1, (inside_eq_true.1 he).2.trans h⟩

/-- Inside the set of all vertices nothing is closed. -/
@[simp]
theorem inside_univ (ω : E → Bool) : G.inside Set.univ ω = ω :=
  funext fun e => Bool.eq_iff_iff.2 (by simp)

/-- Restricting twice restricts to the intersection. -/
theorem inside_inside (W W' : Set V) (ω : E → Bool) :
    G.inside W (G.inside W' ω) = G.inside (W ∩ W') ω :=
  funext fun e => Bool.eq_iff_iff.2 (by simp only [inside_eq_true, Set.subset_inter_iff]; tauto)

/-- Deleting the hyperedges at `S` leaves the configuration inside the complement of `S`. -/
theorem avoid_eq_inside_compl [DecidableEq V] (S : Finset V) (ω : E → Bool) :
    G.avoid S ω = G.inside (S : Set V)ᶜ ω := funext fun e => Bool.eq_iff_iff.2 (by
  rw [avoid_eq_true, inside_eq_true, Set.subset_compl_iff_disjoint_right, Finset.disjoint_coe])

/-- The configuration inside `W` depends only on the hyperedges inside `W`. -/
theorem dependsOn_inside (W : Set V) :
    DependsOn (G.inside W) {e | (G.members e : Set V) ⊆ W} := fun ω ω' h => funext fun e => by
  by_cases he : (G.members e : Set V) ⊆ W
  · simp [inside, h e he]
  · simp [inside, he]

/-- The configuration inside `W` is a measurable function of the configuration. -/
@[fun_prop]
theorem measurable_inside (W : Set V) : Measurable (G.inside W) :=
  .of_eval fun e => (measurable_of_countable fun b : Bool =>
    b && @decide ((G.members e : Set V) ⊆ W) (Classical.propDecidable _)).comp
      (measurable_pi_apply e)

/-! ### Connections inside a set -/

/-- A connection inside `W` is an increasing event. -/
theorem isUpperSet_setOf_conn_inside (W : Set V) (x y : V) :
    IsUpperSet {ω : E → Bool | G.conn (G.inside W ω) x y} :=
  fun _ _ h hω => G.conn_mono (G.inside_mono W h) hω

/-- A connection inside `W` is a measurable event. -/
theorem measurableSet_setOf_conn_inside [Countable E] (W : Set V) (x y : V) :
    MeasurableSet {ω : E → Bool | G.conn (G.inside W ω) x y} := by
  rw [show {ω : E → Bool | G.conn (G.inside W ω) x y} = G.inside W ⁻¹' {ω | G.conn ω x y} from rfl]
  exact G.measurable_inside W (G.measurableSet_setOf_conn x y)

/-- A connection inside `W` depends only on the hyperedges inside `W`. -/
theorem dependsOn_conn_inside (W : Set V) (x y : V) :
    DependsOn (· ∈ {ω : E → Bool | G.conn (G.inside W ω) x y})
      {e | (G.members e : Set V) ⊆ W} := fun ω ω' h => by
  exact congrArg (fun ω : E → Bool => (G.conn ω x y : Prop)) (G.dependsOn_inside W h)

/-- A connection inside `W` is a connection. -/
theorem conn_of_conn_inside {x y : V} (h : G.conn (G.inside W ω) x y) : G.conn ω x y :=
  G.conn_mono (G.inside_le W ω) h

variable {G}

/-- A connection inside `W` between two different vertices stays in `W`. -/
theorem mem_of_conn_inside {x y : V} (h : G.conn (G.inside W ω) x y) (hxy : x ≠ y) : x ∈ W := by
  obtain ⟨e, he, hx, -⟩ := exists_mem_members_of_conn h hxy
  exact (inside_eq_true.1 he).2 hx

section Connection

variable {x y : V}

/-! ### Crossing a level -/

/-- **Crossing a level.** Let `N` be a function on the vertices that changes by at most one along a
hyperedge. If `x` is connected to `y` and `N x ≤ m ≤ N y`, then `x` is connected to a vertex `z`
with `N z = m` inside the set of the vertices `v` with `N v ≤ m`. -/
theorem exists_conn_inside_of_le {N : V → ℕ}
    (hN : ∀ e, ∀ u ∈ G.members e, ∀ v ∈ G.members e, N v ≤ N u + 1) {m : ℕ} (h : G.conn ω x y)
    (hx : N x ≤ m) (hy : m ≤ N y) : ∃ z, N z = m ∧ G.conn (G.inside {v | N v ≤ m} ω) x z := by
  suffices key : (∃ z, N z = m ∧ G.conn (G.inside {v | N v ≤ m} ω) x z) ∨
      N y < m ∧ G.conn (G.inside {v | N v ≤ m} ω) x y from key.resolve_right fun h => by omega
  clear hy
  rw [conn_iff_reflTransGen] at h
  induction h with
  | refl =>
    rcases hx.eq_or_lt with hx | hx
    exacts [.inl ⟨x, hx, (G.conn _).refl' x⟩, .inr ⟨hx, (G.conn _).refl' x⟩]
  | @tail u v _ huv ih =>
    refine ih.elim .inl fun ⟨hu, hxu⟩ => ?_
    -- all members of the hyperedge of the last step lie at levels at most `m`
    obtain ⟨e, he, hue, hve⟩ := huv
    have hxv : G.conn (G.inside {v | N v ≤ m} ω) x v := (G.conn _).trans' hxu
      (conn_of_mem_members (inside_eq_true.2 ⟨he, fun w hw => by
        have := hN e u hue w hw
        exact (this.trans hu : N w ≤ m)⟩) hue hve)
    have hvm := hN e u hue v hve
    rcases (show N v ≤ m by omega).eq_or_lt with hv | hv
    exacts [.inl ⟨v, hv, hxv⟩, .inr ⟨hv, hxv⟩]

/-! ### The first step of a connection -/

/-- **The first step of a connection**: if `x` is connected to `y ≠ x`, some open hyperedge at `x`
has another member that is connected to `y` without the vertex `x`. -/
theorem exists_conn_inside_of_conn (h : G.conn ω x y) (hxy : x ≠ y) :
    ∃ e, ω e = true ∧ x ∈ G.members e ∧
      ∃ u ∈ G.members e, u ≠ x ∧ G.conn (G.inside {x}ᶜ ω) u y := by
  suffices key : y = x ∨ ∃ e, ω e = true ∧ x ∈ G.members e ∧
      ∃ u ∈ G.members e, u ≠ x ∧ G.conn (G.inside {x}ᶜ ω) u y from key.resolve_left hxy.symm
  clear hxy
  rw [conn_iff_reflTransGen] at h
  induction h with
  | refl => exact .inl rfl
  | @tail z w _ hzw ih =>
    obtain ⟨f, hf, hz, hw⟩ := hzw
    rcases eq_or_ne w x with hwx | hwx
    · exact .inl hwx
    · by_cases hx : x ∈ G.members f
      · -- the last step leaves `x` directly
        exact .inr ⟨f, hf, hx, w, hw, hwx, (G.conn _).refl' w⟩
      · obtain ⟨e, he, hxe, u, hu, hux, huz⟩ :=
          ih.resolve_left fun h => hx (h ▸ hz)
        refine .inr ⟨e, he, hxe, u, hu, hux, (G.conn _).trans' huz (conn_of_mem_members
          (inside_eq_true.2 ⟨hf, Set.subset_compl_singleton_iff.2 hx⟩) hz hw)⟩

end Connection

/-! ### Isomorphisms and subnetworks -/

variable {G' : Network V' E'}

/-- An isomorphism of networks carries the configuration inside `W` to the configuration inside the
image of `W`. -/
theorem inside_comp_relabel (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (W : Set V) (ω : E' → Bool) :
    G.inside W (ω ∘ g) = G'.inside (f '' W) ω ∘ g := by
  have hW : ∀ e, (G.members e : Set V) ⊆ W ↔ (G'.members (g e) : Set V') ⊆ f '' W := fun e => by
    refine ⟨fun hW v hv => ?_, fun hW v hv => ?_⟩
    · obtain ⟨u, rfl⟩ := f.surjective v
      exact Set.mem_image_of_mem f (hW ((h e u).1 hv))
    · exact (f.injective.mem_set_image).1 (hW ((h e v).2 hv))
  exact funext fun e => Bool.eq_iff_iff.2 (by simp [hW e])

/-- An isomorphism of networks carries the connections inside `W` to the connections inside the
image of `W`. -/
theorem conn_inside_relabel (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (W : Set V) (ω : E' → Bool) (x y : V) :
    G'.conn (G'.inside (f '' W) ω) (f x) (f y) ↔ G.conn (G.inside W (ω ∘ g)) x y := by
  rw [conn_relabel f g h, inside_comp_relabel f g h]

/-- **Connections inside `W` in a subnetwork.** If `F` contains all hyperedges inside `W`, except
possibly those without members, then the clusters inside `W` are those in the network of the
hyperedges in `F`. -/
theorem conn_inside_comp (G : Network V E) {F : Finset E}
    (hF : ∀ e, (G.members e : Set V) ⊆ W → (G.members e).Nonempty → e ∈ F) (ω : E → Bool) :
    (G.comp ((↑) : F → E)).conn ((G.comp ((↑) : F → E)).inside W (F.restrict ω)) =
      G.conn (G.inside W ω) := by
  refine conn_congr fun a b => ?_
  simp only [joins_iff, inside_eq_true, members_comp, Subtype.exists, Finset.restrict]
  exact exists_congr fun e => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hF e h.1.2 ⟨a, h.2.1⟩, h⟩⟩

open scoped Classical in
/-- Percolation inside the vertex set `W` is percolation with the bias `0` at the hyperedges that
are not inside `W`. -/
theorem bernProb_preimage_inside (G : Network V E) [Fintype E] [DecidableEq E] (p : E → ℝ)
    (W : Set V) (A : Set (E → Bool)) : bernProb p (G.inside W ⁻¹' A) =
      bernProb (fun e => if (G.members e : Set V) ⊆ W then p e else 0) A := by
  have hp : (fun e => if (G.members e : Set V) ⊆ W then p e else 0) =
      Finset.piecewise {e | (G.members e : Set V) ⊆ W} p 0 := by
    ext e
    simp [Finset.piecewise]
  have hω : ∀ ω, G.inside W ω =
      Finset.piecewise {e | (G.members e : Set V) ⊆ W} ω fun _ => false := fun ω => by
    ext e
    by_cases he : (G.members e : Set V) ⊆ W <;> simp [inside, he]
  rw [hp, bernProb_piecewise_zero]
  exact congrArg (bernProb p) (Set.ext fun ω => by rw [Set.mem_preimage, hω]; exact Iff.rfl)

/-! ### The probability of a connection inside a set -/

variable (G) (p : E → unitInterval) (S : Set V) (x y : V)

/-- The probability that `x` and `y` are connected inside `S`, when the hyperedges are open
independently with the probabilities `p`. -/
noncomputable def connProbIn : ℝ :=
  (bernMeasure p).real {ω | G.conn (G.inside S ω) x y}

/-- Unfolding of `Network.connProbIn`. -/
theorem connProbIn_def :
    G.connProbIn p S x y = (bernMeasure p).real {ω | G.conn (G.inside S ω) x y} :=
  rfl

/-- The probability of a connection inside `S` is nonnegative. -/
theorem connProbIn_nonneg : 0 ≤ G.connProbIn p S x y :=
  measureReal_nonneg

/-- A connection inside `S` is at most as probable as a connection. -/
theorem connProbIn_le_connProb : G.connProbIn p S x y ≤ G.connProb p x y :=
  measureReal_mono fun _ h => G.conn_of_conn_inside h

/-- A vertex is connected to itself inside every set. -/
@[simp]
theorem connProbIn_self : G.connProbIn p S x x = 1 := by
  have h : {ω : E → Bool | G.conn (G.inside S ω) x x} = Set.univ :=
    Set.eq_univ_of_forall fun ω => (G.conn _).refl' x
  rw [connProbIn_def, h, probReal_univ]

/-- Inside the set of all vertices this is the probability of a connection. -/
@[simp]
theorem connProbIn_univ : G.connProbIn p Set.univ x y = G.connProb p x y :=
  congrArg (bernMeasure p).real (Set.ext fun ω => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inside_univ])

/-- The probability of a connection inside `S` is symmetric. -/
theorem connProbIn_comm : G.connProbIn p S x y = G.connProbIn p S y x :=
  congrArg (bernMeasure p).real (Set.ext fun _ => (G.conn _).comm')

variable {p} in
/-- The probability of a connection inside `S` grows with the biases. -/
theorem connProbIn_mono [Countable E] {q : E → unitInterval} (hpq : p ≤ q) (x y : V) :
    G.connProbIn p S x y ≤ G.connProbIn q S x y :=
  bernMeasure_mono_bias hpq (G.isUpperSet_setOf_conn_inside S x y)
    (G.measurableSet_setOf_conn_inside S x y)

/-- **Harris' inequality** for connections inside a set of vertices. -/
theorem connProbIn_mul_connProbIn_le [Countable E] (x y z : V) :
    G.connProbIn p S x y * G.connProbIn p S y z ≤ G.connProbIn p S x z :=
  (mul_le_bernMeasure_inter p (G.isUpperSet_setOf_conn_inside S x y)
    (G.isUpperSet_setOf_conn_inside S y z) (G.measurableSet_setOf_conn_inside S x y)
    (G.measurableSet_setOf_conn_inside S y z)).trans
      (measureReal_mono fun _ h => (G.conn _).trans' h.1 h.2)

variable {G}

/-- The probability of a connection inside a set of vertices grows with the set. -/
theorem connProbIn_mono_left {W W' : Set V} (h : W ⊆ W') (x y : V) :
    G.connProbIn p W x y ≤ G.connProbIn p W' x y :=
  measureReal_mono fun ω hω => G.conn_mono (G.inside_mono_left h ω) hω

variable {x y}

/-- **The first step of a connection inside a set** `W` of vertices: if the hyperedges inside `W`
that contain `x` and another vertex belong to `T`, the probability that `x` is connected to `y ≠ x`
inside `W` is at most the sum, over the hyperedges `e ∈ T` and their members `u ≠ x`, of the bias of
`e` times the probability that `u` is connected to `y` inside `W` without `x`. -/
theorem connProbIn_le_sum_mul [Countable E] [DecidableEq V] {W : Set V} {T : Finset E}
    (hT : ∀ e, x ∈ G.members e → (∃ z ∈ G.members e, z ≠ x) → (G.members e : Set V) ⊆ W → e ∈ T)
    (hxy : x ≠ y) : G.connProbIn p W x y ≤
      ∑ e ∈ T, ∑ u ∈ (G.members e).erase x, p e * G.connProbIn p (W \ {x}) u y := by
  -- only the hyperedges of `T` at `x` are needed
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun e => x ∈ G.members e) T) fun e _ _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (p e).property.1 (G.connProbIn_nonneg p _ u y))
  have hsub : {ω | G.conn (G.inside W ω) x y} ⊆ ⋃ e ∈ T.filter fun e => x ∈ G.members e,
      ⋃ u ∈ (G.members e).erase x,
        {ω | ω e = true} ∩ {ω | G.conn (G.inside (W \ {x}) ω) u y} := fun ω h => by
    obtain ⟨e, he, hx, u, hu, hux, huy⟩ := exists_conn_inside_of_conn h hxy
    rw [inside_eq_true] at he
    rw [inside_inside, Set.inter_comm, ← Set.sdiff_eq] at huy
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨hT e hx ⟨u, hu, hux⟩ he.2, hx⟩)
      (Set.mem_biUnion (Finset.mem_erase.2 ⟨hux, hu⟩) ⟨he.1, huy⟩)
  calc G.connProbIn p W x y ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ _ := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun e he => (measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun u _ => le_of_eq ?_)
  -- the connection from `u` does not use the hyperedge `e`
  have hd : DependsOn (· ∈ {ω : E → Bool | ω e = true}) {e} := fun ω ω' h => by simp [h e rfl]
  rw [bernMeasure_inter_eq_mul_of_dependsOn p (measurableSet_setOf_apply_eq e true)
    (G.measurableSet_setOf_conn_inside _ u y) hd (G.dependsOn_conn_inside _ u y)
    (Set.disjoint_singleton_left.2 fun h : (G.members e : Set V) ⊆ W \ {x} =>
      (h (Finset.mem_filter.1 he).2).2 rfl), bernMeasure_eq_true, connProbIn_def]

/-- **The first step of a connection**: if every hyperedge that contains `x` and another vertex
belongs to `T`, the probability that `x` is connected to `y ≠ x` is at most the sum, over the
hyperedges `e ∈ T` and their members `u ≠ x`, of the bias of `e` times the probability that `u` is
connected to `y`. -/
theorem connProb_le_sum_mul [Countable E] [DecidableEq V] {T : Finset E}
    (hT : ∀ e, x ∈ G.members e → (∃ z ∈ G.members e, z ≠ x) → e ∈ T) (hxy : x ≠ y) :
    G.connProb p x y ≤ ∑ e ∈ T, ∑ u ∈ (G.members e).erase x, p e * G.connProb p u y := by
  rw [← connProbIn_univ]
  refine (connProbIn_le_sum_mul p (fun e hx hz _ => hT e hx hz) hxy).trans ?_
  gcongr with e _ u _
  · exact (p e).property.1
  · exact G.connProbIn_le_connProb p _ u y

end Percolation.Network
