/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import BernoulliCube.Influence
public import Percolation.Law.Basic
public import Percolation.Network.Operations

/-!
# Deletion and contraction of one edge

Outline: `GUIDE.md` §2.7.

Condition on the state of one edge `e` with the ends `x` and `w`. When `e` is closed it may be
erased, and when it is open it may be contracted: the vertex `w` is sent to `x` by
`Network.contractTo x w`. The terminal partition of `G` with `e` closed is that of `G.erase e`
(`Network.termPartition_erase`), and with `e` open it is that of the contracted network with the
terminals `contractTo x w ∘ t` (`Network.termPartition_contractTo`). Hence every probability of an
event of the terminal partition is affine in the probability of `e`
(`Network.bernProb_termPartition_mem`, `Network.termLaw_eq_erase_add_contract`,
`Network.termLaw_update`). For a hyperedge `e` that meets a root set `U`, every mean of a function
of the cluster of `U` is affine in the probability of `e`: when `e` is closed it is erased, and when
it is open it is erased after its members have been added to `U` (`Network.bernExp_cluster_peel`,
and `Network.bernExp_cluster_avoid_peel` in `ω - S`). Joining `x` and `w` relates `a` and `b`
when `a ∼ b`, or `a ∼ x` and `w ∼ b`, or `a ∼ w` and `x ∼ b` (`Setoid.sup_block_pair_iff'`,
`Network.conn_map_contractTo_iff`), and it makes the events of a lower set of partitions less
likely (`Network.bernProb_map_contractTo_le`).

* `Network.IsBond.induction_at`: induction over the edges at one terminal of a bond network, by
  deletion and contraction. The measure is the number of edges with two different members.
* `Network.induction_rootSet`: induction for a root set `U`; an open hyperedge that meets `U` adds
  its members to the roots.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E T : Type*} [DecidableEq V] [DecidableEq E]

/-! ### Contraction of a vertex -/

/-- Contraction of the edge `{x, w}` to the vertex `x`: `w` is sent to `x`, and every other vertex
is fixed. -/
def contractTo (x w : V) : V → V :=
  Function.update id w x

/-- The contracted vertex goes to `x`. -/
@[simp]
theorem contractTo_self (x w : V) : contractTo x w w = x :=
  Function.update_self ..

/-- The other vertices are fixed. -/
theorem contractTo_of_ne (x : V) {w v : V} (h : v ≠ w) : contractTo x w v = v :=
  Function.update_of_ne h ..

/-- The contraction identifies exactly the two ends. -/
theorem ker_contractTo (x w : V) : Setoid.ker (contractTo x w) = Setoid.block {x, w} := by
  ext a b
  simp only [Setoid.ker_def, Setoid.block_rel, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_ne a w with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
  · simp
  · rw [contractTo_self, contractTo_of_ne _ hb]
    grind
  · simp
  · rcases eq_or_ne b w with rfl | hbw
    · rw [contractTo_self, contractTo_of_ne _ ha]
      grind
    · rw [contractTo_of_ne _ ha, contractTo_of_ne _ hbw]
      grind

/-! ### One closed or open edge -/

variable (G : Network V E)

omit [DecidableEq V] in
/-- The clusters of `G.erase e` are those of `G` with `e` closed. -/
theorem conn_erase (e : E) (ω : E → Bool) :
    (G.erase e).conn ω = G.conn (Function.update ω e false) :=
  conn_congr fun _ _ => exists_congr fun f => by
    rcases eq_or_ne f e with rfl | hf
    · simp
    · simp [hf]

omit [DecidableEq V] in
/-- Erasing a hyperedge keeps bond networks. -/
theorem IsBond.erase {G : Network V E} (hG : G.IsBond) (e : E) : (G.erase e).IsBond := fun f => by
  rcases eq_or_ne f e with rfl | hf
  · simp
  · simpa [hf] using hG f

omit [DecidableEq V] in
/-- **A closed edge may be erased.** -/
theorem termPartition_erase (e : E) (t : T → V) (ω : E → Bool) :
    (G.erase e).termPartition t ω = G.termPartition t (Function.update ω e false) := by
  rw [termPartition, conn_erase, termPartition]

/-- **An open edge may be contracted.** If the edge `e` has the ends `x` and `w`, the clusters of
`G` with `e` open are the traces of the clusters of the contracted network. -/
theorem comap_conn_contractTo {e : E} {x w : V} (he : G.members e = {x, w}) (ω : E → Bool) :
    (((G.erase e).map (contractTo x w)).conn ω).comap (contractTo x w) =
      G.conn (Function.update ω e true) := by
  rw [conn_map, Setoid.comap_map_eq_sup_ker, ker_contractTo, conn_erase, conn_update_true, he,
    coe_insert, coe_singleton]

/-- **An open edge may be contracted**, for the terminal partition. The terminals follow the
contraction. -/
theorem termPartition_contractTo {e : E} {x w : V} (he : G.members e = {x, w}) (t : T → V)
    (ω : E → Bool) :
    ((G.erase e).map (contractTo x w)).termPartition (contractTo x w ∘ t) ω =
      G.termPartition t (Function.update ω e true) := by
  rw [termPartition, termPartition, ← G.comap_conn_contractTo he ω]
  rfl

omit [DecidableEq E] in
/-- **Joining two vertices.** The terminal partition of the network in which `w` has been sent
to `x` is the trace of the clusters joined with the block `{x, w}`. -/
theorem termPartition_map_contractTo (x w : V) (t : T → V) (ω : E → Bool) :
    (G.map (contractTo x w)).termPartition (contractTo x w ∘ t) ω =
      (G.conn ω ⊔ Setoid.block {x, w}).comap t := by
  rw [← ker_contractTo, ← Setoid.comap_map_eq_sup_ker, ← conn_map]
  rfl

omit [DecidableEq E] in
/-- **Joining two vertices**, for one pair: after `w` has been sent to `x`, the images of `a` and
`b` are joined when `a` and `b` were joined, or when one of them was joined to `x` and the other
to `w`. -/
theorem conn_map_contractTo_iff (x w : V) (ω : E → Bool) (a b : V) :
    (G.map (contractTo x w)).conn ω (contractTo x w a) (contractTo x w b) ↔
      G.conn ω a b ∨ G.conn ω a x ∧ G.conn ω w b ∨ G.conn ω a w ∧ G.conn ω x b :=
  (Eq.to_iff (congrArg (fun r : Setoid V => r a b)
    (G.termPartition_map_contractTo x w id ω))).trans Setoid.sup_block_pair_iff'

omit [DecidableEq V] [DecidableEq E] in
/-- A vertex whose hyperedges contain no other vertex is joined only to itself. -/
theorem conn_iff_eq_of_forall_members {x : V} (hx : ∀ e, x ∈ G.members e → G.members e = {x})
    (ω : E → Bool) {y : V} : G.conn ω x y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ (G.conn ω).refl' x⟩
  have hle : G.conn ω ≤ Setoid.ker (· = x) := Setoid.eqvGen_le fun a b ⟨e, _, ha, hb⟩ => by
    refine propext ⟨fun hax => ?_, fun hbx => ?_⟩
    · subst hax
      simpa [hx e ha] using hb
    · subst hbx
      simpa [hx e hb] using ha
  exact (eq_iff_iff.1 (hle h)).1 rfl |>.symm

omit [DecidableEq E] in
/-- If every hyperedge at `z` has the single member `z`, deleting `z` changes no connection. -/
theorem conn_avoid_singleton_of_forall {z : V}
    (h : ∀ e, z ∈ G.members e → G.members e = {z}) (ω : E → Bool) :
    G.conn (G.avoid {z} ω) = G.conn ω := by
  refine le_antisymm (G.conn_mono (G.avoid_le {z} ω))
    (Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_)
  by_cases hz : z ∈ G.members e
  · rw [h e hz, Finset.mem_singleton] at hx hy
    subst hx hy
    exact (G.conn _).refl' _
  · exact .rel _ _ ⟨e, G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 hz⟩, hx, hy⟩

variable [Fintype E]

/-- Joining two vertices makes the events of a lower set of terminal partitions less likely. -/
theorem bernProb_map_contractTo_le (x w : V) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    {A : Set (Setoid T)} (hA : IsLowerSet A) :
    bernProb p {ω | (G.map (contractTo x w)).termPartition (contractTo x w ∘ t) ω ∈ A} ≤
      bernProb p {ω | G.termPartition t ω ∈ A} :=
  bernProb_mono hp fun ω (hω : _ ∈ A) => by
    rw [termPartition_map_contractTo] at hω
    exact hA (Setoid.comap_monotone t le_sup_left) hω

/-- **One edge, for events of the terminal partition.** The probability of an event of the terminal
partition is affine in the probability of the edge `e`: at `0` the edge is erased, and at `1` it is
contracted. -/
theorem bernProb_termPartition_mem {e : E} {x w : V} (he : G.members e = {x, w}) (t : T → V)
    (p : E → ℝ) (A : Set (Setoid T)) :
    bernProb p {ω | G.termPartition t ω ∈ A} =
      (1 - p e) * bernProb p {ω | (G.erase e).termPartition t ω ∈ A} +
        p e * bernProb p
          {ω | ((G.erase e).map (contractTo x w)).termPartition (contractTo x w ∘ t) ω ∈ A} := by
  simp only [bernProb_def, termPartition_erase, G.termPartition_contractTo he]
  rw [bernExp_split _ _ e, add_comm]
  rfl

/-- **One edge.** Condition on the state of an edge `e` with the ends `x` and `w`: when it is
closed it may be erased, and when it is open it may be contracted. -/
theorem termLaw_eq_erase_add_contract (t : T → V) (p : E → ℝ) {e : E} {x w : V}
    (he : G.members e = {x, w}) (π : Setoid T) :
    G.termLaw t p π = (1 - p e) * (G.erase e).termLaw t p π +
      p e * ((G.erase e).map (contractTo x w)).termLaw (contractTo x w ∘ t) p π :=
  G.bernProb_termPartition_mem he t p {π}

/-- **The law along one edge.** The law is affine in the probability `q` of an edge `e` with the
ends `x` and `w`; the erased and the contracted networks do not see the edge `e`. -/
theorem termLaw_update (t : T → V) (p : E → ℝ) {e : E} {x w : V} (he : G.members e = {x, w})
    (q : ℝ) (π : Setoid T) :
    G.termLaw t (Function.update p e q) π = (1 - q) * (G.erase e).termLaw t p π +
      q * ((G.erase e).map (contractTo x w)).termLaw (contractTo x w ∘ t) p π := by
  have h₁ : (G.erase e).termLaw t (Function.update p e q) π = (G.erase e).termLaw t p π :=
    bernProb_update_bias_of_iff p e q false fun ω => by
      simp only [termPartition_erase, Function.update_idem]
  have h₂ : ((G.erase e).map (contractTo x w)).termLaw (contractTo x w ∘ t)
      (Function.update p e q) π =
        ((G.erase e).map (contractTo x w)).termLaw (contractTo x w ∘ t) p π :=
    bernProb_update_bias_of_iff p e q true fun ω => by
      simp only [termPartition_contractTo G he, Function.update_idem]
  rw [G.termLaw_eq_erase_add_contract t (Function.update p e q) he π, Function.update_self, h₁, h₂]

/-! ### One edge at a root set -/

section Peel

variable [Fintype V]

omit [Fintype V] [Fintype E] in
/-- Setting the state of `e` in `ω - S` is the same as setting it in `ω - S` of `G.erase e`,
with the state of `e` the state of `ω` and `e` avoiding `S`. -/
private theorem avoid_update_erase (S : Finset V) (e : E) (x : E → Bool) (b : Bool) :
    G.avoid S (Function.update x e b) =
      Function.update ((G.erase e).avoid S x) e (b && decide (Disjoint (G.members e) S)) := by
  funext f
  rcases eq_or_ne f e with rfl | hf
  · simp [avoid_apply]
  · simp [avoid_apply, hf]

omit [Fintype V] [Fintype E] in
/-- Closing `e` is erasing it, also after the deletion of a set of vertices. -/
theorem conn_avoid_update_false (S : Finset V) (e : E) (ω : E → Bool) :
    G.conn (G.avoid S (Function.update ω e false)) = (G.erase e).conn ((G.erase e).avoid S ω) := by
  rw [conn_erase]
  congr 1
  funext f
  rcases eq_or_ne f e with rfl | hf
  · simp [avoid_apply]
  · simp [avoid_apply, Function.update_of_ne hf, members_erase_of_ne G hf]

/-- **Peeling an edge at the root set.** Let `e` meet the root set `U` and have no member in `S`.
For any function `F` of the cluster of `U` in `ω - S`, the mean of `F` is affine in the probability
of `e`: when `e` is closed it may be erased, and when it is open it may be erased after its members
have been added to `U`. -/
theorem bernExp_cluster_avoid_peel (p : E → ℝ) {e : E} {S U : Finset V}
    (hS : Disjoint (G.members e) S) (hU : ¬Disjoint (G.members e) U) (F : Finset V → ℝ) :
    bernExp p (fun ω => F (G.cluster (G.avoid S ω) U)) =
      (1 - p e) * bernExp p (fun ω => F ((G.erase e).cluster ((G.erase e).avoid S ω) U)) +
        p e * bernExp p (fun ω => F ((G.erase e).cluster ((G.erase e).avoid S ω)
          (U ∪ G.members e))) := by
  rw [bernExp_split p _ e]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (fun y => (1 - p e) * y) (bernExp_congr p fun x => ?_)
    have hf : G.avoid S (Function.update x e false) e = false := by simp [avoid_apply]
    rw [G.cluster_eq_erase_of_closed hf]
    simp only [G.avoid_update_erase, Bool.false_and, G.erase_cluster_update]
  · refine congrArg (fun y => p e * y) (bernExp_congr p fun x => ?_)
    have hon : G.avoid S (Function.update x e true) e = true := by simp [avoid_apply, hS]
    have hdec : (true && decide (Disjoint (G.members e) S)) = true := by simp [hS]
    rw [G.cluster_eq_erase_union hon hU, G.avoid_update_erase, hdec, G.erase_cluster_update]

/-- `Network.bernExp_cluster_avoid_peel` for events. -/
theorem bernProb_cluster_avoid_peel (p : E → ℝ) {e : E} {S U : Finset V}
    (hS : Disjoint (G.members e) S) (hU : ¬Disjoint (G.members e) U) (P : Finset V → Prop) :
    bernProb p {ω | P (G.cluster (G.avoid S ω) U)} =
      (1 - p e) * bernProb p {ω | P ((G.erase e).cluster ((G.erase e).avoid S ω) U)} +
        p e * bernProb p {ω | P ((G.erase e).cluster ((G.erase e).avoid S ω)
          (U ∪ G.members e))} := by
  classical
  simpa only [bernExp_ite_one] using
    G.bernExp_cluster_avoid_peel p hS hU fun K => if P K then 1 else 0

/-- **Peeling an edge at the roots.** With probability `1 - p e` the hyperedge `e` is closed and may
be erased; with probability `p e` it is open, and it may be erased when its members are added to the
roots. -/
theorem bernExp_cluster_peel (p : E → ℝ) {e : E} {U : Finset V}
    (hU : ¬Disjoint (G.members e) U) (F : Finset V → ℝ) :
    (bernExp p fun ω => F (G.cluster ω U)) =
      (1 - p e) * (bernExp p fun ω => F ((G.erase e).cluster ω U)) +
        p e * bernExp p fun ω => F ((G.erase e).cluster ω (U ∪ G.members e)) := by
  simpa only [avoid_empty] using
    G.bernExp_cluster_avoid_peel p (S := ∅) (disjoint_empty_right _) hU F

/-- `Network.bernExp_cluster_peel` for events. -/
theorem bernProb_cluster_peel (p : E → ℝ) {e : E} {U : Finset V}
    (hU : ¬Disjoint (G.members e) U) (P : Finset V → Prop) :
    bernProb p {ω | P (G.cluster ω U)} =
      (1 - p e) * bernProb p {ω | P ((G.erase e).cluster ω U)} +
        p e * bernProb p {ω | P ((G.erase e).cluster ω (U ∪ G.members e))} := by
  simpa only [avoid_empty] using
    G.bernProb_cluster_avoid_peel p (S := ∅) (disjoint_empty_right _) hU P

omit [DecidableEq V] in
/-- The expectation of a function of the clusters of `G.erase e` does not see the bias of `e`. -/
theorem bernExp_erase_cluster_update (p : E → ℝ) (e : E) (U : Finset V) (F : Finset V → ℝ)
    (t : ℝ) :
    bernExp (Function.update p e t) (fun ω => F ((G.erase e).cluster ω U)) =
      bernExp p fun ω => F ((G.erase e).cluster ω U) := by
  refine bernExp_congr_bias (s := ({e}ᶜ : Set E)) (fun ω ω' h => ?_) fun i hi =>
    Function.update_of_ne (Set.mem_compl_singleton_iff.1 hi) t p
  have hω : ω' = Function.update ω e (ω' e) := by
    funext i
    rcases eq_or_ne i e with rfl | hi'
    · simp
    · simp [Function.update_of_ne hi', h i (Set.mem_compl_singleton_iff.2 hi')]
  rw [hω, G.erase_cluster_update]

/-- `Network.bernExp_cluster_peel` with the probability of `e` replaced by `t`: the mean is affine
in `t`. -/
theorem bernExp_cluster_update (p : E → ℝ) {e : E} {U : Finset V}
    (hU : ¬Disjoint (G.members e) U) (F : Finset V → ℝ) (t : ℝ) :
    (bernExp (Function.update p e t) fun ω => F (G.cluster ω U)) =
      (1 - t) * (bernExp p fun ω => F ((G.erase e).cluster ω U)) +
        t * bernExp p fun ω => F ((G.erase e).cluster ω (U ∪ G.members e)) := by
  rw [G.bernExp_cluster_peel (Function.update p e t) hU F, Function.update_self,
    G.bernExp_erase_cluster_update p e U F t,
    G.bernExp_erase_cluster_update p e (U ∪ G.members e) F t]

/-- `Network.bernExp_cluster_update` for events. -/
theorem bernProb_cluster_update (p : E → ℝ) {e : E} {U : Finset V}
    (hU : ¬Disjoint (G.members e) U) (P : Finset V → Prop) (t : ℝ) :
    bernProb (Function.update p e t) {ω | P (G.cluster ω U)} =
      (1 - t) * bernProb p {ω | P ((G.erase e).cluster ω U)} +
        t * bernProb p {ω | P ((G.erase e).cluster ω (U ∪ G.members e))} := by
  classical
  simpa only [bernExp_ite_one] using
    G.bernExp_cluster_update p hU (fun K => if P K then 1 else 0) t

/-- The connections of `c` in `ω - B` see neither the state nor the bias of a hyperedge `e` that
meets `B`, and `e` may be erased. -/
theorem bernProb_cluster_avoid_update (p : E → ℝ) {e : E} {B : Finset V}
    (he : ¬Disjoint (G.members e) B) (a c : V) (t : ℝ) :
    bernProb (Function.update p e t) {ω | a ∈ G.cluster (G.avoid B ω) {c}} =
      bernProb p {ω | a ∈ (G.erase e).cluster ((G.erase e).avoid B ω) {c}} := by
  have hpt : ∀ ω, G.cluster (G.avoid B ω) {c} =
      (G.erase e).cluster ((G.erase e).avoid B ω) {c} := fun ω => by
    have h := G.avoid_update_erase B e ω (ω e)
    rw [Function.update_eq_self, decide_eq_false he, Bool.and_false] at h
    rw [h, G.cluster_eq_erase_of_closed (Function.update_self ..), G.erase_cluster_update]
  simp only [← hpt, bernProb_def]
  refine bernExp_congr_bias (s := ({e}ᶜ : Set E)) (fun ω ω' h => ?_) fun i hi =>
    Function.update_of_ne (Set.mem_compl_singleton_iff.1 hi) t p
  have hω : G.avoid B ω = G.avoid B ω' := G.dependsOn_avoid B fun f hf =>
    h f (Set.mem_compl_singleton_iff.2 fun hfe => he (hfe ▸ hf))
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hω, Pi.one_apply]

end Peel

/-! ### Inductions -/

omit [Fintype E] in
/-- **Induction over the edges at a terminal `i`** of a bond network, by deletion and contraction.
In `base` no edge joins `t i` to another vertex. -/
theorem IsBond.induction_at [Finite E] (i : T) {P : Network V E → (T → V) → Prop}
    (base : ∀ G t, G.IsBond → (∀ e, t i ∈ G.members e → G.members e = {t i}) → P G t)
    (step : ∀ G t e w, G.IsBond → w ≠ t i → G.members e = {t i, w} → P (G.erase e) t →
      P ((G.erase e).map (contractTo (t i) w)) (contractTo (t i) w ∘ t) → P G t)
    {G : Network V E} (hG : G.IsBond) (t : T → V) : P G t := by
  have := Fintype.ofFinite E
  -- the number of edges with two different members
  let n : Network V E → ℕ := fun G => #{e | 1 < #(G.members e)}
  induction hn : n G using Nat.strong_induction_on generalizing G t with
  | _ k ih =>
  by_cases hb : ∀ e, t i ∈ G.members e → G.members e = {t i}
  · exact base G t hG hb
  push Not at hb
  obtain ⟨e, hie, hne⟩ := hb
  obtain ⟨w, hwe, hw⟩ : ∃ w ∈ G.members e, w ≠ t i := by
    by_contra! h
    exact hne (eq_singleton_iff_unique_mem.2 ⟨hie, h⟩)
  have he : G.members e = {t i, w} :=
    (eq_of_subset_of_card_le (insert_subset hie (singleton_subset_iff.2 hwe))
      ((hG e).trans (card_pair hw.symm).ge)).symm
  have hlt : n (G.erase e) < k := by
    rw [← hn]
    refine card_lt_card ⟨fun f hf => ?_, fun h => ?_⟩
    · rcases eq_or_ne f e with rfl | hfe
      · simp at hf
      · simpa [hfe] using hf
    · have : e ∈ ({e | 1 < #(G.members e)} : Finset E) := by simp [he, card_pair hw.symm]
      simpa using h this
  have hle : n ((G.erase e).map (contractTo (t i) w)) ≤ n (G.erase e) :=
    card_le_card (monotone_filter_right _ fun _ _ hf => hf.trans_le card_image_le)
  exact step G t e w hG hw he (ih _ hlt (hG.erase e) t rfl)
    (ih _ (hle.trans_lt hlt) (isBond_map (hG.erase e) _) _ rfl)

omit [Fintype E] in
/-- The same induction for a root set `U`: the hyperedge is erased, and its members are added to the
roots when it is open. -/
theorem induction_rootSet [Finite E] {P : Network V E → Finset V → Prop}
    (base : ∀ G U, (∀ e, Disjoint (G.members e) U) → P G U)
    (step : ∀ G U e, ¬Disjoint (G.members e) U → P (G.erase e) U →
      P (G.erase e) (U ∪ G.members e) → P G U) (G : Network V E) (U : Finset V) : P G U := by
  have := Fintype.ofFinite E
  -- the number of nonempty hyperedges
  let n : Network V E → ℕ := fun G => #{e | (G.members e).Nonempty}
  induction hn : n G using Nat.strong_induction_on generalizing G U with
  | _ k ih =>
  by_cases hb : ∀ e, Disjoint (G.members e) U
  · exact base G U hb
  push Not at hb
  obtain ⟨e, he⟩ := hb
  have hlt : n (G.erase e) < k := by
    rw [← hn]
    refine card_lt_card ⟨fun f hf => ?_, fun h => ?_⟩
    · rcases eq_or_ne f e with rfl | hfe
      · simp at hf
      · simpa [hfe] using hf
    · have hne : (G.members e).Nonempty := (not_disjoint_iff_nonempty_inter.1 he).mono
        inter_subset_left
      have : e ∈ ({e | (G.members e).Nonempty} : Finset E) := by simpa using hne
      simpa using h this
  exact step G U e he (ih _ hlt _ U rfl) (ih _ hlt _ _ rfl)

end Percolation.Network
