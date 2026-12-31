/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Percolation.Network.Relabel
public import Percolation.Network.Operations

/-!
# Bunk beds

A bunk bed has two floors and a few posts. The floors are two copies of a network `G` with the
vertices `V`, and for every vertex `t` of a finite set `T` of *posts* the vertices `t` of the two
floors are joined by an edge that is always open. The hyperedges of the floors are open
independently, and a hyperedge has the same probability as its copy. The bunkbed inequality, which
P. W. Kasteleyn conjectured for bond networks, says that a vertex `u` is joined to `v` on its own
floor with at least the probability of being joined to `v` on the other floor.

* `Network.bunkbed G T` is the network of the bunk bed. Its vertices are the pairs `(v, i)`, where
  the floor `i : Bool` is `false` below and `true` above. The hyperedge `.inl (e, i)` is the copy of
  `e` on the floor `i`, and `.inr t` is the post at `t`.
* `Network.bunkbedProb G T p x y` is the probability that `x` and `y` are joined in the bunk bed.
* `Network.floors G T ω` is the same partition when the two copies of a post are regarded as one
  vertex, which belongs to both floors: `floor T i v` is the vertex `v` of the floor `i`. This model
  is easier to work with. `Network.conn_bunkbed_iff` says that both models have the same
  connections, and `Network.bunkbedProb_eq` that they have the same probabilities.
* `Network.bunkbedProb_relabel`: the probabilities do not depend on the names of the vertices and
  of the hyperedges.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

variable {V E : Type*} [DecidableEq V]

/-- The vertex `v` on the floor `i` of a bunk bed with the posts `T`. A post belongs to both floors
and is represented by its lower copy. -/
def floor (T : Finset V) (i : Bool) (v : V) : V × Bool :=
  (v, i && decide (v ∉ T))

/-- On the lower floor nothing is identified. -/
@[simp]
theorem floor_false (T : Finset V) (v : V) : floor T false v = (v, false) :=
  rfl

/-- A post is the same vertex on both floors. -/
theorem floor_of_mem {T : Finset V} {v : V} (hv : v ∈ T) (i : Bool) : floor T i v = (v, false) := by
  simp [floor, hv]

/-- A vertex that is not a post has a copy on each floor. -/
theorem floor_of_notMem {T : Finset V} {v : V} (hv : v ∉ T) (i : Bool) : floor T i v = (v, i) := by
  simp [floor, hv]

/-- Two vertices of the floors coincide when they are copies of one vertex and lie on one floor or
at a post. -/
theorem floor_eq_floor_iff {T : Finset V} {i j : Bool} {u v : V} :
    floor T i u = floor T j v ↔ u = v ∧ (i = j ∨ v ∈ T) := by
  by_cases hv : v ∈ T
  · by_cases huv : u = v
    · simp [huv, floor_of_mem hv, hv]
    · simp [floor, huv]
  · by_cases huv : u = v
    · simp [huv, floor_of_notMem hv, hv]
    · simp [floor, huv]

namespace Network

variable (G : Network V E) (T : Finset V)

/-- The bunk bed over `G` with the posts `T`: two copies of `G`, on the vertices `(v, false)` below
and `(v, true)` above, and for every post `t` an edge between `(t, false)` and `(t, true)`. -/
def bunkbed : Network (V × Bool) (E × Bool ⊕ T) where
  members := Sum.elim (fun e => (G.members e.1).image fun v => (v, e.2))
    fun t => {(t.val, false), (t.val, true)}

/-- The copy of the hyperedge `e.1` on the floor `e.2`. -/
@[simp]
theorem members_bunkbed_inl (e : E × Bool) :
    (G.bunkbed T).members (.inl e) = (G.members e.1).image fun v => (v, e.2) :=
  rfl

/-- The edge at a post. -/
@[simp]
theorem members_bunkbed_inr (t : T) :
    (G.bunkbed T).members (.inr t) = {(t.val, false), (t.val, true)} :=
  rfl

/-- The bunk bed over a bond network is a bond network. -/
theorem isBond_bunkbed {G : Network V E} (hG : G.IsBond) (T : Finset V) : (G.bunkbed T).IsBond :=
  Sum.forall.2 ⟨fun e => Finset.card_image_le.trans (hG e.1), fun _ => Finset.card_le_two⟩

/-- The clusters of the two floors when the two copies of every post are regarded as one vertex. The
state of the hyperedge `e` on the floor `i` is `ω (e, i)`. -/
@[instance_reducible]
def floors (ω : E × Bool → Bool) : Setoid (V × Bool) :=
  ⨆ i, (G.conn fun e => ω (e, i)).map (floor T i)

variable {G T}

/-- A connection of `G` on the floor `i` is a connection of the bunk bed. -/
theorem floors_of_conn {ω : E × Bool → Bool} {i : Bool} {u v : V}
    (h : G.conn (fun e => ω (e, i)) u v) : G.floors T ω (floor T i u) (floor T i v) :=
  (le_iSup (fun i => (G.conn fun e => ω (e, i)).map (floor T i)) i)
    (Setoid.le_comap_map (f := floor T i) h)

/-- **The two copies of a post may be regarded as one vertex.** -/
theorem conn_bunkbed_iff {ω : E × Bool → Bool} {u v : V} {i j : Bool} :
    (G.bunkbed T).conn (Sum.elim ω fun _ => true) (u, i) (v, j) ↔
      G.floors T ω (floor T i u) (floor T j v) := by
  set C := (G.bunkbed T).conn (Sum.elim ω fun _ => true)
  have hpost : ∀ i v, C (v, i) (floor T i v) := by
    intro i v
    by_cases hv : v ∈ T
    · rw [floor_of_mem hv]
      exact conn_of_mem_members (e := .inr ⟨v, hv⟩) rfl (by cases i <;> simp) (by simp)
    · rw [floor_of_notMem hv]
  constructor
  · intro h
    have hle : C ≤ (G.floors T ω).comap fun x => floor T x.2 x.1 := by
      refine Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_
      rcases e with ⟨e, i⟩ | t
      · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
        exact floors_of_conn (conn_of_mem_members (G := G) (e := e) he hx' hy')
      · have key : ∀ x ∈ (G.bunkbed T).members (.inr t), floor T x.2 x.1 = (t.val, false) := by
          simp [floor_of_mem t.property]
        rw [Setoid.comap_rel, key x hx, key y hy]
    exact hle h
  · intro h
    have hle : G.floors T ω ≤ C := iSup_le fun i => Setoid.gc_map_comap.l_le <|
      Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ =>
        have hxy : C (x, i) (y, i) := conn_of_mem_members (G := G.bunkbed T) (e := .inl (e, i)) he
          (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
        C.trans' (C.symm' (hpost i x)) (C.trans' hxy (hpost i y))
    exact C.trans' (hpost i u) (C.trans' (hle h) (C.symm' (hpost j v)))

variable [Fintype E] [DecidableEq E] (G T)

/-- The probability that two vertices of the bunk bed over `G` are joined, when the copies of every
hyperedge `e` are open with probability `p e`, independently, and the posts `T` are always open. -/
noncomputable def bunkbedProb (p : E → ℝ) (x y : V × Bool) : ℝ :=
  bernProb (Sum.elim (fun e : E × Bool => p e.1) fun _ : T => 1) {ω | (G.bunkbed T).conn ω x y}

/-- Unfolding of `Network.bunkbedProb`. -/
theorem bunkbedProb_def (p : E → ℝ) (x y : V × Bool) :
    G.bunkbedProb T p x y = bernProb (Sum.elim (fun e : E × Bool => p e.1) fun _ : T => 1)
      {ω | (G.bunkbed T).conn ω x y} :=
  rfl

/-- The probability of a connection in the bunk bed, when the two copies of a post are regarded as
one vertex. -/
theorem bunkbedProb_eq (p : E → ℝ) (u v : V) (i j : Bool) :
    G.bunkbedProb T p (u, i) (v, j) =
      bernProb (fun e : E × Bool => p e.1) {ω | G.floors T ω (floor T i u) (floor T j v)} := by
  rw [bunkbedProb_def, bernProb_sumElim_one]
  simp only [Set.mem_ofPred_eq, conn_bunkbed_iff]

/-- Connections in the bunk bed are symmetric. -/
theorem bunkbedProb_comm (p : E → ℝ) (x y : V × Bool) :
    G.bunkbedProb T p x y = G.bunkbedProb T p y x := by
  simp only [bunkbedProb_def, ((G.bunkbed T).conn _).comm' (x := x)]

/-- **Relabelling.** A relabelling `f` of the vertices and `g` of the hyperedges that respects
membership and the posts keeps the probabilities in the bunk bed. -/
theorem bunkbedProb_relabel {V' E' : Type*} [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : Network V E} {G' : Network V' E'} {T : Finset V} {T' : Finset V'} (f : V ≃ V')
    (g : E ≃ E') (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e)
    (hT : ∀ v, f v ∈ T' ↔ v ∈ T) (p : E' → ℝ) (u v : V) (i j : Bool) :
    G'.bunkbedProb T' p (f u, i) (f v, j) = G.bunkbedProb T (p ∘ g) (u, i) (v, j) := by
  let f' : V × Bool ≃ V' × Bool := f.prodCongr (Equiv.refl _)
  let g' : E × Bool ⊕ T ≃ E' × Bool ⊕ T' :=
    (g.prodCongr (Equiv.refl _)).sumCongr (f.subtypeEquiv fun v => (hT v).symm)
  have h' : ∀ e x, f' x ∈ (G'.bunkbed T').members (g' e) ↔ x ∈ (G.bunkbed T).members e := by
    rintro (⟨e, i⟩ | t) ⟨x, b⟩
    · simp only [f', g', Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply, Prod.map_apply,
        Equiv.refl_apply, members_bunkbed_inl, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hy, rfl, rfl⟩
        exact ⟨x, (h e x).1 hy, rfl, rfl⟩
      · rintro ⟨y, hy, rfl, rfl⟩
        exact ⟨f y, (h e y).2 hy, rfl, rfl⟩
    · simp [f', g']
  rw [bunkbedProb_def, bunkbedProb_def]
  have hq : (Sum.elim (fun e : E × Bool => (p ∘ g) e.1) fun _ : T => (1 : ℝ)) =
      (Sum.elim (fun e : E' × Bool => p e.1) fun _ : T' => 1) ∘ g' := by
    funext x
    rcases x with x | x <;> rfl
  rw [hq, ← bernProb_comp_equiv]
  refine congrArg _ (Set.ext fun ω => ?_)
  exact conn_relabel f' g' h' ω (u, i) (v, j)

end Network

end Percolation
