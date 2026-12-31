/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.Minimal

/-!
# Minimal cutsets are connected through basic cycles

Outline: `GUIDE.md` §1.11.

Mathlib-only tool, after Á. Timár, *Boundary-connectivity via graph theory*, Proc. Amer. Math. Soc.
141 (2013). Let the closed walks `c i` of a graph `G` generate all its cycles modulo 2; for the
lattice `ℤ^d` these are the unit squares. A set `S` of edges, or of vertices, that meets every walk
from `x` to `y` contains a chain from any walk `γ₁` between `x` and `y` to any other such walk `γ₂`,
in which consecutive members lie on a common walk `c i`. No planarity is used.

* `SimpleGraph.Walk.edgeChain`: the edges of a walk as a chain with coefficients modulo 2.
* `SimpleGraph.CyclesSpannedBy c`: the chains of the walks `c i` span those of all closed walks;
  `SimpleGraph.cyclesSpannedBy_iff` is the dual form: an edge function modulo 2 that sums to zero
  along every `c i` sums to zero along every closed walk.
* `SimpleGraph.exists_edge_chain_of_forall_walk`, `SimpleGraph.exists_vertex_chain_of_forall_walk`:
  the chain between two walks `γ₁`, `γ₂` that differ modulo 2 by a sum of the walks `c i`.
* `SimpleGraph.CyclesSpannedBy.reflTransGen_of_minimal_edges`,
  `SimpleGraph.CyclesSpannedBy.reflTransGen_of_minimal_vertices`: a minimal set of edges, or of
  vertices, that separates `x` from `y` is connected by steps between members of a common `c i`.
-/

@[expose] public section

namespace SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V} {b : ι → V}

/-! ### Edge functions modulo 2 along walks -/

/-- If `f` is the gradient modulo 2 of the vertex function `g`, its sum along a walk is the sum of
the values of `g` at the two ends. -/
theorem Walk.sum_map_edges {f : Sym2 V → ZMod 2} {g : V → ZMod 2}
    (h : ∀ u v, G.Adj u v → f s(u, v) = g u + g v) {x y : V} (w : G.Walk x y) :
    (w.edges.map f).sum = g x + g y := by
  induction w with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons u v z huv w ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih, h u v huv, add_assoc,
      CharTwo.add_cancel_left]

/-- The edges of a walk as a chain with coefficients modulo 2: every edge is counted with the parity
of the number of its passages. -/
noncomputable def Walk.edgeChain {x y : V} (w : G.Walk x y) : Sym2 V →₀ ZMod 2 :=
  (w.edges.map fun e => Finsupp.single e 1).sum

/-- A linear functional evaluated at the chain of a walk is the sum of its values at the edges. -/
theorem Walk.map_edgeChain (φ : (Sym2 V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) {x y : V} (w : G.Walk x y) :
    φ w.edgeChain = (w.edges.map fun e => φ (Finsupp.single e 1)).sum := by
  rw [Walk.edgeChain, map_list_sum, List.map_map]
  rfl

/-- The closed walks `c i` generate the cycles of `G` modulo 2: the chain of every closed walk is a
sum of chains of walks `c i`. -/
def CyclesSpannedBy (c : ∀ i, G.Walk (b i) (b i)) : Prop :=
  ∀ ⦃x : V⦄ (w : G.Walk x x),
    w.edgeChain ∈ Submodule.span (ZMod 2) (Set.range fun i => (c i).edgeChain)

/-- **Generation of the cycles in the dual form**: the walks `c i` generate the cycles modulo 2
exactly when every edge function modulo 2 that sums to zero along each `c i` sums to zero along each
closed walk. -/
theorem cyclesSpannedBy_iff {c : ∀ i, G.Walk (b i) (b i)} :
    CyclesSpannedBy c ↔ ∀ f : Sym2 V → ZMod 2, (∀ i, ((c i).edges.map f).sum = 0) →
      ∀ ⦃x : V⦄ (w : G.Walk x x), (w.edges.map f).sum = 0 := by
  constructor
  · intro h f hf x w
    let φ : (Sym2 V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := Finsupp.linearCombination (ZMod 2) f
    have hφ : ∀ {x y : V} (w : G.Walk x y), φ w.edgeChain = (w.edges.map f).sum := fun w => by
      simp [Walk.map_edgeChain, φ]
    have hle : Submodule.span (ZMod 2) (Set.range fun i => (c i).edgeChain) ≤ φ.ker :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hφ _).trans (hf i))
    exact (hφ w).symm.trans (hle (h w))
  · intro h x w
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (Submodule.span (ZMod 2) _) _).1 fun φ hφ => ?_
    rw [Walk.map_edgeChain]
    refine h _ (fun i => ?_) w
    rw [← Walk.map_edgeChain]
    exact (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- If the walks `c i` generate the cycles, an edge function that sums to zero along each `c i` has
equal sums along any two walks with the same ends. -/
theorem CyclesSpannedBy.sum_map_edges_eq {c : ∀ i, G.Walk (b i) (b i)} (hc : CyclesSpannedBy c)
    {x y : V} (γ₁ γ₂ : G.Walk x y) (f : Sym2 V → ZMod 2)
    (hf : ∀ i, ((c i).edges.map f).sum = 0) :
    (γ₁.edges.map f).sum = (γ₂.edges.map f).sum := by
  have h := cyclesSpannedBy_iff.1 hc f hf (γ₁.append γ₂.reverse)
  rwa [Walk.edges_append, Walk.edges_reverse, List.map_append, List.sum_append, List.map_reverse,
    List.sum_reverse, CharTwo.add_eq_zero] at h

/-! ### The chain between two walks -/

/-- **A separating set of edges contains a chain between any two walks.** Let `γ₁`, `γ₂` be walks
from `x` to `y` that differ modulo 2 by a sum of the closed walks `c i`, in the dual form `hγ`. If
`S` meets every walk from `x` to `y`, it contains a chain of edges from an edge of `γ₁` to an edge
of `γ₂`, in which consecutive edges lie on a common walk `c i`. -/
theorem exists_edge_chain_of_forall_walk (c : ∀ i, G.Walk (b i) (b i)) {x y : V}
    {γ₁ γ₂ : G.Walk x y}
    (hγ : ∀ f : Sym2 V → ZMod 2, (∀ i, ((c i).edges.map f).sum = 0) →
      (γ₁.edges.map f).sum = (γ₂.edges.map f).sum)
    {S : Set (Sym2 V)} (hS : ∀ w : G.Walk x y, ∃ e ∈ w.edges, e ∈ S) :
    ∃ e₁ ∈ γ₁.edges, ∃ e₂ ∈ γ₂.edges, e₁ ∈ S ∧ Relation.ReflTransGen
      (fun e e' => e ∈ S ∧ e' ∈ S ∧ ∃ i, e ∈ (c i).edges ∧ e' ∈ (c i).edges) e₁ e₂ := by
  classical
  by_contra! hcon
  set R : Sym2 V → Sym2 V → Prop :=
    fun e e' => e ∈ S ∧ e' ∈ S ∧ ∃ i, e ∈ (c i).edges ∧ e' ∈ (c i).edges
  -- `χ` is the indicator of the part of `x` in the complement of `S`, and `δ` its gradient
  let χ : V → ZMod 2 := fun v => if ∃ w : G.Walk x v, ∀ e ∈ w.edges, e ∉ S then 1 else 0
  let δ : Sym2 V → ZMod 2 := Sym2.lift ⟨fun u v => χ u + χ v, fun _ _ => add_comm _ _⟩
  have hχx : χ x = 1 := ite_eq_left ⟨.nil, by simp⟩
  have hχy : χ y = 0 := ite_eq_right fun ⟨w, hw⟩ => by
    obtain ⟨e, he, heS⟩ := hS w
    exact hw e he heS
  have hstep : ∀ u v, G.Adj u v → s(u, v) ∉ S →
      (∃ w : G.Walk x u, ∀ e ∈ w.edges, e ∉ S) → ∃ w : G.Walk x v, ∀ e ∈ w.edges, e ∉ S := by
    rintro u v huv he ⟨w, hw⟩
    refine ⟨w.concat huv, fun e' he' => ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    exacts [hw e' he', he]
  have hδ : ∀ e ∈ G.edgeSet, e ∉ S → δ e = 0 := by
    refine Sym2.ind fun u v huv he => ?_
    have : χ u = χ v := if_congr ⟨hstep u v huv he,
      hstep v u huv.symm (by rwa [Sym2.eq_swap])⟩ rfl rfl
    exact (congrArg (· + χ v) this).trans (CharTwo.add_self_eq_zero _)
  -- `K` is the part of `S` that is chained to `γ₁`, and `f` the restriction of `δ` to `K`
  let K : Set (Sym2 V) := {e | ∃ e₁ ∈ γ₁.edges, e₁ ∈ S ∧ Relation.ReflTransGen R e₁ e}
  let f : Sym2 V → ZMod 2 := fun e => if e ∈ K then δ e else 0
  have hf : ∀ {u v : V} (w : G.Walk u v), (∀ e ∈ w.edges, e ∈ S → e ∈ K) →
      (w.edges.map f).sum = χ u + χ v := fun w hw => by
    rw [← w.sum_map_edges (f := δ) fun _ _ _ => rfl]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    by_cases heS : e ∈ S
    · exact ite_eq_left (hw e he heS)
    · exact (ite_eq_right_iff.2 fun _ => hδ e (w.edges_subset_edgeSet he) heS).trans
        (hδ e (w.edges_subset_edgeSet he) heS).symm
  have hf₀ : ∀ {u v : V} (w : G.Walk u v), (∀ e ∈ w.edges, e ∉ K) → (w.edges.map f).sum = 0 :=
    fun w hw => List.sum_eq_zero fun a ha => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact ite_eq_right (hw e he)
  have hKS : K ⊆ S := by
    rintro e ⟨e₁, _, he₁, h⟩
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
    exacts [he₁, h.2.1]
  have hc : ∀ i, ((c i).edges.map f).sum = 0 := fun i => by
    by_cases h : ∃ e ∈ (c i).edges, e ∈ K
    · obtain ⟨e, he, e₁, he₁, he₁S, hee⟩ := h
      refine (hf (c i) fun e' he' he'S => ⟨e₁, he₁, he₁S, hee.tail ⟨?_, he'S, i, he, he'⟩⟩).trans
        (CharTwo.add_self_eq_zero _)
      exact hKS ⟨e₁, he₁, he₁S, hee⟩
    · exact hf₀ _ fun e he heK => h ⟨e, he, heK⟩
  have h := hγ f hc
  rw [hf γ₁ fun e he heS => ⟨e, he, heS, .refl⟩,
    hf₀ γ₂ fun e he ⟨e₁, he₁, he₁S, h⟩ => hcon e₁ he₁ e he he₁S h, hχx, hχy, add_zero] at h
  exact one_ne_zero h

/-- **A separating set of vertices contains a chain between any two walks**: the analogue of
`exists_edge_chain_of_forall_walk` for a set `S` of vertices that meets every walk from `x` to
`y`. -/
theorem exists_vertex_chain_of_forall_walk (c : ∀ i, G.Walk (b i) (b i)) {x y : V}
    {γ₁ γ₂ : G.Walk x y}
    (hγ : ∀ f : Sym2 V → ZMod 2, (∀ i, ((c i).edges.map f).sum = 0) →
      (γ₁.edges.map f).sum = (γ₂.edges.map f).sum)
    {S : Set V} (hS : ∀ w : G.Walk x y, ∃ v ∈ w.support, v ∈ S) :
    ∃ v₁ ∈ γ₁.support, ∃ v₂ ∈ γ₂.support, v₁ ∈ S ∧ Relation.ReflTransGen
      (fun v v' => v ∈ S ∧ v' ∈ S ∧ ∃ i, v ∈ (c i).support ∧ v' ∈ (c i).support) v₁ v₂ := by
  by_cases hx : x ∈ S
  · exact ⟨x, γ₁.start_mem_support, x, γ₂.start_mem_support, hx, .refl⟩
  obtain ⟨e₁, he₁, e₂, he₂, ⟨v₁, hv₁, hv₁S⟩, h⟩ := exists_edge_chain_of_forall_walk c hγ
    (S := {e | ∃ v ∈ e, v ∈ S}) fun w => by
      obtain ⟨v, hv, hvS⟩ := hS w
      rcases eq_or_ne v x with rfl | hvx
      · exact absurd hvS hx
      · rw [← w.reverse_reverse, Walk.support_reverse, List.mem_reverse,
          Walk.mem_support_iff_exists_mem_edges] at hv
        obtain ⟨e, he, hve⟩ := hv.resolve_left hvx
        exact ⟨e, by simpa using he, v, hve, hvS⟩
  have hmem : ∀ {u v : V} {w : G.Walk u v} {e : Sym2 V} {z : V}, e ∈ w.edges → z ∈ e →
      z ∈ w.support := fun he hz => Walk.mem_support_iff_exists_mem_edges.2 (.inr ⟨_, he, hz⟩)
  suffices H : ∀ v ∈ e₂, v ∈ S → ∃ u ∈ γ₁.support, u ∈ S ∧ Relation.ReflTransGen
      (fun v v' => v ∈ S ∧ v' ∈ S ∧ ∃ i, v ∈ (c i).support ∧ v' ∈ (c i).support) u v by
    obtain ⟨v₂, hv₂, hv₂S⟩ : ∃ v ∈ e₂, v ∈ S := by
      rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
      exacts [⟨v₁, hv₁, hv₁S⟩, h.2.1]
    obtain ⟨u, hu, huS, huv⟩ := H v₂ hv₂ hv₂S
    exact ⟨u, hu, v₂, hmem he₂ hv₂, huS, huv⟩
  clear he₂
  induction h with
  | refl => exact fun v hv hvS => ⟨v, hmem he₁ hv, hvS, .refl⟩
  | tail _ h ih =>
    obtain ⟨⟨v, hv, hvS⟩, -, i, he, he'⟩ := h
    intro v' hv' hv'S
    obtain ⟨u, hu, huS, huv⟩ := ih v hv hvS
    exact ⟨u, hu, huS, huv.tail ⟨hvS, hv'S, i, hmem he hv, hmem he' hv'⟩⟩

/-! ### Minimal cutsets -/

/-- **Minimal edge cutsets are connected** (Timár). Let the closed walks `c i` generate the cycles
of `G` modulo 2, and let `S` be a minimal set of edges that meets every walk from `x` to `y`. Any
two edges of `S` are joined by a chain in `S` whose consecutive edges lie on a common walk
`c i`. -/
theorem CyclesSpannedBy.reflTransGen_of_minimal_edges {c : ∀ i, G.Walk (b i) (b i)}
    (hc : CyclesSpannedBy c) {x y : V} {S : Set (Sym2 V)}
    (hS : Minimal (fun S => ∀ w : G.Walk x y, ∃ e ∈ w.edges, e ∈ S) S) {e e' : Sym2 V}
    (he : e ∈ S) (he' : e' ∈ S) :
    Relation.ReflTransGen
      (fun e e' => e ∈ S ∧ e' ∈ S ∧ ∃ i, e ∈ (c i).edges ∧ e' ∈ (c i).edges) e e' := by
  have key : ∀ e ∈ S, ∃ γ : G.Walk x y, ∀ e₁ ∈ γ.edges, e₁ ∈ S → e₁ = e := fun e he => by
    by_contra! h
    refine (hS.2 (y := S \ {e}) (fun w => ?_) Set.sdiff_subset he).2 rfl
    obtain ⟨e₁, he₁, he₁S, hne⟩ := h w
    exact ⟨e₁, he₁, he₁S, hne⟩
  obtain ⟨γ₁, h₁⟩ := key e he
  obtain ⟨γ₂, h₂⟩ := key e' he'
  obtain ⟨e₁, he₁, e₂, he₂, he₁S, h⟩ :=
    exists_edge_chain_of_forall_walk c (hc.sum_map_edges_eq γ₁ γ₂) hS.1
  have he₂S : e₂ ∈ S := by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
    exacts [he₁S, h.2.1]
  rwa [h₁ e₁ he₁ he₁S, h₂ e₂ he₂ he₂S] at h

/-- **Minimal vertex cutsets are connected** (Timár). Let the closed walks `c i` generate the cycles
of `G` modulo 2, and let `S` be a minimal set of vertices that meets every walk from `x` to `y`. Any
two vertices of `S` are joined by a chain in `S` whose consecutive vertices lie on a common walk
`c i`. -/
theorem CyclesSpannedBy.reflTransGen_of_minimal_vertices {c : ∀ i, G.Walk (b i) (b i)}
    (hc : CyclesSpannedBy c) {x y : V} {S : Set V}
    (hS : Minimal (fun S => ∀ w : G.Walk x y, ∃ v ∈ w.support, v ∈ S) S) {v v' : V}
    (hv : v ∈ S) (hv' : v' ∈ S) :
    Relation.ReflTransGen
      (fun v v' => v ∈ S ∧ v' ∈ S ∧ ∃ i, v ∈ (c i).support ∧ v' ∈ (c i).support) v v' := by
  have key : ∀ v ∈ S, ∃ γ : G.Walk x y, ∀ v₁ ∈ γ.support, v₁ ∈ S → v₁ = v := fun v hv => by
    by_contra! h
    refine (hS.2 (y := S \ {v}) (fun w => ?_) Set.sdiff_subset hv).2 rfl
    obtain ⟨v₁, hv₁, hv₁S, hne⟩ := h w
    exact ⟨v₁, hv₁, hv₁S, hne⟩
  obtain ⟨γ₁, h₁⟩ := key v hv
  obtain ⟨γ₂, h₂⟩ := key v' hv'
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁S, h⟩ :=
    exists_vertex_chain_of_forall_walk c (hc.sum_map_edges_eq γ₁ γ₂) hS.1
  have hv₂S : v₂ ∈ S := by
    rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_, _, h⟩
    exacts [hv₁S, h.2.1]
  rwa [h₁ v₁ hv₁ hv₁S, h₂ v₂ hv₂ hv₂S] at h

end SimpleGraph
