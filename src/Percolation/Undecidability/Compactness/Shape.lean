/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Law.TransformClasses
public import Percolation.Undecidability.Defs

/-!
# The shape of a network: contracting its sure hyperedges

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1. Source: *Monotone Functions of Independent Bits*, the chapter on the influences
of a connection.

A hyperedge of probability `0` or `1` is deterministic; the others are random (`randomEdges`).
Contracting the sure hyperedges (those of probability `1`) and dropping the hyperedges of
probability `0` gives a network of the same law whose vertices are determined by the random
hyperedges.

* `Network.shape`: the sure hyperedges are contracted. A sure cluster with a terminal becomes one of
  its terminals; any other sure cluster becomes the set of random hyperedges that meet it, so twin
  clusters merge. Every terminal is tied to its vertex by a sure bond. `Network.termLaw_shape`: the
  shape has the same law; its hyperedges have no more members than those of the network
  (`Network.card_shape_members_inl_le`, `Network.card_shape_members_inr_le`), and at most `|T| - 1`
  of its sure bonds have two ends (`Network.card_shapeVertex_inl_ne_le`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {T A E : Type*}

variable (G : Network (T ⊕ A) E) (p : E → ℝ)

open Classical in
/-- The clusters of the sure hyperedges, those of probability one. -/
@[instance_reducible]
noncomputable def sureConn : Setoid (T ⊕ A) :=
  G.conn fun e => decide (p e = 1)

open Classical in
/-- Unfolding of `Network.sureConn`. -/
theorem sureConn_def : G.sureConn p = G.conn fun e => decide (p e = 1) :=
  rfl

variable [Fintype E]

open Classical in
/-- The random hyperedges that meet the sure cluster of `v`. -/
noncomputable def sureTrace (v : T ⊕ A) : Finset (randomEdges p) :=
  {e | ∃ w ∈ G.members e, G.sureConn p v w}

open Classical in
/-- The vertex of `v` in the shape: a terminal of the sure cluster of `v` if there is one, and
otherwise the set of random hyperedges that meet the sure cluster of `v`. -/
noncomputable def shapeVertex (v : T ⊕ A) : T ⊕ Finset (randomEdges p) :=
  if h : {t | G.sureConn p (.inl t) v}.Nonempty then .inl h.some else .inr (G.sureTrace p v)

variable {G p}

/-- Membership in `Network.sureTrace`. -/
theorem mem_sureTrace {v : T ⊕ A} {e : randomEdges p} :
    e ∈ G.sureTrace p v ↔ ∃ w ∈ G.members e, G.sureConn p v w := by
  classical
  simp [sureTrace]

/-- Vertices of one sure cluster have the same vertex in the shape. -/
theorem shapeVertex_eq_of_sureConn {v w : T ⊕ A} (h : G.sureConn p v w) :
    G.shapeVertex p v = G.shapeVertex p w := by
  have hs : {t | G.sureConn p (.inl t) v} = {t | G.sureConn p (.inl t) w} :=
    Set.ext fun t => ⟨fun ht => (G.sureConn p).trans' ht h,
      fun ht => (G.sureConn p).trans' ht ((G.sureConn p).symm' h)⟩
  have hT : G.sureTrace p v = G.sureTrace p w := Finset.ext fun e => by
    simp only [mem_sureTrace]
    exact ⟨fun ⟨u, hu, hvu⟩ => ⟨u, hu, (G.sureConn p).trans' ((G.sureConn p).symm' h) hvu⟩,
      fun ⟨u, hu, hwu⟩ => ⟨u, hu, (G.sureConn p).trans' h hwu⟩⟩
  unfold shapeVertex
  rw [hs, hT]

/-- A terminal chosen as the vertex of `v` lies in the sure cluster of `v`. -/
theorem sureConn_of_shapeVertex_eq_inl {v : T ⊕ A} {t : T} (h : G.shapeVertex p v = .inl t) :
    G.sureConn p (.inl t) v := by
  by_cases hne : {t | G.sureConn p (.inl t) v}.Nonempty
  · rw [shapeVertex, dite_eq_left hne, Sum.inl.injEq] at h
    subst h
    exact hne.some_mem
  · rw [shapeVertex, dite_eq_right hne] at h
    exact absurd h Sum.inr_ne_inl

/-- A vertex of the shape that is a set of random hyperedges is the trace of the sure cluster. -/
theorem sureTrace_eq_of_shapeVertex_eq_inr {v : T ⊕ A} {S : Finset (randomEdges p)}
    (h : G.shapeVertex p v = .inr S) : G.sureTrace p v = S := by
  by_cases hne : {t | G.sureConn p (.inl t) v}.Nonempty
  · rw [shapeVertex, dite_eq_left hne] at h
    exact absurd h Sum.inl_ne_inr
  · rwa [shapeVertex, dite_eq_right hne, Sum.inr.injEq] at h

variable [DecidableEq E] [DecidableEq T]

/-- The shape of `G` for the probabilities `p`, on the vertices `T ⊕ Finset (randomEdges p)`: each
random hyperedge moved along `shapeVertex`, and a sure bond from each terminal to its vertex.
The deterministic hyperedges have no members. -/
noncomputable def shape (G : Network (T ⊕ A) E) (p : E → ℝ) :
    Network (T ⊕ Finset (randomEdges p)) (E ⊕ T) where
  members := Sum.elim
    (fun e => if e ∈ randomEdges p then (G.members e).image (G.shapeVertex p) else ∅)
    fun t => {.inl t, G.shapeVertex p (.inl t)}

/-- The members of a moved hyperedge. -/
@[simp]
theorem shape_members_inl (e : E) :
    (G.shape p).members (.inl e) =
      if e ∈ randomEdges p then (G.members e).image (G.shapeVertex p) else ∅ :=
  rfl

/-- The members of the sure bond of a terminal. -/
@[simp]
theorem shape_members_inr (t : T) :
    (G.shape p).members (.inr t) = {.inl t, G.shapeVertex p (.inl t)} :=
  rfl

omit [DecidableEq E] [DecidableEq T] in
/-- The vertex of a terminal in the shape is a terminal. -/
theorem exists_shapeVertex_inl_eq (t : T) : ∃ t₀, G.shapeVertex p (.inl t) = .inl t₀ := by
  rw [shapeVertex, dite_eq_left ⟨t, (G.sureConn p).refl' _⟩]
  exact ⟨_, rfl⟩

omit [Fintype E] [DecidableEq E] [DecidableEq T] in
/-- The sure clusters lie in the clusters of every configuration that opens the sure
hyperedges. -/
theorem sureConn_le_conn {ω : E → Bool} (h1 : ∀ e, p e = 1 → ω e = true) :
    G.sureConn p ≤ G.conn ω := by
  classical
  refine G.conn_mono fun e => ?_
  by_cases he : p e = 1
  · simp [he, h1 e he]
  · simp [he]

/-- The clusters of `G` are mapped into the clusters of the shape. -/
private theorem conn_le_comap_shapeVertex {ω : E → Bool} (h0 : ∀ e, p e = 0 → ω e = false) :
    G.conn ω ≤ ((G.shape p).conn (Sum.elim ω fun _ => true)).comap (G.shapeVertex p) := by
  classical
  refine Setoid.eqvGen_le fun u v ⟨e, he, hu, hv⟩ => ?_
  by_cases hR : e ∈ randomEdges p
  · refine .rel _ _ ⟨.inl e, he, ?_, ?_⟩ <;> rw [shape_members_inl, ite_eq_left hR]
    exacts [Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv]
  · have hp1 : p e = 1 := by
      by_contra hp1
      by_cases hp0 : p e = 0
      · simp [h0 e hp0] at he
      · exact hR (mem_randomEdges.2 ⟨hp0, hp1⟩)
    have huv : G.sureConn p u v := .rel _ _ ⟨e, decide_eq_true hp1, hu, hv⟩
    rw [Setoid.comap_rel, shapeVertex_eq_of_sureConn huv]

omit [DecidableEq E] [DecidableEq T] in
/-- The label of a vertex of the shape: the cluster in `G` of a vertex that it represents. -/
private noncomputable def shapeLabel (G : Network (T ⊕ A) E) (p : E → ℝ) (ω : E → Bool) :
    T ⊕ Finset (randomEdges p) → Set (T ⊕ A) :=
  Sum.elim (fun t => {v | G.conn ω (.inl t) v}) fun S =>
    {v | ∃ u, G.shapeVertex p u = .inr S ∧
      (∃ e ∈ randomEdges p, ω e = true ∧ u ∈ G.members e) ∧ G.conn ω u v}

omit [DecidableEq E] [DecidableEq T] in
/-- The label of the vertex of a member of an open random hyperedge is its cluster. -/
private theorem shapeLabel_shapeVertex {ω : E → Bool} (h1 : ∀ e, p e = 1 → ω e = true) {u : T ⊕ A}
    {e : E} (hR : e ∈ randomEdges p) (he : ω e = true) (hu : u ∈ G.members e) :
    shapeLabel G p ω (G.shapeVertex p u) = {v | G.conn ω u v} := by
  set C := G.conn ω
  have hσ := sureConn_le_conn (G := G) h1
  rcases hφu : G.shapeVertex p u with t | S
  · have htu : C (.inl t) u := hσ (sureConn_of_shapeVertex_eq_inl hφu)
    ext v
    exact ⟨fun hv => C.trans' (C.symm' htu) hv, fun hv => C.trans' htu hv⟩
  · ext v
    refine ⟨fun ⟨u', hu', ⟨e', hR', he', hu''⟩, hv⟩ => ?_, fun hv => ⟨u, hφu, ⟨e, hR, he, hu⟩, hv⟩⟩
    have hS : G.sureTrace p u' = G.sureTrace p u :=
      (sureTrace_eq_of_shapeVertex_eq_inr hu').trans (sureTrace_eq_of_shapeVertex_eq_inr hφu).symm
    have hmem : (⟨e', hR'⟩ : randomEdges p) ∈ G.sureTrace p u := by
      rw [← hS]
      exact mem_sureTrace.2 ⟨u', hu'', Setoid.refl' _ _⟩
    obtain ⟨w, hw, huw⟩ := mem_sureTrace.1 hmem
    exact C.trans' (hσ huw) (C.trans' (.rel _ _ ⟨e', he', hw, hu''⟩) hv)

/-- The clusters of the shape have constant labels. -/
private theorem conn_shape_le_ker {ω : E → Bool} (h1 : ∀ e, p e = 1 → ω e = true) :
    (G.shape p).conn (Sum.elim ω fun _ => true) ≤ Setoid.ker (shapeLabel G p ω) := by
  classical
  set C := G.conn ω
  refine Setoid.eqvGen_le fun a b ⟨e', he', ha, hb⟩ => ?_
  rw [Setoid.ker_def]
  rcases e' with e | t
  · rw [shape_members_inl] at ha hb
    split_ifs at ha hb with hR
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hb
      rw [shapeLabel_shapeVertex h1 hR he' hu, shapeLabel_shapeVertex h1 hR he' hu']
      have huu' : C u u' := .rel _ _ ⟨e, he', hu, hu'⟩
      ext v
      exact ⟨fun hv => C.trans' (C.symm' huu') hv, fun hv => C.trans' huu' hv⟩
    · simp at ha
  · rw [shape_members_inr, Finset.mem_insert, Finset.mem_singleton] at ha hb
    obtain ⟨t₀, ht₀⟩ := exists_shapeVertex_inl_eq (G := G) (p := p) t
    have hL : shapeLabel G p ω (G.shapeVertex p (.inl t)) = shapeLabel G p ω (.inl t) := by
      rw [ht₀]
      have h : C (.inl t₀) (.inl t) := sureConn_le_conn h1 (sureConn_of_shapeVertex_eq_inl ht₀)
      ext v
      exact ⟨fun hv => C.trans' (C.symm' h) hv, fun hv => C.trans' h hv⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [rfl, hL.symm, hL, rfl]

/-- **The shape has the same terminal partition** in every configuration that closes the
hyperedges of probability `0` and opens those of probability `1`. -/
theorem termPartition_shape {ω : E → Bool} (h0 : ∀ e, p e = 0 → ω e = false)
    (h1 : ∀ e, p e = 1 → ω e = true) :
    (G.shape p).termPartition Sum.inl (Sum.elim ω fun _ => true) = G.termPartition Sum.inl ω := by
  set C' := (G.shape p).conn (Sum.elim ω fun _ => true)
  refine le_antisymm (fun x y h => ?_) (fun x y h => ?_)
  · have hxy : shapeLabel G p ω (.inl x) = shapeLabel G p ω (.inl y) := conn_shape_le_ker h1 h
    have hy : (Sum.inl y : T ⊕ A) ∈ shapeLabel G p ω (.inl y) := (G.conn ω).refl' (Sum.inl y)
    rw [← hxy] at hy
    exact hy
  · have hbond (z : T) : C' (.inl z) (G.shapeVertex p (.inl z)) :=
      .rel _ _ ⟨.inr z, rfl, by simp, by simp⟩
    exact C'.trans' (hbond x) (C'.trans' (conn_le_comap_shapeVertex h0 h) (C'.symm' (hbond y)))

/-- **The shape has the same law**, when its sure bonds are open with probability one. -/
theorem termLaw_shape [Fintype T] :
    (G.shape p).termLaw Sum.inl (Sum.elim p fun _ => 1) = G.termLaw Sum.inl p := by
  funext π
  rw [termLaw_apply, bernProb_sumElim_one, termLaw_apply]
  refine bernProb_congr_of_pinned fun ω h0 h1 => ?_
  simp only [Set.mem_ofPred_eq, termPartition_shape h0 h1]

/-- A moved hyperedge has at most as many members as the hyperedge. -/
theorem card_shape_members_inl_le (e : E) :
    ((G.shape p).members (.inl e)).card ≤ (G.members e).card := by
  rw [shape_members_inl]
  split_ifs
  exacts [Finset.card_image_le, by simp]

/-- A sure bond of the shape has at most two members. -/
theorem card_shape_members_inr_le (t : T) : ((G.shape p).members (.inr t)).card ≤ 2 := by
  rw [shape_members_inr]
  exact Finset.card_le_two

/-- The deterministic hyperedges of the shape have no members. -/
theorem shape_members_inl_of_notMem {e : E} (he : e ∉ randomEdges p) :
    (G.shape p).members (.inl e) = ∅ := by
  rw [shape_members_inl, ite_eq_right he]

/-- In the shape of a network the sure bond of some terminal is a loop, so at most `|T| - 1` of the
sure bonds have two ends. -/
theorem card_shapeVertex_inl_ne_le [Fintype T] :
    ({t | G.shapeVertex p (.inl t) ≠ .inl t} : Finset T).card ≤ Fintype.card T - 1 := by
  rcases isEmpty_or_nonempty T with h | ⟨⟨t⟩⟩
  · simp
  obtain ⟨t₁, ht₁⟩ := exists_shapeVertex_inl_eq (G := G) (p := p) t
  have h₁ : G.shapeVertex p (.inl t₁) = .inl t₁ :=
    (shapeVertex_eq_of_sureConn (sureConn_of_shapeVertex_eq_inl ht₁)).trans ht₁
  rw [← card_univ, ← card_erase_of_mem (mem_univ t₁)]
  refine card_le_card fun s hs => mem_erase.2 ⟨?_, mem_univ s⟩
  rintro rfl
  exact (mem_filter.1 hs).2 h₁

end Network

end Percolation
