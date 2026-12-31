/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Planar.Duality

/-!
# Planar duality for rectangles

Outline: `GUIDE.md` §12.15a.

If a rectangle has no open crossing from left to right, the closed bonds that do not lie on its left
or right side separate the two sides. By `SimpleGraph.exists_edge_chain_of_forall_walk` they contain
a chain from the lower to the upper side in which consecutive bonds lie on a common unit cell. The
dual bonds of two bonds of a cell meet in the centre of the cell, so the chain gives an open dual
crossing.

* `Lattice.dualConfig_mem_planeVertCross_iff`: exactly one of an open crossing from left to right
  and an open dual crossing from below to above exists.
* `Lattice.rectCrossProb_add_symm`: `H_p(W + 1, l) + H_{1 - p}(l + 1, W) = 1`;
  `Lattice.one_le_rectCrossProb_add_symm`: the consequence for squares.
-/

@[expose] public section

open BernoulliCube MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {x₀ y₀ : ℤ} {W l : ℕ} {ω : Bond 2 → Bool}

/-- The edges of the closed bonds in a rectangle, without the bonds of its left and right side. -/
def rectClosedEdges (x₀ y₀ : ℤ) (W l : ℕ) (ω : Bond 2 → Bool) : Set (Sym2 (Site 2)) :=
  {e | ∃ b, bondEdge b = e ∧ ω b = false ∧
    bondEdge (dualBond b) ∈ (planeRectGraph x₀ (y₀ - 1) W (l + 1)).edgeSet}

/-- The ends of an edge of the rectangle graph are sites of the rectangle. -/
private theorem mem_planeRect_of_mem_edgeSet {e : Sym2 (Site 2)}
    (he : e ∈ (planeRectGraph x₀ y₀ W l).edgeSet) {x : Site 2} (hx : x ∈ e) :
    x ∈ planeRect x₀ y₀ W l := by
  induction e using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet, planeRectGraph_adj] at he
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [he.2.1, he.2.2]

/-- A walk in the rectangle graph that starts in the rectangle stays in the rectangle. -/
private theorem support_subset_planeRect {u v : Site 2}
    (w : (planeRectGraph x₀ y₀ W l).Walk u v) :
    u ∈ planeRect x₀ y₀ W l → ∀ z ∈ w.support, z ∈ planeRect x₀ y₀ W l := by
  induction w with
  | nil =>
    intro hu z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
    exact hu
  | cons h p ih =>
    intro hu z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (planeRectGraph_adj.1 h).2.2 z hz

/-- A bond in the rectangle that is not on its left or right side has its dual edge in the dual
rectangle. -/
private theorem bondEdge_dualBond_mem_of_side {c : Bond 2}
    (h : bondEdge c ∈ (planeRectGraph x₀ y₀ (W + 1) l).edgeSet)
    (hl : x₀ < c.1 0 ∨ x₀ < (c.1 + step c.2) 0)
    (hr : c.1 0 < x₀ + (W + 1 : ℕ) ∨ (c.1 + step c.2) 0 < x₀ + (W + 1 : ℕ)) :
    bondEdge (dualBond c) ∈ (planeRectGraph x₀ (y₀ - 1) W (l + 1)).edgeSet := by
  obtain ⟨v, i⟩ := c
  have hadj : (planeRectGraph x₀ y₀ (W + 1) l).Adj v (v + step i) :=
    (SimpleGraph.mem_edgeSet _).1 h
  obtain ⟨-, hv, hv'⟩ := planeRectGraph_adj.1 hadj
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [bondEdge_dualBond_zero, SimpleGraph.mem_edgeSet, planeRectGraph_adj]
    simp [mem_planeRect, step_apply] at hv hv'
    refine ⟨graph_adj.2 ⟨1, Or.inl (by simp)⟩, ?_, ?_⟩ <;>
      simp [mem_planeRect, step_apply] <;> omega
  · rw [bondEdge_dualBond_one, SimpleGraph.mem_edgeSet, planeRectGraph_adj]
    simp [mem_planeRect, step_apply] at hv hv' hl hr
    refine ⟨graph_adj.2 ⟨0, Or.inl (by simp)⟩, ?_, ?_⟩ <;>
      simp [mem_planeRect, step_apply] <;> omega

/-- Without an open horizontal crossing every walk between the lower corners of a rectangle uses the
edge of a closed bond that does not lie on the left or right side. -/
theorem exists_mem_rectClosedEdges (h : ω ∉ planeHorizCross x₀ y₀ (W + 1) l)
    (w : (planeRectGraph x₀ y₀ (W + 1) l).Walk ![x₀, y₀] ![x₀ + (W + 1 : ℕ), y₀]) :
    ∃ e ∈ w.edges, e ∈ rectClosedEdges x₀ y₀ W l ω := by
  by_contra hnone
  push Not at hnone
  have hf : ∀ u v : Site 2, (planeRectGraph x₀ y₀ (W + 1) l).Adj u v → v 0 ≤ u 0 + 1 := by
    intro u v huv
    rcases graph_two_adj_iff.1 (planeRectGraph_adj.1 huv).1 with
      ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have hstart : (![x₀, y₀] : Site 2) ∈ planeRect x₀ y₀ (W + 1) l := by
    simp only [mem_planeRect, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  obtain ⟨u, v, w', hu, hv, hsupp, hedges, hstrict⟩ :=
    w.exists_subwalk_between (f := fun z : Site 2 => z 0) (a := x₀) (b := x₀ + (W + 1 : ℕ))
      hf (by omega) (by simp) (by simp)
  have hu' : u 0 = x₀ := hu
  have hv' : v 0 = x₀ + (W + 1 : ℕ) := hv
  have hopen : ∀ c, bondEdge c ∈ w'.edges → ω c = true := by
    intro c hc
    by_contra hωc
    obtain ⟨hl, hr⟩ := hstrict c.1 (c.1 + step c.2) hc
    have hd := bondEdge_dualBond_mem_of_side (w'.edges_subset_edgeSet hc) hl hr
    exact hnone (bondEdge c) (hedges _ hc) ⟨c, rfl, by simpa using hωc, hd⟩
  have hle : planeRectGraph x₀ y₀ (W + 1) l ≤ graph 2 := fun _ _ h => (planeRectGraph_adj.1 h).1
  exact h (mem_planeHorizCross_iff.2 ⟨u, v, w'.mapLe hle, hu', hv',
    fun z hz => support_subset_planeRect w hstart z
      (hsupp z (by rwa [SimpleGraph.Walk.support_mapLe_eq_support] at hz)).1,
    fun c hc => hopen c (by rwa [SimpleGraph.Walk.edges_mapLe_eq_edges] at hc)⟩)

/-- The ends of the dual of a closed bond are sites of the dual rectangle. -/
private theorem mem_planeRect_dual_of_closed {b : Bond 2}
    (h : bondEdge b ∈ rectClosedEdges x₀ y₀ W l ω) {x : Site 2}
    (hx : x ∈ bondEdge (dualBond b)) : x ∈ planeRect x₀ (y₀ - 1) W (l + 1) := by
  obtain ⟨b', hb', -, hd⟩ := h
  rw [bondEdge_injective hb'] at hd
  exact mem_planeRect_of_mem_edgeSet hd hx

/-- The two ends of the dual of a closed bond are joined in the dual rectangle. -/
private theorem conn_dualBond_of_closed {b : Bond 2}
    (h : bondEdge b ∈ rectClosedEdges x₀ y₀ W l ω) {s t : Site 2}
    (hs : s ∈ bondEdge (dualBond b)) (ht : t ∈ bondEdge (dualBond b)) :
    (network 2).conn ((network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω))
      s t := by
  obtain ⟨b', hb', hωb', -⟩ := id h
  have hopen : (network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω)
      (dualBond b) = true := by
    rw [Network.inside_eq_true]
    exact ⟨by rw [dualConfig_dualBond, ← bondEdge_injective hb', hωb']; rfl, fun x hx =>
      mem_planeRect_dual_of_closed h (mem_bondEdge.2 (Finset.mem_coe.1 hx))⟩
  exact Network.conn_of_mem_members hopen (mem_bondEdge.1 hs) (mem_bondEdge.1 ht)

/-- A bond of a unit cell has the centre of the cell as an end of its dual edge. -/
private theorem mem_dualBond_of_mem_rectCell {b : Bond 2}
    {z : {z : Site 2 // z ∈ planeRect x₀ y₀ (W + 1) l ∧
      z + step 0 + step 1 ∈ planeRect x₀ y₀ (W + 1) l}}
    (hb : bondEdge b ∈ (rectCell z).edges) : z.val ∈ bondEdge (dualBond b) := by
  rw [edges_rectCell] at hb
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with h | h | h | h
  · rw [show b = (z.val, 0) from bondEdge_injective (show bondEdge b = bondEdge (z.val, 0) from h),
      bondEdge_dualBond_zero]
    exact Sym2.mem_mk_right _ _
  · rw [show b = (z.val + step 0, 1) from
        bondEdge_injective (show bondEdge b = bondEdge (z.val + step 0, 1) from h),
      bondEdge_dualBond_one, add_sub_cancel_right]
    exact Sym2.mem_mk_left _ _
  · have e3 : bondEdge (z.val + step 1, 0) = s(z.val + step 1, z.val + step 0 + step 1) := by
      simp only [bondEdge_def]
      rw [add_right_comm z.val (step 1) (step 0)]
    rw [show b = (z.val + step 1, 0) from bondEdge_injective (h.trans e3.symm),
      bondEdge_dualBond_zero, add_sub_cancel_right]
    exact Sym2.mem_mk_left _ _
  · rw [show b = (z.val, 1) from bondEdge_injective (show bondEdge b = bondEdge (z.val, 1) from h),
      bondEdge_dualBond_one]
    exact Sym2.mem_mk_right _ _

/-- The duals of two closed bonds of a unit cell are joined in the dual configuration, through the
centre of the cell. -/
theorem conn_dualConfig_of_mem_rectCell {b b' : Bond 2}
    {z : {z : Site 2 // z ∈ planeRect x₀ y₀ (W + 1) l ∧
      z + step 0 + step 1 ∈ planeRect x₀ y₀ (W + 1) l}}
    (hb : bondEdge b ∈ (rectCell z).edges) (hb' : bondEdge b' ∈ (rectCell z).edges)
    (h : bondEdge b ∈ rectClosedEdges x₀ y₀ W l ω)
    (h' : bondEdge b' ∈ rectClosedEdges x₀ y₀ W l ω) {s t : Site 2}
    (hs : s ∈ bondEdge (dualBond b)) (ht : t ∈ bondEdge (dualBond b')) :
    (network 2).conn ((network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω))
      s t :=
  ((network 2).conn _).trans' (conn_dualBond_of_closed h hs (mem_dualBond_of_mem_rectCell hb))
    (conn_dualBond_of_closed h' (mem_dualBond_of_mem_rectCell hb') ht)

/-- The lower end `v - e₁` of the dual of a horizontal bond at `v`. -/
private theorem lower_dual_end (b : Bond 2) (hb : b.2 = 0) :
    b.1 - step 1 ∈ bondEdge (dualBond b) := by
  obtain ⟨v, i⟩ := b
  obtain rfl : i = 0 := hb
  rw [bondEdge_dualBond_zero]
  exact Sym2.mem_mk_left _ _

/-- The upper end `v` of the dual of a horizontal bond at `v`. -/
private theorem upper_dual_end (b : Bond 2) (hb : b.2 = 0) : b.1 ∈ bondEdge (dualBond b) := by
  obtain ⟨v, i⟩ := b
  obtain rfl : i = 0 := hb
  rw [bondEdge_dualBond_zero]
  exact Sym2.mem_mk_right _ _

/-- An edge whose ends all have height `t` is the edge of a horizontal bond at height `t`. -/
private theorem bond_eq_zero_of_height {b : Bond 2} {t : ℤ}
    (hx : ∀ x ∈ bondEdge b, x 1 = t) : b.2 = 0 ∧ b.1 1 = t := by
  obtain ⟨v, i⟩ := b
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · exact ⟨rfl, hx v (Sym2.mem_mk_left _ _)⟩
  · have h1 := hx v (Sym2.mem_mk_left _ _)
    have h2 := hx (v + step 1) (Sym2.mem_mk_right _ _)
    simp at h2
    exfalso
    omega

/-- A closed bond cannot lie along the left side `x = x₀` or the right side of the rectangle. -/
private theorem false_of_closed_side {b : Bond 2}
    (hb : bondEdge b ∈ rectClosedEdges x₀ y₀ W l ω) {c : ℤ}
    (hx : ∀ x ∈ bondEdge b, x 0 = c) (hc : c ≤ x₀ ∨ x₀ + W < c) : False := by
  obtain ⟨v, i⟩ := b
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · have h1 := hx v (Sym2.mem_mk_left _ _)
    have h2 := hx (v + step 0) (Sym2.mem_mk_right _ _)
    simp at h2
    omega
  · have h1 := hx v (Sym2.mem_mk_left _ _)
    have h2 := mem_planeRect_dual_of_closed hb (x := v - step 0)
      (by rw [bondEdge_dualBond_one]; exact Sym2.mem_mk_left _ _)
    have h3 := mem_planeRect_dual_of_closed hb (x := v)
      (by rw [bondEdge_dualBond_one]; exact Sym2.mem_mk_right _ _)
    rw [mem_planeRect] at h2 h3
    simp at h2 h3
    omega

/-- Along a chain of closed edges, each consecutive pair lying in a unit cell, the duals of the
bonds are joined to the start of the chain. -/
private theorem conn_dualBond_of_chain {a : Site 2} {e₁ e₂ : Sym2 (Site 2)}
    (hchain : Relation.ReflTransGen (fun e e' => e ∈ rectClosedEdges x₀ y₀ W l ω ∧
      e' ∈ rectClosedEdges x₀ y₀ W l ω ∧ ∃ z : {z : Site 2 // z ∈ planeRect x₀ y₀ (W + 1) l ∧
        z + step 0 + step 1 ∈ planeRect x₀ y₀ (W + 1) l}, e ∈ (rectCell z).edges ∧
        e' ∈ (rectCell z).edges) e₁ e₂)
    (hbase : ∀ b, bondEdge b = e₁ → ∀ s ∈ bondEdge (dualBond b),
      (network 2).conn ((network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω))
        s a) :
    ∀ b, bondEdge b = e₂ → ∀ s ∈ bondEdge (dualBond b),
      (network 2).conn ((network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω))
        s a := by
  induction hchain with
  | refl => exact hbase
  | tail _ hbc ih =>
    intro b hb s hs
    obtain ⟨hS', hS, z, hz', hz⟩ := hbc
    obtain ⟨b', hb', -⟩ := id hS'
    have hm : (dualBond b').1 ∈ bondEdge (dualBond b') := by
      rw [bondEdge_def]
      exact Sym2.mem_mk_left _ _
    have hcell := conn_dualConfig_of_mem_rectCell (b := b') (b' := b) (z := z)
      (by rw [hb']; exact hz') (by rw [hb]; exact hz)
      (by rw [hb']; exact hS') (by rw [hb]; exact hS) hm hs
    exact ((network 2).conn _).trans' (((network 2).conn _).symm' hcell) (ih b' hb' _ hm)

/-- **Duality**: there is an open dual vertical crossing when there is no open horizontal
crossing. -/
theorem dualConfig_mem_planeVertCross (h : ω ∉ planeHorizCross x₀ y₀ (W + 1) l) :
    dualConfig ω ∈ planeVertCross x₀ (y₀ - 1) W (l + 1) := by
  obtain ⟨γ₁, hγ₁⟩ := exists_walk_rect_row (x₀ := x₀) (y₀ := y₀) (W := W + 1) (l := l)
    (t := y₀) ⟨le_rfl, by omega⟩
  obtain ⟨γL, hγL⟩ := exists_walk_rect_column (x₀ := x₀) (y₀ := y₀) (W := W + 1) (l := l)
    (s := x₀) ⟨le_rfl, by omega⟩
  obtain ⟨γU, hγU⟩ := exists_walk_rect_row (x₀ := x₀) (y₀ := y₀) (W := W + 1) (l := l)
    (t := y₀ + l) ⟨by omega, le_rfl⟩
  obtain ⟨γR, hγR⟩ := exists_walk_rect_column (x₀ := x₀) (y₀ := y₀) (W := W + 1) (l := l)
    (s := x₀ + (W + 1 : ℕ)) ⟨by omega, le_rfl⟩
  obtain ⟨e₁, he₁, e₂, he₂, he₁S, hchain⟩ := exists_edge_chain_of_forall_walk
    (rectCell (x₀ := x₀) (y₀ := y₀) (W := W + 1) (l := l)) (γ₁ := γ₁)
    (γ₂ := γL.append (γU.append γR.reverse))
    (fun f hf => sum_map_edges_rect_eq γ₁ (γL.append (γU.append γR.reverse)) hf)
    (exists_mem_rectClosedEdges h)
  have he₂S : e₂ ∈ rectClosedEdges x₀ y₀ W l ω := by
    induction hchain with
    | refl => exact he₁S
    | tail _ hbc _ => exact hbc.2.1
  obtain ⟨b₁, rfl, hb₁ω, hd₁⟩ := he₁S
  obtain ⟨b₂, rfl, hb₂ω, hd₂⟩ := he₂S
  have hcl₁ : bondEdge b₁ ∈ rectClosedEdges x₀ y₀ W l ω := ⟨b₁, rfl, hb₁ω, hd₁⟩
  have hcl₂ : bondEdge b₂ ∈ rectClosedEdges x₀ y₀ W l ω := ⟨b₂, rfl, hb₂ω, hd₂⟩
  obtain ⟨hb₁0, hb₁1⟩ := bond_eq_zero_of_height fun x hx =>
    hγ₁ x (Walk.mem_support_iff_exists_mem_edges.2 (.inr ⟨_, he₁, hx⟩))
  have hb₂ : b₂.2 = 0 ∧ b₂.1 1 = y₀ + l := by
    simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he₂
    rcases he₂ with hL | hU | hR
    · exact (false_of_closed_side hcl₂ (c := x₀) (fun x hx =>
        hγL x (Walk.mem_support_iff_exists_mem_edges.2 (.inr ⟨_, hL, hx⟩)))
        (Or.inl le_rfl)).elim
    · exact bond_eq_zero_of_height fun x hx =>
        hγU x (Walk.mem_support_iff_exists_mem_edges.2 (.inr ⟨_, hU, hx⟩))
    · exact (false_of_closed_side hcl₂ (c := x₀ + (W + 1 : ℕ)) (fun x hx =>
        hγR x (Walk.mem_support_iff_exists_mem_edges.2 (.inr ⟨_, hR, hx⟩)))
        (Or.inr (by omega))).elim
  have hbase : ∀ b, bondEdge b = bondEdge b₁ → ∀ s ∈ bondEdge (dualBond b),
      (network 2).conn ((network 2).inside (planeRect x₀ (y₀ - 1) W (l + 1)) (dualConfig ω))
        s (b₁.1 - step 1) := by
    intro b hb s hs
    rw [bondEdge_injective hb] at hs
    exact conn_dualBond_of_closed hcl₁ hs (lower_dual_end b₁ hb₁0)
  have hconn := conn_dualBond_of_chain hchain hbase b₂ rfl
  have ha0 : b₁.1 - step 1 ∈ planeRect x₀ (y₀ - 1) W (l + 1) :=
    mem_planeRect_dual_of_closed hcl₁ (lower_dual_end b₁ hb₁0)
  have hc := hconn b₂.1 (upper_dual_end b₂ hb₂.1)
  obtain ⟨w, hwS, hwo⟩ := exists_isOpenWalk_of_conn_inside ha0
    (((network 2).conn _).symm' hc)
  refine mem_planeVertCross_iff.2 ⟨b₁.1 - step 1, b₂.1, w, ?_, ?_, hwS, hwo⟩
  · simp [hb₁1]
  · rw [hb₂.2]
    omega

/-- **Planar duality for rectangles**: exactly one of an open horizontal crossing and an open dual
vertical crossing exists. -/
theorem dualConfig_mem_planeVertCross_iff :
    dualConfig ω ∈ planeVertCross x₀ (y₀ - 1) W (l + 1) ↔ ω ∉ planeHorizCross x₀ y₀ (W + 1) l :=
  ⟨notMem_planeHorizCross_of_dualConfig, dualConfig_mem_planeVertCross⟩

/-- **Duality of the crossing probabilities**: `H_p(W + 1, l) + H_{1 - p}(l + 1, W) = 1`. -/
theorem rectCrossProb_add_symm (p : unitInterval) (W l : ℕ) :
    rectCrossProb p (W + 1) l + rectCrossProb (unitInterval.symm p) (l + 1) W = 1 := by
  have hset : dualConfig ⁻¹' planeVertCross 0 (0 - 1) W (l + 1) =
      (planeHorizCross 0 0 (W + 1) l)ᶜ :=
    Set.ext fun ω => by
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      exact dualConfig_mem_planeVertCross_iff
  have hm : MeasurableSet (planeVertCross 0 (0 - 1) W (l + 1)) := measurableSet_crossEvent _ _ _
  have hm' : MeasurableSet (planeHorizCross 0 0 (W + 1) l) := measurableSet_crossEvent _ _ _
  have hpre := (measurePreserving_dualConfig p).measureReal_preimage hm.nullMeasurableSet
  rw [hset, probReal_compl_eq_one_sub hm'] at hpre
  have h1 := measureReal_planeVertCross (unitInterval.symm p) 0 (0 - 1) W (l + 1)
  have h2 : rectCrossProb p (W + 1) l = (law 2 p).real (planeHorizCross 0 0 (W + 1) l) := rfl
  linarith

/-- For a square the crossing probabilities at `p` and `1 - p` sum to at least one. -/
theorem one_le_rectCrossProb_add_symm (p : unitInterval) (n : ℕ) :
    1 ≤ rectCrossProb p n n + rectCrossProb (unitInterval.symm p) n n := by
  cases n with
  | zero =>
    have hone : ∀ q : unitInterval, rectCrossProb q 0 0 = 1 := fun q => by
      have hall : planeHorizCross 0 0 0 0 = Set.univ := Set.eq_univ_of_forall fun ω =>
        mem_planeHorizCross_of_walk (w := (Walk.nil : (graph 2).Walk 0 0))
          (fun e he => by simp at he) (by simp) (by simp) (by simp)
      rw [rectCrossProb_def, hall, probReal_univ]
    linarith [hone p, rectCrossProb_nonneg (unitInterval.symm p) 0 0]
  | succ m =>
    have hid := rectCrossProb_add_symm p m (m + 1)
    have hmono := rectCrossProb_le_rectCrossProb (unitInterval.symm p)
      (by omega : m + 1 ≤ m + 1 + 1) (by omega : m ≤ m + 1)
    linarith

end Percolation.Lattice
