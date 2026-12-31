/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Basic
public import Percolation.Lattice.Peierls.Square

/-!
# Rectangles of `ℤ²` and their cycles modulo 2

Outline: `GUIDE.md` §12.15a.

The lattice rectangle `[x₀, x₀ + W] × [y₀, y₀ + l]` and its nearest-neighbour graph. The unit cells
of the rectangle generate its cycles modulo 2. This is deduced from the same fact for the square
`[0, a]²`, `a = max W l` (`Percolation.Lattice.Peierls.Square`): the square is folded onto the
rectangle, and the cells outside the rectangle collapse to segments.

* `Lattice.planeRect`, `Lattice.planeRectGraph`: the rectangle and its graph.
* `Lattice.exists_potential_rect`: an edge function modulo 2 that sums to zero around every unit
  cell is a gradient.
* `Lattice.rectCell`, `Lattice.sum_map_edges_rect_eq`: the unit cells as closed walks; two walks
  with the same ends differ modulo 2 by unit cells.
* `Lattice.exists_walk_rect_row`, `Lattice.exists_walk_rect_column`: segments as walks.
-/

@[expose] public section

open SimpleGraph

namespace Percolation.Lattice

variable {x₀ y₀ : ℤ} {W l : ℕ}

/-! ### Rectangles -/

/-- A site of `ℤ²` is the pair of its coordinates. -/
theorem site_two_eta (v : Site 2) : ![v 0, v 1] = v := by
  ext i
  fin_cases i <;> rfl

/-- Neighbours in `ℤ²` differ by one in exactly one coordinate. -/
theorem graph_two_adj_iff {u v : Site 2} :
    (graph 2).Adj u v ↔
      (v 0 = u 0 + 1 ∧ v 1 = u 1) ∨ (v 0 = u 0 ∧ v 1 = u 1 + 1) ∨
      (u 0 = v 0 + 1 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 = v 1 + 1) := by
  rw [graph_adj]
  constructor
  · rintro ⟨i, rfl | rfl⟩ <;> fin_cases i <;> simp [step]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨0, .inl ?_⟩; ext i; fin_cases i <;> simp [step, h0, h1]
    · refine ⟨1, .inl ?_⟩; ext i; fin_cases i <;> simp [step, h0, h1]
    · refine ⟨0, .inr ?_⟩; ext i; fin_cases i <;> simp [step, h0, h1]
    · refine ⟨1, .inr ?_⟩; ext i; fin_cases i <;> simp [step, h0, h1]

/-- The closed lattice rectangle `[x₀, x₀ + W] × [y₀, y₀ + l]` of `ℤ²`. -/
def planeRect (x₀ y₀ : ℤ) (W l : ℕ) : Set (Site 2) :=
  {v | (x₀ ≤ v 0 ∧ v 0 ≤ x₀ + W) ∧ y₀ ≤ v 1 ∧ v 1 ≤ y₀ + l}

/-- The sites of a rectangle in coordinates. -/
theorem mem_planeRect {v : Site 2} : v ∈ planeRect x₀ y₀ W l ↔
    (x₀ ≤ v 0 ∧ v 0 ≤ x₀ + W) ∧ y₀ ≤ v 1 ∧ v 1 ≤ y₀ + l :=
  Iff.rfl

/-- A rectangle has finitely many sites. -/
theorem finite_planeRect (x₀ y₀ : ℤ) (W l : ℕ) : (planeRect x₀ y₀ W l).Finite := by
  refine (Set.finite_Icc (![x₀, y₀] : Site 2) ![x₀ + W, y₀ + l]).subset fun v hv => ?_
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := mem_planeRect.1 hv
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

/-! ### Potentials on a rectangle -/

/-- The nearest-neighbour graph of a rectangle; the other sites are isolated. -/
def planeRectGraph (x₀ y₀ : ℤ) (W l : ℕ) : SimpleGraph (Site 2) where
  Adj u v := (graph 2).Adj u v ∧ u ∈ planeRect x₀ y₀ W l ∧ v ∈ planeRect x₀ y₀ W l
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Neighbours in the graph of a rectangle are neighbours of the lattice in the rectangle. -/
theorem planeRectGraph_adj {u v : Site 2} : (planeRectGraph x₀ y₀ W l).Adj u v ↔
    (graph 2).Adj u v ∧ u ∈ planeRect x₀ y₀ W l ∧ v ∈ planeRect x₀ y₀ W l :=
  Iff.rfl

/-- The offsets of a site of the rectangle from its lower left corner. -/
private def rectCoord (x₀ y₀ : ℤ) (v : Site 2) : ℕ × ℕ :=
  ((v 0 - x₀).toNat, (v 1 - y₀).toNat)

/-- The clamped embedding of the square `[0, max W l]²` of `ℕ²` into the rectangle. -/
private def rectEmbed (x₀ y₀ : ℤ) (W l : ℕ) (p : ℕ × ℕ) : Site 2 :=
  ![x₀ + ((min p.1 W : ℕ) : ℤ), y₀ + ((min p.2 l : ℕ) : ℤ)]

open Classical in
/-- The edge function of the rectangle, zero on the diagonal edges. -/
private noncomputable def rectEdge (f : Sym2 (Site 2) → ZMod 2) (e : Sym2 (Site 2)) : ZMod 2 :=
  if e.IsDiag then 0 else f e

/-- A diagonal edge has value zero. -/
private theorem rectEdge_self (f : Sym2 (Site 2) → ZMod 2) (P : Site 2) :
    rectEdge f s(P, P) = 0 := by
  simp [rectEdge]

/-- The edge function is symmetric. -/
private theorem rectEdge_comm (f : Sym2 (Site 2) → ZMod 2) (P Q : Site 2) :
    rectEdge f s(P, Q) = rectEdge f s(Q, P) := by
  rw [Sym2.eq_swap]

/-- Off the diagonal the edge function is the edge function itself. -/
private theorem rectEdge_of_ne (f : Sym2 (Site 2) → ZMod 2) {P Q : Site 2} (h : P ≠ Q) :
    rectEdge f s(P, Q) = f s(P, Q) := by
  simp [rectEdge, Sym2.mk_isDiag_iff, h]

/-- Four edges around a cycle of sites, two of whose consecutive pairs coincide, sum to zero. -/
private theorem rectEdge_cycle (f : Sym2 (Site 2) → ZMod 2) {P Q R S : Site 2}
    (h : (P = Q ∧ R = S) ∨ (Q = R ∧ S = P)) :
    rectEdge f s(P, Q) + rectEdge f s(Q, R) + rectEdge f s(R, S) + rectEdge f s(S, P) = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, rectEdge_self, rectEdge_self, rectEdge_comm f R P]
    simp only [zero_add, add_zero]
    exact CharTwo.add_self_eq_zero _
  · rw [← h1, h2, rectEdge_self, rectEdge_self, rectEdge_comm f Q P]
    simp only [add_zero]
    exact CharTwo.add_self_eq_zero _

/-- A site differs from its translate by a nonzero coordinate step. -/
private theorem rect_ne_add_step (z : Site 2) (i : Fin 2) : z ≠ z + step i := by
  intro h
  exact step_ne_zero i (by simpa using h.symm)

/-- The four edges of a unit cell of the rectangle, with the diagonal edges removed, sum to zero
when the original edge values do. -/
private theorem rectEdge_cell_eq (f : Sym2 (Site 2) → ZMod 2) (z : Site 2)
    (h : f s(z, z + step 0) + f s(z + step 0, z + step 0 + step 1) +
      f s(z + step 1, z + step 0 + step 1) + f s(z, z + step 1) = 0) :
    rectEdge f s(z, z + step 0) + rectEdge f s(z + step 0, z + step 0 + step 1) +
      rectEdge f s(z + step 0 + step 1, z + step 1) + rectEdge f s(z + step 1, z) = 0 := by
  have n3 : z + step 1 ≠ z + step 0 + step 1 := by
    rw [add_right_comm z]; exact rect_ne_add_step (z + step 1) 0
  rw [rectEdge_comm f (z + step 0 + step 1), rectEdge_comm f (z + step 1) z,
    rectEdge_of_ne f (rect_ne_add_step z 0), rectEdge_of_ne f (rect_ne_add_step (z + step 0) 1),
    rectEdge_of_ne f n3, rectEdge_of_ne f (rect_ne_add_step z 1)]
  linear_combination h

/-- The clamping of the square does not move the first coordinate beyond the right side. -/
private theorem rectEmbed_fst_of_le {x₀ y₀ : ℤ} {W l s : ℕ} (t : ℕ) (h : W ≤ s) :
    rectEmbed x₀ y₀ W l (s, t) = rectEmbed x₀ y₀ W l (s + 1, t) := by
  simp only [rectEmbed, min_eq_right h, min_eq_right (h.trans (Nat.le_succ s))]

/-- The clamping of the square does not move the second coordinate beyond the top side. -/
private theorem rectEmbed_snd_of_le {x₀ y₀ : ℤ} {W l s t : ℕ} (h : l ≤ t) :
    rectEmbed x₀ y₀ W l (s, t) = rectEmbed x₀ y₀ W l (s, t + 1) := by
  simp only [rectEmbed, min_eq_right h, min_eq_right (h.trans (Nat.le_succ t))]

/-- Moving the square one step right moves the clamped site one step in the first coordinate. -/
private theorem rectEmbed_succ_fst {x₀ y₀ : ℤ} {W l s t : ℕ} (hs : s < W) :
    rectEmbed x₀ y₀ W l (s + 1, t) = rectEmbed x₀ y₀ W l (s, t) + step 0 := by
  have h : min (s + 1) W = min s W + 1 := by omega
  ext i; fin_cases i <;> simp [rectEmbed, step, h, add_assoc]

/-- Moving the square one step up moves the clamped site one step in the second coordinate. -/
private theorem rectEmbed_succ_snd {x₀ y₀ : ℤ} {W l s t : ℕ} (ht : t < l) :
    rectEmbed x₀ y₀ W l (s, t + 1) = rectEmbed x₀ y₀ W l (s, t) + step 1 := by
  have h : min (t + 1) l = min t l + 1 := by omega
  ext i; fin_cases i <;> simp [rectEmbed, step, h, add_assoc]

/-- The diagonal step of the square is the sum of the two coordinate steps. -/
private theorem rectEmbed_succ_succ {x₀ y₀ : ℤ} {W l s t : ℕ} (hs : s < W) (ht : t < l) :
    rectEmbed x₀ y₀ W l (s + 1, t + 1) = rectEmbed x₀ y₀ W l (s, t) + step 0 + step 1 := by
  rw [rectEmbed_succ_snd ht, rectEmbed_succ_fst hs]

/-- The clamped embedding of a site of the square lies in the rectangle. -/
private theorem rectEmbed_mem {x₀ y₀ : ℤ} {W l s t : ℕ} (hs : s ≤ W) (ht : t ≤ l) :
    rectEmbed x₀ y₀ W l (s, t) ∈ planeRect x₀ y₀ W l := by
  simp only [mem_planeRect, rectEmbed, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- The clamped embedding gives back the site of the rectangle. -/
private theorem rectEmbed_rectCoord {x₀ y₀ : ℤ} {W l : ℕ} {u : Site 2}
    (hu : u ∈ planeRect x₀ y₀ W l) : rectEmbed x₀ y₀ W l (rectCoord x₀ y₀ u) = u := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := mem_planeRect.1 hu
  have e0 : min (u 0 - x₀).toNat W = (u 0 - x₀).toNat := min_eq_left (by omega)
  have e1 : min (u 1 - y₀).toNat l = (u 1 - y₀).toNat := min_eq_left (by omega)
  ext i
  fin_cases i <;> simp [rectEmbed, rectCoord, e0, e1] <;> omega

/-- Every unit cell of the square, pushed to the rectangle, has zero sum of edge values. -/
private theorem sum_cell_rectEdge_eq_zero {x₀ y₀ : ℤ} {W l : ℕ} {f : Sym2 (Site 2) → ZMod 2}
    (hf : ∀ z ∈ planeRect x₀ y₀ W l, z + step 0 + step 1 ∈ planeRect x₀ y₀ W l →
      f s(z, z + step 0) + f s(z + step 0, z + step 0 + step 1) +
        f s(z + step 1, z + step 0 + step 1) + f s(z, z + step 1) = 0)
    (q : Fin (max W l) × Fin (max W l)) :
    ((cell q).edges.map fun e => rectEdge f (e.map (rectEmbed x₀ y₀ W l))).sum = 0 := by
  obtain ⟨⟨s, -⟩, ⟨t, -⟩⟩ := q
  simp only [cell, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Sym2.map_mk, Nat.succ_eq_add_one]
  by_cases hs : s < W
  · by_cases ht : t < l
    · have hz : rectEmbed x₀ y₀ W l (s, t) ∈ planeRect x₀ y₀ W l :=
        rectEmbed_mem (by omega) (by omega)
      have hz' : rectEmbed x₀ y₀ W l (s, t) + step 0 + step 1 ∈ planeRect x₀ y₀ W l := by
        rw [← rectEmbed_succ_succ hs ht]
        exact rectEmbed_mem (by omega) (by omega)
      rw [rectEmbed_succ_succ hs ht, rectEmbed_succ_fst hs, rectEmbed_succ_snd ht]
      linear_combination rectEdge_cell_eq f _ (hf _ hz hz')
    · have e1 : rectEmbed x₀ y₀ W l (s, t) = rectEmbed x₀ y₀ W l (s, t + 1) :=
        rectEmbed_snd_of_le (s := s) (not_lt.1 ht)
      have e2 : rectEmbed x₀ y₀ W l (s + 1, t) = rectEmbed x₀ y₀ W l (s + 1, t + 1) :=
        rectEmbed_snd_of_le (s := s + 1) (not_lt.1 ht)
      linear_combination rectEdge_cycle f (Or.inr ⟨e2, e1.symm⟩)
  · linear_combination rectEdge_cycle f (Or.inl
      ⟨rectEmbed_fst_of_le t (not_lt.1 hs), (rectEmbed_fst_of_le (t + 1) (not_lt.1 hs)).symm⟩)

/-- Neighbours of the rectangle, in offsets from its lower left corner, are neighbours of the
square. -/
private theorem squareGraph_adj_rectCoord {x₀ y₀ : ℤ} {W l : ℕ} {u v : Site 2}
    (hu : u ∈ planeRect x₀ y₀ W l) (hv : v ∈ planeRect x₀ y₀ W l)
    (hstep : (v 0 = u 0 + 1 ∧ v 1 = u 1) ∨ (v 0 = u 0 ∧ v 1 = u 1 + 1)) :
    (squareGraph (max W l)).Adj (rectCoord x₀ y₀ u) (rectCoord x₀ y₀ v) := by
  obtain ⟨⟨hu0, hu1⟩, hu2, hu3⟩ := mem_planeRect.1 hu
  obtain ⟨⟨hv0, hv1⟩, hv2, hv3⟩ := mem_planeRect.1 hv
  have hm := le_max_left W l
  have hm' := le_max_right W l
  rcases hstep with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e : rectCoord x₀ y₀ v = ((rectCoord x₀ y₀ u).1 + 1, (rectCoord x₀ y₀ u).2) :=
      Prod.ext (show (v 0 - x₀).toNat = (u 0 - x₀).toNat + 1 by omega)
        (show (v 1 - y₀).toNat = (u 1 - y₀).toNat by omega)
    rw [e]
    exact squareGraph_adj_right (show (u 0 - x₀).toNat < max W l by omega)
      (show (u 1 - y₀).toNat ≤ max W l by omega)
  · have e : rectCoord x₀ y₀ v = ((rectCoord x₀ y₀ u).1, (rectCoord x₀ y₀ u).2 + 1) :=
      Prod.ext (show (v 0 - x₀).toNat = (u 0 - x₀).toNat by omega)
        (show (v 1 - y₀).toNat = (u 1 - y₀).toNat + 1 by omega)
    rw [e]
    exact squareGraph_adj_up (show (u 0 - x₀).toNat ≤ max W l by omega)
      (show (u 1 - y₀).toNat < max W l by omega)

/-- **Potentials on a rectangle.** An edge function modulo 2 that sums to zero around every unit
cell of a rectangle is a gradient on the rectangle. -/
theorem exists_potential_rect {f : Sym2 (Site 2) → ZMod 2}
    (hf : ∀ z ∈ planeRect x₀ y₀ W l, z + step 0 + step 1 ∈ planeRect x₀ y₀ W l →
      f s(z, z + step 0) + f s(z + step 0, z + step 0 + step 1) +
        f s(z + step 1, z + step 0 + step 1) + f s(z, z + step 1) = 0) :
    ∃ g : Site 2 → ZMod 2, ∀ u v, (planeRectGraph x₀ y₀ W l).Adj u v → f s(u, v) = g u + g v := by
  obtain ⟨g, hg⟩ := exists_potential_square (a := max W l) (sum_cell_rectEdge_eq_zero hf)
  have key : ∀ u v : Site 2, u ∈ planeRect x₀ y₀ W l → v ∈ planeRect x₀ y₀ W l →
      ((v 0 = u 0 + 1 ∧ v 1 = u 1) ∨ (v 0 = u 0 ∧ v 1 = u 1 + 1)) →
      f s(u, v) = g (rectCoord x₀ y₀ u) + g (rectCoord x₀ y₀ v) := by
    intro u v hu hv hstep
    have h := hg _ _ (squareGraph_adj_rectCoord hu hv hstep)
    have hne : u ≠ v := by
      rintro rfl
      rcases hstep with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega
    simp only [Sym2.map_mk, rectEmbed_rectCoord hu, rectEmbed_rectCoord hv] at h
    exact (rectEdge_of_ne f hne).symm.trans h
  refine ⟨fun z => g (rectCoord x₀ y₀ z), ?_⟩
  intro u v huv
  obtain ⟨hadj, hu, hv⟩ := planeRectGraph_adj.1 huv
  rcases graph_two_adj_iff.1 hadj with h | h | h | h
  · exact key u v hu hv (Or.inl h)
  · exact key u v hu hv (Or.inr h)
  · rw [Sym2.eq_swap, add_comm]; exact key v u hv hu (Or.inl h)
  · rw [Sym2.eq_swap, add_comm]; exact key v u hv hu (Or.inr h)

/-- Moving a site of the rectangle one step in the first coordinate stays in the rectangle, when the
diagonal translate does. -/
private theorem mem_planeRect_add_step_zero {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) : z + step 0 ∈ planeRect x₀ y₀ W l := by
  simp only [mem_planeRect, Pi.add_apply, step, Pi.single_apply] at hz hz' ⊢
  omega

/-- Moving a site of the rectangle one step in the second coordinate stays in the rectangle, when
the diagonal translate does. -/
private theorem mem_planeRect_add_step_one {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) : z + step 1 ∈ planeRect x₀ y₀ W l := by
  simp only [mem_planeRect, Pi.add_apply, step, Pi.single_apply] at hz hz' ⊢
  omega

/-- The bottom edge of a unit cell of the rectangle. -/
private theorem adj_cell_bottom {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) :
    (planeRectGraph x₀ y₀ W l).Adj z (z + step 0) :=
  planeRectGraph_adj.2 ⟨adj_add_step z 0, hz, mem_planeRect_add_step_zero hz hz'⟩

/-- The right edge of a unit cell of the rectangle. -/
private theorem adj_cell_right {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) :
    (planeRectGraph x₀ y₀ W l).Adj (z + step 0) (z + step 0 + step 1) :=
  planeRectGraph_adj.2 ⟨adj_add_step (z + step 0) 1, mem_planeRect_add_step_zero hz hz', hz'⟩

/-- The top edge of a unit cell of the rectangle. -/
private theorem adj_cell_top {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) :
    (planeRectGraph x₀ y₀ W l).Adj (z + step 0 + step 1) (z + step 1) :=
  planeRectGraph_adj.2 ⟨by rw [add_right_comm z]; exact (adj_add_step (z + step 1) 0).symm, hz',
    mem_planeRect_add_step_one hz hz'⟩

/-- The left edge of a unit cell of the rectangle. -/
private theorem adj_cell_left {z : Site 2} (hz : z ∈ planeRect x₀ y₀ W l)
    (hz' : z + step 0 + step 1 ∈ planeRect x₀ y₀ W l) :
    (planeRectGraph x₀ y₀ W l).Adj (z + step 1) z :=
  planeRectGraph_adj.2 ⟨(adj_add_step z 1).symm, mem_planeRect_add_step_one hz hz', hz⟩

/-- The unit cell of a rectangle with the lower left corner `z`, as a closed walk. -/
def rectCell (z : {z : Site 2 // z ∈ planeRect x₀ y₀ W l ∧
      z + step 0 + step 1 ∈ planeRect x₀ y₀ W l}) :
    (planeRectGraph x₀ y₀ W l).Walk z.val z.val :=
  .cons (v := z.val + step 0) (by exact adj_cell_bottom z.property.1 z.property.2) <|
    .cons (v := z.val + step 0 + step 1) (by exact adj_cell_right z.property.1 z.property.2) <|
    .cons (v := z.val + step 1) (by exact adj_cell_top z.property.1 z.property.2) <|
    .cons (v := z.val) (by exact adj_cell_left z.property.1 z.property.2) .nil

/-- The edges of a unit cell. -/
theorem edges_rectCell (z : {z : Site 2 // z ∈ planeRect x₀ y₀ W l ∧
      z + step 0 + step 1 ∈ planeRect x₀ y₀ W l}) :
    (rectCell z).edges = [s(z.val, z.val + step 0), s(z.val + step 0, z.val + step 0 + step 1),
      s(z.val + step 1, z.val + step 0 + step 1), s(z.val, z.val + step 1)] := by
  simp only [rectCell, Walk.edges_cons, Walk.edges_nil, List.cons.injEq, and_true, true_and]
  exact ⟨Sym2.eq_swap, Sym2.eq_swap⟩

/-- Two walks in a rectangle with the same ends have equal sums of an edge function modulo 2 that
sums to zero around every unit cell. -/
theorem sum_map_edges_rect_eq {u v : Site 2} (w w' : (planeRectGraph x₀ y₀ W l).Walk u v)
    {f : Sym2 (Site 2) → ZMod 2} (hf : ∀ z, ((rectCell (x₀ := x₀) (y₀ := y₀) (W := W) (l := l)
      z).edges.map f).sum = 0) :
    (w.edges.map f).sum = (w'.edges.map f).sum := by
  obtain ⟨g, hg⟩ := exists_potential_rect (x₀ := x₀) (y₀ := y₀) (W := W) (l := l) (f := f)
    fun z hz hz' => by
      have := hf ⟨z, hz, hz'⟩
      rw [edges_rectCell] at this
      simpa [add_assoc] using this
  rw [Walk.sum_map_edges hg, Walk.sum_map_edges hg]

/-- A horizontal segment of a rectangle as a walk. -/
theorem exists_walk_rect_row {t : ℤ} (ht : y₀ ≤ t ∧ t ≤ y₀ + l) :
    ∃ w : (planeRectGraph x₀ y₀ W l).Walk ![x₀, t] ![x₀ + W, t], ∀ z ∈ w.support, z 1 = t := by
  have hmem : ∀ m : ℕ, m ≤ W → ![x₀ + (m : ℤ), t] ∈ planeRect x₀ y₀ W l := by
    intro m hm
    rw [mem_planeRect]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have key : ∀ n : ℕ, n ≤ W → ∃ w : (planeRectGraph x₀ y₀ W l).Walk ![x₀, t] ![x₀ + n, t],
      ∀ z ∈ w.support, z 1 = t := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : (![x₀ + ((0 : ℕ) : ℤ), t] : Site 2) = ![x₀, t] := by simp
      rw [e]
      exact ⟨.nil, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : (planeRectGraph x₀ y₀ W l).Adj ![x₀ + (n : ℤ), t]
          ![x₀ + ((n + 1 : ℕ) : ℤ), t] :=
        planeRectGraph_adj.2 ⟨graph_two_adj_iff.2 (Or.inl ⟨by simp; ring, by simp⟩),
          hmem n (by omega), hmem (n + 1) hn⟩
      refine ⟨w.concat hadj, fun z hz => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw z hz
      · simp
  exact key W le_rfl

/-- A vertical segment of a rectangle as a walk. -/
theorem exists_walk_rect_column {s : ℤ} (hs : x₀ ≤ s ∧ s ≤ x₀ + W) :
    ∃ w : (planeRectGraph x₀ y₀ W l).Walk ![s, y₀] ![s, y₀ + l], ∀ z ∈ w.support, z 0 = s := by
  have hmem : ∀ m : ℕ, m ≤ l → ![s, y₀ + (m : ℤ)] ∈ planeRect x₀ y₀ W l := by
    intro m hm
    rw [mem_planeRect]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have key : ∀ n : ℕ, n ≤ l → ∃ w : (planeRectGraph x₀ y₀ W l).Walk ![s, y₀] ![s, y₀ + n],
      ∀ z ∈ w.support, z 0 = s := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : (![s, y₀ + ((0 : ℕ) : ℤ)] : Site 2) = ![s, y₀] := by simp
      rw [e]
      exact ⟨.nil, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : (planeRectGraph x₀ y₀ W l).Adj ![s, y₀ + (n : ℤ)]
          ![s, y₀ + ((n + 1 : ℕ) : ℤ)] :=
        planeRectGraph_adj.2 ⟨graph_two_adj_iff.2 (Or.inr (Or.inl ⟨by simp, by simp; ring⟩)),
          hmem n (by omega), hmem (n + 1) hn⟩
      refine ⟨w.concat hadj, fun z hz => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hw z hz
      · simp
  exact key l le_rfl

end Percolation.Lattice
