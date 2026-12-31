/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.GluedGraph
public import Percolation.Network.Peaks
public import Percolation.Network.Retraction

/-!
# A vertex-transitive graph in which a neighbour loses

Outline: `GUIDE.md` §12.2. Source: *Monotone Functions of Independent Bits*, the chapter on the
question whether neighbours are closest.

On the lattice no vertex is joined to the origin with a larger probability than a neighbour. That
all vertices look alike is not enough for this. Let a *piece* have two peaks and `n + 1` middle
vertices, every middle vertex joined to both peaks. Let `gluedPeaks n` be the graph of infinitely
many pieces, glued together like a tree, in which every vertex is a peak of one piece and a middle
vertex of another one (`Network/GluedGraph`).

* `gluedPeaks_exists_iso`, `ncard_neighborSet_gluedPeaks`: the graph is vertex-transitive, and every
  vertex has `n + 3` neighbours.
* `connProb_gluedPeaks`: percolation between two vertices of the central piece is percolation in
  this piece alone, since whoever leaves the piece has to come back through the same vertex.
* `eventually_gluedPeaks_neighbour_loses`: **homogeneity is not enough**. For every `β ∈ (0, 1)` and
  every large `n`, for all `p ∈ [β, 1)` every vertex is joined to some vertex at distance `2` with a
  larger probability than to each of its neighbours. The comparison in one piece is
  `Network.bernProb_peaks_sub`.
-/

@[expose] public section

open BernoulliCube

namespace Percolation

/-! ### Percolation in one piece -/

/-- The sides of a piece with two peaks and `n + 1` middle vertices, without one vertex of each
side. -/
def gluedSides (n : ℕ) : Bool → Type
  | false => Unit
  | true => Fin n

instance (n : ℕ) (i : Bool) : Finite (gluedSides n i) := by
  cases i <;> unfold gluedSides <;> infer_instance

/-- **Glued peaks**: the glued graph of pieces with two peaks and `n + 1` middle vertices. Every
vertex is a peak of one piece and a middle vertex of another one. -/
def gluedPeaks (n : ℕ) : SimpleGraph (GluedVertex (gluedSides n)) :=
  gluedGraph (gluedSides n)

section Piece

variable {n : ℕ}

/-- **Vertex-transitivity** of the glued peaks. -/
theorem gluedPeaks_exists_iso (v w : GluedVertex (gluedSides n)) :
    ∃ φ : gluedPeaks n ≃g gluedPeaks n, φ v = w :=
  gluedGraph_exists_iso v w

/-- Every vertex of the glued peaks has `n + 3` neighbours. -/
theorem ncard_neighborSet_gluedPeaks (v : GluedVertex (gluedSides n)) :
    ((gluedPeaks n).neighborSet v).ncard = n + 3 := by
  refine (ncard_neighborSet_gluedGraph v).trans ?_
  change Nat.card Unit + 1 + (Nat.card (Fin n) + 1) = n + 3
  rw [Nat.card_unique, Nat.card_fin]
  omega

/-- The central piece in the glued graph. -/
def pieceVertex (n : ℕ) : Bool ⊕ Option (Fin n) → GluedVertex (gluedSides n)
  | .inl false => ⟨false, none, .root false⟩
  | .inl true => ⟨false, some (), .root false⟩
  | .inr l => ⟨true, l, .root true⟩

/-- The point of the central piece where the branch of a vertex starts. -/
def pieceRetract (n : ℕ) : GluedVertex (gluedSides n) → Bool ⊕ Option (Fin n)
  | ⟨false, none, _⟩ => .inl false
  | ⟨false, some _, _⟩ => .inl true
  | ⟨true, l, _⟩ => .inr l

private theorem pieceRetract_pieceVertex (v : Bool ⊕ Option (Fin n)) :
    pieceRetract n (pieceVertex n v) = v := by
  rcases v with (_ | _) | l <;> rfl

private theorem pieceVertex_adj (b : Bool) (l : Option (Fin n)) :
    (gluedPeaks n).Adj (pieceVertex n (.inl b)) (pieceVertex n (.inr l)) := by
  cases b
  · exact GluedVertex.Adj.piece (Y := gluedSides n) none l
  · exact GluedVertex.Adj.piece (Y := gluedSides n) (some ()) l

/-- The edges of the central piece in the glued graph. -/
private def pieceEdge (n : ℕ) (e : Bool × Option (Fin n)) : (gluedPeaks n).edgeSet :=
  ⟨s(pieceVertex n (.inl e.1), pieceVertex n (.inr e.2)), pieceVertex_adj e.1 e.2⟩

private theorem pieceEdge_injective : Function.Injective (pieceEdge n) := by
  have hinj : Function.Injective (pieceVertex n) :=
    Function.LeftInverse.injective pieceRetract_pieceVertex
  intro e e' h
  have h' := congrArg Subtype.val h
  simp only [pieceEdge, Sym2.eq_iff] at h'
  rcases h' with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext (Sum.inl_injective (hinj h1)) (Sum.inr_injective (hinj h2))
  · exact absurd (hinj h1) (by simp)

open Classical in
/-- **Percolation inside a piece.** Whoever leaves the central piece of the glued graph has to come
back through the same vertex. So two vertices of this piece are joined with the same probability in
the glued graph and in the piece alone. -/
theorem connProb_gluedPeaks (p : unitInterval) (x y : Bool ⊕ Option (Fin n)) :
    (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) (pieceVertex n x) (pieceVertex n y) =
      (Network.peaks (Option (Fin n))).connProb (fun _ => p) x y := by
  refine Network.connProb_eq_of_retraction (pieceVertex n) pieceEdge_injective ?_ (pieceRetract n)
    pieceRetract_pieceVertex ?_ (fun _ => p) x y
  · intro e v hv
    rw [Network.mem_ofBonds]
    rw [Network.members_peaks, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  · rintro ⟨e, he⟩
    induction e with | mk v w
    have key : (∃ b l, s(v, w) = s(pieceVertex n (.inl b), pieceVertex n (.inr l))) ∨
        pieceRetract n v = pieceRetract n w := by
      cases (show GluedVertex.Adj v w from he) with
      | piece k l =>
        rcases k with _ | k
        exacts [.inl ⟨false, l, rfl⟩, .inl ⟨true, l, rfl⟩]
      | piece' k l =>
        rcases k with _ | k
        exacts [.inl ⟨false, l, Sym2.eq_swap⟩, .inl ⟨true, l, Sym2.eq_swap⟩]
      | branch i k h =>
        rcases i with _ | _
        · rcases k with _ | k <;> exact .inr rfl
        · exact .inr rfl
    rcases key with ⟨b, l, hbl⟩ | h
    · refine .inl ⟨(b, l), Subtype.ext hbl.symm, fun u hu => ?_⟩
      rw [Network.mem_ofBonds] at hu
      change u ∈ s(v, w) at hu
      rw [hbl, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> rw [pieceRetract_pieceVertex] <;> simp
    · refine .inr fun u hu u' hu' => ?_
      rw [Network.mem_ofBonds] at hu hu'
      change u ∈ s(v, w) at hu
      change u' ∈ s(v, w) at hu'
      rw [Sym2.mem_iff] at hu hu'
      rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> simp [h]

end Piece

/-! ### A neighbour loses -/

open Classical in
/-- **A neighbour loses, for given `n` and `p`.** If `(1 - p²) ^ n < 1 - p`, then every vertex of
the glued graph is joined to some vertex at distance `2` with a larger probability than to each of
its neighbours. -/
theorem gluedPeaks_neighbour_loses_of_lt {n : ℕ} {p : unitInterval}
    (hp : (1 - (p : ℝ) ^ 2) ^ n < 1 - p) (o : GluedVertex (gluedSides n)) :
    ∃ v, (gluedPeaks n).dist o v = 2 ∧ ∀ w, (gluedPeaks n).Adj o w →
      (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) o w <
        (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) o v := by
  have hp1 : (p : ℝ) < 1 := by
    have : 0 ≤ (1 - (p : ℝ) ^ 2) ^ n := pow_nonneg
      (sub_nonneg.2 (pow_le_one₀ p.property.1 p.property.2)) n
    linarith
  -- the comparison in one piece
  have hpiece : ∀ l : Option (Fin n),
      (Network.peaks (Option (Fin n))).connProb (fun _ => p) (.inl false) (.inr l) <
        (Network.peaks (Option (Fin n))).connProb (fun _ => p) (.inl false) (.inl true) := by
    intro l
    have h := Network.bernProb_peaks_sub (κ := Option (Fin n)) p l
    rw [Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel] at h
    rw [Network.connProb_eq_bernProb, Network.connProb_eq_bernProb, ← sub_pos, h]
    exact mul_pos (sub_pos.2 hp1) (by linarith)
  obtain ⟨φ, rfl⟩ := exists_iso_gluedBase o
  have hiso : ∀ u v, (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) (φ u) (φ v) =
      (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) u v :=
    connProb_edgeNetwork_iso (H := gluedPeaks n) (H' := gluedPeaks n) φ p
  refine ⟨φ (pieceVertex n (.inl true)), ?_, fun w hw => ?_⟩
  · -- the two peaks have a common neighbour and are not neighbours
    have h1 : (gluedPeaks n).Adj (φ (gluedBase _)) (φ (pieceVertex n (.inr none))) :=
      φ.map_adj_iff.2 (pieceVertex_adj false none)
    have h2 : (gluedPeaks n).Adj (φ (pieceVertex n (.inr none))) (φ (pieceVertex n (.inl true))) :=
      φ.map_adj_iff.2 (pieceVertex_adj true none).symm
    refine le_antisymm (SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))) ?_
    by_contra! hlt
    have hconn : (gluedPeaks n).Connected := gluedGraph_connected
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hlt) with h | h
    · have h0 := φ.injective (hconn.dist_eq_zero_iff.1 h)
      simp [gluedBase, pieceVertex] at h0
    · rcases gluedGraph_adj_gluedBase.1 (φ.map_adj_iff.1 (SimpleGraph.dist_eq_one_iff_adj.1 h)) with
        ⟨l, hl⟩ | ⟨k, hk⟩
      · simp [pieceVertex] at hl
      · simp [pieceVertex] at hk
  obtain ⟨w, rfl⟩ := φ.surjective w
  rw [hiso, hiso]
  change _ < (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) (pieceVertex n (.inl false)) _
  rw [connProb_gluedPeaks]
  rcases gluedGraph_adj_gluedBase.1 (φ.map_adj_iff.1 hw) with ⟨l, rfl⟩ | ⟨k, rfl⟩
  · change (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) (pieceVertex n (.inl false))
      (pieceVertex n (.inr l)) < _
    rw [connProb_gluedPeaks]
    exact hpiece l
  · -- the shift carries the second piece to the central one
    have hshift := connProb_edgeNetwork_iso (H := gluedPeaks n) (H' := gluedPeaks n) gluedShift p
      (gluedBase _) ⟨false, none, .same false k (.root false)⟩
    rw [← hshift]
    -- a symmetry of the central piece carries the peak `k` to the peak `none`
    have hperm := connProb_edgeNetwork_iso (H := gluedPeaks n) (H' := gluedPeaks n)
      (gluedPerm (Function.update (fun _ => Equiv.refl _) false (Equiv.swap k none))) p
      ⟨true, none, .root true⟩ ⟨false, k, .root false⟩
    change (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) ⟨true, none, .root true⟩
      ⟨false, k, .root false⟩ < _
    rw [← hperm, Network.connProb_comm]
    refine lt_of_eq_of_lt ?_ (hpiece none)
    rw [← connProb_gluedPeaks]
    congr 1
    change (⟨false, _, .root false⟩ : GluedVertex (gluedSides n)) = _
    rw [Function.update_self, Equiv.swap_apply_left]
    rfl

open Classical in
/-- **Homogeneity is not enough.** The graphs `gluedPeaks n` are vertex-transitive. For every
`β ∈ (0, 1)` and every large `n`, for all `p ∈ [β, 1)`, every vertex `o` is joined to some vertex at
distance `2` with a larger probability than to each of its neighbours. -/
theorem eventually_gluedPeaks_neighbour_loses {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p : unitInterval, β ≤ p → (p : ℝ) < 1 →
      ∀ o : GluedVertex (gluedSides n), ∃ v, (gluedPeaks n).dist o v = 2 ∧
        ∀ w, (gluedPeaks n).Adj o w → (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) o w <
          (edgeNetwork (gluedPeaks n)).connProb (fun _ => p) o v := by
  obtain ⟨hβ0, hβ1⟩ := hβ
  have hb0 : 0 ≤ 1 - β ^ 2 := by nlinarith
  have hb1 : 1 - β ^ 2 < 1 := by linarith [pow_pos hβ0 2]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  filter_upwards [Filter.eventually_ge_atTop 1,
    ((Filter.tendsto_sub_atTop_nat 1).eventually (h.eventually (gt_mem_nhds one_half_pos)))]
    with n hn hsmall p hp hp1 o
  refine gluedPeaks_neighbour_loses_of_lt ?_ o
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hsmall
  have hp0 : 0 < (p : ℝ) := hβ0.trans_le hp
  have hle : (1 - (p : ℝ) ^ 2) ^ m ≤ (1 - β ^ 2) ^ m :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) m
  have hq : 0 < 1 - (p : ℝ) := sub_pos.2 hp1
  calc (1 - (p : ℝ) ^ 2) ^ (m + 1) = (1 - (p : ℝ) ^ 2) ^ m * (1 + (p : ℝ)) * (1 - (p : ℝ)) := by
        ring
    _ < 1 * (1 - (p : ℝ)) := by
        refine mul_lt_mul_of_pos_right ?_ hq
        have h0 : 0 ≤ (1 - (p : ℝ) ^ 2) ^ m := pow_nonneg (by nlinarith) m
        nlinarith
    _ = 1 - (p : ℝ) := one_mul _

end Percolation
