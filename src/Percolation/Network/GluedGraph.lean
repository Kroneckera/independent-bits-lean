/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Logic.Encodable.Basic

/-!
# Pieces glued together like a tree

Outline: `GUIDE.md` §12.2. Source: *Monotone Functions of Independent Bits*, the chapter on the
question whether neighbours are closest.

A *piece* is a complete bipartite graph with the sides `Option (Y false)` and `Option (Y true)`.
Infinitely many pieces are glued together like a tree: every vertex belongs to exactly two pieces,
to the side `false` of one of them and to the side `true` of the other. The result is
`gluedGraph Y`.

* A vertex (`GluedVertex`) is given by the vertex of a central piece through which one leaves this
  piece, and by a vertex of the branch behind it (`GluedBranch`).
* `gluedGraph_exists_iso`: the graph is **vertex-transitive**. The shift `gluedShift` carries a
  neighbouring piece to the central one, and `gluedPerm` permutes the sides of the central piece.
  By induction over the branch these symmetries carry the base point to every vertex.
* `ncard_neighborSet_gluedGraph`: every vertex has as many neighbours as a piece has vertices.
* `gluedGraph_connected`: the graph is connected.
-/

@[expose] public section

namespace Percolation

/-! ### The tree of pieces -/

/-- The branches behind a vertex of the side `i` of a piece. Such a vertex lies on the side `!i` of
its other piece, where it is the vertex `none`. A vertex of the branch is the root, or it lies
behind one of the other vertices of this second piece. -/
inductive GluedBranch (Y : Bool → Type) : Bool → Type
  /-- The root of the branch. -/
  | root (i : Bool) : GluedBranch Y i
  /-- A vertex behind the vertex `k` of the side `i` of the second piece. -/
  | same (i : Bool) (k : Option (Y i)) (x : GluedBranch Y i) : GluedBranch Y i
  /-- A vertex behind the vertex `some k` of the side `!i` of the second piece. -/
  | other (i : Bool) (k : Y (!i)) (x : GluedBranch Y (!i)) : GluedBranch Y i

/-- A vertex of a branch as a word: the names of the vertices on the way to it. -/
private def GluedBranch.word {Y : Bool → Type} : ∀ {i : Bool}, GluedBranch Y i →
    List ((Σ i, Option (Y i)) ⊕ Σ i, Y i)
  | _, .root _ => []
  | _, .same i k x => .inl ⟨i, k⟩ :: x.word
  | _, .other i k x => .inr ⟨!i, k⟩ :: x.word

private theorem GluedBranch.word_injective {Y : Bool → Type} (i : Bool) :
    Function.Injective (GluedBranch.word (Y := Y) (i := i)) := by
  intro x
  induction x with
  | root i => rintro (_ | _ | _) h <;> simp [word] at h ⊢
  | same i k x ih =>
    rintro (_ | ⟨_, l, y⟩ | _) h <;> simp only [word, List.cons.injEq, Sum.inl.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and, reduceCtorEq, false_and] at h
    rw [h.1, ih h.2]
  | other i k x ih =>
    rintro (_ | _ | ⟨_, l, y⟩) h <;> simp only [word, List.cons.injEq, Sum.inr.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and, reduceCtorEq, false_and] at h
    rw [h.1, ih h.2]

instance {Y : Bool → Type} [∀ i, Countable (Y i)] (i : Bool) : Countable (GluedBranch Y i) :=
  (GluedBranch.word_injective i).countable

/-- The vertices of the glued graph: the side and the name of a vertex of the central piece, and a
vertex of the branch behind it. -/
abbrev GluedVertex (Y : Bool → Type) : Type :=
  Σ i : Bool, Option (Y i) × GluedBranch Y i

variable {Y : Bool → Type}

/-- The edges of a branch: the edges of the second piece, and the edges of the branches behind its
vertices. -/
inductive GluedBranch.Adj : ∀ {i : Bool}, GluedBranch Y i → GluedBranch Y i → Prop
  /-- The root is joined to the opposite side. -/
  | root_same (i : Bool) (k : Option (Y i)) : Adj (.root i) (.same i k (.root i))
  /-- The opposite side is joined to the root. -/
  | same_root (i : Bool) (k : Option (Y i)) : Adj (.same i k (.root i)) (.root i)
  /-- The other vertices of the side of the root are joined to the opposite side. -/
  | other_same (i : Bool) (k : Option (Y i)) (l : Y (!i)) :
      Adj (.other i l (.root (!i))) (.same i k (.root i))
  /-- The opposite side is joined to the other vertices of the side of the root. -/
  | same_other (i : Bool) (k : Option (Y i)) (l : Y (!i)) :
      Adj (.same i k (.root i)) (.other i l (.root (!i)))
  /-- An edge farther away. -/
  | same {i : Bool} (k : Option (Y i)) {x y : GluedBranch Y i} (h : Adj x y) :
      Adj (.same i k x) (.same i k y)
  /-- An edge farther away. -/
  | other {i : Bool} (l : Y (!i)) {x y : GluedBranch Y (!i)} (h : Adj x y) :
      Adj (.other i l x) (.other i l y)

/-- The edges of the glued graph: those of the central piece, and those of the branches. -/
inductive GluedVertex.Adj : GluedVertex Y → GluedVertex Y → Prop
  /-- An edge of the central piece. -/
  | piece (k : Option (Y false)) (l : Option (Y true)) :
      Adj ⟨false, k, .root false⟩ ⟨true, l, .root true⟩
  /-- An edge of the central piece, in the other direction. -/
  | piece' (k : Option (Y false)) (l : Option (Y true)) :
      Adj ⟨true, l, .root true⟩ ⟨false, k, .root false⟩
  /-- An edge of a branch. -/
  | branch (i : Bool) (k : Option (Y i)) {x y : GluedBranch Y i} (h : x.Adj y) :
      Adj ⟨i, k, x⟩ ⟨i, k, y⟩

theorem GluedBranch.Adj.symm {i : Bool} {x y : GluedBranch Y i} (h : x.Adj y) : y.Adj x := by
  induction h with
  | root_same i k => exact .same_root i k
  | same_root i k => exact .root_same i k
  | other_same i k l => exact .same_other i k l
  | same_other i k l => exact .other_same i k l
  | same k _ ih => exact .same k ih
  | other l _ ih => exact .other l ih

theorem GluedBranch.Adj.ne {i : Bool} {x y : GluedBranch Y i} (h : x.Adj y) : x ≠ y := by
  induction h with
  | root_same i k => simp
  | same_root i k => simp
  | other_same i k l => simp
  | same_other i k l => simp
  | same k _ ih => simpa using ih
  | other l _ ih => simpa using ih

/-- **The glued graph**: infinitely many copies of the complete bipartite graph with the sides
`Option (Y false)` and `Option (Y true)`, glued together like a tree. Every vertex lies in two
copies, on the side `false` of one of them and on the side `true` of the other. -/
def gluedGraph (Y : Bool → Type) : SimpleGraph (GluedVertex Y) where
  Adj := GluedVertex.Adj
  symm := ⟨fun _ _ h => by
    cases h with
    | piece k l => exact .piece' k l
    | piece' k l => exact .piece k l
    | branch i k h => exact .branch i k h.symm⟩
  loopless := ⟨fun v h => by
    cases h with
    | branch i k h => exact h.ne rfl⟩

/-- Unfolding of the adjacency of the glued graph. -/
theorem gluedGraph_adj {v w : GluedVertex Y} : (gluedGraph Y).Adj v w ↔ GluedVertex.Adj v w :=
  Iff.rfl

/-! ### Symmetries -/

/-- A permutation of the sides of the central piece moves the branches along. -/
def gluedPerm (σ : ∀ i, Equiv.Perm (Option (Y i))) : gluedGraph Y ≃g gluedGraph Y where
  toFun v := ⟨v.1, σ v.1 v.2.1, v.2.2⟩
  invFun v := ⟨v.1, (σ v.1).symm v.2.1, v.2.2⟩
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by
    have key : ∀ (σ : ∀ i, Equiv.Perm (Option (Y i))) {v w : GluedVertex Y}, GluedVertex.Adj v w →
        GluedVertex.Adj ⟨v.1, σ v.1 v.2.1, v.2.2⟩ ⟨w.1, σ w.1 w.2.1, w.2.2⟩ := by
      intro σ v w h
      cases h with
      | piece k l => exact .piece _ _
      | piece' k l => exact .piece' _ _
      | branch i k h => exact .branch i _ h
    intro v w
    refine ⟨fun h => ?_, key σ⟩
    have := key (fun i => (σ i).symm) h
    simp only [Equiv.coe_fn_mk, Equiv.symm_apply_apply] at this
    exact this

/-- The shift: the central piece of the image is the second piece of the base point
`(false, none)`. -/
def gluedShiftFun : GluedVertex Y → GluedVertex Y
  | ⟨false, none, .root _⟩ => ⟨true, none, .root true⟩
  | ⟨false, none, .same _ k x⟩ => ⟨false, k, x⟩
  | ⟨false, none, .other _ k x⟩ => ⟨true, some k, x⟩
  | ⟨false, some a, y⟩ => ⟨true, none, .other true a y⟩
  | ⟨true, b, y⟩ => ⟨true, none, .same true b y⟩

/-- The inverse of the shift. -/
def gluedShiftInv : GluedVertex Y → GluedVertex Y
  | ⟨true, none, .root _⟩ => ⟨false, none, .root false⟩
  | ⟨false, k, x⟩ => ⟨false, none, .same false k x⟩
  | ⟨true, some k, x⟩ => ⟨false, none, .other false k x⟩
  | ⟨true, none, .other _ a y⟩ => ⟨false, some a, y⟩
  | ⟨true, none, .same _ b y⟩ => ⟨true, b, y⟩

/-- **The shift**: a symmetry of the glued graph that carries the base point `(false, none)` to the
vertex `(true, none)` of the central piece, and its second piece to the central piece. -/
def gluedShift : gluedGraph Y ≃g gluedGraph Y where
  toFun := gluedShiftFun
  invFun := gluedShiftInv
  left_inv := by
    rintro ⟨_ | _, _ | a, x⟩ <;> cases x <;> rfl
  right_inv := by
    rintro ⟨_ | _, _ | a, x⟩ <;> cases x <;> rfl
  map_rel_iff' := by
    have h1 : ∀ {v w : GluedVertex Y}, GluedVertex.Adj v w →
        GluedVertex.Adj (gluedShiftFun v) (gluedShiftFun w) := by
      intro v w h
      cases h with
      | piece k l =>
        cases k with
        | none => exact .branch true none (.root_same true l)
        | some a => exact .branch true none (.other_same true l a)
      | piece' k l =>
        cases k with
        | none => exact .branch true none (.same_root true l)
        | some a => exact .branch true none (.same_other true l a)
      | branch i k h =>
        cases i with
        | true => exact .branch true none (.same k h)
        | false =>
          cases k with
          | some a => exact .branch true none (.other (i := true) a h)
          | none =>
            cases h with
            | root_same _ k => exact .piece' k none
            | same_root _ k => exact .piece k none
            | other_same _ k l => exact .piece' k (some l)
            | same_other _ k l => exact .piece k (some l)
            | same k h => exact .branch false k h
            | other l h => exact .branch true (some l) h
    have h2 : ∀ {v w : GluedVertex Y}, GluedVertex.Adj v w →
        GluedVertex.Adj (gluedShiftInv v) (gluedShiftInv w) := by
      intro v w h
      cases h with
      | piece k l =>
        cases l with
        | none => exact .branch false none (.same_root false k)
        | some a => exact .branch false none (.same_other false k a)
      | piece' k l =>
        cases l with
        | none => exact .branch false none (.root_same false k)
        | some a => exact .branch false none (.other_same false k a)
      | branch i k h =>
        cases i with
        | false => exact .branch false none (.same k h)
        | true =>
          cases k with
          | some a => exact .branch false none (.other (i := false) a h)
          | none =>
            cases h with
            | root_same _ k => exact .piece none k
            | same_root _ k => exact .piece' none k
            | other_same _ k l => exact .piece (some l) k
            | same_other _ k l => exact .piece' (some l) k
            | same k h => exact .branch true k h
            | other l h => exact .branch false (some l) h
    have h3 : ∀ v : GluedVertex Y, gluedShiftInv (gluedShiftFun v) = v := by
      rintro ⟨_ | _, _ | a, x⟩ <;> cases x <;> rfl
    intro v w
    refine ⟨fun h => ?_, h1⟩
    have := h2 h
    change GluedVertex.Adj (gluedShiftInv (gluedShiftFun v)) (gluedShiftInv (gluedShiftFun w))
      at this
    rwa [h3, h3] at this

/-- The base point: the vertex `none` of the side `false` of the central piece. -/
def gluedBase (Y : Bool → Type) : GluedVertex Y :=
  ⟨false, none, .root false⟩

/-- A symmetry that permutes the side `i` of the central piece and carries `none` to `k`. -/
private theorem exists_perm (i : Bool) (k : Option (Y i)) (φ : gluedGraph Y ≃g gluedGraph Y)
    {x : GluedBranch Y i} (h : φ (gluedBase Y) = ⟨i, none, x⟩) :
    ∃ ψ : gluedGraph Y ≃g gluedGraph Y, ψ (gluedBase Y) = ⟨i, k, x⟩ := by
  classical
  refine ⟨φ.trans (gluedPerm (Function.update (fun _ => Equiv.refl _) i (Equiv.swap none k))), ?_⟩
  refine (congrArg (gluedPerm _) h).trans ?_
  change (⟨i, _, x⟩ : GluedVertex Y) = _
  rw [Function.update_self, Equiv.swap_apply_left]

/-- Every vertex is the image of the base point under a symmetry. -/
theorem exists_iso_gluedBase (v : GluedVertex Y) :
    ∃ φ : gluedGraph Y ≃g gluedGraph Y, φ (gluedBase Y) = v := by
  obtain ⟨i, k, x⟩ := v
  induction x with
  | root i =>
    cases i with
    | false => exact exists_perm false k (.refl) rfl
    | true => exact exists_perm true k gluedShift rfl
  | same i l x ih =>
    obtain ⟨φ, hφ⟩ := ih l
    cases i with
    | false =>
      exact exists_perm false k (φ.trans gluedShift.symm) ((congrArg gluedShift.symm hφ).trans rfl)
    | true => exact exists_perm true k (φ.trans gluedShift) ((congrArg gluedShift hφ).trans rfl)
  | other i l x ih =>
    obtain ⟨φ, hφ⟩ := ih (some l)
    cases i with
    | false =>
      exact exists_perm false k (φ.trans gluedShift.symm) ((congrArg gluedShift.symm hφ).trans rfl)
    | true => exact exists_perm true k (φ.trans gluedShift) ((congrArg gluedShift hφ).trans rfl)

/-- **The glued graph is vertex-transitive.** -/
theorem gluedGraph_exists_iso (v w : GluedVertex Y) :
    ∃ φ : gluedGraph Y ≃g gluedGraph Y, φ v = w := by
  obtain ⟨φ, hφ⟩ := exists_iso_gluedBase v
  obtain ⟨ψ, hψ⟩ := exists_iso_gluedBase w
  exact ⟨φ.symm.trans ψ, by
    change ψ (φ.symm v) = w
    rw [← hφ, φ.symm_apply_apply, hψ]⟩

/-! ### Neighbours -/

/-- The neighbours of the base point: the side `true` of the central piece, and the side `false` of
its second piece. -/
theorem gluedGraph_adj_gluedBase {w : GluedVertex Y} : (gluedGraph Y).Adj (gluedBase Y) w ↔
    (∃ l, w = ⟨true, l, .root true⟩) ∨ ∃ k, w = ⟨false, none, .same false k (.root false)⟩ := by
  constructor
  · intro h
    cases h with
    | piece k l => exact .inl ⟨l, rfl⟩
    | branch i k h =>
      cases h with
      | root_same _ k => exact .inr ⟨k, rfl⟩
  · rintro (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · exact .piece none l
    · exact .branch false none (.root_same false k)

/-- Every vertex of the glued graph has as many neighbours as a piece has vertices. -/
theorem ncard_neighborSet_gluedGraph [∀ i, Finite (Y i)] (v : GluedVertex Y) :
    ((gluedGraph Y).neighborSet v).ncard = (Nat.card (Y false) + 1) + (Nat.card (Y true) + 1) := by
  classical
  have := fun i => Fintype.ofFinite (Y i)
  -- the base point
  have h0 : ((gluedGraph Y).neighborSet (gluedBase Y)).ncard =
      (Nat.card (Y false) + 1) + (Nat.card (Y true) + 1) := by
    have hset : (gluedGraph Y).neighborSet (gluedBase Y) =
        Set.range (Sum.elim (fun k : Option (Y false) =>
          (⟨false, none, .same false k (.root false)⟩ : GluedVertex Y))
            fun l : Option (Y true) => ⟨true, l, .root true⟩) := by
      ext w
      rw [SimpleGraph.mem_neighborSet, gluedGraph_adj_gluedBase, Set.Sum.elim_range]
      simp only [Set.mem_union, Set.mem_range, eq_comm, or_comm]
    rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_option, Fintype.card_option, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rintro (a | a) (b | b) h <;> simp_all
  obtain ⟨φ, rfl⟩ := exists_iso_gluedBase v
  have himage : (gluedGraph Y).neighborSet (φ (gluedBase Y)) =
      φ '' (gluedGraph Y).neighborSet (gluedBase Y) := by
    ext w
    refine ⟨fun h => ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩, ?_⟩
    · refine φ.map_adj_iff.1 ?_
      rw [φ.apply_symm_apply]
      exact h
    · rintro ⟨u, hu, rfl⟩
      exact φ.map_adj_iff.2 hu
  rw [himage, Set.ncard_image_of_injective _ φ.injective, h0]

/-- The glued graph is connected. -/
theorem gluedGraph_connected : (gluedGraph Y).Connected := by
  have hbranch : ∀ (i : Bool) (k : Option (Y i)) (x : GluedBranch Y i),
      (gluedGraph Y).Reachable ⟨i, k, .root i⟩ ⟨i, k, x⟩ := by
    intro i k x
    -- inside a branch
    have h : ∀ {i : Bool} (x : GluedBranch Y i),
        Relation.ReflTransGen GluedBranch.Adj (.root i) x := by
      intro i x
      induction x with
      | root i => exact .refl
      | same i k x ih =>
        exact .head (.root_same i k) (ih.lift (GluedBranch.same i k) fun _ _ h => .same k h)
      | other i l x ih =>
        exact .head (.root_same i none) (.head (.same_other i none l)
          (ih.lift (GluedBranch.other i l) fun _ _ h => .other l h))
    refine (SimpleGraph.reachable_iff_reflTransGen _ _).2 ?_
    exact (h x).lift (fun x => (⟨i, k, x⟩ : GluedVertex Y)) fun _ _ h => .branch i k h
  have hroot : ∀ (i : Bool) (k : Option (Y i)),
      (gluedGraph Y).Reachable (gluedBase Y) ⟨i, k, .root i⟩ := by
    rintro (_ | _) k
    · exact (SimpleGraph.Adj.reachable (GluedVertex.Adj.piece none none)).trans
        (SimpleGraph.Adj.reachable (GluedVertex.Adj.piece' k none))
    · exact SimpleGraph.Adj.reachable (GluedVertex.Adj.piece none k)
  have h : ∀ v, (gluedGraph Y).Reachable (gluedBase Y) v := fun ⟨i, k, x⟩ =>
    (hroot i k).trans (hbranch i k x)
  have : Nonempty (GluedVertex Y) := ⟨gluedBase Y⟩
  exact ⟨fun v w => (h v).symm.trans (h w)⟩

end Percolation
