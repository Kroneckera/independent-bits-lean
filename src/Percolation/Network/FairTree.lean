/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProductBlocks
public import Percolation.Network.Retraction

/-!
# The binary tree as a network

Outline: `GUIDE.md` §5.6. Source: *Monotone Functions of Independent Bits*, the chapter on the
comparison with fixed paths.

`binaryTree n` is the network of the binary tree of depth `n`: a root, `2 ^ n` leaves, and an edge
from every vertex above the leaves to each of its two children. It is defined by recursion: the tree
of depth `n + 1` has a new root and two trees of depth `n`, the *branches* `false` and `true`, with
an edge from the root to the root of each branch.

* `binaryTree_conn_branch`, `binaryTree_conn_root`, `binaryTree_conn_branches`: two vertices of one
  branch are joined exactly when they are joined inside the branch; the root is joined to a vertex
  of a branch exactly when the edge to the branch is open and the vertex is joined to the root of
  the branch; two vertices of different branches are joined only through the root.
* `bernExp_binaryTree`: if all edges are fair, the expectation of a product of two functions, one of
  each branch and of the edge above it, is the product of the expectations.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### The tree -/

/-- The vertices of the binary tree of depth `n`: the root alone for `n = 0`, and otherwise the root
and the vertices of the two branches. -/
def TreeVertex : ℕ → Type
  | 0 => Unit
  | n + 1 => Option (Bool × TreeVertex n)

/-- The edges of the binary tree of depth `n + 1`: for each branch the edge above it and its own
edges. -/
def TreeEdge : ℕ → Type
  | 0 => Empty
  | n + 1 => Σ _ : Bool, Option (TreeEdge n)

/-- The leaves of the binary tree of depth `n`. -/
def TreeLeaf : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × TreeLeaf n

instance instDecidableEqTreeVertex : ∀ n, DecidableEq (TreeVertex n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by
    have := instDecidableEqTreeVertex n
    exact inferInstanceAs (DecidableEq (Option (Bool × TreeVertex n)))

instance instFintypeTreeVertex : ∀ n, Fintype (TreeVertex n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    have := instFintypeTreeVertex n
    exact inferInstanceAs (Fintype (Option (Bool × TreeVertex n)))

instance instDecidableEqTreeEdge : ∀ n, DecidableEq (TreeEdge n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 => by
    have := instDecidableEqTreeEdge n
    exact inferInstanceAs (DecidableEq (Σ _ : Bool, Option (TreeEdge n)))

instance instFintypeTreeEdge : ∀ n, Fintype (TreeEdge n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => by
    have := instFintypeTreeEdge n
    exact inferInstanceAs (Fintype (Σ _ : Bool, Option (TreeEdge n)))

instance instDecidableEqTreeLeaf : ∀ n, DecidableEq (TreeLeaf n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => by
    have := instDecidableEqTreeLeaf n
    exact inferInstanceAs (DecidableEq (Bool × TreeLeaf n))

instance instFintypeTreeLeaf : ∀ n, Fintype (TreeLeaf n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    have := instFintypeTreeLeaf n
    exact inferInstanceAs (Fintype (Bool × TreeLeaf n))

/-- The root of the tree. -/
def treeRoot : ∀ n, TreeVertex n
  | 0 => ()
  | _ + 1 => none

/-- A vertex of a branch as a vertex of the tree. -/
def branchVertex {n : ℕ} (b : Bool) (v : TreeVertex n) : TreeVertex (n + 1) :=
  some (b, v)

/-- The edge from the root to the root of a branch. -/
def stemEdge (n : ℕ) (b : Bool) : TreeEdge (n + 1) :=
  ⟨b, none⟩

/-- An edge of a branch as an edge of the tree. -/
def branchEdge {n : ℕ} (b : Bool) (e : TreeEdge n) : TreeEdge (n + 1) :=
  ⟨b, some e⟩

theorem branchVertex_injective {n : ℕ} (b : Bool) :
    Function.Injective (branchVertex (n := n) b) := fun _ _ h =>
  (Prod.mk.inj (Option.some.inj h)).2

/-- The vertex of a leaf. -/
def leafVertex : ∀ n, TreeLeaf n → TreeVertex n
  | 0, _ => ()
  | n + 1, (b, a) => branchVertex b (leafVertex n a)

/-- **The binary tree** of depth `n` as a network. -/
def binaryTree : ∀ n, Network (TreeVertex n) (TreeEdge n)
  | 0 => ⟨fun e => nomatch e⟩
  | n + 1 => ⟨fun
    | ⟨b, none⟩ => {treeRoot (n + 1), branchVertex b (treeRoot n)}
    | ⟨b, some e⟩ => ((binaryTree n).members e).map ⟨_, branchVertex_injective b⟩⟩

section Members

variable {n : ℕ} {b : Bool}

theorem members_stemEdge : (binaryTree (n + 1)).members (stemEdge n b) =
    {treeRoot (n + 1), branchVertex b (treeRoot n)} :=
  rfl

theorem members_branchEdge (e : TreeEdge n) : (binaryTree (n + 1)).members (branchEdge b e) =
    ((binaryTree n).members e).map ⟨_, branchVertex_injective b⟩ :=
  rfl

theorem branchVertex_ne_treeRoot (v : TreeVertex n) : branchVertex b v ≠ treeRoot (n + 1) :=
  Option.some_ne_none _

/-- Every edge of the tree is the edge above a branch or an edge of a branch. -/
theorem treeEdge_cases (e : TreeEdge (n + 1)) :
    (∃ b, e = stemEdge n b) ∨ ∃ b e', e = branchEdge b e' := by
  obtain ⟨b, _ | e⟩ := e
  exacts [.inl ⟨b, rfl⟩, .inr ⟨b, e, rfl⟩]

/-- Every vertex of the tree is the root or a vertex of a branch. -/
theorem treeVertex_cases (v : TreeVertex (n + 1)) :
    v = treeRoot (n + 1) ∨ ∃ b w, v = branchVertex b w := by
  obtain _ | ⟨b, w⟩ := v
  exacts [.inl rfl, .inr ⟨b, w, rfl⟩]

end Members

/-- The binary tree is a bond network. -/
theorem isBond_binaryTree : ∀ n, (binaryTree n).IsBond
  | 0 => fun e => nomatch e
  | n + 1 => fun e => by
    rcases treeEdge_cases e with ⟨b, rfl⟩ | ⟨b, e, rfl⟩
    · rw [members_stemEdge]
      exact card_le_two
    · rw [members_branchEdge, card_map]
      exact isBond_binaryTree n e

/-! ### Connections -/

section Conn

variable {n : ℕ} {b : Bool} (ω : TreeEdge (n + 1) → Bool)

/-- The configuration of a branch. -/
def branchConfig (b : Bool) (ω : TreeEdge (n + 1) → Bool) (e : TreeEdge n) : Bool :=
  ω (branchEdge b e)

/-- Everything outside the branch `b` is contracted to the root of the branch. -/
private def branchRetract (b : Bool) : TreeVertex (n + 1) → TreeVertex n
  | none => treeRoot n
  | some (b', v) => if b' = b then v else treeRoot n

private theorem branchRetract_same (v : TreeVertex n) :
    branchRetract b (branchVertex b v) = v := by
  simp [branchRetract, branchVertex]

private theorem branchRetract_ne {b' : Bool} (h : b' ≠ b) (v : TreeVertex n) :
    branchRetract b (branchVertex b' v) = treeRoot n := by
  simp [branchRetract, branchVertex, h]

private theorem branchRetract_root : branchRetract b (treeRoot (n + 1)) = treeRoot n :=
  rfl

/-- **Inside a branch**: two vertices of one branch are joined exactly when they are joined in this
branch. -/
theorem binaryTree_conn_branch (u v : TreeVertex n) :
    (binaryTree (n + 1)).conn ω (branchVertex b u) (branchVertex b v) ↔
      (binaryTree n).conn (branchConfig b ω) u v := by
  refine Network.conn_iff_of_retraction (branchVertex b) (g := branchEdge b) (fun e w hw => ?_)
    (branchRetract b) branchRetract_same (fun e => ?_) ω u v
  · rw [members_branchEdge]
    exact mem_map_of_mem _ hw
  · rcases treeEdge_cases e with ⟨b', rfl⟩ | ⟨b', e, rfl⟩
    · refine .inr fun w hw w' hw' => ?_
      have key : ∀ w ∈ (binaryTree (n + 1)).members (stemEdge n b'),
          branchRetract b w = treeRoot n := fun w hw => by
        rw [members_stemEdge, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact branchRetract_root
        · by_cases h : b' = b
          · rw [h, branchRetract_same]
          · exact branchRetract_ne h _
      rw [key w hw, key w' hw']
    · by_cases h : b' = b
      · refine .inl ⟨e, by rw [h], fun w hw => ?_⟩
        rw [members_branchEdge, mem_map] at hw
        obtain ⟨w, hw, rfl⟩ := hw
        rw [h]
        exact (branchRetract_same w).symm ▸ hw
      · refine .inr fun w hw w' hw' => ?_
        rw [members_branchEdge, mem_map] at hw hw'
        obtain ⟨w, -, rfl⟩ := hw
        obtain ⟨w', -, rfl⟩ := hw'
        exact (branchRetract_ne h w).trans (branchRetract_ne h w').symm

/-- A set of vertices of the branch `b` that is closed under the open edges of the branch, and that
does not contain the root of the branch if the edge above the branch is open, is not left. -/
private theorem mem_of_conn_branch {W : Set (TreeVertex n)}
    (hW : ∀ u v, (binaryTree n).conn (branchConfig b ω) u v → u ∈ W → v ∈ W)
    (hroot : ω (stemEdge n b) = true → treeRoot n ∉ W) {u : TreeVertex n}
    {w : TreeVertex (n + 1)} (hu : u ∈ W) (h : (binaryTree (n + 1)).conn ω (branchVertex b u) w) :
    ∃ v ∈ W, w = branchVertex b v := by
  refine (binaryTree (n + 1)).mem_of_conn (W := {w | ∃ v ∈ W, w = branchVertex b v})
    (fun e he x hx hxW y hy => ?_) h ⟨u, hu, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hxW
  rcases treeEdge_cases e with ⟨b', rfl⟩ | ⟨b', e, rfl⟩
  · rw [members_stemEdge, mem_insert, mem_singleton] at hx
    rcases hx with hx | hx
    · exact absurd hx (branchVertex_ne_treeRoot v)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
      exact absurd hv (hroot he)
  · rw [members_branchEdge, mem_map] at hx hy
    obtain ⟨x, hx, hxv⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hxv)
    exact ⟨y, hW x y (Network.conn_of_mem_members he hx hy) hv, rfl⟩

/-- **From the root into a branch**: the root is joined to a vertex of a branch exactly when the
edge above the branch is open and the vertex is joined to the root of the branch. -/
theorem binaryTree_conn_root (v : TreeVertex n) :
    (binaryTree (n + 1)).conn ω (treeRoot (n + 1)) (branchVertex b v) ↔
      ω (stemEdge n b) = true ∧ (binaryTree n).conn (branchConfig b ω) (treeRoot n) v := by
  constructor
  · intro h
    by_contra hno
    -- the cluster of `v` in the branch is not left
    obtain ⟨u, -, hu⟩ := mem_of_conn_branch (b := b) ω
      (W := {u | (binaryTree n).conn (branchConfig b ω) v u})
      (fun u w huw hu => ((binaryTree n).conn _).trans' hu huw)
      (fun he hr => hno ⟨he, ((binaryTree n).conn _).symm' hr⟩)
      (((binaryTree n).conn _).refl' v) (((binaryTree (n + 1)).conn ω).symm' h)
    exact branchVertex_ne_treeRoot u hu.symm
  · rintro ⟨h1, h2⟩
    exact ((binaryTree (n + 1)).conn ω).trans' (Network.conn_of_mem_members h1
      (by rw [members_stemEdge]; exact mem_insert_self _ _)
      (by rw [members_stemEdge]; exact mem_insert_of_mem (mem_singleton_self _)))
      ((binaryTree_conn_branch ω _ _).2 h2)

/-- **Between the branches**: a vertex of a branch that is joined to a vertex of the other branch is
joined to the root. -/
theorem binaryTree_conn_branches {u v : TreeVertex n}
    (h : (binaryTree (n + 1)).conn ω (branchVertex b u) (branchVertex (!b) v)) :
    (binaryTree (n + 1)).conn ω (branchVertex b u) (treeRoot (n + 1)) := by
  by_contra hno
  have hno' : ¬(ω (stemEdge n b) = true ∧
      (binaryTree n).conn (branchConfig b ω) (treeRoot n) u) := fun h' =>
    hno (((binaryTree (n + 1)).conn ω).symm' ((binaryTree_conn_root ω u).2 h'))
  obtain ⟨w, -, hw⟩ := mem_of_conn_branch (b := b) ω
    (W := {w | (binaryTree n).conn (branchConfig b ω) u w})
    (fun u w huw hu => ((binaryTree n).conn _).trans' hu huw)
    (fun he hr => hno' ⟨he, ((binaryTree n).conn _).symm' hr⟩)
    (((binaryTree n).conn _).refl' u) h
  exact absurd (Prod.mk.inj (Option.some.inj hw)).1 (by simp)

end Conn

/-! ### Fair edges -/

/-- **Two independent branches.** If all edges of the tree are fair, the expectation of a product of
two functions, one of each branch and of the edge above it, is the product of the expectations. -/
theorem bernExp_binaryTree {n : ℕ} (F : Bool → Bool → (TreeEdge n → Bool) → ℝ) :
    bernExp (fun _ : TreeEdge (n + 1) => (1 / 2 : ℝ))
        (fun ω => ∏ b, F b (ω (stemEdge n b)) (branchConfig b ω)) =
      ∏ b, (bernExp (fun _ => 1 / 2) (F b true) + bernExp (fun _ => 1 / 2) (F b false)) / 2 := by
  refine (bernExp_prod_sigma (κ := Bool) (β := fun _ => Option (TreeEdge n)) (fun _ => 1 / 2)
    fun b y => F b (y none) fun e => y (some e)).trans (prod_congr rfl fun b _ => ?_)
  rw [bernExp_option]
  ring

end Percolation
