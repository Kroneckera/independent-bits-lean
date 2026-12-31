/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.TenCopy

/-!
# Ten-ary substitution trees

Leaf tests propagate through the conditional matrices when a leaf is split.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

/-- A ten-ary recursion tree: either a single leaf (starter network) or ten subtrees glued on the
ten-copy junction topology. -/
inductive RecTree : Type
  | leaf : RecTree
  | node : (Fin 10 → RecTree) → RecTree

namespace RecTree

/-- Number of leaves of a recursion tree. -/
def numLeaves : RecTree → ℕ
  | .leaf => 1
  | .node c => ∑ j : Fin 10, (c j).numLeaves

/-- The type of leaves of a recursion tree. -/
def Leaf : RecTree → Type
  | .leaf => Unit
  | .node c => Σ j : Fin 10, (c j).Leaf

/-- `Fintype` instance on `RecTree.Leaf`. -/
@[instance_reducible]
def fintypeLeaf : (T : RecTree) → Fintype T.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node c => letI := fun j => fintypeLeaf (c j); inferInstanceAs (Fintype (Σ j, (c j).Leaf))

/-- `DecidableEq` instance on `RecTree.Leaf`. -/
@[instance_reducible]
def decidableEqLeaf : (T : RecTree) → DecidableEq T.Leaf
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node c =>
      letI := fun j => decidableEqLeaf (c j); inferInstanceAs (DecidableEq (Σ j, (c j).Leaf))

attribute [instance] fintypeLeaf decidableEqLeaf

/-- The number of leaves equals the cardinality of `T.Leaf`. -/
theorem card_leaf (T : RecTree) : Fintype.card T.Leaf = T.numLeaves := by
  induction T with
  | leaf => rfl
  | node c ih =>
    change Fintype.card (Σ j : Fin 10, (c j).Leaf) = ∑ j : Fin 10, (c j).numLeaves
    rw [Fintype.card_sigma]
    exact sum_congr rfl fun j _ => ih j

/-- Replace a single leaf `ℓ` by a ten-leaf node. -/
def splitLeaf : (T : RecTree) → T.Leaf → RecTree
  | .leaf, () => .node fun _ => .leaf
  | .node c, ⟨j₀, ℓ⟩ => .node fun j => if h : j = j₀ then (c j₀).splitLeaf (h ▸ ℓ) else c j

/-- Splitting one leaf adds nine leaves. -/
theorem numLeaves_splitLeaf (T : RecTree) (ℓ : T.Leaf) :
    (T.splitLeaf ℓ).numLeaves = T.numLeaves + 9 := by
  induction T with
  | leaf =>
    rcases ℓ with ⟨⟩
    simp [splitLeaf, numLeaves]
  | node c ih =>
    rcases ℓ with ⟨j₀, ℓ⟩
    simp only [splitLeaf, numLeaves]
    have hsplit : ∀ j : Fin 10,
        (if h : j = j₀ then (c j₀).splitLeaf (h ▸ ℓ) else c j).numLeaves =
          (c j).numLeaves + if j = j₀ then 9 else 0 := fun j => by
      by_cases h : j = j₀
      · subst h; simp [ih]
      · simp [h]
    simp_rw [hsplit, sum_add_distrib, sum_ite_eq']
    simp

/-- Row-vector multiplication `h ↦ h · H` on `Fin 4 → ℝ`. -/
def mulMat (h : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun v => ∑ u : Fin 4, h u * H u v

/-- The exterior test vector `h(T, ℓ) : Fin 4 → ℝ` attached to each leaf `ℓ` of `T`, starting from
outer test `h₀` at the root. -/
noncomputable def leafTest (a b : ℝ) : (T : RecTree) → (Fin 4 → ℝ) → T.Leaf → Fin 4 → ℝ
  | .leaf, h, () => h
  | .node c, h, ⟨j, ℓ⟩ => (c j).leafTest a b (mulMat h (tenCopyMat a b j)) ℓ

/-- Transporting `leafTest` along an equality of recursion trees. -/
private theorem leafTest_eq_cast (a b : ℝ) {T₁ T₂ : RecTree} (hT : T₁ = T₂) (h : Fin 4 → ℝ)
    (ℓ : T₁.Leaf) : T₁.leafTest a b h ℓ = T₂.leafTest a b h (cast (congrArg Leaf hT) ℓ) := by
  subst hT; rfl

/-- Transporting a sum over `T.Leaf` along an equality of recursion trees. -/
private theorem sum_leaf_congr (a b : ℝ) {T₁ T₂ : RecTree} (hT : T₁ = T₂) (h : Fin 4 → ℝ)
    (φ : (Fin 4 → ℝ) → ℝ) :
    ∑ ℓ : T₁.Leaf, φ (T₁.leafTest a b h ℓ) = ∑ ℓ : T₂.Leaf, φ (T₂.leafTest a b h ℓ) := by
  subst hT; rfl

/-- Every leaf of `T.splitLeaf ℓ₀` has either the same test as some leaf of `T` (other than `ℓ₀`)
or one of the ten child tests `h(T, ℓ₀) · Hⱼ`. -/
theorem leafTest_splitLeaf_cases (a b : ℝ) (T : RecTree) (h₀ : Fin 4 → ℝ) (ℓ₀ : T.Leaf)
    (ℓ : (T.splitLeaf ℓ₀).Leaf) :
    (∃ ℓ' : T.Leaf, ℓ' ≠ ℓ₀ ∧ (T.splitLeaf ℓ₀).leafTest a b h₀ ℓ = T.leafTest a b h₀ ℓ') ∨
      ∃ j : Fin 10, (T.splitLeaf ℓ₀).leafTest a b h₀ ℓ =
        mulMat (T.leafTest a b h₀ ℓ₀) (tenCopyMat a b j) := by
  induction T generalizing h₀ with
  | leaf =>
    rcases ℓ₀ with ⟨⟩
    rcases ℓ with ⟨j, ⟨⟩⟩
    exact Or.inr ⟨j, rfl⟩
  | node c ih =>
    rcases ℓ₀ with ⟨j₀, ℓ₀⟩
    rcases ℓ with ⟨j, ℓ⟩
    by_cases hj : j = j₀
    · subst hj
      have hT : (if h : j = j then (c j).splitLeaf (h ▸ ℓ₀) else c j) = (c j).splitLeaf ℓ₀ := by
        simp
      have h1 : (splitLeaf (node c) ⟨j, ℓ₀⟩).leafTest a b h₀ ⟨j, ℓ⟩ =
          ((c j).splitLeaf ℓ₀).leafTest a b (mulMat h₀ (tenCopyMat a b j))
            (cast (congrArg Leaf hT) ℓ) := leafTest_eq_cast a b hT _ ℓ
      rw [h1]
      rcases ih j (mulMat h₀ (tenCopyMat a b j)) ℓ₀ (cast (congrArg Leaf hT) ℓ) with
        ⟨ℓ', hne, heq⟩ | ⟨k, heq⟩
      · refine Or.inl ⟨⟨j, ℓ'⟩, fun h => hne (eq_of_heq (Sigma.mk.inj h).2), heq⟩
      · exact Or.inr ⟨k, heq⟩
    · have hT : (if h : j = j₀ then (c j₀).splitLeaf (h ▸ ℓ₀) else c j) = c j := by simp [hj]
      refine Or.inl ⟨⟨j, cast (congrArg Leaf hT) ℓ⟩, fun h => hj (congrArg Sigma.fst h),
        leafTest_eq_cast a b hT _ ℓ⟩

/-- Summing any function of leaf tests over `T.splitLeaf ℓ₀` replaces the term at `ℓ₀` by the ten
child terms `h(T, ℓ₀) · Hⱼ`. -/
theorem sum_leafTest_splitLeaf (a b : ℝ) (T : RecTree) (h₀ : Fin 4 → ℝ) (ℓ₀ : T.Leaf)
    (φ : (Fin 4 → ℝ) → ℝ) :
    ∑ ℓ : (T.splitLeaf ℓ₀).Leaf, φ ((T.splitLeaf ℓ₀).leafTest a b h₀ ℓ) =
      ∑ ℓ : T.Leaf, φ (T.leafTest a b h₀ ℓ) - φ (T.leafTest a b h₀ ℓ₀) +
        ∑ j : Fin 10, φ (mulMat (T.leafTest a b h₀ ℓ₀) (tenCopyMat a b j)) := by
  induction T generalizing h₀ with
  | leaf =>
    rcases ℓ₀ with ⟨⟩
    change ∑ ℓ : (Σ j : Fin 10, Unit), φ (mulMat h₀ (tenCopyMat a b ℓ.1)) =
      (∑ _ : Unit, φ h₀) - φ h₀ + ∑ j : Fin 10, φ (mulMat h₀ (tenCopyMat a b j))
    rw [Fintype.sum_sigma]
    simp
  | node c ih =>
    rcases ℓ₀ with ⟨j₀, ℓ₀⟩
    let c' : Fin 10 → RecTree := fun j => if h : j = j₀ then (c j₀).splitLeaf (h ▸ ℓ₀) else c j
    change ∑ ℓ : (Σ j : Fin 10, (c' j).Leaf),
        φ ((c' ℓ.1).leafTest a b (mulMat h₀ (tenCopyMat a b ℓ.1)) ℓ.2) =
      (∑ ℓ : (Σ j : Fin 10, (c j).Leaf),
        φ ((c ℓ.1).leafTest a b (mulMat h₀ (tenCopyMat a b ℓ.1)) ℓ.2)) -
        φ ((c j₀).leafTest a b (mulMat h₀ (tenCopyMat a b j₀)) ℓ₀) +
        ∑ k : Fin 10, φ (mulMat ((c j₀).leafTest a b (mulMat h₀ (tenCopyMat a b j₀)) ℓ₀)
          (tenCopyMat a b k))
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    have hterm : ∀ j : Fin 10,
        ∑ ℓ : (c' j).Leaf, φ ((c' j).leafTest a b (mulMat h₀ (tenCopyMat a b j)) ℓ) =
          (∑ ℓ : (c j).Leaf, φ ((c j).leafTest a b (mulMat h₀ (tenCopyMat a b j)) ℓ)) +
            if j = j₀ then
              (∑ k : Fin 10, φ (mulMat ((c j₀).leafTest a b (mulMat h₀ (tenCopyMat a b j₀)) ℓ₀)
                (tenCopyMat a b k))) -
                φ ((c j₀).leafTest a b (mulMat h₀ (tenCopyMat a b j₀)) ℓ₀)
            else 0 := fun j => by
      by_cases hj : j = j₀
      · subst hj
        have hT : c' j = (c j).splitLeaf ℓ₀ := by simp [c']
        rw [sum_leaf_congr a b hT _ φ, ih j (mulMat h₀ (tenCopyMat a b j)) ℓ₀, ite_eq_left rfl]
        ring
      · have hT : c' j = c j := by simp [c', hj]
        rw [sum_leaf_congr a b hT _ φ, ite_eq_right hj, add_zero]
    simp_rw [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    ring

end RecTree

end Percolation.Influence.LowerBound
