/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Percolation.Elimination.TwoSet

/-!
# The blue cluster is associated

Colour the vertices of a set `A` red and the vertices of another set `N` red or blue, with fair
independent colours, and condition on the event that no open cluster contains a blue and a red
vertex. Then increasing functions of the cluster of the set `B` of all blue vertices are positively
correlated (`Network.sum_rootedWeight_mul_sum_rootedWeight_le`).

For a fixed colouring this is a theorem of van den Berg, Häggström and Kahn. Here the law is a
mixture over the colourings. The theorem on two root sets (`Network.twoRootSet_le`) compares two
colourings: the sets of the red vertices have as intersection and union the sets of the red
vertices that belong to the union and the intersection of the blue sets. This is the hypothesis of
the four functions theorem of Ahlswede and Daykin on the subsets of `N`.

Source: the chapter on the comparison of paths of the book *Monotone Functions of Independent
Bits*.
-/

@[expose] public section

open BernoulliCube Finset
open scoped FinsetFamily

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- `Network.sum_rootedWeight_mul_sum_rootedWeight_le` for nonnegative functions. -/
private theorem sum_rootedWeight_mul_sum_rootedWeight_le_of_nonneg {p : E → ℝ} (hp : IsBias p)
    (N A : Finset V) {f g : Finset V → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) :
    (∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) f) *
        ∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) g ≤
      (∑ B ∈ N.powerset, G.avoidProb p B (N \ B ∪ A)) *
        ∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) fun S => f S * g S := by
  have h := Finset.four_functions_theorem N
    (f₁ := fun B => G.rootedWeight p B (N \ B ∪ A) f)
    (f₂ := fun B => G.rootedWeight p B (N \ B ∪ A) g)
    (f₃ := fun B => G.avoidProb p B (N \ B ∪ A))
    (f₄ := fun B => G.rootedWeight p B (N \ B ∪ A) fun S => f S * g S)
    (fun B => G.rootedWeight_nonneg hp _ _ hf0) (fun B => G.rootedWeight_nonneg hp _ _ hg0)
    (fun B => G.avoidProb_nonneg hp _ _)
    (fun B => G.rootedWeight_nonneg hp _ _ fun S => mul_nonneg (hf0 S) (hg0 S))
    (fun B₁ _ B₂ _ => by
      have h := G.twoRootSet_le hp B₁ B₂ (N \ B₁ ∪ A) (N \ B₂ ∪ A) hf hg hf0 hg0
      rwa [← inter_union_distrib_right, ← sdiff_union_distrib, ← union_union_distrib_right,
        ← sdiff_inter_distrib_right, mul_comm (G.rootedWeight _ _ _ _) (G.avoidProb _ _ _)] at h)
    (𝒜 := N.powerset) (ℬ := N.powerset) subset_rfl subset_rfl
  have hinf : N.powerset ⊼ N.powerset = N.powerset := by simp
  rwa [hinf, powerset_sups_powerset_self] at h

/-- **The blue cluster is associated.** Let `f` and `g` be increasing functions of vertex sets.
Colour the vertices of `A` red, and choose a uniform random subset `B` of `N` as the set of the blue
vertices; the vertices of `N` outside `B` are red. Under the condition that no blue vertex is joined
to a red one, `f` and `g` of the cluster of `B` are positively correlated: with
`J_h(B) = E[h(C_B); B ≁ (N \ B) ∪ A]`,
`(∑_B J_f(B)) (∑_B J_g(B)) ≤ (∑_B J_1(B)) (∑_B J_{fg}(B))`. -/
theorem sum_rootedWeight_mul_sum_rootedWeight_le {p : E → ℝ} (hp : IsBias p) (N A : Finset V)
    {f g : Finset V → ℝ} (hf : Monotone f) (hg : Monotone g) :
    (∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) f) *
        ∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) g ≤
      (∑ B ∈ N.powerset, G.avoidProb p B (N \ B ∪ A)) *
        ∑ B ∈ N.powerset, G.rootedWeight p B (N \ B ∪ A) fun S => f S * g S := by
  -- the functions `f - f ∅` and `g - g ∅` are nonnegative
  have h := G.sum_rootedWeight_mul_sum_rootedWeight_le_of_nonneg hp N A
    (f := fun S => f S - f ∅) (g := fun S => g S - g ∅)
    (fun _ _ h => sub_le_sub_right (hf h) _) (fun _ _ h => sub_le_sub_right (hg h) _)
    (fun S => sub_nonneg.2 (hf (empty_subset S))) fun S => sub_nonneg.2 (hg (empty_subset S))
  have hfg (B T : Finset V) : G.rootedWeight p B T (fun S => (f S - f ∅) * (g S - g ∅)) =
      G.rootedWeight p B T (fun S => f S * g S) - g ∅ * G.rootedWeight p B T f -
        f ∅ * G.rootedWeight p B T g + f ∅ * g ∅ * G.avoidProb p B T := by
    simp only [rootedWeight_apply, avoidProb_apply, ← bernExp_const_mul, ← bernExp_sub,
      ← bernExp_add]
    refine bernExp_congr p fun ω => ?_
    split_ifs <;> ring
  simp only [hfg, rootedWeight_sub, rootedWeight_const, sum_add_distrib, sum_sub_distrib,
    ← mul_sum] at h
  linarith

end Percolation.Network
