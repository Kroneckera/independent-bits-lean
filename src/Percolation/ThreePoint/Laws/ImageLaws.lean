/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.PushForward
public import PosetLaws.M3.Main
public import Percolation.Law.ImageLaws
public import Percolation.ThreePoint.Defs

/-!
# Image laws on three terminals

Outline: `GUIDE.md` §7.7. Source: the classification of the finite image laws on the poset `M₃`
(`PosetLaws.M3.finiteImageLaws_three`).

The partitions of three terminals form the poset `M₃`: the bottom `⊥`, the three pairwise
incomparable partitions `alone i`, and the top `⊤` (`setoidFinThreeOrderIso`). Transport along this
order isomorphism turns the classification of the laws of increasing functions of independent bits
with values in `M₃` into the following statements.

* `finiteImageLaws_fin_three`: the laws of increasing functions of independent bits with values in
  the partitions of three terminals form `cubicRegion`. This set is closed
  (`isClosed_cubicRegion`), so it is also the closure of these laws.
* `bondClosure_subset_cubicRegion`, `hyperLaws_subset_cubicRegion`: the laws of networks and their
  limits lie in `cubicRegion`.
* `mem_cubicRegion_iff_coords`: membership in coordinates. For a law with masses `o = μ ⊥`,
  `xᵢ = μ (alone i)` and `s = μ ⊤` of total mass one, the two inequalities read
  `x₀ x₁ + x₀ x₂ + x₁ x₂ ≤ o s` and `∏ (m + xᵢ) ≤ m ^ 2` with `m = max o s`. The second one is a
  bound for the isolation probabilities if `o ≥ s` (`isolProb_mul_le_sq`), and for the connection
  probabilities if `s ≥ o` (`connProb_mul_le_sq`).
-/

@[expose] public section

open Finset PosetLaws.Laws
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### The poset of partitions of three terminals -/

/-- The partition of three terminals named by a point of `M₃`. -/
def mkThreeToSetoid : Mk 3 → Setoid (Fin 3)
  | .bot => ⊥
  | .atom i => alone i
  | .top => ⊤

@[simp]
theorem mkThreeToSetoid_bot : mkThreeToSetoid .bot = ⊥ :=
  rfl

@[simp]
theorem mkThreeToSetoid_atom (i : Fin 3) : mkThreeToSetoid (.atom i) = alone i :=
  rfl

@[simp]
theorem mkThreeToSetoid_top : mkThreeToSetoid .top = ⊤ :=
  rfl

/-- The partitions of three terminals named by points of `M₃` are ordered as in `M₃`. -/
theorem mkThreeToSetoid_le_iff (x y : Mk 3) : mkThreeToSetoid x ≤ mkThreeToSetoid y ↔ x ≤ y := by
  have htb : ¬(⊤ : Setoid (Fin 3)) ≤ ⊥ := fun h =>
    absurd (h (trivial : (⊤ : Setoid (Fin 3)) 0 1)) (by decide : ¬(0 : Fin 3) = 1)
  cases x <;> cases y <;>
    simp [Mk.le_def, alone_le_alone_iff_fin_three, alone_fin_three_ne_bot, alone_fin_three_ne_top,
      htb]

/-- Every partition of three terminals is named by a point of `M₃`. -/
theorem mkThreeToSetoid_surjective : Function.Surjective mkThreeToSetoid := by
  intro π
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  exacts [⟨.bot, rfl⟩, ⟨.top, rfl⟩, ⟨.atom i, rfl⟩]

/-- **The partitions of three terminals form the poset `M₃`.** -/
noncomputable def setoidFinThreeOrderIso : Setoid (Fin 3) ≃o Mk 3 :=
  (OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff mkThreeToSetoid mkThreeToSetoid_le_iff)
    mkThreeToSetoid_surjective).symm

@[simp]
theorem setoidFinThreeOrderIso_symm_apply (x : Mk 3) :
    setoidFinThreeOrderIso.symm x = mkThreeToSetoid x :=
  rfl

@[simp]
theorem mkThreeToSetoid_setoidFinThreeOrderIso (π : Setoid (Fin 3)) :
    mkThreeToSetoid (setoidFinThreeOrderIso π) = π :=
  setoidFinThreeOrderIso.symm_apply_apply π

/-! ### The cubic region -/

/-- **Membership in `cubicRegion` in the coordinates of `M₃`.** -/
theorem comp_mkThreeToSetoid_mem_regionI_iff {μ : Setoid (Fin 3) → ℝ} :
    μ ∘ mkThreeToSetoid ∈ Mk.regionI 3 ↔ μ ∈ cubicRegion := by
  have hsum : ∑ v, (μ ∘ mkThreeToSetoid) v = ∑ π, μ π := by
    rw [Mk.sum_Mk3, sum_setoid_fin_three, Fin.sum_univ_three]
    simp only [Function.comp_apply, mkThreeToSetoid_bot, mkThreeToSetoid_atom, mkThreeToSetoid_top]
    ring
  have hnonneg : (∀ v, 0 ≤ (μ ∘ mkThreeToSetoid) v) ↔ ∀ π, 0 ≤ μ π :=
    (mkThreeToSetoid_surjective.forall (p := fun π => 0 ≤ μ π)).symm
  rw [Mk.regionI, Set.mem_ofPred_eq, simplex, Set.mem_ofPred_eq, hsum, hnonneg, Mk.H,
    Mk.e_two_three, sub_nonneg, and_assoc]
  rfl

/-- **The laws of increasing functions of independent bits** with values in the partitions of
three terminals form `cubicRegion`. -/
theorem finiteImageLaws_fin_three : finiteImageLaws (Setoid (Fin 3)) = cubicRegion := by
  ext μ
  rw [← comp_mkThreeToSetoid_mem_regionI_iff, ← PosetLaws.M3.finiteImageLaws_three]
  constructor
  · exact comp_orderIso_mem_finiteImageLaws setoidFinThreeOrderIso.symm
  · intro h
    simpa only [Function.comp_def, mkThreeToSetoid_setoidFinThreeOrderIso] using
      comp_orderIso_mem_finiteImageLaws setoidFinThreeOrderIso h

/-- The cubic region is closed. -/
theorem isClosed_cubicRegion : IsClosed cubicRegion := by
  have h : cubicRegion = (fun μ : Setoid (Fin 3) → ℝ => μ ∘ mkThreeToSetoid) ⁻¹' Mk.regionI 3 :=
    Set.ext fun _ => comp_mkThreeToSetoid_mem_regionI_iff.symm
  rw [h]
  exact (Mk.isClosed_regionI 3).preimage (continuous_pi fun _ => continuous_apply _)

/-- The closure of the laws of increasing functions of independent bits on three terminals is
`cubicRegion` as well. -/
theorem closure_finiteImageLaws_fin_three :
    closure (finiteImageLaws (Setoid (Fin 3))) = cubicRegion := by
  rw [finiteImageLaws_fin_three, isClosed_cubicRegion.closure_eq]

/-- The laws of hyperedge networks on three terminals lie in `cubicRegion`. -/
theorem hyperLaws_subset_cubicRegion : hyperLaws (Fin 3) ⊆ cubicRegion :=
  finiteImageLaws_fin_three ▸ hyperLaws_subset_finiteImageLaws (Fin 3)

/-- The closed law space of bond percolation on three terminals lies in `cubicRegion`. -/
theorem bondClosure_subset_cubicRegion : bondClosure (Fin 3) ⊆ cubicRegion :=
  closure_finiteImageLaws_fin_three ▸ bondClosure_subset_closure_finiteImageLaws (Fin 3)

/-- **Membership in `cubicRegion` in coordinates.** -/
theorem mem_cubicRegion_iff_coords {μ : Setoid (Fin 3) → ℝ} :
    μ ∈ cubicRegion ↔ 0 ≤ μ ⊥ ∧ 0 ≤ μ ⊤ ∧ (∀ i, 0 ≤ μ (alone i)) ∧
      μ ⊥ + μ ⊤ + (μ (alone 0) + μ (alone 1) + μ (alone 2)) = 1 ∧
      μ (alone 0) * μ (alone 1) + μ (alone 0) * μ (alone 2) + μ (alone 1) * μ (alone 2) ≤
        μ ⊥ * μ ⊤ ∧
      (max (μ ⊥) (μ ⊤) + μ (alone 0)) * (max (μ ⊥) (μ ⊤) + μ (alone 1)) *
        (max (μ ⊥) (μ ⊤) + μ (alone 2)) ≤ max (μ ⊥) (μ ⊤) ^ 2 := by
  have hnonneg : (∀ π, 0 ≤ μ π) ↔ 0 ≤ μ ⊥ ∧ 0 ≤ μ ⊤ ∧ ∀ i, 0 ≤ μ (alone i) := by
    refine ⟨fun h => ⟨h _, h _, fun i => h _⟩, fun ⟨h0, h1, h2⟩ π => ?_⟩
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    exacts [h0, h1, h2 i]
  rw [mem_cubicRegion_iff, hnonneg, sum_setoid_fin_three, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [and_assoc, add_assoc]

/-- **The isolation bound**: `I₀ I₁ I₂ ≤ o²` for a law of the cubic region if `⊥` is the heavier
extreme. -/
theorem isolProb_mul_le_sq {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ cubicRegion) (h : μ ⊤ ≤ μ ⊥) :
    isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤ μ ⊥ ^ 2 := by
  have hcub := (mem_cubicRegion_iff.1 hμ).2.2.2
  rwa [max_eq_left h, ← prod_isolProb_eq] at hcub

/-- **The connection bound**: `P₀₁ P₀₂ P₁₂ ≤ w²` for a law of the cubic region if `⊤` is the heavier
extreme. -/
theorem connProb_mul_le_sq {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ cubicRegion) (h : μ ⊥ ≤ μ ⊤) :
    connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 ≤ μ ⊤ ^ 2 := by
  have hcub := (mem_cubicRegion_iff.1 hμ).2.2.2
  rwa [max_eq_right h, ← prod_connProb_eq] at hcub

end Percolation
