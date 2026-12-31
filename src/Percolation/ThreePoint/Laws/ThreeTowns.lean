/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.ThreeColors
public import Percolation.ThreePoint.Laws.ImageLaws

/-!
# Three towns: the two product bounds and Sahi's inequality

Let `μ` be the law of the partition of three terminals in a network with independent hyperedges of
any size. Let `o = μ ⊥` be the probability that no two terminals are connected, `w = μ ⊤` the
probability that all are, `Iᵢ` the isolation probabilities and `P_{jk}` the connection
probabilities. Statements in words:
* `I₀ I₁ I₂ ≤ o²` if `o ≥ w`, and `P₀₁ P₀₂ P₁₂ ≤ w²` if `w ≥ o`
  (`isolProb_mul_le_sq_of_mem_hyperLaws`, `connProb_mul_le_sq_of_mem_hyperLaws`);
* Sahi's functional is nonnegative for every three increasing events that depend only on the
  partition of the three terminals (`sahiThree_nonneg_of_mem_hyperLaws`), in particular for the
  events "terminal `i` is connected to another terminal" and for the events "the two terminals
  other than `i` are connected" (`sahiThree_joined_nonneg`, `sahiThree_conn_nonneg`);
* in the isolation probabilities the first of these two inequalities is
  `I₀ I₁ + I₀ I₂ + I₁ I₂ + I₀ I₁ I₂ ≤ o (1 + I₀ + I₁ + I₂)`
  (`isolProb_add_le_of_mem_hyperLaws`).

All statements are proved for the laws in `cubicRegion`, that is, for all laws of increasing
functions of independent bits with values in the partitions of three terminals and for their limits.
The mathematics is in *Monotone Functions of Independent Bits*, the chapters on five values and on
three functions.
-/

@[expose] public section

open Finset PosetLaws.Laws PosetLaws.Sahi
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {μ : Setoid (Fin 3) → ℝ}

/-! ### The product bounds -/

/-- **The isolation bound for networks**: `I₀ I₁ I₂ ≤ o²` if `o ≥ w`. -/
theorem isolProb_mul_le_sq_of_mem_hyperLaws (hμ : μ ∈ hyperLaws (Fin 3)) (h : μ ⊤ ≤ μ ⊥) :
    isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤ μ ⊥ ^ 2 :=
  isolProb_mul_le_sq (hyperLaws_subset_cubicRegion hμ) h

/-- **The connection bound for networks**: `P₀₁ P₀₂ P₁₂ ≤ w²` if `w ≥ o`. -/
theorem connProb_mul_le_sq_of_mem_hyperLaws (hμ : μ ∈ hyperLaws (Fin 3)) (h : μ ⊥ ≤ μ ⊤) :
    connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 ≤ μ ⊤ ^ 2 :=
  connProb_mul_le_sq (hyperLaws_subset_cubicRegion hμ) h

/-! ### Sahi's inequality -/

/-- **Sahi's inequality on three terminals**: under a law in `cubicRegion` it holds for every three
increasing events. -/
theorem sahiThree_nonneg_of_mem_cubicRegion (hμ : μ ∈ cubicRegion) {A B C : Set (Setoid (Fin 3))}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    0 ≤ sahiThree μ (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  rw [← comp_mkThreeToSetoid_mem_regionI_iff, ← PosetLaws.M3.closure_finiteImageLaws_three] at hμ
  have hup : ∀ {S : Set (Setoid (Fin 3))}, IsUpperSet S → IsUpperSet (mkThreeToSetoid ⁻¹' S) :=
    fun hS => hS.preimage fun x y h => (mkThreeToSetoid_le_iff x y).2 h
  have hmean : ∀ F : Setoid (Fin 3) → ℝ, mean (μ ∘ mkThreeToSetoid) (F ∘ mkThreeToSetoid) =
      mean μ F := fun F =>
    setoidFinThreeOrderIso.symm.toEquiv.sum_comp fun π => μ π * F π
  have key := sahiThree_indicator_nonneg_of_mem_closure hμ (hup hA) (hup hB) (hup hC)
  have hind : ∀ S : Set (Setoid (Fin 3)), (mkThreeToSetoid ⁻¹' S).indicator (1 : Mk 3 → ℝ) =
      S.indicator 1 ∘ mkThreeToSetoid := fun S => rfl
  simpa only [hind, sahiThree, ← Pi.mul_comp, hmean] using key

/-- **Sahi's inequality for three towns in a network**: it holds for every three increasing events
that depend only on the partition of the three terminals. -/
theorem sahiThree_nonneg_of_mem_hyperLaws (hμ : μ ∈ hyperLaws (Fin 3))
    {A B C : Set (Setoid (Fin 3))} (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    0 ≤ sahiThree μ (A.indicator 1) (B.indicator 1) (C.indicator 1) :=
  sahiThree_nonneg_of_mem_cubicRegion (hyperLaws_subset_cubicRegion hμ) hA hB hC

/-- **Three towns that are not isolated**: `E₃(T₀, T₁, T₂) ≥ 0`, where `Tᵢ` says that the terminal
`i` is connected to at least one of the other two. -/
theorem sahiThree_joined_nonneg (hμ : μ ∈ hyperLaws (Fin 3)) :
    0 ≤ sahiThree μ ({π | ∃ j ≠ 0, π 0 j}.indicator 1) ({π | ∃ j ≠ 1, π 1 j}.indicator 1)
      ({π | ∃ j ≠ 2, π 2 j}.indicator 1) :=
  have h : ∀ i : Fin 3, IsUpperSet {π : Setoid (Fin 3) | ∃ j ≠ i, π i j} :=
    fun _ _ _ hle ⟨j, hj, hij⟩ => ⟨j, hj, hle hij⟩
  sahiThree_nonneg_of_mem_hyperLaws hμ (h 0) (h 1) (h 2)

/-- **Three connected pairs**: `E₃(J₀, J₁, J₂) ≥ 0`, where `Jᵢ` says that the two terminals other
than `i` are connected. -/
theorem sahiThree_conn_nonneg (hμ : μ ∈ hyperLaws (Fin 3)) :
    0 ≤ sahiThree μ ({π | π 1 2}.indicator 1) ({π | π 0 2}.indicator 1)
      ({π | π 0 1}.indicator 1) :=
  have h : ∀ i j : Fin 3, IsUpperSet {π : Setoid (Fin 3) | π i j} := fun _ _ _ _ hle hij => hle hij
  sahiThree_nonneg_of_mem_hyperLaws hμ (h 1 2) (h 0 2) (h 0 1)

/-- **The isolation probabilities**:
`I₀ I₁ + I₀ I₂ + I₁ I₂ + I₀ I₁ I₂ ≤ o (1 + I₀ + I₁ + I₂)` for a law in `cubicRegion`. -/
theorem isolProb_add_le_of_mem_cubicRegion (hμ : μ ∈ cubicRegion) :
    isolProb μ 0 * isolProb μ 1 + isolProb μ 0 * isolProb μ 2 + isolProb μ 1 * isolProb μ 2 +
        isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤
      μ ⊥ * (1 + isolProb μ 0 + isolProb μ 1 + isolProb μ 2) := by
  rw [← comp_mkThreeToSetoid_mem_regionI_iff, ← PosetLaws.M3.closure_finiteImageLaws_three] at hμ
  have h1 := (PosetLaws.Laws.closure_finiteImageLaws_subset_simplex hμ).2
  have h2 := (mul_H_nonneg hμ).trans (mul_H_le_sahiThree_avoid hμ)
  rw [sahiThree_avoid h1 (by decide) (by decide) (by decide), Mk.H, Mk.e_two_three,
    Mk.e_three_three] at h2
  rw [Mk.sum_Mk3] at h1
  simp only [Function.comp_apply, mkThreeToSetoid_bot, mkThreeToSetoid_atom,
    mkThreeToSetoid_top] at h1 h2
  rw [isolProb_fin_three, isolProb_fin_three, isolProb_fin_three]
  linear_combination h2 + μ ⊥ * (1 + μ ⊥) * h1

/-- **The isolation probabilities of three towns in a network**:
`I₀ I₁ + I₀ I₂ + I₁ I₂ + I₀ I₁ I₂ ≤ o (1 + I₀ + I₁ + I₂)`. -/
theorem isolProb_add_le_of_mem_hyperLaws (hμ : μ ∈ hyperLaws (Fin 3)) :
    isolProb μ 0 * isolProb μ 1 + isolProb μ 0 * isolProb μ 2 + isolProb μ 1 * isolProb μ 2 +
        isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤
      μ ⊥ * (1 + isolProb μ 0 + isolProb μ 1 + isolProb μ 2) :=
  isolProb_add_le_of_mem_cubicRegion (hyperLaws_subset_cubicRegion hμ)

end Percolation
