/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Algebra
public import Percolation.Law.Separation
public import Percolation.Law.TransformClasses
public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Entropy.Cascade
public import Percolation.Tools.Analysis.LogCorner
public import Tarski.RealAlgebraicGeometry.Semialgebraic.FiniteType

/-!
# Bond laws are not semialgebraic

Outline: `GUIDE.md` §10.8. Catalog:
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4, Theorem 6.2, part 1.

* **Bond percolation is not semialgebraic** (`not_isSemialgebraicSet_of_bondLaws_subset`): for at
  least three terminals no set `X` between the laws of finite bond networks and their closure is
  semialgebraic, even with real parameters. The proof uses the entropy bound
  `v ≤ 4 δ log (1 / δ)` (`rootCov_le_four_negMulLog`) and the failure of the coefficient `c < 2`
  (`exists_mem_bondLaws_rootCov_gt`).

  For three terminals, the image `E` of `X` under `μ ↦ (δ, τ) = (μ (alone 0), rootCov μ 0 1 2)` is
  semialgebraic (Tarski–Seidenberg). Bond laws with `τ > L δ > 0` exist for every `L`, and
  `τ ≤ 4 δ log (1 / δ)` on `E`. So the supremum `m_L` of the section of `E` at their `δ_L`
  satisfies `L < m_L / δ_L ≤ 4 log (1 / δ_L)`, which is impossible for a semialgebraic set
  (`not_isSemialgebraic_of_isLUB_section`). More terminals reduce to three through an embedding
  `Fin 3 ↪ T`: `lawMap` and `lawComap` carry the sandwich, and `lawMap` is linear.

The site laws of three terminals, in contrast, are semialgebraic
(`isSemialgebraicSet_siteLaws_fin_three`, `Percolation/Undecidability/Decidable/SiteThree.lean`).

Source: the entropy envelope of the three-terminal bond laws, statement `nonsemialgebraic`; the
proof here replaces the fans of the source by `exists_mem_bondLaws_rootCov_gt` and the vertical
sections by the image in the plane.
-/

@[expose] public section

open MvPolynomial Filter Topology Set
open scoped Percolation.Partitions

namespace Percolation

/-! ### Polynomial expressions of laws -/

/-- Preimages of semialgebraic sets of laws under `lawMap f` are semialgebraic: the image law is
linear in the masses. -/
theorem _root_.IsSemialgebraicSet.preimage_lawMap {R : Type*} [CommRing R] [Algebra R ℝ]
    {T T' : Type*} [Finite T] (f : T → T') {X : Set (Setoid T' → ℝ)}
    (hX : IsSemialgebraicSet R X) : IsSemialgebraicSet R (lawMap f ⁻¹' X) := by
  classical
  set p : Setoid T' → MvPolynomial (Setoid T) R := fun π =>
    ∑ σ : Setoid T, if σ.map f = π then MvPolynomial.X σ else 0 with hp
  have hl : lawMap f = fun μ : Setoid T → ℝ => fun π => aeval μ (p π) := by
    funext μ π
    simp only [lawMap_apply, hp, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  rw [hl]
  exact hX.preimage_aeval p

/-- The image of a semialgebraic set of laws of three terminals in the plane of the defect
`μ (alone 0)` and the root covariance `rootCov μ 0 1 2` is semialgebraic (Tarski–Seidenberg). -/
theorem _root_.IsSemialgebraicSet.isSemialgebraic_image_alone_rootCov {R : Type*} [CommRing R]
    [Algebra R ℝ] {X : Set (Setoid (Fin 3) → ℝ)} (hX : IsSemialgebraicSet R X) :
    IsSemialgebraic R ((fun μ : Setoid (Fin 3) → ℝ => ![μ (alone 0), rootCov μ 0 1 2]) '' X) := by
  have hg : (fun μ : Setoid (Fin 3) → ℝ => ![μ (alone 0), rootCov μ 0 1 2]) =
      fun μ : Setoid (Fin 3) → ℝ => fun j : Fin 2 => aeval μ
        (![MvPolynomial.X (alone 0),
          MvPolynomial.X ⊤ - (MvPolynomial.X ⊤ + MvPolynomial.X (alone 2)) *
            (MvPolynomial.X ⊤ + MvPolynomial.X (alone 1))] j :
          MvPolynomial (Setoid (Fin 3)) R) := by
    funext μ j
    fin_cases j <;> simp [rootCov_fin_three, map_sub, map_add, map_mul]
  rw [hg]
  exact isSemialgebraicSet_fin_iff.1 (hX.image_aeval _)

/-! ### Three terminals -/

/-- From the failure of the coefficient `c < 2`, with `c = 0`: for every `C` some bond law of three
terminals has `0 < δ` and `C δ < rootCov`, where `δ = μ (alone 0)`. -/
private theorem exists_bondLaws_mul_lt_rootCov (C : ℝ) :
    ∃ μ ∈ bondLaws (Fin 3), 0 < μ (alone 0) ∧ C * μ (alone 0) < rootCov μ 0 1 2 := by
  obtain ⟨μ, hμ, hpos, hlt⟩ := exists_mem_bondLaws_rootCov_gt (c := 0) (by norm_num) C
  refine ⟨μ, hμ, hpos, ?_⟩
  rw [zero_mul, add_zero, mul_comm] at hlt
  exact hlt

/-- **Bond laws of three terminals are not semialgebraic**: no set between the laws of finite bond
networks on three terminals and their closure is semialgebraic, even with real parameters. -/
theorem not_isSemialgebraicSet_fin_three {X : Set (Setoid (Fin 3) → ℝ)}
    (h₁ : bondLaws (Fin 3) ⊆ X) (h₂ : X ⊆ bondClosure (Fin 3)) : ¬IsSemialgebraicSet ℝ X := by
  intro hX
  set E := (fun μ : Setoid (Fin 3) → ℝ => ![μ (alone 0), rootCov μ 0 1 2]) '' X
  choose μ hμ hμ0 hμcov using fun L : ℕ => exists_bondLaws_mul_lt_rootCov L
  set δ : ℕ → ℝ := fun L => μ L (alone 0)
  set S : ℕ → Set ℝ := fun L => {τ | ![δ L, τ] ∈ E}
  -- `τ ≤ 4 δ log (1 / δ)` on the section of `E` at `δ L`
  have hle : ∀ L, ∀ τ ∈ S L, τ ≤ 4 * (δ L * Real.log (δ L)⁻¹) := by
    rintro L τ ⟨ν, hν, hντ⟩
    rw [← show ν (alone 0) = δ L from congrFun hντ 0, ← show rootCov ν 0 1 2 = τ from
      congrFun hντ 1, Real.log_inv, mul_neg, ← neg_mul]
    exact rootCov_le_four_negMulLog (h₂ hν) (by decide) (by decide) (by decide)
  have hmem : ∀ L, rootCov (μ L) 0 1 2 ∈ S L := fun L => ⟨μ L, h₁ (hμ L), rfl⟩
  have hbdd : ∀ L, BddAbove (S L) := fun L => ⟨_, hle L⟩
  refine not_isSemialgebraic_of_isLUB_section four_pos hμ0
    (fun L => isLUB_csSup ⟨_, hmem L⟩ (hbdd L)) (tendsto_atTop_mono (fun L => ?_)
      tendsto_natCast_atTop_atTop) (fun L => csSup_le ⟨_, hmem L⟩ (hle L))
        hX.isSemialgebraic_image_alone_rootCov
  rw [le_div_iff₀ (hμ0 L)]
  exact (hμcov L).le.trans (le_csSup (hbdd L) (hmem L))

/-! ### Any number of terminals -/

/-- **Bond percolation is not semialgebraic** (Theorem 6.2, part 1): for at least three terminals
no set between the laws of finite bond networks and their closure is semialgebraic, even with real
parameters. -/
theorem not_isSemialgebraicSet_of_bondLaws_subset {T : Type*} [Finite T] (hT : 3 ≤ Nat.card T)
    {X : Set (Setoid T → ℝ)} (h₁ : bondLaws T ⊆ X) (h₂ : X ⊆ bondClosure T) :
    ¬IsSemialgebraicSet ℝ X := fun hX => by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  refine not_isSemialgebraicSet_fin_three (X := lawMap ι ⁻¹' X)
    (fun μ hμ => h₁ (lawMap_mem_bondLaws ι hμ)) (fun μ hμ => ?_) (hX.preimage_lawMap ι)
  rw [← lawComap_lawMap ι.injective μ]
  exact lawComap_mem_bondClosure ι (h₂ hμ)

/-- The laws of finite bond networks on at least three terminals are not semialgebraic. -/
theorem not_isSemialgebraicSet_bondLaws {T : Type*} [Finite T] (hT : 3 ≤ Nat.card T) :
    ¬IsSemialgebraicSet ℝ (bondLaws T) :=
  not_isSemialgebraicSet_of_bondLaws_subset hT subset_rfl subset_closure

/-- The closed law space of bond networks on at least three terminals is not semialgebraic. -/
theorem not_isSemialgebraicSet_bondClosure {T : Type*} [Finite T] (hT : 3 ≤ Nat.card T) :
    ¬IsSemialgebraicSet ℝ (bondClosure T) :=
  not_isSemialgebraicSet_of_bondLaws_subset hT subset_closure subset_rfl

end Percolation
