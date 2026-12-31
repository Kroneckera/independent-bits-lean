/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# Series composition of three-terminal laws

Outline: `GUIDE.md` §7.6.

A law on the partitions of `Fin 3` is read with the root `0`. Its defect is `δ = μ (alone 0)`, its
root covariance is `v = rootCov μ 0 1 2`, and `p = P(0 ∼ 1)`, `q = P(0 ∼ 2)`.

* `lawSeries μ ν` glues the terminal `2` of `μ` to the terminal `1` of `ν`, which becomes a hidden
  vertex, and the two roots; the new terminals are `0`, `1` of `μ` and `2` of `ν`. It is built from
  `lawMap`, `lawJoin` and `lawComap`, so it keeps `bondLaws (Fin 3)` (`lawSeries_mem_bondLaws`).
* `lawSeries_alone_zero`, `rootCov_lawSeries`: `δ = δ₁ δ₂` and
  `v = v₁ δ₂ + v₂ δ₁ - q₁ p₂ δ₁ δ₂`; `connProb_lawSeries_zero_one`, `connProb_lawSeries_zero_two`:
  `p = p₁ + δ₁ p₂` and `q = q₂ + δ₂ q₁`.
* `twoEdgeLaw a b`: an edge `{1, 2}` of probability `a` and an edge `{0, 2}` of probability `b`.
* `seriesPow μ n`: `n + 1` copies of `μ` in series. With `K = v / δ` one has
  `K (seriesPow μ n) ≥ (n + 1) K (μ) - n` (`rootCov_seriesPow_ge`). For copies of two edges the
  covariance is computed exactly (`rootCov_seriesPow_twoEdgeLaw`).

The source is the series concatenation lemma for the entropy constant of three-terminal laws.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The series composition -/

/-- The partition of the series composition for the partitions `σ` of the first and `τ` of the
second law: `σ` lives on the points `0, 1, 2` and `τ` on the points `0, 2, 3` of `Fin 4`, and the
result is read on `0, 1, 3`. -/
def seriesPartition (σ τ : Setoid (Fin 3)) : Setoid (Fin 3) :=
  (σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 2, 3] : Fin 3 → Fin 4)).comap
    (![0, 1, 3] : Fin 3 → Fin 4)

/-- **Series composition** of two laws on three terminals with the root `0`: the terminal `2` of `μ`
and the terminal `1` of `ν` are glued to a hidden vertex, and the roots are glued. -/
noncomputable def lawSeries (μ ν : Setoid (Fin 3) → ℝ) : Setoid (Fin 3) → ℝ :=
  lawComap (![0, 1, 3] : Fin 3 → Fin 4)
    (lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ) (lawMap (![0, 2, 3] : Fin 3 → Fin 4) ν))

/-- Means under a series composition. -/
theorem sum_lawSeries_mul (μ ν φ : Setoid (Fin 3) → ℝ) :
    ∑ π, lawSeries μ ν π * φ π = ∑ σ, ∑ τ, μ σ * ν τ * φ (seriesPartition σ τ) := by
  rw [lawSeries, sum_lawComap_mul, sum_lawJoin_mul]
  simp only [← Finset.mul_sum, mul_assoc, sum_lawMap_mul]
  simp only [seriesPartition, Finset.mul_sum]

/-- The probability of an event under a series composition. -/
theorem lawProb_lawSeries (μ ν : Setoid (Fin 3) → ℝ) (A : Set (Setoid (Fin 3))) :
    lawProb (lawSeries μ ν) A =
      ∑ σ, ∑ τ, μ σ * ν τ * A.indicator 1 (seriesPartition σ τ) := by
  rw [lawProb_eq_sum_mul, sum_lawSeries_mul]

/-- The total mass of a series composition. -/
theorem sum_lawSeries (μ ν : Setoid (Fin 3) → ℝ) :
    ∑ π, lawSeries μ ν π = (∑ π, μ π) * ∑ π, ν π := by
  have h := sum_lawSeries_mul μ ν (fun _ => 1)
  simp only [mul_one] at h
  rw [h, Finset.sum_mul_sum]

/-- A series composition of laws of bond networks is the law of a bond network. -/
theorem lawSeries_mem_bondLaws {μ ν : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondLaws (Fin 3))
    (hν : ν ∈ bondLaws (Fin 3)) : lawSeries μ ν ∈ bondLaws (Fin 3) :=
  lawComap_mem_bondLaws _
    (lawJoin_mem_bondLaws (lawMap_mem_bondLaws _ hμ) (lawMap_mem_bondLaws _ hν))

/-! ### The three relations of the series partition -/

/-- Every partition of `Fin 3` is a block. -/
private theorem exists_block_eq (σ : Setoid (Fin 3)) : ∃ S : Set (Fin 3), σ = Setoid.block S := by
  rcases setoid_fin_three_cases σ with h | h | ⟨i, h⟩
  · exact ⟨∅, by rw [h, Setoid.block_empty]⟩
  · exact ⟨Set.univ, by rw [h, Setoid.block_univ]⟩
  · exact ⟨{i}ᶜ, h⟩

/-- Membership in the image of a set under `![0, 1, 2]`. -/
private theorem mem_image_f_three (S : Set (Fin 3)) (k : Fin 4) :
    k ∈ (![0, 1, 2] : Fin 3 → Fin 4) '' S ↔
      (k = 0 ∧ 0 ∈ S) ∨ (k = 1 ∧ 1 ∈ S) ∨ (k = 2 ∧ 2 ∈ S) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    fin_cases x <;> simp_all
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [⟨0, h, rfl⟩, ⟨1, h, rfl⟩, ⟨2, h, rfl⟩]

/-- Membership in the image of a set under `![0, 2, 3]`. -/
private theorem mem_image_g_three (S : Set (Fin 3)) (k : Fin 4) :
    k ∈ (![0, 2, 3] : Fin 3 → Fin 4) '' S ↔
      (k = 0 ∧ 0 ∈ S) ∨ (k = 2 ∧ 1 ∈ S) ∨ (k = 3 ∧ 2 ∈ S) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    fin_cases x <;> simp_all
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [⟨0, h, rfl⟩, ⟨1, h, rfl⟩, ⟨2, h, rfl⟩]

/-- The two images meet exactly when `0` or `2` is shared. -/
private theorem nonempty_inter_image_three (S S' : Set (Fin 3)) :
    ((![0, 1, 2] : Fin 3 → Fin 4) '' S ∩ (![0, 2, 3] : Fin 3 → Fin 4) '' S').Nonempty ↔
      (0 ∈ S ∧ 0 ∈ S') ∨ (2 ∈ S ∧ 1 ∈ S') := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    rw [mem_image_f_three] at hk1
    rw [mem_image_g_three] at hk2
    rcases hk1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hk2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      first
      | exact Or.inl ⟨h1, h3⟩
      | exact Or.inr ⟨h1, h3⟩
      | exact absurd h2 (by decide)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, ⟨0, h1, rfl⟩, ⟨0, h2, rfl⟩⟩
    · exact ⟨2, ⟨2, h1, rfl⟩, ⟨1, h2, rfl⟩⟩

/-- The series partition of two blocks is the join of the blocks of the images. -/
private theorem seriesPartition_block (S S' : Set (Fin 3)) (x y : Fin 3) :
    seriesPartition (Setoid.block S) (Setoid.block S') x y ↔
      (Setoid.block ((![0, 1, 2] : Fin 3 → Fin 4) '' S) ⊔
        Setoid.block ((![0, 2, 3] : Fin 3 → Fin 4) '' S'))
        ((![0, 1, 3] : Fin 3 → Fin 4) x) ((![0, 1, 3] : Fin 3 → Fin 4) y) := by
  rw [seriesPartition, Setoid.comap_rel, Setoid.map_block, Setoid.map_block]

/-- `0 ∼ 1` after the composition: in the first law, or `1 ∼ 2` in the first law and `0 ∼ 1` in the
second. -/
theorem seriesPartition_rel_zero_one (σ τ : Setoid (Fin 3)) :
    seriesPartition σ τ 0 1 ↔ σ 0 1 ∨ σ 1 2 ∧ τ 0 1 := by
  obtain ⟨S, rfl⟩ := exists_block_eq σ
  obtain ⟨S', rfl⟩ := exists_block_eq τ
  have e0 : (![0, 1, 3] : Fin 3 → Fin 4) 0 = 0 := rfl
  have e1 : (![0, 1, 3] : Fin 3 → Fin 4) 1 = 1 := rfl
  rw [seriesPartition_block, Setoid.block_sup_block_rel_iff, nonempty_inter_image_three, e0, e1]
  simp [-Set.mem_image, Setoid.block_rel, mem_image_f_three, mem_image_g_three, Set.mem_union]
  tauto

/-- `0 ∼ 2` after the composition. -/
theorem seriesPartition_rel_zero_two (σ τ : Setoid (Fin 3)) :
    seriesPartition σ τ 0 2 ↔ τ 0 2 ∨ τ 1 2 ∧ σ 0 2 := by
  obtain ⟨S, rfl⟩ := exists_block_eq σ
  obtain ⟨S', rfl⟩ := exists_block_eq τ
  have e0 : (![0, 1, 3] : Fin 3 → Fin 4) 0 = 0 := rfl
  have e2 : (![0, 1, 3] : Fin 3 → Fin 4) 2 = 3 := rfl
  rw [seriesPartition_block, Setoid.block_sup_block_rel_iff, nonempty_inter_image_three, e0, e2]
  simp [-Set.mem_image, Setoid.block_rel, mem_image_f_three, mem_image_g_three, Set.mem_union]
  tauto

/-- `1 ∼ 2` after the composition. -/
theorem seriesPartition_rel_one_two (σ τ : Setoid (Fin 3)) :
    seriesPartition σ τ 1 2 ↔ σ 1 2 ∧ τ 1 2 ∨ σ 0 1 ∧ τ 0 2 := by
  obtain ⟨S, rfl⟩ := exists_block_eq σ
  obtain ⟨S', rfl⟩ := exists_block_eq τ
  have e1 : (![0, 1, 3] : Fin 3 → Fin 4) 1 = 1 := rfl
  have e2 : (![0, 1, 3] : Fin 3 → Fin 4) 2 = 3 := rfl
  rw [seriesPartition_block, Setoid.block_sup_block_rel_iff, nonempty_inter_image_three, e1, e2]
  simp [-Set.mem_image, Setoid.block_rel, mem_image_f_three, mem_image_g_three, Set.mem_union]
  tauto

/-! ### The masses of a series composition -/

/-- `P(0 ∼ 1)` in terms of the masses. -/
theorem connProb_zero_one (μ : Setoid (Fin 3) → ℝ) : connProb μ 0 1 = μ ⊤ + μ (alone 2) :=
  connProb_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

/-- `P(0 ∼ 2)` in terms of the masses. -/
theorem connProb_zero_two (μ : Setoid (Fin 3) → ℝ) : connProb μ 0 2 = μ ⊤ + μ (alone 1) :=
  connProb_fin_three μ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)

section Masses

variable (μ ν : Setoid (Fin 3) → ℝ)

/-- The series partition is `alone 0` exactly when `1 ∼ 2` and not `0 ∼ 1`. -/
private theorem seriesPartition_eq_alone_zero_iff (σ τ : Setoid (Fin 3)) :
    seriesPartition σ τ = alone 0 ↔
      (σ 1 2 ∧ τ 1 2 ∨ σ 0 1 ∧ τ 0 2) ∧ ¬(σ 0 1 ∨ σ 1 2 ∧ τ 0 1) := by
  rw [setoid_fin_three_eq_alone_iff (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    seriesPartition_rel_one_two, seriesPartition_rel_zero_one]

/-- The series partition is `⊤` exactly when `0 ∼ 1` and `0 ∼ 2`. -/
private theorem seriesPartition_eq_top_iff (σ τ : Setoid (Fin 3)) :
    seriesPartition σ τ = ⊤ ↔
      (σ 0 1 ∨ σ 1 2 ∧ τ 0 1) ∧ (τ 0 2 ∨ τ 1 2 ∧ σ 0 2) := by
  rw [setoid_fin_three_eq_top_iff (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    seriesPartition_rel_zero_one, seriesPartition_rel_zero_two]

/-- **The defect is multiplicative** under series composition. -/
theorem lawSeries_alone_zero : lawSeries μ ν (alone 0) = μ (alone 0) * ν (alone 0) := by
  classical
  rw [← lawProb_singleton (lawSeries μ ν) (alone 0), lawProb_lawSeries]
  simp [Set.indicator_apply, seriesPartition_eq_alone_zero_iff, sum_setoid_fin_three,
    Fin.sum_univ_three, Setoid.top_def]

/-- The mass of `⊤` under a series composition. -/
theorem lawSeries_top : lawSeries μ ν ⊤ = μ ⊤ * (ν ⊤ + ν (alone 1) + ν (alone 0)) +
    μ (alone 0) * ν ⊤ + μ (alone 2) * (ν ⊤ + ν (alone 1)) := by
  classical
  rw [← lawProb_singleton (lawSeries μ ν) ⊤, lawProb_lawSeries]
  simp [Set.indicator_apply, seriesPartition_eq_top_iff, sum_setoid_fin_three,
    Fin.sum_univ_three, Setoid.top_def]
  ring

variable {μ ν}

/-- `p = p₁ + δ₁ p₂` for a series composition of probability laws. -/
theorem connProb_lawSeries_zero_one (hν : ∑ π, ν π = 1) :
    connProb (lawSeries μ ν) 0 1 = connProb μ 0 1 + μ (alone 0) * connProb ν 0 1 := by
  classical
  have hν' := hν
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hν'
  rw [connProb_def (lawSeries μ ν) 0 1, lawProb_lawSeries, connProb_zero_one μ,
    connProb_zero_one ν]
  simp only [Fin.isValue, Set.indicator_apply, Set.mem_ofPred_eq, seriesPartition_rel_zero_one,
    Pi.one_apply, mul_ite, mul_one, mul_zero, sum_setoid_fin_three, Setoid.ker_def, zero_ne_one,
    and_false, or_false, Setoid.top_def, Pi.top_apply, «Prop».top_eq_true, and_true, alone_rel,
    ne_eq, false_or, Fin.sum_univ_three, not_true_eq_false, one_ne_zero, not_false_eq_true,
    Fin.reduceEq, and_self, ↓reduceIte, or_self, add_zero, or_true, zero_add]
  have h := congrArg (fun x => (μ ⊤ + μ (alone 2)) * x) hν'
  linarith

/-- `q = q₂ + δ₂ q₁` for a series composition of probability laws. -/
theorem connProb_lawSeries_zero_two (hμ : ∑ π, μ π = 1) :
    connProb (lawSeries μ ν) 0 2 = connProb ν 0 2 + ν (alone 0) * connProb μ 0 2 := by
  classical
  have hμ' := hμ
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hμ'
  rw [connProb_def (lawSeries μ ν) 0 2, lawProb_lawSeries, connProb_zero_two ν,
    connProb_zero_two μ]
  simp only [Fin.isValue, Set.indicator_apply, Set.mem_ofPred_eq, seriesPartition_rel_zero_two,
    Pi.one_apply, mul_ite, mul_one, mul_zero, sum_setoid_fin_three, Setoid.ker_def, Fin.reduceEq,
    false_and, or_self, ↓reduceIte, Setoid.top_def, Pi.top_apply, «Prop».top_eq_true, true_and,
    true_or, alone_rel, ne_eq, false_or, Fin.sum_univ_three, not_true_eq_false, not_false_eq_true,
    and_true, one_ne_zero, and_self, zero_ne_one, or_false, and_false, add_zero, zero_add]
  have h := congrArg (fun x => (ν ⊤ + ν (alone 1)) * x) hμ'
  linarith

/-- **The root covariance of a series composition** (the series concatenation lemma):
`v = v₁ δ₂ + v₂ δ₁ - q₁ p₂ δ₁ δ₂`. In terms of `K = v / δ` this is `K = K₁ + K₂ - q₁ p₂`. -/
theorem rootCov_lawSeries (hμ : ∑ π, μ π = 1) (hν : ∑ π, ν π = 1) :
    rootCov (lawSeries μ ν) 0 1 2 = rootCov μ 0 1 2 * ν (alone 0) +
      rootCov ν 0 1 2 * μ (alone 0) -
        connProb μ 0 2 * connProb ν 0 1 * μ (alone 0) * ν (alone 0) := by
  rw [rootCov, rootCov, rootCov, connProb_lawSeries_zero_one hν, connProb_lawSeries_zero_two hμ,
    lawSeries_top, connProb_zero_one, connProb_zero_one, connProb_zero_two, connProb_zero_two]
  ring

end Masses

/-! ### Two edges -/

/-- The law of an edge `{1, 2}` of probability `a` and an edge `{0, 2}` of probability `b`. -/
noncomputable def twoEdgeLaw (a b : ℝ) : Setoid (Fin 3) → ℝ :=
  lawJoin (hyperedgeLaw {1, 2} a) (hyperedgeLaw {0, 2} b)

section TwoEdge

variable {a b : ℝ}

/-- The law of two edges is the law of a bond network. -/
theorem twoEdgeLaw_mem_bondLaws (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    twoEdgeLaw a b ∈ bondLaws (Fin 3) :=
  lawJoin_mem_bondLaws (hyperedgeLaw_mem_bondLaws _ ha (by decide))
    (hyperedgeLaw_mem_bondLaws _ hb (by decide))

variable (a b)

/-- The law of two edges is a law of two edges at the terminal `2`. -/
theorem twoEdgeLaw_eq_pathLaw : twoEdgeLaw a b = pathLaw 2 1 0 a b := by
  rw [twoEdgeLaw, pathLaw, pair_comm 1 2, pair_comm 0 2]

/-- The five masses of the law of two edges. -/
theorem twoEdgeLaw_masses : twoEdgeLaw a b ⊥ = (1 - a) * (1 - b) ∧
    twoEdgeLaw a b (alone 0) = a * (1 - b) ∧ twoEdgeLaw a b (alone 1) = (1 - a) * b ∧
    twoEdgeLaw a b (alone 2) = 0 ∧ twoEdgeLaw a b ⊤ = a * b := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  rw [twoEdgeLaw_eq_pathLaw]
  exact ⟨pathLaw_bot h21 h20 a b, pathLaw_alone_right h21 h20 h10 a b,
    pathLaw_alone_left h21 h20 h10 a b, pathLaw_alone_self h21 h20 a b, pathLaw_top h21 h20 h10 a b⟩

/-- The total mass of the law of two edges. -/
theorem sum_twoEdgeLaw : ∑ π, twoEdgeLaw a b π = 1 := by
  rw [twoEdgeLaw_eq_pathLaw, sum_pathLaw]

/-- The defect of the law of two edges. -/
theorem twoEdgeLaw_alone_zero : twoEdgeLaw a b (alone 0) = a * (1 - b) :=
  (twoEdgeLaw_masses a b).2.1

/-- `P(0 ∼ 1)` for the law of two edges. -/
theorem connProb_twoEdgeLaw_zero_one : connProb (twoEdgeLaw a b) 0 1 = a * b := by
  obtain ⟨-, -, -, h3, h4⟩ := twoEdgeLaw_masses a b
  rw [connProb_zero_one, h3, h4, add_zero]

/-- `P(0 ∼ 2)` for the law of two edges. -/
theorem connProb_twoEdgeLaw_zero_two : connProb (twoEdgeLaw a b) 0 2 = b := by
  obtain ⟨-, -, h2, -, h4⟩ := twoEdgeLaw_masses a b
  rw [connProb_zero_two, h2, h4]
  ring

/-- The root covariance of the law of two edges. -/
theorem rootCov_twoEdgeLaw : rootCov (twoEdgeLaw a b) 0 1 2 = a * b * (1 - b) := by
  rw [rootCov, connProb_twoEdgeLaw_zero_one, connProb_twoEdgeLaw_zero_two,
    (twoEdgeLaw_masses a b).2.2.2.2]
  ring

end TwoEdge

/-! ### Iterated series composition -/

/-- `n + 1` copies of `μ` in series. -/
noncomputable def seriesPow (μ : Setoid (Fin 3) → ℝ) : ℕ → Setoid (Fin 3) → ℝ
  | 0 => μ
  | n + 1 => lawSeries (seriesPow μ n) μ

section SeriesPow

variable {μ : Setoid (Fin 3) → ℝ}

/-- `seriesPow μ 0 = μ`. -/
@[simp]
theorem seriesPow_zero (μ : Setoid (Fin 3) → ℝ) : seriesPow μ 0 = μ :=
  rfl

/-- `seriesPow μ (n + 1)` is `seriesPow μ n` in series with `μ`. -/
theorem seriesPow_succ (μ : Setoid (Fin 3) → ℝ) (n : ℕ) :
    seriesPow μ (n + 1) = lawSeries (seriesPow μ n) μ :=
  rfl

/-- Iterated series compositions of a law of a bond network are laws of bond networks. -/
theorem seriesPow_mem_bondLaws (hμ : μ ∈ bondLaws (Fin 3)) (n : ℕ) :
    seriesPow μ n ∈ bondLaws (Fin 3) := by
  induction n with
  | zero => exact hμ
  | succ n ih => exact lawSeries_mem_bondLaws ih hμ

/-- The total mass is kept. -/
theorem sum_seriesPow (hμ : ∑ π, μ π = 1) (n : ℕ) : ∑ π, seriesPow μ n π = 1 := by
  induction n with
  | zero => exact hμ
  | succ n ih => rw [seriesPow_succ, sum_lawSeries, ih, hμ, one_mul]

/-- The defect of `n + 1` copies is the `(n + 1)`-st power of the defect. -/
theorem seriesPow_alone_zero (n : ℕ) : seriesPow μ n (alone 0) = μ (alone 0) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seriesPow_succ, lawSeries_alone_zero, ih]
    ring

/-- One step of the induction for `rootCov_seriesPow_ge`: the bound
`(n + 1) v δ ^ n - n δ ^ (n + 1)` is kept, since the factor `q p ≤ 1` only lowers the new term. -/
private theorem rootCov_seriesPow_step {v X δ q p : ℝ} (n : ℕ) (hδ : 0 ≤ δ) (hqp : q * p ≤ 1)
    (ih : ((n : ℝ) + 1) * v * δ ^ n - n * δ ^ (n + 1) ≤ X) :
    ((n : ℝ) + 1 + 1) * v * δ ^ (n + 1) - ((n : ℝ) + 1) * δ ^ (n + 1 + 1) ≤
      X * δ + v * δ ^ (n + 1) - q * p * δ ^ (n + 1) * δ := by
  have h1 := mul_le_mul_of_nonneg_right ih hδ
  have h2 : q * p * δ ^ (n + 1) * δ ≤ δ ^ (n + 1 + 1) := by
    have h := mul_le_mul_of_nonneg_right hqp (pow_nonneg hδ (n + 1 + 1))
    have e : q * p * δ ^ (n + 1) * δ = q * p * δ ^ (n + 1 + 1) := by ring
    rw [e]
    linarith
  have e1 : δ ^ (n + 1) = δ ^ n * δ := pow_succ δ n
  have e2 : δ ^ (n + 1 + 1) = δ ^ n * δ * δ := by ring
  rw [e1, e2] at h2
  rw [e1] at h1
  rw [e1, e2]
  linarith

/-- **The covariance of `n + 1` copies**: `v ≥ (n + 1) v₁ δ₁ ^ n - n δ₁ ^ (n + 1)`, that is
`K ≥ (n + 1) K₁ - n`, for a law of a bond network. -/
theorem rootCov_seriesPow_ge (hμ : μ ∈ bondLaws (Fin 3)) (n : ℕ) :
    (n + 1) * rootCov μ 0 1 2 * μ (alone 0) ^ n - n * μ (alone 0) ^ (n + 1) ≤
      rootCov (seriesPow μ n) 0 1 2 := by
  have hμ' := bondLaws_subset_bondClosure _ hμ
  have hδ : 0 ≤ μ (alone 0) := nonneg_of_mem_bondClosure hμ' _
  have hsum := sum_eq_one_of_mem_bondClosure hμ'
  induction n with
  | zero => simp
  | succ n ih =>
    have hq := connProb_mem_Icc_of_mem_bondClosure
      (bondLaws_subset_bondClosure _ (seriesPow_mem_bondLaws hμ n)) 0 2
    have hp := connProb_mem_Icc_of_mem_bondClosure hμ' 0 1
    have hqp : connProb (seriesPow μ n) 0 2 * connProb μ 0 1 ≤ 1 :=
      (mul_le_of_le_one_left hp.1 hq.2).trans hp.2
    rw [seriesPow_succ, rootCov_lawSeries (sum_seriesPow hsum n) hsum, seriesPow_alone_zero]
    push_cast
    exact rootCov_seriesPow_step n hδ hqp ih

/-! #### Copies of two edges -/

variable {β τ : ℝ}

/-- `P(0 ∼ 2)` for `m + 1` copies of two edges, with `θ = β (1 - τ)`: it is
`τ (1 - θ ^ (m + 1)) / (1 - θ)`. -/
theorem connProb_seriesPow_twoEdgeLaw (hθ : β * (1 - τ) ≠ 1) (m : ℕ) :
    connProb (seriesPow (twoEdgeLaw β τ) m) 0 2 =
      τ * (1 - (β * (1 - τ)) ^ (m + 1)) / (1 - β * (1 - τ)) := by
  have hne : 1 - β * (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  induction m with
  | zero =>
    rw [seriesPow_zero, connProb_twoEdgeLaw_zero_two]
    field_simp
    ring
  | succ m ih =>
    rw [seriesPow_succ, connProb_lawSeries_zero_two (sum_seriesPow (sum_twoEdgeLaw β τ) m),
      connProb_twoEdgeLaw_zero_two, twoEdgeLaw_alone_zero, ih]
    field_simp
    ring

/-- **The covariance of `m + 1` copies of two edges**, with `θ = β (1 - τ)`: divided by the defect
`θ ^ (m + 1)` it is
`(m + 1) τ (1 - β) / (1 - θ) + β τ ^ 2 (1 - θ ^ (m + 1)) / (1 - θ) ^ 2`. -/
theorem rootCov_seriesPow_twoEdgeLaw (hθ : β * (1 - τ) ≠ 1) (m : ℕ) :
    rootCov (seriesPow (twoEdgeLaw β τ) m) 0 1 2 = (β * (1 - τ)) ^ (m + 1) *
      ((m + 1) * (τ * (1 - β) / (1 - β * (1 - τ))) +
        β * τ ^ 2 * (1 - (β * (1 - τ)) ^ (m + 1)) / (1 - β * (1 - τ)) ^ 2) := by
  have hne : 1 - β * (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  have hsum := sum_seriesPow (sum_twoEdgeLaw β τ)
  induction m with
  | zero =>
    rw [seriesPow_zero, rootCov_twoEdgeLaw]
    field_simp
    ring
  | succ m ih =>
    rw [seriesPow_succ, rootCov_lawSeries (hsum m) (sum_twoEdgeLaw β τ), seriesPow_alone_zero,
      connProb_seriesPow_twoEdgeLaw hθ, twoEdgeLaw_alone_zero, connProb_twoEdgeLaw_zero_one,
      rootCov_twoEdgeLaw, ih]
    push_cast
    field_simp
    ring

end SeriesPow

end Percolation
