/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation
public import Percolation.Law.Star
public import Percolation.ThreePoint.Laws.ImageLaws
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# The laws of site percolation on three terminals

Outline: `GUIDE.md` §7.7. Source: `site-percolation-framework-three-terminals`, Proof §3.

The join of laws multiplies `μ ⊥` and the isolation probabilities, and moving a terminal to the end
of a new edge of probability `q` multiplies `μ ⊤` and the connection probabilities of that terminal
by `q`. By `eq_of_isolProb` and `eq_of_connProb` these two rules compute the laws of the small
networks below.

* `triangleLaw r`: the triangle whose edge opposite to the terminal `i` is open with probability
  `r i`. If `o = μ ⊥ > 0` and the masses `xᵢ = μ (alone i)` satisfy `∏ (o + xᵢ) = o ^ 2 m`, the
  triangle with `rᵢ = xᵢ / (o + xᵢ)` has the masses `o / m` and `xᵢ / m` (`triangleLaw_coords`).
* `starLaw t` (`Law/Star`): one hidden vertex joined to the terminal `i` by an edge of probability
  `t i`; on three terminals it is the path `1 – 0 – 2` with the terminal `0` moved to the end of a
  new edge (`starLaw_eq_lawThin`). If `∏ (s + xᵢ) = s ^ 2 m`, the star with `tᵢ = s / (s + xᵢ)`
  has the masses `s / m` at `⊤` and `xᵢ / m` (`starLaw_coords`).
* `cubicRegion_subset_rankLaws`: every law of `cubicRegion` is the law of a triangle or of a star,
  joined with one hyperedge of the three terminals, or of two edges at one terminal.

Hence the laws of site percolation, of hyperedge networks, of networks whose hyperedges have at
most three members, and of increasing functions of independent bits on three terminals all form
`cubicRegion` (`siteLaws_fin_three`, `hyperLaws_fin_three`, `rankLaws_fin_three_three`). For any
number `|T| ≤ 3` of terminals the finite image laws are the site laws
(`finiteImageLaws_eq_siteLaws`), and the closures of the two sets agree exactly when `|T| ≤ 3`
(`closure_siteLaws_eq_iff`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Two edges at a terminal -/

section TwoEdges

variable {μ : Setoid (Fin 3) → ℝ}

/-- A law of `cubicRegion` with a terminal that is never alone and with root covariance zero at
that terminal is the law of a bond network without hidden vertices and with two edges. -/
theorem mem_boundedBondLaws_of_alone_eq_zero (hμ : μ ∈ cubicRegion) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hi : μ (alone i) = 0) (hv : rootCov μ i j k = 0) :
    μ ∈ boundedBondLaws (Fin 3) 0 2 := by
  obtain ⟨hnn, hsum, -⟩ := mem_cubicRegion_iff.1 hμ
  have hA : ∑ l, μ (alone l) = μ (alone i) + μ (alone j) + μ (alone k) :=
    Fin.sum_univ_three_of_ne hij hik hjk _
  have hs := sum_setoid_fin_three μ
  have hβ : connProb μ i j = μ ⊤ + μ (alone k) := connProb_fin_three μ hij hik hjk
  have hγ : connProb μ i k = μ ⊤ + μ (alone j) := connProb_fin_three μ hik hij hjk.symm
  have hβI : connProb μ i j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [hβ]; linarith [hnn ⊤, hnn (alone k)],
      by rw [hβ]; linarith [hnn ⊥, hnn (alone i), hnn (alone j)]⟩
  have hγI : connProb μ i k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [hγ]; linarith [hnn ⊤, hnn (alone j)],
      by rw [hγ]; linarith [hnn ⊥, hnn (alone i), hnn (alone k)]⟩
  rw [eq_pathLaw_of_alone_eq_zero hsum hij hik hjk hi hv]
  exact pathLaw_mem_boundedBondLaws i j k hβI hγI

/-- A law of `cubicRegion` with `μ ⊥ = 0` or `μ ⊤ = 0` has a terminal that is never alone and at
which the root covariance vanishes. -/
theorem exists_alone_eq_zero_of_bot_mul_top_eq_zero (hμ : μ ∈ cubicRegion)
    (h : μ ⊥ * μ ⊤ = 0) : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ μ (alone i) = 0 ∧
      rootCov μ i j k = 0 := by
  obtain ⟨-, hsum, hsq, -⟩ := mem_cubicRegion_iff.1 hμ
  have hx := (mem_cubicRegion_iff_coords.1 hμ).2.2.1
  have hle := hsq.trans_eq h
  have p01 : μ (alone 0) * μ (alone 1) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hx 0) (hx 2), mul_nonneg (hx 1) (hx 2)])
      (mul_nonneg (hx 0) (hx 1))
  have p02 : μ (alone 0) * μ (alone 2) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hx 0) (hx 1), mul_nonneg (hx 1) (hx 2)])
      (mul_nonneg (hx 0) (hx 2))
  have p12 : μ (alone 1) * μ (alone 2) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hx 0) (hx 1), mul_nonneg (hx 0) (hx 2)])
      (mul_nonneg (hx 1) (hx 2))
  by_cases h0 : μ (alone 0) = 0
  · refine ⟨0, 1, 2, by decide, by decide, by decide, h0, ?_⟩
    rw [rootCov_eq_of_sum_eq_one hsum (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide), isolProb_fin_three, h0, add_zero]
    linear_combination h - p12
  · have h1 : μ (alone 1) = 0 := (mul_eq_zero.1 p01).resolve_left h0
    refine ⟨1, 0, 2, by decide, by decide, by decide, h1, ?_⟩
    rw [rootCov_eq_of_sum_eq_one hsum (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide), isolProb_fin_three, h1, add_zero]
    linear_combination h - p02

end TwoEdges

/-! ### The triangle -/

/-- The law of the triangle on three terminals whose edge opposite to the terminal `i` is open with
probability `r i`. -/
noncomputable def triangleLaw (r : Fin 3 → ℝ) : Setoid (Fin 3) → ℝ :=
  lawJoin (hyperedgeLaw {1, 2} (r 0))
    (lawJoin (hyperedgeLaw {0, 2} (r 1)) (hyperedgeLaw {0, 1} (r 2)))

/-- The law of a triangle has total mass one. -/
theorem sum_triangleLaw (r : Fin 3 → ℝ) : ∑ π, triangleLaw r π = 1 := by
  simp only [triangleLaw, sum_lawJoin, sum_hyperedgeLaw, mul_one]

/-- In a triangle all terminals are separated when the three edges are closed. -/
theorem triangleLaw_bot (r : Fin 3 → ℝ) : triangleLaw r ⊥ = ∏ i, (1 - r i) := by
  have h12 : 1 < ({1, 2} : Finset (Fin 3)).card := by decide
  have h02 : 1 < ({0, 2} : Finset (Fin 3)).card := by decide
  have h01 : 1 < ({0, 1} : Finset (Fin 3)).card := by decide
  simp only [triangleLaw, lawJoin_apply_bot, hyperedgeLaw_bot h12, hyperedgeLaw_bot h02,
    hyperedgeLaw_bot h01, Fin.prod_univ_three]
  ring

/-- In a triangle the terminal `i` is isolated when the two edges at `i` are closed: the isolation
probability times the closed probability of the edge opposite to `i` is `μ ⊥`. -/
theorem isolProb_triangleLaw_mul (r : Fin 3 → ℝ) (i : Fin 3) :
    isolProb (triangleLaw r) i * (1 - r i) = triangleLaw r ⊥ := by
  have h12 : 1 < ({1, 2} : Finset (Fin 3)).card := by decide
  have h02 : 1 < ({0, 2} : Finset (Fin 3)).card := by decide
  have h01 : 1 < ({0, 1} : Finset (Fin 3)).card := by decide
  rw [triangleLaw_bot]
  simp only [triangleLaw, isolProb_lawJoin]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [isolProb_hyperedgeLaw_of_notMem (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_mem h02 (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_mem h01 (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))),
      Fin.prod_univ_three]
    ring
  · rw [isolProb_hyperedgeLaw_of_mem h12 (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_notMem (by decide : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_mem h01 (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))),
      Fin.prod_univ_three]
    ring
  · rw [isolProb_hyperedgeLaw_of_mem h12 (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_mem h02 (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3))),
      isolProb_hyperedgeLaw_of_notMem (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))),
      Fin.prod_univ_three]
    ring

/-- The law of a triangle is the law of a bond network without hidden vertices and with three
edges. -/
theorem triangleLaw_mem_boundedBondLaws {r : Fin 3 → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1) :
    triangleLaw r ∈ boundedBondLaws (Fin 3) 0 3 := by
  have h12 := hyperedgeLaw_mem_boundedBondLaws ({1, 2} : Finset (Fin 3)) (hr 0) (by decide)
  have h02 := hyperedgeLaw_mem_boundedBondLaws ({0, 2} : Finset (Fin 3)) (hr 1) (by decide)
  have h01 := hyperedgeLaw_mem_boundedBondLaws ({0, 1} : Finset (Fin 3)) (hr 2) (by decide)
  unfold triangleLaw
  exact lawJoin_mem_boundedBondLaws h12 (lawJoin_mem_boundedBondLaws h02 h01)

/-- **The triangle with given isolation coordinates.** If `o > 0`, `xᵢ ≥ 0` and
`∏ (o + xᵢ) = o ^ 2 m`, then the triangle with `rᵢ = xᵢ / (o + xᵢ)` gives the mass `o / m` to `⊥`
and the isolation probabilities `(o + xᵢ) / m`. -/
theorem triangleLaw_coords {o m : ℝ} {x : Fin 3 → ℝ} (ho : 0 < o) (hx : ∀ i, 0 ≤ x i)
    (hm : ∏ i, (o + x i) = o ^ 2 * m) :
    triangleLaw (fun i => x i / (o + x i)) ⊥ = o / m ∧
      ∀ i, isolProb (triangleLaw fun i => x i / (o + x i)) i = (o + x i) / m := by
  have ha : ∀ i, 0 < o + x i := fun i => by linarith [hx i]
  have hP : 0 < ∏ i, (o + x i) := Finset.prod_pos fun i _ => ha i
  have hm0 : 0 < m := by
    rw [hm] at hP
    exact pos_of_mul_pos_right hP (by positivity)
  have h1 : ∀ i, 1 - x i / (o + x i) = o / (o + x i) := fun i => by
    have := (ha i).ne'
    field_simp
    ring
  have hbot : triangleLaw (fun i => x i / (o + x i)) ⊥ = o / m := by
    rw [triangleLaw_bot]
    simp only [h1]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hm]
    field_simp
  refine ⟨hbot, fun i => ?_⟩
  have key := isolProb_triangleLaw_mul (fun i => x i / (o + x i)) i
  simp only [h1, hbot] at key
  have hi := (ha i).ne'
  rw [eq_div_iff hm0.ne']
  field_simp at key
  exact key

/-! ### The star -/

/-- **The star on three terminals as a path**: the star with the arms `t` is the path `1 – 0 – 2`
with the edges `t 1`, `t 2`, whose terminal `0` is moved to the end of a new edge `t 0`. -/
theorem starLaw_eq_lawThin (t : Fin 3 → ℝ) :
    starLaw t = lawThin 0 (t 0) (pathLaw 0 1 2 (t 1) (t 2)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine eq_of_connProb ?_ ?_ ?_ ?_ ?_
  · rw [sum_starLaw, sum_lawThin, sum_pathLaw]
  · rw [starLaw_top t (by simp), Fin.prod_univ_three, lawThin_apply_top, pathLaw_top h01 h02 h12,
      mul_assoc]
  · rw [connProb_starLaw t h01, connProb_lawThin_left h01, connProb_pathLaw_left h01 h02 h12]
  · rw [connProb_starLaw t h02, connProb_lawThin_left h02, connProb_pathLaw_right h01 h02 h12]
  · rw [connProb_starLaw t h12, connProb_lawThin_of_ne h01.symm h02.symm,
      connProb_fin_three _ h12 h01.symm h02.symm, pathLaw_top h01 h02 h12,
      pathLaw_alone_self h01 h02, add_zero]

/-- The law of a star is the law of a bond network with one hidden vertex and three edges. -/
theorem starLaw_mem_boundedBondLaws {t : Fin 3 → ℝ} (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    starLaw t ∈ boundedBondLaws (Fin 3) 1 3 := by
  rw [starLaw_eq_lawThin]
  exact lawThin_mem_boundedBondLaws 0 (ht 0) (pathLaw_mem_boundedBondLaws 0 1 2 (ht 1) (ht 2))

/-- **The star with given connection coordinates.** If `s > 0`, `xᵢ ≥ 0` and
`∏ (s + xᵢ) = s ^ 2 m`, then the star with `tᵢ = s / (s + xᵢ)` gives the mass `s / m` to `⊤` and
the connection probability `(s + xₖ) / m` to the two terminals other than `k`. -/
theorem starLaw_coords {s m : ℝ} {x : Fin 3 → ℝ} (hs : 0 < s) (hx : ∀ i, 0 ≤ x i)
    (hm : ∏ i, (s + x i) = s ^ 2 * m) :
    starLaw (fun i => s / (s + x i)) ⊤ = s / m ∧
      connProb (starLaw fun i => s / (s + x i)) 0 1 = (s + x 2) / m ∧
      connProb (starLaw fun i => s / (s + x i)) 0 2 = (s + x 1) / m ∧
      connProb (starLaw fun i => s / (s + x i)) 1 2 = (s + x 0) / m := by
  have ha : ∀ i, 0 < s + x i := fun i => by linarith [hx i]
  have hP : 0 < ∏ i, (s + x i) := Finset.prod_pos fun i _ => ha i
  have hm0 : 0 < m := by
    rw [hm] at hP
    exact pos_of_mul_pos_right hP (by positivity)
  have h0 : s + x 0 ≠ 0 := (ha 0).ne'
  have h1 : s + x 1 ≠ 0 := (ha 1).ne'
  have h2 : s + x 2 ≠ 0 := (ha 2).ne'
  rw [starLaw_top (T := Fin 3) _ (by simp), connProb_starLaw _ (i := 0) (j := 1) (by decide),
    connProb_starLaw _ (i := 0) (j := 2) (by decide),
    connProb_starLaw _ (i := 1) (j := 2) (by decide)]
  simp only [Fin.prod_univ_three] at hm ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) hm0.ne']
    linear_combination (-s) * hm
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h0 h1) hm0.ne']
    linear_combination (-1 : ℝ) * hm
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h0 h2) hm0.ne']
    linear_combination (-1 : ℝ) * hm
  · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) hm0.ne']
    linear_combination (-1 : ℝ) * hm

/-! ### Realization of the cubic region -/

section Realization

variable {μ : Setoid (Fin 3) → ℝ}

/-- **A law as a triangle with one hyperedge.** A law of total mass one with `μ ⊥ > 0` is the join
of the triangle with `rᵢ = μ (alone i) / Iᵢ` and of the hyperedge of the three terminals with the
probability `1 - ∏ Iᵢ / (μ ⊥) ^ 2`, where `Iᵢ` are the isolation probabilities. -/
theorem eq_lawJoin_triangleLaw (hsum : ∑ π, μ π = 1) (ho : 0 < μ ⊥)
    (hx : ∀ i, 0 ≤ μ (alone i)) :
    μ = lawJoin (triangleLaw fun i => μ (alone i) / isolProb μ i)
      (hyperedgeLaw univ (1 - (∏ i, isolProb μ i) / μ ⊥ ^ 2)) := by
  have hI : ∀ i, isolProb μ i = μ ⊥ + μ (alone i) := isolProb_fin_three μ
  have hIpos : ∀ i, 0 < isolProb μ i := fun i => by rw [hI]; linarith [hx i]
  obtain ⟨m, hm_def⟩ : ∃ m, m = (∏ i, isolProb μ i) / μ ⊥ ^ 2 := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm_def]
    exact div_pos (prod_pos fun i _ => hIpos i) (pow_pos ho 2)
  have hmne : m ≠ 0 := hmpos.ne'
  have hm : ∏ i, (μ ⊥ + μ (alone i)) = μ ⊥ ^ 2 * m := by
    have hm' : m = (∏ i, (μ ⊥ + μ (alone i))) / μ ⊥ ^ 2 := by
      rw [hm_def]; simp only [hI]
    rw [hm']
    field_simp
  have hr : (fun i => μ (alone i) / isolProb μ i) =
      fun i => μ (alone i) / (μ ⊥ + μ (alone i)) :=
    funext fun i => by rw [hI]
  rw [← hm_def, hr]
  have htri := triangleLaw_coords (x := fun i => μ (alone i)) ho hx hm
  have hcard : 1 < (univ : Finset (Fin 3)).card := by decide
  have hq : 1 - (1 - m) = m := by ring
  refine eq_of_isolProb ?_ ?_ fun l => ?_
  · rw [sum_lawJoin, sum_triangleLaw, sum_hyperedgeLaw, mul_one]
    exact hsum
  · rw [lawJoin_apply_bot, htri.1, hyperedgeLaw_bot hcard, hq]
    field_simp
  · rw [isolProb_lawJoin, htri.2 l, isolProb_hyperedgeLaw_of_mem hcard (Finset.mem_univ l), hq,
      hI l]
    field_simp

/-- **A law as a star with one hyperedge.** Let `μ` have total mass one, and let `s > 0` satisfy
`∏ (s + xᵢ) = s ^ 2 (μ ⊥ + ∑ xᵢ + s)` for the masses `xᵢ = μ (alone i)`. Then `μ` is the join of the
star with `tᵢ = s / (s + xᵢ)` and of the hyperedge of the three terminals with probability
`μ ⊤ - s`. -/
theorem eq_lawJoin_starLaw (hsum : ∑ π, μ π = 1) (hx : ∀ i, 0 ≤ μ (alone i)) {s : ℝ}
    (hs : 0 < s) (h : ∏ i, (s + μ (alone i)) = s ^ 2 * (μ ⊥ + ∑ i, μ (alone i) + s)) :
    μ = lawJoin (starLaw fun i => s / (s + μ (alone i))) (hyperedgeLaw univ (μ ⊤ - s)) := by
  have hP : 0 < ∏ i, (s + μ (alone i)) := prod_pos fun i _ => by linarith [hx i]
  obtain ⟨m, hm_def⟩ : ∃ m, m = μ ⊥ + ∑ i, μ (alone i) + s := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [h, ← hm_def] at hP
    exact pos_of_mul_pos_right hP (by positivity)
  have hmne : m ≠ 0 := hmpos.ne'
  rw [← hm_def] at h
  obtain ⟨hT, h01, h02, h12⟩ := starLaw_coords (x := fun i => μ (alone i)) hs hx h
  have hσsum : ∑ π, starLaw (fun i => s / (s + μ (alone i))) π = 1 := sum_starLaw _
  set σ := starLaw (fun i => s / (s + μ (alone i))) with hσdef
  have hS := sum_setoid_fin_three μ
  have hA : ∑ l, μ (alone l) = μ (alone 0) + μ (alone 1) + μ (alone 2) := Fin.sum_univ_three _
  have hSσ := sum_setoid_fin_three σ
  have hAσ : ∑ l, σ (alone l) = σ (alone 0) + σ (alone 1) + σ (alone 2) :=
    Fin.sum_univ_three _
  have hm1 := connProb_fin_three σ (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have hm2 := connProb_fin_three σ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
  have hm3 := connProb_fin_three σ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hσa0 : σ (alone 0) = μ (alone 0) / m := by
    linear_combination -hm1 + h12 - hT
  have hσa1 : σ (alone 1) = μ (alone 1) / m := by
    linear_combination -hm2 + h02 - hT
  have hσa2 : σ (alone 2) = μ (alone 2) / m := by
    linear_combination -hm3 + h01 - hT
  have hσa : ∀ l, σ (alone l) = μ (alone l) / m := fun l => by
    fin_cases l
    exacts [hσa0, hσa1, hσa2]
  have hσbot : σ ⊥ = μ ⊥ / m := by
    have e : σ ⊥ = 1 - s / m - (μ (alone 0) / m + μ (alone 1) / m + μ (alone 2) / m) := by
      linear_combination -hSσ + hσsum - hT - hAσ - hσa0 - hσa1 - hσa2
    have key : (1 - s / m - (μ (alone 0) / m + μ (alone 1) / m + μ (alone 2) / m)) * m =
        m - s - (μ (alone 0) + μ (alone 1) + μ (alone 2)) := by
      field_simp
    rw [e, eq_div_iff hmne, key]
    linarith [hm_def, hA]
  have hq : 1 - (μ ⊤ - s) = m := by linarith [hS, hsum, hm_def, hA]
  have hiso : ∀ l, isolProb σ l = (μ ⊥ + μ (alone l)) / m := fun l => by
    rw [isolProb_fin_three, hσbot, hσa l, add_div]
  have hcard : 1 < (univ : Finset (Fin 3)).card := by decide
  refine eq_of_isolProb ?_ ?_ fun l => ?_
  · rw [sum_lawJoin, hσsum, sum_hyperedgeLaw, one_mul]
    exact hsum
  · rw [lawJoin_apply_bot, hyperedgeLaw_bot hcard, hq, hσbot]
    field_simp
  · rw [isolProb_lawJoin, isolProb_hyperedgeLaw_of_mem hcard (Finset.mem_univ l), hq, hiso l,
      isolProb_fin_three μ l]
    field_simp

/-- **The root of the star.** If `0 < o ≤ s`, `∏ (o + xᵢ) > o ^ 2` and `∏ (s + xᵢ) ≤ s ^ 2` for the
masses of a law of total mass one, then some `r ∈ [o, s]` satisfies
`∏ (r + xᵢ) = r ^ 2 (o + ∑ xᵢ + r)`. -/
theorem exists_star_root {o s : ℝ} {x : Fin 3 → ℝ} (ho : 0 < o) (hos : o ≤ s)
    (hsum : o + ∑ i, x i + s = 1) (hlt : o ^ 2 < ∏ i, (o + x i))
    (hle : ∏ i, (s + x i) ≤ s ^ 2) :
    ∃ r ∈ Set.Icc o s, ∏ i, (r + x i) = r ^ 2 * (o + ∑ i, x i + r) := by
  set G : ℝ → ℝ := fun r => r ^ 2 * (o + ∑ i, x i + r) - ∏ i, (r + x i) with hG
  have hcont : Continuous G := by
    rw [hG]
    fun_prop
  have hS : o + ∑ i, x i = 1 - s := by linarith
  have hGo : G o ≤ 0 := by
    have e : o ^ 2 * (o + ∑ i, x i + o) = o ^ 2 + o ^ 2 * (o - s) := by
      have e' : o + ∑ i, x i + o = 1 - s + o := by linarith
      rw [e']
      ring
    have h1 : o ^ 2 * (o - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    simp only [hG]
    linarith
  have hGs : 0 ≤ G s := by
    have e3 : s ^ 2 * (o + ∑ i, x i + s) = s ^ 2 := by
      have e2 : o + ∑ i, x i + s = 1 := hsum
      rw [e2, mul_one]
    simp only [hG]
    linarith
  obtain ⟨r, hr, hGr⟩ := intermediate_value_Icc hos hcont.continuousOn ⟨hGo, hGs⟩
  refine ⟨r, hr, ?_⟩
  simp only [hG] at hGr
  linarith

/-- **Every law of the cubic region is the law of a network** with at most three edges, one hidden
vertex, and one hyperedge of the three terminals. -/
theorem cubicRegion_subset_rankLaws : cubicRegion ⊆ rankLaws (Fin 3) 3 := by
  intro μ hμ
  have hsum : ∑ π, μ π = 1 := (mem_cubicRegion_iff.1 hμ).2.1
  obtain ⟨hbot, htop, hx, hsum', -, hcub⟩ := mem_cubicRegion_iff_coords.1 hμ
  have hbond {h m : ℕ} : boundedBondLaws (Fin 3) h m ⊆ rankLaws (Fin 3) 3 := fun ν hν =>
    rankLaws_mono _ (by norm_num : 2 ≤ 3) (boundedBondLaws_subset_bondLaws h m hν)
  have hI : ∀ i, isolProb μ i = μ ⊥ + μ (alone i) := isolProb_fin_three μ
  have hcard : (univ : Finset (Fin 3)).card ≤ 3 := by simp
  rcases hbot.eq_or_lt with ho | ho
  · -- all terminals are never separated: two edges at a terminal
    obtain ⟨i, j, k, hij, hik, hjk, hi, hv⟩ :=
      exists_alone_eq_zero_of_bot_mul_top_eq_zero hμ (by rw [← ho, zero_mul])
    exact hbond (mem_boundedBondLaws_of_alone_eq_zero hμ hij hik hjk hi hv)
  by_cases hle : ∏ i, isolProb μ i ≤ μ ⊥ ^ 2
  · -- a triangle with one hyperedge
    have hP : 0 ≤ (∏ i, isolProb μ i) / μ ⊥ ^ 2 :=
      div_nonneg (prod_nonneg fun i _ => by rw [hI]; linarith [hx i]) (sq_nonneg _)
    rw [eq_lawJoin_triangleLaw hsum ho hx]
    refine lawJoin_mem_rankLaws (hbond (triangleLaw_mem_boundedBondLaws fun i => ?_))
      (hyperedgeLaw_mem_rankLaws _ ⟨?_, by linarith⟩ hcard)
    · rw [hI]
      exact ⟨div_nonneg (hx i) (by linarith [hx i]),
        div_le_one_of_le₀ (by linarith) (by linarith [hx i])⟩
    · rw [sub_nonneg, div_le_one (by positivity)]
      exact hle
  · -- a star with one hyperedge
    rw [not_le] at hle
    simp only [Fin.prod_univ_three, hI] at hle
    have hos : μ ⊥ ≤ μ ⊤ := by
      by_contra h
      rw [max_eq_left (not_le.1 h).le] at hcub
      exact absurd hcub (not_le.2 hle)
    rw [max_eq_right hos] at hcub
    obtain ⟨r, ⟨hor, hrs⟩, hr⟩ := exists_star_root (x := fun i => μ (alone i)) ho hos
      (by rw [Fin.sum_univ_three]; linarith) (by rwa [Fin.prod_univ_three])
      (by rwa [Fin.prod_univ_three])
    have hr0 : 0 < r := ho.trans_le hor
    have htop1 : μ ⊤ ≤ 1 := by linarith [hx 0, hx 1, hx 2]
    rw [eq_lawJoin_starLaw hsum hx hr0 hr]
    refine lawJoin_mem_rankLaws (hbond (starLaw_mem_boundedBondLaws fun i =>
      ⟨div_nonneg hr0.le (by linarith [hx i]), div_le_one_of_le₀ (by linarith [hx i])
        (by linarith [hx i])⟩)) (hyperedgeLaw_mem_rankLaws _ ⟨by linarith, by linarith⟩ hcard)

end Realization

/-- **The laws of networks whose hyperedges have at most three members** on three terminals form
the cubic region. -/
theorem rankLaws_fin_three_three : rankLaws (Fin 3) 3 = cubicRegion :=
  ((rankLaws_subset_hyperLaws _ 3).trans hyperLaws_subset_cubicRegion).antisymm
    cubicRegion_subset_rankLaws

/-- **The laws of hyperedge networks** on three terminals form the cubic region. -/
theorem hyperLaws_fin_three : hyperLaws (Fin 3) = cubicRegion :=
  hyperLaws_subset_cubicRegion.antisymm <|
    cubicRegion_subset_rankLaws.trans (rankLaws_subset_hyperLaws _ 3)

/-- **The laws of site percolation on three terminals** form the cubic region. -/
theorem siteLaws_fin_three : siteLaws (Fin 3) = cubicRegion := by
  rw [siteLaws_eq_hyperLaws, hyperLaws_fin_three]

/-! ### Site laws and image laws -/

/-- **For at most three terminals every finite image law is a site law**: embed the terminals into
`Fin 3`, where the image laws and the site laws are both `cubicRegion`, and restrict. -/
theorem finiteImageLaws_eq_siteLaws {T : Type*} [Finite T] (hT : Nat.card T ≤ 3) :
    finiteImageLaws (Setoid T) = siteLaws T := by
  have := Fintype.ofFinite T
  refine Set.Subset.antisymm (fun μ hμ => ?_) ?_
  · obtain ⟨ι⟩ : Nonempty (T ↪ Fin 3) := Function.Embedding.nonempty_of_card_le
      (by simpa [Nat.card_eq_fintype_card] using hT)
    have h3 : lawMap ι μ ∈ hyperLaws (Fin 3) := by
      rw [← siteLaws_eq_hyperLaws, siteLaws_fin_three, ← finiteImageLaws_fin_three]
      exact lawMap_mem_finiteImageLaws ι hμ
    rw [siteLaws_eq_hyperLaws, ← lawComap_lawMap ι.injective μ]
    exact lawComap_mem_hyperLaws ι h3
  · rw [siteLaws_eq_hyperLaws]
    exact hyperLaws_subset_finiteImageLaws T

/-- **Site laws and image laws have the same closure exactly for at most three terminals**: for
`|T| ≤ 3` the two sets of laws are equal (`finiteImageLaws_eq_siteLaws`), and for `|T| ≥ 4` the
closure of the site laws is strictly smaller (`closure_siteLaws_ssubset`). -/
theorem closure_siteLaws_eq_iff (T : Type*) [Finite T] :
    closure (siteLaws T) = closure (finiteImageLaws (Setoid T)) ↔ Nat.card T ≤ 3 := by
  refine ⟨fun h => ?_, fun hT => by rw [finiteImageLaws_eq_siteLaws hT]⟩
  by_contra hT
  exact (closure_siteLaws_ssubset (by omega)).ne h

end Percolation
