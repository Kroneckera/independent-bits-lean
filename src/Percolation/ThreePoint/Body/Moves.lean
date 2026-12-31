/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Percolation.ThreePoint.Body.Coordinates

/-!
# Two moves inside the body of bond laws

Two moves do not leave the set of the laws of bond networks on three terminals, nor its closure.

* **Down**: hang the terminals on pendant edges. `hangAll τ μ` is the law after each terminal `i`
  has been hung on a new edge of probability `τ i`. This multiplies the star coordinate at `i` by
  `τ i` and does not change the ratio of the height to the height of the star. So a law can be
  moved over every point with smaller star coordinates (`hangAll_starArm_div`).
* **Up**: add three edges between the terminals, that is, join with a `triangleLaw`. A new edge can
  lower a star coordinate, but **some mixture of two new edges at a common terminal raises all
  three** (`exists_hasDerivAt_starArm_pos`).

Together they **repair the base point** (`exists_eventually_hangAll_lawJoin_mem`): if `μ` is a law
of the body with five positive masses, then every law near `μ` can be moved over every point near
`pairProb μ` by the two moves, and the result is still near `μ`.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ}

/-! ### Down: pendant edges at the terminals -/

/-- The law `μ` after every terminal `i` has been moved to the end of a new edge of probability
`τ i`. -/
noncomputable def hangAll (τ : Fin 3 → ℝ) (μ : Setoid (Fin 3) → ℝ) : Setoid (Fin 3) → ℝ :=
  lawThin 0 (τ 0) (lawThin 1 (τ 1) (lawThin 2 (τ 2) μ))

@[simp]
theorem sum_hangAll (τ : Fin 3 → ℝ) (μ : Setoid (Fin 3) → ℝ) :
    ∑ π, hangAll τ μ π = ∑ π, μ π := by
  simp only [hangAll, sum_lawThin]

/-- Three pendant edges multiply the height by the product of their probabilities. -/
theorem hangAll_top (τ : Fin 3 → ℝ) (μ : Setoid (Fin 3) → ℝ) :
    hangAll τ μ ⊤ = (∏ i, τ i) * μ ⊤ := by
  simp only [hangAll, lawThin_apply_top, Fin.prod_univ_three]
  ring

/-- Three pendant edges multiply the connection probability of two terminals by the probabilities of
the two edges at these terminals. -/
theorem pairProb_hangAll (τ : Fin 3 → ℝ) (μ : Setoid (Fin 3) → ℝ) (i : Fin 3) :
    pairProb (hangAll τ μ) i = τ (i + 1) * τ (i + 2) * pairProb μ i := by
  have h0 : pairProb (hangAll τ μ) 0 = τ 1 * τ 2 * pairProb μ 0 := by
    simp (disch := decide) only [← connProb_eq_pairProb (i := 1) (j := 2) (k := 0), hangAll,
      connProb_lawThin_left, connProb_lawThin_right, connProb_lawThin_of_ne]
    ring
  have h1 : pairProb (hangAll τ μ) 1 = τ 2 * τ 0 * pairProb μ 1 := by
    simp (disch := decide) only [← connProb_eq_pairProb (i := 0) (j := 2) (k := 1), hangAll,
      connProb_lawThin_left, connProb_lawThin_right, connProb_lawThin_of_ne]
    ring
  have h2 : pairProb (hangAll τ μ) 2 = τ 0 * τ 1 * pairProb μ 2 := by
    simp (disch := decide) only [← connProb_eq_pairProb (i := 0) (j := 1) (k := 2), hangAll,
      connProb_lawThin_left, connProb_lawThin_right, connProb_lawThin_of_ne]
    ring
  fin_cases i
  exacts [h0, h1, h2]

/-- Pendant edges do not leave the laws of bond networks. -/
theorem hangAll_mem_bondLaws {τ : Fin 3 → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc 0 1)
    (hμ : μ ∈ bondLaws (Fin 3)) : hangAll τ μ ∈ bondLaws (Fin 3) :=
  lawThin_mem_bondLaws _ (hτ 0) (lawThin_mem_bondLaws _ (hτ 1) (lawThin_mem_bondLaws _ (hτ 2) hμ))

/-- Pendant edges do not leave the body. -/
theorem hangAll_mem_bondClosure {τ : Fin 3 → ℝ} (hτ : ∀ i, τ i ∈ Set.Icc 0 1)
    (hμ : μ ∈ bondClosure (Fin 3)) : hangAll τ μ ∈ bondClosure (Fin 3) :=
  lawThin_mem_bondClosure _ (hτ 0)
    (lawThin_mem_bondClosure _ (hτ 1) (lawThin_mem_bondClosure _ (hτ 2) hμ))

/-- `hangAll τ μ` depends continuously on `τ` and `μ`. -/
@[fun_prop]
theorem continuous_hangAll :
    Continuous fun x : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) => hangAll x.1 x.2 := by
  have h : ∀ (i : Fin 3) {f : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) → Setoid (Fin 3) → ℝ},
      Continuous f → Continuous fun x => lawThin i (x.1 i) (f x) := fun i f hf =>
    (continuous_lawThin i).comp (by fun_prop : Continuous fun x => (x.1 i, f x))
  exact h 0 (h 1 (h 2 continuous_snd))

/-- **Moving a law over a point with smaller star coordinates.** Hang the terminal `i` of the law
`μ` on an edge whose probability is the quotient of the star coordinates of `P` and of `μ` at `i`.
The new law lies over `P`, and the ratio of its height to the height of the star is that of `μ`. -/
theorem hangAll_starArm_div (hμ : ∑ π, μ π = 1) (h0 : ∀ i, 0 < pairProb μ i) (hP : ∀ i, 0 < P i) :
    hangAll (fun i => starArm P i / starArm (pairProb μ) i) μ =
      lawOver P (starHeight P * (μ ⊤ / starHeight (pairProb μ))) := by
  refine eq_lawOver (by rw [sum_hangAll, hμ]) (funext fun i => ?_) ?_
  · rw [pairProb_hangAll, div_mul_div_comm, starArm_mul_starArm hP, starArm_mul_starArm h0,
      div_mul_cancel₀ _ (h0 i).ne']
  · rw [hangAll_top, prod_div_distrib, prod_starArm hP, prod_starArm h0]
    ring

/-! ### Up: new edges between the terminals -/

/-- The connection probability of two terminals in terms of the isolation probabilities. -/
theorem pairProb_eq_isolProb (hμ : ∑ π, μ π = 1) (i : Fin 3) :
    pairProb μ i = 1 - isolProb μ (i + 1) - isolProb μ (i + 2) + μ ⊥ := by
  obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
  rw [sum_setoid_fin_three_of_ne μ h01 h02 h12] at hμ
  rw [pairProb_def, isolProb_fin_three, isolProb_fin_three]
  linarith

/-- In a triangle the terminal `i` is isolated when the two edges at `i` are closed. -/
theorem isolProb_triangleLaw (r : Fin 3 → ℝ) (i : Fin 3) :
    isolProb (triangleLaw r) i = (1 - r (i + 1)) * (1 - r (i + 2)) := by
  have h12 : 1 < ({1, 2} : Finset (Fin 3)).card := by decide
  have h02 : 1 < ({0, 2} : Finset (Fin 3)).card := by decide
  have h01 : 1 < ({0, 1} : Finset (Fin 3)).card := by decide
  simp only [triangleLaw, isolProb_lawJoin]
  fin_cases i <;>
    simp (disch := decide) [isolProb_hyperedgeLaw_of_mem, isolProb_hyperedgeLaw_of_notMem,
      mul_comm]

/-- `lawJoin μ (triangleLaw r)` depends continuously on `r` and `μ`. -/
@[fun_prop]
theorem continuous_lawJoin_triangleLaw :
    Continuous fun x : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) => lawJoin x.2 (triangleLaw x.1) := by
  have h : ∀ (S : Finset (Fin 3)) (i : Fin 3),
      Continuous fun r : Fin 3 → ℝ => hyperedgeLaw S (r i) := fun S i => by
    refine continuous_pi fun π => ?_
    simp only [hyperedgeLaw_apply]
    fun_prop
  have ht : Continuous triangleLaw :=
    continuous_lawJoin.comp ((h _ 0).prodMk (continuous_lawJoin.comp ((h _ 1).prodMk (h _ 2))))
  exact continuous_lawJoin.comp (continuous_snd.prodMk (ht.comp continuous_fst))

/-- The join of two triangles is a triangle: parallel edges are closed when both are closed. -/
theorem lawJoin_triangleLaw_triangleLaw (r s : Fin 3 → ℝ) :
    lawJoin (triangleLaw r) (triangleLaw s) =
      triangleLaw fun i => 1 - (1 - r i) * (1 - s i) := by
  refine eq_of_isolProb ?_ ?_ fun i => ?_
  · simp only [sum_lawJoin, sum_triangleLaw, mul_one]
  · simp only [lawJoin_apply_bot, triangleLaw_bot, sub_sub_cancel, prod_mul_distrib]
  · simp only [isolProb_lawJoin, isolProb_triangleLaw, sub_sub_cancel]
    ring

/-- Joining with a triangle of closed edges changes nothing. -/
theorem lawJoin_triangleLaw_zero (μ : Setoid (Fin 3) → ℝ) : lawJoin μ (triangleLaw 0) = μ := by
  refine eq_of_isolProb ?_ ?_ fun i => ?_
  · rw [sum_lawJoin, sum_triangleLaw, mul_one]
  · simp [lawJoin_apply_bot, triangleLaw_bot]
  · simp [isolProb_lawJoin, isolProb_triangleLaw]

/-- New edges between the terminals do not leave the laws of bond networks. -/
theorem lawJoin_triangleLaw_mem_bondLaws {r : Fin 3 → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (hμ : μ ∈ bondLaws (Fin 3)) : lawJoin μ (triangleLaw r) ∈ bondLaws (Fin 3) :=
  lawJoin_mem_bondLaws hμ
    (boundedBondLaws_subset_bondLaws _ _ (triangleLaw_mem_boundedBondLaws hr))

/-- New edges between the terminals do not leave the body. -/
theorem lawJoin_triangleLaw_mem_bondClosure {r : Fin 3 → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1)
    (hμ : μ ∈ bondClosure (Fin 3)) : lawJoin μ (triangleLaw r) ∈ bondClosure (Fin 3) :=
  lawJoin_mem_bondClosure hμ (bondLaws_subset_bondClosure _
    (boundedBondLaws_subset_bondLaws _ _ (triangleLaw_mem_boundedBondLaws hr)))

/-- The connection probabilities after three new edges between the terminals. -/
theorem pairProb_lawJoin_triangleLaw (hμ : ∑ π, μ π = 1) (r : Fin 3 → ℝ) (i : Fin 3) :
    pairProb (lawJoin μ (triangleLaw r)) i =
      1 - (1 - r i) * (isolProb μ (i + 1) * (1 - r (i + 2)) + isolProb μ (i + 2) * (1 - r (i + 1)) -
        μ ⊥ * (1 - r (i + 1)) * (1 - r (i + 2))) := by
  obtain ⟨e1, e2, e3, e4⟩ := Fin.three_add_add i
  rw [pairProb_eq_isolProb (by rw [sum_lawJoin, hμ, sum_triangleLaw, mul_one]), isolProb_lawJoin,
    isolProb_lawJoin, isolProb_triangleLaw, isolProb_triangleLaw, e1, e2, e3, e4,
    lawJoin_apply_bot, triangleLaw_bot, Fin.prod_univ_three_rotate _ i]
  ring

/-- New edges between the terminals do not lower the connection probabilities. -/
theorem pairProb_le_pairProb_lawJoin (hμ : ∑ π, μ π = 1) (h0 : ∀ π, 0 ≤ μ π) {r : Fin 3 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc 0 1) (i : Fin 3) :
    pairProb μ i ≤ pairProb (lawJoin μ (triangleLaw r)) i := by
  rw [pairProb_lawJoin_triangleLaw hμ, pairProb_eq_isolProb hμ, isolProb_fin_three,
    isolProb_fin_three]
  obtain ⟨hi0, hi1⟩ := hr i
  obtain ⟨hj0, hj1⟩ := hr (i + 1)
  obtain ⟨hk0, hk1⟩ := hr (i + 2)
  have ho := h0 ⊥
  have hj := h0 (alone (i + 1))
  have hk := h0 (alone (i + 2))
  -- closed probabilities
  have h1 : (1 - r i) * (1 - r (i + 2)) ≤ 1 :=
    (mul_le_of_le_one_right (by linarith) (by linarith)).trans (by linarith)
  have h2 : (1 - r i) * (1 - r (i + 1)) ≤ 1 :=
    (mul_le_of_le_one_right (by linarith) (by linarith)).trans (by linarith)
  have h3 : 0 ≤ (1 - r i) * (r (i + 1) * r (i + 2)) :=
    mul_nonneg (by linarith) (mul_nonneg hj0 hk0)
  nlinarith [mul_nonneg hj (sub_nonneg.2 h1), mul_nonneg hk (sub_nonneg.2 h2), mul_nonneg ho h3,
    mul_nonneg ho hi0]

/-- New edges of probability smaller than one between the terminals keep all masses positive. -/
theorem lawJoin_triangleLaw_pos (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ π, 0 < μ π) {r : Fin 3 → ℝ}
    (hr : ∀ i, r i ∈ Set.Ico 0 1) (π : Setoid (Fin 3)) : 0 < lawJoin μ (triangleLaw r) π := by
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hr1 : ∀ i, 0 < 1 - r i := fun i => sub_pos.2 (hr i).2
  have hbot : 0 < lawJoin μ (triangleLaw r) ⊥ := by
    rw [lawJoin_apply_bot, triangleLaw_bot]
    exact mul_pos (h0 ⊥) (prod_pos fun i _ => hr1 i)
  have halone : ∀ i, 0 < lawJoin μ (triangleLaw r) (alone i) := fun i => by
    have h : lawJoin μ (triangleLaw r) (alone i) =
        (1 - r (i + 1)) * (1 - r (i + 2)) * (μ (alone i) + r i * μ ⊥) := by
      rw [lawJoin_fin_three_alone, ← isolProb_fin_three, ← isolProb_fin_three, isolProb_triangleLaw,
        triangleLaw_bot, Fin.prod_univ_three_rotate _ i, isolProb_fin_three]
      ring
    rw [h]
    exact mul_pos (mul_pos (hr1 _) (hr1 _))
      (add_pos_of_pos_of_nonneg (h0 _) (mul_nonneg (hr i).1 (h0 ⊥).le))
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · exact hbot
  · -- the mass at `⊤` is not zero, since otherwise another mass is zero
    have hν := lawJoin_triangleLaw_mem_bondClosure (fun i => Set.Ico_subset_Icc_self (hr i)) hμ
    refine (nonneg_of_mem_bondClosure hν ⊤).lt_of_ne fun h => ?_
    obtain ⟨i, -, -, -, -, -, hi, -⟩ := exists_alone_eq_zero_of_bot_mul_top_eq_zero
      (bondClosure_subset_cubicRegion hν) (by rw [← h, mul_zero])
    exact (halone i).ne' hi
  · exact halone i

/-- The derivative of the connection probabilities when three new edges are added with the
probabilities `ε * ρ i`: an edge between two terminals joins them if they were separated, and it
joins one of them to the third terminal if the other one was joined to it. -/
theorem hasDerivAt_pairProb_lawJoin (hμ : ∑ π, μ π = 1) (ρ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun ε : ℝ => pairProb (lawJoin μ (triangleLaw (ε • ρ))) i)
      (ρ i * (1 - pairProb μ i) + ρ (i + 1) * μ (alone (i + 2)) + ρ (i + 2) * μ (alone (i + 1)))
      0 := by
  have h : ∀ j, HasDerivAt (fun ε : ℝ => 1 - ε * ρ j) (-ρ j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ρ j)).const_sub 1
  have h1 := (((h (i + 2)).const_mul (isolProb μ (i + 1))).add
    ((h (i + 1)).const_mul (isolProb μ (i + 2)))).sub
      (((h (i + 1)).const_mul (μ ⊥)).mul (h (i + 2)))
  have h2 := ((h i).mul h1).const_sub 1
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  · rw [pairProb_eq_isolProb hμ i, isolProb_fin_three, isolProb_fin_three]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, zero_mul, sub_zero, mul_one]
    ring
  · simp only [pairProb_lawJoin_triangleLaw hμ, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply]

/-- **Rates of two new edges that raise all star coordinates.** Let `P` be the connection
probabilities and `x` the masses of the three partitions with one pair, and suppose that
`P i * x k < P j * (1 - P i)` for `{i, j, k} = {0, 1, 2}`. For suitable nonnegative rates `ρ` of new
edges between the terminals, with `ρ 2 = 0`, let `u i` be the relative growth of `P i`. Then
`u` satisfies the three strict triangle inequalities. -/
private theorem exists_rates {P x : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) (hx : ∀ i, 0 < x i)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → P i * x k < P j * (1 - P i)) :
    ∃ ρ : Fin 3 → ℝ, (∀ i, 0 ≤ ρ i) ∧ ρ 2 = 0 ∧ ∀ u : Fin 3 → ℝ,
      (∀ i, u i = (ρ i * (1 - P i) + ρ (i + 1) * x (i + 2) + ρ (i + 2) * x (i + 1)) / P i) →
        ∀ i, u i < u (i + 1) + u (i + 2) := by
  -- the growth of one connection by the edge between its ends beats every other growth
  have hlt : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < (1 - P i) / P i - x k / P j :=
    fun i j k hij hik hjk => by
      rw [sub_pos, div_lt_div_iff₀ (hP j) (hP i), mul_comm, mul_comm (1 - P i)]
      exact h i j k hij hik hjk
  have hA := hlt 0 1 2 (by decide) (by decide) (by decide)
  have hB := hlt 1 0 2 (by decide) (by decide) (by decide)
  have hA' := hlt 0 2 1 (by decide) (by decide) (by decide)
  have hB' := hlt 1 2 0 (by decide) (by decide) (by decide)
  have hr0 : 0 < x 0 / P 2 := div_pos (hx 0) (hP 2)
  have hr1 : 0 < x 1 / P 2 := div_pos (hx 1) (hP 2)
  have hs0 : 0 < x 2 / P 0 := div_pos (hx 2) (hP 0)
  have hs1 : 0 < x 2 / P 1 := div_pos (hx 2) (hP 1)
  refine ⟨![(1 - P 1) / P 1 - x 2 / P 0, (1 - P 0) / P 0 - x 2 / P 1, 0], fun i => ?_,
    rfl, fun u hu => ?_⟩
  · fin_cases i
    exacts [hB.le, hA.le, le_rfl]
  · have hu0 := hu 0
    have hu1 := hu 1
    have hu2 := hu 2
    simp only [Matrix.cons_val, Fin.isValue, Fin.reduceAdd, zero_mul, add_zero, zero_add]
      at hu0 hu1 hu2
    set A := (1 - P 0) / P 0 - x 2 / P 1 with hAdef
    set B := (1 - P 1) / P 1 - x 2 / P 0 with hBdef
    have e0 : u 0 = B * (A + x 2 / P 1) + A * (x 2 / P 0) := by
      rw [hu0, hAdef]
      ring
    have e1 : u 1 = A * (B + x 2 / P 0) + B * (x 2 / P 1) := by
      rw [hu1, hBdef]
      ring
    have e2 : u 2 = B * (x 1 / P 2) + A * (x 0 / P 2) := by
      rw [hu2]
      ring
    have p1 := mul_pos hB hr1
    have p2 := mul_pos hA hr0
    have p3 := mul_pos hA hB
    have p4 : 0 < B * (A + x 2 / P 1 - x 1 / P 2) := mul_pos hB (by linarith)
    have p5 : 0 < A * (B + x 2 / P 0 - x 0 / P 2) := mul_pos hA (by linarith)
    have p6 := mul_pos hB hs1
    have p7 := mul_pos hA hs0
    intro i
    fin_cases i
    · change u 0 < u 1 + u 2
      rw [e0, e1, e2]
      linarith
    · change u 1 < u 2 + u 0
      rw [e0, e1, e2]
      linarith
    · change u 2 < u 0 + u 1
      rw [e0, e1, e2]
      linarith

/-- **New edges can raise all star coordinates.** Let `μ` be a law of the body with five positive
masses. There are rates `ρ i ≥ 0` such that, when three new edges with the probabilities `ε * ρ i`
are added between the terminals, all three star coordinates have a positive derivative at `ε = 0`.
One can take `ρ 2 = 0`, so that there are only two new edges, both at the terminal `2`. -/
theorem exists_hasDerivAt_starArm_pos (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ π, 0 < μ π) :
    ∃ ρ : Fin 3 → ℝ, (∀ i, 0 ≤ ρ i) ∧ ρ 2 = 0 ∧ ∀ i, ∃ d > 0, HasDerivAt
      (fun ε : ℝ => starArm (pairProb (lawJoin μ (triangleLaw (ε • ρ)))) i) d 0 := by
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hP : ∀ i, 0 < pairProb μ i := fun i => add_pos (h0 _) (h0 _)
  obtain ⟨ρ, hρ, hρ2, hu⟩ := exists_rates (P := pairProb μ) (x := fun i => μ (alone i)) hP
    (fun i => h0 _) fun i j k hij hik hjk => by
      -- Harris' inequality at the root `j`, and `μ ⊤ < pairProb μ j`
      have h := rootCov_nonneg hμ hij.symm hjk hik
      rw [rootCov_def, connProb_eq_pairProb μ hij.symm hjk hik,
        connProb_eq_pairProb μ hjk hij.symm hik.symm] at h
      have hi : pairProb μ i < 1 := by
        rw [sum_setoid_fin_three_of_ne μ hij hik hjk] at hsum
        rw [pairProb_def]
        linarith [h0 ⊥, h0 (alone j), h0 (alone k)]
      have hj : μ ⊤ < pairProb μ j := by linarith [pairProb_def μ j, h0 (alone j)]
      have hk : μ (alone k) ≤ pairProb μ k * (1 - pairProb μ i) := by
        linarith [pairProb_def μ k]
      calc pairProb μ i * μ (alone k)
          ≤ pairProb μ i * (pairProb μ k * (1 - pairProb μ i)) := by gcongr; exact (hP i).le
        _ = pairProb μ k * pairProb μ i * (1 - pairProb μ i) := by ring
        _ < pairProb μ j * (1 - pairProb μ i) :=
          mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have hd := hasDerivAt_pairProb_lawJoin hsum ρ
  have h00 : pairProb (lawJoin μ (triangleLaw ((0 : ℝ) • ρ))) = pairProb μ := by
    rw [zero_smul, lawJoin_triangleLaw_zero]
  have hS := starHeight_pos hP
  refine ⟨ρ, hρ, hρ2, fun i => ?_⟩
  -- the derivative of the height of the star
  have hprod := (((hd i).mul (hd (i + 1))).mul (hd (i + 2)))
  have hsqrt := hprod.sqrt (by
    simp only [Pi.mul_apply, h00]
    exact (mul_pos (mul_pos (hP _) (hP _)) (hP _)).ne')
  have hdiv := hsqrt.div (hd i) (by rw [h00]; exact (hP i).ne')
  set g : Fin 3 → ℝ := fun i => ρ i * (1 - pairProb μ i) + ρ (i + 1) * μ (alone (i + 2)) +
    ρ (i + 2) * μ (alone (i + 1)) with hg
  have hui := hu (fun i => g i / pairProb μ i) (fun _ => rfl) i
  refine ⟨starArm (pairProb μ) i / 2 * (g (i + 1) / pairProb μ (i + 1) +
    g (i + 2) / pairProb μ (i + 2) - g i / pairProb μ i),
    mul_pos (half_pos (starArm_pos hP i)) (sub_pos.2 hui), ?_⟩
  refine (hdiv.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  · have hSi : √(pairProb μ i * pairProb μ (i + 1) * pairProb μ (i + 2)) =
        starHeight (pairProb μ) := by rw [starHeight, Fin.prod_univ_three_rotate _ i]
    have hS2 := sq_starHeight fun i => (hP i).le
    rw [Fin.prod_univ_three_rotate _ i] at hS2
    simp only [Pi.mul_apply, h00, hSi]
    have h1 := (hP i).ne'
    have h2 := (hP (i + 1)).ne'
    have h3 := (hP (i + 2)).ne'
    have h4 := hS.ne'
    rw [starArm]
    field_simp
    rw [hS2]
    ring
  · simp only [starArm, starHeight, Fin.prod_univ_three_rotate _ i, Pi.mul_apply, Pi.div_apply]

/-- **New edges can raise all star coordinates**, in the form that is used: for small `ε > 0` the
three star coordinates have grown. -/
theorem exists_eventually_starArm_lt (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ π, 0 < μ π) :
    ∃ ρ : Fin 3 → ℝ, (∀ i, 0 ≤ ρ i) ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i,
      starArm (pairProb μ) i < starArm (pairProb (lawJoin μ (triangleLaw (ε • ρ)))) i := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_hasDerivAt_starArm_pos hμ h0
  refine ⟨ρ, hρ, eventually_all.2 fun i => ?_⟩
  obtain ⟨d, hd, hdi⟩ := h i
  have hs := (hasDerivAt_iff_tendsto_slope_zero.1 hdi).mono_left (nhdsGT_le_nhdsNE 0)
  filter_upwards [hs.eventually_const_lt hd, self_mem_nhdsWithin] with ε h1 h2
  rw [zero_add, zero_smul, lawJoin_triangleLaw_zero, smul_eq_mul] at h1
  exact sub_pos.1 (pos_of_mul_pos_right h1 (inv_nonneg.2 (le_of_lt h2)))

/-! ### Repairing the base point -/

/-- **Repairing the base point.** Let `μ` be a law of the body with five positive masses, and let
`U` be a neighborhood of `μ`. There are three probabilities `r` such that every `μ'` near `μ` can be
moved over every point `P'` near `pairProb μ` by three new edges with the probabilities `r` between
the terminals and three pendant edges at the terminals, and the result lies in `U`. If `μ'` is the
law of a bond network, so is the result (`lawJoin_triangleLaw_mem_bondLaws`,
`hangAll_mem_bondLaws`). -/
theorem exists_eventually_hangAll_lawJoin_mem (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ π, 0 < μ π)
    {U : Set (Setoid (Fin 3) → ℝ)} (hU : U ∈ 𝓝 μ) :
    ∃ r : Fin 3 → ℝ, (∀ i, r i ∈ Set.Icc 0 1) ∧
      ∀ᶠ x : (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) in 𝓝 (μ, pairProb μ),
        ∃ τ : Fin 3 → ℝ, (∀ i, τ i ∈ Set.Icc 0 1) ∧
          hangAll τ (lawJoin x.1 (triangleLaw r)) ∈ U ∧
            pairProb (hangAll τ (lawJoin x.1 (triangleLaw r))) = x.2 := by
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hP : ∀ i, 0 < pairProb μ i := fun i => add_pos (h0 _) (h0 _)
  -- the result of the two moves, as a function of `r`, `μ'` and `P'`
  set f : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ := fun y i =>
    starArm y.2.2 i / starArm (pairProb (lawJoin y.2.1 (triangleLaw y.1))) i with hf
  have hjoin : Continuous fun y : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) =>
      lawJoin y.2.1 (triangleLaw y.1) :=
    continuous_lawJoin_triangleLaw.comp (by fun_prop :
      Continuous fun y : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) => (y.1, y.2.1))
  have hpair := continuous_pairProb.comp hjoin
  have hcf : ∀ r : Fin 3 → ℝ, (∀ i, 0 < pairProb (lawJoin μ (triangleLaw r)) i) →
      ContinuousAt f (r, μ, pairProb μ) := fun r hr => by
    refine continuousAt_pi.2 fun i => ContinuousAt.div ?_ ?_ (starArm_pos hr i).ne'
    · exact ContinuousAt.comp (g := fun P => starArm P i) (continuousAt_starArm (hP i).ne')
        (by fun_prop)
    · exact ContinuousAt.comp (g := fun P => starArm P i) (continuousAt_starArm (hr i).ne')
        hpair.continuousAt
  have hcF : ∀ r : Fin 3 → ℝ, (∀ i, 0 < pairProb (lawJoin μ (triangleLaw r)) i) →
      ContinuousAt (fun y : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) =>
        hangAll (f y) (lawJoin y.2.1 (triangleLaw y.1))) (r, μ, pairProb μ) := fun r hr =>
    ContinuousAt.comp (g := fun x : (Fin 3 → ℝ) × (Setoid (Fin 3) → ℝ) => hangAll x.1 x.2)
      continuous_hangAll.continuousAt ((hcf r hr).prodMk hjoin.continuousAt)
  obtain ⟨ρ, hρ, hlt⟩ := exists_eventually_starArm_lt hμ h0
  -- for `r = 0` nothing has changed
  have h00 : ∀ i, 0 < pairProb (lawJoin μ (triangleLaw 0)) i := by
    rwa [lawJoin_triangleLaw_zero]
  have hF0 : hangAll (f (0, μ, pairProb μ)) (lawJoin μ (triangleLaw 0)) = μ := by
    have h1 : f (0, μ, pairProb μ) = fun i => starArm (pairProb μ) i / starArm (pairProb μ) i := by
      simp only [hf, lawJoin_triangleLaw_zero]
    rw [h1, lawJoin_triangleLaw_zero, hangAll_starArm_div hsum hP hP,
      mul_div_cancel₀ _ (starHeight_pos hP).ne', lawOver_pairProb hsum]
  -- so a small `r = ε • ρ` does not lead far away
  have hline : Tendsto (fun ε : ℝ => (ε • ρ, μ, pairProb μ)) (𝓝[>] 0) (𝓝 (0, μ, pairProb μ)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h : Continuous fun ε : ℝ => (ε • ρ, μ, pairProb μ) := by fun_prop
    simpa using h.tendsto 0
  have hU' : interior U ∈ 𝓝 μ := interior_mem_nhds.2 hU
  have hnear := (hcF 0 h00).tendsto.comp hline
  simp only at hnear
  rw [hF0] at hnear
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε * ρ i ≤ 1 := eventually_all.2 fun i => by
    have h : Tendsto (fun ε : ℝ => ε * ρ i) (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h : Continuous fun ε : ℝ => ε * ρ i := by fun_prop
      simpa using h.tendsto 0
    exact h.eventually_le_const one_pos
  obtain ⟨ε, h1, h2, h3, h4⟩ := (hlt.and ((hnear.eventually hU').and
    (hsmall.and self_mem_nhdsWithin))).exists
  have hε : (0 : ℝ) < ε := h4
  have hr : ∀ i, (ε • ρ) i ∈ Set.Icc 0 1 := fun i => ⟨mul_nonneg hε.le (hρ i), h3 i⟩
  have hr0 : ∀ i, 0 < pairProb (lawJoin μ (triangleLaw (ε • ρ))) i := fun i =>
    (hP i).trans_le (pairProb_le_pairProb_lawJoin hsum (fun π => (h0 π).le) hr i)
  refine ⟨ε • ρ, hr, ?_⟩
  -- with this `r` fixed everything is continuous
  have hin : Continuous fun x : (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) => (ε • ρ, x) := by fun_prop
  have hin' : Tendsto (fun x : (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) => (ε • ρ, x))
    (𝓝 (μ, pairProb μ)) (𝓝 (ε • ρ, μ, pairProb μ)) := hin.tendsto _
  have hev1 := ((hcF _ hr0).tendsto.comp hin').eventually (isOpen_interior.mem_nhds h2)
  have hev2 : ∀ᶠ x : (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) in 𝓝 (μ, pairProb μ),
      ∀ i, f (ε • ρ, x) i < 1 := eventually_all.2 fun i => by
    refine (((continuous_apply i).continuousAt.comp (hcf _ hr0)).tendsto.comp
      hin').eventually_lt_const ?_
    simp only [Function.comp_apply, hf]
    rw [div_lt_one (starArm_pos hr0 i)]
    exact h1 i
  have hev3 : ∀ᶠ x : (Setoid (Fin 3) → ℝ) × (Fin 3 → ℝ) in 𝓝 (μ, pairProb μ),
      ∀ i, 0 < x.2 i ∧ 0 < pairProb (lawJoin x.1 (triangleLaw (ε • ρ))) i :=
    eventually_all.2 fun i => by
      refine Eventually.and ?_ ?_
      · exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually_const_lt (hP i)
      · exact ((continuous_apply i).comp (hpair.comp hin)).continuousAt.eventually_const_lt (hr0 i)
  filter_upwards [hev1, hev2, hev3] with x hx1 hx2 hx3
  have hx0 : ∀ i, 0 < starArm x.2 i := starArm_pos fun i => (hx3 i).1
  have hy0 := starArm_pos fun i => (hx3 i).2
  refine ⟨f (ε • ρ, x), fun i => ⟨(div_pos (hx0 i) (hy0 i)).le, (hx2 i).le⟩, interior_subset hx1,
    funext fun i => ?_⟩
  simp only [hf]
  rw [pairProb_hangAll, div_mul_div_comm, starArm_mul_starArm fun i => (hx3 i).1,
    starArm_mul_starArm fun i => (hx3 i).2, div_mul_cancel₀ _ (hx3 i).2.ne']

end Percolation
