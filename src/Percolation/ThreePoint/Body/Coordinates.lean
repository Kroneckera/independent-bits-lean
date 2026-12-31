/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.Defs
public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Laws.SmallNetworks

/-!
# The body of bond laws of three terminals: coordinates and base

A law `μ` of the partition of three terminals is described by a point on the ground and a height.
The point is `P = pairProb μ : Fin 3 → ℝ`, where `P i` is the probability that the two terminals
other than `i` are joined, and the height is `w = μ ⊤`, the probability that all three are joined.
`lawOver P w` is the vector of masses with these coordinates. The definitions of `lawOver`,
`starHeight`, `bodyBase` and `openBodyBase` are in `Percolation.ThreePoint.Body.Defs`.

* `bodyBase` is the set of all `P ∈ [0, 1]³` with `P j * P k ≤ P i` for `{i, j, k} = {0, 1, 2}`, and
  `openBodyBase` the set of all `P ∈ (0, 1)³` for which these inequalities are strict.
* `starHeight P = √(P 0 * P 1 * P 2)` and `starArm P i = starHeight P / P i`: the star with the arms
  `starArm P i` has the law `lawOver P (starHeight P)` (`starLaw_starArm`).

**The base** of the body `bondClosure (Fin 3)`:

* `notMem_openBodyBase_iff`: a point of the base lies outside the open base if and only if one of
  the three inequalities is an equality.
* `pairProb_mem_bodyBase`: every law of the body lies over the base. It lies over the open base
  exactly when its five masses are positive (`pairProb_mem_openBodyBase_iff`); otherwise its height
  is `starHeight P` (`top_eq_starHeight_of_notMem`).
* `lawOver_mem_bondClosure_iff_of_notMem`: over a point of the base outside the open base there is
  exactly one law of the body. It is the law of a path of two edges
  (`exists_lawOver_starHeight_eq_path`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Coordinates of a law -/

/-- The probability that the two terminals other than `i` are joined. -/
noncomputable def pairProb (μ : Setoid (Fin 3) → ℝ) (i : Fin 3) : ℝ := μ ⊤ + μ (alone i)

/-- `pairProb μ i` is the sum of the masses of `⊤` and of `alone i`. -/
theorem pairProb_def (μ : Setoid (Fin 3) → ℝ) (i : Fin 3) : pairProb μ i = μ ⊤ + μ (alone i) := rfl

/-- `pairProb μ k` is the connection probability of the two other terminals. -/
theorem connProb_eq_pairProb (μ : Setoid (Fin 3) → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : connProb μ i j = pairProb μ k :=
  connProb_fin_three μ hij hik hjk

/-- The connection probabilities depend continuously on the law. -/
@[fun_prop]
theorem continuous_pairProb : Continuous pairProb :=
  continuous_pi fun _ => (continuous_apply _).add (continuous_apply _)

@[simp]
theorem lawOver_top (P : Fin 3 → ℝ) (w : ℝ) : lawOver P w ⊤ = w := ite_eq_left rfl

@[simp]
theorem lawOver_bot (P : Fin 3 → ℝ) (w : ℝ) : lawOver P w ⊥ = 1 - ∑ i, P i + 2 * w := by
  rw [lawOver, ite_eq_right bot_ne_top, ite_eq_left rfl]

@[simp]
theorem lawOver_alone (P : Fin 3 → ℝ) (w : ℝ) (i : Fin 3) : lawOver P w (alone i) = P i - w := by
  rw [lawOver, ite_eq_right (alone_fin_three_ne_top i), ite_eq_right (alone_fin_three_ne_bot i)]
  simp [alone_fin_three_injective.eq_iff]

/-- `lawOver P w` has total mass one. -/
@[simp]
theorem sum_lawOver (P : Fin 3 → ℝ) (w : ℝ) : ∑ π, lawOver P w π = 1 := by
  rw [sum_setoid_fin_three]
  simp only [lawOver_bot, lawOver_top, lawOver_alone, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

@[simp]
theorem pairProb_lawOver (P : Fin 3 → ℝ) (w : ℝ) : pairProb (lawOver P w) = P :=
  funext fun i => by rw [pairProb_def, lawOver_top, lawOver_alone, add_sub_cancel]

@[simp]
theorem isolProb_lawOver (P : Fin 3 → ℝ) (w : ℝ) (i : Fin 3) :
    isolProb (lawOver P w) i = 1 - ∑ j, P j + P i + w := by
  rw [isolProb_fin_three, lawOver_bot, lawOver_alone]
  ring

/-- A law of total mass one is given by its connection probabilities and its mass at `⊤`. -/
theorem lawOver_pairProb {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) :
    lawOver (pairProb μ) (μ ⊤) = μ := by
  rw [sum_setoid_fin_three] at hμ
  refine eq_of_masses ?_ (lawOver_top _ _) fun i => by rw [lawOver_alone, pairProb_def]; ring
  rw [lawOver_bot]
  simp only [pairProb_def, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- Two laws of total mass one with the same connection probabilities and the same mass at `⊤` are
equal. -/
theorem eq_lawOver {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) {P : Fin 3 → ℝ} {w : ℝ}
    (hP : pairProb μ = P) (hw : μ ⊤ = w) : μ = lawOver P w := by
  rw [← hP, ← hw, lawOver_pairProb hμ]

/-- The masses of `lawOver P w` depend continuously on `P` and `w`. -/
@[fun_prop]
theorem continuous_lawOver : Continuous fun x : (Fin 3 → ℝ) × ℝ => lawOver x.1 x.2 := by
  refine continuous_pi fun π => ?_
  unfold lawOver
  split_ifs <;> try fun_prop
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs <;> fun_prop

/-- Over a fixed point the masses are affine functions of the height. -/
theorem lawOver_lineMap (P : Fin 3 → ℝ) (v w t : ℝ) :
    AffineMap.lineMap (lawOver P v) (lawOver P w) t = lawOver P (AffineMap.lineMap v w t) := by
  refine eq_lawOver ?_ (funext fun i => ?_) ?_
  · simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, sum_lawOver]
    ring
  · simp only [pairProb_def, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, lawOver_top, lawOver_alone]
    ring
  · simp [AffineMap.lineMap_apply_module]

/-- The segment between two laws over the same point `P` consists of the laws over `P` whose heights
lie between the two heights. -/
theorem segment_lawOver (P : Fin 3 → ℝ) (v w : ℝ) :
    segment ℝ (lawOver P v) (lawOver P w) = lawOver P '' Set.uIcc v w := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap, segment_eq_image_lineMap, Set.image_image]
  exact Set.image_congr fun t _ => lawOver_lineMap P v w t

/-! ### The star over a point -/

/-- The star coordinate of `P` at the terminal `i`: the probability of the arm at `i` in the star
with the connection probabilities `P`. -/
noncomputable def starArm (P : Fin 3 → ℝ) (i : Fin 3) : ℝ := starHeight P / P i

theorem starHeight_nonneg (P : Fin 3 → ℝ) : 0 ≤ starHeight P := Real.sqrt_nonneg _

theorem sq_starHeight {P : Fin 3 → ℝ} (hP : ∀ i, 0 ≤ P i) : starHeight P ^ 2 = ∏ i, P i :=
  Real.sq_sqrt (prod_nonneg fun i _ => hP i)

theorem starHeight_pos {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) : 0 < starHeight P :=
  Real.sqrt_pos.2 (prod_pos fun i _ => hP i)

/-- The height of the star depends continuously on the base point. -/
@[fun_prop]
theorem continuous_starHeight : Continuous starHeight := by
  unfold starHeight
  fun_prop

theorem starArm_pos {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) (i : Fin 3) : 0 < starArm P i :=
  div_pos (starHeight_pos hP) (hP i)

/-- The star coordinate at `i` is a continuous function of the base point where `P i ≠ 0`. -/
theorem continuousAt_starArm {P : Fin 3 → ℝ} {i : Fin 3} (hP : P i ≠ 0) :
    ContinuousAt (fun P => starArm P i) P :=
  continuous_starHeight.continuousAt.div (continuous_apply i).continuousAt hP

/-- The arms of the star over `P` at two terminals multiply to their connection probability. -/
theorem starArm_mul_starArm {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) (i : Fin 3) :
    starArm P (i + 1) * starArm P (i + 2) = P i := by
  have h := sq_starHeight fun i => (hP i).le
  rw [Fin.prod_univ_three_rotate P i] at h
  have h1 := hP (i + 1)
  have h2 := hP (i + 2)
  rw [starArm, starArm, div_mul_div_comm, ← sq, h]
  field_simp

/-- The product of the three arms of the star over `P` is its height. -/
theorem prod_starArm {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) : ∏ i, starArm P i = starHeight P := by
  rw [Fin.prod_univ_three_rotate _ 0, mul_assoc, starArm_mul_starArm hP, starArm,
    div_mul_cancel₀ _ (hP 0).ne']

/-- The square of the star coordinate at `i` is `P j * P k / P i`. -/
theorem sq_starArm {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) (i : Fin 3) :
    starArm P i ^ 2 = P (i + 1) * P (i + 2) / P i := by
  have h := hP i
  rw [starArm, div_pow, sq_starHeight fun i => (hP i).le, Fin.prod_univ_three_rotate P i]
  field_simp

/-- **The star over `P`**: the star with the arms `starArm P i` has the connection probabilities `P`
and the height `starHeight P`. -/
theorem starLaw_starArm {P : Fin 3 → ℝ} (hP : ∀ i, 0 < P i) :
    starLaw (starArm P) = lawOver P (starHeight P) := by
  refine eq_lawOver (sum_starLaw _) (funext fun i => ?_) ?_
  · obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
    rw [← connProb_eq_pairProb _ h12 h01.symm h02.symm, connProb_starLaw _ h12,
      starArm_mul_starArm hP]
  · rw [starLaw_top _ (by simp), prod_starArm hP]

/-- The law of the star with three equal arms. -/
theorem starLaw_const (t : ℝ) :
    starLaw (fun _ : Fin 3 => t) = lawOver (fun _ => t ^ 2) (t ^ 3) := by
  refine eq_lawOver (sum_starLaw _) (funext fun i => ?_) ?_
  · obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
    rw [← connProb_eq_pairProb _ h12 h01.symm h02.symm, connProb_starLaw _ h12, sq]
  · rw [starLaw_top _ (by simp), prod_const, card_univ, Fintype.card_fin]

/-! ### The base -/

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ}

theorem openBodyBase_subset_bodyBase : openBodyBase ⊆ bodyBase := fun _ h i =>
  ⟨Set.Ioo_subset_Icc_self (h i).1, (h i).2.le⟩

/-- `openBodyBase` is an open set. -/
theorem isOpen_openBodyBase : IsOpen openBodyBase := by
  have : openBodyBase = ⋂ i, {P | P i ∈ Set.Ioo 0 1 ∧ P (i + 1) * P (i + 2) < P i} := by
    ext P
    simp [openBodyBase]
  rw [this]
  refine isOpen_iInter_of_finite fun i => IsOpen.and ?_ ?_
  · exact isOpen_Ioo.preimage (continuous_apply i)
  · exact isOpen_lt (by fun_prop) (by fun_prop)

/-- **The open base in star coordinates is the open cube.** -/
theorem mem_openBodyBase_iff_starArm (hP : ∀ i, 0 < P i) :
    P ∈ openBodyBase ↔ ∀ i, starArm P i < 1 := by
  have key : ∀ i, starArm P i < 1 ↔ P (i + 1) * P (i + 2) < P i := fun i => by
    rw [← sq_lt_one_iff₀ (starArm_pos hP i).le, sq_starArm hP, div_lt_one (hP i)]
  refine ⟨fun h i => (key i).2 (h i).2, fun h i => ⟨⟨hP i, ?_⟩, (key i).1 (h i)⟩⟩
  rw [← starArm_mul_starArm hP i]
  exact (mul_le_of_le_one_right (starArm_pos hP _).le (h _).le).trans_lt (h _)

/-- **The boundary of the base**: a point of the base lies outside the open base if and only if one
of the three inequalities `P j * P k ≤ P i` is an equality. -/
theorem notMem_openBodyBase_iff (hP : P ∈ bodyBase) :
    P ∉ openBodyBase ↔ ∃ i, P (i + 1) * P (i + 2) = P i := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ h => (h i).2.ne hi⟩
  by_contra! hne
  refine h fun i => ⟨⟨(hP i).1.1.lt_of_ne fun h0 => ?_, (hP i).1.2.lt_of_ne fun h1 => ?_⟩,
    (hP i).2.lt_of_ne (hne i)⟩
  · -- if `P i = 0`, the inequality at `i` is an equality
    exact hne i (le_antisymm (hP i).2 (h0 ▸ mul_nonneg (hP _).1.1 (hP _).1.1))
  · -- if `P i = 1`, the two others are equal
    obtain ⟨e1, e2, e3, e4⟩ := Fin.three_add_add i
    have h2 := (hP (i + 1)).2
    have h3 := (hP (i + 2)).2
    refine hne (i + 1) ?_
    rw [e1, e2, h1, mul_one] at h2 ⊢
    rw [e3, e4, h1, one_mul] at h3
    exact le_antisymm h2 h3

/-- **Every law of the body lies over the base.** -/
theorem pairProb_mem_bodyBase (hμ : μ ∈ bondClosure (Fin 3)) : pairProb μ ∈ bodyBase := by
  intro i
  obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
  have hnn := nonneg_of_mem_bondClosure hμ
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  rw [sum_setoid_fin_three_of_ne μ h01 h02 h12] at hsum
  have h := rootCov_nonneg hμ h01 h02 h12
  rw [rootCov_def, connProb_eq_pairProb μ h01 h02 h12,
    connProb_eq_pairProb μ h02 h01 h12.symm] at h
  have ha := hnn (alone i)
  rw [pairProb_def μ i]
  refine ⟨⟨add_nonneg (hnn _) ha, ?_⟩, by linarith⟩
  linarith [hnn ⊥, hnn (alone (i + 1)), hnn (alone (i + 2))]

/-- A law of the body with a zero mass has the height `starHeight` and does not lie over the open
base. -/
theorem notMem_openBodyBase_of_eq_zero (hμ : μ ∈ bondClosure (Fin 3)) (h : ∃ π, μ π = 0) :
    pairProb μ ∉ openBodyBase ∧ μ ⊤ = starHeight (pairProb μ) := by
  -- some mass `μ (alone i)` and the covariance at the root `i` vanish
  obtain ⟨i, j, k, hij, hik, hjk, hi, hv⟩ : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      μ (alone i) = 0 ∧ rootCov μ i j k = 0 := by
    have hc := bondClosure_subset_cubicRegion hμ
    obtain ⟨π, hπ⟩ := h
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    · exact exists_alone_eq_zero_of_bot_mul_top_eq_zero hc (by rw [hπ, zero_mul])
    · exact exists_alone_eq_zero_of_bot_mul_top_eq_zero hc (by rw [hπ, mul_zero])
    · obtain ⟨j, k, hij, hik, hjk⟩ := Fin.exists_ne_ne_ne i
      have h := rootCov_sq_le_of_mem_bondClosure hμ hij hik hjk
      rw [hπ, mul_zero] at h
      exact ⟨i, j, k, hij, hik, hjk, hπ,
        (pow_eq_zero_iff two_ne_zero).1 (h.antisymm (sq_nonneg _))⟩
  rw [rootCov_def, connProb_eq_pairProb μ hij hik hjk, connProb_eq_pairProb μ hik hij hjk.symm,
    sub_eq_zero] at hv
  have hPi : pairProb μ i = μ ⊤ := by rw [pairProb_def, hi, add_zero]
  constructor
  · intro hP
    have h := (hP i).2
    have hjk' : j = i + 1 ∧ k = i + 2 ∨ j = i + 2 ∧ k = i + 1 := by
      clear hv hPi hi h
      decide +revert
    rcases hjk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · linarith
  · rw [starHeight, Fin.prod_univ_three_of_ne hij hik hjk, hPi, mul_assoc,
      mul_comm (pairProb μ j), ← hv, Real.sqrt_mul_self (nonneg_of_mem_bondClosure hμ ⊤)]

/-- **Positive masses.** A law of the body lies over the open base if and only if its five masses
are positive. -/
theorem pairProb_mem_openBodyBase_iff (hμ : μ ∈ bondClosure (Fin 3)) :
    pairProb μ ∈ openBodyBase ↔ ∀ π, 0 < μ π := by
  refine ⟨fun h π => (nonneg_of_mem_bondClosure hμ π).lt_of_ne fun h0 =>
    (notMem_openBodyBase_of_eq_zero hμ ⟨π, h0.symm⟩).1 h, fun h i => ?_⟩
  obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  rw [sum_setoid_fin_three_of_ne μ h01 h02 h12] at hsum
  have hc := rootCov_nonneg hμ h01 h02 h12
  rw [rootCov_def, connProb_eq_pairProb μ h01 h02 h12,
    connProb_eq_pairProb μ h02 h01 h12.symm] at hc
  have ha := h (alone i)
  rw [pairProb_def μ i]
  refine ⟨⟨add_pos (h _) ha, ?_⟩, by linarith⟩
  linarith [h ⊥, h (alone (i + 1)), h (alone (i + 2))]

/-- A law of the body that does not lie over the open base has the height `starHeight`. -/
theorem top_eq_starHeight_of_notMem (hμ : μ ∈ bondClosure (Fin 3))
    (h : pairProb μ ∉ openBodyBase) : μ ⊤ = starHeight (pairProb μ) := by
  refine (notMem_openBodyBase_of_eq_zero hμ ?_).2
  by_contra! h0
  exact h ((pairProb_mem_openBodyBase_iff hμ).2 fun π =>
    (nonneg_of_mem_bondClosure hμ π).lt_of_ne (h0 π).symm)

/-- Over a point of the base with `P j * P k = P i` the law of height `starHeight P` is the law of a
path of two edges with the middle vertex `i`. -/
theorem exists_lawOver_starHeight_eq_path (hP : P ∈ bodyBase) (h : P ∉ openBodyBase) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ lawOver P (starHeight P) =
      lawJoin (hyperedgeLaw {i, j} (P k)) (hyperedgeLaw {i, k} (P j)) := by
  obtain ⟨i, hi⟩ := (notMem_openBodyBase_iff hP).1 h
  obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
  have hw : starHeight P = P i := by
    rw [starHeight, Fin.prod_univ_three_rotate P i, mul_assoc, hi, Real.sqrt_mul_self (hP i).1.1]
  refine ⟨i, i + 1, i + 2, h01, h02, h12, ?_⟩
  have e1 := connProb_eq_pairProb (lawOver P (starHeight P)) h01 h02 h12
  have e2 := connProb_eq_pairProb (lawOver P (starHeight P)) h02 h01 h12.symm
  rw [pairProb_lawOver] at e1 e2
  rw [← pathLaw_def, eq_pathLaw_of_alone_eq_zero (sum_lawOver _ _) h01 h02 h12
    (by rw [lawOver_alone, hw, sub_self])
    (by rw [rootCov_def, e1, e2, lawOver_top, hw, ← hi, mul_comm, sub_self]), e1, e2]

/-- Over a point of the base outside the open base there is a law of a network with two edges and
without hidden vertices. -/
theorem lawOver_starHeight_mem_boundedBondLaws (hP : P ∈ bodyBase) (h : P ∉ openBodyBase) :
    lawOver P (starHeight P) ∈ boundedBondLaws (Fin 3) 0 2 := by
  obtain ⟨i, j, k, hij, hik, -, he⟩ := exists_lawOver_starHeight_eq_path hP h
  rw [he]
  exact lawJoin_mem_boundedBondLaws
    (hyperedgeLaw_mem_boundedBondLaws _ (hP k).1 (card_pair hij).le)
    (hyperedgeLaw_mem_boundedBondLaws _ (hP j).1 (card_pair hik).le)

/-- **One law over each boundary point.** Over a point `P` of the base outside the open base there
is exactly one law of the body. Its height is `starHeight P`. -/
theorem lawOver_mem_bondClosure_iff_of_notMem (hP : P ∈ bodyBase) (h : P ∉ openBodyBase) {w : ℝ} :
    lawOver P w ∈ bondClosure (Fin 3) ↔ w = starHeight P := by
  refine ⟨fun hμ => ?_, ?_⟩
  · have h1 := top_eq_starHeight_of_notMem hμ (by rwa [pairProb_lawOver])
    rwa [lawOver_top, pairProb_lawOver] at h1
  · rintro rfl
    exact bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
      (lawOver_starHeight_mem_boundedBondLaws hP h))

/-- The star over a point of the open base is the law of a bond network. -/
theorem lawOver_starHeight_mem_bondLaws (hP : P ∈ openBodyBase) :
    lawOver P (starHeight P) ∈ bondLaws (Fin 3) := by
  have h0 : ∀ i, 0 < P i := fun i => (hP i).1.1
  rw [← starLaw_starArm h0]
  exact boundedBondLaws_subset_bondLaws _ _ (starLaw_mem_boundedBondLaws fun i =>
    ⟨(starArm_pos h0 i).le, ((mem_openBodyBase_iff_starArm h0).1 hP i).le⟩)

end Percolation
