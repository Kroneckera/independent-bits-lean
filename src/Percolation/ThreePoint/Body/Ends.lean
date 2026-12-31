/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.FloorRoof
public import Percolation.ThreePoint.Isolation.Constant

/-!
# The two ends of the roof

The roof `bodyRoof P` is the largest probability that three terminals of a bond network are joined,
for given connection probabilities `P`, over all networks and their limits. Its value is not known.
This file describes it near `P = (0, 0, 0)` and near `P = (1, 1, 1)`.

**Small connection probabilities.** Let `starRatioConst` be the best constant `C` in
`μ ⊤ ≤ C * √(P₀₁ * P₀₂ * P₁₂)` for the laws of the body, and let `roofRatio P` be the quotient
`bodyRoof P / starHeight P`. As a function of the star coordinates `t ∈ (0, 1)³` the ratio

* is continuous (`continuousOn_roofRatio_starPoint`) and does not increase in any variable
  (`antitoneOn_roofRatio_starPoint`), and
* tends to `starRatioConst` as `t → 0` (`tendsto_roofRatio_starPoint`).
* In particular `bodyRoof (p, p, p) / p ^ (3 / 2)` tends to `starRatioConst` as `p → 0`
  (`tendsto_bodyRoof_const_div`), and `starRatioConst` is the supremum of the ratio over the open
  base (`isLUB_roofRatio`).

**Connection probabilities near one.** Let `κ = bestIsolationExponent (Fin 3)`, and let `ω(p)` be
the probability that no two terminals are joined, for the law on the roof over `(p, p, p)`
(`roofBot p`).

* `roofBot_pos`, `roofBot_le_rpow`: `0 < ω(p) ≤ (1 - p) ^ (3 / κ)` for `0 < p < 1`.
* `tendsto_log_roofBot_div_log`: `log ω(p) / log (1 - p)` tends to `3 / κ` as `p → 1`.

The lower bound joins many copies of one symmetric law whose isolation exponent is nearly the best
one, and brings the result over `(p, p, p)` by pendant edges; these do not lower the mass at `⊥`.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ}

/-! ### The point with given star coordinates -/

/-- The connection probabilities of the star with the arms `t`. -/
def starPoint (t : Fin 3 → ℝ) (i : Fin 3) : ℝ := t (i + 1) * t (i + 2)

@[fun_prop]
theorem continuous_starPoint : Continuous starPoint := by
  unfold starPoint
  fun_prop

theorem starPoint_pos {t : Fin 3 → ℝ} (ht : ∀ i, 0 < t i) (i : Fin 3) : 0 < starPoint t i :=
  mul_pos (ht _) (ht _)

/-- The star with positive arms `t` has the height `t 0 * t 1 * t 2`. -/
theorem starHeight_starPoint {t : Fin 3 → ℝ} (ht : ∀ i, 0 < t i) :
    starHeight (starPoint t) = ∏ i, t i := by
  have h : ∏ i, starPoint t i = (∏ i, t i) ^ 2 := by
    obtain ⟨e1, e2, e3, e4⟩ := Fin.three_add_add 0
    simp only [Fin.prod_univ_three_rotate _ 0, starPoint, e1, e2, e3, e4]
    ring
  rw [starHeight, h, Real.sqrt_sq (prod_pos fun i _ => ht i).le]

/-- `starPoint` is the inverse of the star coordinates. -/
theorem starArm_starPoint {t : Fin 3 → ℝ} (ht : ∀ i, 0 < t i) : starArm (starPoint t) = t := by
  funext i
  have h1 := (ht (i + 1)).ne'
  have h2 := (ht (i + 2)).ne'
  rw [starArm, starHeight_starPoint ht, starPoint, Fin.prod_univ_three_rotate t i]
  field_simp

/-- The stars with arms in `(0, 1)` lie over the open base. -/
theorem starPoint_mem_openBodyBase {t : Fin 3 → ℝ} (ht : ∀ i, t i ∈ Set.Ioo 0 1) :
    starPoint t ∈ openBodyBase := by
  rw [mem_openBodyBase_iff_starArm (starPoint_pos fun i => (ht i).1),
    starArm_starPoint fun i => (ht i).1]
  exact fun i => (ht i).2

/-! ### Small connection probabilities -/

/-- The ratio of the height of the roof to the height of the star. -/
noncomputable def roofRatio (P : Fin 3 → ℝ) : ℝ := bodyRoof P / starHeight P

/-- **A ratio that is possible over one point is possible over every point with smaller star
coordinates**: the ratio of a law of the body is at most the ratio of the roof there. -/
theorem div_starHeight_le_roofRatio (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ i, 0 < pairProb μ i)
    (hP : P ∈ openBodyBase) (hle : ∀ i, starArm P i ≤ starArm (pairProb μ) i) :
    μ ⊤ / starHeight (pairProb μ) ≤ roofRatio P := by
  have hP0 : ∀ i, 0 < P i := fun i => (hP i).1.1
  have h := hangAll_mem_bondClosure (τ := fun i => starArm P i / starArm (pairProb μ) i)
    (fun i => ⟨(div_pos (starArm_pos hP0 i) (starArm_pos h0 i)).le,
      div_le_one_of_le₀ (hle i) (starArm_pos h0 i).le⟩) hμ
  rw [hangAll_starArm_div (sum_eq_one_of_mem_bondClosure hμ) h0 hP0] at h
  rw [roofRatio, le_div_iff₀ (starHeight_pos hP0), mul_comm]
  exact (isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).2 h

/-- Over the open base the ratio of the roof is at most `starRatioConst`. -/
theorem roofRatio_le_starRatioConst (hP : P ∈ openBodyBase) : roofRatio P ≤ starRatioConst := by
  have hP0 : ∀ i, 0 < P i := fun i => (hP i).1.1
  have hprod : connProb (lawOver P (bodyRoof P)) 0 1 * connProb (lawOver P (bodyRoof P)) 0 2 *
      connProb (lawOver P (bodyRoof P)) 1 2 = ∏ i, P i :=
    (prod_connProb_eq _).trans (prod_congr rfl fun i _ => congrFun (pairProb_lawOver _ _) i)
  have h := top_div_sqrt_le_starRatioConst
    (isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).1
    (by rw [hprod]; exact prod_pos fun i _ => hP0 i)
  rwa [hprod, lawOver_top] at h

/-- The ratio of the roof is a continuous function of the star coordinates in `(0, 1)³`. -/
theorem continuousOn_roofRatio_starPoint :
    ContinuousOn (fun t => roofRatio (starPoint t)) {t | ∀ i, t i ∈ Set.Ioo 0 1} := by
  refine ContinuousOn.div ?_ ?_ fun t ht =>
    (starHeight_pos (starPoint_pos fun i => (ht i).1)).ne'
  · exact continuousOn_bodyRoof.comp continuous_starPoint.continuousOn fun t ht =>
      openBodyBase_subset_bodyBase (starPoint_mem_openBodyBase ht)
  · exact (continuous_starHeight.comp continuous_starPoint).continuousOn

/-- The ratio of the roof does not increase in any star coordinate. -/
theorem antitoneOn_roofRatio_starPoint :
    AntitoneOn (fun t => roofRatio (starPoint t)) {t | ∀ i, t i ∈ Set.Ioo 0 1} := by
  intro s hs t ht hst
  have ht' := starPoint_mem_openBodyBase ht
  have h := div_starHeight_le_roofRatio (P := starPoint s)
    (isGreatest_bodyRoof (openBodyBase_subset_bodyBase ht')).1
    (by rw [pairProb_lawOver]; exact fun i => (ht' i).1.1) (starPoint_mem_openBodyBase hs)
    (fun i => by
      rw [pairProb_lawOver, starArm_starPoint fun i => (hs i).1,
        starArm_starPoint fun i => (ht i).1]
      exact hst i)
  rwa [pairProb_lawOver, lawOver_top] at h

/-- For every number below `starRatioConst` the ratio of the roof is larger at all points of the
open base with sufficiently small star coordinates. -/
private theorem exists_forall_lt_roofRatio {c : ℝ} (hc : c < starRatioConst) :
    ∃ ε > 0, ∀ P ∈ openBodyBase, (∀ i, starArm P i ≤ ε) → c < roofRatio P := by
  have : Nonempty {μ : Setoid (Fin 3) → ℝ // μ ∈ bondClosure (Fin 3) ∧
      0 < connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2} := by
    refine ⟨starLaw fun _ => 1, bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
      (starLaw_mem_boundedBondLaws fun _ => ⟨zero_le_one, le_rfl⟩)), ?_⟩
    simp (disch := decide) only [connProb_starLaw]
    norm_num
  rw [starRatioConst_def] at hc
  obtain ⟨⟨μ, hμ, hpos⟩, hlt⟩ := exists_lt_of_lt_ciSup hc
  have h0 : ∀ i, 0 < pairProb μ i := fun i => by
    rw [prod_connProb_eq] at hpos
    have hnn := nonneg_of_mem_bondClosure hμ
    exact (add_nonneg (hnn _) (hnn _)).lt_of_ne fun h =>
      hpos.ne' (prod_eq_zero (mem_univ i) h.symm)
  refine ⟨univ.inf' univ_nonempty (starArm (pairProb μ)),
    (lt_inf'_iff _).2 fun i _ => starArm_pos h0 i, fun P hP hle => ?_⟩
  have h := div_starHeight_le_roofRatio hμ h0 hP fun i =>
    (hle i).trans (inf'_le _ (mem_univ i))
  refine lt_of_lt_of_le ?_ h
  rw [starHeight]
  simpa only [prod_connProb_eq, pairProb_def] using hlt

/-- **The roof near `(0, 0, 0)`**: as the star coordinates tend to zero, the ratio of the roof tends
to `starRatioConst`. -/
theorem tendsto_roofRatio_starPoint : Tendsto (fun t => roofRatio (starPoint t))
    (𝓝[{t | ∀ i, t i ∈ Set.Ioo 0 1}] 0) (𝓝 starRatioConst) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨ε, hε, h⟩ := exists_forall_lt_roofRatio hc
    have hsmall : ∀ᶠ t : Fin 3 → ℝ in 𝓝 0, ∀ i, t i < ε := eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually_lt_const (by simpa using hε)
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t h1 h2
    refine h _ (starPoint_mem_openBodyBase h2) fun i => ?_
    rw [starArm_starPoint fun i => (h2 i).1]
    exact (h1 i).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (roofRatio_le_starRatioConst (starPoint_mem_openBodyBase ht)).trans_lt hc

/-- `starRatioConst` is the supremum of the ratio of the roof over the open base. -/
theorem isLUB_roofRatio : IsLUB (roofRatio '' openBodyBase) starRatioConst := by
  refine ⟨?_, fun b hb => not_lt.1 fun hlt => ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact roofRatio_le_starRatioConst hP
  · obtain ⟨ε, hε, h⟩ := exists_forall_lt_roofRatio hlt
    have ht : ∀ _ : Fin 3, min ε (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 := fun _ =>
      ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hP := starPoint_mem_openBodyBase ht
    refine (h _ hP fun i => ?_).not_ge (hb ⟨_, hP, rfl⟩)
    rw [starArm_starPoint fun i => (ht i).1]
    exact min_le_left _ _

/-- **Three equal small connection probabilities**: `bodyRoof (p, p, p) / p ^ (3 / 2)` tends to
`starRatioConst` as `p → 0`. -/
theorem tendsto_bodyRoof_const_div :
    Tendsto (fun p : ℝ => bodyRoof (fun _ => p) / p ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 starRatioConst) := by
  have h : Tendsto (fun p : ℝ => fun _ : Fin 3 => √p) (𝓝[>] 0)
      (𝓝[{t | ∀ i, t i ∈ Set.Ioo 0 1}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun i => ?_
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)]
        with p h1 h2 i
      exact ⟨Real.sqrt_pos.2 h1, (Real.sqrt_lt' one_pos).2 (by simpa using h2)⟩
  refine (tendsto_roofRatio_starPoint.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp : (0 : ℝ) < p := hp
  have h1 : starPoint (fun _ => √p) = fun _ => p := funext fun i => Real.mul_self_sqrt hp.le
  rw [Function.comp_apply, h1, roofRatio, starHeight_const hp.le]

/-! ### Connection probabilities near one -/

/-- The probability that no two terminals are joined, for the law on the roof with three equal
connection probabilities `p`. -/
noncomputable def roofBot (p : ℝ) : ℝ := lawOver (fun _ => p) (bodyRoof fun _ => p) ⊥

/-- The law on the roof has the height `1 - 3 / 2 * (1 - p) + roofBot p / 2`. -/
theorem bodyRoof_const_eq (p : ℝ) :
    bodyRoof (fun _ => p) = 1 - 3 / 2 * (1 - p) + 1 / 2 * roofBot p := by
  rw [roofBot, lawOver_bot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `roofBot p` is the largest mass at `⊥` of a law of the body with three equal connection
probabilities `p`. -/
theorem bot_le_roofBot {p : ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (h : ∀ i, pairProb μ i = p) : μ ⊥ ≤ roofBot p := by
  have h1 : pairProb μ = fun _ => p := funext h
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have h2 := (mem_bondClosure_iff.1 hμ).2.2.2
  rw [← lawOver_pairProb hsum, h1, lawOver_bot, roofBot, lawOver_bot]
  rw [h1] at h2
  linarith

/-- The law on the roof over `(p, p, p)` gives positive mass to `⊥`. -/
theorem roofBot_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < roofBot p := by
  have hP := const_mem_openBodyBase hp
  refine (pairProb_mem_openBodyBase_iff
    (isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).1).1 ?_ ⊥
  rwa [pairProb_lawOver]

/-- **The upper bound near one**: `ω(p) ≤ (1 - p) ^ (3 / κ)`, where `κ` is the best isolation
exponent for three terminals. -/
theorem roofBot_le_rpow {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    roofBot p ≤ (1 - p) ^ (3 / bestIsolationExponent (Fin 3)) := by
  have hκ : 0 < bestIsolationExponent (Fin 3) := two_pos.trans_le (two_le_bestIsolationExponent _)
  have hω := roofBot_pos hp
  have hP := const_mem_openBodyBase hp
  have hμ := (isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).1
  have h := rpow_bestIsolationExponent_le hμ
  -- the common isolation probability is `(1 - p + ω) / 2`, hence at most `1 - p`
  have hI : ∀ i, isolProb (lawOver (fun _ => p) (bodyRoof fun _ => p)) i =
      (1 - p + roofBot p) / 2 := fun i => by
    rw [isolProb_lawOver, bodyRoof_const_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hle : roofBot p ≤ 1 - p := by
    have h1 := nonneg_of_mem_bondClosure hμ (alone 0)
    have h2 := isolProb_fin_three (lawOver (fun _ => p) (bodyRoof fun _ => p)) 0
    rw [hI] at h2
    have h3 : lawOver (fun _ => p) (bodyRoof fun _ => p) ⊥ = roofBot p := rfl
    linarith
  rw [prod_congr rfl fun i _ => hI i, prod_const, card_univ, Fintype.card_fin] at h
  have h1 : roofBot p ^ bestIsolationExponent (Fin 3) ≤ (1 - p) ^ (3 : ℝ) := by
    refine h.trans ?_
    rw [← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  calc roofBot p = (roofBot p ^ bestIsolationExponent (Fin 3)) ^
        (1 / bestIsolationExponent (Fin 3)) := by
        rw [← Real.rpow_mul hω.le, mul_one_div_cancel hκ.ne', Real.rpow_one]
    _ ≤ ((1 - p) ^ (3 : ℝ)) ^ (1 / bestIsolationExponent (Fin 3)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hω.le _) h1 (by positivity)
    _ = (1 - p) ^ (3 / bestIsolationExponent (Fin 3)) := by
        rw [← Real.rpow_mul (by linarith [hp.2]), mul_one_div]

/-- Renaming the terminals by a bijection does not change the mass at `⊥`. -/
private theorem lawComap_equiv_bot {T T' : Type*} [Finite T] (e : T' ≃ T) (μ : Setoid T → ℝ) :
    lawComap e μ ⊥ = μ ⊥ := by
  rw [lawComap_apply_eq_lawProb, ← lawProb_singleton μ ⊥]
  congr 1
  ext π
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h => Setoid.ext fun x y => ⟨fun hxy => ?_, fun hxy => hxy ▸ π.refl' x⟩, ?_⟩
  · have h1 : π.comap e (e.symm x) (e.symm y) := by
      rw [Setoid.comap_rel, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    rw [h] at h1
    exact e.symm.injective h1
  · rintro rfl
    exact Setoid.ext fun x y => ⟨fun h => e.injective h, fun h => congrArg e h⟩

/-- Renaming the terminals by a bijection renames the isolation probabilities. -/
private theorem isolProb_lawComap_equiv {T T' : Type*} [Finite T] [Finite T'] (e : T' ≃ T)
    (μ : Setoid T → ℝ) (i : T') : isolProb (lawComap e μ) i = isolProb μ (e i) := by
  rw [isolProb_def, isolProb_def, lawProb_lawComap]
  congr 1
  ext π
  simp only [Set.mem_ofPred_eq, Setoid.comap_rel]
  exact ⟨fun h j hj => by
      have h1 := h (e.symm j) (by rwa [e.apply_symm_apply])
      rw [← h1, e.apply_symm_apply],
    fun h j hj => e.injective (h _ hj)⟩

/-- **Many copies of a symmetric law.** From a law `μ` of the body one gets, for every `n`, a law of
the body with the mass `(μ ⊥) ^ (3 n)` at `⊥` whose three isolation probabilities are all equal to
`(I₀ * I₁ * I₂) ^ n`. -/
private theorem exists_symmetric_pow (hμ : μ ∈ bondClosure (Fin 3)) (n : ℕ) :
    ∃ ν ∈ bondClosure (Fin 3), ν ⊥ = (μ ⊥ ^ 3) ^ n ∧
      ∀ i, isolProb ν i = (∏ l, isolProb μ l) ^ n := by
  induction n with
  | zero =>
    refine ⟨triangleLaw 0, bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
      (triangleLaw_mem_boundedBondLaws fun _ => ⟨le_rfl, zero_le_one⟩)), ?_, fun i => ?_⟩
    · simp [triangleLaw_bot]
    · simp [isolProb_triangleLaw]
  | succ n ih =>
    obtain ⟨ν, hν, h1, h2⟩ := ih
    refine ⟨lawJoin ν (lawJoin μ (lawJoin (lawComap (Equiv.addRight 1) μ)
      (lawComap (Equiv.addRight 2) μ))), lawJoin_mem_bondClosure hν (lawJoin_mem_bondClosure hμ
        (lawJoin_mem_bondClosure (lawComap_mem_bondClosure _ hμ)
          (lawComap_mem_bondClosure _ hμ))), ?_, fun i => ?_⟩
    · simp only [lawJoin_apply_bot, lawComap_equiv_bot, h1]
      ring
    · simp only [isolProb_lawJoin, isolProb_lawComap_equiv, h2]
      rw [Fin.prod_univ_three_rotate (isolProb μ) i, Equiv.coe_addRight, Equiv.coe_addRight]
      ring

/-- Pendant edges do not lower the mass at `⊥`. -/
private theorem bot_le_hangAll_bot (hμ : ∀ π, 0 ≤ μ π) {τ : Fin 3 → ℝ}
    (hτ : ∀ i, τ i ∈ Set.Icc 0 1) : μ ⊥ ≤ hangAll τ μ ⊥ := by
  have h : ∀ (i : Fin 3) {q : ℝ} {ν : Setoid (Fin 3) → ℝ}, q ∈ Set.Icc (0 : ℝ) 1 →
      (∀ π, 0 ≤ ν π) → ν ⊥ ≤ lawThin i q ν ⊥ ∧ ∀ π, 0 ≤ lawThin i q ν π := by
    intro i q ν hq hν
    obtain ⟨h01, h02, h12⟩ := Fin.three_rotate_ne i
    have hbot : ν ⊥ ≤ lawThin i q ν ⊥ := by
      rw [lawThin_fin_three_bot h01 h02 h12]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hq.2) (add_nonneg (hν _) (hν _)))
    refine ⟨hbot, fun π => ?_⟩
    rw [lawThin_apply]
    refine add_nonneg (mul_nonneg hq.1 (hν _)) (mul_nonneg (sub_nonneg.2 hq.2)
      (sum_nonneg fun σ _ => ?_))
    split_ifs
    exacts [hν _, le_rfl]
  obtain ⟨h1, h2⟩ := h 2 (hτ 2) hμ
  obtain ⟨h3, h4⟩ := h 1 (hτ 1) h2
  exact h1.trans (h3.trans (h 0 (hτ 0) h4).1)

/-- **The lower bound near one.** If a law of the body with `0 < o < 1` has `J < o ^ κ` for the
product `J = I₀ * I₁ * I₂`, then `ω(p) ≥ (J * (1 - p) / 2) ^ (3 / κ)` for all `p` in `(0, 1)`. -/
private theorem rpow_le_roofBot {κ : ℝ} (hκ : 0 < κ) (hμ : μ ∈ bondClosure (Fin 3))
    (h0 : 0 < μ ⊥) (h1 : μ ⊥ < 1) (hlt : ∏ i, isolProb μ i < μ ⊥ ^ κ) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) :
    ((∏ i, isolProb μ i) * ((1 - p) / 2)) ^ (3 / κ) ≤ roofBot p := by
  have hnn := nonneg_of_mem_bondClosure hμ
  set J := ∏ i, isolProb μ i with hJ
  have hJ0 : 0 < J := prod_pos fun i _ => by
    rw [isolProb_fin_three]
    exact add_pos_of_pos_of_nonneg h0 (hnn _)
  have hJ1 : J < 1 := hlt.trans (Real.rpow_lt_one h0.le h1 hκ)
  -- the number of copies
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (x := (1 - p) / 2) (y := J)
    (by linarith [hp.2]) (by linarith [hp.1]) hJ0 hJ1
  obtain ⟨ν, hν, hbot, hisol⟩ := exists_symmetric_pow hμ (n + 1)
  rw [← hJ] at hisol
  have hsum := sum_eq_one_of_mem_bondClosure hν
  have hνnn := nonneg_of_mem_bondClosure hν
  -- all connection probabilities are equal, and at least `p`
  have hpair : ∀ i, pairProb ν i = 1 - 2 * J ^ (n + 1) + ν ⊥ := fun i => by
    rw [pairProb_eq_isolProb hsum, hisol, hisol]
    ring
  set p' := 1 - 2 * J ^ (n + 1) + ν ⊥ with hp'
  have hpp' : p ≤ p' := by linarith [hνnn ⊥]
  have hp'0 : 0 < p' := hp.1.trans_le hpp'
  -- hang the terminals
  have hq : ∀ _ : Fin 3, √(p / p') ∈ Set.Icc (0 : ℝ) 1 := fun _ =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (div_le_one_of_le₀ hpp' hp'0.le)⟩
  have h2 := bot_le_roofBot (hangAll_mem_bondClosure hq hν) fun i => by
    rw [pairProb_hangAll, hpair, Real.mul_self_sqrt (div_pos hp.1 hp'0).le,
      div_mul_cancel₀ _ hp'0.ne']
  refine le_trans ?_ ((bot_le_hangAll_bot hνnn hq).trans h2)
  -- and compare the masses at `⊥`
  have h3 : J ^ (3 / κ) ≤ μ ⊥ ^ 3 := by
    calc J ^ (3 / κ) ≤ (μ ⊥ ^ κ) ^ (3 / κ) := by gcongr
      _ = μ ⊥ ^ 3 := by
        rw [← Real.rpow_mul h0.le, mul_div_cancel₀ _ hκ.ne', ← Real.rpow_natCast]
        norm_num
  rw [hbot]
  calc (J * ((1 - p) / 2)) ^ (3 / κ) ≤ (J * J ^ n) ^ (3 / κ) := by
        have h4 : 0 ≤ J * ((1 - p) / 2) := mul_nonneg hJ0.le (by linarith [hp.2])
        gcongr
    _ = (J ^ (3 / κ)) ^ (n + 1) := by
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hJ0.le,
          ← Real.rpow_mul hJ0.le, mul_comm]
    _ ≤ (μ ⊥ ^ 3) ^ (n + 1) := by gcongr

/-- **The roof near `(1, 1, 1)`**: `log ω(p) / log (1 - p)` tends to `3 / κ` as `p → 1`, where
`ω(p) = roofBot p` and `κ` is the best isolation exponent for three terminals. -/
theorem tendsto_log_roofBot_div_log :
    Tendsto (fun p => Real.log (roofBot p) / Real.log (1 - p)) (𝓝[<] 1)
      (𝓝 (3 / bestIsolationExponent (Fin 3))) := by
  have hκ : 0 < bestIsolationExponent (Fin 3) := two_pos.trans_le (two_le_bestIsolationExponent _)
  have hmem : ∀ᶠ p : ℝ in 𝓝[<] 1, p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hlog : Tendsto (fun p : ℝ => Real.log (1 - p)) (𝓝[<] 1) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Continuous fun p : ℝ => 1 - p := by fun_prop
      simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.2 hp
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [hmem] with p hp
    have h1 : Real.log (1 - p) < 0 := Real.log_neg (by linarith [hp.2]) (by linarith [hp.1])
    refine hc.trans_le ((le_div_iff_of_neg h1).2 ?_)
    rw [← Real.log_rpow (by linarith [hp.2])]
    exact Real.log_le_log (roofBot_pos hp) (roofBot_le_rpow hp)
  · -- take an exponent `κ' < κ` with `3 / κ' < c`
    have hc0 : 0 < c := (div_pos three_pos hκ).trans hc
    obtain ⟨κ', h1, h2⟩ := exists_between ((div_lt_comm₀ hκ hc0).1 hc)
    have hκ' : 0 < κ' := (div_pos three_pos hc0).trans h1
    have h3 : 3 / κ' < c := (div_lt_comm₀ hc0 hκ').1 h1
    obtain ⟨μ, hμ, hμ0, hμ1, hlt⟩ := exists_isolProb_lt_rpow_of_lt hκ' h2
    have hJ0 : 0 < ∏ i, isolProb μ i := prod_pos fun i _ => by
      rw [isolProb_fin_three]
      exact add_pos_of_pos_of_nonneg hμ0 (nonneg_of_mem_bondClosure hμ _)
    set A := Real.log ((∏ i, isolProb μ i) / 2) with hA
    have hlim : Tendsto (fun p : ℝ => 3 / κ' * (A / Real.log (1 - p) + 1)) (𝓝[<] 1)
        (𝓝 (3 / κ' * (0 + 1))) :=
      ((hlog.const_div_atBot A).add_const 1).const_mul _
    rw [zero_add, mul_one] at hlim
    filter_upwards [hmem, hlim.eventually_lt_const h3] with p hp h4
    have h5 : Real.log (1 - p) < 0 := Real.log_neg (by linarith [hp.2]) (by linarith [hp.1])
    have hp1 : 0 < 1 - p := sub_pos.2 hp.2
    refine lt_of_le_of_lt ((div_le_iff_of_neg h5).2 ?_) h4
    have h6 := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _)
      (rpow_le_roofBot hκ' hμ hμ0 hμ1 hlt hp)
    refine le_trans (le_of_eq ?_) h6
    have h7 : (∏ i, isolProb μ i) * ((1 - p) / 2) = (∏ i, isolProb μ i) / 2 * (1 - p) := by ring
    rw [Real.log_rpow (by positivity), h7, Real.log_mul (by positivity) hp1.ne', ← hA, mul_assoc,
      add_mul, div_mul_cancel₀ _ h5.ne, one_mul]

end Percolation
