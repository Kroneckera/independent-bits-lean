/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.LayerRatios
public import Percolation.Network.Serial.Allowance
public import Percolation.Network.Serial.FreeBlocks

/-!
# Conditional rates of the four weak probes

See `GUIDE.md` §10. The empty permission excludes both screens. Each cumulative rate
combines the intact segment on its side with the conditional hit at the break. The count
rule also records the signed correction when exactly two weak probes are specified.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions
namespace Percolation.BondChain

/-- Calibration of the weak probes, pair caps and oriented readings on the anchor face. -/
structure WeakHyp (μ : Setoid (Fin 8) → ℝ) (y : ℝ) : Prop where
  /-- Accuracy parameter `y ∈ (0, 1)`. -/
  y_pos : 0 < y
  /-- The calibration error is less than one. -/
  y_lt_one : y < 1
  /-- Face positivity and exact zero. -/
  massO_pos : 0 < massO μ
  /-- The isolated anchor pair has positive mass. -/
  massA_pos : 0 < massA μ
  /-- The forbidden event has zero mass. -/
  massZ_eq_zero : massZ μ = 0
  /-- Fast scale `ρ ≤ y² A^100`. -/
  rho_le_pow : ratioRho μ ≤ y ^ 2 * (massA μ) ^ 100
  /-- Weak activity calibration `|p_i / h - 1| ≤ y`. -/
  weak_activity : ∀ i : Fin 4, |probeHitProb μ (weakProbe i) / scaleH μ - 1| ≤ y
  /-- Pair caps: `U_{ij} ≤ 4 ρ² h^(w_i + w_j)`, strengthened to `y ρ² h²` for two weak probes. -/
  exactPair_le : ∀ i j : Fin 6, i ≠ j →
    exactPairProb μ i j ≤
      (if weakWeight i = 1 ∧ weakWeight j = 1 then y else 4) *
        (ratioRho μ) ^ 2 * (scaleH μ) ^ (weakWeight i + weakWeight j)
  /-- Fast single-probe saturation `|H_i^L + H_i^R - p_i / h| ≤ √ρ`. -/
  single_sat : ∀ i : Fin 4,
    |orientedRow μ {i} ∅ + orientedRow μ ∅ {i} - probeHitProb μ (weakProbe i) / scaleH μ| ≤
      Real.sqrt (ratioRho μ)
  /-- Pair orientation sum `|∑_{ξ} H_{ij}^ξ - 1| ≤ y`. -/
  pair_sum : ∀ i j : Fin 4, i ≠ j →
    |orientedRow μ {i, j} ∅ + orientedRow μ {i} {j} +
      orientedRow μ {j} {i} + orientedRow μ ∅ {i, j} - 1| ≤ y
  /-- Pair covariance match `|H_{ij} - H_i H_j - M_{ij}| ≤ y`. -/
  pair_cov : ∀ i j : Fin 4, i ≠ j →
    |leftRow μ {i, j} - leftRow μ {i} * leftRow μ {j} - middleRow μ {i, j}| ≤ y

/-- Dropping the extra small factor for weak pairs gives the stage hypotheses. -/
theorem WeakHyp.toStageHyp {μ : Setoid (Fin 8) → ℝ} {y : ℝ} (hW : WeakHyp μ y)
    (hA1 : massA μ ≤ 1) : StageHyp μ (y ^ 2) where
  massO_pos := hW.massO_pos
  massA_pos := hW.massA_pos
  massZ_eq_zero := hW.massZ_eq_zero
  rho_le := hW.rho_le_pow.trans (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ hW.massA_pos.le hA1))
  rho_le_pow := hW.rho_le_pow.trans (mul_le_of_le_one_left (pow_nonneg hW.massA_pos.le _)
    (pow_le_one₀ hW.y_pos.le hW.y_lt_one.le))
  weak_hit_le i := by
    apply (div_le_iff₀ (scaleH_pos hW.massA_pos hW.massO_pos)).mp
    linarith only [(abs_le.mp (hW.weak_activity i)).2, hW.y_lt_one]
  exactPair_le i j hij := by
    refine (hW.exactPair_le i j hij).trans ?_
    have hh := scaleH_pos hW.massA_pos hW.massO_pos
    gcongr
    split
    · exact hW.y_lt_one.le.trans (by norm_num)
    · exact le_rfl

/-- A break with screen hits allowed only on the specified side and only for screens in `T`. -/
def stagePerm (S : SerialStage (Fin 6)) (side : Bool) (T : Finset (Fin 2))
    (ω : Fin S.numEdges → Bool) : Prop :=
  ω ∈ S.breakEvent ∧ ∀ sc : Fin 2,
    if side then ¬ω ∈ S.hitEvent false (screenProbe sc) ∧
        (sc ∉ T → ¬ω ∈ S.hitEvent true (screenProbe sc))
    else ¬ω ∈ S.hitEvent true (screenProbe sc) ∧
        (sc ∉ T → ¬ω ∈ S.hitEvent false (screenProbe sc))

section Rates

variable (C : SerialChain (Fin 6)) (h : ℝ)

/-- Stage break probability weight `π_s = α_s / σ`. -/
noncomputable def stageWeightPi (s : Fin C.len) : ℝ :=
  (C.stages s).alpha / C.sigma

/-- Probability of a break with no screen hits at stage `s`. -/
noncomputable def breakNoScreensProb (s : Fin C.len) : ℝ :=
  bernProb (C.stages s).bias {ω | ω ∈ (C.stages s).breakEvent ∧
    ∀ sc : Fin 2, ¬(C.stages s).hitsEnd (screenProbe sc) ω}

/-- Probability of a break with screen hits permitted only in `T` on side `side` (`false` = left,
`true` = right) and forbidden on the opposite side. -/
noncomputable def breakScreenPermProb (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) : ℝ :=
  bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω}

/-- Conditional weak hit rate `l_i(s)` (`side = false`) or `r_i(s)` (`side = true`) on a break
with no screen hits, divided by `h`. -/
noncomputable def localOrientRate (s : Fin C.len) (i : Fin 4) (side : Bool) : ℝ :=
  bernProb (C.stages s).bias {ω | ω ∈ (C.stages s).breakEvent ∧
    (∀ sc : Fin 2, ¬(C.stages s).hitsEnd (screenProbe sc) ω) ∧
    (if side then ω ∈ (C.stages s).hitEvent true (weakProbe i)
      else ω ∈ (C.stages s).hitEvent false (weakProbe i))} / (breakNoScreensProb C s * h)

/-- Local left hit rate `l_i(s)`. -/
noncomputable def localLeftRate (s : Fin C.len) (i : Fin 4) : ℝ :=
  localOrientRate C h s i false

/-- Local right hit rate `r_i(s)`. -/
noncomputable def localRightRate (s : Fin C.len) (i : Fin 4) : ℝ :=
  localOrientRate C h s i true

/-- Local conditional oriented covariance `c_{ij}^{uv}(s)` given a break and no screen hits,
divided by `h²`. -/
noncomputable def localOrientCov (s : Fin C.len) (i j : Fin 4) (u v : Bool) : ℝ :=
  let P0 := breakNoScreensProb C s
  let hit (k : Fin 4) (b : Bool) (ω : Fin (C.stages s).numEdges → Bool) : Prop :=
    if b then ω ∈ (C.stages s).hitEvent true (weakProbe k)
    else ω ∈ (C.stages s).hitEvent false (weakProbe k)
  let pJoint := bernProb (C.stages s).bias {ω | ω ∈ (C.stages s).breakEvent ∧
    (∀ sc : Fin 2, ¬(C.stages s).hitsEnd (screenProbe sc) ω) ∧ hit i u ω ∧ hit j v ω}
  (pJoint / P0 -
    (localOrientRate C h s i u * h) * (localOrientRate C h s j v * h)) / h ^ 2

/-- Cumulative left rate `X_i(s) = ∑_{z < s} m_{zi} + l_i(s)`. -/
noncomputable def cumX (i : Fin 4) (s : Fin C.len) : ℝ :=
  (∑ z ∈ Finset.univ.filter (· < s), stageRateM C h z i) + localLeftRate C h s i

/-- Cumulative right rate `Y_i(s) = ∑_{z > s} m_{zi} + r_i(s)`. -/
noncomputable def cumY (i : Fin 4) (s : Fin C.len) : ℝ :=
  (∑ z ∈ Finset.univ.filter (s < ·), stageRateM C h z i) + localRightRate C h s i

/-- Local break deficit `e_i(s) = m_{si} - l_i(s) - r_i(s)`. -/
noncomputable def deficitE (i : Fin 4) (s : Fin C.len) : ℝ :=
  stageRateM C h s i - localLeftRate C h s i - localRightRate C h s i

/-- Normalized nondecreasing profile `x_i(s) = X_i(s) / λ_i`. -/
noncomputable def normProfile (i : Fin 4) (s : Fin C.len) : ℝ :=
  cumX C h i s / chainLambda C h i

/-- Single-time weighted average `⟨f⟩ = ∑_s π_s f(s)`. -/
noncomputable def chainAvg (f : Fin C.len → ℝ) : ℝ :=
  ∑ s : Fin C.len, stageWeightPi C s * f s

/-- Strict ordered pair average `[g] = ∑_{s < t} π_s π_t g(s, t)`. -/
noncomputable def chainOrdAvg (g : Fin C.len → Fin C.len → ℝ) : ℝ :=
  ∑ s : Fin C.len, ∑ t : Fin C.len,
    if s < t then stageWeightPi C s * stageWeightPi C t * g s t else 0

/-- The deficit is precisely the part of the total rate missing from the two segments. -/
theorem deficitE_eq_lambda_sub (i : Fin 4) (s : Fin C.len) :
    deficitE C h i s = chainLambda C h i - cumX C h i s - cumY C h i s := by
  have hsplit : chainLambda C h i =
      (∑ z ∈ univ.filter (· < s), stageRateM C h z i) + stageRateM C h s i +
      (∑ z ∈ univ.filter (s < ·), stageRateM C h z i) := by
    rw [chainLambda, sum_filter, sum_filter, ← Fintype.sum_ite_eq' s (fun z => stageRateM C h z i)]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rcases lt_trichotomy z s with hz | rfl | hz
    · simp only [hz, hz.ne, hz.not_gt, ↓reduceIte, add_zero]
    · simp
    · simp only [hz, hz.ne', hz.not_gt, ↓reduceIte, zero_add]
  rw [deficitE, cumX, cumY, hsplit]
  abel

/-- The normalized break weights form a probability distribution. -/
theorem sum_stageWeightPi (hσ : 0 < C.sigma) : ∑ s : Fin C.len, stageWeightPi C s = 1 := by
  simp only [stageWeightPi, ← sum_div]
  exact div_self hσ.ne'

/-- Each normalized break weight is nonnegative. -/
theorem stageWeightPi_nonneg (hσ : 0 < C.sigma) (s : Fin C.len) : 0 ≤ stageWeightPi C s :=
  div_nonneg (div_nonneg (bernProb_nonneg (C.stages s).isBias _) (C.allMissProd_pos s).le) hσ.le

end Rates

open scoped Classical in
/-- The one-break counting estimate, including all three signed pair corrections. The
reference row has no weak hit and the same screen permission as the numerator. -/
def OneBreakRuleBound (C : SerialChain (Fin 6)) (μ : Setoid (Fin 8) → ℝ)
    (C_cnt : ℝ) : Prop :=
  ∀ (s : Fin C.len), 0 < (C.stages s).breakNoHitsProb →
    ∀ (side : Bool) (T : Finset (Fin 2)) (L R : Finset (Fin 4)), Disjoint L R →
      let h := scaleH μ
      let perm := stagePerm (C.stages s) side T
      let P_perm := bernProb (C.stages s).bias {ω | perm ω}
      let X_perm (i : Fin 4) : ℝ :=
        (∑ z ∈ Finset.univ.filter (· < s), stageRateM C h z i) +
        bernProb (C.stages s).bias {ω | perm ω ∧ ω ∈ (C.stages s).hitEvent false (weakProbe i)} /
          (P_perm * h)
      let Y_perm (i : Fin 4) : ℝ :=
        (∑ z ∈ Finset.univ.filter (s < ·), stageRateM C h z i) +
        bernProb (C.stages s).bias {ω | perm ω ∧ ω ∈ (C.stages s).hitEvent true (weakProbe i)} /
          (P_perm * h)
      let covSum : ℝ :=
        ∑ i ∈ L, ∑ j ∈ L, (if i < j then |localOrientCov C h s i j false false| else 0) +
        ∑ i ∈ R, ∑ j ∈ R, (if i < j then |localOrientCov C h s i j true true| else 0) +
        ∑ i ∈ L, ∑ j ∈ R, |localOrientCov C h s i j false true|
      let numW : ℝ :=
        ∑ r : Fin C.len → StageOutcome (Fin 6),
          if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
             (∀ i : Fin 4, weakProbe i ∈ leftSegHits r s ↔ i ∈ L) ∧
             (∀ i : Fin 4, weakProbe i ∈ rightSegHits r s ↔ i ∈ R) ∧
             (∀ sc : Fin 2,
               if side then screenProbe sc ∉ leftSegHits r s ∧
                   (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
               else screenProbe sc ∉ rightSegHits r s ∧
                   (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
            C.compLayer 1 r else 0
      let denW : ℝ :=
        ∑ r : Fin C.len → StageOutcome (Fin 6),
          if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
             (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s ∧ weakProbe i ∉ rightSegHits r s) ∧
             (∀ sc : Fin 2,
               if side then screenProbe sc ∉ leftSegHits r s ∧
                   (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
               else screenProbe sc ∉ rightSegHits r s ∧
                   (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
            C.compLayer 1 r else 0
      0 < denW ∧
      |numW / (denW * h ^ (L.card + R.card)) - (∏ i ∈ L, X_perm i) * (∏ j ∈ R, Y_perm j)| ≤
        C_cnt * (h + covSum) ∧
      (∀ i j : Fin 4, i ≠ j → L = {i, j} → R = ∅ →
        |numW / (denW * h ^ 2) - (X_perm i * X_perm j + localOrientCov C h s i j false false)| ≤
          C_cnt * h) ∧
      (∀ i j : Fin 4, i ≠ j → L = {i} → R = {j} →
        |numW / (denW * h ^ 2) - (X_perm i * Y_perm j + localOrientCov C h s i j false true)| ≤
          C_cnt * h) ∧
      (∀ i j : Fin 4, i ≠ j → L = ∅ → R = {i, j} →
        |numW / (denW * h ^ 2) - (Y_perm i * Y_perm j + localOrientCov C h s i j true true)| ≤
          C_cnt * h)

end Percolation.BondChain
