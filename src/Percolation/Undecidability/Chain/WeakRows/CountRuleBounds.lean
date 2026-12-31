/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.OneBreakFormula
public import Percolation.Undecidability.Chain.WeakRows.CountRule

/-!
# The uniform one-break counting rule

See `GUIDE.md` §10. The stage cost controls every weak pair. Intact odds approximate the
sum of their individual rates, while the no-weak row fixes a common positive denominator.
Combining these estimates with truncation gives uniform errors for all permissions.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Bound the all-miss product between the linear lower bound and the reciprocal
of one plus the sum of the hit probabilities. -/
theorem miss_product_bounds {ι : Type*} (U : Finset ι) {θ : ι → ℝ}
    (hθ : ∀ z ∈ U, 0 ≤ θ z ∧ θ z ≤ 1) :
    1 - ∑ z ∈ U, θ z ≤ ∏ z ∈ U, (1 - θ z) ∧
    (∏ z ∈ U, (1 - θ z)) * (1 + ∑ z ∈ U, θ z) ≤ 1 := by
  refine ⟨prod_one_sub_ge_one_sub_sum U θ (fun z hz => (hθ z hz).1)
    (fun z hz => (hθ z hz).2), ?_⟩
  let e := (Fintype.equivFin ↥U).symm
  rw [← prod_coe_sort U (fun z => 1 - θ z), ← sum_coe_sort U θ,
    ← Equiv.prod_comp e (fun z : ↥U => 1 - θ z.val),
    ← Equiv.sum_comp e (fun z : ↥U => θ z.val)]
  exact prod_miss_mul_one_add_sum_le (fun z => θ (e z).val) (fun z => hθ _ (e z).property)

/-- The scaled odds of at least one hit differ from the scaled sum by at most `2 M² h`. -/
theorem ratio_one_sub_prod_approx {ι : Type*} (S : Finset ι) {θ : ι → ℝ} {h M : ℝ}
    (hh : 0 < h) (hθ : ∀ z ∈ S, 0 ≤ θ z ∧ θ z ≤ 1)
    (hM : ∑ z ∈ S, θ z / h = M) (hMh : M * h ≤ 1 / 2) :
    let Q := ∏ z ∈ S, (1 - θ z)
    0 < Q ∧ Q ≤ 1 ∧ 0 ≤ (1 - Q) / (Q * h) ∧
      |(1 - Q) / (Q * h) - M| ≤ 2 * M ^ 2 * h := by
  intro Q
  have hsum : ∑ z ∈ S, θ z = M * h := by
    rw [← hM, sum_mul]
    exact sum_congr rfl fun z _ => (div_mul_cancel₀ _ hh.ne').symm
  have hM0 : 0 ≤ M := by
    rw [← hM]
    exact sum_nonneg fun z hz => div_nonneg (hθ z hz).1 hh.le
  obtain ⟨hlo, hup⟩ := miss_product_bounds S hθ
  rw [hsum] at hlo hup
  have hQ : 1 / 2 ≤ Q := by linarith only [hlo, hMh]
  have hQ0 : 0 < Q := lt_of_lt_of_le (by norm_num) hQ
  have hQ1 : Q ≤ 1 := prod_le_one₀ (fun z hz => sub_nonneg.mpr (hθ z hz).2)
    (fun z hz => sub_le_self 1 (hθ z hz).1)
  have hQh := mul_pos hQ0 hh
  have hge : M ≤ (1 - Q) / (Q * h) := by
    rw [le_div_iff₀ hQh]; linarith only [hup]
  refine ⟨hQ0, hQ1, hM0.trans hge, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hge), sub_le_iff_le_add, div_le_iff₀ hQh]
  have h1 := mul_le_mul_of_nonneg_left hlo (mul_nonneg hM0 hh.le)
  have h2 := mul_le_mul_of_nonneg_left hQ (sq_nonneg (M * h))
  linarith only [h1, h2, hlo]

/-- Each distinct weak pair can be charged to the total scaled stage cost. -/
theorem sum_weak_hitCov_le_cost (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {i j : Fin 4} (hij : i ≠ j) :
    (∑ s, (C.stages s).hitCov (weakProbe i) (weakProbe j) / h ^ 2) ≤
      ∑ s, ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
        ((C.stages s).freePairProb a b + (C.stages s).hitCov a b) /
          h ^ (weakWeight a + weakWeight b) else 0 := by
  refine sum_le_sum fun s _ => ?_
  let S := C.stages s
  let f (a b : Fin 6) := if a < b then
    (S.freePairProb a b + S.hitCov a b) / h ^ (weakWeight a + weakWeight b) else 0
  have hn (a b) : 0 ≤ f a b := by
    unfold f
    split
    · exact div_nonneg (add_nonneg (bernProb_nonneg S.isBias _) (hitCov_nonneg C s a b))
        (pow_nonneg hh.le _)
    · exact le_rfl
  have bound (k l) (hkl : weakProbe k < weakProbe l) :
      S.hitCov (weakProbe k) (weakProbe l) / h ^ 2 ≤ ∑ a, ∑ b, f a b := by
    refine le_trans ?_ ((single_le_sum (f := f (weakProbe k)) (fun b _ => hn _ b)
      (mem_univ (weakProbe l))).trans (single_le_sum (f := fun a => ∑ b, f a b)
        (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ _)))
    simp only [f, hkl, ↓reduceIte, weakWeight_weakProbe]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (bernProb_nonneg S.isBias _))
      (sq_nonneg _)
  rcases lt_or_gt_of_ne (weakProbe_injective.ne hij) with hlt | hgt
  · exact bound _ _ hlt
  · rw [SerialStage.hitCov, bernCov_comm]; exact bound _ _ hgt

/-- One stage is bounded by the sum of nonnegative scaled covariances. -/
theorem weak_hitCov_le_of_sum (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {i j : Fin 4} (s : Fin C.len)
    (hsum : (∑ z, (C.stages z).hitCov (weakProbe i) (weakProbe j) / h ^ 2) ≤ 1) :
    (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * h ^ 2 :=
  (div_le_iff₀ (sq_pos_of_pos hh)).mp ((single_le_sum
    (f := fun z => (C.stages z).hitCov (weakProbe i) (weakProbe j) / h ^ 2)
    (fun z _ => div_nonneg (hitCov_nonneg C z _ _) (sq_nonneg _)) (mem_univ s)).trans hsum)

private theorem comp_one_break_stage_hit_cov_le {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    {y C₁ : ℝ} (hW : WeakHyp μ y) (s : Fin C.len)
    (hcost_sum : (∑ z : Fin C.len, ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
        ((C.stages z).freePairProb a b + (C.stages z).hitCov a b) /
          (scaleH μ) ^ (weakWeight a + weakWeight b) else 0) ≤ C₁ * (ratioRho μ) ^ (7 / 4 : ℝ))
    (hlam_approx : ∀ i : Fin 4, |chainLambda C (scaleH μ) i -
      probeHitProb μ (weakProbe i) / scaleH μ| ≤ C₁ * (ratioRho μ) ^ (7 / 4 : ℝ))
    (hC1_rho : C₁ * (ratioRho μ) ^ (7 / 4 : ℝ) ≤ 1) :
    let h := scaleH μ
    let S := C.stages s
    (∀ i : Fin 4, chainLambda C h i ≤ 3) ∧
    (∀ i : Fin 4, S.hitProb (weakProbe i) ≤ 3 * h) ∧
    (∀ i j : Fin 4, i ≠ j → S.hitCov (weakProbe i) (weakProbe j) ≤ 1 * h ^ 2) := by
  intro h S
  have hh_pos : 0 < h := scaleH_pos hW.massA_pos hW.massO_pos
  have hlam_le3 : ∀ i : Fin 4, chainLambda C h i ≤ 3 := fun i => by
    have h1 := (abs_le.1 (hlam_approx i)).2
    have h2 := (abs_le.1 (hW.weak_activity i)).2
    linarith only [h1, h2, hC1_rho, hW.y_lt_one]
  have hHit_le : ∀ i : Fin 4, S.hitProb (weakProbe i) ≤ 3 * h := fun i => by
    have hm_le : stageRateM C h s i ≤ chainLambda C h i := by
      unfold chainLambda stageRateM
      exact single_le_sum (f := fun z => (C.stages z).hitProb (weakProbe i) / h)
        (fun z _ => div_nonneg (bernProb_nonneg (C.stages z).isBias _) hh_pos.le)
        (mem_univ s)
    exact (div_le_iff₀ hh_pos).1 (hm_le.trans (hlam_le3 i))
  refine ⟨hlam_le3, hHit_le, fun i j hij => ?_⟩
  exact weak_hitCov_le_of_sum C hh_pos s
    ((sum_weak_hitCov_le_cost C hh_pos hij).trans (hcost_sum.trans hC1_rho))

/-- Removing the weak all-miss restriction costs at most a relative `24 h`;
each oriented weak rate remains bounded by three. -/
theorem comp_one_break_perm_ratio_le (C : SerialChain (Fin 6)) (h : ℝ)
    (hh_pos : 0 < h) (hh_le : h ≤ 1 / 100) (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb)
    (side : Bool) (T : Finset (Fin 2))
    (hHit_le : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ 3 * h) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let P_perm0 := bernProb S.bias {ω | stagePerm S side T ω ∧
      ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}
    0 < P_perm0 ∧ 0 < P_perm ∧ |P_perm / P_perm0 - 1| ≤ 24 * h ∧
    (∀ i : Fin 4, 0 ≤
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} /
        (P_perm * h) ∧
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} /
        (P_perm * h) ≤ 3) ∧
    (∀ j : Fin 4, 0 ≤
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} /
        (P_perm * h) ∧
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} /
        (P_perm * h) ≤ 3) := by
  intro S P_perm P_perm0
  have hP0_pos : 0 < P_perm0 := hs.trans_le (breakNoHitsProb_le_stagePerm_noWeak S side T)
  have hP_pos : 0 < P_perm := hP0_pos.trans_le (bernProb_mono S.isBias fun _ h => h.1)
  have hP0_ge : 1 - 12 * h ≤ P_perm0 / P_perm := by
    have hdiff : P_perm - P_perm0 ≤ ∑ i : Fin 4,
        bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe i) ω} := by
      have h1 : P_perm - P_perm0 = bernProb S.bias ({ω | stagePerm S side T ω} \
          {ω | stagePerm S side T ω ∧ ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}) := by
        have hsub : {ω | stagePerm S side T ω ∧ ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω} ⊆
            {ω | stagePerm S side T ω} := fun _ h => h.1
        have hadd := bernProb_inter_add_bernProb_diff S.bias {ω | stagePerm S side T ω}
          {ω | stagePerm S side T ω ∧ ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}
        rw [Set.inter_eq_right.2 hsub] at hadd
        change bernProb S.bias {ω | stagePerm S side T ω} -
            bernProb S.bias {ω | stagePerm S side T ω ∧ ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω} = _
        linarith only [hadd]
      rw [h1]
      have hsubU : ({ω | stagePerm S side T ω} \
          {ω | stagePerm S side T ω ∧ ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}) ⊆
          ⋃ i ∈ (univ : Finset (Fin 4)),
            {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe i) ω} := by
        intro ω hω; rcases hω with ⟨hp, hnot⟩
        simp only [Set.mem_ofPred_eq] at hp hnot
        have hnot' : ¬∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω := fun hall => hnot ⟨hp, hall⟩
        push Not at hnot'; obtain ⟨i, hi⟩ := hnot'
        exact Set.mem_biUnion (mem_univ i) ⟨hp, hi⟩
      exact (bernProb_mono S.isBias hsubU).trans (bernProb_biUnion_le S.isBias _ _)
    have hsum_le : ∑ i : Fin 4,
        bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe i) ω} ≤
        12 * h * P_perm := by
      calc _ ≤ ∑ _i : Fin 4, (P_perm * (3 * h)) := sum_le_sum fun i _ =>
            (bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias
              (isLowerSet_stagePerm S side T) (S.isUpperSet_hitsEnd _)).trans
              (mul_le_mul_of_nonneg_left (hHit_le i) hP_pos.le)
        _ = 12 * h * P_perm := by simp; ring
    rw [le_div_iff₀ hP_pos]; linarith only [hdiff, hsum_le]
  have hP0_half : 1 / 2 ≤ P_perm0 / P_perm := by linarith only [hP0_ge, hh_le]
  have hratio_P : |P_perm / P_perm0 - 1| ≤ 24 * h := by
    have h1 : 1 ≤ P_perm / P_perm0 :=
      (one_le_div hP0_pos).2 (bernProb_mono S.isBias fun _ h => h.1)
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    have h2 : P_perm - P_perm0 ≤ 12 * h * P_perm := by
      have := (le_div_iff₀ hP_pos).1 hP0_ge; linarith only [this]
    have h3 : P_perm ≤ 2 * P_perm0 := by
      have := (le_div_iff₀ hP_pos).1 hP0_half; linarith only [this]
    rw [sub_le_iff_le_add, div_le_iff₀ hP0_pos]
    nlinarith only [h2, h3, hh_pos]
  have rate (b : Bool) (i : Fin 4) :
      0 ≤ bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent b (weakProbe i)} /
        (P_perm * h) ∧
      bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent b (weakProbe i)} /
        (P_perm * h) ≤ 3 := by
    refine ⟨div_nonneg (bernProb_nonneg S.isBias _) (mul_pos hP_pos hh_pos).le, ?_⟩
    rw [div_le_iff₀ (mul_pos hP_pos hh_pos)]
    calc _ ≤ bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe i) ω} := by
            refine bernProb_mono S.isBias fun ω hw => ⟨hw.1, ?_⟩
            cases b
            · exact Or.inl hw.2
            · exact Or.inr hw.2
      _ ≤ P_perm * S.hitProb (weakProbe i) :=
          bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias
            (isLowerSet_stagePerm S side T) (S.isUpperSet_hitsEnd _)
      _ ≤ P_perm * (3 * h) := mul_le_mul_of_nonneg_left (hHit_le i) hP_pos.le
      _ = 3 * (P_perm * h) := by ring
  exact ⟨hP0_pos, hP_pos, hratio_P, rate false, rate true⟩

private theorem comp_one_break_rate_ab_approx (C : SerialChain (Fin 6)) (h : ℝ)
    (hh_pos : 0 < h) (hh_le : h ≤ 1 / 100) (s : Fin C.len) (side : Bool) (T : Finset (Fin 2))
    (hlam_le3 : ∀ i : Fin 4, chainLambda C h i ≤ 3) :
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    let S_intact : ℝ := ∏ sc : Fin 2,
      if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
      else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1)
    let Q_all : ℝ := S_intact * ∏ i : Fin 4, (Q_L (weakProbe i) * Q_R (weakProbe i))
    let a (i : Fin 4) : ℝ := (1 - Q_L (weakProbe i)) / (Q_L (weakProbe i) * h)
    let b (j : Fin 4) : ℝ := (1 - Q_R (weakProbe j)) / (Q_R (weakProbe j) * h)
    let M_L (i : Fin 4) : ℝ := ∑ z ∈ univ.filter (· < s), stageRateM C h z i
    let M_R (j : Fin 4) : ℝ := ∑ z ∈ univ.filter (s < ·), stageRateM C h z j
    0 < Q_all ∧
    (∀ i : Fin 4, 0 ≤ M_L i ∧ M_L i ≤ 3 ∧ 0 ≤ a i ∧ a i ≤ 4 ∧ |a i - M_L i| ≤ 18 * h) ∧
    (∀ j : Fin 4, 0 ≤ M_R j ∧ M_R j ≤ 3 ∧ 0 ≤ b j ∧ b j ≤ 4 ∧ |b j - M_R j| ≤ 18 * h) := by
  intro Q_L Q_R S_intact Q_all a b M_L M_R
  have hQ_all_pos : 0 < Q_all := by
    dsimp only [Q_all, S_intact, Q_L, Q_R]
    refine mul_pos (prod_pos fun sc _ => ?_) (prod_pos fun i _ =>
      mul_pos (prod_pos fun z _ => C.missProb_pos z _)
        (prod_pos fun z _ => C.missProb_pos z _))
    cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      refine mul_pos (prod_pos fun z _ => C.missProb_pos z _) ?_ <;>
      split <;> first | exact zero_lt_one | exact prod_pos fun z _ => C.missProb_pos z _
  have approx (U : Finset (Fin C.len)) (i : Fin 4) :
      let M := ∑ z ∈ U, stageRateM C h z i
      let Q := ∏ z ∈ U, (C.stages z).missProb (weakProbe i)
      let r := (1 - Q) / (Q * h)
      0 ≤ M ∧ M ≤ 3 ∧ 0 ≤ r ∧ r ≤ 4 ∧ |r - M| ≤ 18 * h := by
    intro M Q r
    have nn (z : Fin C.len) : 0 ≤ stageRateM C h z i :=
      div_nonneg (bernProb_nonneg (C.stages z).isBias _) hh_pos.le
    have h0 : 0 ≤ M := sum_nonneg fun z _ => nn z
    have h3 : M ≤ 3 := (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun z _ _ => nn z)).trans (hlam_le3 i)
    have hm : M * h ≤ 1 / 2 := by linarith only [mul_le_mul_of_nonneg_right h3 hh_pos.le, hh_le]
    have hr := ratio_one_sub_prod_approx U hh_pos (θ := fun z => (C.stages z).hitProb (weakProbe i))
      (fun z _ => ⟨bernProb_nonneg (C.stages z).isBias _, bernProb_le_one (C.stages z).isBias _⟩)
      (rfl : _ = M) hm
    have hd : |r - M| ≤ 18 * h := hr.2.2.2.trans (by
      apply mul_le_mul_of_nonneg_right _ hh_pos.le
      linarith only [pow_le_pow_left₀ h0 h3 2])
    exact ⟨h0, h3, hr.2.2.1, by linarith only [(abs_le.mp hd).2, h3, hh_le], hd⟩
  exact ⟨hQ_all_pos, approx (univ.filter (· < s)), approx (univ.filter (s < ·))⟩

open scoped Classical in
/-- The reference row is the intact miss product times a permitted break. -/
theorem comp_one_break_den_eq (C : SerialChain (Fin 6)) (h : ℝ) (hh_pos : 0 < h)
    (s : Fin C.len) (side : Bool) (T : Finset (Fin 2)) :
    let S := C.stages s
    let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
    let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
    let S_intact : ℝ := ∏ sc : Fin 2,
      if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
      else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1)
    let Q_all : ℝ := S_intact * ∏ i : Fin 4, (Q_L (weakProbe i) * Q_R (weakProbe i))
    let P_perm0 : ℝ := bernProb S.bias {ω | stagePerm S side T ω ∧
      ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
         (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s ∧ weakProbe i ∉ rightSegHits r s) ∧
         (∀ sc : Fin 2,
           if side then screenProbe sc ∉ leftSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
           else screenProbe sc ∉ rightSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
        C.compLayer 1 r
      else 0) = Q_all * P_perm0 := by
  intro S Q_L Q_R S_intact Q_all P_perm0
  have h0 := comp_one_break_exact_formula C h hh_pos s side T (disjoint_empty_left ∅)
  simp only [notMem_empty, iff_false, card_empty, add_zero, pow_zero, mul_one,
    prod_empty, false_imp_iff, implies_true, true_and, not_false_eq_true,
    forall_true_left] at h0
  have hden_match : (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
         (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s ∧ weakProbe i ∉ rightSegHits r s) ∧
         (∀ sc : Fin 2,
           if side then screenProbe sc ∉ leftSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
           else screenProbe sc ∉ rightSegHits r s ∧
               (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
        C.compLayer 1 r else 0) =
      ∑ r : Fin C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s)) ∧ NoFreePairs r ∧
           (∀ i : Fin 4, weakProbe i ∉ leftSegHits r s) ∧
           (∀ i : Fin 4, weakProbe i ∉ rightSegHits r s) ∧
           (∀ sc : Fin 2,
             if side then screenProbe sc ∉ leftSegHits r s ∧
                 (sc ∉ T → screenProbe sc ∉ rightSegHits r s)
             else screenProbe sc ∉ rightSegHits r s ∧
                 (sc ∉ T → screenProbe sc ∉ leftSegHits r s)) then
          C.compLayer 1 r else 0 := by
    refine sum_congr rfl fun r _ => ?_
    congr 1; exact propext ⟨fun h => ⟨h.1, h.2.1, fun i => (h.2.2.1 i).1,
      fun i => (h.2.2.1 i).2, h.2.2.2⟩,
      fun h => ⟨h.1, h.2.1, fun i => ⟨h.2.2.1 i, h.2.2.2.1 i⟩, h.2.2.2.2⟩⟩
  rw [hden_match, h0, bernExp_ite_one]

open scoped Classical in
private theorem count_rule_of_bounds (C : SerialChain (Fin 6)) (μ : Setoid (Fin 8) → ℝ)
    (hh_pos : 0 < scaleH μ) (hh_le : scaleH μ ≤ 1 / 100)
    (hbounds : ∀ s : Fin C.len,
      (∀ i, chainLambda C (scaleH μ) i ≤ 3) ∧
      (∀ i, (C.stages s).hitProb (weakProbe i) ≤ 3 * scaleH μ) ∧
      (∀ i j, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * scaleH μ ^ 2)) :
    OneBreakRuleBound C μ (10 ^ 7) := by
  intro s hs side T L R hLR h perm P_perm X_perm Y_perm covSum numW denW
  obtain ⟨hlam_le3, hHit_le, hCov_le⟩ := hbounds s
  change 0 < h at hh_pos
  change h ≤ 1 / 100 at hh_le
  set S := C.stages s
  let Q_L (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (· < s), (C.stages z).missProb p
  let Q_R (p : Fin 6) : ℝ := ∏ z ∈ univ.filter (s < ·), (C.stages z).missProb p
  let S_intact : ℝ := ∏ sc : Fin 2,
    if side then Q_L (screenProbe sc) * (if sc ∉ T then Q_R (screenProbe sc) else 1)
    else Q_R (screenProbe sc) * (if sc ∉ T then Q_L (screenProbe sc) else 1)
  let Q_all : ℝ := S_intact * ∏ i : Fin 4, (Q_L (weakProbe i) * Q_R (weakProbe i))
  let a (i : Fin 4) : ℝ := (1 - Q_L (weakProbe i)) / (Q_L (weakProbe i) * h)
  let b (j : Fin 4) : ℝ := (1 - Q_R (weakProbe j)) / (Q_R (weakProbe j) * h)
  let M_L (i : Fin 4) : ℝ := ∑ z ∈ univ.filter (· < s), stageRateM C h z i
  let M_R (j : Fin 4) : ℝ := ∑ z ∈ univ.filter (s < ·), stageRateM C h z j
  let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
    (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
  let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
    (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
  let A_LR' (ω : Fin S.numEdges → Bool) : Prop :=
    (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧ (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
    (∀ k : Fin 4, k ∉ L → k ∉ R → ¬S.hitsEnd (weakProbe k) ω)
  let P_perm0 : ℝ := bernProb S.bias {ω | stagePerm S side T ω ∧
    ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω}
  let μL (i : Fin 4) : ℝ :=
    bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / (P_perm * h)
  let μR (j : Fin 4) : ℝ :=
    bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / (P_perm * h)
  let I_LR : ℝ := bernExp S.bias (fun ω => if stagePerm S side T ω ∧ A_LR' ω then
    (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm
  let I_full : ℝ := bernExp S.bias (fun ω => if stagePerm S side T ω then
    (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm
  obtain ⟨hQ_all_pos, habL, habR⟩ : 0 < Q_all ∧
      (∀ i : Fin 4, 0 ≤ M_L i ∧ M_L i ≤ 3 ∧ 0 ≤ a i ∧ a i ≤ 4 ∧ |a i - M_L i| ≤ 18 * h) ∧
      (∀ j : Fin 4, 0 ≤ M_R j ∧ M_R j ≤ 3 ∧ 0 ≤ b j ∧ b j ≤ 4 ∧ |b j - M_R j| ≤ 18 * h) :=
    comp_one_break_rate_ab_approx C h hh_pos hh_le s side T hlam_le3
  obtain ⟨hP0_pos, hP_pos, hratio_P, hμL_le3, hμR_le3⟩ :
      0 < P_perm0 ∧ 0 < P_perm ∧ |P_perm / P_perm0 - 1| ≤ 24 * h ∧
      (∀ i : Fin 4, 0 ≤ μL i ∧ μL i ≤ 3) ∧ (∀ j : Fin 4, 0 ≤ μR j ∧ μR j ≤ 3) :=
    comp_one_break_perm_ratio_le C h hh_pos hh_le s hs side T hHit_le
  have hnum_eq : numW = Q_all * h ^ (L.card + R.card) *
      bernExp S.bias (fun ω => if stagePerm S side T ω ∧ A_LR' ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) :=
    comp_one_break_exact_formula C h hh_pos s side T hLR
  have hden_eq : denW = Q_all * P_perm0 := comp_one_break_den_eq C h hh_pos s side T
  have hden_pos : 0 < denW := by rw [hden_eq]; exact mul_pos hQ_all_pos hP0_pos
  have hquot_eq : numW / (denW * h ^ (L.card + R.card)) = (P_perm / P_perm0) * I_LR := by
    rw [hnum_eq, hden_eq]
    have hne2 : h ^ (L.card + R.card) ≠ 0 := pow_ne_zero _ hh_pos.ne'
    dsimp only [I_LR]
    field_simp [hQ_all_pos.ne', hne2, hP0_pos.ne', hP_pos.ne']
  obtain ⟨hI_LR_nn, hI_full_le, hI_diff_nn, hI_diff_le⟩ :
      0 ≤ I_LR ∧ I_full ≤ 16 * 256 * 82 ∧ 0 ≤ I_full - I_LR ∧ I_full - I_LR ≤ 16 * 256 * 328 * h :=
    stage_perm_trunc_bounds C h hh_pos s hs side T hLR
      (fun i => ⟨(habL i).2.2.1, (habL i).2.2.2.1⟩)
      (fun j => ⟨(habR j).2.2.1, (habR j).2.2.2.1⟩) hHit_le hCov_le
  have hquot_vs_Ifull : |numW / (denW * h ^ (L.card + R.card)) - I_full| ≤ 9500000 * h := by
    rw [hquot_eq, show (P_perm / P_perm0) * I_LR - I_full =
      (P_perm / P_perm0 - 1) * I_LR - (I_full - I_LR) by ring]
    have h1 : |(P_perm / P_perm0 - 1) * I_LR| ≤ 24 * h * (16 * 256 * 82) := by
      rw [abs_mul, abs_of_nonneg hI_LR_nn]
      exact mul_le_mul hratio_P (by linarith only [hI_full_le, hI_diff_nn]) hI_LR_nn (by positivity)
    have h2 : |I_full - I_LR| ≤ 16 * 256 * 328 * h := by
      rw [abs_of_nonneg hI_diff_nn]; exact hI_diff_le
    calc _ ≤ |(P_perm / P_perm0 - 1) * I_LR| + |I_full - I_LR| := abs_sub _ _
      _ ≤ 24 * h * (16 * 256 * 82) + 16 * 256 * 328 * h := add_le_add h1 h2
      _ ≤ 9500000 * h := by linarith only [hh_pos]
  have hprod_diff : |(∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j)) -
      (∏ i ∈ L, X_perm i) * (∏ j ∈ R, Y_perm j)| ≤ 100000 * h :=
    stage_perm_prod_approx hLR hh_pos
      (fun i => by
        have hXeq : X_perm i = M_L i + μL i := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_of_nonneg (add_nonneg (habL i).2.2.1 (hμL_le3 i).1)]
          linarith only [(habL i).2.2.2.1, (hμL_le3 i).2]
        · rw [hXeq, abs_of_nonneg (add_nonneg (habL i).1 (hμL_le3 i).1)]
          linarith only [(habL i).2.1, (hμL_le3 i).2]
        · rw [hXeq, show a i + μL i - (M_L i + μL i) = a i - M_L i by ring]; exact (habL i).2.2.2.2)
      (fun j => by
        have hYeq : Y_perm j = M_R j + μR j := rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_of_nonneg (add_nonneg (habR j).2.2.1 (hμR_le3 j).1)]
          linarith only [(habR j).2.2.2.1, (hμR_le3 j).2]
        · rw [hYeq, abs_of_nonneg (add_nonneg (habR j).1 (hμR_le3 j).1)]
          linarith only [(habR j).2.1, (hμR_le3 j).2]
        · rw [hYeq, show b j + μR j - (M_R j + μR j) = b j - M_R j by ring]; exact (habR j).2.2.2.2)
  obtain ⟨hExp_gen, hExp_LL, hExp_LR, hExp_RR⟩ :=
    stage_perm_prod_expectation C h hh_pos s hs side T hLR (a := a) (b := b) (A_bd := 4)
      (by norm_num) (fun i _ => ⟨(habL i).2.2.1, (habL i).2.2.2.1⟩)
      (fun j _ => ⟨(habR j).2.2.1, (habR j).2.2.2.1⟩)
  have hcov_nn : 0 ≤ covSum := add_nonneg (add_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨hden_pos, ?_, ?_, ?_, ?_⟩
  · have h1 := abs_sub_le (numW / (denW * h ^ (L.card + R.card))) I_full
      ((∏ i ∈ L, X_perm i) * (∏ j ∈ R, Y_perm j))
    have h2 := abs_sub_le I_full ((∏ i ∈ L, (a i + μL i)) * (∏ j ∈ R, (b j + μR j)))
      ((∏ i ∈ L, X_perm i) * (∏ j ∈ R, Y_perm j))
    linarith only [h1, h2, hquot_vs_Ifull, hExp_gen, hprod_diff, hh_pos, hcov_nn]
  · intro i j hij hL hR
    rw [← show L.card + R.card = 2 by rw [hL, hR, card_pair hij, card_empty]]
    have hP := hprod_diff; rw [hL, hR] at hP
    simp only [prod_pair hij, prod_empty, mul_one] at hP
    have h1 := abs_sub_le (numW / (denW * h ^ (L.card + R.card))) I_full
      (X_perm i * X_perm j + localOrientCov C h s i j false false)
    have h2 : |I_full - (X_perm i * X_perm j + localOrientCov C h s i j false false)| =
        |(a i + μL i) * (a j + μL j) - X_perm i * X_perm j| := by
      have heq : I_full = (a i + μL i) * (a j + μL j) +
          localOrientCov C h s i j false false := hExp_LL i j hij hL hR
      rw [heq, add_sub_add_right_eq_sub]
    linarith only [h1, h2, hquot_vs_Ifull, hP, hh_pos]
  · intro i j hij hL hR
    rw [← show L.card + R.card = 2 by rw [hL, hR, card_singleton, card_singleton]]
    have hP := hprod_diff; rw [hL, hR] at hP; simp only [prod_singleton] at hP
    have h1 := abs_sub_le (numW / (denW * h ^ (L.card + R.card))) I_full
      (X_perm i * Y_perm j + localOrientCov C h s i j false true)
    have h2 : |I_full - (X_perm i * Y_perm j + localOrientCov C h s i j false true)| =
        |(a i + μL i) * (b j + μR j) - X_perm i * Y_perm j| := by
      have heq : I_full = (a i + μL i) * (b j + μR j) +
          localOrientCov C h s i j false true := hExp_LR i j hij hL hR
      rw [heq, add_sub_add_right_eq_sub]
    linarith only [h1, h2, hquot_vs_Ifull, hP, hh_pos]
  · intro i j hij hL hR
    rw [← show L.card + R.card = 2 by rw [hL, hR, card_pair hij, card_empty]]
    have hP := hprod_diff; rw [hL, hR] at hP
    simp only [prod_pair hij, prod_empty, one_mul] at hP
    have h1 := abs_sub_le (numW / (denW * h ^ (L.card + R.card))) I_full
      (Y_perm i * Y_perm j + localOrientCov C h s i j true true)
    have h2 : |I_full - (Y_perm i * Y_perm j + localOrientCov C h s i j true true)| =
        |(b i + μR i) * (b j + μR j) - Y_perm i * Y_perm j| := by
      have heq : I_full = (b i + μR i) * (b j + μR j) +
          localOrientCov C h s i j true true := hExp_RR i j hij hL hR
      rw [heq, add_sub_add_right_eq_sub]
    linarith only [h1, h2, hquot_vs_Ifull, hP, hh_pos]

/-- For sufficiently small calibration error every permitted one-break row satisfies
the product estimate and the three signed pair estimates, uniformly in the chain. -/
theorem comp_one_break_count_rule :
    ∃ (y₀ C_cnt : ℝ), 0 < y₀ ∧ 0 < C_cnt ∧
      ∀ {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ} {y : ℝ},
        chainLawEight C = μ → WeakHyp μ y → y ≤ y₀ →
        OneBreakRuleBound C μ C_cnt := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hcosts⟩ := stage_costs
  let y₀ : ℝ := min (1 / 10) (min (Real.sqrt ρ₁) (Real.sqrt (1 / (C₁ + 1))))
  have hy₀_pos : 0 < y₀ := lt_min (by norm_num)
    (lt_min (Real.sqrt_pos.2 hρ₁) (Real.sqrt_pos.2 (by positivity)))
  refine ⟨y₀, 10 ^ 7, hy₀_pos, by norm_num, ?_⟩
  intro C μ y hC hW hy_le
  have hy10 : y ≤ 1 / 10 := hy_le.trans (min_le_left _ _)
  have hy_pos : 0 < y := hW.y_pos
  have hy_ρ₁ : y ^ 2 ≤ ρ₁ := by
    have h1 : y ≤ Real.sqrt ρ₁ := hy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc y ^ 2 ≤ (Real.sqrt ρ₁) ^ 2 := pow_le_pow_left₀ hy_pos.le h1 2
      _ = ρ₁ := Real.sq_sqrt hρ₁.le
  have hy_C₁ : y ^ 2 ≤ 1 / (C₁ + 1) := by
    have h1 : y ≤ Real.sqrt (1 / (C₁ + 1)) :=
      hy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc y ^ 2 ≤ (Real.sqrt (1 / (C₁ + 1))) ^ 2 := pow_le_pow_left₀ hy_pos.le h1 2
      _ = 1 / (C₁ + 1) := Real.sq_sqrt (by positivity)
  have hSH_y2 : StageHyp μ (y ^ 2) := hW.toStageHyp (massA_le_one_of_chain hC)
  have hSH : StageHyp μ ρ₁ := { hSH_y2 with rho_le := hSH_y2.rho_le.trans hy_ρ₁ }
  obtain ⟨hcost_sum, _, hlam_approx, _⟩ := hcosts hC hSH
  have hρ_pos : 0 < ratioRho μ := ratioRho_pos hW.massA_pos hW.massO_pos
  have hρ_le_y2 : ratioRho μ ≤ y ^ 2 := hSH_y2.rho_le
  have hρ100 : ratioRho μ ≤ 1 / 100 :=
    hρ_le_y2.trans ((pow_le_pow_left₀ hy_pos.le hy10 2).trans_eq (by norm_num))
  have hρ_le_one : ratioRho μ ≤ 1 := hρ100.trans (by norm_num)
  have hh_pos : 0 < scaleH μ := scaleH_pos hW.massA_pos hW.massO_pos
  have hh_le : scaleH μ ≤ 1 / 100 := by
    rw [scaleH]
    calc (ratioRho μ) ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hρ_pos.le hρ100 4
      _ ≤ 1 / 100 := by norm_num
  have hC1_rho : C₁ * (ratioRho μ) ^ (7 / 4 : ℝ) ≤ 1 := by
    have hrpow : (ratioRho μ) ^ (7 / 4 : ℝ) ≤ ratioRho μ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le_one (by norm_num : (1 : ℝ) ≤ 7 / 4)
    have h1 : C₁ * ratioRho μ ≤ C₁ * (1 / (C₁ + 1)) :=
      mul_le_mul_of_nonneg_left (hρ_le_y2.trans hy_C₁) hC₁.le
    have h2 : C₁ * (1 / (C₁ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith only [hC₁])]; linarith only [hC₁]
    exact (mul_le_mul_of_nonneg_left hrpow hC₁.le).trans (h1.trans h2)
  exact count_rule_of_bounds C μ hh_pos hh_le fun s =>
    comp_one_break_stage_hit_cov_le hW s hcost_sum hlam_approx hC1_rho

end Percolation.BondChain
