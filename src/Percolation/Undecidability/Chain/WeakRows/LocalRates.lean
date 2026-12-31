/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Context

/-!
# Shape of the cumulative weak rates

See `GUIDE.md` §10. Harris bounds the sum of both local rates by the unconditional
rate. Thus the deficit is nonnegative and the cumulative left profile is monotone on
the support of the break weights.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

/-- Local left+right rates are bounded by `stageRateM`, so `deficitE ≥ 0` and `normProfile` is in
`[0, 1]` and monotone on positive-weight stages. -/
lemma basic_stage_rates (ctx : NeutralCtx) (i : Fin 4) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) :
    0 ≤ localLeftRate ctx.C (scaleH ctx.μ) s i ∧
    0 ≤ localRightRate ctx.C (scaleH ctx.μ) s i ∧
    0 ≤ deficitE ctx.C (scaleH ctx.μ) i s ∧
    deficitE ctx.C (scaleH ctx.μ) i s ≤ 3 ∧
    0 ≤ cumX ctx.C (scaleH ctx.μ) i s ∧
    cumX ctx.C (scaleH ctx.μ) i s ≤ chainLambda ctx.C (scaleH ctx.μ) i ∧
    0 ≤ cumY ctx.C (scaleH ctx.μ) i s ∧
    cumY ctx.C (scaleH ctx.μ) i s ≤ chainLambda ctx.C (scaleH ctx.μ) i ∧
    normProfile ctx.C (scaleH ctx.μ) i s ∈ Set.Icc (0 : ℝ) 1 := by
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  have hP0_pos : 0 < breakNoScreensProb ctx.C s := hs.trans_le
    (bernProb_mono S.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hl_nn : 0 ≤ localLeftRate ctx.C h s i :=
    div_nonneg (bernProb_nonneg S.isBias _) (mul_pos hP0_pos ctx.h_pos).le
  have hr_nn : 0 ≤ localRightRate ctx.C h s i :=
    div_nonneg (bernProb_nonneg S.isBias _) (mul_pos hP0_pos ctx.h_pos).le
  have hsum_le : localLeftRate ctx.C h s i + localRightRate ctx.C h s i ≤ stageRateM ctx.C h s i :=
    by
    let E0 : Set (Fin S.numEdges → Bool) :=
      {ω | ω ∈ S.breakEvent ∧ ∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω}
    have hE0_low : IsLowerSet E0 := by
      have h1 : E0 = {ω | stagePerm S false ∅ ω} := by
        ext ω; simp only [E0, Set.mem_ofPred_eq, stagePerm_empty_iff]
      rw [h1]; exact isLowerSet_stagePerm S false ∅
    have hdisj : Disjoint {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent false (weakProbe i)}
        {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent true (weakProbe i)} :=
      Set.disjoint_left.2 fun ω h1 h2 => S.not_hit_of_break h1.1.1 (h1.2) (h2.2)
    have hunion : {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent false (weakProbe i)} ∪
        {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent true (weakProbe i)} =
        {ω | ω ∈ E0 ∧ S.hitsEnd (weakProbe i) ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, SerialStage.hitsEnd]; tauto
    have hadd : bernProb S.bias {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent false (weakProbe i)} +
        bernProb S.bias {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent true (weakProbe i)} =
        bernProb S.bias {ω | ω ∈ E0 ∧ S.hitsEnd (weakProbe i) ω} := by
      rw [← bernProb_union_disjoint S.bias hdisj, hunion]
    have hFKG : bernProb S.bias {ω | ω ∈ E0 ∧ S.hitsEnd (weakProbe i) ω} ≤
        breakNoScreensProb ctx.C s * S.hitProb (weakProbe i) :=
      bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias hE0_low (S.isUpperSet_hitsEnd _)
    have hL_eq : localLeftRate ctx.C h s i =
        bernProb S.bias {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent false (weakProbe i)} /
          (breakNoScreensProb ctx.C s * h) := by
      dsimp only [localLeftRate, localOrientRate, E0, S]
      congr 2; ext ω; simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, and_assoc]
    have hR_eq : localRightRate ctx.C h s i =
        bernProb S.bias {ω | ω ∈ E0 ∧ ω ∈ S.hitEvent true (weakProbe i)} /
          (breakNoScreensProb ctx.C s * h) := by
      dsimp only [localRightRate, localOrientRate, E0, S]
      congr 2; ext ω; simp only [Set.mem_ofPred_eq, ↓reduceIte, and_assoc]
    rw [hL_eq, hR_eq, ← add_div, hadd, div_le_iff₀ (mul_pos hP0_pos ctx.h_pos)]
    calc bernProb S.bias {ω | ω ∈ E0 ∧ S.hitsEnd (weakProbe i) ω}
        ≤ breakNoScreensProb ctx.C s * S.hitProb (weakProbe i) := hFKG
      _ = stageRateM ctx.C h s i * (breakNoScreensProb ctx.C s * h) := by
          have hh_ne : h ≠ 0 := ctx.h_pos.ne'
          dsimp only [stageRateM, S]; field_simp [hh_ne]
  have he_nn : 0 ≤ deficitE ctx.C h i s := by rw [deficitE]; linarith only [hsum_le]
  have hm_le : stageRateM ctx.C h s i ≤ 3 := by
    have := ctx.hitProb_le_three_h s i
    exact (div_le_iff₀ ctx.h_pos).2 (by linarith only [this])
  have he_le3 : deficitE ctx.C h i s ≤ 3 := by rw [deficitE]; linarith only [hl_nn, hr_nn, hm_le]
  have hX_nn : 0 ≤ cumX ctx.C h i s := add_nonneg
    (sum_nonneg fun z _ =>
      div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)
    hl_nn
  have hY_nn : 0 ≤ cumY ctx.C h i s := add_nonneg
    (sum_nonneg fun z _ =>
      div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le)
    hr_nn
  have hrel := deficitE_eq_lambda_sub ctx.C h i s
  have hX_le : cumX ctx.C h i s ≤ chainLambda ctx.C h i := by linarith only [hrel, he_nn, hY_nn]
  have hY_le : cumY ctx.C h i s ≤ chainLambda ctx.C h i := by linarith only [hrel, he_nn, hX_nn]
  have hlam_pos : 0 < chainLambda ctx.C h i := by linarith only [(ctx.lambda_bounds i).1]
  have hnorm : normProfile ctx.C h i s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hX_nn hlam_pos.le, (div_le_one hlam_pos).2 hX_le⟩
  exact ⟨hl_nn, hr_nn, he_nn, he_le3, hX_nn, hX_le, hY_nn, hY_le, hnorm⟩

/-- Normalized left rates are ordered at positive-weight breaks. -/
lemma normProfile_mono (ctx : NeutralCtx) (i : Fin 4) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    (hst : s ≤ t) :
    normProfile ctx.C (scaleH ctx.μ) i s ≤ normProfile ctx.C (scaleH ctx.μ) i t := by
  have hlam_pos : 0 < chainLambda ctx.C (scaleH ctx.μ) i := by
    linarith only [(ctx.lambda_bounds i).1]
  refine div_le_div_of_nonneg_right ?_ hlam_pos.le
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hbs := ctx.basic_stage_rates i s hs
    have hbt := ctx.basic_stage_rates i t ht
    have hsub : insert s (univ.filter (· < s)) ⊆ univ.filter (· < t) := by
      intro z hz
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hzs
      · exact hlt
      · exact hzs.trans hlt
    have hs_not : s ∉ univ.filter (· < s) := by simp
    have hsum_le : (∑ z ∈ univ.filter (· < s), stageRateM ctx.C (scaleH ctx.μ) z i) +
        stageRateM ctx.C (scaleH ctx.μ) s i ≤
        ∑ z ∈ univ.filter (· < t), stageRateM ctx.C (scaleH ctx.μ) z i := by
      rw [add_comm, ← sum_insert (f := fun z => stageRateM ctx.C (scaleH ctx.μ) z i) hs_not]
      exact sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
        div_nonneg (bernProb_nonneg (ctx.C.stages z).isBias _) ctx.h_pos.le
    have hl_le_m : localLeftRate ctx.C (scaleH ctx.μ) s i ≤ stageRateM ctx.C (scaleH ctx.μ) s i :=
      by
      have := hbs.2.2.1; rw [deficitE] at this; linarith only [this, hbs.2.1]
    rw [cumX, cumX]
    linarith only [hsum_le, hl_le_m, hbt.1]

/-- The normalized hit rate on either side lies between zero and three. -/
lemma orient_rate_bounds (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (i : Fin 4) (u : Bool) :
    0 ≤ localOrientRate ctx.C (scaleH ctx.μ) s i u ∧
      localOrientRate ctx.C (scaleH ctx.μ) s i u ≤ 3 := by
  obtain ⟨hl, hr, he, _⟩ := ctx.basic_stage_rates i s hs
  have hm : stageRateM ctx.C (scaleH ctx.μ) s i ≤ 3 :=
    (div_le_iff₀ ctx.h_pos).mpr (ctx.hitProb_le_three_h s i)
  rw [deficitE, localLeftRate, localRightRate] at he
  rw [localLeftRate] at hl
  rw [localRightRate] at hr
  cases u
  · exact ⟨hl, by linarith only [he, hr, hm]⟩
  · exact ⟨hr, by linarith only [he, hl, hm]⟩

/-- Uniform pointwise bound `|localOrientCov C h s i j u v| ≤ 91` on positive-weight stages. -/
lemma abs_localOrientCov_le (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {i j : Fin 4} (hij : i ≠ j) (u v : Bool) :
    |localOrientCov ctx.C (scaleH ctx.μ) s i j u v| ≤ 91 := by
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  have hP0_pos : 0 < breakNoScreensProb ctx.C s := hs.trans_le
    (bernProb_mono S.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
  have hP0_eq : breakNoScreensProb ctx.C s = bernProb S.bias {ω | stagePerm S false ∅ ω} := by
    dsimp only [breakNoScreensProb, S]; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, stagePerm_empty_iff]
  have hmom := stage_perm_weak_moment_le ctx.C h ctx.h_pos s hs false ∅ (M := 3) (K := 1)
    (by norm_num) (by norm_num) (ctx.hitProb_le_three_h s) (fun a b hab => ctx.hitCov_le_hsq s hab)
    ∅ ∅ {i, j} (disjoint_empty_left _) (disjoint_empty_left _)
    (disjoint_empty_left _)
  simp only [notMem_empty, false_imp_iff, implies_true, true_and, card_empty,
    zero_add, card_pair hij, mem_insert, mem_singleton, forall_eq_or_imp,
    forall_eq] at hmom
  have hjoint_le : bernProb S.bias {ω | ω ∈ S.breakEvent ∧
      (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
      (if u then ω ∈ S.hitEvent true (weakProbe i) else ω ∈ S.hitEvent false (weakProbe i)) ∧
      (if v then ω ∈ S.hitEvent true (weakProbe j) else ω ∈ S.hitEvent false (weakProbe j))} /
      (breakNoScreensProb ctx.C s * h ^ 2) ≤ 82 := by
    rw [← div_div, div_le_iff₀ (sq_pos_of_pos ctx.h_pos)]
    calc _ ≤ bernProb S.bias {ω | stagePerm S false ∅ ω ∧
            S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} /
            bernProb S.bias {ω | stagePerm S false ∅ ω} := by
          rw [hP0_eq]
          refine div_le_div_of_nonneg_right (bernProb_mono S.isBias fun ω hω =>
            ?_) (hP0_eq ▸ hP0_pos).le
          refine ⟨(stagePerm_empty_iff S false ω).2 ⟨hω.1, hω.2.1⟩, ?_, ?_⟩
          · cases u <;> [exact Or.inl hω.2.2.1; exact Or.inr hω.2.2.1]
          · cases v <;> [exact Or.inl hω.2.2.2; exact Or.inr hω.2.2.2]
      _ ≤ (3 ^ 4 + 1 : ℝ) * h ^ 2 := hmom
      _ = 82 * h ^ 2 := by norm_num
  have hri := ctx.orient_rate_bounds s hs i u
  have hrj := ctx.orient_rate_bounds s hs j v
  have hcov_eq : localOrientCov ctx.C h s i j u v =
      bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
        (if u then ω ∈ S.hitEvent true (weakProbe i) else ω ∈ S.hitEvent false (weakProbe i)) ∧
        (if v then ω ∈ S.hitEvent true (weakProbe j) else ω ∈ S.hitEvent false (weakProbe j))} /
        (breakNoScreensProb ctx.C s * h ^ 2) -
      localOrientRate ctx.C h s i u * localOrientRate ctx.C h s j v := by
    have hh_ne : h ≠ 0 := ctx.h_pos.ne'
    unfold localOrientCov; dsimp only [S]
    field_simp [hh_ne, hP0_pos.ne']
  have hjoint_nn : 0 ≤ bernProb S.bias {ω | ω ∈ S.breakEvent ∧
      (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
      (if u then ω ∈ S.hitEvent true (weakProbe i) else ω ∈ S.hitEvent false (weakProbe i)) ∧
      (if v then ω ∈ S.hitEvent true (weakProbe j) else ω ∈ S.hitEvent false (weakProbe j))} /
      (breakNoScreensProb ctx.C s * h ^ 2) :=
    div_nonneg (bernProb_nonneg S.isBias _) (mul_pos hP0_pos (sq_pos_of_pos ctx.h_pos)).le
  have hprod_le : localOrientRate ctx.C h s i u * localOrientRate ctx.C h s j v ≤ 9 := by
    nlinarith only [hri.1, hri.2, hrj.1, hrj.2]
  have hprod_nn : 0 ≤ localOrientRate ctx.C h s i u * localOrientRate ctx.C h s j v :=
    mul_nonneg hri.1 hrj.1
  rw [hcov_eq, abs_le]
  exact ⟨by linarith only [hjoint_nn, hprod_le], by linarith only [hjoint_le, hprod_nn]⟩

end Percolation.BondChain.NeutralCtx
