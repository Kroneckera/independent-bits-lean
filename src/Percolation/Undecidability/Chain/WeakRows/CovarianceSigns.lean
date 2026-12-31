/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.LocalRates
public import Percolation.Elimination.BHK

/-!
# Signs and row sums of oriented covariances

See `GUIDE.md` §10. A nontrivial exceptional pair excludes the screens. On that stage
the two-set inequality gives a nonnegative left-left covariance. Harris bounds each row
sum in terms of the other probe's deficit and the stage hit covariance.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

/-- Either `localOrientCov` vanishes for all orientations `(u, v)` at stage `s`, or no screen
probe ever hits an end in stage `s` (when `s` is exceptional supported on `{i, j}`). -/
private lemma two_weak_exc_or_cov_zero (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {i j : Fin 4} (hij : i ≠ j) :
    (∀ u v : Bool, localOrientCov ctx.C (scaleH ctx.μ) s i j u v = 0) ∨
    (∀ sc : Fin 2, ∀ ω, ¬(ctx.C.stages s).hitsEnd (screenProbe sc) ω) := by
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  rcases ctx.C.stage_kind s with hPar | ⟨i₀, j₀, _, hExc⟩
  · exact Or.inl fun u v => isParallel_localOrientCov_eq_zero ctx.C h s hPar hs hij u v
  · by_cases hboth : (weakProbe i = i₀ ∧ weakProbe j = j₀) ∨ (weakProbe i = j₀ ∧ weakProbe j = i₀)
    · right
      intro sc ω
      have hne : screenProbe sc ≠ i₀ ∧ screenProbe sc ≠ j₀ := by
        rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(weakProbe_ne_screenProbe i sc).symm, (weakProbe_ne_screenProbe j sc).symm⟩
        · exact ⟨(weakProbe_ne_screenProbe j sc).symm, (weakProbe_ne_screenProbe i sc).symm⟩
      exact (stage_not_hitsEnd_of_not_mem S (screenProbe sc) (hExc _ hne.1 hne.2) ω).2.2
    · left
      intro u v
      have hzero : (∀ ω, ¬S.hitsEnd (weakProbe i) ω) ∨ (∀ ω, ¬S.hitsEnd (weakProbe j) ω) := by
        have hne_ij : weakProbe i ≠ weakProbe j := fun heq => hij (weakProbe_injective heq)
        by_cases hi1 : weakProbe i = i₀
        · right; intro ω
          have hj1 : weakProbe j ≠ i₀ := fun heq => hne_ij (hi1.trans heq.symm)
          have hj2 : weakProbe j ≠ j₀ := fun heq => hboth (Or.inl ⟨hi1, heq⟩)
          exact (stage_not_hitsEnd_of_not_mem S (weakProbe j) (hExc _ hj1 hj2) ω).2.2
        · by_cases hi2 : weakProbe i = j₀
          · right; intro ω
            have hj1 : weakProbe j ≠ i₀ := fun heq => hboth (Or.inr ⟨hi2, heq⟩)
            have hj2 : weakProbe j ≠ j₀ := fun heq => hne_ij (hi2.trans heq.symm)
            exact (stage_not_hitsEnd_of_not_mem S (weakProbe j) (hExc _ hj1 hj2) ω).2.2
          · left; intro ω
            exact (stage_not_hitsEnd_of_not_mem S (weakProbe i) (hExc _ hi1 hi2) ω).2.2
      rcases hzero with hi | hj
      · exact localOrientCov_eq_zero_of_miss ctx.C h s hi j u v
      · rw [localOrientCov_comm]; exact localOrientCov_eq_zero_of_miss ctx.C h s hj i v u

/-- Nonnegativity of `localOrientCov ... false false` via BHK's two-set inequality. -/
lemma localOrientCov_LL_nonneg (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {i j : Fin 4} (hij : i ≠ j) :
    0 ≤ localOrientCov ctx.C (scaleH ctx.μ) s i j false false := by
  classical
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  rcases ctx.two_weak_exc_or_cov_zero s hs hij with hcov0 | hnosc
  · rw [hcov0 false false]
  · have hP0_pos : 0 < breakNoScreensProb ctx.C s := hs.trans_le
      (bernProb_mono S.isBias fun _ hω => ⟨hω.1, fun sc => hω.2 (screenProbe sc)⟩)
    let U : Finset (Bool ⊕ (Fin 6 ⊕ Fin S.numHidden)) := {.inl false}
    let X : Finset (Bool ⊕ (Fin 6 ⊕ Fin S.numHidden)) := {.inl true}
    let F (k : Fin 4) (A : Finset (Bool ⊕ (Fin 6 ⊕ Fin S.numHidden))) : ℝ :=
      if .inr (.inl (weakProbe k)) ∈ A then 1 else 0
    have hm (k) : Monotone (F k) := fun A B hAB => by
      unfold F
      split_ifs with h1 h2 <;> [rfl; exact absurd (hAB h1) h2; norm_num; rfl]
    have hn (k A) : 0 ≤ F k A := by unfold F; split <;> norm_num
    have hdisj : ∀ ω, Disjoint U (S.net.cluster ω X) ↔ ω ∈ S.breakEvent := fun ω => by
      simp only [U, X, disjoint_singleton_left, S.net.mem_cluster_singleton_comm,
        SerialStage.mem_breakEvent]
    have hmem : ∀ (k : Fin 4) ω,
        .inr (.inl (weakProbe k)) ∈ S.net.cluster ω U ↔
          ω ∈ S.hitEvent false (weakProbe k) := fun k ω => by
      simp only [U, S.net.mem_cluster_singleton_comm, SerialStage.mem_hitEvent]
    have hbhk := S.net.twoSet_le S.isBias U X X (hm i) (hm j) (hn i) (hn j)
    have hnosc' : ∀ (sc : Fin 2) ω, ¬S.hitsEnd (screenProbe sc) ω := hnosc
    have hP0_eq : S.net.avoidProb S.bias U (X ∪ X) = breakNoScreensProb ctx.C s := by
      rw [union_self, Network.avoidProb_apply, bernExp_ite_one]
      change bernProb S.bias _ = bernProb S.bias _
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, hdisj]
      exact ⟨fun h => ⟨h, fun sc => hnosc' sc ω⟩, fun h => h.1⟩
    have hsingle (k) : S.net.rootedWeight S.bias U X (F k) =
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
          ω ∈ S.hitEvent false (weakProbe k)} := by
      rw [Network.rootedWeight_apply, ← bernExp_ite_one]
      refine bernExp_congr S.bias fun ω => ?_
      simp only [F, hdisj, hmem, hnosc', not_false_eq_true, implies_true, true_and]
      split_ifs <;> simp_all only [and_self, not_true_eq_false, and_false,
        false_and, not_false_eq_true]
    have hfg_eq : S.net.rootedWeight S.bias U (X ∩ X) (fun A => F i A * F j A) =
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          ω ∈ S.hitEvent false (weakProbe i) ∧ ω ∈ S.hitEvent false (weakProbe j)} := by
      rw [inter_self, Network.rootedWeight_apply, ← bernExp_ite_one]
      refine bernExp_congr S.bias fun ω => ?_
      dsimp only [F]; simp only [hdisj, hmem, hnosc', not_false_eq_true, implies_true, true_and]
      by_cases h1 : ω ∈ S.breakEvent <;> by_cases h2 : ω ∈ S.hitEvent false (weakProbe i) <;>
        by_cases h3 : ω ∈ S.hitEvent false (weakProbe j) <;>
          simp only [h1, h2, h3, ↓reduceIte, false_and, and_false, and_self, one_mul, zero_mul]
    rw [hP0_eq, hsingle i, hsingle j, hfg_eq] at hbhk
    have hh_ne : h ≠ 0 := ctx.h_pos.ne'
    have hcov_rew : localOrientCov ctx.C h s i j false false =
        (bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
            ω ∈ S.hitEvent false (weakProbe i) ∧ ω ∈ S.hitEvent false (weakProbe j)} *
              breakNoScreensProb ctx.C s -
          bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
            ω ∈ S.hitEvent false (weakProbe i)} *
          bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
            ω ∈ S.hitEvent false (weakProbe j)}) / (breakNoScreensProb ctx.C s ^ 2 * h ^ 2) := by
      unfold localOrientCov localOrientRate
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [S]
      field_simp [hh_ne, hP0_pos.ne']
    rw [hcov_rew]
    exact div_nonneg (sub_nonneg.2 hbhk) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Harris row-sum bound on `localOrientCov` (`c^{uL} + c^{uR} ≤ 3 e_j + hitCov / (breakProb h²)`).
-/
lemma localOrientCov_row_le (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {i j : Fin 4} (hij : i ≠ j) (u : Bool) :
    localOrientCov ctx.C (scaleH ctx.μ) s i j u false +
      localOrientCov ctx.C (scaleH ctx.μ) s i j u true ≤
      3 * deficitE ctx.C (scaleH ctx.μ) j s +
      (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) /
        ((ctx.C.stages s).breakProb * scaleH ctx.μ ^ 2) := by
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  have hbj := ctx.basic_stage_rates j s hs
  rcases ctx.two_weak_exc_or_cov_zero s hs hij with hcov0 | hnosc
  · rw [hcov0 u false, hcov0 u true, add_zero]
    exact add_nonneg (mul_nonneg (by norm_num) hbj.2.2.1)
      (div_nonneg (hitCov_nonneg ctx.C s _ _)
        (mul_nonneg (bernProb_nonneg S.isBias _) (sq_nonneg _)))
  · have hP0_eq : breakNoScreensProb ctx.C s = S.breakProb := by
      dsimp only [breakNoScreensProb, SerialStage.breakProb, S]; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, hnosc, not_false_eq_true, implies_true, and_true]
    have hP0_pos : 0 < S.breakProb := hs.trans_le
      (bernProb_mono S.isBias fun _ hω => hω.1)
    have hh_pos : 0 < h := ctx.h_pos
    have hh_ne : h ≠ 0 := hh_pos.ne'
    let hitI : (Fin S.numEdges → Bool) → Prop :=
      fun ω => if u then ω ∈ S.hitEvent true (weakProbe i) else ω ∈ S.hitEvent false (weakProbe i)
    have hdisj : Disjoint {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent false (weakProbe j)}
        {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent true (weakProbe j)} :=
      Set.disjoint_left.2 fun ω h1 h2 => S.not_hit_of_break h1.1 (h1.2.2) (h2.2.2)
    have hunion : {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent false (weakProbe j)} ∪
        {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent true (weakProbe j)} =
        {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ S.hitsEnd (weakProbe j) ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq, SerialStage.hitsEnd]; tauto
    have hhar : bernProb S.bias {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ S.hitsEnd (weakProbe j) ω} ≤
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ hitI ω} * S.hitProb (weakProbe j) +
          S.hitCov (weakProbe i) (weakProbe j) := by
      have hh := S.bernProb_break_hit_le u (weakProbe i) (weakProbe j)
      cases u <;> simpa only [hitI, Bool.false_eq_true, ↓reduceIte,
        Set.inter_def, Set.mem_ofPred_eq, and_assoc] using hh
    have hri_eq : localOrientRate ctx.C h s i u =
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ hitI ω} / (S.breakProb * h) := by
      unfold localOrientRate; rw [hP0_eq]; congr 2; ext ω
      simp only [Set.mem_ofPred_eq, hitI, S, hnosc, not_false_eq_true, implies_true, true_and]
    have hsum_eq : localOrientCov ctx.C h s i j u false + localOrientCov ctx.C h s i j u true =
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ S.hitsEnd (weakProbe j) ω} /
          (S.breakProb * h ^ 2) -
        localOrientRate ctx.C h s i u * (localLeftRate ctx.C h s j + localRightRate ctx.C h s j) :=
          by
      unfold localOrientCov localLeftRate localRightRate
      simp only [Bool.false_eq_true, ↓reduceIte, hP0_eq]
      have hnosc' : ∀ (sc : Fin 2) ω, ¬S.hitsEnd (screenProbe sc) ω := hnosc
      have hsL : {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hitI ω ∧ ω ∈ S.hitEvent false (weakProbe j)} =
          {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent false (weakProbe j)} := by
        ext ω; simp only [Set.mem_ofPred_eq, hnosc', not_false_eq_true, implies_true, true_and]
      have hsR : {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hitI ω ∧ ω ∈ S.hitEvent true (weakProbe j)} =
          {ω | ω ∈ S.breakEvent ∧ hitI ω ∧ ω ∈ S.hitEvent true (weakProbe j)} := by
        ext ω; simp only [Set.mem_ofPred_eq, hnosc', not_false_eq_true, implies_true, true_and]
      change (bernProb S.bias {ω | ω ∈ S.breakEvent ∧
        (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hitI ω ∧ ω ∈ S.hitEvent false (weakProbe j)} / S.breakProb - _) / h ^ 2 +
        (bernProb S.bias {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
          hitI ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / S.breakProb - _) / h ^ 2 = _
      rw [hsL, hsR]
      have hadd := bernProb_union_disjoint S.bias hdisj
      rw [hunion] at hadd
      have hcomb : ∀ a b x y : ℝ, (a / S.breakProb - x) / h ^ 2 + (b / S.breakProb - y) / h ^ 2 =
          (a + b) / (S.breakProb * h ^ 2) - (x + y) / h ^ 2 := fun a b x y => by
        field_simp [hh_ne, hP0_pos.ne']; ring
      rw [hcomb, ← hadd]; field_simp [hh_ne, hP0_pos.ne']
    have hri_le := (ctx.orient_rate_bounds s hs i u).2
    rw [hsum_eq]
    calc _ ≤ (bernProb S.bias {ω | ω ∈ S.breakEvent ∧ hitI ω} * S.hitProb (weakProbe j) +
            S.hitCov (weakProbe i) (weakProbe j)) / (S.breakProb * h ^ 2) -
          localOrientRate ctx.C h s i u *
            (localLeftRate ctx.C h s j + localRightRate ctx.C h s j) :=
          sub_le_sub_right (div_le_div_of_nonneg_right hhar
            (mul_pos hP0_pos (sq_pos_of_pos hh_pos)).le) _
      _ = localOrientRate ctx.C h s i u * deficitE ctx.C h j s +
          S.hitCov (weakProbe i) (weakProbe j) / (S.breakProb * h ^ 2) := by
          rw [hri_eq, deficitE, stageRateM]; dsimp only [S]; field_simp [hh_ne, hP0_pos.ne']; ring
      _ ≤ 3 * deficitE ctx.C h j s +
          S.hitCov (weakProbe i) (weakProbe j) / (S.breakProb * h ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hri_le hbj.2.2.1) le_rfl

/-- Unweighted upper bound `c^{LL}(s) ≤ m_{si} m_{sj} + hitCov(s) / h²` via Harris's inequality. -/
lemma localOrientCov_LL_le_prod_add_cov (ctx : NeutralCtx) (s : Fin ctx.C.len)
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) {i j : Fin 4} (hij : i ≠ j) :
    localOrientCov ctx.C (scaleH ctx.μ) s i j false false ≤
      stageRateM ctx.C (scaleH ctx.μ) s i * stageRateM ctx.C (scaleH ctx.μ) s j +
      (ctx.C.stages s).hitCov (weakProbe i) (weakProbe j) / scaleH ctx.μ ^ 2 := by
  classical
  set S := ctx.C.stages s
  set h := scaleH ctx.μ
  have hh_pos : 0 < h := ctx.h_pos
  have hh_ne : h ≠ 0 := hh_pos.ne'
  rcases ctx.two_weak_exc_or_cov_zero s hs hij with hcov0 | hnosc
  · rw [hcov0 false false]
    exact add_nonneg (mul_nonneg (div_nonneg (bernProb_nonneg S.isBias _) hh_pos.le)
        (div_nonneg (bernProb_nonneg S.isBias _) hh_pos.le))
      (div_nonneg (hitCov_nonneg ctx.C s _ _) (sq_nonneg _))
  · have hP0_eq : breakNoScreensProb ctx.C s = S.breakProb := by
      dsimp only [breakNoScreensProb, SerialStage.breakProb, S]; congr 1; ext ω
      simp only [Set.mem_ofPred_eq, hnosc, not_false_eq_true, implies_true, and_true]
    have hP0_pos : 0 < S.breakProb := hs.trans_le (bernProb_mono S.isBias fun _ hω => hω.1)
    have hU : IsUpperSet {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} :=
      fun _ _ hle hω => ⟨S.isUpperSet_hitsEnd _ hle hω.1, S.isUpperSet_hitsEnd _ hle hω.2⟩
    have hFKG := bernProb_inter_le_mul_of_isLowerSet_isUpperSet S.isBias S.isLowerSet_breakEvent hU
    have hcov_id : bernProb S.bias {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} =
        S.hitProb (weakProbe i) * S.hitProb (weakProbe j) +
          S.hitCov (weakProbe i) (weakProbe j) := by
      have h1 : S.hitCov (weakProbe i) (weakProbe j) =
          bernProb S.bias {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} -
            S.hitProb (weakProbe i) * S.hitProb (weakProbe j) := by
        simp only [SerialStage.hitCov, bernCov, SerialStage.hitProb, ← bernExp_ite_one]
        congr 1
        refine bernExp_congr S.bias fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        by_cases h1 : S.hitsEnd (weakProbe i) ω <;>
          by_cases h2 : S.hitsEnd (weakProbe j) ω <;> simp [h1, h2]
      linarith only [h1]
    have hsub : {ω | ω ∈ S.breakEvent ∧ (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
        ω ∈ S.hitEvent false (weakProbe i) ∧ ω ∈ S.hitEvent false (weakProbe j)} ⊆
        {ω | ω ∈ S.breakEvent} ∩ {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} :=
      fun _ hω => ⟨hω.1, Or.inl hω.2.2.1, Or.inl hω.2.2.2⟩
    have hbi := ctx.basic_stage_rates i s hs
    have hbj := ctx.basic_stage_rates j s hs
    have hprod_nn : 0 ≤ (localOrientRate ctx.C h s i false * h) *
        (localOrientRate ctx.C h s j false * h) :=
      mul_nonneg (mul_nonneg hbi.1 hh_pos.le) (mul_nonneg hbj.1 hh_pos.le)
    unfold localOrientCov
    simp only [Bool.false_eq_true, ↓reduceIte, hP0_eq]
    calc _ ≤ (bernProb S.bias {ω | ω ∈ S.breakEvent ∧
      (∀ sc : Fin 2, ¬S.hitsEnd (screenProbe sc) ω) ∧
            ω ∈ S.hitEvent false (weakProbe i) ∧ ω ∈ S.hitEvent false (weakProbe j)} /
              S.breakProb) / h ^ 2 :=
          div_le_div_of_nonneg_right (sub_le_self _ hprod_nn) (sq_nonneg _)
      _ ≤ (bernProb S.bias ({ω | ω ∈ S.breakEvent} ∩
            {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω}) / S.breakProb) / h ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (bernProb_mono S.isBias hsub)
            hP0_pos.le) (sq_nonneg _)
      _ ≤ (S.breakProb * bernProb S.bias
            {ω | S.hitsEnd (weakProbe i) ω ∧ S.hitsEnd (weakProbe j) ω} / S.breakProb) / h ^ 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hFKG hP0_pos.le) (sq_nonneg _)
      _ = stageRateM ctx.C h s i * stageRateM ctx.C h s j +
          S.hitCov (weakProbe i) (weakProbe j) / h ^ 2 := by
          rw [mul_div_cancel_left₀ _ hP0_pos.ne', hcov_id]
          dsimp only [stageRateM, S]; field_simp [hh_ne]

end Percolation.BondChain.NeutralCtx
