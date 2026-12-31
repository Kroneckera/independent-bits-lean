/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Params
public import Percolation.Undecidability.Pair.SiteTrigger.ExistsExperiment

/-!
# How the star tests imply the port tests

Each half-port monitor is tested against the same set of nonmonitor terminals. The rate and
calibration estimates give the hypotheses for extracting a contact experiment.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {h lL lR N : ℕ} {T V E : Type*}

/-- Convert a `MonitorResAt` bound at `(ε^60, ε^120)` with `P_{BA} ≤ 1/4` into a `MonitorTest`
at tolerance `4 ε^60`. -/
lemma monitorTest_of_monitorResAt [Finite T] {μ : Setoid T → ℝ}
    {B A z : T} {S : Finset T} {ε : ℝ}
    (hε0 : 0 < ε) (hε60 : ε ^ 60 ≤ 1 / 16)
    (hBA0 : 0 ≤ connProb μ B A) (hBA : connProb μ B A ≤ 1 / 4)
    (hAv : ∀ v ∈ S, connProb μ A v ∈ Set.Icc (0 : ℝ) 1)
    (hres : StarData.MonitorResAt μ B A z (ε ^ 60) (ε ^ 120) S) :
    MonitorTest μ B A z S (4 * ε ^ 60) := by
  set σ := ε ^ 60
  have hσ_pos : 0 < σ := pow_pos hε0 60
  have hσ2 : ε ^ 120 = σ ^ 2 := by rw [← pow_mul]
  obtain ⟨hzB, hzA, hzv⟩ := hres
  rw [hσ2] at hzB hzA
  have hB1 := (abs_le.1 hzB).1
  have hA1 : σ - σ ^ 2 ≤ connProb μ z A := by linarith only [(abs_le.1 hzA).1]
  have hA2 : connProb μ z A ≤ σ + σ ^ 2 := by linarith only [(abs_le.1 hzA).2]
  have hdenom : σ / 2 ≤ connProb μ z B - connProb μ z A * connProb μ B A := by
    have hmul : connProb μ z A * connProb μ B A ≤ (σ + σ ^ 2) * (1 / 4) :=
      mul_le_mul hA2 hBA hBA0 (by positivity)
    nlinarith only [hB1, hmul, hσ_pos, hε60]
  refine ⟨by linarith only [hdenom, hσ_pos], fun v hv hvA hvB => ?_⟩
  have hv_res := hzv v hv hvA hvB
  rw [hσ2] at hv_res
  have hv2 := (abs_le.1 hv_res).2
  have hAv_mem := hAv v hv
  have hdiff : connProb μ z v - connProb μ z A * connProb μ A v ≤ 2 * σ ^ 2 := by
    have h1 : (σ - σ ^ 2) * connProb μ A v ≤ connProb μ z A * connProb μ A v :=
      mul_le_mul_of_nonneg_right hA1 hAv_mem.1
    nlinarith only [hv2, h1, hAv_mem.1, hAv_mem.2, hσ_pos]
  have h1BA0 : 0 ≤ 1 - connProb μ B A := by linarith only [hBA]
  have h1BA1 : 1 - connProb μ B A ≤ 1 := by linarith only [hBA0]
  have hlhs : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
      2 * σ ^ 2 := by
    by_cases hsign : 0 ≤ connProb μ z v - connProb μ z A * connProb μ A v
    · exact (mul_le_mul h1BA1 hdiff hsign zero_le_one).trans (by ring_nf; rfl)
    · have hneg : (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h1BA0 (le_of_not_ge hsign)
      nlinarith only [hneg, sq_nonneg σ]
  have hrhs : 2 * σ ^ 2 ≤ 4 * σ * (connProb μ z B - connProb μ z A * connProb μ B A) := by
    nlinarith only [hdenom, hσ_pos]
  exact hlhs.trans hrhs

/-- `MonitorTest` is monotone in the tested set `S` (contravariant) and tolerance `δ`. -/
private lemma monitorTest_mono [Finite T] {μ : Setoid T → ℝ} {B A z : T}
    {S S' : Finset T} {δ δ' : ℝ}
    (hM : MonitorTest μ B A z S δ) (hS : S' ⊆ S) (hδ : δ ≤ δ') :
    MonitorTest μ B A z S' δ' :=
  ⟨hM.1, fun v hv hvA hvB =>
    (hM.2 v (hS hv) hvA hvB).trans (mul_le_mul_of_nonneg_right hδ hM.1.le)⟩

/-- Total-variation bound for `ContactExperiment.adjustRates`: at most `3 ∑ |t i - t' i|`. -/
lemma tv_adjustRates_le {m : ℕ} {L : Type*} [Finite L] {t t' : Fin m → ℝ}
    (ce : ContactExperiment m L t)
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    (1 / 2 : ℝ) * ∑ y : PortObs m L, |ce.obsLaw y - (ce.adjustRates ht ht').obsLaw y| ≤
      3 * ∑ i, |t i - t' i| := by
  classical
  set ce' := ce.adjustRates ht ht'
  let f : PortObs m L → ℝ := fun y => if ce'.obsLaw y ≤ ce.obsLaw y then 1 else -1
  have hf : ∀ y, |f y| ≤ 1 := fun y => by dsimp [f]; split_ifs <;> norm_num
  have hsum : ∑ y : PortObs m L, |ce.obsLaw y - ce'.obsLaw y| =
      ce.envExp (fun z => ce.condExp f z - ce'.condExp f z) := by
    have h1 : ∑ y : PortObs m L, |ce.obsLaw y - ce'.obsLaw y| =
        ∑ y : PortObs m L, (ce.obsLaw y - ce'.obsLaw y) * f y :=
      sum_congr rfl fun y _ => by
        dsimp [f]; split_ifs with h
        · rw [mul_one, abs_of_nonneg (sub_nonneg.2 h)]
        · rw [mul_neg_one, abs_of_neg (sub_neg.2 (lt_of_not_ge h))]
    rw [h1]
    simp only [sub_mul, sum_sub_distrib, ce.sum_obsLaw_mul, ce'.sum_obsLaw_mul,
      ContactExperiment.exp]
    exact (ce.envExp_sub (ce.condExp f) (ce'.condExp f)).symm
  rw [hsum]
  have hle : ce.envExp (fun z => ce.condExp f z - ce'.condExp f z) ≤
      6 * ∑ i, |t i - t' i| := by
    calc ce.envExp (fun z => ce.condExp f z - ce'.condExp f z)
        ≤ ce.envExp (fun z => |ce.condExp f z - ce'.condExp f z|) :=
          ce.envExp_mono fun z => le_abs_self _
      _ ≤ ce.envExp (fun _ => 6 * ∑ i, |t i - t' i|) :=
          ce.envExp_mono fun z => ce.abs_condExp_adjustRates_sub_le ht ht' hf z
      _ = 6 * ∑ i, |t i - t' i| := ce.envExp_const _
  linarith only [hle]

/-- Membership of the observed exterior in `sd.nonMonSet`. -/
lemma probeL_subset_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) :
    sd.probeL ⊆ sd.nonMonSet := fun _ hv =>
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hv))))))))

private lemma U_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) :
    sd.U ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_singleton_self _)))))))))

private lemma BM_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.BM j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))))))))

private lemma AM_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.AM j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))))))

private lemma CM_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.CM j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))))))

private lemma BH_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.BH j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))))

private lemma AH_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.AH j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))))

private lemma CH_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (j : Fin h) :
    sd.CH j ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))

/-- Left tags are among the nonmonitor terminals. -/
lemma tagL_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (a : Fin lL) :
    sd.tagL a ∈ sd.nonMonSet :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))

/-- Right tags are among the nonmonitor terminals. -/
lemma tagR_mem_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) (b : Fin lR) :
    sd.tagR b ∈ sd.nonMonSet :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ b))

/-- `sd.toPortMonitorData.testedSet ⊆ sd.nonMonSet`. -/
private lemma testedSet_subset_nonMonSet [DecidableEq T] (sd : StarData h lL lR T) :
    sd.toPortMonitorData.testedSet ⊆ sd.nonMonSet := by
  intro v hv
  simp only [PortMonitorData.testedSet, StarData.toPortMonitorData, mem_union, mem_image,
    mem_univ, true_and, mem_singleton] at hv
  rcases hv with ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hvL) | rfl)
  · unfold StarData.halfB
    split_ifs
    · exact BM_mem_nonMonSet sd _
    · exact BH_mem_nonMonSet sd _
  · unfold StarData.halfA
    split_ifs
    · exact AM_mem_nonMonSet sd _
    · exact AH_mem_nonMonSet sd _
  · unfold StarData.halfC
    split_ifs
    · exact CM_mem_nonMonSet sd _
    · exact CH_mem_nonMonSet sd _
  · exact probeL_subset_nonMonSet sd hvL
  · exact U_mem_nonMonSet sd

/-- `connProb (G.termLaw f p) x y ∈ [0, 1]` under `IsBias p`. -/
lemma connProb_termLaw_mem [Finite T] [Fintype E] [DecidableEq E]
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p) (x y : T) :
    connProb (G.termLaw f p) x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [connProb_termLaw]
  exact ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩

open Classical in
/-- Lift a single mark-to-target failure bound from `G` to `ce` via TV distance `≤ 2 ε^6`. -/
lemma ce_active_miss_le [Finite T] [DecidableEq T] [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (_hp_bias : IsBias p)
    (ce : ContactExperiment (2 * h) sd.probeL sd.halfRate)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs (2 * h) sd.probeL,
      |sd.toPortMonitorData.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ 2 * ε ^ 6)
    (i : Fin (2 * h)) (l : sd.probeL)
    (hleak : lawProb (G.termLaw f p) {π | π (sd.halfB i) l.val ∧ ¬π (sd.halfB i) (sd.halfA i)} ≤
      4 * ε ^ 60)
    (hBA : |connProb (G.termLaw f p) (sd.halfB i) (sd.halfA i) - sd.halfRate i| ≤ ε ^ 40)
    (hBl : |connProb (G.termLaw f p) (sd.halfB i) l.val - sd.halfRate i| ≤ ε ^ 6) :
    ce.exp (fun y => if y.fst i = true ∧ ¬y.snd (.inr i) (.inl l) then 1 else 0) ≤ 6 * ε ^ 6 := by
  set pt := sd.toPortMonitorData.toPortTriple
  let φ : PortObs (2 * h) sd.probeL → ℝ := fun y =>
    if y.fst i = true ∧ ¬y.snd (.inr i) (.inl l) then 1 else 0
  have hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    dsimp [φ]; split_ifs <;> constructor <;> norm_num
  have hshift := (SiteTrigger.abs_exp_obs_sub_ce_exp_le pt G f p ce hφ).trans hTV
  have hG_eq : bernExp p (fun ω => φ (pt.obs G f ω)) =
      connProb (G.termLaw f p) (sd.halfB i) (sd.halfA i) -
      connProb (G.termLaw f p) (sd.halfB i) l.val +
      lawProb (G.termLaw f p) {π | π (sd.halfB i) l.val ∧ ¬π (sd.halfB i) (sd.halfA i)} := by
    rw [connProb_termLaw, connProb_termLaw, lawProb_termLaw,
      bernProb_def, bernProb_def, bernProb_def, ← bernExp_sub, ← bernExp_add]
    refine bernExp_congr p fun ω => ?_
    by_cases h1 : G.conn ω (f (sd.halfB i)) (f (sd.halfA i)) <;>
      by_cases h2 : G.conn ω (f (sd.halfB i)) (f l.val) <;>
      simp [φ, pt, PortTriple.obs, StarData.toPortMonitorData, h1, h2]
  have he40 : ε ^ 40 ≤ ε ^ 6 := hp.eps_pow_le (show 6 ≤ 40 by norm_num)
  have he6 : 0 ≤ ε ^ 6 := pow_nonneg hp.eps_pos.le 6
  have hBA_le := (abs_le.1 hBA).2
  have hBl_ge := (abs_le.1 hBl).1
  have hshift_le : -(2 * ε ^ 6) ≤ (bernExp p fun ω => φ (pt.obs G f ω)) - ce.exp φ :=
    (abs_le.1 hshift).1
  have hG_le : bernExp p (fun ω => φ (pt.obs G f ω)) ≤ 4 * ε ^ 6 := by
    rw [hG_eq]
    have h60' : 4 * ε ^ 60 ≤ ε ^ 6 := by
      have h1 : ε ^ 60 = ε ^ 6 * ε ^ 54 := by rw [← pow_add]
      have h2 : ε ^ 54 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 54 by norm_num)
      have h3 : ε ≤ 1 / 1000000 := by
        have := hp.eps_le_r.trans hp.r_le_inv_million; norm_num at this ⊢; linarith only [this]
      rw [h1]; nlinarith only [h2, h3, he6]
    linarith only [hBA_le, hBl_ge, hleak, he40, h60', he6]
  have hgoal : ce.exp φ ≤ 6 * ε ^ 6 := by linarith only [hshift_le, hG_le]
  exact hgoal

/-- Verify `sd.toPortMonitorData.PairTests` at `δ = 10 ε^40` from `StarPairTests`. -/
lemma star_toPortMonitorData_pairTests [Finite T] [DecidableEq T]
    [Fintype E] [DecidableEq E]
    (sd : StarData h lL lR T) {r ε : ℝ} (hp : sd.StarParams N r ε)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp_bias : IsBias p)
    (htests : sd.StarPairTests hp.h_pos (G.termLaw f p) ε)
    (hmon_sw : MonitorTest (G.termLaw f p) sd.U (sd.AM ⟨0, hp.h_pos⟩) sd.w sd.nonMonSet
      (4 * ε ^ 60))
    (hmon_half : ∀ i : Fin (2 * h),
      MonitorTest (G.termLaw f p) (sd.halfB i) (sd.halfA i) (sd.halfZ i) sd.nonMonSet
        (4 * ε ^ 60)) :
    let hm : 0 < 2 * h := by have := hp.h_pos; omega
    sd.toPortMonitorData.PairTests hm (G.termLaw f p) (10 * ε ^ 40) := by
  intro hm
  set μ := G.termLaw f p
  set q := connProb μ sd.U (sd.halfA ⟨0, hm⟩)
  set t : Fin (2 * h) → ℝ := fun i => connProb μ (sd.halfB i) (sd.halfA i)
  have hA0 : sd.halfA ⟨0, hm⟩ = sd.AM ⟨0, hp.h_pos⟩ := by
    simp [StarData.halfA, hp.h_pos]
  have hq_cal : |q - ε ^ 10| ≤ ε ^ 40 := (htests.cal_triple ⟨0, hm⟩).2.2.2.1
  have he40_le : ε ^ 40 ≤ ε ^ 10 / 2 := by
    have h1 : ε ^ 40 = ε ^ 10 * ε ^ 30 := by rw [← pow_add]
    have h2 : ε ^ 30 ≤ ε := by simpa only [pow_one] using hp.eps_pow_le (show 1 ≤ 30 by norm_num)
    have h3 : ε ≤ 1 / 1000000 := by
      have := hp.eps_le_r.trans hp.r_le_inv_million; norm_num at this ⊢; linarith only [this]
    have h10 : 0 ≤ ε ^ 10 := pow_nonneg hp.eps_pos.le 10
    rw [h1]; nlinarith only [h2, h3, h10]
  have hq_pos : 0 < q := by
    have h1 := (abs_le.1 hq_cal).1
    have h10 : 0 < ε ^ 10 := pow_pos hp.eps_pos 10
    linarith only [h1, he40_le, h10]
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := connProb_termLaw_mem G f hp_bias _ _
  have h4e60 : 4 * ε ^ 60 ≤ 10 * ε ^ 40 := by
    have h1 : ε ^ 60 ≤ ε ^ 40 := hp.eps_pow_le (show 40 ≤ 60 by norm_num)
    have h2 : 0 ≤ ε ^ 40 := pow_nonneg hp.eps_pos.le 40
    linarith only [h1, h2]
  have hsub := testedSet_subset_nonMonSet sd
  dsimp only [PortMonitorData.PairTests, StarData.toPortMonitorData]
  have he40_nn : 0 ≤ ε ^ 40 := pow_nonneg hp.eps_pos.le 40
  refine ⟨hq_pos, ?_, ?_, ?_, ?_⟩
  · change MonitorTest μ sd.U (sd.halfA ⟨0, hm⟩) sd.w sd.toPortMonitorData.testedSet (10 * ε ^ 40)
    rw [hA0]
    exact monitorTest_mono hmon_sw hsub h4e60
  · intro i
    exact monitorTest_mono (hmon_half i) hsub h4e60
  · intro i
    obtain ⟨c1, c2, c3, c4, c5⟩ := htests.cal_triple i
    have hs := hp.isBias_halfRate i
    have hti_s := abs_le.1 c1
    have hq_e := abs_le.1 hq_cal
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2 := abs_le.1 c2
      exact abs_le.2 ⟨by linarith only [h2.1, hti_s.2, he40_nn],
        by linarith only [h2.2, hti_s.1, he40_nn]⟩
    · have h3 := abs_le.1 c3
      exact abs_le.2 ⟨by linarith only [h3.1, hti_s.2, he40_nn],
        by linarith only [h3.2, hti_s.1, he40_nn]⟩
    · have h4 := abs_le.1 c4
      exact abs_le.2 ⟨by linarith only [h4.1, hq_e.2, he40_nn],
        by linarith only [h4.2, hq_e.1, he40_nn]⟩
    · have h5 := abs_le.1 c5
      have hqt : |ε ^ 10 * sd.halfRate i - q * t i| ≤ 2 * ε ^ 40 := by
        have hEq : ε ^ 10 * sd.halfRate i - q * t i =
            (ε ^ 10 - q) * sd.halfRate i + q * (sd.halfRate i - t i) := by ring
        rw [hEq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hq_mem.1]
        have h1 : |ε ^ 10 - q| * sd.halfRate i ≤ ε ^ 40 := by
          rw [abs_sub_comm]
          exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans hq_cal
        have h2 : q * |sd.halfRate i - t i| ≤ ε ^ 40 := by
          rw [abs_sub_comm]
          exact (mul_le_of_le_one_left (abs_nonneg _) hq_mem.2).trans c1
        linarith only [h1, h2]
      have hqt' := abs_le.1 hqt
      exact abs_le.2 ⟨by linarith only [h5.1, hqt'.1, he40_nn],
        by linarith only [h5.2, hqt'.2, he40_nn]⟩
  · intro i j hij
    have halt := (abs_le.1 (htests.cal_alt i j hij)).2
    have c1i := (htests.cal_triple i).1
    have c1j := (htests.cal_triple j).1
    have hsi := hp.isBias_halfRate i
    have hsj := hp.isBias_halfRate j
    have hti := connProb_termLaw_mem G f hp_bias (sd.halfB i) (sd.halfA i)
    have h1si : 1 - sd.halfRate i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hsi.2], by linarith only [hsi.1]⟩
    have h1sj : 1 - sd.halfRate j ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hsj.2], by linarith only [hsj.1]⟩
    have h1ti : 1 - t i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith only [hti.2], by linarith only [hti.1]⟩
    have hdiff : |ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j) - q * (1 - t i) * (1 - t j)| ≤
        3 * ε ^ 40 := by
      have hEq : ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j) - q * (1 - t i) * (1 - t j) =
          (ε ^ 10 - q) * ((1 - sd.halfRate i) * (1 - sd.halfRate j)) +
          q * (t i - sd.halfRate i) * (1 - sd.halfRate j) +
          q * (1 - t i) * (t j - sd.halfRate j) := by ring
      rw [hEq]
      have ha1 : |(ε ^ 10 - q) * ((1 - sd.halfRate i) * (1 - sd.halfRate j))| ≤ ε ^ 40 := by
        rw [abs_mul, abs_sub_comm]
        have hprod : |(1 - sd.halfRate i) * (1 - sd.halfRate j)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg h1si.1 h1sj.1)]
          nlinarith only [h1si.1, h1si.2, h1sj.1, h1sj.2]
        exact (mul_le_of_le_one_right (abs_nonneg _) hprod).trans hq_cal
      have ha2 : |q * (t i - sd.halfRate i) * (1 - sd.halfRate j)| ≤ ε ^ 40 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq_mem.1, abs_of_nonneg h1sj.1]
        have h1 : q * |t i - sd.halfRate i| ≤ ε ^ 40 :=
          (mul_le_of_le_one_left (abs_nonneg _) hq_mem.2).trans c1i
        exact (mul_le_of_le_one_right (mul_nonneg hq_mem.1 (abs_nonneg _)) h1sj.2).trans h1
      have ha3 : |q * (1 - t i) * (t j - sd.halfRate j)| ≤ ε ^ 40 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq_mem.1, abs_of_nonneg h1ti.1]
        have h1 : q * (1 - t i) ≤ 1 := by nlinarith only [hq_mem.1, hq_mem.2, h1ti.1, h1ti.2]
        have h2 : q * (1 - t i) * |t j - sd.halfRate j| ≤ |t j - sd.halfRate j| :=
          mul_le_of_le_one_left (abs_nonneg _) h1
        exact h2.trans c1j
      have htri1 := abs_add_le
        ((ε ^ 10 - q) * ((1 - sd.halfRate i) * (1 - sd.halfRate j)) +
          q * (t i - sd.halfRate i) * (1 - sd.halfRate j))
        (q * (1 - t i) * (t j - sd.halfRate j))
      have htri2 := abs_add_le
        ((ε ^ 10 - q) * ((1 - sd.halfRate i) * (1 - sd.halfRate j)))
        (q * (t i - sd.halfRate i) * (1 - sd.halfRate j))
      linarith only [htri1, htri2, ha1, ha2, ha3]
    have hd := (abs_le.1 hdiff).2
    linarith only [halt, hd, he40_nn]

variable {m h lL lR N : ℕ} {T L : Type*}

/-- In any contact experiment, an inactive mark is isolated from all exterior terminals `L`. -/
lemma ce_inactive_mark_iso {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (z : ce.Env) (σ : ce.SiteIdx z → Bool) {i : Fin m} (hi : (ce.obs z σ).fst i = false)
    (l : L) : ¬(ce.obs z σ).snd (.inr i) (.inl l) := by
  have hall : ∀ s : Fin (ce.numSites z i), σ ⟨i, s⟩ = false := fun s => by
    by_contra ht
    have htr : σ ⟨i, s⟩ = true := Bool.eq_true_of_not_eq_false ht
    have h1 : (ce.obs z σ).fst i = true := by
      simp only [ContactExperiment.obs, decide_eq_true_eq]; exact ⟨s, htr⟩
    rw [h1] at hi; exact Bool.false_ne_true hi.symm
  let R : Setoid ((L ⊕ Fin m) ⊕ ce.SiteIdx z) :=
    { r := fun u v => u = .inl (.inr i) ↔ v = .inl (.inr i)
      iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
  have hle : siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ) ≤ R := by
    refine Setoid.eqvGen_le fun u v ⟨hab, hu, hv⟩ => ?_
    have hne : ∀ a b : (L ⊕ Fin m) ⊕ ce.SiteIdx z,
        (ce.fullGraph z).Adj a b → Sum.elim (fun _ => true) σ b = true →
        a ≠ .inl (.inr i) := fun a b hAdj hb ha => by
      subst ha
      obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hAdj
      · rcases b with (lb | ib) | s
        · exact hrel.elim
        · exact hrel.elim
        · dsimp only at hrel; subst hrel
          have : σ s = true := hb
          rw [hall s.2] at this; exact Bool.false_ne_true this
      · rcases b with (lb | ib) | s <;> exact hrel.elim
    exact ⟨fun ha => absurd ha (hne u v hab hv),
      fun hb => absurd hb (hne v u hab.symm hu)⟩
  intro hc
  have hEq := (hle hc).1 rfl
  cases hEq

end Percolation.SiteStars
