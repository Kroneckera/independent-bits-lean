/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.Reports

/-!
# Covariance between selected signs

See `GUIDE.md` §10. Approximate one-opponent sign probabilities by differences of cut
probabilities. The environment covariance hypothesis then controls products of signs against
distinct opponents.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Conditional one-opponent sign-selection probability in environment `z`. -/
private noncomputable def condSignProb {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (x : Port18) (R : Fin 3) (w : ZMod 3) (z : ce.Env) : ℝ :=
  ∑ W : ActiveTuple ce z, tupleProb ce z W *
    (if groupDisplay (wordGraph ce z W) R ∧ selectSign (wordGraph ce z W) x R = w
     then 1 else 0)

private lemma condSignProb_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (htp : ∀ i, 0 < t i) (x : Port18) (R : Fin 3)
    (w : ZMod 3) (z : ce.Env) : condSignProb ce x R w z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have ht : ∀ i, 0 ≤ t i := fun i => (htp i).le
  refine ⟨sum_nonneg fun W _ => mul_nonneg (tupleProb_nonneg ce ht z W)
    (by split_ifs <;> norm_num), ?_⟩
  calc condSignProb ce x R w z ≤ ∑ W, tupleProb ce z W * 1 := sum_le_sum fun W _ =>
        mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (tupleProb_nonneg ce ht z W)
    _ = 1 := by simp [sum_tupleProb ce htp z]

private lemma condOneOpp_l1_condSign_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {x : Port18} {R : Fin 3} (hRx : R ≠ x.1) (w : ZMod 3) :
    ce.envExp (fun z =>
      |condCutProb ce (oneOppCut x R (univ.erase w)) z - condSignProb ce x R w z|) ≤ 24 * a := by
  classical
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hδa : (2 : ℝ) ^ 24 * a ^ 3 ≤ a := rulerParams_delta_le_a h.params
  have hSne : ((univ : Finset (ZMod 3)).erase w).Nonempty := by
    have hcard : ((univ : Finset (ZMod 3)).erase w).card = 2 := by
      rw [card_erase_of_mem (mem_univ w), card_univ, ZMod.card]
    exact Finset.card_pos.1 (by omega)
  have hSnu : (univ : Finset (ZMod 3)).erase w ≠ univ := fun he => by
    have := mem_erase.1 (he.symm ▸ mem_univ w); exact this.1 rfl
  have hpt : ∀ z, |condCutProb ce (oneOppCut x R (univ.erase w)) z - condSignProb ce x R w z| ≤
      ∑ W : ActiveTuple ce z, tupleProb ce z W *
        ((if GoodGraph (wordGraph ce z W) then (0 : ℝ) else 1) +
         (if groupDisplay (wordGraph ce z W) R ∧ ¬uniqueReport (wordGraph ce z W) x R
          then 1 else 0)) := fun z => by
    have hdiff : condCutProb ce (oneOppCut x R (univ.erase w)) z - condSignProb ce x R w z =
        ∑ W : ActiveTuple ce z, tupleProb ce z W *
          ((if (oneOppCut x R (univ.erase w)).holds
              (ce.viewObs z (oneOppCut x R (univ.erase w)).viewFin W) then (1 : ℝ) else 0) -
           (if groupDisplay (wordGraph ce z W) R ∧ selectSign (wordGraph ce z W) x R = w
            then 1 else 0)) := by
      simp only [condSignProb, condCutProb, ContactExperiment.condPatternExp, tupleProb,
        ← sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun W _ => ?_)
    rw [abs_mul, abs_of_nonneg (tupleProb_nonneg ce ht z W)]
    refine mul_le_mul_of_nonneg_left ?_ (tupleProb_nonneg ce ht z W)
    rw [holds_viewObs_iff_cutHoldsGraph ce z W _ (oneOppCut_red_subset x R _) sdiff_subset]
    by_cases hG : GoodGraph (wordGraph ce z W)
    · rw [goodGraph_oneOppCut_iff hG hRx hSne hSnu, ite_eq_left hG, zero_add]
      by_cases hD : groupDisplay (wordGraph ce z W) R
      · by_cases hu : uniqueReport (wordGraph ce z W) x R
        · have hiff : ¬hasReport (wordGraph ce z W) x R (univ.erase w) ↔
              selectSign (wordGraph ce z W) x R = w := by
            rw [hasReport_iff_selectSign_mem hu, mem_erase]; simp
          rw [ite_eq_right (not_and_of_not_right _ (not_not.2 hu))]
          by_cases hs : selectSign (wordGraph ce z W) x R = w
          · rw [ite_eq_left ⟨hD, hiff.2 hs⟩, ite_eq_left ⟨hD, hs⟩, sub_self, abs_zero]
          · rw [ite_eq_right (fun hc => hs (hiff.1 hc.2)),
              ite_eq_right (fun hc => hs hc.2), sub_self, abs_zero]
        · have hR1 : (if groupDisplay (wordGraph ce z W) R ∧
              ¬uniqueReport (wordGraph ce z W) x R then (1 : ℝ) else 0) = 1 :=
            ite_eq_left ⟨hD, hu⟩
          rw [hR1]; split_ifs <;> norm_num
      · rw [ite_eq_right (fun hc => hD hc.1), ite_eq_right (fun hc => hD hc.1),
          ite_eq_right (fun hc => hD hc.1), sub_self, abs_zero]
    · rw [ite_eq_right hG]
      have hnn : (0 : ℝ) ≤ if groupDisplay (wordGraph ce z W) R ∧
          ¬uniqueReport (wordGraph ce z W) x R then 1 else 0 := by split_ifs <;> norm_num
      have hab : |(if cutHoldsGraph (wordGraph ce z W) (oneOppCut x R (univ.erase w))
          then (1 : ℝ) else 0) -
        (if groupDisplay (wordGraph ce z W) R ∧ selectSign (wordGraph ce z W) x R = w
          then 1 else 0)| ≤ 1 := by split_ifs <;> norm_num
      linarith only [hnn, hab]
  have hcomb := ce.envExp_mono hpt
  change ce.envExp _ ≤ rulerExp ce _ at hcomb
  rw [rulerExp_add] at hcomb
  have h1 := (ruler_graph_forcing h).1
  have h2 := not_uniqueReport_mass_le h hRx
  linarith only [hcomb, h1, h2, hδa]

open scoped Classical in
private lemma condSignProb_eq_avg_signProbAt {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (htp : ∀ i, 0 < t i) {x : Port18} {R : Fin 3} (hRx : R ≠ x.1)
    (w : ZMod 3) (z : ce.Env) :
    condSignProb ce x R w z = ∑ W : ActiveTuple ce z, tupleProb ce z W *
      (if groupDisplay (wordGraph ce z W) R then signProbAt ce z W x R w else 0) := by
  unfold condSignProb
  rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
  refine sum_congr rfl fun W _ => congrArg _ ?_
  have hdisp_upd : ∀ w0, groupDisplay (wordGraph ce z (Function.update W (port18Equiv x) w0)) R ↔
      groupDisplay (wordGraph ce z W) R := fun w0 =>
    groupDisplay_iff_of_eq ce z fun p hp => by
      have hpx : port18Equiv p ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hRx ((mem_groupPorts.1 hp).symm.trans (congrArg Prod.fst he))
      simp [Function.update, hpx]
  by_cases hD : groupDisplay (wordGraph ce z W) R
  · rw [ite_eq_left hD]; unfold signProbAt
    refine sum_congr rfl fun w0 _ => congrArg _ ?_
    simp [hdisp_upd w0, hD]
  · rw [ite_eq_right hD]
    exact sum_eq_zero fun w0 _ => by simp [hdisp_upd w0, hD]

private lemma condSignProb_mean_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {x : Port18} {R : Fin 3} (hRx : R ≠ x.1) (w : ZMod 3) :
    |ce.envExp (condSignProb ce x R w) - s ^ 5 * pairWeightZ s w| ≤ 25 * a := by
  classical
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  set δ : ℝ := (2 : ℝ) ^ 24 * a ^ 3
  have hδ0 : 0 ≤ δ := by positivity [h.params.a_pos]
  have h3δa : 3 * δ ≤ a := by
    have h1 := rulerParams_delta_le_div h.params (k := 2)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h1; linarith only [h1, hδ0]
  have hSne : ({w} : Finset (ZMod 3)).Nonempty := singleton_nonempty w
  have hSnu : ({w} : Finset (ZMod 3)) ≠ univ := fun he => by
    have hc := congrArg Finset.card he; simp [ZMod.card] at hc
  have h1 := displayCut_approx h R
  have h2 := (ruler_graph_forcing h).2.2.2.1 x R hRx {w} hSne hSnu
  have h3 := h.cuts.oneOpp x R hRx {w} hSne hSnu
  have hrep_sub : rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
        hasReport (wordGraph ce z W) x R {w} then 1 else 0) =
      rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) -
      rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
        ¬hasReport (wordGraph ce z W) x R {w} then 1 else 0) := by
    rw [← rulerExp_sub]; congr 1; funext z W
    by_cases hD : groupDisplay (wordGraph ce z W) R <;>
      by_cases hR' : hasReport (wordGraph ce z W) x R {w} <;> simp [hD, hR']
  have hrep_mean : |rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
        hasReport (wordGraph ce z W) x R {w} then 1 else 0) - s ^ 5 * pairWeightZ s w| ≤
      a + 2 * δ := by
    rw [hrep_sub]; simp only [sum_singleton] at h3
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2; have hab3 := abs_le.1 h3
    exact abs_le.2 ⟨by linarith only [hab1.1, hab1.2, hab2.1, hab2.2, hab3.1, hab3.2],
      by linarith only [hab1.1, hab1.2, hab2.1, hab2.2, hab3.1, hab3.2]⟩
  have hdiff_g : |ce.envExp (condSignProb ce x R w) - rulerExp ce (fun z W =>
      if groupDisplay (wordGraph ce z W) R ∧ hasReport (wordGraph ce z W) x R {w}
      then 1 else 0)| ≤ 23 * a := by
    change |rulerExp ce _ - rulerExp ce _| ≤ 23 * a
    rw [← rulerExp_sub]
    refine (abs_rulerExp_le ce ht _).trans ?_
    refine (rulerExp_mono ce ht fun z W => ?_).trans (not_uniqueReport_mass_le h hRx)
    by_cases hD : groupDisplay (wordGraph ce z W) R
    · by_cases hu : uniqueReport (wordGraph ce z W) x R
      · have hiff : hasReport (wordGraph ce z W) x R {w} ↔
            selectSign (wordGraph ce z W) x R = w := by
          rw [hasReport_iff_selectSign_mem hu, mem_singleton]
        rw [ite_eq_right (not_and_of_not_right _ (not_not.2 hu))]
        by_cases hs : selectSign (wordGraph ce z W) x R = w
        · rw [ite_eq_left ⟨hD, hs⟩, ite_eq_left ⟨hD, hiff.2 hs⟩, sub_self, abs_zero]
        · rw [ite_eq_right (fun hc => hs hc.2), ite_eq_right (fun hc => hs (hiff.1 hc.2)),
            sub_self, abs_zero]
      · have hR1 : (if groupDisplay (wordGraph ce z W) R ∧ ¬uniqueReport (wordGraph ce z W) x R
            then (1 : ℝ) else 0) = 1 := ite_eq_left ⟨hD, hu⟩
        rw [hR1]; split_ifs <;> norm_num
    · rw [ite_eq_right (fun hc => hD hc.1), ite_eq_right (fun hc => hD hc.1),
        ite_eq_right (fun hc => hD hc.1), sub_self, abs_zero]
  have hab1 := abs_le.1 hdiff_g; have hab2 := abs_le.1 hrep_mean
  exact abs_le.2 ⟨by linarith only [hab1.1, hab2.1, h3δa, hδ0],
    by linarith only [hab1.2, hab2.2, h3δa, hδ0]⟩

private lemma condSignProb_envCov_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (u v : ZMod 3) :
    |ce.envCov (condSignProb ce x (opponents x.1).1 u)
      (condSignProb ce x (opponents x.1).2 v)| ≤ 972 * a := by
  classical
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  set δ : ℝ := (2 : ℝ) ^ 24 * a ^ 3
  have hδ0 : 0 ≤ δ := by positivity [h.params.a_pos]
  have h3δa : 3 * δ ≤ a := by
    have h1 := rulerParams_delta_le_div h.params (k := 2)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h1; linarith only [h1, hδ0]
  let fR (R : Fin 3) (w : ZMod 3) (z : ce.Env) : ℝ :=
    condCutProb ce (oneOppCut x R (univ.erase w)) z
  let dR (R : Fin 3) (z : ce.Env) : ℝ :=
    ∑ W : ActiveTuple ce z, tupleProb ce z W *
      (if groupDisplay (wordGraph ce z W) R then 1 else 0)
  let FR (R : Fin 3) (z : ce.Env) : ℝ := fR R 0 z + fR R 1 z + fR R 2 z
  have hsum_g : ∀ R z, condSignProb ce x R 0 z + condSignProb ce x R 1 z +
      condSignProb ce x R 2 z = dR R z := fun R z => by
    simp only [condSignProb, dR, ← sum_add_distrib, ← mul_add]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    by_cases hD : groupDisplay (wordGraph ce z W) R
    · rcases zmod3_cases (selectSign (wordGraph ce z W) x R) with h0 | h0 | h0 <;>
        rw [h0] <;> simp [hD, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
          show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
          show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide]
    · simp [hD]
  have hFd : ∀ R, R ≠ x.1 → ce.envExp (fun z => |FR R z - dR R z|) ≤ 72 * a := fun R hRx => by
    have hpt : ∀ z, |FR R z - dR R z| ≤
        |fR R 0 z - condSignProb ce x R 0 z| + |fR R 1 z - condSignProb ce x R 1 z| +
        |fR R 2 z - condSignProb ce x R 2 z| := fun z => by
      rw [← hsum_g R z]
      have hsp : FR R z - (condSignProb ce x R 0 z + condSignProb ce x R 1 z +
            condSignProb ce x R 2 z) =
          (fR R 0 z - condSignProb ce x R 0 z) + (fR R 1 z - condSignProb ce x R 1 z) +
          (fR R 2 z - condSignProb ce x R 2 z) := by dsimp [FR]; ring
      rw [hsp]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    calc ce.envExp (fun z => |FR R z - dR R z|)
        ≤ ce.envExp (fun z => |fR R 0 z - condSignProb ce x R 0 z| +
            |fR R 1 z - condSignProb ce x R 1 z| + |fR R 2 z - condSignProb ce x R 2 z|) :=
          ce.envExp_mono hpt
      _ = ce.envExp (fun z => |fR R 0 z - condSignProb ce x R 0 z|) +
          ce.envExp (fun z => |fR R 1 z - condSignProb ce x R 1 z|) +
          ce.envExp (fun z => |fR R 2 z - condSignProb ce x R 2 z|) := by
          rw [ce.envExp_add, ce.envExp_add]
      _ ≤ 24 * a + 24 * a + 24 * a :=
          add_le_add (add_le_add (condOneOpp_l1_condSign_le h hRx 0)
            (condOneOpp_l1_condSign_le h hRx 1)) (condOneOpp_l1_condSign_le h hRx 2)
      _ = 72 * a := by ring
  have hd_Icc : ∀ R z, dR R z ∈ Set.Icc (0 : ℝ) 1 := fun R z => by
    refine ⟨sum_nonneg fun W _ => mul_nonneg (tupleProb_nonneg ce ht z W)
      (by split_ifs <;> norm_num), ?_⟩
    calc dR R z ≤ ∑ W, tupleProb ce z W * 1 := sum_le_sum fun W _ =>
          mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (tupleProb_nonneg ce ht z W)
      _ = 1 := by simp [sum_tupleProb ce htp z]
  have hFR_le3 : ∀ R z, |FR R z| ≤ 3 := fun R z => by
    have h0 := condCutProb_mem_Icc ce htp (oneOppCut x R (univ.erase 0)) z
    have h1 := condCutProb_mem_Icc ce htp (oneOppCut x R (univ.erase 1)) z
    have h2 := condCutProb_mem_Icc ce htp (oneOppCut x R (univ.erase 2)) z
    rw [abs_of_nonneg (by dsimp [FR, fR]; linarith only [h0.1, h1.1, h2.1])]
    dsimp [FR, fR]; linarith only [h0.2, h1.2, h2.2]
  have hdPQ : ∀ z, dR P z * dR Q z =
      ∑ W : ActiveTuple ce z, tupleProb ce z W *
        (if twoDisplay (wordGraph ce z W) P Q then 1 else 0) := fun z => by
    have hdisj : Disjoint (groupPorts P |>.map port18Equiv.toEmbedding)
        (groupPorts Q |>.map port18Equiv.toEmbedding) := by
      refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      simp only [mem_map, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨p, hp, rfl⟩ := h1; obtain ⟨q, hq, heq⟩ := h2
      exact hPQ.ne ((mem_groupPorts.1 hp).symm.trans
        (by rw [← port18Equiv.injective heq]; exact mem_groupPorts.1 hq))
    have hfac := sum_tupleProb_mul_eq_of_disjoint ce htp z hdisj
      (F := fun W => if groupDisplay (wordGraph ce z W) P then (1 : ℝ) else 0)
      (G := fun W => if groupDisplay (wordGraph ce z W) Q then (1 : ℝ) else 0)
      (fun W W' heq => if_congr (groupDisplay_iff_of_eq ce z fun p hp =>
        heq _ (mem_map.2 ⟨p, hp, rfl⟩)) rfl rfl)
      (fun W W' heq => if_congr (groupDisplay_iff_of_eq ce z fun q hq =>
        heq _ (mem_map.2 ⟨q, hq, rfl⟩)) rfl rfl)
    rw [← hfac]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    unfold twoDisplay
    by_cases h1 : groupDisplay (wordGraph ce z W) P <;>
      by_cases h2 : groupDisplay (wordGraph ce z W) Q <;> simp [h1, h2]
  have hcov_d : |ce.envCov (dR P) (dR Q)| ≤ 4 * a := by
    have hE2 : |ce.envExp (fun z => dR P z * dR Q z) - s ^ 10| ≤ a + δ := by
      have heq2 : ce.envExp (fun z => dR P z * dR Q z) =
          rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then 1 else 0) := by
        simp_rw [hdPQ]; rfl
      rw [heq2]
      have hab1 := abs_le.1 (twoGroupDisplayCut_approx h hPQ)
      have hab2 := abs_le.1 (h.cuts.twoDisplay P Q hPQ)
      exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1], by linarith only [hab1.1, hab2.2]⟩
    have hEP : |ce.envExp (dR P) - s ^ 5| ≤ a + δ := by
      change |rulerExp ce _ - s ^ 5| ≤ a + δ
      have hab1 := abs_le.1 (displayCut_approx h P); have hab2 := abs_le.1 (h.cuts.display P)
      exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1], by linarith only [hab1.1, hab2.2]⟩
    have hEQ : |ce.envExp (dR Q) - s ^ 5| ≤ a + δ := by
      change |rulerExp ce _ - s ^ 5| ≤ a + δ
      have hab1 := abs_le.1 (displayCut_approx h Q); have hab2 := abs_le.1 (h.cuts.display Q)
      exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1], by linarith only [hab1.1, hab2.2]⟩
    have hs5 : s ^ 5 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg h.params.s_pos.le 5, pow_le_one₀ h.params.s_pos.le h.params.s_le_one⟩
    have hEQ1 : |ce.envExp (dR Q)| ≤ 1 := by
      rw [abs_of_nonneg (ce.envExp_nonneg fun z => (hd_Icc Q z).1)]
      exact (ce.envExp_mono fun z => (hd_Icc Q z).2).trans_eq (ce.envExp_const 1)
    have hprod : |ce.envExp (dR P) * ce.envExp (dR Q) - s ^ 10| ≤ 2 * (a + δ) := by
      have hsp : ce.envExp (dR P) * ce.envExp (dR Q) - s ^ 10 =
          (ce.envExp (dR P) - s ^ 5) * ce.envExp (dR Q) + s ^ 5 * (ce.envExp (dR Q) - s ^ 5) := by
        ring
      rw [hsp]
      have ht1 : |(ce.envExp (dR P) - s ^ 5) * ce.envExp (dR Q)| ≤ a + δ := by
        rw [abs_mul]
        calc |ce.envExp (dR P) - s ^ 5| * |ce.envExp (dR Q)|
            ≤ (a + δ) * 1 := mul_le_mul hEP hEQ1 (abs_nonneg _)
              (by linarith only [h.params.a_pos, hδ0])
          _ = a + δ := mul_one _
      have ht2 : |s ^ 5 * (ce.envExp (dR Q) - s ^ 5)| ≤ a + δ := by
        rw [abs_mul, abs_of_nonneg hs5.1]
        calc s ^ 5 * |ce.envExp (dR Q) - s ^ 5|
            ≤ 1 * (a + δ) := mul_le_mul hs5.2 hEQ (abs_nonneg _) zero_le_one
          _ = a + δ := one_mul _
      exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
    unfold ContactExperiment.envCov
    have hsp : ce.envExp (fun z => dR P z * dR Q z) - ce.envExp (dR P) * ce.envExp (dR Q) =
        (ce.envExp (fun z => dR P z * dR Q z) - s ^ 10) -
          (ce.envExp (dR P) * ce.envExp (dR Q) - s ^ 10) := by ring
    rw [hsp]
    exact (abs_sub _ _).trans (by linarith only [hE2, hprod, h3δa])
  have hcov_F : ce.envCov (FR P) (FR Q) ≤ 868 * a := by
    have hst := envCov_abs_sub_le ce (A₁ := FR P) (A₂ := dR P) (B₁ := FR Q) (B₂ := dR Q)
      (MA := 1) (MB := 3) (by norm_num) (by norm_num)
      (fun z => by rw [abs_of_nonneg (hd_Icc P z).1]; exact (hd_Icc P z).2)
      (hFR_le3 Q)
    have h1 := hFd P hxP.symm; have h2 := hFd Q hxQ.symm
    have hab := (abs_le.1 hst).2; have habd := (abs_le.1 hcov_d).2
    linarith only [hab, habd, h1, h2, h.params.a_pos]
  have hcov_expand : ce.envCov (FR P) (FR Q) =
      ∑ i : ZMod 3, ∑ j : ZMod 3, ce.envCov (fR P i) (fR Q j) := by
    have hsum3 : ∀ f : ZMod 3 → ℝ, ∑ k : ZMod 3, f k = f 0 + f 1 + f 2 := fun f => by
      have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
    simp_rw [hsum3]
    simp only [ContactExperiment.envCov, FR]
    have h1 : (fun z => (fR P 0 z + fR P 1 z + fR P 2 z) * (fR Q 0 z + fR Q 1 z + fR Q 2 z)) =
        fun z => ((fR P 0 z * fR Q 0 z + fR P 0 z * fR Q 1 z + fR P 0 z * fR Q 2 z) +
          (fR P 1 z * fR Q 0 z + fR P 1 z * fR Q 1 z + fR P 1 z * fR Q 2 z)) +
          (fR P 2 z * fR Q 0 z + fR P 2 z * fR Q 1 z + fR P 2 z * fR Q 2 z) := by
      funext z; ring
    rw [h1]; simp only [ce.envExp_add]; ring
  have hcov_fuv : |ce.envCov (fR P u) (fR Q v)| ≤ 876 * a := by
    have hge : ∀ i j : ZMod 3, -a ≤ ce.envCov (fR P i) (fR Q j) := fun i j => h.envCov_ge _ _
    have hsum_le : ∑ p : ZMod 3 × ZMod 3, ce.envCov (fR P p.1) (fR Q p.2) ≤ 868 * a := by
      rw [Fintype.sum_prod_type, ← hcov_expand]; exact hcov_F
    rw [← add_sum_erase _ _ (mem_univ (u, v))] at hsum_le
    have herase : -(8 * a) ≤ ∑ p ∈ (univ : Finset (ZMod 3 × ZMod 3)).erase (u, v),
        ce.envCov (fR P p.1) (fR Q p.2) := by
      have hcard : ((univ : Finset (ZMod 3 × ZMod 3)).erase (u, v)).card = 8 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, ZMod.card]
      calc -(8 * a) = ∑ _ ∈ (univ : Finset (ZMod 3 × ZMod 3)).erase (u, v), (-a) := by
            simp [hcard]
        _ ≤ _ := sum_le_sum fun p _ => hge p.1 p.2
    exact abs_le.2 ⟨by linarith only [hge u v, h.params.a_pos], by linarith only [hsum_le, herase]⟩
  have hst := envCov_abs_sub_le ce (A₁ := condSignProb ce x P u) (A₂ := fR P u)
    (B₁ := condSignProb ce x Q v) (B₂ := fR Q v) (MA := 1) (MB := 1) zero_le_one zero_le_one
    (fun z => by
      have hm := condCutProb_mem_Icc ce htp (oneOppCut x P (univ.erase u)) z
      rw [abs_of_nonneg hm.1]; exact hm.2)
    (fun z => by
      have hm := condSignProb_mem_Icc ce htp x Q v z
      rw [abs_of_nonneg hm.1]; exact hm.2)
  have h1 : ce.envExp (fun z => |condSignProb ce x P u z - fR P u z|) ≤ 24 * a := by
    simp_rw [abs_sub_comm]; exact condOneOpp_l1_condSign_le h hxP.symm u
  have h2 : ce.envExp (fun z => |condSignProb ce x Q v z - fR Q v z|) ≤ 24 * a := by
    simp_rw [abs_sub_comm]; exact condOneOpp_l1_condSign_le h hxQ.symm v
  have hab1 := abs_le.1 hst; have hab2 := abs_le.1 hcov_fuv
  exact abs_le.2 ⟨by linarith only [hab1.1, hab2.1, h1, h2],
    by linarith only [hab1.2, hab2.2, h1, h2]⟩

open scoped Classical in
/-- Cross-opponent product expectation approximation. -/
lemma signProb_prod_exp_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (u v : ZMod 3) :
    |rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 then
          signProbAt ce z W x (opponents x.1).1 u * signProbAt ce z W x (opponents x.1).2 v
        else 0) - s ^ 10 * (pairWeightZ s u * pairWeightZ s v)| ≤ 1022 * a := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  obtain ⟨hPQ, hxP, hxQ⟩ := opponents_spec x.1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have hg_prod : ∀ z, condSignProb ce x P u z * condSignProb ce x Q v z =
      ∑ W : ActiveTuple ce z, tupleProb ce z W *
        (if twoDisplay (wordGraph ce z W) P Q then
          signProbAt ce z W x P u * signProbAt ce z W x Q v else 0) := fun z => by
    rw [condSignProb_eq_avg_signProbAt ce htp hxP.symm u z,
      condSignProb_eq_avg_signProbAt ce htp hxQ.symm v z]
    have hdisj : Disjoint (groupPorts P |>.map port18Equiv.toEmbedding)
        (groupPorts Q |>.map port18Equiv.toEmbedding) := by
      refine Finset.disjoint_left.2 fun i h1 h2 => ?_
      simp only [mem_map, Equiv.coe_toEmbedding] at h1 h2
      obtain ⟨p, hp, rfl⟩ := h1; obtain ⟨q, hq, heq⟩ := h2
      exact hPQ.ne ((mem_groupPorts.1 hp).symm.trans
        (by rw [← port18Equiv.injective heq]; exact mem_groupPorts.1 hq))
    have hfac := sum_tupleProb_mul_eq_of_disjoint ce htp z hdisj
      (F := fun W => if groupDisplay (wordGraph ce z W) P then signProbAt ce z W x P u else 0)
      (G := fun W => if groupDisplay (wordGraph ce z W) Q then signProbAt ce z W x Q v else 0)
      (fun W W' heq => by
        have hP : ∀ p ∈ groupPorts P, W (port18Equiv p) = W' (port18Equiv p) :=
          fun p hp => heq _ (mem_map.2 ⟨p, hp, rfl⟩)
        rw [groupDisplay_iff_of_eq ce z hP, signProbAt_eq_of_eq ce z hxP.symm u hP])
      (fun W W' heq => by
        have hQ : ∀ q ∈ groupPorts Q, W (port18Equiv q) = W' (port18Equiv q) :=
          fun q hq => heq _ (mem_map.2 ⟨q, hq, rfl⟩)
        rw [groupDisplay_iff_of_eq ce z hQ, signProbAt_eq_of_eq ce z hxQ.symm v hQ])
    rw [← hfac]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    unfold twoDisplay
    by_cases h1 : groupDisplay (wordGraph ce z W) P <;>
      by_cases h2 : groupDisplay (wordGraph ce z W) Q <;> simp [h1, h2]
  have hpi_Icc : ∀ w : ZMod 3, pairWeightZ s w ∈ Set.Icc (0 : ℝ) 1 := fun w => by
    unfold pairWeightZ
    split_ifs <;> exact ⟨by linarith only [h.params.s_pos, h.params.s_le_one],
      by linarith only [h.params.s_pos, h.params.s_le_one]⟩
  have hsp_Icc : s ^ 5 * pairWeightZ s u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (pow_nonneg h.params.s_pos.le 5) (hpi_Icc u).1,
     calc s ^ 5 * pairWeightZ s u ≤ 1 * 1 :=
           mul_le_mul (pow_le_one₀ h.params.s_pos.le h.params.s_le_one) (hpi_Icc u).2 (hpi_Icc u).1
             zero_le_one
       _ = 1 := one_mul 1⟩
  have hgQ_Icc : |ce.envExp (condSignProb ce x Q v)| ≤ 1 := by
    rw [abs_of_nonneg (ce.envExp_nonneg fun z => (condSignProb_mem_Icc ce htp x Q v z).1)]
    exact (ce.envExp_mono fun z => (condSignProb_mem_Icc ce htp x Q v z).2).trans_eq
      (ce.envExp_const 1)
  have hmean_prod : |ce.envExp (condSignProb ce x P u) * ce.envExp (condSignProb ce x Q v) -
      s ^ 10 * (pairWeightZ s u * pairWeightZ s v)| ≤ 50 * a := by
    have hsp : ce.envExp (condSignProb ce x P u) * ce.envExp (condSignProb ce x Q v) -
        s ^ 10 * (pairWeightZ s u * pairWeightZ s v) =
        (ce.envExp (condSignProb ce x P u) - s ^ 5 * pairWeightZ s u) *
          ce.envExp (condSignProb ce x Q v) +
        (s ^ 5 * pairWeightZ s u) *
          (ce.envExp (condSignProb ce x Q v) - s ^ 5 * pairWeightZ s v) := by ring
    rw [hsp]
    have ht1 : |(ce.envExp (condSignProb ce x P u) - s ^ 5 * pairWeightZ s u) *
        ce.envExp (condSignProb ce x Q v)| ≤ 25 * a := by
      rw [abs_mul]
      calc _ ≤ (25 * a) * 1 := mul_le_mul (condSignProb_mean_approx h hxP.symm u) hgQ_Icc
            (abs_nonneg _) (by linarith only [h.params.a_pos])
        _ = 25 * a := mul_one _
    have ht2 : |(s ^ 5 * pairWeightZ s u) *
        (ce.envExp (condSignProb ce x Q v) - s ^ 5 * pairWeightZ s v)| ≤ 25 * a := by
      rw [abs_mul, abs_of_nonneg hsp_Icc.1]
      calc _ ≤ 1 * (25 * a) := mul_le_mul hsp_Icc.2 (condSignProb_mean_approx h hxQ.symm v)
            (abs_nonneg _) zero_le_one
        _ = 25 * a := one_mul _
    exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
  have hmain : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) P Q then
        signProbAt ce z W x P u * signProbAt ce z W x Q v else 0) =
      ce.envCov (condSignProb ce x P u) (condSignProb ce x Q v) +
        ce.envExp (condSignProb ce x P u) * ce.envExp (condSignProb ce x Q v) := by
    unfold ContactExperiment.envCov rulerExp
    simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
    simp_rw [← hg_prod]; ring
  rw [hmain]
  have hab1 := abs_le.1 (condSignProb_envCov_le h x u v)
  have hab2 := abs_le.1 hmean_prod
  exact abs_le.2 ⟨by linarith only [hab1.1, hab2.1], by linarith only [hab1.2, hab2.2]⟩

end Percolation.SiteRuler
