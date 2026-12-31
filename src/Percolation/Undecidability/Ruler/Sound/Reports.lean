/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.Forcing

/-!
# Selecting comparison reports

See `GUIDE.md` §10. On a display, multiple or missing reports are rare. The selected sign is
insensitive to unrelated words, and its distribution gives conditional report probabilities.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Display cut approximation from `GoodGraph`. -/
lemma displayCut_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (P : Fin 3) :
    |cutProb ce (displayCut P) -
      rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) P then 1 else 0)| ≤
      (2 : ℝ) ^ 24 * a ^ 3 :=
  cut_approx_of_goodGraph h (displayCut P)
    (fun _ hx => mem_groupPorts.2 (mem_chunkPorts.1 hx).1)
    (fun _ hx => mem_groupPorts.2 (mem_chunkPorts.1 hx).1)
    (fun G => groupDisplay G P) fun _ hG => goodLocal_displayCut_iff ⟨hG.1, hG.2.1⟩ P

open scoped Classical in
/-- Two-group display cut approximation from `GoodGraph`. -/
lemma twoGroupDisplayCut_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {P Q : Fin 3} (hPQ : P < Q) :
    |cutProb ce (twoGroupDisplayCut P Q) -
      rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then 1 else 0)| ≤
      (2 : ℝ) ^ 24 * a ^ 3 :=
  cut_approx_of_goodGraph h (twoGroupDisplayCut P Q)
    (board_subset_union P Q false) (board_subset_union P Q true)
    (fun G => twoDisplay G P Q) fun _ hG => goodLocal_twoGroupDisplayCut_iff ⟨hG.1, hG.2.1⟩ hPQ

/-- Center port `x` has a unique facing report against opponent group `R`. -/
def uniqueReport (G : SimpleGraph Port18) (x : Port18) (R : Fin 3) : Prop :=
  ∃! u : ZMod 3, G.Adj x (matePort x R u)

private lemma selectSign_spec {G : SimpleGraph Port18} {x : Port18} {R : Fin 3}
    (hu : uniqueReport G x R) :
    ∀ u : ZMod 3, G.Adj x (matePort x R u) ↔ u = selectSign G x R := by
  classical
  have hdef : selectSign G x R = hu.choose := dite_eq_left hu
  rw [hdef]
  intro u
  exact ⟨fun h => hu.choose_spec.2 u h, fun h => h ▸ hu.choose_spec.1⟩

/-- With a unique report the selected sign determines all report events. -/
lemma hasReport_iff_selectSign_mem {G : SimpleGraph Port18} {x : Port18} {R : Fin 3}
    (hu : uniqueReport G x R) (S : Finset (ZMod 3)) :
    hasReport G x R S ↔ selectSign G x R ∈ S := by
  unfold hasReport
  constructor
  · rintro ⟨u, huS, hadj⟩
    rwa [← (selectSign_spec hu u).1 hadj]
  · intro hmem
    exact ⟨selectSign G x R, hmem, (selectSign_spec hu _).2 rfl⟩

open scoped Classical in
/-- Conditional probability that `selectSign` equals `u` against opponent `R`, averaging over port
`x` only. -/
noncomputable def signProbAt {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) (u : ZMod 3) : ℝ :=
  ∑ w : Finset (Fin (ce.numSites z (port18Equiv x))),
    ce.activeWordProb z (port18Equiv x) w *
      (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R = u then 1 else 0)

/-- A conditional sign probability lies in the unit interval. -/
lemma signProbAt_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) (u : ZMod 3) : signProbAt ce z W x R u ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨sum_nonneg fun w _ => mul_nonneg (ce.activeWordProb_nonneg z _ (ht _).le w)
    (by split_ifs <;> norm_num), ?_⟩
  calc signProbAt ce z W x R u
      ≤ ∑ w, ce.activeWordProb z (port18Equiv x) w * 1 :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
          (ce.activeWordProb_nonneg z _ (ht _).le w)
    _ = 1 := by simp [ce.sum_activeWordProb z _ (ht _)]

/-- Conditional probabilities of the three selected signs sum to one. -/
lemma sum_signProbAt {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) :
    signProbAt ce z W x R 0 + signProbAt ce z W x R 1 + signProbAt ce z W x R 2 = 1 := by
  classical
  unfold signProbAt
  rw [← sum_add_distrib, ← sum_add_distrib]
  have h1 : ∀ w,
      ce.activeWordProb z (port18Equiv x) w *
        (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R = 0
         then (1 : ℝ) else 0) +
      ce.activeWordProb z (port18Equiv x) w *
        (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R = 1
         then (1 : ℝ) else 0) +
      ce.activeWordProb z (port18Equiv x) w *
        (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R = 2
         then (1 : ℝ) else 0) = ce.activeWordProb z (port18Equiv x) w := fun w => by
    rcases zmod3_cases (selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R) with
      h0 | h0 | h0 <;>
      rw [h0] <;> simp [show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, show (2 : ZMod 3) ≠ 1 by decide]
  simp_rw [h1]
  exact ce.sum_activeWordProb z (port18Equiv x) (ht _)

/-- The words of the group determine whether it displays. -/
lemma groupDisplay_iff_of_eq {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) {W W' : ActiveTuple ce z} {P : Fin 3}
    (heq : ∀ p ∈ groupPorts P, W (port18Equiv p) = W' (port18Equiv p)) :
    groupDisplay (wordGraph ce z W) P ↔ groupDisplay (wordGraph ce z W') P := by
  unfold groupDisplay
  refine forall₂_congr fun u hu => forall₂_congr fun v hv => not_congr ?_
  exact wordGraph_adj_eq_of_eq ce z (heq u hu) (heq v hv)

/-- The words of the two groups determine their matching. -/
lemma hasShiftMatching_iff_of_eq {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) {W W' : ActiveTuple ce z} {P Q : Fin 3}
    {r : ZMod 3}
    (heqP : ∀ p ∈ groupPorts P, W (port18Equiv p) = W' (port18Equiv p))
    (heqQ : ∀ q ∈ groupPorts Q, W (port18Equiv q) = W' (port18Equiv q)) :
    hasShiftMatching (wordGraph ce z W) P Q r ↔ hasShiftMatching (wordGraph ce z W') P Q r := by
  unfold hasShiftMatching
  refine forall₂_congr fun u hu => forall₂_congr fun v hv => ?_
  rw [wordGraph_adj_eq_of_eq ce z (heqP u hu) (heqQ v hv)]

/-- Opponent matching is unchanged by changes outside the opponent groups. -/
lemma oppMatchEvent_iff_of_eq {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) {W W' : ActiveTuple ce z} {X : Fin 3}
    (heq : ∀ p : Port18, p.1 ≠ X → W (port18Equiv p) = W' (port18Equiv p)) :
    oppMatchEvent (wordGraph ce z W) X ↔ oppMatchEvent (wordGraph ce z W') X := by
  obtain ⟨_, hX1, hX2⟩ := opponents_spec X
  have h1 : ∀ p ∈ groupPorts (opponents X).1, W (port18Equiv p) = W' (port18Equiv p) :=
    fun p hp => heq p (by rw [mem_groupPorts.1 hp]; exact hX1.symm)
  have h2 : ∀ p ∈ groupPorts (opponents X).2, W (port18Equiv p) = W' (port18Equiv p) :=
    fun p hp => heq p (by rw [mem_groupPorts.1 hp]; exact hX2.symm)
  unfold oppMatchEvent twoDisplay
  rw [groupDisplay_iff_of_eq ce z h1, groupDisplay_iff_of_eq ce z h2,
    hasShiftMatching_iff_of_eq ce z h1 h2]

/-- Only the centre word and the opponent words affect sign selection. -/
lemma selectSign_eq_of_eq {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) {W W' : ActiveTuple ce z}
    {x : Port18} {R : Fin 3}
    (hx : W (port18Equiv x) = W' (port18Equiv x))
    (hR : ∀ p ∈ groupPorts R, W (port18Equiv p) = W' (port18Equiv p)) :
    selectSign (wordGraph ce z W) x R = selectSign (wordGraph ce z W') x R := by
  classical
  have hadj : ∀ u : ZMod 3,
      (wordGraph ce z W).Adj x (matePort x R u) ↔
      (wordGraph ce z W').Adj x (matePort x R u) := fun u =>
    wordGraph_adj_eq_of_eq ce z hx (hR _ (by simp))
  unfold selectSign
  by_cases h1 : ∃! u : ZMod 3, (wordGraph ce z W).Adj x (matePort x R u)
  · have h2 : ∃! u : ZMod 3, (wordGraph ce z W').Adj x (matePort x R u) := by
      obtain ⟨u, hu1, hu2⟩ := h1
      exact ⟨u, (hadj u).1 hu1, fun v hv => hu2 v ((hadj v).2 hv)⟩
    rw [dite_eq_left h1, dite_eq_left h2]
    exact h1.choose_spec.2 h2.choose ((hadj _).2 h2.choose_spec.1) |>.symm
  · have h2 : ¬∃! u : ZMod 3, (wordGraph ce z W').Adj x (matePort x R u) := fun ⟨u, hu1, hu2⟩ =>
      h1 ⟨u, (hadj u).2 hu1, fun v hv => hu2 v ((hadj v).1 hv)⟩
    rw [dite_eq_right h1, dite_eq_right h2]

/-- The opponent words determine the resampled sign probability. -/
lemma signProbAt_eq_of_eq {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) {W W' : ActiveTuple ce z}
    {x : Port18} {R : Fin 3} (hRx : R ≠ x.1) (u : ZMod 3)
    (hR : ∀ p ∈ groupPorts R, W (port18Equiv p) = W' (port18Equiv p)) :
    signProbAt ce z W x R u = signProbAt ce z W' x R u := by
  unfold signProbAt
  refine sum_congr rfl fun w _ => ?_
  have hsel : selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R =
      selectSign (wordGraph ce z (Function.update W' (port18Equiv x) w)) x R := by
    refine selectSign_eq_of_eq ce z (by simp) fun p hp => ?_
    have hpx : port18Equiv p ≠ port18Equiv x :=
      port18Equiv.injective.ne fun h => hRx ((mem_groupPorts.1 hp).symm.trans (congrArg Prod.fst h))
    simp [Function.update, hpx, hR p hp]
  rw [hsel]

open scoped Classical in
/-- One-opponent unique-sign forcing: `E[D_R * 1_{¬uniqueReport x R}] ≤ 23 * a`. -/
lemma not_uniqueReport_mass_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {x : Port18} {R : Fin 3} (hRx : R ≠ x.1) :
    rulerExp ce (fun z W =>
      if groupDisplay (wordGraph ce z W) R ∧ ¬uniqueReport (wordGraph ce z W) x R
      then 1 else 0) ≤ 23 * a := by
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  set δ : ℝ := (2 : ℝ) ^ 24 * a ^ 3
  have hδ64 : 64 * δ ≤ a := by
    have h1 := rulerParams_delta_le_div h.params (k := 6)
      (le_rulerScaleExp_of_le_pow (m := 5) (by decide) (by decide))
    rw [show (2 : ℝ) ^ 6 = 64 by norm_num] at h1; exact h1
  have hδ0 : 0 ≤ δ := by positivity [h.params.a_pos]
  have hgf := ruler_graph_forcing h
  have hDR : |rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) -
      s ^ 5| ≤ a + δ := by
    have h1 := displayCut_approx h R
    have h2 := h.cuts.display R
    have h3 := abs_add_le
      (rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) -
        cutProb ce (displayCut R)) (cutProb ce (displayCut R) - s ^ 5)
    rw [abs_sub_comm] at h1
    have h4 : rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) - s ^ 5 =
        (rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) -
          cutProb ce (displayCut R)) + (cutProb ce (displayCut R) - s ^ 5) := by ring
    rw [h4]; linarith
  have hrep : ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
      |rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          hasReport (wordGraph ce z W) x R S then 1 else 0) -
        s ^ 5 * ∑ u ∈ S, pairWeightZ s u| ≤ a + 2 * δ := by
    intro S hSne hSnu
    have hsub : rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          hasReport (wordGraph ce z W) x R S then 1 else 0) =
        rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then 1 else 0) -
        rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          ¬hasReport (wordGraph ce z W) x R S then 1 else 0) := by
      rw [← rulerExp_sub]; congr 1; funext z W
      by_cases h1 : groupDisplay (wordGraph ce z W) R <;>
        by_cases h2 : hasReport (wordGraph ce z W) x R S <;> simp [h1, h2]
    have h1 := displayCut_approx h R
    have h2 := hgf.2.2.2.1 x R hRx S hSne hSnu
    have h3 := h.cuts.oneOpp x R hRx S hSne hSnu
    rw [hsub]
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2; have hab3 := abs_le.1 h3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsing : ∀ u : ZMod 3,
      |rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          (wordGraph ce z W).Adj x (matePort x R u) then 1 else 0) -
        s ^ 5 * pairWeightZ s u| ≤ a + 2 * δ := fun u => by
    have hne : ({u} : Finset (ZMod 3)) ≠ univ := fun he => by
      have hcard := congrArg Finset.card he
      simp [ZMod.card] at hcard
    have hr := hrep {u} (singleton_nonempty u) hne
    simpa [hasReport] using hr
  have hpair : ∀ u v : ZMod 3, u ≠ v →
      rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          (wordGraph ce z W).Adj x (matePort x R u) ∧
          (wordGraph ce z W).Adj x (matePort x R v) then 1 else 0) ≤ 3 * a + 6 * δ := by
    intro u v huv
    have hne : ({u, v} : Finset (ZMod 3)) ≠ univ := fun he => by
      have hcard := congrArg Finset.card he
      simp [huv, ZMod.card] at hcard
    have hr := hrep {u, v} (by simp) hne
    have hsum_eq : ∑ w ∈ ({u, v} : Finset (ZMod 3)), pairWeightZ s w =
        pairWeightZ s u + pairWeightZ s v := by rw [sum_pair huv]
    rw [hsum_eq] at hr
    have hinc : rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          (wordGraph ce z W).Adj x (matePort x R u) ∧
          (wordGraph ce z W).Adj x (matePort x R v) then 1 else 0) =
        rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          (wordGraph ce z W).Adj x (matePort x R u) then 1 else 0) +
        rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          (wordGraph ce z W).Adj x (matePort x R v) then 1 else 0) -
        rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
          hasReport (wordGraph ce z W) x R {u, v} then 1 else 0) := by
      rw [← rulerExp_add, ← rulerExp_sub]; congr 1; funext z W
      have hhr : hasReport (wordGraph ce z W) x R {u, v} ↔
          (wordGraph ce z W).Adj x (matePort x R u) ∨
          (wordGraph ce z W).Adj x (matePort x R v) := by
        simp [hasReport]
      rw [hhr]
      by_cases hD : groupDisplay (wordGraph ce z W) R <;>
        by_cases ha : (wordGraph ce z W).Adj x (matePort x R u) <;>
        by_cases hb : (wordGraph ce z W).Adj x (matePort x R v) <;> simp [hD, ha, hb]
    rw [hinc]
    have h1 := (abs_le.1 (hsing u)).2
    have h2 := (abs_le.1 (hsing v)).2
    have h3 := (abs_le.1 hr).1
    linarith
  have hpt : ∀ G : SimpleGraph Port18,
      (if groupDisplay G R ∧ ¬uniqueReport G x R then (1 : ℝ) else 0) ≤
        ((if groupDisplay G R then (1 : ℝ) else 0) -
          ((if groupDisplay G R ∧ G.Adj x (matePort x R 0) then 1 else 0) +
           (if groupDisplay G R ∧ G.Adj x (matePort x R 1) then 1 else 0) +
           (if groupDisplay G R ∧ G.Adj x (matePort x R 2) then 1 else 0))) +
        2 * ((if groupDisplay G R ∧ G.Adj x (matePort x R 0) ∧
                G.Adj x (matePort x R 1) then 1 else 0) +
             (if groupDisplay G R ∧ G.Adj x (matePort x R 0) ∧
                G.Adj x (matePort x R 2) then 1 else 0) +
             (if groupDisplay G R ∧ G.Adj x (matePort x R 1) ∧
                G.Adj x (matePort x R 2) then 1 else 0)) := fun G => by
    have hun : uniqueReport G x R ↔
        (G.Adj x (matePort x R 0) ∧ ¬G.Adj x (matePort x R 1) ∧ ¬G.Adj x (matePort x R 2)) ∨
        (¬G.Adj x (matePort x R 0) ∧ G.Adj x (matePort x R 1) ∧ ¬G.Adj x (matePort x R 2)) ∨
        (¬G.Adj x (matePort x R 0) ∧ ¬G.Adj x (matePort x R 1) ∧ G.Adj x (matePort x R 2)) := by
      unfold uniqueReport
      constructor
      · rintro ⟨u, hu1, hu2⟩
        rcases zmod3_cases u with rfl | rfl | rfl
        · exact .inl ⟨hu1, fun h => by have := hu2 1 h; exact absurd this (by decide),
            fun h => by have := hu2 2 h; exact absurd this (by decide)⟩
        · exact .inr (.inl ⟨fun h => by have := hu2 0 h; exact absurd this (by decide), hu1,
            fun h => by have := hu2 2 h; exact absurd this (by decide)⟩)
        · exact .inr (.inr ⟨fun h => by have := hu2 0 h; exact absurd this (by decide),
            fun h => by have := hu2 1 h; exact absurd this (by decide), hu1⟩)
      · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
        · refine ⟨0, h0, fun u hu => ?_⟩
          rcases zmod3_cases u with rfl | rfl | rfl
          · rfl
          · exact absurd hu h1
          · exact absurd hu h2
        · refine ⟨1, h1, fun u hu => ?_⟩
          rcases zmod3_cases u with rfl | rfl | rfl
          · exact absurd hu h0
          · rfl
          · exact absurd hu h2
        · refine ⟨2, h2, fun u hu => ?_⟩
          rcases zmod3_cases u with rfl | rfl | rfl
          · exact absurd hu h0
          · exact absurd hu h1
          · rfl
    rw [hun]
    by_cases hD : groupDisplay G R
    · simp only [hD, true_and, ↓reduceIte]
      by_cases h0 : G.Adj x (matePort x R 0) <;>
        by_cases h1 : G.Adj x (matePort x R 1) <;>
        by_cases h2 : G.Adj x (matePort x R 2) <;>
        (simp only [h0, h1, h2, not_true_eq_false, not_false_eq_true,
          and_true, and_false, or_true, or_false, ↓reduceIte]; norm_num)
    · simp only [hD, false_and, ↓reduceIte]; norm_num
  have hstep := rulerExp_mono ce ht fun z W => hpt (wordGraph ce z W)
  rw [rulerExp_add, rulerExp_sub, rulerExp_add, rulerExp_add, rulerExp_const_mul,
    rulerExp_add, rulerExp_add] at hstep
  have hpi : pairWeightZ s 0 + pairWeightZ s 1 + pairWeightZ s 2 = 1 := by
    have := sum_pairWeightZ s
    have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton] at this
    linarith
  have hd_u := (abs_le.1 hDR).2
  have hs0 := (abs_le.1 (hsing 0)).1
  have hs1 := (abs_le.1 (hsing 1)).1
  have hs2 := (abs_le.1 (hsing 2)).1
  have hp01 := hpair 0 1 (by decide)
  have hp02 := hpair 0 2 (by decide)
  have hp12 := hpair 1 2 (by decide)
  have hsum_pi : s ^ 5 * pairWeightZ s 0 + s ^ 5 * pairWeightZ s 1 + s ^ 5 * pairWeightZ s 2 =
      s ^ 5 := by linear_combination s ^ 5 * hpi
  linarith

/-- `L¹` stability of environment covariance. -/
lemma envCov_abs_sub_le {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) {A₁ A₂ B₁ B₂ : ce.Env → ℝ} {MA MB : ℝ}
    (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hA₂ : ∀ z, |A₂ z| ≤ MA) (hB₁ : ∀ z, |B₁ z| ≤ MB) :
    |ce.envCov A₁ B₁ - ce.envCov A₂ B₂| ≤
      2 * MB * ce.envExp (fun z => |A₁ z - A₂ z|) +
        2 * MA * ce.envExp (fun z => |B₁ z - B₂ z|) := by
  have h1 : |ce.envExp (fun z => A₁ z * B₁ z) - ce.envExp (fun z => A₂ z * B₂ z)| ≤
      MB * ce.envExp (fun z => |A₁ z - A₂ z|) + MA * ce.envExp (fun z => |B₁ z - B₂ z|) := by
    rw [← ce.envExp_sub]
    refine (ce.abs_envExp_le _).trans ?_
    calc ce.envExp (fun z => |A₁ z * B₁ z - A₂ z * B₂ z|)
        ≤ ce.envExp (fun z => MB * |A₁ z - A₂ z| + MA * |B₁ z - B₂ z|) := by
          refine ce.envExp_mono fun z => ?_
          have hsp : A₁ z * B₁ z - A₂ z * B₂ z = (A₁ z - A₂ z) * B₁ z + A₂ z * (B₁ z - B₂ z) := by
            ring
          rw [hsp]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hB₁ z) (abs_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hA₂ z) (abs_nonneg _)
      _ = MB * ce.envExp (fun z => |A₁ z - A₂ z|) + MA * ce.envExp (fun z => |B₁ z - B₂ z|) := by
          rw [ce.envExp_add, ce.envExp_const_mul, ce.envExp_const_mul]
  have hA₂_exp : |ce.envExp A₂| ≤ MA := by
    calc |ce.envExp A₂| ≤ ce.envExp (fun z => |A₂ z|) := ce.abs_envExp_le A₂
      _ ≤ ce.envExp (fun _ => MA) := ce.envExp_mono hA₂
      _ = MA := ce.envExp_const MA
  have hB₁_exp : |ce.envExp B₁| ≤ MB := by
    calc |ce.envExp B₁| ≤ ce.envExp (fun z => |B₁ z|) := ce.abs_envExp_le B₁
      _ ≤ ce.envExp (fun _ => MB) := ce.envExp_mono hB₁
      _ = MB := ce.envExp_const MB
  have h2 : |ce.envExp A₁ * ce.envExp B₁ - ce.envExp A₂ * ce.envExp B₂| ≤
      MB * ce.envExp (fun z => |A₁ z - A₂ z|) + MA * ce.envExp (fun z => |B₁ z - B₂ z|) := by
    have hsp : ce.envExp A₁ * ce.envExp B₁ - ce.envExp A₂ * ce.envExp B₂ =
        (ce.envExp A₁ - ce.envExp A₂) * ce.envExp B₁ +
          ce.envExp A₂ * (ce.envExp B₁ - ce.envExp B₂) := by ring
    rw [hsp]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_comm, ← ce.envExp_sub]
      exact mul_le_mul hB₁_exp (ce.abs_envExp_le _) (abs_nonneg _) hMB
    · rw [abs_mul, ← ce.envExp_sub]
      exact mul_le_mul hA₂_exp (ce.abs_envExp_le _) (abs_nonneg _) hMA
  have hcov : ce.envCov A₁ B₁ - ce.envCov A₂ B₂ =
      (ce.envExp (fun z => A₁ z * B₁ z) - ce.envExp (fun z => A₂ z * B₂ z)) -
        (ce.envExp A₁ * ce.envExp B₁ - ce.envExp A₂ * ce.envExp B₂) := by
    unfold ContactExperiment.envCov; ring
  rw [hcov]
  exact (abs_sub _ _).trans (by linarith)

end Percolation.SiteRuler
