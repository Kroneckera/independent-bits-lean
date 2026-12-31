/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.Reports

/-!
# Positive association of reports

See `GUIDE.md` §10. With the opponent words fixed, a report is an increasing event in the centre
word. Harris bounds joint reports in terms of their two conditional probabilities.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Conditional report probability against opponent `R` for sign set `S`, averaging over port `x`.
-/
noncomputable def reportProbAt {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) (S : Finset (ZMod 3)) : ℝ :=
  ∑ w : Finset (Fin (ce.numSites z (port18Equiv x))),
    ce.activeWordProb z (port18Equiv x) w *
      (if hasReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R S then 1 else 0)

/-- A conditional report probability lies in the unit interval. -/
lemma reportProbAt_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) (S : Finset (ZMod 3)) :
    reportProbAt ce z W x R S ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨sum_nonneg fun w _ => mul_nonneg (ce.activeWordProb_nonneg z _ (ht _).le w)
    (by split_ifs <;> norm_num), ?_⟩
  calc reportProbAt ce z W x R S
      ≤ ∑ w, ce.activeWordProb z (port18Equiv x) w * 1 :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
          (ce.activeWordProb_nonneg z _ (ht _).le w)
    _ = 1 := by simp [ce.sum_activeWordProb z _ (ht _)]

/-- An empty active word at port `x` has no incident edges in `wordGraph`. -/
private lemma not_wordGraph_adj_of_empty {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) (W : ActiveTuple ce z) {x y : Port18}
    (he : W (port18Equiv x) = ∅) : ¬(wordGraph ce z W).Adj x y := by
  classical
  rintro ⟨hxy, hconn⟩
  rw [ce.viewObs_rel_iff, siteConn_iff_reflTransGen] at hconn
  have hgen : ∀ u v : L ⊕ Fin 18,
      Relation.ReflTransGen
        (fun a b => (ce.contactGraph z W).Adj a b ∧
          Sum.elim (fun _ => true)
            (fun i => decide (i ∈ ({port18Equiv x, port18Equiv y} : Finset (Fin 18)))) a = true ∧
          Sum.elim (fun _ => true)
            (fun i => decide (i ∈ ({port18Equiv x, port18Equiv y} : Finset (Fin 18)))) b = true)
        u v → u = .inr (port18Equiv x) → u = v := by
    intro u v hrt hu
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head a b hstep _ =>
      subst hu
      obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hstep.1
      · rcases b with l | j
        · exact hrel.elim
        · obtain ⟨_, s₁, hs₁, _⟩ := hrel
          rw [he] at hs₁; exact absurd hs₁ (notMem_empty s₁)
      · rcases b with l | j
        · obtain ⟨s, hs, _⟩ := hrel
          rw [he] at hs; exact absurd hs (notMem_empty s)
        · obtain ⟨_, _, _, s₂, hs₂, _⟩ := hrel
          rw [he] at hs₂; exact absurd hs₂ (notMem_empty s₂)
  exact hxy (port18Equiv.injective (Sum.inr.inj (hgen _ _ hconn rfl)))

/-- Adjacency in `wordGraph` is monotone in the active site set at port `x`. -/
private lemma wordGraph_adj_mono_update {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (z : ce.Env) (W : ActiveTuple ce z) (x y : Port18)
    {w₁ w₂ : Finset (Fin (ce.numSites z (port18Equiv x)))} (hsub : w₁ ⊆ w₂)
    (hadj : (wordGraph ce z (Function.update W (port18Equiv x) w₁)).Adj x y) :
    (wordGraph ce z (Function.update W (port18Equiv x) w₂)).Adj x y := by
  classical
  refine ⟨hadj.1, ?_⟩
  have hle : ce.viewConfig z {port18Equiv x, port18Equiv y}
        (Function.update W (port18Equiv x) w₁) ≤
      ce.viewConfig z {port18Equiv x, port18Equiv y}
        (Function.update W (port18Equiv x) w₂) := by
    intro ⟨i, s⟩
    unfold ContactExperiment.viewConfig
    by_cases hi : i = port18Equiv x
    · subst hi
      simp only [Function.update_self, mem_insert, true_or, true_and]
      by_cases hs : s ∈ w₁
      · simp [hs, hsub hs]
      · simp [hs]
    · simp [Function.update, hi]
  exact (ce.obs_mono z hle).2 hadj.2

open scoped Classical in
/-- **One extra hit (Harris's inequality on active words at port `x`)**:
`t * Pr(A | active) * Pr(B | active) ≤ Pr(A ∧ B | active)` for two report events `A, B`. -/
lemma harris_active_reports {L : Type*} {a : ℝ} (ha : 0 < a)
    (ce : ContactExperiment 18 L (fun _ => a ^ 2)) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (P Q : Fin 3) (S T : Finset (ZMod 3)) :
    a ^ 2 * (reportProbAt ce z W x P S * reportProbAt ce z W x Q T) ≤
      ∑ w : Finset (Fin (ce.numSites z (port18Equiv x))),
        ce.activeWordProb z (port18Equiv x) w *
          (if hasReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x P S ∧
              hasReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x Q T
           then 1 else 0) := by
  set i₀ := port18Equiv x
  have ht0 : 0 < a ^ 2 := sq_pos_of_pos ha
  let e : (Fin (ce.numSites z i₀) → Bool) ≃ Finset (Fin (ce.numSites z i₀)) :=
    BernoulliCube.openSetEquiv (Fin (ce.numSites z i₀))
  let fA : (Fin (ce.numSites z i₀) → Bool) → ℝ := fun σ =>
    if hasReport (wordGraph ce z (Function.update W i₀ (e σ))) x P S then 1 else 0
  let fB : (Fin (ce.numSites z i₀) → Bool) → ℝ := fun σ =>
    if hasReport (wordGraph ce z (Function.update W i₀ (e σ))) x Q T then 1 else 0
  have he_mono : ∀ {σ₁ σ₂ : Fin (ce.numSites z i₀) → Bool}, σ₁ ≤ σ₂ → e σ₁ ⊆ e σ₂ := by
    intro σ₁ σ₂ hle s hs
    simp only [e, BernoulliCube.openSetEquiv, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
      at hs ⊢
    exact Bool.le_iff_imp.1 (hle s) hs
  have hmonoA : Monotone fA := fun σ₁ σ₂ hle => by
    dsimp [fA]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨u, hu, hadj⟩ := h1
      exact h2 ⟨u, hu, wordGraph_adj_mono_update ce z W x _ (he_mono hle) hadj⟩
    · exact zero_le_one
    · exact le_rfl
  have hmonoB : Monotone fB := fun σ₁ σ₂ hle => by
    dsimp [fB]; split_ifs with h1 h2
    · exact le_rfl
    · exfalso; obtain ⟨u, hu, hadj⟩ := h1
      exact h2 ⟨u, hu, wordGraph_adj_mono_update ce z W x _ (he_mono hle) hadj⟩
    · exact zero_le_one
    · exact le_rfl
  have hbern_eq : ∀ (pred : Finset (Fin (ce.numSites z i₀)) → Prop) [DecidablePred pred], ¬pred ∅ →
      BernoulliCube.bernExp (ce.siteP z i₀) (fun σ => if pred (e σ) then (1 : ℝ) else 0) =
        a ^ 2 * ∑ w, ce.activeWordProb z i₀ w * (if pred w then (1 : ℝ) else 0) := by
    intro pred _ h0
    rw [BernoulliCube.bernExp, mul_sum, ← Equiv.sum_comp e]
    refine sum_congr rfl fun σ _ => ?_
    have hw : ce.wordWeight z i₀ (e σ) = BernoulliCube.bernWeight (ce.siteP z i₀) σ := by
      unfold ContactExperiment.wordWeight BernoulliCube.bernWeight
      refine prod_congr rfl fun s _ => ?_
      have : s ∈ e σ ↔ σ s = true := by
        simp [e, BernoulliCube.openSetEquiv]
      simp [this]
    unfold ContactExperiment.activeWordProb
    by_cases hne : (e σ).Nonempty
    · rw [ite_eq_left hne, hw]
      field_simp [ht0.ne']
    · have hem : e σ = ∅ := not_nonempty_iff_eq_empty.1 hne
      rw [ite_eq_right hne, hem, ite_eq_right h0]; ring
  have hA0 : ¬hasReport (wordGraph ce z (Function.update W i₀ ∅)) x P S := by
    rintro ⟨u, _, hadj⟩
    exact not_wordGraph_adj_of_empty ce z _ (by simp [i₀]) hadj
  have hB0 : ¬hasReport (wordGraph ce z (Function.update W i₀ ∅)) x Q T := by
    rintro ⟨u, _, hadj⟩
    exact not_wordGraph_adj_of_empty ce z _ (by simp [i₀]) hadj
  have hAB0 : ¬(hasReport (wordGraph ce z (Function.update W i₀ ∅)) x P S ∧
      hasReport (wordGraph ce z (Function.update W i₀ ∅)) x Q T) := fun hc => hA0 hc.1
  have hfk := BernoulliCube.bernExp_mul_bernExp_le_bernExp_mul (ce.siteP_mem z i₀) hmonoA hmonoB
  have hmul_eq : fA * fB = fun σ =>
      if hasReport (wordGraph ce z (Function.update W i₀ (e σ))) x P S ∧
         hasReport (wordGraph ce z (Function.update W i₀ (e σ))) x Q T then (1 : ℝ) else 0 := by
    funext σ; dsimp [Pi.mul_apply, fA, fB]; split_ifs <;> simp_all
  rw [hmul_eq] at hfk
  dsimp only [fA, fB] at hfk
  rw [hbern_eq (fun w => hasReport (wordGraph ce z (Function.update W i₀ w)) x P S) hA0,
      hbern_eq (fun w => hasReport (wordGraph ce z (Function.update W i₀ w)) x Q T) hB0,
      hbern_eq (fun w => hasReport (wordGraph ce z (Function.update W i₀ w)) x P S ∧
        hasReport (wordGraph ce z (Function.update W i₀ w)) x Q T) hAB0] at hfk
  have hmul : (a ^ 2 * reportProbAt ce z W x P S) * (a ^ 2 * reportProbAt ce z W x Q T) =
      a ^ 2 * (a ^ 2 * (reportProbAt ce z W x P S * reportProbAt ce z W x Q T)) := by ring
  exact (mul_le_mul_iff_right₀ ht0).1 (hmul ▸ hfk)

open scoped Classical in
/-- Approximation of the first single-opponent bracket by a report probability. -/
lemma brU_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) {S : Finset (ZMod 3)} (hSnu : S ≠ univ) :
    |brU (cutProb ce) x r S -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           hasReport (wordGraph ce z W) x (opponents x.1).1 S then 1 else 0)| ≤
      2 * ((2 : ℝ) ^ 24 * a ^ 3) := by
  have hgf := ruler_graph_forcing h
  have h1 := hgf.2.1 _ _ (opponents_spec x.1).1 r
  have h2 := hgf.2.2.2.2 x r S ∅ hSnu
    (by intro he; have := congrArg Finset.card he; simp [ZMod.card] at this)
  have hsub : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
         hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
         hasReport (wordGraph ce z W) x (opponents x.1).1 S then 1 else 0) =
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r
        then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).2 ∅ then 1 else 0) := by
    rw [← rulerExp_sub]; congr 1; funext z W
    have he : ¬hasReport (wordGraph ce z W) x (opponents x.1).2 ∅ := by simp [hasReport]
    by_cases hD : twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 <;>
      by_cases hm : hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r <;>
      by_cases hR : hasReport (wordGraph ce z W) x (opponents x.1).1 S <;> simp [hD, hm, hR, he]
  rw [brU, hsub]
  have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Approximate the second single-opponent bracket by a report probability. -/
lemma brV_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) {T : Finset (ZMod 3)} (hTnu : T ≠ univ) :
    |brV (cutProb ce) x r T -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0)| ≤
      2 * ((2 : ℝ) ^ 24 * a ^ 3) := by
  have hgf := ruler_graph_forcing h
  have h1 := hgf.2.1 _ _ (opponents_spec x.1).1 r
  have h2 := hgf.2.2.2.2 x r ∅ T
    (by intro he; have := congrArg Finset.card he; simp [ZMod.card] at this) hTnu
  have hsub : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
         hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
         hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0) =
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r
        then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).1 ∅ ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0) := by
    rw [← rulerExp_sub]; congr 1; funext z W
    have he : ¬hasReport (wordGraph ce z W) x (opponents x.1).1 ∅ := by simp [hasReport]
    by_cases hD : twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 <;>
      by_cases hm : hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r <;>
      by_cases hR : hasReport (wordGraph ce z W) x (opponents x.1).2 T <;> simp [hD, hm, hR, he]
  rw [brV, hsub]
  have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Approximate the two-opponent bracket by the probability of joint reports. -/
lemma brUV_approx {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    (x : Port18) (r : ZMod 3) {S T : Finset (ZMod 3)} (hSnu : S ≠ univ) (hTnu : T ≠ univ) :
    |brUV (cutProb ce) x r S T -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
           hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0)| ≤
      4 * ((2 : ℝ) ^ 24 * a ^ 3) := by
  have hgf := ruler_graph_forcing h
  have h1 := hgf.2.1 _ _ (opponents_spec x.1).1 r
  have hem : (∅ : Finset (ZMod 3)) ≠ univ := fun he => by
    have := congrArg Finset.card he; simp [ZMod.card] at this
  have h2 := hgf.2.2.2.2 x r S ∅ hSnu hem
  have h3 := hgf.2.2.2.2 x r ∅ T hem hTnu
  have h4 := hgf.2.2.2.2 x r S T hSnu hTnu
  have hsub : rulerExp ce (fun z W =>
      if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
         hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
         hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
         hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0) =
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r
        then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).2 ∅ then 1 else 0) -
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).1 ∅ ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0) +
      rulerExp ce (fun z W =>
        if twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 ∧
           hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).1 S ∧
           ¬hasReport (wordGraph ce z W) x (opponents x.1).2 T then 1 else 0) := by
    rw [← rulerExp_sub, ← rulerExp_sub, ← rulerExp_add]; congr 1; funext z W
    have he1 : ¬hasReport (wordGraph ce z W) x (opponents x.1).1 ∅ := by simp [hasReport]
    have he2 : ¬hasReport (wordGraph ce z W) x (opponents x.1).2 ∅ := by simp [hasReport]
    by_cases hD : twoDisplay (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 <;>
      by_cases hm : hasShiftMatching (wordGraph ce z W) (opponents x.1).1 (opponents x.1).2 r <;>
      by_cases hS : hasReport (wordGraph ce z W) x (opponents x.1).1 S <;>
      by_cases hT : hasReport (wordGraph ce z W) x (opponents x.1).2 T <;>
      simp [hD, hm, hS, hT, he1, he2]
  rw [brUV, hsub]
  have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
  have hab3 := abs_le.1 h3; have hab4 := abs_le.1 h4
  exact abs_le.2 ⟨by linarith, by linarith⟩

open scoped Classical in
/-- Nonunique reports account for the discrepancy between reporting and selection. -/
lemma reportProbAt_sub_sum_signProbAt_le {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (htp : ∀ i, 0 < t i) (z : ce.Env) (W : ActiveTuple ce z)
    (x : Port18) (R : Fin 3) (U : Finset (ZMod 3)) :
    |reportProbAt ce z W x R U - ∑ u ∈ U, signProbAt ce z W x R u| ≤
      ∑ w, ce.activeWordProb z (port18Equiv x) w *
        (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R
         then 1 else 0) := by
  have hsum_sel : ∑ u ∈ U, signProbAt ce z W x R u =
      ∑ w, ce.activeWordProb z (port18Equiv x) w *
        (if selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R ∈ U
         then 1 else 0) := by
    unfold signProbAt
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum]
    congr 1
    by_cases hm : selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R ∈ U
    · rw [ite_eq_left hm,
        sum_eq_single (selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R)]
      · simp
      · intro u _ hne; exact ite_eq_right (Ne.symm hne)
      · intro h1; exact absurd hm h1
    · rw [ite_eq_right hm]
      exact sum_eq_zero fun u hu => ite_eq_right fun
        (he : selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R = u) =>
          hm (he.symm ▸ hu)
  rw [hsum_sel, reportProbAt, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  have hw_nn := ce.activeWordProb_nonneg z (port18Equiv x) (htp _).le w
  rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  by_cases hu : uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R
  · rw [ite_eq_right (not_not.2 hu)]
    have hiff := hasReport_iff_selectSign_mem hu U
    by_cases hm : selectSign (wordGraph ce z (Function.update W (port18Equiv x) w)) x R ∈ U
    · rw [ite_eq_left (hiff.2 hm), ite_eq_left hm, sub_self, abs_zero]
    · rw [ite_eq_right (mt hiff.1 hm), ite_eq_right hm, sub_self, abs_zero]
  · rw [ite_eq_left hu]; split_ifs <;> norm_num

open scoped Classical in
/-- The mass of ambiguous reports stays small after resampling the centre. -/
lemma rulerExp_display_not_uniqueReport_update_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {x : Port18} {R : Fin 3} (hRx : R ≠ x.1) :
    rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then
      ∑ w, ce.activeWordProb z (port18Equiv x) w *
        (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R
         then 1 else 0) else 0) ≤ 23 * a := by
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have heq : rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R then
      ∑ w, ce.activeWordProb z (port18Equiv x) w *
        (if ¬uniqueReport (wordGraph ce z (Function.update W (port18Equiv x) w)) x R
         then 1 else 0) else 0) =
      rulerExp ce (fun z W => if groupDisplay (wordGraph ce z W) R ∧
        ¬uniqueReport (wordGraph ce z W) x R then 1 else 0) := by
    unfold rulerExp
    simp only [fibreMean, LinearMap.coe_mk, AddHom.coe_mk, lawExp_apply]
    refine congrArg ce.envExp (funext fun z => ?_)
    conv_rhs => rw [← sum_tupleProb_update_eq ce htp z (port18Equiv x)]
    refine sum_congr rfl fun W _ => congrArg _ ?_
    have hdisp_upd : ∀ w, groupDisplay (wordGraph ce z (Function.update W (port18Equiv x) w)) R ↔
        groupDisplay (wordGraph ce z W) R := fun w =>
      groupDisplay_iff_of_eq ce z fun p hp => by
        have hne : port18Equiv p ≠ port18Equiv x :=
          port18Equiv.injective.ne fun he =>
          hRx ((mem_groupPorts.1 hp).symm.trans (congrArg Prod.fst he))
        simp [Function.update, hne]
    by_cases hD : groupDisplay (wordGraph ce z W) R
    · rw [ite_eq_left hD]
      refine sum_congr rfl fun w _ => congrArg _ ?_
      simp [hdisp_upd w, hD]
    · rw [ite_eq_right hD]
      exact (sum_eq_zero fun w _ => by simp [hdisp_upd w, hD]).symm
  rw [heq]; exact not_uniqueReport_mass_le h hRx

end Percolation.SiteRuler
