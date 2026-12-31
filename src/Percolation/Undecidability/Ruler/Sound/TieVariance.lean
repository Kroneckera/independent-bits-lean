/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.ReportSelection
public import Percolation.Undecidability.Ruler.Sound.SignCovariance

/-!
# Second moment of the conditional tie probability

See `GUIDE.md` §10. Combine the comparison estimates and the second-hit relation to control the
sum of squared deviations against the two opponents.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Upper bound on `E[∑_r 1_{indR r} * (p p' + q q')]` via Bound `(4)`. -/
private lemma ruler_tie_ppqq_upper {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (x : Port18) :
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    let indR (r : ZMod 3) (z : ce.Env) (W : ActiveTuple ce z) : Prop :=
      twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
    rulerExp ce (fun z W =>
      ((if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
       (if indR 2 z W then 1 else 0)) *
      (signProbAt ce z W x P 1 * signProbAt ce z W x Q 1 +
       signProbAt ce z W x P 2 * signProbAt ce z W x Q 2)) ≤
      s ^ 10 * ((1 - s) ^ 2 / 2) + 2044 * a := by
  intro P Q indR
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  let pF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x P 1
  let qF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x P 2
  let p'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x Q 1
  let q'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x Q 2
  have hle : rulerExp ce (fun z W =>
      ((if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
       (if indR 2 z W then 1 else 0)) * (pF z W * p'F z W + qF z W * q'F z W)) ≤
      rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then
        pF z W * p'F z W + qF z W * q'F z W else 0) := by
    refine rulerExp_mono ce ht fun z W => ?_
    have hnn : 0 ≤ pF z W * p'F z W + qF z W * q'F z W :=
      add_nonneg (mul_nonneg (signProbAt_mem_Icc ce htp z W x P 1).1
        (signProbAt_mem_Icc ce htp z W x Q 1).1)
        (mul_nonneg (signProbAt_mem_Icc ce htp z W x P 2).1
          (signProbAt_mem_Icc ce htp z W x Q 2).1)
    by_cases hD : twoDisplay (wordGraph ce z W) P Q
    · rw [ite_eq_left hD]
      have hsum1 : (if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
          (if indR 2 z W then 1 else 0) ≤ 1 := by
        by_cases h0 : indR 0 z W <;> by_cases h1 : indR 1 z W <;> by_cases h2 : indR 2 z W
        · exact absurd (hasShiftMatching_unique h0.2 h1.2) (by decide)
        · exact absurd (hasShiftMatching_unique h0.2 h1.2) (by decide)
        · exact absurd (hasShiftMatching_unique h0.2 h2.2) (by decide)
        · simp only [h0, h1, h2, ↓reduceIte]; norm_num
        · exact absurd (hasShiftMatching_unique h1.2 h2.2) (by decide)
        · simp only [h0, h1, h2, ↓reduceIte]; norm_num
        · simp only [h0, h1, h2, ↓reduceIte]; norm_num
        · simp only [h0, h1, h2, ↓reduceIte]; norm_num
      exact (mul_le_mul_of_nonneg_right hsum1 hnn).trans_eq (one_mul _)
    · rw [ite_eq_right hD, ite_eq_right (fun hc => hD hc.1), ite_eq_right (fun hc => hD hc.1),
        ite_eq_right (fun hc => hD hc.1)]
      norm_num
  have h11 := (abs_le.1 (signProb_prod_exp_approx h x 1 1)).2
  have h22 := (abs_le.1 (signProb_prod_exp_approx h x 2 2)).2
  have hpi1 : pairWeightZ s 1 = (1 - s) / 2 := ite_eq_right (by decide)
  have hpi2 : pairWeightZ s 2 = (1 - s) / 2 := ite_eq_right (by decide)
  have hsplit : rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then
        pF z W * p'F z W + qF z W * q'F z W else 0) =
      rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then
        pF z W * p'F z W else 0) +
      rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q then
        qF z W * q'F z W else 0) := by
    rw [← rulerExp_add]; congr 1; funext z W; split_ifs <;> ring
  rw [hpi1] at h11; rw [hpi2] at h22
  have hbound : s ^ 10 * ((1 - s) / 2 * ((1 - s) / 2)) +
      s ^ 10 * ((1 - s) / 2 * ((1 - s) / 2)) = s ^ 10 * ((1 - s) ^ 2 / 2) := by ring
  linarith only [hle, hsplit, h11, h22, hbound]

open scoped Classical in
/-- Lower bound on `E[W_x * (1 - e) * e']` from the second-hit test `(1)` and Bound `(4)`. -/
private lemma ruler_tie_cross_lower {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (x : Port18) :
    s ^ 10 * (s ^ 2 * (1 - s)) - (24 * (2 : ℝ) ^ 24 + 2465) * a ≤
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (1 - tieProbAt ce z W x (opponents x.1).1) *
          tieProbAt ce z W x (opponents x.1).2 else 0) := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  let pF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x P 1
  let qF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x P 2
  let eF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := tieProbAt ce z W x P
  let p'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x Q 1
  let q'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := signProbAt ce z W x Q 2
  let e'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := tieProbAt ce z W x Q
  let indR (r : ZMod 3) (z : ce.Env) (W : ActiveTuple ce z) : Prop :=
    twoDisplay (wordGraph ce z W) P Q ∧ hasShiftMatching (wordGraph ce z W) P Q r
  have h1nu : ({1} : Finset (ZMod 3)) ≠ univ := by decide
  have h2nu : ({2} : Finset (ZMod 3)) ≠ univ := by decide
  have h01nu : ({0, 1} : Finset (ZMod 3)) ≠ univ := by decide
  have h02nu : ({0, 2} : Finset (ZMod 3)) ≠ univ := by decide
  have hh1 := brUV_sep_select_lower h x 1 h1nu h02nu
  have hh2 := brUV_sep_select_lower h x 1 h01nu h2nu
  have hh3 := brUV_sep_select_lower h x 2 h02nu h1nu
  have hh4 := brUV_sep_select_lower h x 2 h2nu h01nu
  have hh5 := brUV_sep_select_lower h x 0 h1nu h2nu
  have hh6 := brUV_sep_select_lower h x 0 h2nu h1nu
  have hj1 := (abs_le.1 (brU_select_approx h x 1 1)).2
  have hj2 := (abs_le.1 (brV_select_approx h x 1 2)).2
  have hj3 := (abs_le.1 (brV_select_approx h x 2 1)).2
  have hj4 := (abs_le.1 (brU_select_approx h x 2 2)).2
  have hj5 := (abs_le.1 (brU_select_approx h x 0 1)).2
  have hj6 := (abs_le.1 (brU_select_approx h x 0 2)).2
  have hsh : rulerH (cutProb ce) x / a ^ 2 ≤
      rulerJ (cutProb ce) x - s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)) + a := by
    have h1 := (abs_le.1 (h.cuts.secondHit x)).2
    rw [div_le_iff₀ h.params.t_pos]
    linarith only [h1, show a * a ^ 2 = a ^ 3 by ring]
  have hJH : rulerExp ce (fun z W =>
      (if indR 0 z W then (1 - eF z W) * e'F z W else 0) +
      ((if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
       (if indR 2 z W then 1 else 0)) * (pF z W * p'F z W + qF z W * q'F z W)) ≥
      s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)) - (24 * (2 : ℝ) ^ 24 + 421) * a := by
    have hsum_ident : rulerExp ce (fun z W =>
        (if indR 0 z W then (1 - eF z W) * e'F z W else 0) +
        ((if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
         (if indR 2 z W then 1 else 0)) * (pF z W * p'F z W + qF z W * q'F z W)) =
        (rulerExp ce (fun z W => if indR 1 z W then pF z W else 0) +
         rulerExp ce (fun z W => if indR 1 z W then q'F z W else 0) +
         rulerExp ce (fun z W => if indR 2 z W then p'F z W else 0) +
         rulerExp ce (fun z W => if indR 2 z W then qF z W else 0) +
         rulerExp ce (fun z W => if indR 0 z W then pF z W else 0) +
         rulerExp ce (fun z W => if indR 0 z W then qF z W else 0)) -
        (rulerExp ce (fun z W => if indR 1 z W then
            (∑ u ∈ ({1} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({0, 2} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0) +
         rulerExp ce (fun z W => if indR 1 z W then
            (∑ u ∈ ({0, 1} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({2} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0) +
         rulerExp ce (fun z W => if indR 2 z W then
            (∑ u ∈ ({0, 2} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({1} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0) +
         rulerExp ce (fun z W => if indR 2 z W then
            (∑ u ∈ ({2} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({0, 1} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0) +
         rulerExp ce (fun z W => if indR 0 z W then
            (∑ u ∈ ({1} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({2} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0) +
         rulerExp ce (fun z W => if indR 0 z W then
            (∑ u ∈ ({2} : Finset (ZMod 3)), signProbAt ce z W x P u) *
            (∑ v ∈ ({1} : Finset (ZMod 3)), signProbAt ce z W x Q v) else 0)) := by
      simp only [← rulerExp_add, ← rulerExp_sub]
      congr 1; funext z W
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      have h02 : (0 : ZMod 3) ≠ 2 := by decide
      simp only [sum_singleton, sum_pair h01, sum_pair h02]
      have he1 : eF z W + pF z W + qF z W = 1 := sum_signProbAt ce htp z W x P
      have he2 : e'F z W + p'F z W + q'F z W = 1 := sum_signProbAt ce htp z W x Q
      have hr0 : (1 - eF z W) * e'F z W + (pF z W * p'F z W + qF z W * q'F z W) =
          (pF z W + qF z W) - (pF z W * q'F z W + qF z W * p'F z W) := by
        linear_combination -e'F z W * he1 + (pF z W + qF z W) * he2
      have hr1 : pF z W * p'F z W + qF z W * q'F z W =
          (pF z W + q'F z W) - (pF z W * (e'F z W + q'F z W) + (eF z W + pF z W) * q'F z W) := by
        linear_combination pF z W * he2 + q'F z W * he1
      have hr2 : pF z W * p'F z W + qF z W * q'F z W =
          (p'F z W + qF z W) - ((eF z W + qF z W) * p'F z W + qF z W * (e'F z W + p'F z W)) := by
        linear_combination p'F z W * he1 + qF z W * he2
      change (if indR 0 z W then (1 - eF z W) * e'F z W else 0) +
        ((if indR 0 z W then (1 : ℝ) else 0) + (if indR 1 z W then 1 else 0) +
         (if indR 2 z W then 1 else 0)) * (pF z W * p'F z W + qF z W * q'F z W) =
        ((if indR 1 z W then pF z W else 0) + (if indR 1 z W then q'F z W else 0) +
         (if indR 2 z W then p'F z W else 0) + (if indR 2 z W then qF z W else 0) +
         (if indR 0 z W then pF z W else 0) + (if indR 0 z W then qF z W else 0)) -
        ((if indR 1 z W then pF z W * (e'F z W + q'F z W) else 0) +
         (if indR 1 z W then (eF z W + pF z W) * q'F z W else 0) +
         (if indR 2 z W then (eF z W + qF z W) * p'F z W else 0) +
         (if indR 2 z W then qF z W * (e'F z W + p'F z W) else 0) +
         (if indR 0 z W then pF z W * q'F z W else 0) +
         (if indR 0 z W then qF z W * p'F z W else 0))
      by_cases h0 : indR 0 z W <;> by_cases h1 : indR 1 z W <;> by_cases h2 : indR 2 z W <;>
        (simp only [h0, h1, h2, ↓reduceIte]; linarith only [hr0, hr1, hr2])
    rw [hsum_ident]
    unfold rulerH rulerJ at hsh
    simp only [add_div] at hsh
    linarith only [hh1, hh2, hh3, hh4, hh5, hh6, hj1, hj2, hj3, hj4, hj5, hj6, hsh]
  have hppqq := ruler_tie_ppqq_upper h x
  rw [rulerExp_add] at hJH
  have hident : s ^ 10 * ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)) =
      s ^ 10 * ((1 - s) ^ 2 / 2) + s ^ 10 * (s ^ 2 * (1 - s)) := by ring
  have heq0 : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (1 - eF z W) * e'F z W else 0) =
      rulerExp ce (fun z W => if indR 0 z W then (1 - eF z W) * e'F z W else 0) := by
    congr 1; funext z W
    by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
    · rw [ite_eq_left hc, ite_eq_left (⟨hc.1, hc.2⟩ : indR 0 z W)]
    · rw [ite_eq_right hc, ite_eq_right (fun h0 : indR 0 z W => hc ⟨h0.1, h0.2⟩)]
  rw [heq0]
  linarith only [hJH, hppqq, hident]

open scoped Classical in
private lemma ruler_tie_sq_le_of_mean_and_quad {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (x : Port18)
    (f : (z : ce.Env) → ActiveTuple ce z → ℝ) {c1 c2 : ℝ}
    (hWx : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      (1 : ℝ) else 0) - s ^ 10 * s| ≤ 2 * a)
    (hm : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then f z W else 0) -
      s ^ 10 * s ^ 2| ≤ c1)
    (hq : s ^ 10 * (s ^ 2 * (1 - s)) - c2 ≤
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        f z W * (1 - f z W) else 0)) :
    rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      (f z W - s) ^ 2 else 0) ≤ c1 + 2 * a + c2 := by
  have h12s : |1 - 2 * s| ≤ 1 := abs_le.2 ⟨by linarith only [h.params.s_le_one],
    by linarith only [h.params.s_pos]⟩
  have hs2 : s ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg s, pow_le_one₀ h.params.s_pos.le h.params.s_le_one⟩
  have hrewrite : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (f z W - s) ^ 2 else 0) =
      (1 - 2 * s) * rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        f z W else 0) +
      s ^ 2 * rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (1 : ℝ) else 0) -
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        f z W * (1 - f z W) else 0) := by
    rw [← rulerExp_const_mul, ← rulerExp_const_mul, ← rulerExp_add, ← rulerExp_sub]
    congr 1; funext z W
    by_cases hc : oppMatchEvent (wordGraph ce z W) x.1 <;> (simp only [hc, ↓reduceIte]; ring)
  rw [hrewrite]
  have ht1 : (1 - 2 * s) * (rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      f z W else 0) - s ^ 10 * s ^ 2) ≤ c1 := by
    calc _ ≤ |(1 - 2 * s) * (rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          f z W else 0) - s ^ 10 * s ^ 2)| := le_abs_self _
      _ = |1 - 2 * s| * |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          f z W else 0) - s ^ 10 * s ^ 2| := abs_mul _ _
      _ ≤ 1 * c1 := mul_le_mul h12s hm (abs_nonneg _) zero_le_one
      _ = c1 := one_mul c1
  have ht2 : s ^ 2 * (rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      (1 : ℝ) else 0) - s ^ 10 * s) ≤ 2 * a := by
    have hw := (abs_le.1 hWx).2
    calc s ^ 2 * _ ≤ s ^ 2 * (2 * a) := mul_le_mul_of_nonneg_left hw hs2.1
      _ ≤ 1 * (2 * a) := mul_le_mul_of_nonneg_right hs2.2 (by linarith only [h.params.a_pos])
      _ = 2 * a := one_mul _
  have hcancel : (1 - 2 * s) * (s ^ 10 * s ^ 2) + s ^ 2 * (s ^ 10 * s) -
      s ^ 10 * (s ^ 2 * (1 - s)) = 0 := by ring
  linarith only [ht1, ht2, hq, hcancel]

open scoped Classical in
/-- **Reports and tie-probability variance.**
for every port `x : Port18` with opponents `(P, Q) = opponents x.1`,
`E[D_{PQ} 1_{r = 0} ((e_x(P) - s)^2 + (e_x(Q) - s)^2)] ≤ 2 ^ 40 * a`. -/
theorem ruler_tie_variance_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce) (x : Port18) :
    rulerExp ce (fun z W =>
      if oppMatchEvent (wordGraph ce z W) x.1 then
        (tieProbAt ce z W x (opponents x.1).1 - s) ^ 2 +
          (tieProbAt ce z W x (opponents x.1).2 - s) ^ 2
      else 0) ≤ (2 : ℝ) ^ 40 * a := by
  set P := (opponents x.1).1
  set Q := (opponents x.1).2
  have hPQ : P < Q := (opponents_spec x.1).1
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  have hδa : (2 : ℝ) ^ 24 * a ^ 3 ≤ a := rulerParams_delta_le_a h.params
  let eF (z : ce.Env) (W : ActiveTuple ce z) : ℝ := tieProbAt ce z W x P
  let e'F (z : ce.Env) (W : ActiveTuple ce z) : ℝ := tieProbAt ce z W x Q
  have hee' := ruler_tie_cross_lower h x
  have hmism := tie_mismatch_le h x
  have he_mean : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      eF z W else 0) - s ^ 10 * s ^ 2| ≤ 25 * a := by
    have h1 := brU_select_approx h x 0 0
    have h2 := h.cuts.tieReport x
    have heq0 : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          eF z W else 0) =
        rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q ∧
          hasShiftMatching (wordGraph ce z W) P Q 0 then signProbAt ce z W x P 0 else 0) := by
      congr 1; funext z W
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2⟩]; rfl
      · rw [ite_eq_right hc, ite_eq_right (fun h0 => hc ⟨h0.1, h0.2⟩)]
    rw [heq0]
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1], by linarith only [hab1.1, hab2.2]⟩
  have hWx_mass : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      (1 : ℝ) else 0) - s ^ 10 * s| ≤ 2 * a := by
    have h1 := (ruler_graph_forcing h).2.1 P Q hPQ 0
    have h2 := h.cuts.mr P Q hPQ 0
    have hpi0 : pairWeightZ s 0 = s := ite_eq_left rfl
    rw [hpi0] at h2
    have heq0 : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          (1 : ℝ) else 0) =
        rulerExp ce (fun z W => if twoDisplay (wordGraph ce z W) P Q ∧
          hasShiftMatching (wordGraph ce z W) P Q 0 then 1 else 0) := by
      congr 1; funext z W
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hc.2⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h0 => hc ⟨h0.1, h0.2⟩)]
    rw [heq0]
    have hab1 := abs_le.1 h1; have hab2 := abs_le.1 h2
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1, hδa],
      by linarith only [hab1.1, hab2.2, hδa]⟩
  have he1e : s ^ 10 * (s ^ 2 * (1 - s)) - (24 * (2 : ℝ) ^ 24 + 2513) * a ≤
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        eF z W * (1 - eF z W) else 0) := by
    have hdiff : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (1 - eF z W) * e'F z W else 0) -
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          eF z W * (1 - eF z W) else 0) ≤
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          |eF z W - e'F z W| else 0) := by
      rw [← rulerExp_sub]
      refine rulerExp_mono ce ht fun z W => ?_
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
        have h1e : eF z W ∈ Set.Icc (0 : ℝ) 1 := signProbAt_mem_Icc ce htp z W x P 0
        have hsp : (1 - eF z W) * e'F z W - eF z W * (1 - eF z W) =
            (1 - eF z W) * (e'F z W - eF z W) := by ring
        rw [hsp]
        calc (1 - eF z W) * (e'F z W - eF z W)
            ≤ (1 - eF z W) * |e'F z W - eF z W| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [h1e.2])
          _ ≤ 1 * |e'F z W - eF z W| :=
              mul_le_mul_of_nonneg_right (by linarith only [h1e.1]) (abs_nonneg _)
          _ = |eF z W - e'F z W| := by rw [one_mul, abs_sub_comm]
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_self]
    linarith only [hee', hdiff, hmism]
  have he'1e' : s ^ 10 * (s ^ 2 * (1 - s)) - (24 * (2 : ℝ) ^ 24 + 2561) * a ≤
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        e'F z W * (1 - e'F z W) else 0) := by
    have hdiff : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        eF z W * (1 - eF z W) else 0) -
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          e'F z W * (1 - e'F z W) else 0) ≤
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          |eF z W - e'F z W| else 0) := by
      rw [← rulerExp_sub]
      refine rulerExp_mono ce ht fun z W => ?_
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1
      · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
        have h1e : eF z W ∈ Set.Icc (0 : ℝ) 1 := signProbAt_mem_Icc ce htp z W x P 0
        have h1e' : e'F z W ∈ Set.Icc (0 : ℝ) 1 := signProbAt_mem_Icc ce htp z W x Q 0
        have hsp : eF z W * (1 - eF z W) - e'F z W * (1 - e'F z W) =
            (eF z W - e'F z W) * (1 - eF z W - e'F z W) := by ring
        have hbd : |1 - eF z W - e'F z W| ≤ 1 := abs_le.2
          ⟨by linarith only [h1e.2, h1e'.2], by linarith only [h1e.1, h1e'.1]⟩
        rw [hsp]
        calc (eF z W - e'F z W) * (1 - eF z W - e'F z W)
            ≤ |(eF z W - e'F z W) * (1 - eF z W - e'F z W)| := le_abs_self _
          _ = |eF z W - e'F z W| * |1 - eF z W - e'F z W| := abs_mul _ _
          _ ≤ |eF z W - e'F z W| * 1 := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
          _ = |eF z W - e'F z W| := mul_one _
      · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc, sub_self]
    linarith only [he1e, hdiff, hmism]
  have he'_mean : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
      e'F z W else 0) - s ^ 10 * s ^ 2| ≤ 73 * a := by
    have hdiff : |rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        eF z W else 0) -
        rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
          e'F z W else 0)| ≤ 48 * a := by
      rw [← rulerExp_sub]
      refine (abs_rulerExp_le ce ht _).trans ?_
      refine (rulerExp_mono ce ht fun z W => ?_).trans hmism
      by_cases hc : oppMatchEvent (wordGraph ce z W) x.1 <;> simp [hc, eF, e'F, P, Q]
    have hab1 := abs_le.1 hdiff; have hab2 := abs_le.1 he_mean
    exact abs_le.2 ⟨by linarith only [hab1.2, hab2.1], by linarith only [hab1.1, hab2.2]⟩
  have hv1 := ruler_tie_sq_le_of_mean_and_quad h x eF hWx_mass he_mean he1e
  have hv2 := ruler_tie_sq_le_of_mean_and_quad h x e'F hWx_mass he'_mean he'1e'
  have hsum_v : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (eF z W - s) ^ 2 + (e'F z W - s) ^ 2 else 0) =
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (eF z W - s) ^ 2 else 0) +
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (e'F z W - s) ^ 2 else 0) := by
    rw [← rulerExp_add]; congr 1; funext z W; split_ifs <;> ring
  change rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
    (eF z W - s) ^ 2 + (e'F z W - s) ^ 2 else 0) ≤ _
  rw [hsum_v]
  have hcoef : (48 * (2 : ℝ) ^ 24 + 5176 : ℝ) ≤ (2 : ℝ) ^ 40 := by
    have h1 : (5176 : ℝ) ≤ (2 : ℝ) ^ 24 :=
      (by norm_num : (5176 : ℝ) ≤ (2 : ℝ) ^ 13).trans (pow_le_pow_right₀ (by norm_num) (by decide))
    have h2 : (49 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
    calc 48 * (2 : ℝ) ^ 24 + 5176 ≤ 48 * (2 : ℝ) ^ 24 + (2 : ℝ) ^ 24 := add_le_add le_rfl h1
      _ = 49 * (2 : ℝ) ^ 24 := by ring
      _ ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ 30 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 40 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hsum_le : rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (eF z W - s) ^ 2 else 0) +
      rulerExp ce (fun z W => if oppMatchEvent (wordGraph ce z W) x.1 then
        (e'F z W - s) ^ 2 else 0) ≤ (48 * (2 : ℝ) ^ 24 + 5176) * a := by
    linarith only [hv1, hv2]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoef h.params.a_pos.le)

end Percolation.SiteRuler
