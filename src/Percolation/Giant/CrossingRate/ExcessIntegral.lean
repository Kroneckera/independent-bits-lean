/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Percolation.Giant.CrossingRate.ExcessUpper
public import Percolation.Giant.CrossingRate.ScanBracket

/-!
# Integrating excess between consecutive atom counts

Freeze the threshold at the point of differentiation. The correction is a product with
one vanishing factor, so the only intensity derivative needed is that of the excess at a
fixed threshold. The mean value theorem bounds the endpoint cost. See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Between consecutive atom counts -/

open Finset MeasureTheory ProbabilityTheory Set

namespace Percolation.CrossingRate

/-- To prove an assertion stable under concatenation of intervals, it suffices to work
between consecutive integer values of a continuous level starting at a nonnegative value. -/
theorem induction_on_nat_levels {s : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ s a)
    (hc : ContinuousOn s (Icc a b)) {P : ℝ → ℝ → Prop}
    (join : ∀ l c u, a ≤ l → l ≤ c → c ≤ u → u ≤ b → P l c → P c u → P l u)
    (piece : ∀ l u, a ≤ l → l ≤ u → u ≤ b → ∀ m : ℕ, (m : ℝ) ≤ s l → s u ≤ m + 1 → P l u) :
    P a b := by
  suffices h : ∀ n : ℕ, ∀ u ∈ Icc a b, s u ≤ n → P a u from
    h _ _ (right_mem_Icc.mpr hab) (Nat.le_ceil _)
  intro n
  induction n with
  | zero =>
    intro u hu hs
    exact piece a u le_rfl hu.1 hu.2 0 (by simpa using ha)
      (hs.trans (le_add_of_nonneg_right zero_le_one))
  | succ n ih =>
    intro u hu hs
    rw [Nat.cast_succ] at hs
    rcases le_total (n : ℝ) (s a) with h | h
    · exact piece a u le_rfl hu.1 hu.2 n h hs
    rcases le_total (s u) (n : ℝ) with h' | h'
    · exact ih u hu h'
    obtain ⟨c, hcu, he⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right hu.2))
      (show (n : ℝ) ∈ Icc (s a) (s u) from ⟨h, h'⟩)
    exact join a c u le_rfl hcu.1 hcu.2 hu.2 (ih c ⟨hcu.1, hcu.2.trans hu.2⟩ he.le)
      (piece c u hcu.1 hcu.2 hu.2 n he.ge hs)

private theorem nat_threshold_iff {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (m : ℝ) (m + 1)) (y : ℕ) :
    s ≤ (y : ℝ) ↔ (m : ℝ) + 1 ≤ y := by
  refine ⟨fun h => ?_, hs.2.trans⟩
  have hmy : m < y := by exact_mod_cast hs.1.trans_le h
  exact_mod_cast Nat.succ_le_of_lt hmy

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

/-- Expected counts use the same threshold throughout a half-open unit interval. -/
theorem largeClusterCount_eq_of_mem_Ioc (G : Network V E) (r : E → ℝ) (v : ℝ) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (m : ℝ) (m + 1)) :
    largeClusterCount G r v s = largeClusterCount G r v (m + 1) := by
  unfold largeClusterCount
  exact congrArg (poissonExp v r) (funext fun k => sum_congr rfl fun q _ =>
    if_congr (nat_threshold_iff hs _) rfl rfl)

private theorem candidateRate_eq_of_mem_Ioc (G : Network V E) (r : E → ℝ) (v : ℝ) {m : ℕ}
    {s : ℝ} (hs : s ∈ Ioc (m : ℝ) (m + 1)) :
    candidateRate G r v s = candidateRate G r v (m + 1) := by
  classical
  unfold candidateRate
  refine congrArg (poissonExp v r) (funext fun k => sum_congr rfl fun P _ => ?_)
  refine if_congr ?_ rfl rfl
  induction P using Sym2.ind with
  | _ A B => simp only [Sym2.lift_mk, nat_threshold_iff hs]

/-- On a single unit interval the exact slope of the normalized excess is minus the
expected count at the upper threshold, divided by the total rate. -/
theorem excessAtoms_eq_add_level_shift (G : Network V E) (hr : ∀ e, 0 < r e) {v : ℝ}
    (hv : 0 < v) {m : ℕ} {s t : ℝ} (hs : s ∈ Icc (m : ℝ) (m + 1)) (hs₀ : 0 < s)
    (ht : t ∈ Icc (m : ℝ) (m + 1)) (ht₀ : 0 < t) :
    excessAtoms G r v t = excessAtoms G r v s +
      (s - t) * (largeClusterCount G r v (m + 1) / ∑ e, r e) := by
  have drop (x : ℝ) (hx : x ∈ Icc (m : ℝ) (m + 1)) (hx₀ : 0 < x) :
      excessAtoms G r v x - excessAtoms G r v (m + 1) =
        (∑ e, r e)⁻¹ * (((m : ℝ) + 1 - x) * largeClusterCount G r v (m + 1)) := by
    rw [excessAtoms_sub_eq_integral_largeClusterCount G hr hv hx₀ hx.2,
      intervalIntegral.integral_congr_Ioo_of_le hx.2 (g := fun _ => largeClusterCount G r v (m + 1))
        (fun y hy => largeClusterCount_eq_of_mem_Ioc G r v ⟨hx.1.trans_lt hy.1, hy.2.le⟩),
      intervalIntegral.integral_const, smul_eq_mul]
  rw [← sub_eq_iff_eq_add', ← sub_sub_sub_cancel_right _ _ (excessAtoms G r v (m + 1)),
    drop t ht ht₀, drop s hs hs₀]
  ring

/-- The large-cluster count is differentiable in the positive intensity variable. -/
theorem differentiableAt_largeClusterCount (G : Network V E) (hr : ∀ e, 0 ≤ r e) (s : ℝ)
    {v : ℝ} (hv : 0 < v) : DifferentiableAt ℝ (fun u => largeClusterCount G r u s) v := by
  classical
  unfold largeClusterCount
  refine (hasDerivAt_poissonExp hr ?_ hv).differentiableAt
  refine polyGrowth_of_bdd (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) fun k => ?_
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) fun q _ => ?_).trans ?_
  · split <;> simp
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Fintype.card_quotient_le _)

private theorem continuousAt_candidateRate (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (s : ℝ)
    {v : ℝ} (hv : 0 < v) : ContinuousAt (fun u => candidateRate G r u s) v := by
  classical
  unfold candidateRate
  refine (hasDerivAt_poissonExp hr ?_ hv).continuousAt
  refine polyGrowth_of_bdd (C := ∑ e, r e) (sum_nonneg fun e _ => hr e) fun k => ?_
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (hG.sum_crossingRate_le hr (G.conn (openOfCount k))))
  refine sum_le_sum fun P _ => ?_
  have hp := G.crossingRate_nonneg hr (G.conn (openOfCount k)) P
  split
  · exact (abs_of_nonneg hp).le
  · exact abs_zero.le.trans hp

/-- The moving threshold is strictly increasing for any nonzero cutoff. -/
theorem strictMono_atomLevel {h : ℝ} (hh : h ≠ 0) :
    StrictMono fun L : ℝ => h ^ 2 / Real.exp (-L) ^ 2 := by
  intro x y hxy
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hh) (by positivity)
    (pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) (Real.exp_pos _).le two_ne_zero)

/-- Differentiating the level with respect to log-scale doubles it. -/
theorem hasDerivAt_atomLevel (h x : ℝ) :
    HasDerivAt (fun L : ℝ => h ^ 2 / Real.exp (-L) ^ 2) (2 * (h ^ 2 / Real.exp (-x) ^ 2)) x := by
  refine ((hasDerivAt_const x (h ^ 2)).div (((hasDerivAt_neg x).exp).pow 2)
    (pow_ne_zero 2 (Real.exp_pos _).ne')).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem intervalIntegrable_moving_level {a b h : ℝ} (hab : a ≤ b) (F : ℝ → ℝ → ℝ)
    (hc : ∀ s, ContinuousOn (fun L => F L s) (Icc a b))
    (he : ∀ L (m : ℕ) s, s ∈ Ioc (m : ℝ) (m + 1) → F L s = F L (m + 1)) :
    IntervalIntegrable (fun L => F L (h ^ 2 / Real.exp (-L) ^ 2)) volume a b := by
  by_cases hh : h = 0
  · simpa [hh] using
      (hc 0).intervalIntegrable_of_Icc hab (μ := volume)
  have hm := strictMono_atomLevel hh
  refine induction_on_nat_levels (s := fun L : ℝ => h ^ 2 / Real.exp (-L) ^ 2) hab
    (by positivity) (fun x _ => (hasDerivAt_atomLevel h x).continuousAt.continuousWithinAt)
    (P := fun l u => IntervalIntegrable (fun L => F L (h ^ 2 / Real.exp (-L) ^ 2)) volume l u)
    (fun _ _ _ _ _ _ _ hl hu => hl.trans hu) ?_
  intro l u hal hlu hub m hl hu
  refine (((hc (m + 1)).mono (Icc_subset_Icc hal hub)).intervalIntegrable_of_Icc hlu).congr ?_
  intro L hL
  rw [uIoc_of_le hlu] at hL
  exact (he L m _ ⟨hl.trans_lt (hm hL.1), (hm.monotone hL.2).trans hu⟩).symm

/-- Integrability of the cluster count along a continuous positive intensity curve. -/
theorem intervalIntegrable_largeClusterCount (G : Network V E) (hr : ∀ e, 0 ≤ r e) {a b : ℝ}
    (hab : a ≤ b) {v : ℝ → ℝ} (hc : Continuous v) (hv : ∀ L ∈ Icc a b, 0 < v L) (h : ℝ) :
    IntervalIntegrable (fun L => largeClusterCount G r (v L) (h ^ 2 / Real.exp (-L) ^ 2))
      volume a b := by
  refine intervalIntegrable_moving_level hab (fun L s => largeClusterCount G r (v L) s)
    (fun s L hL => ?_) fun L _ _ hs => largeClusterCount_eq_of_mem_Ioc G r (v L) hs
  exact ((differentiableAt_largeClusterCount G hr s (hv L hL)).continuousAt.comp
    (hc.continuousAt (x := L))).continuousWithinAt

/-- The candidate rate divided by the thinned rate scale is integrable on each compact
positive log-scale interval, including for a vanishing cutoff. -/
theorem intervalIntegrable_candidateRate_div {G : Network V E} (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {h L₀ L₁ : ℝ} (hL0 : 0 < L₀) (hL01 : L₀ ≤ L₁) :
    IntervalIntegrable (fun L : ℝ =>
        candidateRate G r (1 - Real.exp (-L)) (h ^ 2 / Real.exp (-L) ^ 2) /
          (Real.exp (-L) * ∑ e, r e)) volume L₀ L₁ := by
  refine intervalIntegrable_moving_level hL01 (fun L s =>
    candidateRate G r (1 - Real.exp (-L)) s / (Real.exp (-L) * ∑ e, r e)) ?_ ?_
  · intro s L hL
    have hv := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hL0.trans_le hL.1)))
    have hd := continuousAt_candidateRate hG (fun e => (hr e).le) s hv
    exact ((hd.comp (f := fun x : ℝ => 1 - Real.exp (-x)) (x := L) (by fun_prop)).div
      (by fun_prop) (mul_pos (Real.exp_pos _) hM).ne').continuousWithinAt
  · intro L m s hs
    rw [candidateRate_eq_of_mem_Ioc G r _ hs]

end Percolation.CrossingRate

/-! ### Integrating the change in excess under thinning -/

open MeasureTheory ProbabilityTheory Set Real

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

private theorem excess_change_mem (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (ht' : t < 1)
    (hs : 1 ≤ h ^ 2 / t ^ 2) :
    excessAtoms G r 1 (h ^ 2 / t ^ 2) - excessAtoms G r (1 - t) (h ^ 2 / t ^ 2) ∈
      Icc 0 (t + h) := by
  let f (u : ℝ) := excessAtoms G r u (h ^ 2 / t ^ 2)
  have hd (u : ℝ) (hu : u ∈ Icc (1 - t) 1) :
      DifferentiableAt ℝ f u ∧ deriv f u ∈ Icc 0 (1 + √(h ^ 2 / t ^ 2)) := by
    have hu₀ := (sub_pos.mpr ht').trans_le hu.1
    obtain ⟨d, hder, hlo, hhi⟩ := hasDerivAt_excessAtoms_bounds G hG hG2 hr hM hs hu₀ hu.2
    refine ⟨hder.differentiableAt, ?_⟩
    rw [show deriv f u = d from hder.deriv]
    exact ⟨(div_nonneg (mul_nonneg (zero_le_one.trans hs)
      (candidateRate_nonneg G (fun e => (hr e).le) hu₀.le _)) hM.le).trans hlo, hhi⟩
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f (sub_lt_self 1 ht)
    (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).1.differentiableWithinAt)
  rw [sub_sub_cancel] at he
  change f 1 - f (1 - t) ∈ _
  rw [← (eq_div_iff ht.ne').mp he]
  have hb := (hd c (Ioo_subset_Icc_self hc)).2
  refine ⟨mul_nonneg hb.1 ht.le, (mul_le_mul_of_nonneg_right hb.2 ht.le).trans_eq ?_⟩
  rw [add_mul, one_mul, ← div_pow, sqrt_sq (div_nonneg hh.le ht.le), div_mul_cancel₀ _ ht.ne']

private noncomputable def excessGap (G : Network V E) (r : E → ℝ) (h L : ℝ) : ℝ :=
  excessAtoms G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) - excessAtoms G r 1 (h ^ 2 / exp (-L) ^ 2)

private noncomputable def levelCost (G : Network V E) (r : E → ℝ) (h L : ℝ) : ℝ :=
  2 / exp (-L) ^ 2 * (largeClusterCount G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) -
    largeClusterCount G r 1 (h ^ 2 / exp (-L) ^ 2)) / (∑ e, r e)

private noncomputable def candidateDensity (G : Network V E) (r : E → ℝ) (h L : ℝ) : ℝ :=
  candidateRate G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) / (exp (-L) * ∑ e, r e)

private theorem intervalIntegrable_levelCost (G : Network V E) (hr : ∀ e, 0 ≤ r e)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : ℝ) :
    IntervalIntegrable (levelCost G r h) volume a b := by
  have h₁ := intervalIntegrable_largeClusterCount G hr hab (v := fun L => 1 - exp (-L))
    (by fun_prop) (fun _ hx => sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (ha.trans_le hx.1)))) h
  have h₂ := intervalIntegrable_largeClusterCount G hr hab (v := fun _ => 1)
    continuous_const (fun _ _ => one_pos) h
  have hc : Continuous (fun L : ℝ => 2 / exp (-L) ^ 2) :=
    continuous_const.div (by fun_prop) fun L => pow_ne_zero 2 (exp_pos _).ne'
  exact ((h₁.sub h₂).continuousOn_mul hc.continuousOn).div_const _

private theorem hasDerivWithinAt_excessGap (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {h l u : ℝ} {m : ℕ} (hl : 0 < l)
    (hs : ∀ L ∈ Icc l u, 1 ≤ h ^ 2 / exp (-L) ^ 2 ∧
      h ^ 2 / exp (-L) ^ 2 ∈ Icc (m : ℝ) (m + 1)) {x : ℝ} (hx : x ∈ Icc l u) :
    ∃ d, HasDerivWithinAt (excessGap G r h) d (Icc l u) x ∧
      ((m : ℝ) < h ^ 2 / exp (-x) ^ 2 →
        h ^ 2 * (candidateDensity G r h x - levelCost G r h x) ≤ d) := by
  let v (L : ℝ) := 1 - exp (-L)
  let s (L : ℝ) := h ^ 2 / exp (-L) ^ 2
  let B (L : ℝ) := (largeClusterCount G r (v L) (m + 1) - largeClusterCount G r 1 (m + 1)) /
    (∑ e, r e)
  have hv (L : ℝ) (hL : L ∈ Icc l u) : 0 < v L :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hl.trans_le hL.1)))
  have hv' : HasDerivAt v (exp (-x)) x := by
    simpa only [v, mul_neg_one, neg_neg] using ((hasDerivAt_neg x).exp).const_sub 1
  have hB : DifferentiableAt ℝ B x :=
    (((differentiableAt_largeClusterCount G (fun e => (hr e).le) (m + 1) (hv x hx)).comp x
        hv'.differentiableAt).sub_const _).div_const _
  obtain ⟨d, hd, hlo, -⟩ := hasDerivAt_excessAtoms_bounds G hG hG2 hr hM (hs x hx).1
    (hv x hx) (sub_le_self _ (exp_pos _).le)
  refine ⟨d * exp (-x) - 2 * s x * B x, ?_, ?_⟩
  · have hprod := ((hasDerivAt_atomLevel h x).const_sub (s x)).mul hB.hasDerivAt
    have hsum := ((hd.comp x hv').sub_const (excessAtoms G r 1 (s x))).add hprod
    refine (hsum.congr_deriv ?_).hasDerivWithinAt.congr_of_mem ?_ hx
    · change _ + (-(2 * s x) * B x + (s x - s x) * deriv B x) = _
      rw [sub_self, zero_mul, add_zero, neg_mul, sub_eq_add_neg]
    · intro L hL
      have shift := fun {w : ℝ} (hw : 0 < w) => excessAtoms_eq_add_level_shift G hr hw
        (hs x hx).2 (one_pos.trans_le (hs x hx).1) (hs L hL).2 (one_pos.trans_le (hs L hL).1)
      change excessAtoms G r (v L) (s L) - excessAtoms G r 1 (s L) =
        excessAtoms G r (v L) (s x) - excessAtoms G r 1 (s x) + (s x - s L) * B L
      rw [shift (hv L hL), shift one_pos]
      unfold B s
      ring
  · intro hx'
    have H : s x ∈ Ioc (m : ℝ) (m + 1) := ⟨hx', (hs x hx).2.2⟩
    have hcost : h ^ 2 * levelCost G r h x = 2 * s x * B x := by
      unfold levelCost B v s
      rw [largeClusterCount_eq_of_mem_Ioc G r _ H, largeClusterCount_eq_of_mem_Ioc G r 1 H]
      ring
    rw [mul_sub, hcost]
    refine sub_le_sub ?_ le_rfl
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hlo (exp_pos _).le)
    unfold candidateDensity v
    field_simp

private theorem integral_le_gap_change (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {h a b : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hab : a ≤ b) (hs : 1 ≤ h ^ 2 / exp (-a) ^ 2) :
    (∫ L in a..b, h ^ 2 * (candidateDensity G r h L - levelCost G r h L)) ≤
      excessGap G r h b - excessGap G r h a := by
  let F (L : ℝ) := h ^ 2 * (candidateDensity G r h L - levelCost G r h L)
  let s (L : ℝ) := h ^ 2 / exp (-L) ^ 2
  have hm : StrictMono s := strictMono_atomLevel hh.ne'
  have hi (l u : ℝ) (hl : a ≤ l) (hlu : l ≤ u) : IntervalIntegrable F volume l u :=
    ((intervalIntegrable_candidateRate_div hG hr hM (h := h) (ha.trans_le hl) hlu).sub
      (intervalIntegrable_levelCost G (fun e => (hr e).le) (ha.trans_le hl) hlu h)).const_mul _
  refine induction_on_nat_levels (s := s) hab (zero_le_one.trans hs)
    (fun x _ => (hasDerivAt_atomLevel h x).continuousAt.continuousWithinAt)
    (P := fun l u => (∫ L in l..u, F L) ≤ excessGap G r h u - excessGap G r h l) ?_ ?_
  · intro l c u hl hlc hcu _ h₁ h₂
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi l c hl hlc)
      (hi c u (hl.trans hlc) hcu)]
    exact (add_le_add h₁ h₂).trans_eq (by abel)
  · intro l u hl hlu _ m hml hmu
    have hp (L : ℝ) (hL : L ∈ Icc l u) : 1 ≤ s L ∧ s L ∈ Icc (m : ℝ) (m + 1) :=
      ⟨hs.trans (hm.monotone (hl.trans hL.1)), hml.trans (hm.monotone hL.1),
       (hm.monotone hL.2).trans hmu⟩
    choose! d hd using fun x hx => hasDerivWithinAt_excessGap hG hG2 hr hM (ha.trans_le hl) hp
      (x := x) hx
    have hD (x : ℝ) (hx : x ∈ Ioo l u) := hd x (Ioo_subset_Icc_self hx)
    exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hlu
      (fun x hx => (hd x hx).1.continuousWithinAt)
      (fun x hx => ((hD x hx).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlu).mp (hi l u hl hlu))
      (fun x hx => (hD x hx).2 (hml.trans_lt (hm hx.1)))

/-- The integrated normalized candidate rate is bounded by the endpoint cost and the
integrated change in large-cluster counts. -/
theorem candidate_integral_le_excess (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) {h a b : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hab : a ≤ b) (hs : 1 ≤ h ^ 2 / exp (-a) ^ 2) :
    (∫ L in a..b, candidateRate G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) /
        (exp (-L) * ∑ e, r e)) ≤ (exp (-a) + h) / h ^ 2 +
      ∫ L in a..b, 2 / exp (-L) ^ 2 * (largeClusterCount G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) -
        largeClusterCount G r 1 (h ^ 2 / exp (-L) ^ 2)) / (∑ e, r e) := by
  have h₀ := excess_change_mem hG hG2 hr hM hh (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)) hs
  have h₁ := excess_change_mem hG hG2 hr hM hh (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha.trans_le hab)))
    (hs.trans ((strictMono_atomLevel hh.ne').monotone hab))
  have hftc := integral_le_gap_change hG hG2 hr hM hh ha hab hs
  have hi : IntervalIntegrable (candidateDensity G r h) volume a b :=
    intervalIntegrable_candidateRate_div hG hr hM ha hab
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi
    (intervalIntegrable_levelCost G (fun e => (hr e).le) ha hab h)] at hftc
  rw [← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos hh), mul_comm]
  refine hftc.trans ?_
  unfold excessGap
  exact (sub_le_sub (sub_nonpos.mpr (sub_nonneg.mp h₁.1)) le_rfl).trans
    (by rw [zero_sub, neg_sub]; exact h₀.2)

end Percolation.CrossingRate
