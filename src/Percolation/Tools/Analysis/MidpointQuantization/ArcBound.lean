/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Analysis.MidpointQuantization.Defs

/-!
# Energy of a single arc

Integrate the ideal speed between consecutive jumps. A polynomial antiderivative gives a
nonnegative lower bound, with a penalty for the unused part of the arc.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped Topology

namespace Percolation

/-- The ideal arc antiderivative `G(H, h, τ) = H² τ - (H / 3) τ³ + τ⁵ / 20 - (2 h² / 45) τ³ +
(h⁴ / 45) τ`. -/
noncomputable def arcAntideriv (H h τ : ℝ) : ℝ :=
  H ^ 2 * τ - H / 3 * τ ^ 3 + τ ^ 5 / 20 - 2 * h ^ 2 / 45 * τ ^ 3 + h ^ 4 / 45 * τ

/-- Exact factored evaluation of `arcAntideriv` at `d`. -/
theorem arcAntideriv_eq_factored (H h d : ℝ) :
    arcAntideriv H h d = d * ((H - d ^ 2 / 6) ^ 2 + (d ^ 2 - h ^ 2) ^ 2 / 45) := by
  unfold arcAntideriv
  ring

/-- Pointwise derivative inequality for the arc antiderivative: for `0 ≤ w ≤ τ` (`τ > 0`),
`((H - τ² / 2)² - (2 h² / 15) τ²) * (w / τ) + h⁴ / 45 ≤
(H - τ² / 2)² - (2 h² / 15) w² + h⁴ / 45`. -/
theorem arcAntideriv_pointwise_le {H h w τ : ℝ} (hw : 0 ≤ w) (hτ : 0 < τ) (hwτ : w ≤ τ) :
    ((H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * τ ^ 2) * (w / τ) + h ^ 4 / 45 ≤
      (H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * w ^ 2 + h ^ 4 / 45 := by
  have h1 : 0 ≤ (H - τ ^ 2 / 2) ^ 2 * (1 - w / τ) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 ((div_le_one hτ).2 hwτ))
  have h2 : 0 ≤ 2 * h ^ 2 / 15 * w * (τ - w) :=
    mul_nonneg (mul_nonneg (by positivity) hw) (sub_nonneg.2 hwτ)
  have hdiff : ((H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * w ^ 2 + h ^ 4 / 45) -
      (((H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * τ ^ 2) * (w / τ) + h ^ 4 / 45) =
      (H - τ ^ 2 / 2) ^ 2 * (1 - w / τ) + 2 * h ^ 2 / 15 * w * (τ - w) := by
    field_simp [hτ.ne']
    ring
  linarith
/-- A piecewise-linear speed `w : ℝ → ℝ` on `[0, l]` with slope `+1` between finitely many
knots `0 = t 0 < t 1 < … < t m = l`, starting at `0`, with only downward jumps. -/
def IsArcSpeed (l : ℝ) (w : ℝ → ℝ) : Prop :=
  0 < l ∧ ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (w₀ : Fin m → ℝ),
    t 0 = 0 ∧ t (Fin.last m) = l ∧ StrictMono t ∧
    (∀ j : Fin m, 0 ≤ w₀ j) ∧
    (∀ j : Fin m, ∀ x ∈ Ioo (t j.castSucc) (t j.succ), w x = w₀ j + (x - t j.castSucc)) ∧
    (∀ h0 : 0 < m, w₀ ⟨0, h0⟩ = 0) ∧
    (∀ j : Fin m, ∀ hj : j.val + 1 < m,
      w₀ ⟨j.val + 1, hj⟩ ≤ w₀ j + (t j.succ - t j.castSucc))

/-- An interval integral over a degenerate interval is integrable. -/
private theorem arcSpeed_intervalIntegrable_self (f : ℝ → ℝ) (c : ℝ) :
    IntervalIntegrable f volume c c :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl).2 (by simp)

/-- On one piece `[a, b]` of a piecewise-linear speed `w x = s + (x - a)` with `s ≤ a`, the speed
is interval integrable, its primitive from `a` is `s (x - a) + (x - a)² / 2`, and
`∫_a^b |x - w x| = (b² - a²) / 2 - ∫_a^b w`. -/
private theorem arcSpeed_piece {a b s : ℝ} {w : ℝ → ℝ} (hab : a ≤ b) (hsa : s ≤ a)
    (hw : ∀ x ∈ Ioo a b, w x = s + (x - a)) :
    IntervalIntegrable w volume a b ∧
      (∀ x ∈ Icc a b, ∫ y in a..x, w y = s * (x - a) + (x - a) ^ 2 / 2) ∧
      ∫ x in a..b, |x - w x| = (b ^ 2 - a ^ 2) / 2 - ∫ x in a..b, w x := by
  have hb : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ b := by
    rw [ae_iff]
    simp
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioc a b → w y = s + (y - a) := by
    filter_upwards [hb] with y hyb hy
    exact hw y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩
  have hlin : IntegrableOn (fun y : ℝ => s + (y - a)) (Ioc a b) :=
    ((by fun_prop : Continuous fun y : ℝ => s + (y - a)).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint : IntervalIntegrable w volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine hlin.congr_fun_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2 hae] with y hy
    exact hy.symm
  have hform : ∀ x ∈ Icc a b, ∫ y in a..x, w y = s * (x - a) + (x - a) ^ 2 / 2 := by
    intro x hx
    have hcongr : ∫ y in a..x, w y = ∫ y in a..x, (s + (y - a)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hb] with y hyb hy
      rw [uIoc_of_le hx.1] at hy
      exact hw y ⟨hy.1, lt_of_le_of_ne (hy.2.trans hx.2) hyb⟩
    have hsplit : ∫ y in a..x, (s + (y - a)) = ∫ y in a..x, ((s - a) + y) := by
      congr 1
      funext y
      ring
    have i1 : IntervalIntegrable (fun _ : ℝ => s - a) volume a x :=
      continuous_const.intervalIntegrable a x
    have i2 : IntervalIntegrable (fun y : ℝ => y) volume a x :=
      continuous_id.intervalIntegrable a x
    rw [hcongr, hsplit, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const,
      integral_id, smul_eq_mul]
    ring
  refine ⟨hint, hform, ?_⟩
  have hc : ∫ x in a..b, |x - w x| = ∫ x in a..b, (x - w x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hb] with y hyb hy
    rw [uIoc_of_le hab] at hy
    have hyI : y ∈ Ioo a b := ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩
    rw [hw y hyI]
    exact abs_of_nonneg (by linarith only [hsa])
  have hid : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [hc, intervalIntegral.integral_sub hid hint, integral_id]

/-- Energy bound on one piece `[a, b]` of an arc speed. If `W x = Wa + s (x - a) + (x - a)² / 2`
on `[a, b]`, the speed is `w x = s + (x - a)` on `(a, b)`, and `s² ≤ 2 Wa`, then the primitive
`x ↦ G(√(2 W x)) + (h⁴ / 45) (x - √(2 W x))`, with `G = arcAntideriv H h`, grows by at most the
integral of `(H - W x)² - (2 h² / 15) w(x)² + h⁴ / 45` over `[a, b]`. -/
private theorem arcSpeed_piece_energy {a b s Wa H h : ℝ} {W w : ℝ → ℝ} (hab : a < b)
    (hs : 0 ≤ s) (hsW : s ^ 2 ≤ 2 * Wa)
    (hW : ∀ x ∈ Icc a b, W x = Wa + (s * (x - a) + (x - a) ^ 2 / 2))
    (hw : ∀ x ∈ Ioo a b, w x = s + (x - a)) :
    IntervalIntegrable (fun x => (H - W x) ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45)
        volume a b ∧
      arcAntideriv H h (√(2 * W b)) + h ^ 4 / 45 * (b - √(2 * W b)) -
          (arcAntideriv H h (√(2 * W a)) + h ^ 4 / 45 * (a - √(2 * W a))) ≤
        ∫ x in a..b, ((H - W x) ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) := by
  have hWa : 0 ≤ Wa := by linarith only [hsW, sq_nonneg s]
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → ℝ, P = fun x => Wa + (s * (x - a) + (x - a) ^ 2 / 2) :=
    ⟨_, rfl⟩
  have hPx : ∀ x, P x = Wa + (s * (x - a) + (x - a) ^ 2 / 2) := fun x => congrFun hPdef x
  have hPc : Continuous P := by
    rw [hPdef]
    fun_prop
  have hPpos : ∀ x, a < x → 0 < 2 * P x := by
    intro x hx
    have h1 : 0 < x - a := sub_pos.2 hx
    rw [hPx x]
    linarith only [hWa, mul_nonneg hs h1.le, pow_pos h1 2]
  have hPd : ∀ x, HasDerivAt P (s + (x - a)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id' x).sub_const a
    have h2 := ((h1.const_mul s).add ((h1.pow 2).div_const 2)).const_add Wa
    rw [hPdef]
    refine h2.congr_deriv ?_
    norm_num
  have hGd : ∀ τ : ℝ, HasDerivAt (arcAntideriv H h)
      (H ^ 2 - H * τ ^ 2 + τ ^ 4 / 4 - 2 * h ^ 2 / 15 * τ ^ 2 + h ^ 4 / 45) τ := by
    intro τ
    have h1 := ((((hasDerivAt_id' τ).const_mul (H ^ 2)).sub
      ((hasDerivAt_pow 3 τ).const_mul (H / 3))).add
      ((hasDerivAt_pow 5 τ).div_const 20)).sub
      ((hasDerivAt_pow 3 τ).const_mul (2 * h ^ 2 / 45))
    have h2 := h1.add ((hasDerivAt_id' τ).const_mul (h ^ 4 / 45))
    have hfun : arcAntideriv H h = fun y => H ^ 2 * y - H / 3 * y ^ 3 + y ^ 5 / 20 -
        2 * h ^ 2 / 45 * y ^ 3 + h ^ 4 / 45 * y := rfl
    rw [hfun]
    refine h2.congr_deriv ?_
    norm_num
    ring
  have hGc : Continuous (arcAntideriv H h) := by
    unfold arcAntideriv
    fun_prop
  obtain ⟨Φp, hΦdef⟩ : ∃ Φp : ℝ → ℝ, Φp = fun y =>
      arcAntideriv H h (√(2 * P y)) + h ^ 4 / 45 * (y - √(2 * P y)) := ⟨_, rfl⟩
  have hΦc : Continuous Φp := by
    rw [hΦdef]
    fun_prop
  obtain ⟨gp, hgpdef⟩ : ∃ gp : ℝ → ℝ, gp = fun x =>
      (H - P x) ^ 2 - 2 * h ^ 2 / 15 * (s + (x - a)) ^ 2 + h ^ 4 / 45 := ⟨_, rfl⟩
  have hgpc : Continuous gp := by
    rw [hgpdef]
    fun_prop
  have hgpx : ∀ x, gp x = (H - P x) ^ 2 - 2 * h ^ 2 / 15 * (s + (x - a)) ^ 2 + h ^ 4 / 45 :=
    fun x => congrFun hgpdef x
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ x, a < x → HasDerivAt Φp (D x) x ∧ D x ≤ gp x := by
    refine ⟨fun x => (H ^ 2 - H * √(2 * P x) ^ 2 + √(2 * P x) ^ 4 / 4 -
        2 * h ^ 2 / 15 * √(2 * P x) ^ 2 + h ^ 4 / 45) *
          (2 * (s + (x - a)) / (2 * √(2 * P x))) +
        h ^ 4 / 45 * (1 - 2 * (s + (x - a)) / (2 * √(2 * P x))), ?_⟩
    intro x hx
    refine ⟨?_, ?_⟩
    · have hτ : HasDerivAt (fun y => √(2 * P y)) (2 * (s + (x - a)) / (2 * √(2 * P x))) x :=
        ((hPd x).const_mul 2).sqrt (hPpos x hx).ne'
      have hfin := ((hGd (√(2 * P x))).comp x hτ).add
        (((hasDerivAt_id' x).sub hτ).const_mul (h ^ 4 / 45))
      rw [hΦdef]
      exact hfin
    · beta_reduce
      obtain ⟨τ, hτdef⟩ : ∃ τ, √(2 * P x) = τ := ⟨_, rfl⟩
      have hq : 0 < s + (x - a) := by
        have h1 := sub_pos.2 hx
        linarith only [h1, hs]
      have hτpos : 0 < τ := by
        rw [← hτdef]
        exact Real.sqrt_pos.2 (hPpos x hx)
      have hτsq : τ ^ 2 = 2 * P x := by
        rw [← hτdef]
        exact Real.sq_sqrt (hPpos x hx).le
      have hqτ : s + (x - a) ≤ τ := by
        rw [← hτdef, Real.le_sqrt' hq, hPx x]
        linarith only [hsW]
      have key := arcAntideriv_pointwise_le (H := H) (h := h) (w := s + (x - a)) (τ := τ)
        hq.le hτpos hqτ
      have hPτ : P x = τ ^ 2 / 2 := by
        rw [hτsq]
        ring
      rw [hτdef, hgpx, hPτ]
      calc _ = ((H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * τ ^ 2) * ((s + (x - a)) / τ) +
            h ^ 4 / 45 := by ring
        _ ≤ (H - τ ^ 2 / 2) ^ 2 - 2 * h ^ 2 / 15 * (s + (x - a)) ^ 2 + h ^ 4 / 45 := key
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
    rw [ae_iff]
    simp
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc a b →
      (H - W x) ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45 = gp x := by
    filter_upwards [hb] with x hxb hx
    have hxI : x ∈ Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    rw [hgpx, hW x (Ioo_subset_Icc_self hxI), hw x hxI, hPx x]
  have hint_eq : ∫ x in a..b, ((H - W x) ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) =
      ∫ x in a..b, gp x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx hI
    rw [uIoc_of_le hab.le] at hI
    exact hx hI
  have hgI : IntegrableOn gp (Ioc a b) :=
    hgpc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_int : IntervalIntegrable (fun x => (H - W x) ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 +
      h ^ 4 / 45) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    refine hgI.congr_fun_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2 hae] with x hx
    exact hx.symm
  have hWa' : W a = P a := by
    rw [hPx a]
    exact hW a ⟨le_rfl, hab.le⟩
  have hWb' : W b = P b := by
    rw [hPx b]
    exact hW b ⟨hab.le, le_rfl⟩
  have hΦa : Φp a = arcAntideriv H h (√(2 * W a)) + h ^ 4 / 45 * (a - √(2 * W a)) := by
    rw [hΦdef, hWa']
  have hΦb : Φp b = arcAntideriv H h (√(2 * W b)) + h ^ 4 / 45 * (b - √(2 * W b)) := by
    rw [hΦdef, hWb']
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, F = fun y => Φp y - ∫ z in a..y, gp z := ⟨_, rfl⟩
  have hIc : Continuous (fun y : ℝ => ∫ z in a..y, gp z) :=
    continuous_iff_continuousAt.2 fun y =>
      (hgpc.integral_hasStrictDerivAt a y).hasDerivAt.continuousAt
  have hFc : Continuous F := by
    rw [hFdef]
    exact hΦc.sub hIc
  have hFd : ∀ x, a < x → HasDerivAt F (D x - gp x) x := by
    intro x hx
    rw [hFdef]
    exact (hD x hx).1.sub (hgpc.integral_hasStrictDerivAt a x).hasDerivAt
  have hFdiff : DifferentiableOn ℝ F (interior (Icc a b)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hFd x hx.1).differentiableAt.differentiableWithinAt
  have hFnp : ∀ x ∈ interior (Icc a b), deriv F x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    rw [(hFd x hx.1).deriv]
    linarith only [(hD x hx.1).2]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hFc.continuousOn hFdiff hFnp
  have hFba : F b ≤ F a := hanti (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  rw [hFdef] at hFba
  simp only [intervalIntegral.integral_same, sub_zero] at hFba
  refine ⟨hint_int, ?_⟩
  rw [hint_eq]
  linarith only [hFba, hΦa, hΦb]

/-- The accumulated mass after one piece of length `d` at speed `s` stays nonnegative. -/
private theorem arcSpeed_mass_nonneg {X s d : ℝ} (hX : 0 ≤ X) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    0 ≤ X + (s * d + d ^ 2 / 2) :=
  add_nonneg hX (add_nonneg (mul_nonneg hs hd) (by positivity))

/-- Doubled accumulated mass after one piece `[a, b]` at speed `s ≤ a` stays below `b²`. -/
private theorem arcSpeed_mass_le {X a b s : ℝ} (hX : 2 * X ≤ a ^ 2) (hsa : s ≤ a) (hab : a ≤ b) :
    2 * (X + (s * (b - a) + (b - a) ^ 2 / 2)) ≤ b ^ 2 := by
  have h1 : s * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right hsa (sub_nonneg.2 hab)
  linarith only [hX, h1]

/-- Squared next speed `v ≤ c + δ` is bounded by twice the next accumulated mass `B`. -/
private theorem arcSpeed_next_sq_le {v c δ X B : ℝ} (hv : 0 ≤ v) (hle : v ≤ c + δ)
    (hcX : c ^ 2 ≤ 2 * X) (hB : B = X + (c * δ + δ ^ 2 / 2)) : v ^ 2 ≤ 2 * B := by
  have h1 : 0 ≤ v * (c + δ - v) := mul_nonneg hv (sub_nonneg.2 hle)
  have h2 : 0 ≤ (c + δ - v) * (c + δ - v) := mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hle)
  subst hB
  linarith only [h1, h2, hcX]

/-- **Single-arc energy lower bound (telescoping FTC).** For any `IsArcSpeed l w`, height `H`,
and any real parameter `h`, letting `u x := H - ∫ y in (0 : ℝ)..x, w y` and
`d := √(2 * ∫ y in (0 : ℝ)..l, w y)`:
1. `0 ≤ d`, `d ≤ l`, and `d ^ 2 = 2 * ∫ y in (0 : ℝ)..l, w y`;
2. `∫ x in (0 : ℝ)..l, |x - w x| = (l ^ 2 - d ^ 2) / 2`;
3. `d * ((H - d ^ 2 / 6) ^ 2 + (d ^ 2 - h ^ 2) ^ 2 / 45) + h ^ 4 / 45 * (l - d) ≤
    ∫ x in (0 : ℝ)..l, (u x ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45)`. -/
theorem single_arc_energy_bound {l H h : ℝ} {w : ℝ → ℝ} (hw : IsArcSpeed l w) :
    let u := fun x => H - ∫ y in (0 : ℝ)..x, w y
    let d := √(2 * ∫ y in (0 : ℝ)..l, w y)
    0 ≤ d ∧ d ≤ l ∧ d ^ 2 = 2 * ∫ y in (0 : ℝ)..l, w y ∧
    ∫ x in (0 : ℝ)..l, |x - w x| = (l ^ 2 - d ^ 2) / 2 ∧
    d * ((H - d ^ 2 / 6) ^ 2 + (d ^ 2 - h ^ 2) ^ 2 / 45) + h ^ 4 / 45 * (l - d) ≤
      ∫ x in (0 : ℝ)..l, (u x ^ 2 - 2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) := by
  intro u d
  obtain ⟨hl, m, t, w₀, ht0, htl, hmono, hw0, hpiece, hw00, hstep⟩ := hw
  have key : ∀ i : Fin (m + 1),
      IntervalIntegrable w volume 0 (t i) ∧
      IntervalIntegrable (fun x => (H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
        2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) volume 0 (t i) ∧
      arcAntideriv H h (√(2 * ∫ y in (0 : ℝ)..t i, w y)) +
          h ^ 4 / 45 * (t i - √(2 * ∫ y in (0 : ℝ)..t i, w y)) ≤
        ∫ x in (0 : ℝ)..t i, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
          2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) ∧
      0 ≤ ∫ y in (0 : ℝ)..t i, w y ∧
      2 * ∫ y in (0 : ℝ)..t i, w y ≤ t i ^ 2 ∧
      ∫ x in (0 : ℝ)..t i, |x - w x| = t i ^ 2 / 2 - ∫ y in (0 : ℝ)..t i, w y ∧
      ∀ hi : i.val < m, w₀ ⟨i.val, hi⟩ ≤ t i ∧
        w₀ ⟨i.val, hi⟩ ^ 2 ≤ 2 * ∫ y in (0 : ℝ)..t i, w y := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [ht0]
      refine ⟨arcSpeed_intervalIntegrable_self _ _, arcSpeed_intervalIntegrable_self _ _,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp [arcAntideriv]
      · simp
      · simp
      · simp
      · intro hi
        have hi0 : 0 < m := by simpa using hi
        have hfin : (⟨(0 : Fin (m + 1)).val, hi⟩ : Fin m) = ⟨0, hi0⟩ := Fin.ext (by simp)
        rw [hfin, hw00 hi0]
        simp
    | succ i ih =>
      obtain ⟨hWa_int, hga_int, hΦa, hWa0, hWa2, habs_a, hinv⟩ := ih
      have hsa : w₀ i ≤ t i.castSucc := (hinv i.isLt).1
      have hsW : w₀ i ^ 2 ≤ 2 * ∫ y in (0 : ℝ)..t i.castSucc, w y := (hinv i.isLt).2
      have hs0 : 0 ≤ w₀ i := hw0 i
      have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      have hab : t i.castSucc < t i.succ := hmono hlt
      obtain ⟨hint, hform, habs⟩ := arcSpeed_piece hab.le hsa (hpiece i)
      have hWx : ∀ x ∈ Icc (t i.castSucc) (t i.succ), ∫ y in (0 : ℝ)..x, w y =
          (∫ y in (0 : ℝ)..t i.castSucc, w y) +
            (w₀ i * (x - t i.castSucc) + (x - t i.castSucc) ^ 2 / 2) := by
        intro x hx
        have hax : IntervalIntegrable w volume (t i.castSucc) x :=
          hint.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [uIcc_of_le hab.le]; exact hx))
        rw [← intervalIntegral.integral_add_adjacent_intervals hWa_int hax, hform x hx]
      have hWb : ∫ y in (0 : ℝ)..t i.succ, w y = (∫ y in (0 : ℝ)..t i.castSucc, w y) +
          (w₀ i * (t i.succ - t i.castSucc) + (t i.succ - t i.castSucc) ^ 2 / 2) :=
        hWx (t i.succ) ⟨hab.le, le_rfl⟩
      have hint_b : IntervalIntegrable w volume 0 (t i.succ) := hWa_int.trans hint
      obtain ⟨hgint0, hEn0⟩ := arcSpeed_piece_energy (H := H) (h := h)
        (W := fun x => ∫ y in (0 : ℝ)..x, w y) (w := w) hab (hw0 i) hsW hWx (hpiece i)
      have hgint : IntervalIntegrable (fun x => (H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
          2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) volume (t i.castSucc) (t i.succ) := hgint0
      have hEn : arcAntideriv H h (√(2 * ∫ y in (0 : ℝ)..t i.succ, w y)) +
          h ^ 4 / 45 * (t i.succ - √(2 * ∫ y in (0 : ℝ)..t i.succ, w y)) -
          (arcAntideriv H h (√(2 * ∫ y in (0 : ℝ)..t i.castSucc, w y)) +
            h ^ 4 / 45 * (t i.castSucc - √(2 * ∫ y in (0 : ℝ)..t i.castSucc, w y))) ≤
          ∫ x in t i.castSucc..t i.succ, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
            2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) := hEn0
      have hg_split : ∫ x in (0 : ℝ)..t i.succ, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
          2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) =
          (∫ x in (0 : ℝ)..t i.castSucc, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
            2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45)) +
          ∫ x in t i.castSucc..t i.succ, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
            2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) := by
        rw [intervalIntegral.integral_add_adjacent_intervals hga_int hgint]
      have hWb0 : 0 ≤ ∫ y in (0 : ℝ)..t i.succ, w y := by
        rw [hWb]
        exact arcSpeed_mass_nonneg hWa0 hs0 (sub_nonneg.2 hab.le)
      have hWb2 : 2 * ∫ y in (0 : ℝ)..t i.succ, w y ≤ t i.succ ^ 2 := by
        rw [hWb]
        exact arcSpeed_mass_le hWa2 hsa hab.le
      have habs_b : ∫ x in (0 : ℝ)..t i.succ, |x - w x| =
          t i.succ ^ 2 / 2 - ∫ y in (0 : ℝ)..t i.succ, w y := by
        have hXa : IntervalIntegrable (fun x : ℝ => x) volume 0 (t i.castSucc) :=
          continuous_id.intervalIntegrable _ _
        have hXb : IntervalIntegrable (fun x : ℝ => x) volume (t i.castSucc) (t i.succ) :=
          continuous_id.intervalIntegrable _ _
        have hA : IntervalIntegrable (fun x => |x - w x|) volume 0 (t i.castSucc) :=
          (hXa.sub hWa_int).abs
        have hB : IntervalIntegrable (fun x => |x - w x|) volume (t i.castSucc) (t i.succ) :=
          (hXb.sub hint).abs
        have e1 := intervalIntegral.integral_add_adjacent_intervals hA hB
        have e2 := intervalIntegral.integral_add_adjacent_intervals hWa_int hint
        linarith only [e1, e2, habs_a, habs]
      have hΦb : arcAntideriv H h (√(2 * ∫ y in (0 : ℝ)..t i.succ, w y)) +
          h ^ 4 / 45 * (t i.succ - √(2 * ∫ y in (0 : ℝ)..t i.succ, w y)) ≤
          ∫ x in (0 : ℝ)..t i.succ, ((H - ∫ y in (0 : ℝ)..x, w y) ^ 2 -
            2 * h ^ 2 / 15 * w x ^ 2 + h ^ 4 / 45) := by
        linarith only [hEn, hΦa, hg_split]
      refine ⟨hint_b, hga_int.trans hgint, hΦb, hWb0, hWb2, habs_b, ?_⟩
      intro hi
      have hi' : i.val + 1 < m := hi
      change w₀ ⟨i.val + 1, hi'⟩ ≤ t i.succ ∧
        w₀ ⟨i.val + 1, hi'⟩ ^ 2 ≤ 2 * ∫ y in (0 : ℝ)..t i.succ, w y
      have hle : w₀ ⟨i.val + 1, hi'⟩ ≤ w₀ i + (t i.succ - t i.castSucc) := hstep i hi'
      have hnn : 0 ≤ w₀ ⟨i.val + 1, hi'⟩ := hw0 _
      refine ⟨by linarith only [hle, hsa], ?_⟩
      exact arcSpeed_next_sq_le hnn hle hsW hWb
  obtain ⟨-, -, hEl, hWl0, hWl2, habsl, -⟩ := key (Fin.last m)
  rw [htl] at hEl hWl0 hWl2 habsl
  simp only [u, d]
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left hl.le]
    exact hWl2
  · exact Real.sq_sqrt (by linarith only [hWl0])
  · rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * ∫ y in (0 : ℝ)..l, w y by linarith only [hWl0]), habsl]
    ring
  · rw [arcAntideriv_eq_factored] at hEl
    exact hEl

/-- The two endpoints, orientation and effective length of a monotonicity interval. -/
structure EnergyArc where
  /-- Left endpoint. -/
  a : ℝ
  /-- Right endpoint. -/
  b : ℝ
  /-- Whether the primitive decreases on the interval. -/
  falling : Bool
  /-- Effective length determined by the change in height. -/
  d : ℝ

/-- Height at the upper end of the oriented arc. -/
noncomputable def EnergyArc.peak (A : EnergyArc) (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  if A.falling then energyU F s A.a else energyU F s A.b

/-- The endpoint identities and energy estimate for a given arc. -/
structure EnergyArc.Valid (A : EnergyArc) (F : ℝ → ℝ) (s : ℝ) : Prop where
  /-- The interval has positive length. -/
  hab : A.a < A.b
  /-- The effective length is nonnegative. -/
  hd0 : 0 ≤ A.d
  /-- The effective length is no greater than the interval length. -/
  hdl : A.d ≤ A.b - A.a
  /-- Height at the lower end. -/
  hlow : (if A.falling then energyU F s A.b else energyU F s A.a) = A.peak F s - A.d ^ 2 / 2
  /-- Integral error of the speed. -/
  hl1 : (∫ t in A.a..A.b, |energyV F t - (if A.falling then -(t - A.a) else A.b - t)|) =
    ((A.b - A.a) ^ 2 - A.d ^ 2) / 2
  /-- Lower bound by the effective length and the unused length. -/
  henergy : A.d * ((A.peak F s - A.d ^ 2 / 6) ^ 2 + (A.d ^ 2 - (s / 2) ^ 2) ^ 2 / 45) +
      (s / 2) ^ 4 / 45 * (A.b - A.a - A.d) ≤
    ∫ t in A.a..A.b, (energyU F s t ^ 2 - 2 * (s / 2) ^ 2 / 15 * energyV F t ^ 2 +
      (s / 2) ^ 4 / 45)

/-- An arc certified for a given distribution and mesh. -/
structure EnergyArcData (F : ℝ → ℝ) (s : ℝ) extends EnergyArc where
  /-- The estimates on this interval. -/
  valid : toEnergyArc.Valid F s

/-- Peak height of the certified arc. -/
noncomputable def EnergyArcData.H {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) : ℝ :=
  A.toEnergyArc.peak F s

/-- The peak lies at the endpoint selected by the orientation. -/
theorem EnergyArcData.hH {F : ℝ → ℝ} {s : ℝ} (A : EnergyArcData F s) :
    A.H = if A.falling then energyU F s A.a else energyU F s A.b := rfl

end Percolation
