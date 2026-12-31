/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Witness.Frame

/-!
# Limits of the axial readings

Outline: `GUIDE.md` §10.18. The probes outgrow the second clock. The first ratios have the
required limits, the mixed pivots stay positive eventually, and the slot readings converge to the
prescribed coordinates.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- First-order ratio asymptotics and clock-scaled vanishing along the witness sequence `x h`. -/
theorem witness_rForm_asymptotics {d : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    {Ct2 : ℝ} {x : ℕ → ℕ → Site d} (hx_0 : ∀ h, x h 0 = 0)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hS2_lim : Tendsto (fun h =>
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p (x h)) -
        ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) atTop (𝓝 Ct2)) :
    let S2 := cl.time (clock2Off ph.labels cl.extraLabels)
    Tendsto (fun h => S2.eval (pairReading p (x h))) atTop atTop ∧
    Tendsto (fun h : ℕ => Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4)))
      atTop (𝓝 0) ∧
    (∀ h i X, (rForm ph.labels cl.extraLabels d i X).Defined (pairReading p (x h))) ∧
    (∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) →
      Tendsto (fun h => (rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)))
        atTop (𝓝 (Real.exp (invCorrLength d p * (X i : ℝ))))) ∧
    (∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) → X i = 0 →
      Tendsto (fun h => Real.exp (S2.eval (pairReading p (x h))) *
        ((rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)) - 1))
        atTop (𝓝 0)) := by
  intro S2
  set lam : ℝ := invCorrLength d p
  have hS2_top : Tendsto (fun h => S2.eval (pairReading p (x h))) atTop atTop := by
    have hcoeff : 0 < ((d : ℝ) - 1) / 2 := by
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [h2d]
    have hlog : Tendsto (fun h : ℕ => ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hcoeff
    exact (hS2_lim.add_atTop hlog).congr fun h => by ring
  have hexpS2_div : Tendsto (fun h : ℕ =>
      Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4))) atTop (𝓝 0) := by
    have hbd : ∀ᶠ h : ℕ in atTop,
        Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4)) ≤
          Real.exp (Ct2 + 1) / ((h : ℝ) ^ 4) := by
      have hclose := hS2_lim.eventually (gt_mem_nhds (lt_add_one Ct2))
      filter_upwards [eventually_ge_atTop 1, hclose] with h hh1 hlt
      have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh1
      have hh_one : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      have hS2_le : S2.eval (pairReading p (x h)) ≤
          (Ct2 + 1) + ((d : ℝ) - 1) / 2 * Real.log (h : ℝ) := by linarith only [hlt]
      have hexp_le : Real.exp (S2.eval (pairReading p (x h))) ≤
          Real.exp (Ct2 + 1) * (h : ℝ) ^ d := by
        calc Real.exp (S2.eval (pairReading p (x h)))
            ≤ Real.exp ((Ct2 + 1) + ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) :=
              Real.exp_le_exp.2 hS2_le
          _ = Real.exp (Ct2 + 1) * Real.exp (Real.log (h : ℝ) * (((d : ℝ) - 1) / 2)) := by
              rw [Real.exp_add]; ring_nf
          _ = Real.exp (Ct2 + 1) * (h : ℝ) ^ (((d : ℝ) - 1) / 2) := by
              rw [Real.rpow_def_of_pos hh_pos]
          _ ≤ Real.exp (Ct2 + 1) * (h : ℝ) ^ (d : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hh_one
                  (by linarith only [Nat.cast_nonneg (α := ℝ) d]))
                (Real.exp_pos _).le
          _ = Real.exp (Ct2 + 1) * (h : ℝ) ^ d := by rw [Real.rpow_natCast]
      have hdiv : Real.exp (Ct2 + 1) * (h : ℝ) ^ d / ((h : ℝ) ^ (d + 4)) =
          Real.exp (Ct2 + 1) / (h : ℝ) ^ 4 := by
        rw [pow_add]; field_simp [hh_pos.ne']
      exact (div_le_div_of_nonneg_right hexp_le (by positivity)).trans_eq hdiv
    have hzero : Tendsto (fun h : ℕ => Real.exp (Ct2 + 1) / (h : ℝ) ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    exact squeeze_zero' (.of_forall fun h => div_nonneg (Real.exp_pos _).le (by positivity))
      hbd hzero
  have hr_def : ∀ h i X, (rForm ph.labels cl.extraLabels d i X).Defined (pairReading p (x h)) :=
    fun _ => defined_rForm hp
  have hr_lim : ∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) →
      Tendsto (fun h => (rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)))
        atTop (𝓝 (Real.exp (lam * (X i : ℝ)))) := fun i X lbl hlbl => by
    have hlog : Tendsto (fun h => Real.log
        ((rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h))))
        atTop (𝓝 (lam * (X i : ℝ))) := by
      have hbd := witness_log_ratio_bound hEnorm i X
      have h0 : Tendsto (fun h : ℕ =>
          ((d : ℝ) + 20 * E.scale) * (1 + (supNorm X : ℝ)) ^ 2 / ((h : ℝ) ^ (d + 4)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : d + 4 ≠ 0)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ?_ h0)
      filter_upwards [hbd] with h hh
      simpa only [Real.norm_eq_abs, rForm, RatForm.eval_div, eval_pairVar, hx_Y h i,
        hlbl h, hx_0 h] using hh
    refine (Real.continuous_exp.tendsto _ |>.comp hlog).congr fun h => Real.exp_log (by
      simp only [rForm, RatForm.eval_div, eval_pairVar]
      exact div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _))
  have hr_zero_mul : ∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) → X i = 0 →
      Tendsto (fun h => Real.exp (S2.eval (pairReading p (x h))) *
        ((rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)) - 1))
        atTop (𝓝 0) := fun i X lbl hlbl hXi => by
    set C1 : ℝ := ((d : ℝ) + 20 * E.scale) * (1 + (supNorm X : ℝ)) ^ 2
    have hbd : ∀ᶠ h : ℕ in atTop,
        |Real.exp (S2.eval (pairReading p (x h))) *
          ((rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)) - 1)| ≤
          (2 * C1) * (Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4))) := by
      have hlog := witness_log_ratio_bound hEnorm i X
      have hhalf : ∀ᶠ h : ℕ in atTop, C1 / ((h : ℝ) ^ (d + 4)) ≤ 1 / 2 :=
        ((tendsto_pow_atTop (by omega : d + 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
          |>.eventually_ge_atTop (2 * C1)).and (eventually_ge_atTop 1) |>.mono fun h ⟨h1, h2⟩ => by
            have hp' : 0 < (h : ℝ) ^ (d + 4) := pow_pos (by exact_mod_cast h2) _
            dsimp only [Function.comp_def] at h1
            rw [div_le_iff₀ hp']; linarith only [h1]
      filter_upwards [hlog, hhalf] with h hl hh
      rw [hXi, Int.cast_zero, mul_zero, sub_zero] at hl
      set R := (rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h))
      have hR_pos : 0 < R := by
        simp only [R, rForm, RatForm.eval_div, eval_pairVar]
        exact div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)
      have hL_le : |Real.log R| ≤ C1 / ((h : ℝ) ^ (d + 4)) := by
        simpa only [R, rForm, RatForm.eval_div, eval_pairVar, hx_Y h i, hlbl h, hx_0 h, C1] using hl
      have hexp := Real.abs_exp_sub_one_sub_id_le
        ((hL_le.trans hh).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      rw [Real.exp_log hR_pos] at hexp
      have hR1 : |R - 1| ≤ 2 * |Real.log R| := by
        have htri := abs_add_le (R - 1 - Real.log R) (Real.log R)
        rw [sub_add_cancel] at htri
        have hsq : 2 * Real.log R ^ 2 ≤ |Real.log R| := by
          rw [← sq_abs (Real.log R)]; nlinarith only [hL_le.trans hh, abs_nonneg (Real.log R)]
        linarith only [htri, hexp, hsq, sq_nonneg (Real.log R)]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (S2.eval (pairReading p (x h))) * |R - 1|
          ≤ Real.exp (S2.eval (pairReading p (x h))) * (2 * (C1 / ((h : ℝ) ^ (d + 4)))) :=
            mul_le_mul_of_nonneg_left (hR1.trans (by linarith only [hL_le])) (Real.exp_pos _).le
        _ = (2 * C1) * (Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4))) := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) hbd (by simpa using hexpS2_div.const_mul (2 * C1)))
  exact ⟨hS2_top, hexpS2_div, hr_def, hr_lim, hr_zero_mul⟩

private theorem witness_scaled_vForm {d : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p)
    {E : KernelExpansion d (twoPoint p 0)} {x : ℕ → ℕ → Site d}
    (hx_0 : ∀ h, x h 0 = 0)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (i : Fin d) (X : Site d) (lbl : ℕ) (hlbl : ∀ h, x h lbl = X) :
    let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let cH := iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single ip 1, Pi.single ip 1]
    0 < cH ∧ Tendsto (fun h : ℕ => (h : ℝ) ^ (d + 4) *
      (vForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)))
        atTop (𝓝 ((X ip : ℝ) * cH)) := by
  intro ip cH
  obtain ⟨hpos, C, _, hbd⟩ := witness_vForm_bound hd hp (E := E) i X
  have hpow : Tendsto (fun h : ℕ => (h : ℝ) ^ (d + 4)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d + 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun h : ℕ => C / (h : ℝ) ^ (d + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine ⟨hpos, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_ h0)⟩
  filter_upwards [eventually_ge_atTop 1, hbd] with h hh1 hh
  have ht : 0 < (h : ℝ) ^ (d + 4) := pow_pos (by exact_mod_cast hh1) _
  have hscale (v a : ℝ) (hv : |v - a / (h : ℝ) ^ (d + 4)| ≤ C / ((h : ℝ) ^ (d + 4)) ^ 2) :
      |(h : ℝ) ^ (d + 4) * v - a| ≤ C / (h : ℝ) ^ (d + 4) := by
    have hmul := mul_le_mul_of_nonneg_left hv ht.le
    have heq : (h : ℝ) ^ (d + 4) * v - a = (h : ℝ) ^ (d + 4) * (v - a / (h : ℝ) ^ (d + 4)) := by
      rw [mul_sub, mul_div_cancel₀ _ ht.ne']
    rw [heq, abs_mul, abs_of_pos ht]
    refine hmul.trans_eq ?_
    field_simp
  rw [eval_vForm hp, hx_Y' h i, hx_Y h i, hlbl h, hx_0 h, Real.norm_eq_abs]
  exact hscale _ _ hh

/-- Second-order pivot lower bound, `vForm` ratio limits, and `slotForm` convergence along `x h`. -/
theorem witness_vForm_slot_asymptotics {d b : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p)
    {E : KernelExpansion d (twoPoint p 0)} {y : ℕ → ℕ} {x : ℕ → ℕ → Site d}
    (hx_0 : ∀ h, x h 0 = 0)
    (hx_U : ∀ h (j : Fin d), x h (uLabel ph.labels cl.extraLabels j.val) = step j)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (hx_mark : ∀ h k, x h (markLabel ph.labels cl.extraLabels d k) = witnessMark d b y k) :
    (∀ h (i : Fin d) X,
      (vForm ph.labels cl.extraLabels d i.val X).eval (pairReading p (x h)) =
        twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h X) /
          (twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h 0) *
            (twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h X) /
              twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h 0))) - 1) ∧
    (∀ i : Fin d,
      let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      let cH : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single ip 1, Pi.single ip 1]
      0 < cH ∧
        (∀ᶠ h : ℕ in atTop,
          cH / (2 * ((h : ℝ) ^ (d + 4))) ≤
            (vForm ph.labels cl.extraLabels d i.val
              (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)))) ∧
    (∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) →
      let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      (∀ᶠ h : ℕ in atTop,
        (vForm ph.labels cl.extraLabels d i.val lbl /
          vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ip.val)).Defined (pairReading p (x h))) ∧
      Tendsto (fun h : ℕ =>
        (vForm ph.labels cl.extraLabels d i.val lbl /
          vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)))
        atTop (𝓝 (X ip : ℝ))) ∧
    (∀ s ≤ b + 2,
      (∀ᶠ h in atTop, (slotForm ph.labels cl.extraLabels d s).Defined (pairReading p (x h))) ∧
      Tendsto (fun h => (slotForm ph.labels cl.extraLabels d s).eval (pairReading p (x h)))
        atTop (𝓝 (y s : ℝ))) := by
  have hv_eval_eq : ∀ h (i : Fin d) X,
      (vForm ph.labels cl.extraLabels d i.val X).eval (pairReading p (x h)) =
        twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h X) /
          (twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h 0) *
            (twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h X) /
              twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h 0))) - 1 :=
    fun _ i X => eval_vForm hp i.val X
  have hv_pivot : ∀ i : Fin d,
      let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      let cH : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single ip 1, Pi.single ip 1]
      0 < cH ∧
        (∀ᶠ h : ℕ in atTop,
          cH / (2 * ((h : ℝ) ^ (d + 4))) ≤
            (vForm ph.labels cl.extraLabels d i.val
              (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h))) ∧
        Tendsto (fun h : ℕ => ((h : ℝ) ^ (d + 4)) *
          (vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)))
          atTop (𝓝 cH) := by
    intro i ip cH
    obtain ⟨hcH_pos, hmul⟩ := witness_scaled_vForm hd hp (E := E) (ph := ph) (cl := cl)
      hx_0 hx_Y hx_Y' i (step ip) _ (fun h => hx_U h ip)
    have hmul_lim : Tendsto (fun h : ℕ => ((h : ℝ) ^ (d + 4)) *
        (vForm ph.labels cl.extraLabels d i.val
          (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)))
        atTop (𝓝 cH) := by
      simpa only [ip, step_apply, ↓reduceIte, Int.cast_one, one_mul] using hmul
    refine ⟨hcH_pos, ?_, hmul_lim⟩
    filter_upwards [eventually_ge_atTop 1,
      hmul_lim.eventually (lt_mem_nhds (by linarith only [hcH_pos] : cH / 2 < cH))] with h hh1 hgt
    have hhp : 0 < (h : ℝ) ^ (d + 4) := pow_pos (by exact_mod_cast hh1) _
    rw [div_le_iff₀ (by positivity)]; linarith only [hgt]
  have hv_ratio_lim : ∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) →
      let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      (∀ᶠ h : ℕ in atTop,
        (vForm ph.labels cl.extraLabels d i.val lbl /
          vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ip.val)).Defined (pairReading p (x h))) ∧
      Tendsto (fun h : ℕ =>
        (vForm ph.labels cl.extraLabels d i.val lbl /
          vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)))
        atTop (𝓝 (X ip : ℝ)) := by
    intro i X lbl hlbl ip
    obtain ⟨hcH_pos, hpiv_lb, hpiv_lim⟩ := hv_pivot i
    obtain ⟨-, hnum_lim⟩ := witness_scaled_vForm hd hp (E := E) (ph := ph) (cl := cl)
      hx_0 hx_Y hx_Y' i X lbl hlbl
    have hne_ev : ∀ᶠ h : ℕ in atTop,
        (vForm ph.labels cl.extraLabels d i.val
          (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1, hpiv_lb] with h hh1 hlb
      have hhp : 0 < (h : ℝ) ^ (d + 4) := pow_pos (by exact_mod_cast hh1) _
      exact (lt_of_lt_of_le (by positivity) hlb).ne'
    refine ⟨hne_ev.mono fun h hne =>
      RatForm.defined_div.2 ⟨defined_vForm hp i.val lbl, defined_vForm hp i.val _, hne⟩, ?_⟩
    have hdiv := hnum_lim.div hpiv_lim hcH_pos.ne'
    rw [mul_div_cancel_right₀ _ hcH_pos.ne'] at hdiv
    refine hdiv.congr' (eventually_ge_atTop 1 |>.mono fun h hh1 => ?_)
    have hhp : (h : ℝ) ^ (d + 4) ≠ 0 := (pow_pos (by exact_mod_cast hh1) _).ne'
    dsimp only [Pi.div_apply]; rw [RatForm.eval_div, mul_div_mul_left _ _ hhp]
  have hslot_lim : ∀ s ≤ b + 2,
      (∀ᶠ h in atTop, (slotForm ph.labels cl.extraLabels d s).Defined (pairReading p (x h))) ∧
      Tendsto (fun h => (slotForm ph.labels cl.extraLabels d s).eval (pairReading p (x h)))
        atTop (𝓝 (y s : ℝ)) := fun s hs => by
    set j : Fin d := ⟨s % d, Nat.mod_lt s (by omega)⟩
    set i : Fin d := ⟨(j.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
    have hip : (i.val + 1) % d = j.val := pivot_predecessor j
    have hcoord : (witnessMark d b y (s / d) ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : ℝ) =
        (y s : ℝ) := by
      have hfin : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = j := Fin.ext hip
      have heq : s / d * d + s % d = s := by rw [mul_comm]; exact Nat.div_add_mod s d
      rw [hfin]; simp only [witnessMark, j, heq, show s < b + 3 by omega, ↓reduceIte,
        Int.cast_natCast]
    have hrl := hv_ratio_lim i (witnessMark d b y (s / d))
      (markLabel ph.labels cl.extraLabels d (s / d)) (fun h => hx_mark h (s / d))
    dsimp only at hrl; rw [hcoord] at hrl
    simpa only [slotForm, slotCoordForm, hip] using hrl
  exact ⟨hv_eval_eq, fun i => ⟨(hv_pivot i).1, (hv_pivot i).2.1⟩, hv_ratio_lim, hslot_lim⟩

end Percolation.Lattice.UniformFlag
