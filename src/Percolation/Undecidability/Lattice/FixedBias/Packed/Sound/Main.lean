/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Eval
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Reading
public import Percolation.Undecidability.Syntax.Rounding

/-!
# Rounding the station readings

The scale bound makes the propagated reading error smaller than the integer gap.
Consequently a sequence of positive accepted readings cannot consist of false positives.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Asymptotic decay of the three rounding tolerances along `t n → ∞`. -/
private lemma tendsto_rounding_errors (E : KernelExpansion d K)
    {g : ℕ} (hg : 1 ≤ g) {c0 CX : ℝ} (hc0_pos : 0 < c0) (hCX_nn : 0 ≤ CX)
    {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop) :
    let εf : ℕ → ℝ := fun n => 240 * E.scale ^ 3 * (1 + CX * (1 + Real.log (t n))) ^ 2 / t n
    let Tf : ℕ → ℝ := fun n => 2 + CX * (1 + Real.log (t n))
    Tendsto (fun n => 2 * (((2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ)) * (g : ℝ) *
      (Tf n) ^ (g - 1) * εf n)) atTop (𝓝 0) ∧
    Tendsto εf atTop (𝓝 0) ∧
    Tendsto (fun n => (1 + CX * (1 + Real.log (t n))) / t n) atTop (𝓝 0) := by
  set εf : ℕ → ℝ := fun n => 240 * E.scale ^ 3 * (1 + CX * (1 + Real.log (t n))) ^ 2 / t n
  set Tf : ℕ → ℝ := fun n => 2 + CX * (1 + Real.log (t n))
  refine ⟨?_, ?_, ?_⟩
  · set a : ℝ := (15 : ℝ) / (16 * ((g : ℝ) + 1))
    have ha_pos : 0 < a := by positivity
    have hbase : Tendsto (fun x : ℝ => (2 + CX * (1 + Real.log x)) / x ^ a) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ a) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop ha_pos).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha_pos)
      have h3 := (h2.const_mul (2 + CX)).add (h1.const_mul CX)
      simp only [mul_zero, add_zero] at h3
      exact h3.congr fun x => by ring
    have hpow := ((hbase.pow (g + 1)).const_mul
      (2 * (2 / c0) ^ (1 / 16 : ℝ) * (g : ℝ) * (240 * E.scale ^ 3))).comp ht_top
    rw [zero_pow (Nat.succ_ne_zero g), mul_zero] at hpow
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards [ht_top.eventually_ge_atTop 1] with n ht1
      have htp : 0 < t n := by linarith
      have hlog_nn : 0 ≤ Real.log (t n) := Real.log_nonneg ht1
      have hsc := E.scale_pos
      positivity
    · filter_upwards [ht_top.eventually_ge_atTop 1] with n ht1
      have htp : 0 < t n := by linarith
      have hlog_nn : 0 ≤ Real.log (t n) := Real.log_nonneg ht1
      have hsc := E.scale_pos
      dsimp only [Function.comp_apply, εf, Tf]
      have hT_le : (1 + CX * (1 + Real.log (t n))) ^ 2 ≤ (2 + CX * (1 + Real.log (t n))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hpow_g : (2 + CX * (1 + Real.log (t n))) ^ (g - 1) *
          (2 + CX * (1 + Real.log (t n))) ^ 2 =
          (2 + CX * (1 + Real.log (t n))) ^ (g + 1) := by
        rw [← pow_add, show g - 1 + 2 = g + 1 by omega]
      have hrpow_eq : ((t n) ^ a) ^ (g + 1) = (t n) ^ (15 / 16 : ℝ) := by
        rw [← Real.rpow_natCast ((t n) ^ a) (g + 1), ← Real.rpow_mul htp.le]
        congr 1; dsimp only [a]; push_cast
        have hgn : ((g : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hgn]
      have htr : (t n) ^ (1 / 16 : ℝ) / t n = 1 / (t n) ^ (15 / 16 : ℝ) := by
        rw [div_eq_div_iff htp.ne' (Real.rpow_pos_of_pos htp _).ne', one_mul,
          ← Real.rpow_add htp]
        norm_num
      calc 2 * ((2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ) * (g : ℝ) *
              (2 + CX * (1 + Real.log (t n))) ^ (g - 1) *
              (240 * E.scale ^ 3 * (1 + CX * (1 + Real.log (t n))) ^ 2 / t n))
          ≤ 2 * ((2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ) * (g : ℝ) *
              (2 + CX * (1 + Real.log (t n))) ^ (g - 1) *
              (240 * E.scale ^ 3 * (2 + CX * (1 + Real.log (t n))) ^ 2 / t n)) := by gcongr
        _ = 2 * (2 / c0) ^ (1 / 16 : ℝ) * (g : ℝ) * (240 * E.scale ^ 3) *
              (((2 + CX * (1 + Real.log (t n))) ^ (g - 1) *
                (2 + CX * (1 + Real.log (t n))) ^ 2) * ((t n) ^ (1 / 16 : ℝ) / t n)) := by ring
        _ = 2 * (2 / c0) ^ (1 / 16 : ℝ) * (g : ℝ) * (240 * E.scale ^ 3) *
              ((2 + CX * (1 + Real.log (t n))) / (t n) ^ a) ^ (g + 1) := by
            rw [hpow_g, htr, div_pow, hrpow_eq]; ring
  · have h1 : Tendsto (fun x : ℝ => (1 + CX * (1 + Real.log x)) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have ha := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hb : Tendsto (fun x : ℝ => (1 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      have h3 := (hb.const_mul (1 + CX)).add (ha.const_mul CX)
      simp only [mul_zero, add_zero] at h3
      exact h3.congr fun x => by ring
    have h2 := ((h1.pow 2).const_mul (240 * E.scale ^ 3)).comp ht_top
    rw [zero_pow two_ne_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [ht_top.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply, εf]
    rw [div_pow, ← Real.rpow_natCast ((t n) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul htp.le]
    norm_num; ring
  · have ha := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h3 := ((tendsto_inv_atTop_zero.const_mul (1 + CX)).add (ha.const_mul CX)).comp ht_top
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [ht_top.eventually_gt_atTop 0] with n htp
    dsimp only [Function.comp_apply]; rw [Real.rpow_one]; ring

/-- Round the packed readings to positive integers and contradict
`∀ n, ¬(P n).HasPosRoot`. -/
theorem not_forall_accepted_without_root (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r b g : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hg : 1 ≤ g)
    {P : ℕ → PolyList ℕ} {x' : ℕ → ℕ → Site d} {c0 CX : ℝ}
    (hc0_pos : 0 < c0) (hCX_nn : 0 ≤ CX)
    (hPu : ∀ n, (P n).UsesOnly {i | i < b}) (hPd : ∀ n, (P n).degree ≤ g)
    (hnot_root : ∀ n, ¬(P n).HasPosRoot) (hx'0 : ∀ n, x' n 0 = 0)
    (hstep' : ∀ n (i : Fin r), x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) =
      step (i.castLE hrd))
    (ht_top : Tendsto (fun n => -Real.log (K (x' n (yLabel 0))) /
      E.norm (Pi.single (axis₀ hd) 1)) atTop atTop)
    (hy_lim : ∀ i : Fin r, Tendsto (fun n =>
      (-Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1))⁻¹ •
      (fun j => (x' n (yLabel i.val) j : ℝ))) atTop (𝓝 (Pi.single (i.castLE hrd) 1)))
    (hzero_all : ∀ᶠ n in atTop, ∀ i : Fin r,
      x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0)
    (hscale_bds : ∀ᶠ n in atTop,
      let t := -Real.log (K (x' n (yLabel 0))) / E.norm (Pi.single (axis₀ hd) 1)
      (1 + ((P n).coeffSum : ℝ)) ≤ (2 / c0) ^ (1 / 16 : ℝ) * t ^ (1 / 16 : ℝ) ∧
      ∀ k < numMarks r b, (supNorm (x' n (markLabel d r k)) : ℝ) ≤ CX * (1 + Real.log t))
    (hpos_all : ∀ᶠ n in atTop, ∀ s < b,
      1 ≤ x' n (markLabel d r (s / r)) ⟨s % r, (Nat.mod_lt s (by omega)).trans_le hrd⟩)
    (harith : ∀ n, |(P n).eval (fun s => (slotVal d r s).eval (pairReadingK K (x' n)))| <
      1 / 2) : False := by
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / lam
  set εf : ℕ → ℝ := fun n => 240 * E.scale ^ 3 * (1 + CX * (1 + Real.log (t n))) ^ 2 / t n
  set Tf : ℕ → ℝ := fun n => 2 + CX * (1 + Real.log (t n))
  obtain ⟨hround_lim, hε_lim, hX_div_t⟩ :=
    tendsto_rounding_errors E hg hc0_pos hCX_nn ht_top
  have hdiv_lt := div_lt_numMarks (b := b) (by omega : 0 < r)
  have hball_all : ∀ᶠ n in atTop, ∀ i : Fin r,
      ‖(t n)⁻¹ • (fun a => (x' n (yLabel i.val) a : ℝ)) -
        Pi.single (i.castLE hrd) 1‖ < 1 / 8 :=
    (Set.finite_univ.eventually_all.2 fun i _ =>
      (hy_lim i).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8))).mono
      fun n hn i => by simpa only [Metric.mem_ball, dist_eq_norm] using hn i (Set.mem_univ i)
  have hfinal : ∀ᶠ (n : ℕ) in atTop, False := by
    filter_upwards [hscale_bds, hpos_all, hzero_all, hball_all,
      ht_top.eventually_ge_atTop (160 * E.scale ^ 3),
      hX_div_t.eventually (gt_mem_nhds (by
        have := E.scale_pos; positivity : 0 < 1 / (32 * E.scale))),
      hε_lim.eventually (gt_mem_nhds zero_lt_one),
      hround_lim.eventually (gt_mem_nhds zero_lt_one)]
      with n ⟨hHbd, hXbd⟩ hpos hzero hball htn hXsm hε1 hround1
    change εf n < 1 at hε1
    change 2 * (((2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ)) * (g : ℝ) *
      (Tf n) ^ (g - 1) * εf n) < 1 at hround1
    have ht1 : 1 ≤ t n := by
      have h1 := one_le_pow₀ E.one_le_scale (n := 3)
      exact le_trans (by linarith only [h1]) htn
    have htp := zero_lt_one.trans_le ht1
    have hlog_nn : 0 ≤ Real.log (t n) := Real.log_nonneg ht1
    let rVal : ℕ → ℝ := fun s => (slotVal d r s).eval (pairReadingK K (x' n))
    let kVal : ℕ → ℤ := fun s =>
      if h : s < b then x' n (markLabel d r (s / r)) ⟨s % r, (Nat.mod_lt s (by omega)).trans_le hrd⟩
      else 0
    have hclose : ∀ s < b, |rVal s - (kVal s : ℝ)| ≤ εf n := fun s hs => by
      have hmod : s % r < r := Nat.mod_lt s (by omega)
      let si : Fin r := ⟨s % r, hmod⟩
      let piI : Fin r := ⟨basePerm r si.val, basePerm_lt hr si.isLt⟩
      have hX_s : 1 + (supNorm (x' n (markLabel d r (s / r))) : ℝ) ≤ t n / (32 * E.scale) := by
        have h1 := hXbd (s / r) (hdiv_lt s hs)
        have h3 := (div_lt_iff₀ htp).1 hXsm
        linarith [show 1 / (32 * E.scale) * t n = t n / (32 * E.scale) by ring]
      have hrb := reading_accuracy_bound E (j := (piI.castLE hrd)) (k := (si.castLE hrd))
        (hzero si) htn (hball piI).le hX_s
      have hq0_eval : (qForm r si.val 0).eval (pairReadingK K (x' n)) =
          1 - K (x' n (yLabel piI.val) + step (si.castLE hrd)) / K (x' n (yLabel piI.val)) := by
        rw [eval_qForm E _ (by unfold zLabel; omega) (by unfold yLabel; omega), hx'0 n, sub_zero,
          sub_zero, eq_add_of_sub_eq' (hstep' n si)]
      have hpi_lt : piI.val < r := piI.isLt
      have hsi_lt : si.val < r := si.isLt
      have hsr_nn : 0 ≤ s / r := Nat.zero_le _
      have hm_y : markLabel d r (s / r) ≠ yLabel piI.val := by
        unfold markLabel markStart yLabel; split_ifs <;> omega
      have hm_z : markLabel d r (s / r) ≠ zLabel r si.val := by
        unfold markLabel markStart zLabel; split_ifs <;> omega
      have hqX_eval : (qForm r si.val (markLabel d r (s / r))).eval (pairReadingK K (x' n)) =
          1 - K (x' n (yLabel piI.val) - x' n (markLabel d r (s / r)) + step (si.castLE hrd)) /
            K (x' n (yLabel piI.val) - x' n (markLabel d r (s / r))) := by
        rw [eval_qForm E _ hm_z hm_y, eq_add_of_sub_eq' (hstep' n si)]
        congr 2; congr 1; abel
      have hq0_pos : 0 < (qForm r si.val 0).eval (pairReadingK K (x' n)) := by
        rw [hq0_eval]; exact lt_of_lt_of_le (by have := E.scale_pos; positivity) hrb.1
      have hr_eq : rVal s = (1 / 2 : ℝ) * (1 -
          (1 - K (x' n (yLabel piI.val) - x' n (markLabel d r (s / r)) + step (si.castLE hrd)) /
            K (x' n (yLabel piI.val) - x' n (markLabel d r (s / r)))) /
          (1 - K (x' n (yLabel piI.val) + step (si.castLE hrd)) /
            K (x' n (yLabel piI.val)))) := by
        dsimp only [rVal, slotVal]
        rw [eval_zForm E _ hm_y hq0_pos.ne', hqX_eval, hq0_eval]
      rw [hr_eq, show kVal s = x' n (markLabel d r (s / r)) (si.castLE hrd) by
        dsimp only [kVal]; rw [dite_eq_left hs]; rfl]
      refine hrb.2.trans ?_
      have h1 := hXbd (s / r) (hdiv_lt s hs)
      have hsc := E.scale_pos
      dsimp only [εf]; gcongr
    have hk_abs : ∀ s < b, |(kVal s : ℝ)| ≤ CX * (1 + Real.log (t n)) := fun s hs => by
      have hk_eq : kVal s = x' n (markLabel d r (s / r))
          ⟨s % r, (Nat.mod_lt s (by omega)).trans_le hrd⟩ := by
        dsimp only [kVal]; rw [dite_eq_left hs]
      rw [hk_eq]
      have ha : |(x' n (markLabel d r (s / r))
          ⟨s % r, (Nat.mod_lt s (by omega)).trans_le hrd⟩ : ℝ)| ≤
          supNorm (x' n (markLabel d r (s / r))) := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast natAbs_le_supNorm _ _
      exact ha.trans (hXbd (s / r) (hdiv_lt s hs))
    have hk_bd : ∀ s ∈ ({i | i < b} : Set ℕ), |(kVal s : ℝ)| ≤ Tf n := fun s hs => by
      have := hk_abs s hs; dsimp only [Tf]; linarith
    have hr_bd : ∀ s ∈ ({i | i < b} : Set ℕ), |rVal s| ≤ Tf n := fun s hs => by
      have hc := hclose s hs; have h1 := hk_abs s hs
      have htri := abs_sub_abs_le_abs_sub (rVal s) (kVal s : ℝ)
      dsimp only [Tf]; linarith
    have hsmall : 2 * (((P n).coeffSum : ℝ) * (g : ℝ) * (Tf n) ^ (g - 1) * εf n) ≤ 1 := by
      change 1 + ((P n).coeffSum : ℝ) ≤ (2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ) at hHbd
      have hcs : ((P n).coeffSum : ℝ) ≤ (2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ) := by
        linarith
      have hsc := E.scale_pos
      have hle : 2 * (((P n).coeffSum : ℝ) * (g : ℝ) * (Tf n) ^ (g - 1) * εf n) ≤
          2 * (((2 / c0) ^ (1 / 16 : ℝ) * (t n) ^ (1 / 16 : ℝ)) * (g : ℝ) *
            (Tf n) ^ (g - 1) * εf n) := by gcongr
      linarith
    have heval0 : (P n).eval (fun s => (kVal s : ℝ)) = 0 :=
      (hPu n).eval_intCast_eq_zero (hPd n)
        (by
          dsimp only [Tf]
          have hnn : 0 ≤ CX * (1 + Real.log (t n)) := by positivity
          linarith)
        (by have := E.scale_pos; dsimp only [εf]; positivity)
        hr_bd hk_bd (fun s hs => hclose s hs) hsmall (harith n)
    let sol : ℕ → ℕ := fun s => if h : s < b then (kVal s).toNat else 1
    have hsol_pos : ∀ s, 0 < sol s := fun s => by
      dsimp only [sol]; split_ifs with hs
      · have hp : 1 ≤ kVal s := by dsimp only [kVal]; rw [dite_eq_left hs]; exact hpos s hs
        omega
      · exact zero_lt_one
    have hsol_eval : (P n).eval (fun s => (sol s : ℝ)) = 0 := by
      have hcongr : (P n).eval (fun s => (sol s : ℝ)) = (P n).eval (fun s => (kVal s : ℝ)) := by
        refine (hPu n).eval_congr fun s hsb => ?_
        change s < b at hsb
        dsimp only [sol]; rw [dite_eq_left hsb]
        have hp : 0 ≤ kVal s := by
          have : 1 ≤ kVal s := by dsimp only [kVal]; rw [dite_eq_left hsb]; exact hpos s hsb
          omega
        exact_mod_cast Int.toNat_of_nonneg hp
      rw [hcongr, heval0]
    exact hnot_root n ((PolyList.hasPosRoot_iff ℝ).2 ⟨sol, hsol_pos, hsol_eval⟩)
  exact hfinal.exists.elim fun _ h => h

end Percolation.Lattice.Packed
