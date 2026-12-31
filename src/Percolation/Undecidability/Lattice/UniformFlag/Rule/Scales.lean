/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Margin
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Tests

/-!
# Consequences of the clock comparisons

Outline: `GUIDE.md` §10.18. An accepted placement supplies a small scale, a long second time, and
exponentially distant probes. The short-step tests bound the frame and the probe shifts. A
separate test bounds each arithmetic mark.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- Extract `exp (c1 * S) ≤ supNorm (x (yLabel ...) - x 0)` from the clock-2 distance comparison. -/
private theorem supNorm_yLabel_ge_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock}
    {p : unitInterval} (hp : 0 < p) {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hw0 : 0 < ph.scale.eval (pairReading p x))
    (hw_half : ph.scale.eval (pairReading p x) < 1 / 2)
    (hCpos : (0 : ℝ) < (max C_cl 1 : ℕ))
    (hdB_le : 2 * (d : ℝ) * subcriticalScale d p ≤
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) /
        (6 * (max C_cl 1 : ℕ)))
    {D2 : LogForm (ℕ × ℕ)} (hD2_mem : D2 ∈ cl.dists (clock2Off ph.labels cl.extraLabels))
    (hD2_nn : D2.ArgsNonneg (pairReading p x))
    (hD2_gt : Real.exp ((cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) /
      (2 * (max C_cl 1 : ℕ))) < D2.eval (pairReading p x))
    (i : Fin d) :
    Real.exp (1 / (3 * (max C_cl 1 : ℕ)) *
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)) ≤
      (supNorm (x (yLabel ph.labels cl.extraLabels d i.val) - x 0) : ℝ) := by
  set S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  set C := max C_cl 1
  set c1 : ℝ := 1 / (3 * (C : ℝ))
  set B := subcriticalScale d p
  set w := ph.scale.eval (pairReading p x)
  set yi := yLabel ph.labels cl.extraLabels d i.val
  set E3 := pairLog 0 yi - D2 + .log ph.scale
  have hB3 : 3 ≤ B := three_le_subcriticalScale d hp
  have hmem : E3.testPos ∈ ruleTests ph cl (ruleMargin d b g C_cl) d b g P := by
    simp only [ruleTests, scaleForms, scaleFormsRaw, List.mem_append, List.mem_map, List.mem_cons,
      List.mem_flatMap, List.mem_range]
    exact .inl (.inr ⟨E3, .inr (.inr ⟨D2, hD2_mem, i.val, i.isLt, rfl⟩), rfl⟩)
  have hnn : E3.ArgsNonneg (pairReading p x) :=
    LogForm.argsNonneg_add.2 ⟨LogForm.argsNonneg_sub.2
      ⟨argsNonneg_pairLog p x _ _, hD2_nn⟩, (LogForm.argsNonneg_log _).2 hw0.le⟩
  have hpos := (hacc.eval_pos hnn hmem).2
  simp only [E3, LogForm.eval_add, LogForm.eval_sub, LogForm.eval_log, eval_pairLog] at hpos
  have hlogw : Real.log w < 0 := Real.log_neg hw0 (by linarith only [hw_half])
  have hdist_gt : Real.exp (S / (2 * (C : ℝ))) < logDist p (x 0) (x yi) := by
    rw [logDist_def]; linarith only [hpos, hD2_gt, hlogw]
  have hdist_le : logDist p (x 0) (x yi) ≤ (d : ℝ) * B * (supNorm (x yi - x 0) : ℝ) := by
    rw [logDist_eq_zero_sub]
    have hpow := pow_oneNorm_le_twoPoint p (x yi - x 0)
    have h1 := Real.log_le_log (pow_pos (show (0 : ℝ) < p from hp) _) hpow
    rw [Real.log_pow] at h1
    have hneg_log : -Real.log (p : ℝ) ≤ B :=
      (neg_log_le_log_subcriticalScale d hp).trans
        (by linarith only [Real.log_le_sub_one_of_pos (show 0 < B by linarith only [hB3])])
    have hone : (oneNorm (x yi - x 0) : ℝ) ≤ (d : ℝ) * (supNorm (x yi - x 0) : ℝ) := by
      exact_mod_cast oneNorm_le_mul_supNorm (x yi - x 0)
    have hneg_log_nn : 0 ≤ -Real.log (p : ℝ) :=
      neg_nonneg.2 (Real.log_nonpos (show (0 : ℝ) ≤ p from hp.le) p.property.2)
    calc -Real.log (twoPoint p 0 (x yi - x 0))
        ≤ (oneNorm (x yi - x 0) : ℝ) * (-Real.log (p : ℝ)) := by linarith only [h1]
      _ ≤ ((d : ℝ) * (supNorm (x yi - x 0) : ℝ)) * B :=
          mul_le_mul hone hneg_log hneg_log_nn (by positivity)
      _ = (d : ℝ) * B * (supNorm (x yi - x 0) : ℝ) := by ring
  have hdB_exp : (d : ℝ) * B ≤ Real.exp (S / (6 * (C : ℝ))) := by
    have : (d : ℝ) * B ≤ S / (6 * (C : ℝ)) := by
      have : 0 ≤ (d : ℝ) * B := by positivity
      linarith only [hdB_le, this]
    linarith only [this, Real.add_one_le_exp (S / (6 * (C : ℝ)))]
  have hsplit_exp : Real.exp (c1 * S) * Real.exp (S / (6 * (C : ℝ))) =
      Real.exp (S / (2 * (C : ℝ))) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c1]; field_simp [hCpos.ne']; ring
  have hmul_le : (d : ℝ) * B * Real.exp (c1 * S) ≤
      (d : ℝ) * B * (supNorm (x yi - x 0) : ℝ) := by
    calc (d : ℝ) * B * Real.exp (c1 * S)
        ≤ Real.exp (S / (6 * (C : ℝ))) * Real.exp (c1 * S) := by gcongr
      _ = Real.exp (S / (2 * (C : ℝ))) := by rw [mul_comm, hsplit_exp]
      _ ≤ (d : ℝ) * B * (supNorm (x yi - x 0) : ℝ) := hdist_gt.le.trans hdist_le
  exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- Scale and time estimates shared by the frame, probe, and arithmetic arguments. -/
structure RuleReadings (d b g C : ℕ) (ph : ScaleBlock) (cl : ClockBlock) (p : unitInterval)
    (P : PolyList ℕ) (x : ℕ → Site d) : Prop where
  /-- Positivity of the scale. -/
  scale_pos : 0 < ph.scale.eval (pairReading p x)
  /-- Smallness of the scale. -/
  scale_lt : ph.scale.eval (pairReading p x) < 1 / 2
  /-- Minimum time allowed by the first clock. -/
  time_ge : TimeLower d b g C (ph.scale.eval (pairReading p x))
    ((cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))
  /-- Each probe is exponentially far from the origin. -/
  probe_ge : ∀ i : Fin d, Real.exp (1 / (3 * (max C 1 : ℕ)) *
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)) ≤
    (supNorm (x (yLabel ph.labels cl.extraLabels d i.val) - x 0) : ℝ)
  /-- Precision available for rounding. -/
  absorb : Absorbs d b g C p P (ph.scale.eval (pairReading p x))
    ((cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x))

/-- The two clocks force the probe distances and the precision required for rounding. -/
theorem scale_hierarchy_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hph : ph.Sound d) (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d) {P : PolyList ℕ}
    {x : ℕ → Site d} (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P)
      (pairReading p x)) :
    RuleReadings d b g C_cl ph cl p P x := by
  let w := ph.scale.eval (pairReading p x)
  let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
  let c1 : ℝ := 1 / (3 * (max C_cl 1 : ℕ))
  let B := subcriticalScale d p
  let H := arithHeight d b g P
  set N := ruleMargin d b g C_cl
  set C := max C_cl 1
  have hCeq : C = C_cl := max_eq_left hcl.1
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by
      have h := ruleMargin_ge d b g C_cl
      have : 1 ≤ max C_cl 1 := le_max_right _ _
      omega
    exact_mod_cast this
  -- Read the scale and both clocks separately.
  have hacc_static : Accepts (staticTests ph cl d b) (pairReading p x) :=
    AcceptsWithin.left (AcceptsWithin.left hacc)
  have hacc_c2 : Accepts (cl.tests (clock2Off ph.labels cl.extraLabels)) (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left (AcceptsWithin.left hacc_static))
  have hacc_c1 : Accepts (cl.tests (clock1Off ph.labels)) (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left hacc_static)))
  have hacc_ph : Accepts ph.tests (pairReading p x) :=
    AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left hacc_static)))
  obtain ⟨hw_def, hw0, hw_half, hFw⟩ := hph p hp hpc x hacc_ph
  have hBw : B ≤ 1 / w := (subcriticalScale_le_fullSubcriticalScale d p).trans hFw
  obtain ⟨hS1_def, hS1_nn, hS1_ge0, hD1_ok, hC1_ub⟩ :=
    hcl.2 (clock1Off ph.labels) p hp hpc x hacc_c1
  obtain ⟨hS2_def, hS2_nn, hS2_ge0, hD2_ok, hC2_ub⟩ :=
    hcl.2 (clock2Off ph.labels cl.extraLabels) p hp hpc x hacc_c2
  have hB3 : 3 ≤ B := three_le_subcriticalScale d hp
  have h2w_ge_2B : 2 * B ≤ 2 / w := calc
    2 * B ≤ 2 * (1 / w) := by linarith only [hBw]
    _ = 2 / w := by ring
  have h2w_pos : 0 < 2 / w := by linarith only [hB3, h2w_ge_2B]
  have hH1 : (1 : ℝ) ≤ H := by
    have : 1 ≤ H := by unfold H arithHeight; omega
    exact_mod_cast this
  -- Scale test 1: `S1 > N * log (2 / w)`
  have hS1_gt : (N : ℝ) * Real.log (2 / w) <
      (cl.time (clock1Off ph.labels)).eval (pairReading p x) := by
    set E1 := cl.time (clock1Off ph.labels) - (N : ℚ) • (.log (.const 2) - .log ph.scale)
    have hmem : E1.testPos ∈ ruleTests ph cl N d b g P := by
      simp only [ruleTests, scaleForms, scaleFormsRaw, List.mem_append, List.mem_map, List.mem_cons]
      exact .inl (.inr ⟨E1, .inl rfl, rfl⟩)
    have hnn : E1.ArgsNonneg (pairReading p x) :=
      LogForm.argsNonneg_sub.2 ⟨hS1_nn, (LogForm.argsNonneg_smul _).2
        (LogForm.argsNonneg_sub.2 ⟨(LogForm.argsNonneg_log _).2 (by simp),
          (LogForm.argsNonneg_log _).2 hw0.le⟩)⟩
    have hpos := (hacc.eval_pos hnn hmem).2
    simp only [E1, LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_log, RatForm.eval_const,
      Rat.cast_natCast, Rat.cast_ofNat] at hpos
    rw [Real.log_div two_ne_zero hw0.ne']
    linarith
  have hNC_ge : (50 : ℝ) ≤ (N : ℝ) / (C : ℝ) := by
    rw [le_div_iff₀ hCpos]
    have hNge : 50 * C ≤ N := (by omega : 50 * C ≤ 100 * C).trans (ruleMargin_ge d b g C_cl)
    exact_mod_cast hNge
  have hex_D1 : ∃ D1 ∈ cl.dists (clock1Off ph.labels),
      (2 / w) ^ ((N : ℝ) / (C : ℝ)) / B - 1 < D1.eval (pairReading p x) := by
    by_contra hall
    push Not at hall
    set L1 : ℝ := (2 / w) ^ ((N : ℝ) / (C : ℝ)) / B - 1
    have hL1_nn : 0 ≤ L1 := by
      have hpow : (2 / w) ^ (1 : ℝ) ≤ (2 / w) ^ ((N : ℝ) / (C : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hB3, h2w_ge_2B])
          (by linarith only [hNC_ge])
      rw [Real.rpow_one] at hpow
      have hdiv : 1 ≤ (2 / w) ^ ((N : ℝ) / (C : ℝ)) / B :=
        (one_le_div (by linarith only [hB3])).2 (by linarith only [hB3, h2w_ge_2B, hpow])
      linarith only [hdiv]
    have hub := hC1_ub L1 hL1_nn hall
    rw [← hCeq] at hub
    have harg : B * (1 + L1) = (2 / w) ^ ((N : ℝ) / (C : ℝ)) := by
      dsimp only [L1]; field_simp [(by linarith only [hB3] : B ≠ 0)]; ring
    rw [harg, Real.log_rpow h2w_pos] at hub
    have hcancel : (C : ℝ) * ((N : ℝ) / (C : ℝ) * Real.log (2 / w)) =
        (N : ℝ) * Real.log (2 / w) := by
      field_simp [hCpos.ne']
    linarith only [hub, hcancel, hS1_gt]
  obtain ⟨D1, hD1_mem, hD1_gt⟩ := hex_D1
  have hD1_ok' := hD1_ok D1 hD1_mem
  have hS2_gt : D1.eval (pairReading p x) + (N : ℝ) * Real.log (2 * (H : ℝ) / w) < S := by
    set E2 := cl.time (clock2Off ph.labels cl.extraLabels) - D1 -
      (N : ℚ) • (.log (.const (2 * H : ℕ)) - .log ph.scale)
    have hmem : E2.testPos ∈ ruleTests ph cl N d b g P := by
      simp only [ruleTests, scaleForms, scaleFormsRaw, List.mem_append, List.mem_map, List.mem_cons]
      exact .inl (.inr ⟨E2, .inr (.inl ⟨D1, hD1_mem, rfl⟩), rfl⟩)
    have hnn : E2.ArgsNonneg (pairReading p x) :=
      LogForm.argsNonneg_sub.2 ⟨LogForm.argsNonneg_sub.2 ⟨hS2_nn, hD1_ok'.2.1⟩,
        (LogForm.argsNonneg_smul _).2 (LogForm.argsNonneg_sub.2
          ⟨(LogForm.argsNonneg_log _).2 (by simp), (LogForm.argsNonneg_log _).2 hw0.le⟩)⟩
    have hpos := (hacc.eval_pos hnn hmem).2
    simp only [E2, LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_log, RatForm.eval_const,
      Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hpos
    rw [Real.log_div (by positivity) hw0.ne']
    linarith
  have hH_le : (H : ℝ) ≤ Real.exp (S / (N : ℝ)) := by
    rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le hH1), le_div_iff₀ hNpos]
    have hH_lt : (H : ℝ) ≤ 2 * (H : ℝ) / w := by
      rw [le_div_iff₀ hw0]; nlinarith only [hw_half, hH1]
    have hlog_mono : Real.log (H : ℝ) ≤ Real.log (2 * (H : ℝ) / w) :=
      Real.log_le_log (by linarith only [hH1]) hH_lt
    nlinarith only [hD1_ok'.2.2, hS2_gt, hlog_mono, hNpos]
  have hS_low : (2 / w) ^ ((N : ℝ) / (2 * (C : ℝ))) ≤ S := by
    have hlog_ge1 : 1 ≤ (N : ℝ) * Real.log (2 * (H : ℝ) / w) := by
      have hge4 : (4 : ℝ) ≤ 2 * (H : ℝ) / w := by
        have : 2 * (1 : ℝ) / w ≤ 2 * (H : ℝ) / w := by gcongr
        linarith only [this, hB3, h2w_ge_2B]
      have hl4 : (1 / 2 : ℝ) ≤ Real.log (2 * (H : ℝ) / w) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        have h2 := Real.log_le_log (by norm_num)
          (show (2 : ℝ) ≤ 2 * (H : ℝ) / w by linarith only [hge4])
        linarith only [h1, h2]
      have hN2 : (2 : ℝ) ≤ N := by
        have h100 : 2 ≤ 100 * max C_cl 1 := by
          have : 1 ≤ max C_cl 1 := le_max_right _ _; omega
        exact_mod_cast h100.trans (ruleMargin_ge d b g C_cl)
      nlinarith only [hl4, hN2]
    have hdiv_ge : (2 / w) ^ ((N : ℝ) / (2 * (C : ℝ))) ≤ (2 / w) ^ ((N : ℝ) / (C : ℝ)) / B := by
      have hB_le : B ≤ (2 / w) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hB3, h2w_ge_2B]
      have hexp : (N : ℝ) / (2 * (C : ℝ)) + 1 ≤ (N : ℝ) / (C : ℝ) := by
        have : (N : ℝ) / (2 * (C : ℝ)) = ((N : ℝ) / (C : ℝ)) / 2 := by ring
        linarith only [this, hNC_ge]
      rw [le_div_iff₀ (by linarith only [hB3])]
      calc (2 / w) ^ ((N : ℝ) / (2 * (C : ℝ))) * B
          ≤ (2 / w) ^ ((N : ℝ) / (2 * (C : ℝ))) * (2 / w) ^ (1 : ℝ) := by gcongr
        _ = (2 / w) ^ ((N : ℝ) / (2 * (C : ℝ)) + 1) := (Real.rpow_add h2w_pos _ _).symm
        _ ≤ (2 / w) ^ ((N : ℝ) / (C : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hB3, h2w_ge_2B]) hexp
    linarith only [hS2_gt, hD1_gt, hlog_ge1, hdiv_ge]
  obtain ⟨hdB_le, habsorb⟩ := ruleMargin_absorb hd hp hw0 hFw hS_low hH_le
  have hex_D2 : ∃ D2 ∈ cl.dists (clock2Off ph.labels cl.extraLabels),
      Real.exp (S / (2 * (C : ℝ))) < D2.eval (pairReading p x) := by
    by_contra hall
    push Not at hall
    set L2 : ℝ := Real.exp (S / (2 * (C : ℝ)))
    have hub := hC2_ub L2 (Real.exp_pos _).le hall
    rw [← hCeq] at hub
    have hS0 : 0 ≤ S := (Real.rpow_nonneg h2w_pos.le _).trans hS_low
    have h1L2 : 1 + L2 ≤ 2 * L2 := by
      have hL2_ge1 : 1 ≤ L2 := Real.one_le_exp (div_nonneg hS0 (by positivity))
      linarith only [hL2_ge1]
    have h2B_lt : 2 * B < Real.exp (S / (2 * (C : ℝ))) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 2 * B ≤ 2 * (d : ℝ) * B := by nlinarith only [hd2, hB3]
      have h2 : S / (6 * (C : ℝ)) ≤ S / (2 * (C : ℝ)) := by
        have ha : S / (6 * (C : ℝ)) = (1 / 6) * (S / (C : ℝ)) := by ring
        have hb' : S / (2 * (C : ℝ)) = (1 / 2) * (S / (C : ℝ)) := by ring
        linarith only [ha, hb', div_nonneg hS0 hCpos.le]
      linarith only [h1, hdB_le, h2, Real.add_one_le_exp (S / (2 * (C : ℝ)))]
    have hprod_lt : B * (1 + L2) < Real.exp (S / (C : ℝ)) := by
      calc B * (1 + L2) ≤ B * (2 * L2) := by gcongr
        _ = (2 * B) * L2 := by ring
        _ < L2 * L2 := mul_lt_mul_of_pos_right h2B_lt (Real.exp_pos _)
        _ = Real.exp (S / (2 * (C : ℝ)) + S / (2 * (C : ℝ))) := (Real.exp_add _ _).symm
        _ = Real.exp (S / (C : ℝ)) := by congr 1; field_simp [hCpos.ne']; ring
    have hlog_lt : Real.log (B * (1 + L2)) < S / (C : ℝ) :=
      (Real.log_lt_iff_lt_exp (by positivity)).2 hprod_lt
    have hmul_lt := mul_lt_mul_of_pos_left hlog_lt hCpos
    rw [mul_div_cancel₀ _ hCpos.ne'] at hmul_lt
    linarith only [hub, hmul_lt]
  obtain ⟨D2, hD2_mem, hD2_gt⟩ := hex_D2
  have hD2_ok' := hD2_ok D2 hD2_mem
  have hYi : ∀ i : Fin d, Real.exp (c1 * S) ≤
      (supNorm (x (yLabel ph.labels cl.extraLabels d i.val) - x 0) : ℝ) :=
    supNorm_yLabel_ge_of_accepts hd hp hacc hw0 hw_half hCpos hdB_le hD2_mem hD2_ok'.2.1 hD2_gt
  exact ⟨hw0, hw_half, hS_low, hYi, habsorb⟩

/-- From `frameTests`, every frame step `U_j - A` and every probe shift `Y_i' - Y_i` is nonzero
and has sup-norm at most `stepBound d`. -/
theorem frame_short_steps_of_accepts {d b g N : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p)
    (hpc : p < criticalBias d) {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl N d b g P) (pairReading p x)) :
    (∀ j : Fin d, x 0 ≠ x (uLabel ph.labels cl.extraLabels j.val) ∧
      supNorm (x (uLabel ph.labels cl.extraLabels j.val) - x 0) ≤ stepBound d) ∧
    (∀ i : Fin d, x (yLabel ph.labels cl.extraLabels d i.val) ≠
      x (y'Label ph.labels cl.extraLabels d i.val) ∧
      supNorm (x (y'Label ph.labels cl.extraLabels d i.val) -
        x (yLabel ph.labels cl.extraLabels d i.val)) ≤ stepBound d) := by
  have hacc_fr : Accepts (frameTests ph cl d) (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left (AcceptsWithin.left (AcceptsWithin.left hacc)))
  simp only [frameTests, frameTestsRaw] at hacc_fr
  set u0 := uLabel ph.labels cl.extraLabels 0
  set c0 := cLabel ph.labels cl.extraLabels d
  have hacc_anc : Accepts
      [(1 - pairVar u0 0).neZero, (1 - pairVar 0 c0).neZero,
       (pairVar u0 c0 - pairVar u0 0 * pairVar 0 c0) ^ 2 /
         (.const (shortStepConst d) * pairVar u0 0 ^ 5 * pairVar 0 c0 ^ 2)]
      (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left hacc_fr)
  set shortPairs : List (ℕ × ℕ) :=
    ((List.range d).map fun j => (0, uLabel ph.labels cl.extraLabels j)) ++
    ((List.range d).map fun i =>
      (yLabel ph.labels cl.extraLabels d i, y'Label ph.labels cl.extraLabels d i))
  have hacc_sh : Accepts (shortPairs.flatMap fun e =>
      [(1 - pairVar e.1 e.2).neZero,
       (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4)]) (pairReading p x) :=
    AcceptsWithin.right hacc_fr
  have hne : ∀ a b, (1 - pairVar a b).neZero.Defined (pairReading p x) → x a ≠ x b :=
    fun a b hab e => (RatForm.defined_neZero.1 hab).2 (by
      rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
        eval_pairVar, e, twoPoint_self, sub_self])
  have hu0_ne : x u0 ≠ x 0 :=
    hne u0 0 (hacc_anc.defined (List.mem_cons_self))
  have hc0_ne : x 0 ≠ x c0 :=
    hne 0 c0 (hacc_anc.defined (List.mem_cons_of_mem _ List.mem_cons_self))
  have hres : shortStepResidual p (x u0) (x 0) (x c0) < 1 := by
    have hlt := hacc_anc.abs_eval_lt_one
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine lt_of_abs_lt (lt_of_eq_of_lt (congrArg _ ?_) hlt)
    simp [shortStepResidual_def]
  have hpair : ∀ e ∈ shortPairs,
      x e.1 ≠ x e.2 ∧ supNorm (x e.2 - x e.1) ≤ stepBound d := by
    intro e he
    have hmem1 : (1 - pairVar e.1 e.2).neZero ∈
        shortPairs.flatMap (fun e => [(1 - pairVar e.1 e.2).neZero,
          (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4)]) :=
      List.mem_flatMap.2 ⟨e, he, List.mem_cons_self⟩
    have hmem2 : (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4) ∈
        shortPairs.flatMap (fun e => [(1 - pairVar e.1 e.2).neZero,
          (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4)]) :=
      List.mem_flatMap.2 ⟨e, he, List.mem_cons_of_mem _ List.mem_cons_self⟩
    have h1 := hne e.1 e.2 (hacc_sh.defined hmem1)
    have hdef2 := hacc_sh.defined hmem2
    have hlt2 := hacc_sh.abs_eval_lt_one hmem2
    have hq : 2 * d + 4 ≠ 0 := by omega
    simp only [RatForm.defined_pow hq, RatForm.defined_div, RatForm.eval_mul, RatForm.eval_const,
      eval_pairVar, ne_eq, mul_eq_zero, not_or] at hdef2
    have hT : 0 < twoPoint p (x e.1) (x e.2) := (twoPoint_nonneg p _ _).lt_of_ne' hdef2.2.2.2
    rw [RatForm.eval_pow, abs_pow, pow_lt_one_iff_of_nonneg (abs_nonneg _) hq, RatForm.eval_div,
      RatForm.eval_mul, RatForm.eval_const, eval_pairVar, eval_pairVar, Rat.cast_ofNat,
      abs_of_nonneg (div_nonneg (twoPoint_nonneg p _ _) (by positivity)),
      div_lt_one (by positivity)] at hlt2
    have hhalf : twoPoint p (x u0) (x 0) / 2 < twoPoint p (x e.1) (x e.2) := by linarith
    exact ⟨h1, supNorm_sub_le_stepBound hd hp hpc hu0_ne hc0_ne hres hhalf⟩
  refine ⟨fun j => hpair _ (List.mem_append_left _
      (List.mem_map.2 ⟨j.val, List.mem_range.2 j.isLt, rfl⟩)),
    fun i => hpair _ (List.mem_append_right _
      (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩))⟩

/-- From `markRange`, every arithmetic mark `X_k` satisfies `supNorm (X_k - A) ≤ B * S_2`. -/
theorem mark_supNorm_le_of_accepts {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d) {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (k : Fin (numMarks d b)) :
    (supNorm (x (markLabel ph.labels cl.extraLabels d k.val) - x 0) : ℝ) ≤
      subcriticalScale d p *
        (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x) := by
  have hacc_static : Accepts (staticTests ph cl d b) (pairReading p x) :=
    AcceptsWithin.left (AcceptsWithin.left hacc)
  have hacc_c2 : Accepts (cl.tests (clock2Off ph.labels cl.extraLabels)) (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left (AcceptsWithin.left hacc_static))
  have hacc_ro : Accepts (readoutTests ph cl d b) (pairReading p x) :=
    AcceptsWithin.right hacc_static
  obtain ⟨-, hS2_nn, -, -, -⟩ := hcl.2 (clock2Off ph.labels cl.extraLabels) p hp hpc x hacc_c2
  set S2 := cl.time (clock2Off ph.labels cl.extraLabels)
  set Xk := markLabel ph.labels cl.extraLabels d k.val
  have hmem : (-S2).testExpMul ((pairVar 0 Xk)⁻¹) ∈ readoutTests ph cl d b := by
    simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inl (.inr ⟨k.val, k.isLt, rfl⟩))
  have hnn : (-S2).ArgsNonneg (pairReading p x) := LogForm.argsNonneg_neg.2 hS2_nn
  obtain ⟨-, -, hlt⟩ := hacc_ro.abs_eval_lt_exp hnn hmem
  rw [LogForm.eval_neg, neg_neg, RatForm.eval_inv, eval_pairVar,
    abs_of_pos (inv_pos.2 (twoPoint_pos hp _ _))] at hlt
  have htp : Real.exp (-S2.eval (pairReading p x)) < twoPoint p (x 0) (x Xk) := by
    have h1 := (inv_lt_comm₀ (twoPoint_pos hp _ _) (Real.exp_pos _)).1 hlt
    rwa [← Real.exp_neg] at h1
  have hlog : logDist p (x 0) (x Xk) < S2.eval (pairReading p x) := by
    rw [logDist_def]
    have h2 := Real.log_lt_log (Real.exp_pos _) htp
    rw [Real.log_exp] at h2
    linarith
  have hl : 0 < invCorrLength d p := invCorrLength_pos (by omega) hp hpc
  exact (supNorm_sub_le_mul_logDist (x 0) (x Xk) hl).trans
    (mul_le_mul_of_nonneg_left hlog.le (subcriticalScale_pos d p).le)

end Percolation.Lattice.UniformFlag
