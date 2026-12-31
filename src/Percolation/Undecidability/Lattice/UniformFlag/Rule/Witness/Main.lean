/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.Main
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Degree
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Witness.Readout

/-!
# An accepted placement from a positive root

Outline: `GUIDE.md` §10.18. Choose the scale block and the first clock before sending the second
clock to infinity. The placements agree on earlier labels, and the remaining residuals tend to
zero or stay within their prescribed budgets.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- First fix the scale block and an integer tuple, then select the first clock.
The second clock and the distant probes may still vary. -/
private theorem witness_clock1_choice {d b g N : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} (hph0 : 1 ≤ ph.labels)
    (hph_su : ph.scale.UsesOnly (labelPairs ph.labels))
    (hph_c : ph.Complete d) (hcl_c : cl.Complete d)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hsol : P.HasPosRoot) :
    ∃ (f_ph x1 : ℕ → Site d) (w0 : ℝ) (M : ℕ) (y : ℕ → ℕ),
      f_ph 0 = 0 ∧ x1 0 = 0 ∧ (∀ k < ph.labels, x1 k = f_ph k) ∧
      (∀ x : ℕ → Site d, (∀ k < ph.labels, x k = f_ph k) →
        AcceptsWithin (1 / 16) ph.tests (pairReading p x) ∧
        ph.scale.Defined (pairReading p x) ∧
        ph.scale.eval (pairReading p x) = w0) ∧
      0 < w0 ∧ w0 < (Real.exp (invCorrLength d p) - 1) / 16 ∧
      w0 < twoPoint p 0 (step (⟨0, by omega⟩ : Fin d)) / (16 * (d : ℝ)) ∧
      2 ≤ M ∧ 1 / (w0 * (M : ℝ)) < 1 / 8 ∧
      2 * Real.exp (-(invCorrLength d p * (M : ℝ))) < 1 / (8 * ((b : ℝ) + 1)) ∧
      (∀ s ≤ b, M ≤ y s) ∧ y b = M ∧
      (intCheckPoly d b).eval (fun i => (y i : ℝ)) = 0 ∧
      (coprimeCheckPoly b).eval (fun i => (y i : ℝ)) = 0 ∧
      (clearedTargetPoly b g P).eval (fun i => (y i : ℝ)) = 0 ∧
      AcceptsWithin (1 / 16) (cl.tests (clock1Off ph.labels)) (pairReading p x1) ∧
      AcceptsWithin (1 / 16)
        [(cl.time (clock1Off ph.labels) - (N : ℚ) • (.log (.const 2) - .log ph.scale)).testPos]
        (pairReading p x1) ∧
      ∀ D1 ∈ cl.dists (clock1Off ph.labels), D1.Defined (pairReading p x1) := by
  let e0 : Fin d := ⟨0, by omega⟩
  set lam : ℝ := invCorrLength d p
  have hlam_pos : 0 < lam := invCorrLength_pos (by omega) hp hpc
  have hexp_lam_gt : 1 < Real.exp lam := Real.one_lt_exp_iff.2 hlam_pos
  have htp_pos : 0 < twoPoint p 0 (step e0) := twoPoint_pos hp 0 (step e0)
  set ε_ph : ℝ := min (1 / 16)
    (min ((Real.exp lam - 1) / 16) (twoPoint p 0 (step e0) / (16 * (d : ℝ))))
  have hε_pos : 0 < ε_ph := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact lt_min (by norm_num) (lt_min (by linarith only [hexp_lam_gt]) (by positivity))
  obtain ⟨f_ph, hf_ph0, hf_ph⟩ := hph_c p hp hpc ε_ph hε_pos
  have hph_base := hf_ph f_ph fun _ _ => rfl
  set w0 : ℝ := ph.scale.eval (pairReading p f_ph)
  have hw0_pos : 0 < w0 := hph_base.2.2.1
  have hw0_lt : w0 < ε_ph := hph_base.2.2.2
  have hw0_g : w0 < (Real.exp lam - 1) / 16 :=
    hw0_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw0_u : w0 < twoPoint p 0 (step e0) / (16 * (d : ℝ)) :=
    hw0_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set M : ℕ := max 2 (max (Nat.ceil (8 / w0) + 1)
    (Nat.ceil (Real.log (16 * ((b : ℝ) + 1)) / lam) + 1))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_w : 1 / (w0 * (M : ℝ)) < 1 / 8 := by
    have h1 : 8 / w0 < (M : ℝ) := by
      have h3 : ((Nat.ceil (8 / w0) + 1 : ℕ) : ℝ) ≤ M := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
      push_cast at h3; linarith only [Nat.le_ceil (8 / w0), h3]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    rw [div_lt_div_iff₀ (mul_pos hw0_pos hMpos) (by norm_num), one_mul, one_mul]
    linarith only [(div_lt_iff₀ hw0_pos).1 h1]
  have hM_sign : 2 * Real.exp (-(lam * (M : ℝ))) < 1 / (8 * ((b : ℝ) + 1)) := by
    have h1 : Real.log (16 * ((b : ℝ) + 1)) / lam < (M : ℝ) := by
      have hle : Nat.ceil (Real.log (16 * ((b : ℝ) + 1)) / lam) + 1 ≤ M :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h3 : ((Nat.ceil (Real.log (16 * ((b : ℝ) + 1)) / lam) + 1 : ℕ) : ℝ) ≤ M := by
        exact_mod_cast hle
      push_cast at h3; linarith only [Nat.le_ceil (Real.log (16 * ((b : ℝ) + 1)) / lam), h3]
    have h2 : Real.log (16 * ((b : ℝ) + 1)) < lam * (M : ℝ) := by
      linarith only [(div_lt_iff₀ hlam_pos).1 h1]
    have h3 : 16 * ((b : ℝ) + 1) < Real.exp (lam * (M : ℝ)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 16 * ((b : ℝ) + 1))]
      exact Real.exp_lt_exp.2 h2
    rw [Real.exp_neg, lt_div_iff₀ (by positivity)]
    have h4 : 2 * (Real.exp (lam * (M : ℝ)))⁻¹ * (8 * ((b : ℝ) + 1)) =
        (16 * ((b : ℝ) + 1)) / Real.exp (lam * (M : ℝ)) := by ring
    rwa [h4, div_lt_one (Real.exp_pos _)]
  obtain ⟨y, hy_ge, hy_b, hG1_zero, hG2_zero, hG3_zero⟩ :=
    witness_arith_zeros (d := d) hP hgP hsol (M := M)
  obtain ⟨f_c1, _, _, _, _, hf_c1⟩ := hcl_c (clock1Off ph.labels) hph0 p hp hpc
  let x1 : ℕ → ℕ → Site d := fun h k =>
    if k < ph.labels then f_ph k
    else if k < clock2Off ph.labels cl.extraLabels then f_c1 h k
    else 0
  have hx1_0 : ∀ h, x1 h 0 = 0 := fun h => by
    simp only [x1, show 0 < ph.labels by omega, ↓reduceIte, hf_ph0]
  have hx1_c1 : ∀ h k, k < cl.extraLabels → x1 h (clock1Off ph.labels + k) =
      f_c1 h (clock1Off ph.labels + k) := fun h k hk => by
    simp only [x1, clock1Off, clock2Off, show ¬(ph.labels + k < ph.labels) by omega,
      show ph.labels + k < ph.labels + cl.extraLabels by omega, ↓reduceIte]
  have hc1_spec := hf_c1 x1 hx1_0 hx1_c1
  have hS1_top : Tendsto (fun h => (cl.time (clock1Off ph.labels)).eval (pairReading p (x1 h)))
      atTop atTop := by
    have hcoeff : 0 < ((d : ℝ) - 1) / 2 := by
      have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith only [h2d]
    have hlog : Tendsto (fun h : ℕ => ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hcoeff
    exact (hc1_spec.2.1.add_atTop hlog).congr fun h => by ring
  have hw_x1_def : ∀ h, ph.scale.Defined (pairReading p (x1 h)) := fun h =>
    (hf_ph (x1 h) fun k hk => by simp [x1, hk]).2.1
  have hw_x1_eq : ∀ h, ph.scale.eval (pairReading p (x1 h)) = w0 := fun h =>
    hph_su.eval_congr fun e he => by
      simp only [pairReading, x1, (he.1.trans he.2), he.2, ↓reduceIte]
  set f1 := cl.time (clock1Off ph.labels) - (N : ℚ) • (.log (.const 2) - .log ph.scale)
  have hf1_van : f1.testPos.Vanishes atTop fun h => pairReading p (x1 h) := by
    refine LogForm.vanishes_testPos ?_ ?_
    · filter_upwards [hc1_spec.2.2] with h hh
      refine LogForm.defined_sub.2 ⟨hh.1, (LogForm.defined_smul _).2
        (LogForm.defined_sub.2 ⟨(LogForm.defined_log _).2 ⟨RatForm.defined_const _, by norm_num⟩,
          (LogForm.defined_log _).2 ⟨hw_x1_def h, by rw [hw_x1_eq h]; exact hw0_pos⟩⟩)⟩
    · refine (hS1_top.atTop_add
        (tendsto_const_nhds (x := -((N : ℝ) * (Real.log 2 - Real.log w0))))).congr fun h => by
        simp only [f1, LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_log, RatForm.eval_const,
          hw_x1_eq h, Rat.cast_natCast, Rat.cast_ofNat]; ring
  have hev_c1 : ∀ᶠ h : ℕ in atTop,
      AcceptsWithin (1 / 16) (cl.tests (clock1Off ph.labels)) (pairReading p (x1 h)) ∧
      AcceptsWithin (1 / 16) [f1.testPos] (pairReading p (x1 h)) ∧
      ∀ D1 ∈ cl.dists (clock1Off ph.labels), D1.Defined (pairReading p (x1 h)) := by
    filter_upwards [eventually_acceptsWithin (c := 1 / 16) (by norm_num) hc1_spec.1,
      eventually_acceptsWithin (c := 1 / 16) (by norm_num) (List.forall_mem_singleton.2 hf1_van),
      hc1_spec.2.2] with h h1 h2 h3
    exact ⟨h1, h2, fun D1 hD1 => (h3.2 D1 hD1).1⟩
  obtain ⟨h1, hh1_c1, hh1_f1, hh1_ddef⟩ := hev_c1.exists
  refine ⟨f_ph, x1 h1, w0, M, y, hf_ph0, hx1_0 h1, fun k hk => by simp [x1, hk],
    fun x hx => ⟨((hf_ph x hx).1).mono (min_le_left _ _), (hf_ph x hx).2.1,
      hph_su.eval_congr fun e he => by
        simp only [pairReading, hx e.1 (he.1.trans he.2), hx e.2 he.2]⟩,
    hw0_pos, hw0_g, hw0_u, hM2, hM_w, hM_sign, hy_ge, hy_b, hG1_zero, hG2_zero, hG3_zero,
    hh1_c1, hh1_f1, hh1_ddef⟩

/-- Scale-comparison (`scaleForms`) and arithmetic (`arithTests`) acceptance along `x h`. -/
private theorem witness_scale_arith_accepts {d b g N : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock}
    (hcl_dists : ∀ o M, o + cl.extraLabels ≤ M → ∀ E ∈ cl.dists o, E.UsesOnly (labelPairs M))
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    (hEdec : E.decayConst = 1)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g)
    {x1 : ℕ → Site d} {x : ℕ → ℕ → Site d} {w0 CL2 : ℝ} {y : ℕ → ℕ}
    (hw0_pos : 0 < w0)
    (hG1_zero : (intCheckPoly d b).eval (fun i => (y i : ℝ)) = 0)
    (hG2_zero : (coprimeCheckPoly b).eval (fun i => (y i : ℝ)) = 0)
    (hG3_zero : (clearedTargetPoly b g P).eval (fun i => (y i : ℝ)) = 0)
    (hx_0 : ∀ h, x h 0 = 0)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hcongr_c1 : ∀ h, ∀ e ∈ labelPairs (clock2Off ph.labels cl.extraLabels),
      pairReading p (x h) e = pairReading p x1 e)
    (hw_x_def : ∀ h, ph.scale.Defined (pairReading p (x h)))
    (hw_x_eq : ∀ h, ph.scale.eval (pairReading p (x h)) = w0)
    (hh1_ddef : ∀ D1 ∈ cl.dists (clock1Off ph.labels), D1.Defined (pairReading p x1))
    (hacc_f1 : ∀ h, AcceptsWithin (1 / 16)
      [(cl.time (clock1Off ph.labels) - (N : ℚ) • (.log (.const 2) - .log ph.scale)).testPos]
      (pairReading p (x h)))
    (hc2_ev : ∀ᶠ h in atTop,
      (cl.time (clock2Off ph.labels cl.extraLabels)).Defined (pairReading p (x h)) ∧
      ∀ D2 ∈ cl.dists (clock2Off ph.labels cl.extraLabels),
        D2.Defined (pairReading p (x h)) ∧ D2.eval (pairReading p (x h)) ≤ CL2 * (h : ℝ) ^ 3)
    (hS2_top : Tendsto (fun h =>
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p (x h))) atTop atTop)
    (hslot_lim : ∀ s ≤ b + 2,
      (∀ᶠ h in atTop, (slotForm ph.labels cl.extraLabels d s).Defined (pairReading p (x h))) ∧
      Tendsto (fun h => (slotForm ph.labels cl.extraLabels d s).eval (pairReading p (x h)))
        atTop (𝓝 (y s : ℝ))) :
    ∀ᶠ h in atTop,
      AcceptsWithin (3 / 16)
        ((scaleForms ph cl N d (arithHeight d b g P)).map LogForm.testPos) (pairReading p (x h)) ∧
      AcceptsWithin (1 / 16) (arithTests ph.labels cl.extraLabels d b g P)
        (pairReading p (x h)) := by
  set lam : ℝ := invCorrLength d p
  have hlam_pos : 0 < lam := invCorrLength_pos (by omega) hp hpc
  set S2 := cl.time (clock2Off ph.labels cl.extraLabels)
  have hS2_def : ∀ᶠ h in atTop, S2.Defined (pairReading p (x h)) := hc2_ev.mono fun _ hh => hh.1
  have hev_scale : ∀ᶠ h in atTop, AcceptsWithin (3 / 16)
      ((scaleForms ph cl N d (arithHeight d b g P)).map LogForm.testPos)
      (pairReading p (x h)) := by
    unfold scaleForms scaleFormsRaw; rw [List.map_cons, List.map_append]
    have hev_f2 : ∀ᶠ h in atTop, AcceptsWithin (1 / 16)
        (((cl.dists (clock1Off ph.labels)).map fun D1 =>
          S2 - D1 - (N : ℚ) • (.log (.const (2 * arithHeight d b g P : ℕ)) - .log ph.scale)).map
          LogForm.testPos) (pairReading p (x h)) := by
      refine eventually_acceptsWithin (c := 1 / 16) (by norm_num) fun r hr => ?_
      rw [List.mem_map] at hr; obtain ⟨E0, hE0, rfl⟩ := hr
      rw [List.mem_map] at hE0; obtain ⟨D1, hD1, rfl⟩ := hE0
      have hD1_u := hcl_dists (clock1Off ph.labels) (clock2Off ph.labels cl.extraLabels)
        (by unfold clock1Off clock2Off; omega) D1 hD1
      have hD1_def : ∀ h, D1.Defined (pairReading p (x h)) := fun h =>
        (hD1_u.defined_congr (hcongr_c1 h)).2 (hh1_ddef D1 hD1)
      have hD1_eq : ∀ h, D1.eval (pairReading p (x h)) = D1.eval (pairReading p x1) := fun h =>
        hD1_u.eval_congr (hcongr_c1 h)
      have hHpos : (0 : ℝ) < (2 * arithHeight d b g P : ℕ) := by
        have : 1 ≤ arithHeight d b g P := by unfold arithHeight; omega
        exact_mod_cast (by omega : 0 < 2 * arithHeight d b g P)
      refine LogForm.vanishes_testPos ?_ ?_
      · filter_upwards [hS2_def] with h hsd
        exact LogForm.defined_sub.2 ⟨LogForm.defined_sub.2 ⟨hsd, hD1_def h⟩,
          (LogForm.defined_smul _).2 (LogForm.defined_sub.2
            ⟨(LogForm.defined_log _).2 ⟨RatForm.defined_const _, by
                rw [RatForm.eval_const, Rat.cast_natCast]; exact hHpos⟩,
              (LogForm.defined_log _).2 ⟨hw_x_def h, by rw [hw_x_eq h]; exact hw0_pos⟩⟩)⟩
      · refine (hS2_top.atTop_add (tendsto_const_nhds (x := -D1.eval (pairReading p x1) -
            (N : ℝ) * (Real.log ((2 * arithHeight d b g P : ℕ) : ℝ) - Real.log w0)))).congr
            fun h => by
          simp only [LogForm.eval_sub, LogForm.eval_smul, LogForm.eval_log, RatForm.eval_const,
            hD1_eq h, hw_x_eq h, Rat.cast_natCast]; ring
    have hev_f3 : ∀ᶠ h in atTop, AcceptsWithin (1 / 16)
        (((cl.dists (clock2Off ph.labels cl.extraLabels)).flatMap fun D2 =>
          (List.range d).map fun i =>
            pairLog 0 (yLabel ph.labels cl.extraLabels d i) - D2 + .log ph.scale).map
          LogForm.testPos) (pairReading p (x h)) := by
      refine eventually_acceptsWithin (c := 1 / 16) (by norm_num) fun r hr => ?_
      rw [List.mem_map] at hr; obtain ⟨E0, hE0, rfl⟩ := hr
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hE0
      obtain ⟨D2, hD2, i, hi, rfl⟩ := hE0
      refine LogForm.vanishes_testPos ?_ ?_
      · filter_upwards [hc2_ev] with h hh
        exact LogForm.defined_add.2 ⟨LogForm.defined_sub.2
          ⟨LogForm.defined_neg.2 ((LogForm.defined_log _).2 ⟨defined_pairVar _ _ _, by
              rw [eval_pairVar]; exact twoPoint_pos hp _ _⟩), (hh.2 D2 hD2).1⟩,
          (LogForm.defined_log _).2 ⟨hw_x_def h, by rw [hw_x_eq h]; exact hw0_pos⟩⟩
      · refine tendsto_atTop_mono' atTop ?_
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := Real.log w0)))
        have hbig : ∀ᶠ h : ℕ in atTop, 1 ≤ h ∧ (CL2 + 1) / lam ≤ (h : ℝ) :=
          (eventually_ge_atTop 1).and
            (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((CL2 + 1) / lam))
        filter_upwards [hc2_ev, hbig] with h hh ⟨hh1, hhbig⟩
        have hD2_le : D2.eval (pairReading p (x h)) ≤ CL2 * (h : ℝ) ^ 3 := (hh.2 D2 hD2).2
        have hpair_ge : lam * (h : ℝ) ^ (d + 4) ≤
            (pairLog 0 (yLabel ph.labels cl.extraLabels d i)).eval (pairReading p (x h)) := by
          rw [eval_pairLog, hx_0 h, hx_Y h ⟨i, hi⟩]
          have hdec := E.le_exp_neg_norm ((h ^ (d + 4)) • step ⟨i, hi⟩)
          rw [hEdec, one_mul] at hdec
          have hnorm_eq : E.norm (fun k => ((((h ^ (d + 4)) • step ⟨i, hi⟩) k : ℤ) : ℝ)) =
              lam * (h : ℝ) ^ (d + 4) := by
            have h1 : (fun k => ((((h ^ (d + 4)) • step ⟨i, hi⟩) k : ℤ) : ℝ)) =
                ((h : ℝ) ^ (d + 4)) • Pi.single (⟨i, hi⟩ : Fin d) (1 : ℝ) := by
              ext k; simp [step_apply, Pi.single_apply]
            rw [h1, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
              hEnorm, decayNorm_single p ⟨i, hi⟩, mul_comm]
          rw [hnorm_eq] at hdec
          have hlog := Real.log_le_log (twoPoint_pos hp _ _) hdec
          rw [Real.log_exp] at hlog; linarith only [hlog]
        have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
        have hpow_ge : (h : ℝ) ^ 4 ≤ (h : ℝ) ^ (d + 4) := pow_le_pow_right₀ hh1R (by omega)
        have hlam_h : CL2 + 1 ≤ lam * (h : ℝ) := by linarith only [(div_le_iff₀ hlam_pos).1 hhbig]
        have hstep1 : (CL2 + 1) * (h : ℝ) ^ 3 ≤ lam * (h : ℝ) ^ (d + 4) := by
          calc (CL2 + 1) * (h : ℝ) ^ 3 ≤ (lam * (h : ℝ)) * (h : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_right hlam_h (by positivity)
            _ = lam * (h : ℝ) ^ 4 := by ring
            _ ≤ lam * (h : ℝ) ^ (d + 4) := mul_le_mul_of_nonneg_left hpow_ge hlam_pos.le
        have hh3_ge : (h : ℝ) ≤ (h : ℝ) ^ 3 := by
          calc (h : ℝ) = (h : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (h : ℝ) ^ 3 := pow_le_pow_right₀ hh1R (by omega)
        simp only [LogForm.eval_add, LogForm.eval_sub, LogForm.eval_log, hw_x_eq h]
        linarith only [hpair_ge, hD2_le, hstep1, hh3_ge]
    filter_upwards [hev_f2, hev_f3] with h h2 h3
    change AcceptsWithin (3 / 16) ([_] ++ _ ++ _) (pairReading p (x h))
    exact (((hacc_f1 h).append h2).append h3).mono (by norm_num)
  have hev_arith : ∀ᶠ h in atTop, AcceptsWithin (1 / 16)
      (arithTests ph.labels cl.extraLabels d b g P) (pairReading p (x h)) := by
    have hvan_arith : ∀ F : PolyList ℕ, F.UsesOnly {i | i < b + 3} → F.degree ≤ arithDeg d b g →
        F.eval (fun i => (y i : ℝ)) = 0 →
        (.const ((2 * frameDenom d ^ arithDeg d b g : ℕ) : ℚ) *
          PolyList.comp (b + 3) (arithDeg d b g) F (slotForm ph.labels cl.extraLabels d)).Vanishes
          atTop (fun h => pairReading p (x h)) := fun F hFu hFd hF0 => by
      have hdef_all : ∀ᶠ h in atTop, ∀ s < b + 3,
          (slotForm ph.labels cl.extraLabels d s).Defined (pairReading p (x h)) := by
        exact (eventually_all_finite (Set.finite_Iio (b + 3))).2 fun s hs =>
          (hslot_lim s (Nat.le_of_lt_succ hs)).1
      refine ⟨hdef_all.mono fun h hh =>
        RatForm.defined_mul.2 ⟨RatForm.defined_const _, PolyList.defined_comp.2 hh⟩, ?_⟩
      have hpoly_lim : Tendsto (fun h => F.eval fun s =>
          (slotForm ph.labels cl.extraLabels d s).eval (pairReading p (x h)))
          atTop (𝓝 (F.eval fun s => (y s : ℝ))) := by
        unfold PolyList.eval
        refine tendsto_list_sum F fun t ht => ?_
        refine (tendsto_list_prod t.2 fun s hs => ?_).const_mul (t.1 : ℝ)
        have hs' : s < b + 3 := hFu t ht s hs
        exact (hslot_lim s (by omega)).2
      rw [hF0] at hpoly_lim
      have hmul := hpoly_lim.const_mul (((2 * frameDenom d ^ arithDeg d b g : ℕ) : ℚ) : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr' (hdef_all.mono fun h hh => ?_)
      dsimp only; rw [RatForm.eval_mul, RatForm.eval_const, PolyList.eval_comp hFu hFd hh]
    refine eventually_acceptsWithin (c := 1 / 16) (by norm_num) fun r hr => ?_
    simp only [arithTests, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hcl_u : (clearedTargetPoly b g P).UsesOnly {i | i < b + 3} :=
      (usesOnly_clearedTargetPoly_succ hP).mono fun _ h =>
        show _ < b + 3 by change _ < b + 1 at h; omega
    rcases hr with rfl | rfl | rfl
    · exact hvan_arith _ (usesOnly_intCheckPoly d b) (degree_intCheckPoly_le d b g) hG1_zero
    · exact hvan_arith _ (usesOnly_coprimeCheckPoly_slots b)
        (degree_coprimeCheckPoly_le d b g) hG2_zero
    · exact hvan_arith _ hcl_u (degree_clearedTargetPoly_le d b g hP hgP) hG3_zero
  filter_upwards [hev_scale, hev_arith] with h hs ha
  exact ⟨hs, ha⟩

/-- A positive integer root produces an accepted placement at any positive subcritical
bias and any prescribed comparison margin. -/
theorem exists_accepts_ruleTests {d b g N : ℕ}
    (hd : 2 ≤ d) (_hb : 1 ≤ b) {ph : ScaleBlock} {cl : ClockBlock}
    (hph0 : 1 ≤ ph.labels)
    (hph_su : ph.scale.UsesOnly (labelPairs ph.labels))
    (hcl_t : ∀ o M, o + cl.extraLabels ≤ M → ∀ r ∈ cl.tests o, r.UsesOnly (labelPairs M))
    (hcl_time : ∀ o M, o + cl.extraLabels ≤ M → (cl.time o).UsesOnly (labelPairs M))
    (hcl_dists : ∀ o M, o + cl.extraLabels ≤ M → ∀ E ∈ cl.dists o, E.UsesOnly (labelPairs M))
    (hph_c : ph.Complete d) (hcl_c : cl.Complete d)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hgP : P.degree ≤ g) (hsol : P.HasPosRoot) :
    ∃ x : ℕ → Site d, Accepts (ruleTests ph cl N d b g P) (pairReading p x) := by
  obtain ⟨E, hEnorm, -, hEdec⟩ := bondKernelExpansion_fullScale hd hp hpc
  let e0 : Fin d := ⟨0, by omega⟩
  obtain ⟨f_ph, x1, w0, M, y, -, hx1_0, hx1_ph, hph_agree, hw0_pos, hw0_g, hw0_u, hM2, hM_w,
      hM_sign, hy_ge, hy_b, hG1_zero, hG2_zero, hG3_zero, hh1_c1, hh1_f1, hh1_ddef⟩ :=
    witness_clock1_choice (N := N) hd hph0 hph_su hph_c hcl_c hp hpc hP hgP hsol
  have ho2_pos : 1 ≤ clock2Off ph.labels cl.extraLabels := by unfold clock2Off; omega
  obtain ⟨f_c2, Ct2, CL2, -, -, hf_c2⟩ :=
    hcl_c (clock2Off ph.labels cl.extraLabels) ho2_pos p hp hpc
  let x : ℕ → ℕ → Site d := fun h k =>
    if k < clock2Off ph.labels cl.extraLabels then x1 k
    else if k < frameOff ph.labels cl.extraLabels then f_c2 h k
    else if hU : k < frameOff ph.labels cl.extraLabels + d then
      step ⟨k - frameOff ph.labels cl.extraLabels, by omega⟩
    else if k = cLabel ph.labels cl.extraLabels d then -step e0
    else if hY : k < markOff ph.labels cl.extraLabels d then
      let off := k - (frameOff ph.labels cl.extraLabels + d + 1)
      let i : Fin d := ⟨off / 2, by unfold markOff at hY; omega⟩
      if off % 2 = 0 then (h ^ (d + 4)) • step i
      else (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    else witnessMark d b y (k - markOff ph.labels cl.extraLabels d)
  have hx_lt_c2 : ∀ h k, k < clock2Off ph.labels cl.extraLabels → x h k = x1 k :=
    fun h k hk => by simp only [x, hk, ↓reduceIte]
  have hx_0 : ∀ h, x h 0 = 0 := fun h => by
    rw [hx_lt_c2 h 0 (by unfold clock2Off; omega), hx1_0]
  have hx_ph : ∀ h k, k < ph.labels → x h k = f_ph k := fun h k hk => by
    rw [hx_lt_c2 h k (by unfold clock2Off; omega), hx1_ph k hk]
  have hx_c2 : ∀ h k, k < cl.extraLabels → x h (clock2Off ph.labels cl.extraLabels + k) =
      f_c2 h (clock2Off ph.labels cl.extraLabels + k) := fun h k hk => by
    simp only [x, clock2Off, frameOff,
      show ¬(ph.labels + cl.extraLabels + k < ph.labels + cl.extraLabels) by omega,
      show ph.labels + cl.extraLabels + k < ph.labels + 2 * cl.extraLabels by omega, ↓reduceIte]
  have hx_U : ∀ h (j : Fin d), x h (uLabel ph.labels cl.extraLabels j.val) = step j := fun h j => by
    have hj := j.isLt
    simp only [x, uLabel, frameOff, clock2Off,
      show ¬(ph.labels + 2 * cl.extraLabels + j.val < ph.labels + cl.extraLabels) by omega,
      show ¬(ph.labels + 2 * cl.extraLabels + j.val < ph.labels + 2 * cl.extraLabels) by omega,
      show ph.labels + 2 * cl.extraLabels + j.val <
        ph.labels + 2 * cl.extraLabels + d by omega,
      ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  have hx_C : ∀ h, x h (cLabel ph.labels cl.extraLabels d) = -step e0 := fun h => by
    simp only [x, cLabel, frameOff, clock2Off,
      show ¬(ph.labels + 2 * cl.extraLabels + d < ph.labels + cl.extraLabels) by omega,
      show ¬(ph.labels + 2 * cl.extraLabels + d < ph.labels + 2 * cl.extraLabels) by omega,
      show ¬(ph.labels + 2 * cl.extraLabels + d < ph.labels + 2 * cl.extraLabels + d) by omega,
      ↓reduceIte, ↓reduceDIte]
  have hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i := fun h i => by
    have hi := i.isLt
    simp only [x, yLabel, cLabel, markOff, frameOff, clock2Off,
      show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val <
        ph.labels + cl.extraLabels) by omega,
      show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val <
        ph.labels + 2 * cl.extraLabels) by omega,
      show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val <
        ph.labels + 2 * cl.extraLabels + d) by omega,
      show ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val ≠
        ph.labels + 2 * cl.extraLabels + d by omega,
      show ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val <
        ph.labels + 2 * cl.extraLabels + 3 * d + 1 by omega, ↓reduceIte, ↓reduceDIte]
    have hdiv : (ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val -
        (ph.labels + 2 * cl.extraLabels + d + 1)) / 2 = i.val := by omega
    have hmod : (ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val -
        (ph.labels + 2 * cl.extraLabels + d + 1)) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]; congr 2; exact Fin.ext hdiv
  have hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :=
    fun h i => by
      have hi := i.isLt
      simp only [x, y'Label, yLabel, cLabel, markOff, frameOff, clock2Off,
        show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 <
          ph.labels + cl.extraLabels) by omega,
        show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 <
          ph.labels + 2 * cl.extraLabels) by omega,
        show ¬(ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 <
          ph.labels + 2 * cl.extraLabels + d) by omega,
        show ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 ≠
          ph.labels + 2 * cl.extraLabels + d by omega,
        show ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 <
          ph.labels + 2 * cl.extraLabels + 3 * d + 1 by omega, ↓reduceIte, ↓reduceDIte]
      have hdiv : (ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 -
          (ph.labels + 2 * cl.extraLabels + d + 1)) / 2 = i.val := by omega
      have hmod : (ph.labels + 2 * cl.extraLabels + d + 1 + 2 * i.val + 1 -
          (ph.labels + 2 * cl.extraLabels + d + 1)) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte, hdiv]
  have hx_mark : ∀ h k, x h (markLabel ph.labels cl.extraLabels d k) = witnessMark d b y k :=
    fun h k => by
      simp only [x, markLabel, cLabel, markOff, frameOff, clock2Off,
        show ¬(ph.labels + 2 * cl.extraLabels + 3 * d + 1 + k <
          ph.labels + cl.extraLabels) by omega,
        show ¬(ph.labels + 2 * cl.extraLabels + 3 * d + 1 + k <
          ph.labels + 2 * cl.extraLabels) by omega,
        show ¬(ph.labels + 2 * cl.extraLabels + 3 * d + 1 + k <
          ph.labels + 2 * cl.extraLabels + d) by omega,
        show ph.labels + 2 * cl.extraLabels + 3 * d + 1 + k ≠
          ph.labels + 2 * cl.extraLabels + d by omega,
        show ¬(ph.labels + 2 * cl.extraLabels + 3 * d + 1 + k <
          ph.labels + 2 * cl.extraLabels + 3 * d + 1) by omega, ↓reduceIte, ↓reduceDIte,
        Nat.add_sub_cancel_left]
  have hcongr_c1 : ∀ h, ∀ e ∈ labelPairs (clock2Off ph.labels cl.extraLabels),
      pairReading p (x h) e = pairReading p x1 e := fun h e he => by
    simp only [pairReading, hx_lt_c2 h e.1 (he.1.trans he.2), hx_lt_c2 h e.2 he.2]
  have hacc_ph : ∀ h, AcceptsWithin (1 / 16) ph.tests (pairReading p (x h)) := fun h =>
    (hph_agree (x h) (hx_ph h)).1
  have hw_x_def : ∀ h, ph.scale.Defined (pairReading p (x h)) := fun h =>
    (hph_agree (x h) (hx_ph h)).2.1
  have hw_x_eq : ∀ h, ph.scale.eval (pairReading p (x h)) = w0 := fun h =>
    (hph_agree (x h) (hx_ph h)).2.2
  have hacc_c1 : ∀ h, AcceptsWithin (1 / 16) (cl.tests (clock1Off ph.labels))
      (pairReading p (x h)) := fun h => by
    refine ⟨fun r hr => ?_, ?_⟩
    · have hu := hcl_t (clock1Off ph.labels) (clock2Off ph.labels cl.extraLabels)
        (by unfold clock1Off clock2Off; omega) r hr
      exact (hu.defined_congr (hcongr_c1 h)).2 (hh1_c1.1 r hr)
    · have heq : ((cl.tests (clock1Off ph.labels)).map fun r => r.eval (pairReading p (x h)) ^ 2) =
          (cl.tests (clock1Off ph.labels)).map fun r => r.eval (pairReading p x1) ^ 2 :=
        List.map_congr_left fun r hr => by
          have hu := hcl_t (clock1Off ph.labels) (clock2Off ph.labels cl.extraLabels)
            (by unfold clock1Off clock2Off; omega) r hr
          rw [hu.eval_congr (hcongr_c1 h)]
      rw [heq]; exact hh1_c1.2
  set f1 := cl.time (clock1Off ph.labels) - (N : ℚ) • (.log (.const 2) - .log ph.scale)
  have hacc_f1 : ∀ h, AcceptsWithin (1 / 16) [f1.testPos] (pairReading p (x h)) := fun h => by
    have hu : f1.testPos.UsesOnly (labelPairs (clock2Off ph.labels cl.extraLabels)) := by
      have hsub : (LogForm.log (RatForm.const 2) - LogForm.log ph.scale).UsesOnly
          (labelPairs (clock2Off ph.labels cl.extraLabels)) :=
        (LogForm.usesOnly_log (RatForm.usesOnly_const _)).sub
          (LogForm.usesOnly_log (hph_su.mono fun e he => ⟨he.1, he.2.trans_le
            (by unfold clock2Off; omega)⟩))
      exact ((hcl_time (clock1Off ph.labels) (clock2Off ph.labels cl.extraLabels)
        (by unfold clock1Off clock2Off; omega)).sub (hsub.smul _)).testPos
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact (hu.defined_congr (hcongr_c1 h)).2 (hh1_f1.1 _ List.mem_cons_self)
    · simp only [List.map_singleton, List.sum_singleton, hu.eval_congr (hcongr_c1 h)]
      simpa using hh1_f1.2
  have hacc_fr : ∀ h, AcceptsWithin (3 / 32) (frameTests ph cl d) (pairReading p (x h)) := fun h =>
    witness_frame_accepts hd hp hpc (E := E) (hw_x_def h) (hw_x_eq h) hw0_pos hw0_u
      (hx_0 h) (hx_U h) (hx_C h) fun i => by rw [hx_Y' h i, hx_Y h i, add_sub_cancel_left]
  have hc2_spec := hf_c2 x hx_0 hx_c2
  have hS2_def : ∀ᶠ h in atTop,
      (cl.time (clock2Off ph.labels cl.extraLabels)).Defined (pairReading p (x h)) :=
    hc2_spec.2.2.mono fun _ hh => hh.1
  have hS2_top := (witness_rForm_asymptotics hd hp hEnorm hx_0 hx_Y hc2_spec.2.1).1
  have hev_c2 : ∀ᶠ h in atTop,
      AcceptsWithin (1 / 16) (cl.tests (clock2Off ph.labels cl.extraLabels))
        (pairReading p (x h)) :=
    eventually_acceptsWithin (c := 1 / 16) (by norm_num) hc2_spec.1
  obtain ⟨hev_ro, hslot_lim⟩ := witness_readout_accepts hd hp hpc hEnorm hw0_pos hw0_g hM2
    hM_w hM_sign hy_ge hy_b hx_0 hx_U hx_Y hx_Y' hx_mark hw_x_def hw_x_eq hS2_def hc2_spec.2.1
  have hev_sa := witness_scale_arith_accepts hd hcl_dists hp hpc hEnorm hEdec hP hgP hw0_pos
    hG1_zero hG2_zero hG3_zero hx_0 hx_Y hcongr_c1 hw_x_def hw_x_eq hh1_ddef hacc_f1
    hc2_spec.2.2 hS2_top hslot_lim
  obtain ⟨h, hc2, hro, hsc, har⟩ := (hev_c2.and (hev_ro.and hev_sa)).exists
  refine ⟨x h, ?_⟩
  have hacc_all : AcceptsWithin (3 / 4) (ruleTests ph cl N d b g P) (pairReading p (x h)) := by
    unfold ruleTests staticTests
    exact (((((((hacc_ph h).append (hacc_c1 h)).append hc2).append (hacc_fr h)).append hro).append
      hsc).append har).mono (by norm_num)
  exact hacc_all.accepts (by norm_num)

end Percolation.Lattice.UniformFlag
