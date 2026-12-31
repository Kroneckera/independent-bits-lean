/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Witness.Ratios

/-!
# Acceptance of the readout tests

Outline: `GUIDE.md` §10.18. Combine the axial limits with the choice of a large multiplier. The
reference gap, off-pivot errors, mark ranges and sign tests fit into the readout error budget.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- First three readout test groups (`gTest`, `rTests`, `yTests`) on the witness sequence `x h`. -/
private theorem witness_first_ratios_accept {d : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    {w0 Ct2 : ℝ} (hw0_pos : 0 < w0)
    (hw0_g : w0 < (Real.exp (invCorrLength d p) - 1) / 16)
    {x : ℕ → ℕ → Site d} (hx_0 : ∀ h, x h 0 = 0)
    (hx_U : ∀ h (j : Fin d), x h (uLabel ph.labels cl.extraLabels j.val) = step j)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (hw_x_def : ∀ h, ph.scale.Defined (pairReading p (x h)))
    (hw_x_eq : ∀ h, ph.scale.eval (pairReading p (x h)) = w0)
    (hS2_def : ∀ᶠ h in atTop,
      (cl.time (clock2Off ph.labels cl.extraLabels)).Defined (pairReading p (x h)))
    (hS2_lim : Tendsto (fun h =>
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p (x h)) -
        ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) atTop (𝓝 Ct2)) :
    let S2 := cl.time (clock2Off ph.labels cl.extraLabels)
    ∀ᶠ h in atTop,
      AcceptsWithin (1 / 32)
        [ph.scale / (rForm ph.labels cl.extraLabels d 0
          (uLabel ph.labels cl.extraLabels 0) - 1)] (pairReading p (x h)) ∧
      AcceptsWithin (1 / 32)
        ((List.range d).flatMap fun i => (List.range d).map fun j =>
          S2.testExpMul (if i = j then
            rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) /
              rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0) - 1
          else rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) - 1))
        (pairReading p (x h)) ∧
      AcceptsWithin (1 / 32)
        ((List.range d).map fun i => S2.testExpMul
          (pairVar (y'Label ph.labels cl.extraLabels d i) 0 /
            pairVar (yLabel ph.labels cl.extraLabels d i) 0 - 1))
        (pairReading p (x h)) := by
  intro S2
  let e0 : Fin d := ⟨0, by omega⟩
  set lam : ℝ := invCorrLength d p
  have hexp_lam_gt : 1 < Real.exp lam := Real.one_lt_exp_iff.2 (invCorrLength_pos (by omega) hp hpc)
  obtain ⟨-, -, hr_def, hr_lim, hr_zero_mul⟩ :=
    witness_rForm_asymptotics hd hp hEnorm hx_0 hx_Y hS2_lim
  have hg_lim : Tendsto (fun h =>
      (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
        (pairReading p (x h))) atTop (𝓝 (Real.exp lam)) := by
    simpa [e0, step_apply] using
      hr_lim e0 (step e0) (uLabel ph.labels cl.extraLabels 0) (fun h => hx_U h e0)
  have hev_g : ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      [ph.scale / (rForm ph.labels cl.extraLabels d 0
        (uLabel ph.labels cl.extraLabels 0) - 1)] (pairReading p (x h)) := by
    have hgt := (hg_lim.sub tendsto_const_nhds).eventually
      (lt_mem_nhds (by linarith only [hexp_lam_gt] : (Real.exp lam - 1) / 2 < Real.exp lam - 1))
    filter_upwards [hgt] with h hgt1
    have hpos : 0 < (rForm ph.labels cl.extraLabels d 0
        (uLabel ph.labels cl.extraLabels 0)).eval (pairReading p (x h)) - 1 :=
      lt_trans (by linarith only [hexp_lam_gt]) hgt1
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr
      rw [RatForm.defined_div]
      refine ⟨hw_x_def h, RatForm.defined_sub.2 ⟨hr_def h 0 _, RatForm.defined_one⟩, ?_⟩
      rw [RatForm.eval_sub (hr_def h 0 _) RatForm.defined_one, RatForm.eval_one]; exact hpos.ne'
    · simp only [List.map_singleton, List.sum_singleton, RatForm.eval_div,
        RatForm.eval_sub (hr_def h 0 _) RatForm.defined_one, RatForm.eval_one, hw_x_eq h]
      have hlt : w0 / ((rForm ph.labels cl.extraLabels d 0
          (uLabel ph.labels cl.extraLabels 0)).eval (pairReading p (x h)) - 1) < 1 / 8 := by
        rw [div_lt_iff₀ hpos]; linarith only [hw0_g, hgt1]
      have hnn : 0 ≤ w0 / ((rForm ph.labels cl.extraLabels d 0
          (uLabel ph.labels cl.extraLabels 0)).eval (pairReading p (x h)) - 1) :=
        div_nonneg hw0_pos.le hpos.le
      nlinarith only [hlt, hnn]
  have hev_r : ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      ((List.range d).flatMap fun i => (List.range d).map fun j =>
        S2.testExpMul (if i = j then
          rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) /
            rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0) - 1
        else rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) - 1))
      (pairReading p (x h)) := by
    refine eventually_acceptsWithin (c := 1 / 32) (by norm_num) fun r hr => ?_
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, j, hj, rfl⟩ := hr
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have heq_G : ∀ h,
          (rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels i)).eval
            (pairReading p (x h)) =
          (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
            (pairReading p (x h)) := fun h => by
        have hxY0 : x h (yLabel ph.labels cl.extraLabels d 0) = (h ^ (d + 4)) • step e0 :=
          hx_Y h e0
        have hxU0 : x h (uLabel ph.labels cl.extraLabels 0) = step e0 := hx_U h e0
        simp only [rForm, RatForm.eval_div, eval_pairVar, hx_Y h ⟨i, hi⟩, hx_U h ⟨i, hi⟩,
          hxY0, hxU0, hx_0 h]
        have hstep_swap : Lattice.signedPerm (Equiv.swap ⟨i, hi⟩ e0) 1 (step e0) =
            step ⟨i, hi⟩ := by
          rw [signedPerm_step, Equiv.swap_apply_right, Pi.one_apply, Units.val_one, one_smul]
        have h1 : twoPoint p ((h ^ (d + 4)) • step ⟨i, hi⟩) (step ⟨i, hi⟩) =
            twoPoint p ((h ^ (d + 4)) • step e0) (step e0) := by
          rw [twoPoint_comm p _ (step ⟨i, hi⟩), twoPoint_eq_zero_sub p (step ⟨i, hi⟩),
            twoPoint_comm p _ (step e0), twoPoint_eq_zero_sub p (step e0)]
          have hlin : Lattice.signedPerm (Equiv.swap ⟨i, hi⟩ e0) 1
              ((h ^ (d + 4)) • step e0 - step e0) =
              (h ^ (d + 4)) • step ⟨i, hi⟩ - step ⟨i, hi⟩ := by
            rw [map_sub, map_nsmul, hstep_swap]
          rw [← hlin, E.signedPerm]
        have h2 : twoPoint p ((h ^ (d + 4)) • step ⟨i, hi⟩) 0 =
            twoPoint p ((h ^ (d + 4)) • step e0) 0 := by
          rw [twoPoint_comm p ((h ^ (d + 4)) • step ⟨i, hi⟩) 0,
            twoPoint_comm p ((h ^ (d + 4)) • step e0) 0]
          have hlin : Lattice.signedPerm (Equiv.swap ⟨i, hi⟩ e0) 1
              ((h ^ (d + 4)) • step e0) = (h ^ (d + 4)) • step ⟨i, hi⟩ := by
            rw [map_nsmul, hstep_swap]
          rw [← hlin, E.signedPerm]
        rw [h1, h2]
      have hdef_q : ∀ h, (rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels i) /
          rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).Defined
          (pairReading p (x h)) := fun h =>
        RatForm.defined_div.2 ⟨hr_def h i _, hr_def h 0 _, by
          simp only [rForm, RatForm.eval_div, eval_pairVar]
          exact (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)).ne'⟩
      refine LogForm.vanishes_testExpMul hS2_def
        (.of_forall fun h => RatForm.defined_sub.2 ⟨hdef_q h, RatForm.defined_one⟩) ?_
      have hzero : ∀ h, Real.exp (S2.eval (pairReading p (x h))) *
          (rForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels i) /
            rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0) - 1).eval
            (pairReading p (x h)) = 0 := fun h => by
        rw [RatForm.eval_sub (hdef_q h) RatForm.defined_one, RatForm.eval_div, RatForm.eval_one,
          heq_G h, div_self (by
            simp only [rForm, RatForm.eval_div, eval_pairVar]
            exact (div_pos (twoPoint_pos hp _ _) (twoPoint_pos hp _ _)).ne'),
          sub_self, mul_zero]
      simp_rw [hzero]; exact tendsto_const_nhds
    · simp only [hij, ↓reduceIte]
      refine LogForm.vanishes_testExpMul hS2_def
        (.of_forall fun h => RatForm.defined_sub.2 ⟨hr_def h i _, RatForm.defined_one⟩) ?_
      refine (hr_zero_mul ⟨i, hi⟩ (step ⟨j, hj⟩) (uLabel ph.labels cl.extraLabels j)
        (fun h => hx_U h ⟨j, hj⟩) (step_of_ne (fun h => hij (Fin.mk.inj h)))).congr
        fun h => by rw [RatForm.eval_sub (hr_def h i _) RatForm.defined_one, RatForm.eval_one]
  have hev_y : ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      ((List.range d).map fun i => S2.testExpMul
        (pairVar (y'Label ph.labels cl.extraLabels d i) 0 /
          pairVar (yLabel ph.labels cl.extraLabels d i) 0 - 1))
      (pairReading p (x h)) := by
    refine eventually_acceptsWithin (c := 1 / 32) (by norm_num) fun r hr => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    have hi' : i < d := List.mem_range.1 hi
    set ip : Fin d := ⟨(i + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hip_ne : ip ≠ ⟨i, hi'⟩ := by
      intro h; have hv := congrArg Fin.val h; change (i + 1) % d = i at hv
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi') with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have heq' : i + 1 = d := heq; rw [heq', Nat.mod_self] at hv; omega
    have hdiv_def : ∀ h, (pairVar (y'Label ph.labels cl.extraLabels d i) 0 /
        pairVar (yLabel ph.labels cl.extraLabels d i) 0).Defined (pairReading p (x h)) := fun h =>
      RatForm.defined_div.2 ⟨defined_pairVar _ _ _, defined_pairVar _ _ _, by
        rw [eval_pairVar]; exact (twoPoint_pos hp _ _).ne'⟩
    refine LogForm.vanishes_testExpMul hS2_def
      (.of_forall fun h => RatForm.defined_sub.2 ⟨hdiv_def h, RatForm.defined_one⟩) ?_
    refine (hr_zero_mul ⟨i, hi'⟩ (step ip) (uLabel ph.labels cl.extraLabels ip.val)
      (fun h => hx_U h ip) (step_of_ne hip_ne.symm)).congr fun h => ?_
    rw [RatForm.eval_sub (hdiv_def h) RatForm.defined_one, RatForm.eval_div, RatForm.eval_one,
      eval_pairVar, eval_pairVar, rForm, RatForm.eval_div, eval_pairVar, eval_pairVar,
      hx_Y' h ⟨i, hi'⟩, hx_Y h ⟨i, hi'⟩, hx_U h ip, hx_0 h]
    congr 2; congr 1
    rw [twoPoint_comm p _ 0, twoPoint_comm p _ (step ip), twoPoint_eq_zero_sub p (step ip)]
    have hrefl : Lattice.signedPerm (Equiv.refl (Fin d))
        (fun k => if k = ip then -1 else 1) ((h ^ (d + 4)) • step ⟨i, hi'⟩ - step ip) =
        (h ^ (d + 4)) • step ⟨i, hi'⟩ + step ip := by
      rw [map_sub, map_nsmul, signedPerm_step, signedPerm_step]
      simp [hip_ne.symm, sub_neg_eq_add]
    change twoPoint p 0 ((h ^ (d + 4)) • step ⟨i, hi'⟩ - step ip) =
      twoPoint p 0 ((h ^ (d + 4)) • step ⟨i, hi'⟩ + step ip)
    rw [← hrefl, E.signedPerm]
  filter_upwards [hev_g, hev_r, hev_y] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Off-pivot `vForm` ratio tests accept within `1 / 32`. -/
private theorem witness_off_pivot_accept {d : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p)
    {E : KernelExpansion d (twoPoint p 0)}
    {x : ℕ → ℕ → Site d} (hx_0 : ∀ h, x h 0 = 0)
    (hx_U : ∀ h (j : Fin d), x h (uLabel ph.labels cl.extraLabels j.val) = step j)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (hS2_def : ∀ᶠ h in atTop,
      (cl.time (clock2Off ph.labels cl.extraLabels)).Defined (pairReading p (x h)))
    (hexpS2_div : Tendsto (fun h : ℕ =>
      Real.exp ((cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p (x h))) /
        ((h : ℝ) ^ (d + 4))) atTop (𝓝 0))
    (hv_eval_eq : ∀ h (i : Fin d) (ℓ : ℕ),
      (vForm ph.labels cl.extraLabels d i.val ℓ).eval (pairReading p (x h)) =
        twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h ℓ) /
          (twoPoint p (x h (y'Label ph.labels cl.extraLabels d i.val)) (x h 0) *
            (twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h ℓ) /
              twoPoint p (x h (yLabel ph.labels cl.extraLabels d i.val)) (x h 0))) - 1)
    (hv_pivot : ∀ i : Fin d,
      0 < iteratedFDeriv ℝ 2 E.norm (Pi.single i 1)
          ![Pi.single ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ 1,
            Pi.single ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ 1] ∧
      ∀ᶠ h : ℕ in atTop,
        iteratedFDeriv ℝ 2 E.norm (Pi.single i 1)
            ![Pi.single ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ 1,
              Pi.single ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ 1] /
          (2 * ((h : ℝ) ^ (d + 4))) ≤
          (vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).eval (pairReading p (x h)))
    (hv_ratio_def : ∀ (i j : Fin d), ∀ᶠ h in atTop,
      (vForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val) /
        vForm ph.labels cl.extraLabels d i.val
          (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).Defined
        (pairReading p (x h))) :
    ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      ((List.range d).flatMap fun i => (List.range d).flatMap fun j =>
        if j = (i + 1) % d then []
        else [(cl.time (clock2Off ph.labels cl.extraLabels)).testExpMul
          (vForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) /
            vForm ph.labels cl.extraLabels d i
              (uLabel ph.labels cl.extraLabels ((i + 1) % d)))])
      (pairReading p (x h)) := by
  set S2 := cl.time (clock2Off ph.labels cl.extraLabels)
  refine eventually_acceptsWithin (c := 1 / 32) (by norm_num) fun r hr => ?_
  simp only [List.mem_flatMap, List.mem_range] at hr
  obtain ⟨i, hi, j, hj, hr'⟩ := hr
  split_ifs at hr' with hjeq
  · simp at hr'
  · simp only [List.mem_singleton] at hr'; subst hr'
    set ip : Fin d := ⟨(i + 1) % d, Nat.mod_lt _ (by omega)⟩
    set cH : ℝ :=
      iteratedFDeriv ℝ 2 E.norm (Pi.single ⟨i, hi⟩ 1) ![Pi.single ip 1, Pi.single ip 1]
    obtain ⟨hcH_pos, hpiv_lb⟩ := hv_pivot ⟨i, hi⟩
    obtain ⟨-, Cj, _, hbdj⟩ := witness_vForm_bound hd hp (E := E) ⟨i, hi⟩ (step ⟨j, hj⟩)
    have hstep_zero : (step ⟨j, hj⟩ ip : ℝ) = 0 := by
      have hne : (⟨j, hj⟩ : Fin d) ≠ ip := fun h => hjeq (congrArg Fin.val h)
      simp [step_apply, hne.symm]
    refine LogForm.vanishes_testExpMul hS2_def (hv_ratio_def ⟨i, hi⟩ ⟨j, hj⟩) ?_
    have hbd : ∀ᶠ h : ℕ in atTop,
        |Real.exp (S2.eval (pairReading p (x h))) *
          (vForm ph.labels cl.extraLabels d i (uLabel ph.labels cl.extraLabels j) /
            vForm ph.labels cl.extraLabels d i
              (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h))| ≤
          (2 * Cj / cH) *
            (Real.exp (S2.eval (pairReading p (x h))) / ((h : ℝ) ^ (d + 4))) := by
      filter_upwards [eventually_ge_atTop 1, hpiv_lb, hbdj] with h hh1 hlb hnum
      have hhp : 0 < (h : ℝ) ^ (d + 4) := pow_pos (by exact_mod_cast hh1) _
      dsimp only at hnum; rw [hstep_zero, zero_mul, zero_div, sub_zero] at hnum
      rw [RatForm.eval_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_div]
      have hnum' : |(vForm ph.labels cl.extraLabels d i
          (uLabel ph.labels cl.extraLabels j)).eval (pairReading p (x h))| ≤
          Cj / ((h : ℝ) ^ (d + 4)) ^ 2 := by
        rw [hv_eval_eq h ⟨i, hi⟩, hx_Y' h ⟨i, hi⟩, hx_Y h ⟨i, hi⟩, hx_U h ⟨j, hj⟩, hx_0 h]
        exact hnum
      have hden_pos : 0 < (vForm ph.labels cl.extraLabels d i
          (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)) :=
        lt_of_lt_of_le (by positivity) hlb
      rw [abs_of_pos hden_pos]
      have hquot : |(vForm ph.labels cl.extraLabels d i
          (uLabel ph.labels cl.extraLabels j)).eval (pairReading p (x h))| /
          (vForm ph.labels cl.extraLabels d i
            (uLabel ph.labels cl.extraLabels ip.val)).eval (pairReading p (x h)) ≤
          (2 * Cj / cH) / ((h : ℝ) ^ (d + 4)) := by
        calc _ ≤ (Cj / ((h : ℝ) ^ (d + 4)) ^ 2) / (cH / (2 * ((h : ℝ) ^ (d + 4)))) :=
              div_le_div₀ (by positivity) hnum' (by positivity) hlb
          _ = (2 * Cj / cH) / ((h : ℝ) ^ (d + 4)) := by field_simp [hhp.ne', hcH_pos.ne']
      calc Real.exp (S2.eval (pairReading p (x h))) * _
          ≤ Real.exp (S2.eval (pairReading p (x h))) *
              ((2 * Cj / cH) / ((h : ℝ) ^ (d + 4))) :=
            mul_le_mul_of_nonneg_left hquot (Real.exp_pos _).le
        _ = _ := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) hbd
      (by simpa using hexpS2_div.const_mul (2 * Cj / cH)))

private theorem eventually_small_sign_ratio {a rate M ε : ℝ} (hrate : 0 < rate) (hM : M ≤ a)
    (hε : 2 * Real.exp (-(rate * M)) < ε) {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 (Real.exp (rate * a)))) :
    ∀ᶠ h in atTop, |2 / f h| ≤ ε := by
  have ht := ((tendsto_const_nhds (x := (2 : ℝ))).div hf (Real.exp_pos _).ne').abs
  have hlt : |2 / Real.exp (rate * a)| < ε := by
    rw [abs_of_pos (by positivity), div_eq_mul_inv, ← Real.exp_neg]
    exact lt_of_le_of_lt (by gcongr) hε
  exact (ht.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le

private theorem witness_sign_accepts {d b M : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {x : ℕ → ℕ → Site d} {y : ℕ → ℕ} (hy_ge : ∀ s ≤ b, M ≤ y s)
    (hM_sign : 2 * Real.exp (-(invCorrLength d p * (M : ℝ))) < 1 / (8 * ((b : ℝ) + 1)))
    (hx_mark : ∀ h k, x h (markLabel ph.labels cl.extraLabels d k) = witnessMark d b y k)
    (hr_lim : ∀ (i : Fin d) (X : Site d) (lbl : ℕ), (∀ h, x h lbl = X) →
      Tendsto (fun h => (rForm ph.labels cl.extraLabels d i.val lbl).eval (pairReading p (x h)))
        atTop (𝓝 (Real.exp (invCorrLength d p * (X i : ℝ))))) :
    ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      ((List.range (b + 1)).map fun s =>
        .const 2 / rForm ph.labels cl.extraLabels d (s % d)
          (markLabel ph.labels cl.extraLabels d (s / d)))
      (pairReading p (x h)) := by
  set lam : ℝ := invCorrLength d p
  have hlam_pos : 0 < lam := invCorrLength_pos (by omega) hp hpc
  have hall : ∀ s ∈ List.range (b + 1), ∀ᶠ h in atTop,
      |(.const 2 / rForm ph.labels cl.extraLabels d (s % d)
        (markLabel ph.labels cl.extraLabels d (s / d))).eval (pairReading p (x h))| ≤
        1 / (8 * ((b : ℝ) + 1)) := fun s hs => by
    have hs' : s ≤ b := by have := List.mem_range.1 hs; omega
    set j : Fin d := ⟨s % d, Nat.mod_lt s (by omega)⟩
    have hmk_coord : (witnessMark d b y (s / d) j : ℝ) = (y s : ℝ) := by
      have heq : s / d * d + s % d = s := by rw [mul_comm]; exact Nat.div_add_mod s d
      simp only [witnessMark, j, heq, show s < b + 3 by omega, ↓reduceIte, Int.cast_natCast]
    have hlim := hr_lim j (witnessMark d b y (s / d))
      (markLabel ph.labels cl.extraLabels d (s / d)) (fun h => hx_mark h (s / d))
    rw [hmk_coord] at hlim
    simp only [RatForm.eval_div, RatForm.eval_const, Rat.cast_ofNat]
    exact eventually_small_sign_ratio hlam_pos (Nat.cast_le.mpr (hy_ge s hs')) hM_sign hlim
  filter_upwards [(eventually_all_finite (List.range (b + 1)).finite_toSet).2 hall] with h hle
  refine acceptsWithin_of_abs_le (ε := 1 / (8 * ((b : ℝ) + 1))) ?_ ?_ ?_
  · intro r hr; obtain ⟨s, _, rfl⟩ := List.mem_map.1 hr
    exact RatForm.defined_div.2 ⟨RatForm.defined_const _, defined_rForm hp _ _,
      (eval_rForm_pos hp _ _).ne'⟩
  · intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr; exact hle s hs
  · simp only [List.length_map, List.length_range, Nat.cast_add, Nat.cast_one]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) b]
    have h1 : ((b : ℝ) + 1) * (1 / (8 * ((b : ℝ) + 1))) ^ 2 = 1 / (64 * ((b : ℝ) + 1)) := by
      field_simp [(by linarith only [hb1] : (b : ℝ) + 1 ≠ 0)]; ring
    rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hb1]

/-- Readout acceptance (`AcceptsWithin (7 / 32)`) and slot convergence (`slotForm s → y s`)
along the standard witness sequence `x h`. -/
theorem witness_readout_accepts {d b M : ℕ} (hd : 2 ≤ d)
    {ph : ScaleBlock} {cl : ClockBlock} {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    {w0 Ct2 : ℝ} (hw0_pos : 0 < w0)
    (hw0_g : w0 < (Real.exp (invCorrLength d p) - 1) / 16)
    (hM2 : 2 ≤ M) (hM_w : 1 / (w0 * (M : ℝ)) < 1 / 8)
    (hM_sign : 2 * Real.exp (-(invCorrLength d p * (M : ℝ))) < 1 / (8 * ((b : ℝ) + 1)))
    {y : ℕ → ℕ} (hy_ge : ∀ s ≤ b, M ≤ y s) (hy_b : y b = M)
    {x : ℕ → ℕ → Site d} (hx_0 : ∀ h, x h 0 = 0)
    (hx_U : ∀ h (j : Fin d), x h (uLabel ph.labels cl.extraLabels j.val) = step j)
    (hx_Y : ∀ h (i : Fin d),
      x h (yLabel ph.labels cl.extraLabels d i.val) = (h ^ (d + 4)) • step i)
    (hx_Y' : ∀ h (i : Fin d),
      x h (y'Label ph.labels cl.extraLabels d i.val) =
        (h ^ (d + 4)) • step i + step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    (hx_mark : ∀ h k, x h (markLabel ph.labels cl.extraLabels d k) = witnessMark d b y k)
    (hw_x_def : ∀ h, ph.scale.Defined (pairReading p (x h)))
    (hw_x_eq : ∀ h, ph.scale.eval (pairReading p (x h)) = w0)
    (hS2_def : ∀ᶠ h in atTop,
      (cl.time (clock2Off ph.labels cl.extraLabels)).Defined (pairReading p (x h)))
    (hS2_lim : Tendsto (fun h =>
      (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p (x h)) -
        ((d : ℝ) - 1) / 2 * Real.log (h : ℝ)) atTop (𝓝 Ct2)) :
    (∀ᶠ h in atTop, AcceptsWithin (7 / 32) (readoutTests ph cl d b) (pairReading p (x h))) ∧
    (∀ s ≤ b + 2,
      (∀ᶠ h in atTop, (slotForm ph.labels cl.extraLabels d s).Defined (pairReading p (x h))) ∧
      Tendsto (fun h => (slotForm ph.labels cl.extraLabels d s).eval (pairReading p (x h)))
        atTop (𝓝 (y s : ℝ))) := by
  set S2 := cl.time (clock2Off ph.labels cl.extraLabels)
  obtain ⟨hS2_top, hexpS2_div, -, hr_lim, -⟩ :=
    witness_rForm_asymptotics hd hp hEnorm hx_0 hx_Y hS2_lim
  obtain ⟨hv_eval_eq, hv_pivot, hv_ratio_lim, hslot_lim⟩ :=
    witness_vForm_slot_asymptotics hd hp (E := E) hx_0 hx_U hx_Y hx_Y' hx_mark
  have hev_gry := witness_first_ratios_accept hd hp hpc hEnorm hw0_pos hw0_g hx_0 hx_U hx_Y hx_Y'
    hw_x_def hw_x_eq hS2_def hS2_lim
  refine ⟨?_, hslot_lim⟩
  unfold readoutTests readoutTestsRaw
  have hev_v := witness_off_pivot_accept hd hp (E := E) hx_0 hx_U hx_Y hx_Y' hS2_def hexpS2_div
    hv_eval_eq hv_pivot (fun i j =>
      (hv_ratio_lim i (step j) (uLabel ph.labels cl.extraLabels j.val) (fun h => hx_U h j)).1)
  have hev_mk : ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      ((List.range (numMarks d b)).map fun k =>
        (-S2).testExpMul ((pairVar 0 (markLabel ph.labels cl.extraLabels d k))⁻¹))
      (pairReading p (x h)) := by
    refine eventually_acceptsWithin (c := 1 / 32) (by norm_num) fun r hr => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
    refine LogForm.vanishes_testExpMul (hS2_def.mono fun h hd => LogForm.defined_neg.2 hd)
      (.of_forall fun h => RatForm.defined_inv.2 ⟨defined_pairVar _ _ _, by
        rw [eval_pairVar]; exact (twoPoint_pos hp _ _).ne'⟩) ?_
    have h0 : Tendsto (fun h => Real.exp (-S2.eval (pairReading p (x h))) *
        (twoPoint p 0 (witnessMark d b y k))⁻¹) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hS2_top).mul_const
        (twoPoint p 0 (witnessMark d b y k))⁻¹
    refine h0.congr fun h => by
      rw [LogForm.eval_neg, RatForm.eval_inv, eval_pairVar, hx_0 h, hx_mark h k]
  have hev_sign := witness_sign_accepts hd (ph := ph) (cl := cl) hp hpc hy_ge hM_sign
    hx_mark hr_lim
  have hev_m : ∀ᶠ h in atTop, AcceptsWithin (1 / 32)
      [1 / (ph.scale * slotForm ph.labels cl.extraLabels d b)] (pairReading p (x h)) := by
    obtain ⟨hdef_b, hlim_b⟩ := hslot_lim b (by omega)
    rw [hy_b] at hlim_b
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hgt8 : 8 < w0 * (M : ℝ) := by
      have := (div_lt_div_iff₀ (mul_pos hw0_pos hMpos) (by norm_num)).1 hM_w; linarith only [this]
    filter_upwards [hdef_b, (hlim_b.const_mul w0).eventually (lt_mem_nhds hgt8)] with h hdb h8
    have hpos : 0 < w0 * (slotForm ph.labels cl.extraLabels d b).eval (pairReading p (x h)) :=
      by linarith only [h8]
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_singleton] at hr; subst hr
      rw [RatForm.defined_div]
      refine ⟨RatForm.defined_one, RatForm.defined_mul.2 ⟨hw_x_def h, hdb⟩, ?_⟩
      rw [RatForm.eval_mul, hw_x_eq h]; exact hpos.ne'
    · simp only [List.map_singleton, List.sum_singleton, RatForm.eval_div, RatForm.eval_one,
        RatForm.eval_mul, hw_x_eq h]
      have hlt : 1 / (w0 * (slotForm ph.labels cl.extraLabels d b).eval (pairReading p (x h))) <
          1 / 8 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith only [h8]
      have hnn : 0 ≤ 1 /
          (w0 * (slotForm ph.labels cl.extraLabels d b).eval (pairReading p (x h))) := by positivity
      nlinarith only [hlt, hnn]
  filter_upwards [hev_gry, hev_v, hev_mk, hev_sign, hev_m] with h ⟨h1, h2, h3⟩ h4 h5 h6 h7
  exact ((((((h1.append h2).append h3).append h4).append h5).append h6).append h7).mono
    (by norm_num)

end Percolation.Lattice.UniformFlag
