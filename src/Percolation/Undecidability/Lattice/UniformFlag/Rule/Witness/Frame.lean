/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Witness.Zeros

/-!
# Axial probes and the standard frame

Outline: `GUIDE.md` §10.18. Take the standard unit steps as the frame and put the probes on
coordinate rays. The first and mixed ratios have explicit error bounds there. The frame residuals
have a uniform sum-of-squares bound.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.UniformFlag

/-- Witness mark site `X_k = ∑_{j < d} y (k * d + j) • step j` (zeroing coordinates `≥ b + 3`). -/
def witnessMark (d b : ℕ) (y : ℕ → ℕ) (k : ℕ) : Site d :=
  fun j => if k * d + j.val < b + 3 then (y (k * d + j.val) : ℤ) else 0

/-- First-order ratio asymptotics along the witness probes `Y_i(h) = h ^ (d + 4) • step i`:
for any fixed site `X : Site d`, `R_i(X) = K(Y_i - X) / K(Y_i)` satisfies
`|log R_i(X) - lam * X i| ≤ C / h ^ (d + 4)`. -/
theorem witness_log_ratio_bound {d : ℕ} {p : unitInterval}
    {E : KernelExpansion d (twoPoint p 0)} (hEnorm : E.norm = decayNorm p)
    (i : Fin d) (X : Site d) :
    ∀ᶠ h : ℕ in atTop,
      |Real.log (twoPoint p ((h ^ (d + 4)) • step i) X /
          twoPoint p ((h ^ (d + 4)) • step i) 0) -
        invCorrLength d p * (X i : ℝ)| ≤
        ((d : ℝ) + 20 * E.scale) * (1 + (supNorm X : ℝ)) ^ 2 / ((h : ℝ) ^ (d + 4)) := by
  have hN : ∀ᶠ h : ℕ in atTop,
      1 ≤ h ∧ 10 * E.scale ≤ (h : ℝ) ^ (d + 4) ∧
        (supNorm X : ℝ) ≤ (h : ℝ) ^ (d + 4) / 4 := by
    have hpow : Tendsto (fun h : ℕ => (h : ℝ) ^ (d + 4)) atTop atTop :=
      (tendsto_pow_atTop (by omega : d + 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact ((eventually_ge_atTop 1).and (hpow.eventually_ge_atTop (10 * E.scale))).and
      (hpow.eventually_ge_atTop (4 * (supNorm X : ℝ))) |>.mono fun h ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨h1, h2, by linarith only [h3]⟩
  filter_upwards [hN] with h ⟨hh1, hhE, hhX⟩
  set m := h ^ (d + 4)
  have hm1 : 1 ≤ m := Nat.one_le_pow (d + 4) h hh1
  have hsup : (supNorm (m • step i) : ℝ) = (h : ℝ) ^ (d + 4) := by
    have h1 : supNorm (m • step i) = m := by
      have : m • step i = (m : ℤ) • step i := rfl
      rw [this, supNorm_zsmul, supNorm_step, Int.natAbs_natCast, mul_one]
    rw [h1]; push_cast [m]; rfl
  have hlr := E.abs_log_div_sub_fderiv_le (Y := m • step i) (X := X)
    (by rwa [hsup]) (by rwa [hsup])
  rw [hsup] at hlr
  have hrat : twoPoint p 0 (m • step i - X) / twoPoint p 0 (m • step i) =
      twoPoint p (m • step i) X / twoPoint p (m • step i) 0 := by
    rw [twoPoint_comm p (m • step i) X, twoPoint_eq_zero_sub p X (m • step i),
      twoPoint_comm p (m • step i) 0, twoPoint_eq_zero_sub p 0 (m • step i), sub_zero]
  have hfd_X : fderiv ℝ E.norm (siteVec (m • step i)) (siteVec X) =
      invCorrLength d p * (X i : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have he : siteVec (m • step i) = (m : ℝ) • Pi.single i (1 : ℝ) := by
      ext k; simp [step_apply, Pi.single_apply]
    rw [he, E.fderiv_norm_smul hm_pos, E.fderiv_norm_single_apply, hEnorm,
      decayNorm_single, siteVec_apply]
  rwa [hrat, hfd_X] at hlr

/-- Second-order mixed-ratio asymptotics along `Y_i(h) = h ^ (d + 4) • step i` and
`Y_i'(h) = Y_i(h) + step i^+`: for any fixed site `X : Site d`,
`V_i(X) = (X i^+) * c_H / h ^ (d + 4) + O(1 / h ^ (2 * (d + 4)))` with `c_H > 0`. -/
theorem witness_vForm_bound {d : ℕ} {p : unitInterval} (hd : 2 ≤ d) (hp : 0 < p)
    {E : KernelExpansion d (twoPoint p 0)} (i : Fin d) (X : Site d) :
    let ip : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let cH : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single i 1) ![Pi.single ip 1, Pi.single ip 1]
    0 < cH ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℕ in atTop,
        let Yi := (h ^ (d + 4)) • step i
        let Yi' := Yi + step ip
        let v := (twoPoint p Yi' X / (twoPoint p Yi' 0 * (twoPoint p Yi X / twoPoint p Yi 0))) - 1
        |v - (X ip : ℝ) * cH / ((h : ℝ) ^ (d + 4))| ≤ C / ((h : ℝ) ^ (d + 4)) ^ 2 := by
  intro ip cH
  have hip_ne : ip ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    change (i.val + 1) % d = i.val at hv
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq' : i.val + 1 = d := heq
      rw [heq', Nat.mod_self] at hv; omega
  have hcH_pos : 0 < cH := E.norm_hessian_single_pos hip_ne.symm
  let A := |(X ip : ℝ)| * cH
  let M := ((d : ℝ) + 120 * E.scale) * 4 * (1 + (supNorm X : ℝ)) ^ 2
  let R := 4 * A ^ 2 + 2 * M
  have hM : 0 ≤ M := by have := E.scale_pos; positivity
  refine ⟨hcH_pos, R, by positivity, ?_⟩
  have hpow : Tendsto (fun h : ℕ => (h : ℝ) ^ (d + 4)) atTop atTop :=
    (tendsto_pow_atTop (by omega : d + 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop (10 * E.scale),
    hpow.eventually_ge_atTop (4 * (1 + (supNorm X : ℝ))), hpow.eventually_ge_atTop (4 * R)]
    with h hh1 hhE hhX hhR
  set m := h ^ (d + 4)
  set mr : ℝ := (h : ℝ) ^ (d + 4)
  have hm1 : 1 ≤ m := Nat.one_le_pow (d + 4) h hh1
  have hmr : 1 ≤ mr := one_le_pow₀ (by exact_mod_cast hh1 : (1 : ℝ) ≤ h)
  have hsup : (supNorm (m • step i) : ℝ) = mr := by
    have h1 : supNorm (m • step i) = m := by
      have : m • step i = (m : ℤ) • step i := rfl
      rw [this, supNorm_zsmul, supNorm_step, Int.natAbs_natCast, mul_one]
    rw [h1]; push_cast [m, mr]; rfl
  have hsup_ip : (supNorm (step ip) : ℝ) = 1 := by simp [supNorm_step]
  have hmix := E.abs_log_crossRatio_sub_hessian_le (Y := m • step i) (v := step ip) (X := X)
    (by rwa [hsup]) (by rwa [hsup, hsup_ip, le_div_iff₀' (by norm_num)])
  rw [hsup, hsup_ip] at hmix
  have hH_val : iteratedFDeriv ℝ 2 E.norm (siteVec (m • step i)) ![siteVec (step ip), siteVec X] =
      (X ip : ℝ) * cH / mr := by
    have hm_eq : (m : ℝ) = mr := by push_cast [m, mr]; rfl
    rw [witness_hessian_axis E hip_ne.symm hm1, hm_eq]
  rw [hH_val, show (1 + (1 : ℝ)) ^ 2 = 4 by norm_num] at hmix
  set Yi := m • step i
  set Yi' := Yi + step ip
  set v := twoPoint p Yi' X / (twoPoint p Yi' 0 * (twoPoint p Yi X / twoPoint p Yi 0)) - 1
  have hv_add : v + 1 =
      (twoPoint p 0 (Yi + step ip - X) / twoPoint p 0 (Yi + step ip)) /
      (twoPoint p 0 (Yi - X) / twoPoint p 0 Yi) := by
    dsimp only [v, Yi']
    rw [sub_add_cancel]
    have htp : ∀ a b : Site d, twoPoint p a b = twoPoint p 0 (a - b) := fun a b => by
      rw [twoPoint_comm, twoPoint_eq_zero_sub]
    rw [htp (Yi + step ip) X, htp (Yi + step ip) 0, htp Yi X, htp Yi 0, sub_zero, sub_zero,
      div_mul_eq_div_div]
  have hnum := div_pos (twoPoint_pos hp 0 (Yi + step ip - X)) (twoPoint_pos hp 0 (Yi + step ip))
  have hden := div_pos (twoPoint_pos hp 0 (Yi - X)) (twoPoint_pos hp 0 Yi)
  have hv_pos : 0 < v + 1 := by rw [hv_add]; exact div_pos hnum hden
  refine mixed_ratio_error (A := A) hv_pos hmr hhR hM le_rfl ?_ ?_
  · rw [abs_div, abs_mul, abs_of_pos hcH_pos, abs_of_nonneg (zero_le_one.trans hmr)]
  · rw [hv_add, Real.log_div hnum.ne' hden.ne']
    exact hmix

/-- Static frame acceptance on the standard witness `(U_j = step j, C = -step 0,
Y_i = h_Y • step i, Y_i' = Y_i + step i^+)`: `AcceptsWithin (3 / 32) (frameTests ...)`. -/
theorem witness_frame_accepts {d : ℕ} {ph : ScaleBlock} {cl : ClockBlock}
    {p : unitInterval} (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    {E : KernelExpansion d (twoPoint p 0)} {x : ℕ → Site d} {w0 : ℝ}
    (hw_def : ph.scale.Defined (pairReading p x))
    (hw_eq : ph.scale.eval (pairReading p x) = w0)
    (hw0 : 0 < w0)
    (hw_small : w0 < twoPoint p 0 (step (⟨0, by omega⟩ : Fin d)) / (16 * (d : ℝ)))
    (hx0 : x 0 = 0)
    (hxU : ∀ j : Fin d, x (uLabel ph.labels cl.extraLabels j.val) = step j)
    (hxC : x (cLabel ph.labels cl.extraLabels d) = -step (⟨0, by omega⟩ : Fin d))
    (hxY : ∀ i : Fin d, x (y'Label ph.labels cl.extraLabels d i.val) -
      x (yLabel ph.labels cl.extraLabels d i.val) =
        step ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) :
    AcceptsWithin (3 / 32) (frameTests ph cl d) (pairReading p x) := by
  have hp1 : p < 1 := hpc.trans_le unitInterval.le_one'
  let e0 : Fin d := ⟨0, by omega⟩
  have htp_step : ∀ j : Fin d, twoPoint p 0 (step j) = twoPoint p 0 (step e0) :=
    fun j => E.kernel_step_eq j e0
  have htp_pos : 0 < twoPoint p 0 (step e0) := twoPoint_pos hp 0 (step e0)
  have htp_lt1 : twoPoint p 0 (step e0) < 1 := twoPoint_lt_one hp1 (step_ne_zero e0).symm
  -- Split `frameTests = wTests ++ anchor ++ short`
  unfold frameTests frameTestsRaw
  refine (((?_ : AcceptsWithin (1 / 32) _ _).append (?_ : AcceptsWithin (1 / 32) _ _)).append
    (?_ : AcceptsWithin (1 / 32) _ _)).mono (by norm_num)
  · -- `wTests`: `d` terms, each `w0 / T(0, step j) ≤ 1 / (16 * d)`
    refine acceptsWithin_of_abs_le (ε := 1 / (16 * (d : ℝ))) ?_ ?_ ?_
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      have hj' : j < d := List.mem_range.1 hj
      rw [RatForm.defined_div]
      refine ⟨hw_def, defined_pairVar _ _ _, ?_⟩
      rw [eval_pairVar, hx0, hxU ⟨j, hj'⟩]; exact (twoPoint_pos hp _ _).ne'
    · intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
      have hj' : j < d := List.mem_range.1 hj
      rw [RatForm.eval_div, hw_eq, eval_pairVar, hx0, hxU ⟨j, hj'⟩, htp_step ⟨j, hj'⟩,
        abs_of_pos (div_pos hw0 htp_pos)]
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [div_le_div_iff₀ htp_pos (by positivity)]
      have h1 : w0 * (16 * (d : ℝ)) < twoPoint p 0 (step e0) :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * d)).1 hw_small
      linarith only [h1]
    · simp only [List.length_map, List.length_range]
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have h1 : (d : ℝ) * (1 / (16 * (d : ℝ))) ^ 2 = 1 / (256 * (d : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      rw [h1, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hd1]
  · -- `anchor`: two `neZero` (eval 0) + `shortStepResidual` (`≤ 1 / 8`, sq `≤ 1 / 64 < 1 / 32`)
    set u0 := uLabel ph.labels cl.extraLabels 0
    set c0 := cLabel ph.labels cl.extraLabels d
    have hu0_eq : x u0 = step e0 := hxU e0
    have hc0_eq : x c0 = -step e0 := hxC
    have hTu0 : twoPoint p (x u0) (x 0) = twoPoint p 0 (step e0) := by
      rw [hu0_eq, hx0, twoPoint_comm]
    have hT0c : twoPoint p (x 0) (x c0) = twoPoint p 0 (step e0) := by
      rw [hx0, hc0_eq]
      exact E.kernel_neg _
    have hTuc : twoPoint p (x u0) (x c0) = twoPoint p 0 (2 • step e0) := by
      rw [hu0_eq, hc0_eq, twoPoint_comm, twoPoint_eq_zero_sub, sub_neg_eq_add, two_nsmul]
    have hres_eq : shortStepResidual p (x u0) (x 0) (x c0) =
        shortStepResidual p 0 (step e0) (2 • step e0) := by
      have h1 : twoPoint p (step e0) (2 • step e0) = twoPoint p 0 (step e0) := by
        rw [twoPoint_eq_zero_sub, two_nsmul, add_sub_cancel_right]
      simp only [shortStepResidual_def, hTu0, hT0c, hTuc, h1]
    have hsc_pos : (0 : ℝ) < shortStepConst d := by
      have h1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      unfold shortStepConst; positivity
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [RatForm.defined_neZero]
        refine ⟨RatForm.defined_sub.2 ⟨RatForm.defined_one, defined_pairVar _ _ _⟩, ?_⟩
        rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
          eval_pairVar, hTu0]
        linarith only [htp_lt1]
      · rw [RatForm.defined_neZero]
        refine ⟨RatForm.defined_sub.2 ⟨RatForm.defined_one, defined_pairVar _ _ _⟩, ?_⟩
        rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
          eval_pairVar, hT0c]
        linarith only [htp_lt1]
      · rw [RatForm.defined_div]
        refine ⟨RatForm.Defined.pow (RatForm.defined_sub.2 ⟨defined_pairVar _ _ _,
            RatForm.defined_mul.2 ⟨defined_pairVar _ _ _, defined_pairVar _ _ _⟩⟩) 2,
          RatForm.defined_mul.2 ⟨RatForm.defined_mul.2 ⟨RatForm.defined_const _,
            (defined_pairVar _ _ _).pow 5⟩, (defined_pairVar _ _ _).pow 2⟩, ?_⟩
        simp only [RatForm.eval_mul, RatForm.eval_const, RatForm.eval_pow, eval_pairVar,
          hTu0, hT0c]
        exact (mul_pos (mul_pos hsc_pos (pow_pos htp_pos 5)) (pow_pos htp_pos 2)).ne'
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        RatForm.eval_neZero, zero_pow two_ne_zero, zero_add, add_zero]
      have hev : ((pairVar u0 c0 - pairVar u0 0 * pairVar 0 c0) ^ 2 /
          (RatForm.const (shortStepConst d) * pairVar u0 0 ^ 5 * pairVar 0 c0 ^ 2)).eval
          (pairReading p x) = shortStepResidual p 0 (step e0) (2 • step e0) := by
        rw [← hres_eq]; simp [shortStepResidual_def]
      rw [hev]
      have hle := shortStepResidual_step_le p e0
      have hnn : 0 ≤ shortStepResidual p 0 (step e0) (2 • step e0) := by
        rw [shortStepResidual_def]; positivity
      nlinarith only [hle, hnn]
  · -- `short`: `2 * d` pairs, each has `twoPoint = twoPoint p 0 (step e0)`
    set u0 := uLabel ph.labels cl.extraLabels 0
    have hTu0 : twoPoint p (x u0) (x 0) = twoPoint p 0 (step e0) := by
      rw [hxU e0, hx0, twoPoint_comm]
    set shortPairs : List (ℕ × ℕ) :=
      ((List.range d).map fun j => (0, uLabel ph.labels cl.extraLabels j)) ++
      ((List.range d).map fun i =>
        (yLabel ph.labels cl.extraLabels d i, y'Label ph.labels cl.extraLabels d i))
    have hpair_eq : ∀ e ∈ shortPairs, twoPoint p (x e.1) (x e.2) = twoPoint p 0 (step e0) := by
      intro e he
      simp only [shortPairs, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
      · rw [hx0, hxU ⟨j, hj⟩, htp_step ⟨j, hj⟩]
      · rw [twoPoint_eq_zero_sub, hxY ⟨i, hi⟩, htp_step]
    refine acceptsWithin_of_abs_le (ε := (1 / 2 : ℝ) ^ (2 * d + 4)) ?_ ?_ ?_
    · intro r hr
      obtain ⟨e, he, hr'⟩ := List.mem_flatMap.1 hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [RatForm.defined_neZero]
        refine ⟨RatForm.defined_sub.2 ⟨RatForm.defined_one, defined_pairVar _ _ _⟩, ?_⟩
        rw [RatForm.eval_sub RatForm.defined_one (defined_pairVar _ _ _), RatForm.eval_one,
          eval_pairVar, hpair_eq e he]
        linarith only [htp_lt1]
      · rw [RatForm.defined_pow (by omega), RatForm.defined_div]
        refine ⟨defined_pairVar _ _ _, RatForm.defined_mul.2 ⟨RatForm.defined_const _,
          defined_pairVar _ _ _⟩, ?_⟩
        rw [RatForm.eval_mul, RatForm.eval_const, eval_pairVar, Rat.cast_ofNat, hpair_eq e he]
        exact (mul_pos two_pos htp_pos).ne'
    · intro r hr
      obtain ⟨e, he, hr'⟩ := List.mem_flatMap.1 hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [RatForm.eval_neZero, abs_zero]; positivity
      · rw [RatForm.eval_pow, RatForm.eval_div, RatForm.eval_mul, RatForm.eval_const,
          eval_pairVar, eval_pairVar, Rat.cast_ofNat, hTu0, hpair_eq e he]
        have hdiv : twoPoint p 0 (step e0) / (2 * twoPoint p 0 (step e0)) = 1 / 2 := by
          field_simp [htp_pos.ne']
        rw [hdiv, abs_of_pos (by positivity)]
    · have hlen : (shortPairs.flatMap fun e =>
          [(1 - pairVar e.1 e.2).neZero,
           (pairVar u0 0 / (.const 2 * pairVar e.1 e.2)) ^ (2 * d + 4)]).length = 4 * d := by
        simp only [shortPairs, List.length_flatMap, List.length_cons, List.length_nil,
          List.map_append, List.map_map, Function.comp_def, List.sum_append,
          List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
        omega
      rw [hlen]
      have hpow_nat : 128 * d < 2 ^ (4 * d + 8) := by
        have h1 : d < 2 ^ d := Nat.lt_two_pow_self
        have h2 : 2 ^ 7 * 2 ^ d ≤ 2 ^ (4 * d + 8) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
        have h3 : 128 * d < 2 ^ 7 * 2 ^ d := by
          calc 128 * d = 2 ^ 7 * d := by norm_num
            _ < 2 ^ 7 * 2 ^ d := Nat.mul_lt_mul_of_pos_left h1 (by positivity)
        omega
      have hpow_R : (4 * (d : ℝ)) * ((1 / 2 : ℝ) ^ (2 * d + 4)) ^ 2 =
          (4 * (d : ℝ)) / (2 : ℝ) ^ (4 * d + 8) := by
        rw [← pow_mul, one_div_pow, mul_one_div]
        congr 2; omega
      push_cast
      rw [hpow_R, div_lt_iff₀ (by positivity)]
      have hlt : (128 * d : ℝ) < (2 : ℝ) ^ (4 * d + 8) := by exact_mod_cast hpow_nat
      linarith only [hlt]

end Percolation.Lattice.UniformFlag
