/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Witness.Placement

/-!
# Unit tests on the axial placement

The step lengths are exact. The reference responses vanish, while their ratios to the
calibration converge to the prescribed ratio of curvatures.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- All unit-step and reference-ratio residuals eventually fit the first budget. -/
theorem witness_accepts_group1 (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (sol : ℕ → ℕ)
    (hunit : (param.prec : ℝ) * |(param.unitApprox : ℝ) - K (step (axis₀ hd))| <
      1 / (32 * r + 32))
    (hratio : (param.prec : ℝ) * |(param.ratioApprox : ℝ) -
      iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
      (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1])| < 1 / (32 * r + 32)) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (group1Tests param r)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  change ∀ᶠ n in atTop, AcceptsWithin (1 / 8) (group1Tests param r) (ν n)
  set ε : ℝ := 1 / (32 * r + 32 : ℝ)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨_, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  have hs := tendsto_witness_sForm hd E hr hrd param sol
  have hs_pos : ∀ᶠ n in atTop, 0 < (sForm r).eval (ν n) := by
    filter_upwards [eventually_ge_atTop 1, hs.2.eventually (lt_mem_nhds hc0_pos)] with n hn hp
    exact pos_of_mul_pos_right hp (Nat.cast_pos.2 (by omega)).le
  refine eventually_acceptsWithin_const_bound (ε := ε) (by norm_num) (fun u hu => ?_) ?_
  · simp only [group1Tests, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨i, hi, rfl | rfl | rfl⟩ | hextra
    · -- Unit step test
      have hne : yLabel (basePerm r i) ≠ zLabel r i := by
        unfold yLabel zLabel; have := basePerm_lt hr hi; omega
      refine ⟨Eventually.of_forall fun n => by simp,
        (param.prec : ℝ) * (K (step (axis₀ hd)) - (param.unitApprox : ℝ)), ?_, ?_⟩
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
          Rat.cast_natCast, eval_pairVar_of_ne E hne,
          axialWitness_yLabel param hd hr hrd sol n (basePerm_lt hr hi),
          axialWitness_zLabel param hd hr hrd sol n hi]
        rw [show n • step ⟨basePerm r i, _⟩ + step ⟨i, _⟩ - n • step ⟨basePerm r i, _⟩ =
          step ⟨i, _⟩ by abel, E.kernel_step_eq ⟨i, hi.trans_le hrd⟩ (axis₀ hd)]
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hunit
    · -- `m * q_i(A)` vanishes
      have hq := tendsto_witness_qForm hd E hr hrd param sol hi 0
        (fun n => axialWitness_zero param hd hr hrd sol n)
        (by unfold zLabel; omega) (by unfold yLabel; omega)
      refine ⟨Eventually.of_forall fun n => by simp [ν, hq.1 n], 0, ?_, by simpa using hε_pos⟩
      have hq0 : Tendsto (fun n => (qForm r i 0).eval (ν n)) atTop (𝓝 0) := by
        have h1 := hq.2.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simp only [mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_apply, ν]
        field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
      simpa only [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast, mul_zero] using
        hq0.const_mul (param.prec : ℝ)
    · -- `m * (q_i(A) / s - ratioApprox)`
      have hq := tendsto_witness_qForm hd E hr hrd param sol hi 0
        (fun n => axialWitness_zero param hd hr hrd sol n)
        (by unfold zLabel; omega) (by unfold yLabel; omega)
      simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at hq
      have hdef : ∀ᶠ n in atTop,
          (RatForm.const (param.prec : ℚ) *
            (qForm r i 0 / sForm r - RatForm.const param.ratioApprox)).Defined (ν n) := by
        filter_upwards [hs_pos] with n hsp
        simp [ν, hq.1 n, hs.1 n, hsp.ne']
      refine ⟨hdef, (param.prec : ℝ) * (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
          ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
          (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) - (param.ratioApprox : ℝ)),
        ?_, ?_⟩
      · have hdiv : Tendsto (fun n => (qForm r i 0).eval (ν n) / (sForm r).eval (ν n)) atTop
            (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
              ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
              (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))) := by
          have h1 := hq.2.div hs.2 hc0_pos.ne'
          rw [show iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] * (1 / 2) /
              iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1] =
              iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
              (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) by ring] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          dsimp only [ν]; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by omega))
        refine ((hdiv.sub tendsto_const_nhds).const_mul (param.prec : ℝ)).congr' ?_
        filter_upwards [hs_pos] with n hsp
        have hdiv_d : (qForm r i 0 / sForm r).Defined (ν n) := by
          simp [ν, hq.1 n, hs.1 n, hsp.ne']
        rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hdiv_d, RatForm.eval_div,
          Rat.cast_natCast]
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hratio
    · -- Extra `Z_*` tests when `r = 3`
      split_ifs at hextra with h3
      · have hqS : (∀ n, (qStarForm r 0).Defined (ν n)) ∧
            Tendsto (fun n : ℕ => (n : ℝ) * (qStarForm r 0).eval (ν n)) atTop
              (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] * (1 / 2))) := by
          have h0y : (0 : ℕ) ≠ yLabel 0 := by unfold yLabel; omega
          have h0z : (0 : ℕ) ≠ zStarLabel r := by unfold zStarLabel; omega
          refine ⟨fun n => defined_qStarForm E _ h0y, ?_⟩
          have h01 := axis₀_ne_axis₁ hd
          have hlim := tendsto_scaled_step_response E h01 0
          rw [E.norm_hessian_single_eq h01 h01.symm] at hlim
          simp only [sub_zero, Pi.zero_apply, Int.cast_zero] at hlim
          refine hlim.congr fun n => ?_
          rw [eval_qStarForm E _ h0z h0y, axialWitness_zero,
            axialWitness_yLabel param hd hr hrd sol n (by omega),
            axialWitness_zStarLabel param hd hr hrd sol n h3, sub_zero, sub_zero]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hextra
        rcases hextra with rfl | rfl | rfl
        · have hne : yLabel 0 ≠ zStarLabel r := by unfold yLabel zStarLabel; omega
          refine ⟨Eventually.of_forall fun n => by simp,
            (param.prec : ℝ) * (K (step (axis₀ hd)) - (param.unitApprox : ℝ)), ?_, ?_⟩
          · refine tendsto_const_nhds.congr fun n => ?_
            rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (defined_pairVar _ _ _),
              Rat.cast_natCast, eval_pairVar_of_ne E hne,
              axialWitness_yLabel param hd hr hrd sol n (by omega),
              axialWitness_zStarLabel param hd hr hrd sol n h3]
            rw [show n • step (axis₀ hd) + step (axis₁ hd) - n • step (axis₀ hd) =
              step (axis₁ hd) by abel, E.kernel_step_eq (axis₁ hd) (axis₀ hd)]
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hunit
        · refine ⟨Eventually.of_forall fun n => by simp [hqS.1 n], 0, ?_, by simpa using hε_pos⟩
          have hq0 : Tendsto (fun n => (qStarForm r 0).eval (ν n)) atTop (𝓝 0) := by
            have h1 := hqS.2.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            simp only [mul_zero] at h1
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
          simpa only [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast, mul_zero] using
            hq0.const_mul (param.prec : ℝ)
        · have hdef : ∀ᶠ n in atTop, (RatForm.const (param.prec : ℚ) *
              (qStarForm r 0 / sForm r - RatForm.const param.ratioApprox)).Defined (ν n) := by
            filter_upwards [hs_pos] with n hsp; simp [ν, hqS.1 n, hs.1 n, hsp.ne']
          refine ⟨hdef, (param.prec : ℝ) * (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
              ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
              (2 * iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) - (param.ratioApprox : ℝ)),
            ?_, ?_⟩
          · have hdiv : Tendsto (fun n => (qStarForm r 0).eval (ν n) / (sForm r).eval (ν n)) atTop
                (𝓝 (iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                  ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
                  (2 * iteratedFDeriv ℝ 2 E.norm
                    (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]))) := by
              have h1 := hqS.2.div hs.2 hc0_pos.ne'
              rw [show iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                    ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] * (1 / 2) /
                  iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1] =
                  iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₁ hd) 1)
                    ![Pi.single (axis₀ hd) 1, Pi.single (axis₀ hd) 1] /
                  (2 * iteratedFDeriv ℝ 2 E.norm
                    (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
                    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) by ring] at h1
              refine h1.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with n hn
              dsimp only [ν]; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (by omega))
            refine ((hdiv.sub tendsto_const_nhds).const_mul (param.prec : ℝ)).congr' ?_
            filter_upwards [hs_pos] with n hsp
            have hdiv_d : (qStarForm r 0 / sForm r).Defined (ν n) := by
              simp [ν, hqS.1 n, hs.1 n, hsp.ne']
            rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const hdiv_d, RatForm.eval_div,
              Rat.cast_natCast]
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]; exact hratio
      · simp at hextra
  · have hlen : (group1Tests param r).length ≤ 3 * r + 3 := by
      unfold group1Tests
      simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
        List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      split_ifs <;> simp <;> omega
    have hlen_r : ((group1Tests param r).length : ℝ) ≤ 3 * (r : ℝ) + 3 := by exact_mod_cast hlen
    have hden_pos : (0 : ℝ) < 32 * r + 32 := by positivity
    calc ((group1Tests param r).length : ℝ) * ε ^ 2
        ≤ (3 * (r : ℝ) + 3) * (1 / (32 * r + 32)) ^ 2 :=
          mul_le_mul_of_nonneg_right hlen_r (sq_nonneg _)
      _ = 3 / (1024 * ((r : ℝ) + 1)) := by field_simp [hden_pos.ne']; ring
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr
          linarith

end Percolation.Lattice.Packed
