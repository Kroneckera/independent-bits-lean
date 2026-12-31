/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Witness.Placement

/-!
# Cross responses on the axial placement

Separate distinct stations and bound their diagonal and off-diagonal responses, including
the extra step needed for the three-cycle.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- `aTests ++ cTests` of Group 2 vanish along `axialWitness`. -/
private lemma witness_accepts_group2_ac (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (sol : ℕ → ℕ) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 16)
      (((List.range r).flatMap fun i =>
        [.const (param.prec : ℚ) * aForm i, .const (param.prec : ℚ) * (aForm i / aForm 0 - 1)]) ++
       ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
        if i = j then []
        else [.const (param.prec : ℚ) * (pairVar (yLabel i) (yLabel j) / aForm 0)]))
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  have hlam_pos := E.norm_single_pos (axis₀ hd)
  have ha_eq : ∀ i < r, ∀ n, (aForm i).eval (ν n) = K (n • step (axis₀ hd)) := fun i hi n => by
    rw [eval_aForm E, axialWitness_zero, axialWitness_yLabel param hd hr hrd sol n hi, sub_zero]
    exact kernel_nsmul_step_eq E n ⟨i, hi.trans_le hrd⟩ (axis₀ hd)
  have ha0_lim : Tendsto (fun n : ℕ => K (n • step (axis₀ hd))) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ => E.decayConst *
        Real.exp (-((n : ℝ) * E.norm (Pi.single (axis₀ hd) 1))))
      (fun n => (E.pos _).le) (fun n => ?_) ?_
    · have hle := E.le_exp_neg_norm (n • step (axis₀ hd))
      have hvec : (fun k => ((n • step (axis₀ hd)) k : ℝ)) =
          (n : ℝ) • Pi.single (axis₀ hd) 1 := by
        ext k; by_cases hk : k = (axis₀ hd)
        · subst hk; simp
        · simp [step_of_ne hk, Pi.single_eq_of_ne hk]
      have hnorm_eq : E.norm (fun k => ((n • step (axis₀ hd)) k : ℝ)) =
          (n : ℝ) * E.norm (Pi.single (axis₀ hd) 1) := by
        rw [hvec, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      rwa [hnorm_eq] at hle
    · have hneg : Tendsto (fun n : ℕ => -((n : ℝ) * E.norm (Pi.single (axis₀ hd) 1)))
          atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg (r := -E.norm (Pi.single (axis₀ hd) 1))
          (by linarith) tendsto_natCast_atTop_atTop).congr fun n => by ring
      have hlim := (Real.tendsto_exp_atBot.comp hneg).const_mul E.decayConst
      rw [mul_zero] at hlim
      exact hlim
  refine eventually_acceptsWithin (by norm_num) fun u hu => ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rcases hu with ⟨i, hi, rfl | rfl⟩ | ⟨i, hi, j, hj, hmem⟩
  · refine ⟨Eventually.of_forall fun _ => by simp [aForm], ?_⟩
    have hlim := ha0_lim.const_mul (param.prec : ℝ)
    rw [mul_zero] at hlim
    exact hlim.congr fun n => by
      rw [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast, ha_eq i hi n]
  · refine ⟨Eventually.of_forall fun n => by
      simp only [RatForm.defined_mul, RatForm.defined_const, RatForm.defined_sub,
        RatForm.defined_one, RatForm.defined_div, true_and, and_true]
      exact ⟨defined_aForm _ i, defined_aForm _ 0,
        by rw [ha_eq 0 (by omega) n]; exact (E.pos _).ne'⟩, ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    have hd_div : (aForm i / aForm 0).Defined (ν n) := by
      simp only [RatForm.defined_div]
      exact ⟨defined_aForm _ i, defined_aForm _ 0,
        by rw [ha_eq 0 (by omega) n]; exact (E.pos _).ne'⟩
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_one hd_div, RatForm.eval_div,
      ha_eq i hi n, ha_eq 0 (by omega) n, div_self (E.pos _).ne', sub_self, mul_zero]
  · split_ifs at hmem with hij
    · simp at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      have hne_y : yLabel i ≠ yLabel j := by unfold yLabel; omega
      refine ⟨Eventually.of_forall fun n => by
        simp only [RatForm.defined_mul, RatForm.defined_const, RatForm.defined_div, true_and]
        exact ⟨defined_pairVar _ _ _, defined_aForm _ 0,
          by rw [ha_eq 0 (by omega) n]; exact (E.pos _).ne'⟩, ?_⟩
      let I : Fin d := ⟨i, hi.trans_le hrd⟩
      let J : Fin d := ⟨j, hj.trans_le hrd⟩
      have hIJ : I ≠ J := fun h => hij (congrArg Fin.val h)
      have hlim := tendsto_pow_ratio_axial hd E (i := I) (j := J) (a := 1) (b := 1) hIJ
        (by simpa only [Nat.cast_one, one_mul] using E.norm_single_lt_norm_sub_single hIJ)
      have hlim' : Tendsto (fun n : ℕ =>
          (pairVar (yLabel i) (yLabel j) / aForm 0).eval (ν n)) atTop (𝓝 0) :=
        hlim.congr fun n => by
          dsimp only [ν]
          rw [RatForm.eval_div, eval_pairVar_of_ne E hne_y,
            axialWitness_yLabel param hd hr hrd sol n hi,
            axialWitness_yLabel param hd hr hrd sol n hj, ha_eq 0 (by omega) n, pow_one,
            pow_one, ← E.kernel_neg (n • step J - n • step I), neg_sub,
            kernel_nsmul_step_eq E n ⟨i, hi.trans_le hrd⟩ (axis₀ hd)]
      simpa only [RatForm.eval_mul, RatForm.eval_const, Rat.cast_natCast, mul_zero] using
        hlim'.const_mul (param.prec : ℝ)

/-- Reversing both displacements preserves the kernel ratio at an observation station. -/
private lemma kernel_ratio_reverse (E : KernelExpansion d K) (x y z : Site d) :
    K (x - y) / K (x - z) = K (y - x) / K (z - x) := by
  rw [← E.kernel_neg (x - y), ← E.kernel_neg (x - z), neg_sub, neg_sub]

/-- A diagonal response inherits the error bound of its rational approximation. -/
private lemma diagonal_residual {V : Type*} {ν : ℕ → V → ℝ} {W : RatForm V} {D ε : ℝ}
    (param : PackedParam) (hW : ∀ n, W.Defined (ν n))
    (hlim : Tendsto (fun n => W.eval (ν n)) atTop (𝓝 D))
    (hdiag : (param.prec : ℝ) * |(param.diagWApprox : ℝ) - D| < ε) :
    let u : RatForm V := .const (param.prec : ℚ) * (W - .const param.diagWApprox)
    ∃ L : ℝ, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
      Tendsto (fun n => u.eval (ν n)) atTop (𝓝 L) ∧ |L| < ε := by
  refine ⟨(param.prec : ℝ) * (D - (param.diagWApprox : ℝ)),
    Eventually.of_forall fun n => by simp [hW n], ?_, ?_⟩
  · refine ((hlim.sub tendsto_const_nhds).const_mul (param.prec : ℝ)).congr fun n => ?_
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_const (hW n), Rat.cast_natCast]
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
    exact hdiag

/-- If `n * (W - 1)` tends to `-H / 2`, the precision test tends to zero and the
calibrated test is controlled by the ratio of `H` to the calibration curvature. -/
private lemma off_diagonal_residuals (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (hC : 0 < param.crossScale) (sol : ℕ → ℕ)
    (W : RatForm (ℕ × ℕ)) {H : ℝ}
    (hoff : |H| / (2 * (param.crossScale : ℝ) *
      iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
        ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) < 1 / (32 * r * r + 32)) :
    let ν := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
    (∀ n, W.Defined (ν n)) →
    Tendsto (fun n : ℕ => (n : ℝ) * (W.eval (ν n) - 1)) atTop (𝓝 (-H / 2)) →
    ∀ u ∈ [.const (param.prec : ℚ) * (W - 1),
        (W - 1) / (.const (param.crossScale : ℚ) * sForm r)],
      ∃ L : ℝ, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
        Tendsto (fun n => u.eval (ν n)) atTop (𝓝 L) ∧ |L| < 1 / (32 * r + 32 : ℝ) := by
  intro ν hW hnw u hu
  have hn : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => (Nat.cast_pos.2 h).ne'
  rw [List.mem_cons, List.mem_singleton] at hu
  rcases hu with rfl | rfl
  · refine ⟨0, Eventually.of_forall fun n => by simp [hW n], ?_, by rw [abs_zero]; positivity⟩
    have hw : Tendsto (fun n => W.eval (ν n) - 1) atTop (𝓝 0) := by
      refine (hnw.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [hn] with n hn'
      exact mul_div_cancel_left₀ _ hn'
    have hlim := hw.const_mul (param.prec : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [RatForm.eval_mul, RatForm.eval_const, eval_sub_one (hW n), Rat.cast_natCast]
  · obtain ⟨_, _, _, _, hc⟩ := calibration_bounds hd E
    have hC' : (0 : ℝ) < param.crossScale := Nat.cast_pos.2 hC
    have hs := tendsto_witness_sForm hd E hr hrd param sol
    have hlim := hnw.div (hs.2.const_mul (param.crossScale : ℝ)) (mul_pos hC' hc).ne'
    refine ⟨_, ?_, hlim.congr' ?_, ?_⟩
    · filter_upwards [hs.2.eventually_ne hc.ne'] with n hns
      have hs_ne : (sForm r).eval (ν n) ≠ 0 := right_ne_zero_of_mul hns
      simp [ν, hW n, hs.1 n, hs_ne, hC.ne']
    · filter_upwards [hn] with n hn'
      dsimp only [Pi.div_apply, ν]
      rw [RatForm.eval_div, eval_sub_one (hW n), RatForm.eval_mul, RatForm.eval_const,
        Rat.cast_natCast, mul_left_comm (param.crossScale : ℝ) (n : ℝ), mul_div_mul_left _ _ hn']
    · rw [div_div, ← mul_assoc, abs_div, abs_neg,
        abs_of_pos (mul_pos (mul_pos zero_lt_two hC') hc)]
      refine hoff.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (one_le_two.trans hr)
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) hr') _

/-- `wExtra` residuals of Group 2 (`r = 3`) are bounded by `ε = 1 / (32 r + 32)`. -/
private lemma witness_accepts_group2_wExtra (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (hC : 0 < param.crossScale) (sol : ℕ → ℕ)
    (hdiag : (param.prec : ℝ) * |(param.diagWApprox : ℝ) -
      Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| <
      1 / (32 * r + 32))
    (hoff : ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |iteratedFDeriv ℝ 2 E.norm
          (Pi.single ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩ 1 -
            Pi.single (j.castLE hrd) 1)
          ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1]| /
        (2 * (param.crossScale : ℝ) *
          iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) < 1 / (32 * r * r + 32)) :
    let ν := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
    ∀ u ∈ (if r = 3 then
        [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
         .const (param.prec : ℚ) * (wStarForm r 2 - 1),
         (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)]
      else []),
      ∃ L : ℝ, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
        Tendsto (fun n => u.eval (ν n)) atTop (𝓝 L) ∧ |L| < 1 / (32 * r + 32 : ℝ) := by
  intro ν u hextra
  split_ifs at hextra with h3
  · rw [List.mem_cons] at hextra
    rcases hextra with rfl | hu
    · refine diagonal_residual (ν := ν) (W := wStarForm r 1) param
        (fun n => defined_wStarForm E _ one_ne_zero) ?_ hdiag
      refine (tendsto_witness_diagonal hd E (axis₀_ne_axis₁ hd)).congr fun n => ?_
      rw [eval_wStarForm E _ hr one_ne_zero, axialWitness_zStarLabel param hd hr hrd sol n h3,
        axialWitness_yLabel param hd hr hrd sol n (i := 1) hr,
        axialWitness_yLabel param hd hr hrd sol n (axis₀ hr).isLt,
        kernel_ratio_reverse E (n • step (axis₁ hd))]
    · have hbp : basePerm r 1 = 2 := by simp [basePerm, h3]
      have hoff10 := hoff (axis₁ hr) (axis₀ hr) (by simp) (by simp [hbp])
      simp only [hbp] at hoff10
      refine off_diagonal_residuals hd E hr hrd param hC sol (wStarForm r 2) hoff10
        (fun n => defined_wStarForm E _ two_ne_zero) ?_ u hu
      have h₂ : 2 < r := by omega
      let k : Fin d := ⟨2, h₂.trans_le hrd⟩
      have hlim := tendsto_witness_off_diagonal E (a := axis₀ hd) (b := k) (c := axis₁ hd)
        (by simp [k, Fin.ext_iff]) (axis₀_ne_axis₁ hd) (by simp [k, Fin.ext_iff])
      rw [← E.norm_hessian_neg, neg_sub] at hlim
      refine hlim.congr fun n => ?_
      rw [eval_wStarForm E _ h₂ two_ne_zero, axialWitness_zStarLabel param hd hr hrd sol n h3,
        axialWitness_yLabel param hd hr hrd sol n h₂,
        axialWitness_yLabel param hd hr hrd sol n (axis₀ hr).isLt,
        kernel_ratio_reverse E (n • step k)]
  · simp at hextra

/-- `wTests` residuals of Group 2 are bounded by `ε = 1 / (32 r + 32)`. -/
private lemma witness_accepts_group2_wMain (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (hC : 0 < param.crossScale) (sol : ℕ → ℕ)
    (hdiag : (param.prec : ℝ) * |(param.diagWApprox : ℝ) -
      Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| <
      1 / (32 * r + 32))
    (hoff : ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |iteratedFDeriv ℝ 2 E.norm
          (Pi.single ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩ 1 -
            Pi.single (j.castLE hrd) 1)
          ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1]| /
        (2 * (param.crossScale : ℝ) *
          iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) < 1 / (32 * r * r + 32)) :
    let ν := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
    ∀ u ∈ ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
        if j = basePerm r i then []
        else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
        else [.const (param.prec : ℚ) * (wForm r i j - 1),
          (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]),
      ∃ L : ℝ, (∀ᶠ n in atTop, u.Defined (ν n)) ∧
        Tendsto (fun n => u.eval (ν n)) atTop (𝓝 L) ∧ |L| < 1 / (32 * r + 32 : ℝ) := by
  intro ν u hu
  simp only [List.mem_flatMap, List.mem_range] at hu
  obtain ⟨i, hi, j, hj, hmem⟩ := hu
  let a : Fin d := ⟨basePerm r i, (basePerm_lt hr hi).trans_le hrd⟩
  let b : Fin d := ⟨j, hj.trans_le hrd⟩
  let c : Fin d := ⟨i, hi.trans_le hrd⟩
  have hac : a ≠ c := fun h => basePerm_ne hi (congrArg Fin.val h)
  split_ifs at hmem with hjb hji
  · simp at hmem
  · rw [List.mem_singleton] at hmem
    subst u j
    refine diagonal_residual (ν := ν) (W := wForm r i i) param
      (fun n => defined_wForm E _ hjb) ?_ hdiag
    refine (tendsto_witness_diagonal hd E hac).congr fun n => ?_
    rw [eval_wForm E _ hi hjb, axialWitness_zLabel param hd hr hrd sol n hi,
      axialWitness_yLabel param hd hr hrd sol n hi,
      axialWitness_yLabel param hd hr hrd sol n (basePerm_lt hr hi),
      kernel_ratio_reverse E (n • step c)]
  · refine off_diagonal_residuals hd E hr hrd param hC sol (wForm r i j)
      (hoff ⟨i, hi⟩ ⟨j, hj⟩ hji hjb) (fun n => defined_wForm E _ hjb) ?_ u hmem
    have hab : a ≠ b := fun h => hjb (congrArg Fin.val h).symm
    have hbc : b ≠ c := fun h => hji (congrArg Fin.val h)
    refine (tendsto_witness_off_diagonal E hab hac hbc).congr fun n => ?_
    rw [eval_wForm E _ hj hjb, axialWitness_zLabel param hd hr hrd sol n hi,
      axialWitness_yLabel param hd hr hrd sol n hj,
      axialWitness_yLabel param hd hr hrd sol n (basePerm_lt hr hi),
      kernel_ratio_reverse E (n • step b)]

/-- Group 2 acceptance along `axialWitness`. -/
theorem witness_accepts_group2 (hd : 2 ≤ d) (E : KernelExpansion d K) {r : ℕ}
    (hr : 2 ≤ r) (hrd : r ≤ d) (param : PackedParam) (hC : 0 < param.crossScale) (sol : ℕ → ℕ)
    (hdiag : (param.prec : ℝ) * |(param.diagWApprox : ℝ) -
      Real.exp (E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1) / 2)| <
      1 / (32 * r + 32))
    (hoff : ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
      |iteratedFDeriv ℝ 2 E.norm
          (Pi.single ⟨basePerm r i.val, (basePerm_lt hr i.isLt).trans_le hrd⟩ 1 -
            Pi.single (j.castLE hrd) 1)
          ![Pi.single (i.castLE hrd) 1, Pi.single (i.castLE hrd) 1]| /
        (2 * (param.crossScale : ℝ) *
          iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
            ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]) < 1 / (32 * r * r + 32)) :
    ∀ᶠ n in atTop, AcceptsWithin (1 / 4) (group2Tests param r)
      (pairReadingK K (axialWitness param d r hd hr hrd sol n)) := by
  let ν : ℕ → ℕ × ℕ → ℝ := fun n => pairReadingK K (axialWitness param d r hd hr hrd sol n)
  change ∀ᶠ n in atTop, AcceptsWithin (1 / 4) (group2Tests param r) (ν n)
  unfold group2Tests
  dsimp only
  have h_ac := witness_accepts_group2_ac hd E hr hrd param sol
  set ε : ℝ := 1 / (32 * r + 32 : ℝ)
  have h_ww : ∀ᶠ n in atTop, AcceptsWithin (3 / 16)
      (((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
          if j = basePerm r i then []
          else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
          else [.const (param.prec : ℚ) * (wForm r i j - 1),
            (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]) ++
       (if r = 3 then
          [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
           .const (param.prec : ℚ) * (wStarForm r 2 - 1),
           (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)]
        else [])) (ν n) := by
    refine eventually_acceptsWithin_const_bound (ε := ε) (by norm_num) (fun u hu => ?_) ?_
    · rw [List.mem_append] at hu
      rcases hu with hu1 | hu2
      · obtain ⟨L, hdef, hlim, hL⟩ :=
          witness_accepts_group2_wMain hd E hr hrd param hC sol hdiag hoff u hu1
        exact ⟨hdef, L, hlim, hL⟩
      · obtain ⟨L, hdef, hlim, hL⟩ :=
          witness_accepts_group2_wExtra hd E hr hrd param hC sol hdiag hoff u hu2
        exact ⟨hdef, L, hlim, hL⟩
    · have hlen : (((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
            if j = basePerm r i then []
            else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
            else [.const (param.prec : ℚ) * (wForm r i j - 1),
              (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]) ++
          (if r = 3 then
            [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
             .const (param.prec : ℚ) * (wStarForm r 2 - 1),
             (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)]
          else [])).length ≤ 2 * r * r + 3 := by
        rw [List.length_append]
        have h1 : ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
            if j = basePerm r i then []
            else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
            else [.const (param.prec : ℚ) * (wForm r i j - 1),
              (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]).length ≤
            2 * r * r := by
          rw [List.length_flatMap]
          calc ((List.range r).map fun i => ((List.range r).flatMap fun j =>
                if j = basePerm r i then []
                else if j = i then
                  [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
                else [.const (param.prec : ℚ) * (wForm r i j - 1),
                  (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]).length).sum
              ≤ ((List.range r).map fun _ => 2 * r).sum := by
                refine List.sum_le_sum fun i _ => ?_
                rw [List.length_flatMap]
                calc ((List.range r).map fun j => (if j = basePerm r i then []
                      else if j = i then
                        [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
                      else [.const (param.prec : ℚ) * (wForm r i j - 1),
                        (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]).length).sum
                    ≤ ((List.range r).map fun _ => 2).sum := by
                      refine List.sum_le_sum fun j _ => ?_; split_ifs <;> simp
                  _ = 2 * r := by simp [mul_comm]
            _ = 2 * r * r := by simp [mul_comm]
        have h2 : (if r = 3 then
            [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
             .const (param.prec : ℚ) * (wStarForm r 2 - 1),
             (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)] else []).length ≤ 3 :=
          by split_ifs <;> simp
        omega
      let L_ww : List (RatForm (ℕ × ℕ)) :=
        ((List.range r).flatMap fun i => (List.range r).flatMap fun j =>
            if j = basePerm r i then []
            else if j = i then [.const (param.prec : ℚ) * (wForm r i j - .const param.diagWApprox)]
            else [.const (param.prec : ℚ) * (wForm r i j - 1),
              (wForm r i j - 1) / (.const (param.crossScale : ℚ) * sForm r)]) ++
          (if r = 3 then
            [.const (param.prec : ℚ) * (wStarForm r 1 - .const param.diagWApprox),
             .const (param.prec : ℚ) * (wStarForm r 2 - 1),
             (wStarForm r 2 - 1) / (.const (param.crossScale : ℚ) * sForm r)]
          else [])
      have hlen_r : (L_ww.length : ℝ) ≤ 2 * (r : ℝ) * r + 3 := by exact_mod_cast hlen
      have hden : (0 : ℝ) < (32 * r + 32) ^ 2 := by positivity
      calc (L_ww.length : ℝ) * ε ^ 2
          ≤ (2 * (r : ℝ) * r + 3) / (32 * r + 32) ^ 2 := by
            rw [show ε ^ 2 = 1 / (32 * (r : ℝ) + 32) ^ 2 by
              dsimp only [ε]; rw [div_pow, one_pow], mul_one_div]
            exact div_le_div_of_nonneg_right hlen_r hden.le
        _ ≤ 3 / 16 := by
            rw [div_le_div_iff₀ hden (by norm_num)]
            have : (2 : ℝ) ≤ r := by exact_mod_cast hr
            nlinarith
  filter_upwards [h_ac, h_ww] with n h1 h2
  have happ := h1.append h2
  rw [show (1 / 16 : ℝ) + 3 / 16 = 1 / 4 by norm_num] at happ
  simpa only [List.append_assoc] using happ

end Percolation.Lattice.Packed
