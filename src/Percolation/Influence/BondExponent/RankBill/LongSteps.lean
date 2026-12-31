/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Fresh
public import Percolation.Influence.BondExponent.OpenRank.CrossingSquare
public import Percolation.Influence.BondExponent.RankBill.Measurable

/-!
# The long branch of the ordinary bond step

Complete the word at the actual freeze times. Conditional Jensen and freshness bound the
scaled second moment by the parent crossing second moment. The exponential age tail pays
both the normalized bill and the exponential moment of the logarithmic loss.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {r : E → ℝ}

/-- Completing the exposed word removes the conditioning in the Jensen bound. This
comparison does not require a bond network or an all-pairs crossing estimate. -/
theorem markedPoissonExp_bondChildDeriv_scaled_sq_le (G : Network V E) (eqv : Setoid V)
    (a b : V) (hr : ∀ e, 0 ≤ r e) {L : ℝ} (hL : 0 ≤ L) :
    Real.exp (2 * L) * markedPoissonExp r (fun _ π _ u => bondChildDeriv G eqv r a b L π u ^ 2) ≤
      bernExp (rateBias r) (fun ω => termCrossRate G eqv r ω a b ^ 2) := by
  let Φ := fun ω => termCrossRate G eqv r ω a b ^ 2
  let F := fun (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) =>
    Real.exp (2 * L) * bondChildDeriv G eqv r a b L π u ^ 2
  let T := fun (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) =>
    FreezeStep.test (fun _ => Φ) G eqv a b r L univ (List.ofFn fun k => (π k, u k))
  have hΦ (ω : E → Bool) : Φ ω ∈ Set.Icc 0 (∑ y, Φ y) :=
    ⟨sq_nonneg _, single_le_sum (f := Φ) (fun _ _ => sq_nonneg _) (mem_univ ω)⟩
  have hT (m π u) : T m π u ∈ Set.Icc 0 (∑ y, Φ y) :=
    FreezeStep.test_mem G eqv a b L hr (fun _ => hΦ) univ _
  have hle (m π u) : F m π u ≤ T m π u := by
    simp only [T, FreezeStep.test_univ]
    exact bondChildDeriv_scaled_sq_le G eqv a b hr L π u
  have hm (m : ℕ) (π : Fin m → E) : Measurable (F m π) :=
    measurable_const.mul (((measurable_bondChildDeriv G eqv a b π).comp
      (measurable_const.prodMk measurable_id)).pow_const 2)
  have h := markedPoissonExp_mono_s hr (f := F) (g := T)
    (fun m π u => (abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).trans_le
      ((hle m π u).trans (hT m π u).2))
    (fun m π u => (abs_of_nonneg (hT m π u).1).trans_le (hT m π u).2) hm
    (fun _ π => FreezeStep.measurable_test_append (fun _ => Φ) G eqv a b r L univ [] π) hle
  rw [markedPoissonExp_swap_su r F, markedPoissonExp_swap_su r T] at h
  rw [← markedPoissonExp_const_mul]
  refine h.trans_eq ?_
  simp only [T, FreezeStep.test_univ]
  exact markedPoissonExp_wbFreeze_fresh_const G eqv a b hr hL (Φ := Φ) fun _ => sq_nonneg _

/-- The ordinary second moment at fixed age with the all-pairs crossing bound. -/
theorem markedPoissonExp_bondChildDeriv_sq_le (hCross : CrossingRateSecondMomentZero.{u, v})
    (hG : G.IsBond) (eqv : Setoid V) (a b : V) (hr : ∀ e, 0 ≤ r e) {L : ℝ} (hL : 0 ≤ L) :
    markedPoissonExp r (fun _ π _ u => bondChildDeriv G eqv r a b L π u ^ 2) ≤
      128 * Real.exp (-2 * L) * expOpenRank G eqv r := by
  rw [neg_mul, Real.exp_neg, mul_comm 128, mul_assoc, ← div_eq_inv_mul,
    le_div_iff₀' (Real.exp_pos _)]
  exact (markedPoissonExp_bondChildDeriv_scaled_sq_le G eqv a b hr hL).trans
    (bernExp_termCrossRate_sq_le_128_mul_expOpenRank hCross hG eqv hr a b)

private theorem long_tail_le {Z : ℝ} (hZ : bZStar ≤ Z) :
    (∫ L in Set.Ioi (bondLongCutoff Z), bDens L) * (128 * Real.exp 12) ≤ 1 / 10000 := by
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hZ)).mpr hZ
  have hage : -bAlpha * (bondLongCutoff Z - bL0) + 12 ≤ -(7 * 8 : ℝ) := by
    rw [bondLongCutoff_def, bAlpha, bL0]
    linarith only [hlog]
  have hpow : (9 : ℝ) ^ 7 ≤ Real.exp (7 * 8) := by
    have h : (9 : ℝ) ≤ Real.exp 8 := (by norm_num : (9 : ℝ) = 8 + 1).trans_le
      (Real.add_one_le_exp 8)
    exact (pow_le_pow_left₀ (by norm_num) h 7).trans_eq (by
      rw [← Real.exp_natCast_mul]; norm_num)
  rw [integral_bDens_Ioi, mul_left_comm, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hage)
    (by norm_num : (0 : ℝ) ≤ 128)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num), one_mul]
  exact le_trans (by norm_num) hpow

private theorem cutoff_rate_le {Z L : ℝ} (hZ : 0 < Z) (hL : bondLongCutoff Z < L) :
    Real.exp (-2 * L) * Z ≤ Real.exp 12 := by
  rw [← Real.exp_log hZ, ← Real.exp_add, Real.exp_le_exp]
  rw [bondLongCutoff_def] at hL
  linarith only [hL]

private theorem long_age_nonneg {Z L : ℝ} (hZ : bZStar ≤ Z) (hL : bondLongCutoff Z < L) :
    0 ≤ L :=
  (show 0 ≤ bL0 by rw [bL0]; norm_num).trans ((bL0_le_bondLongCutoff hZ).trans hL.le)

/-- The normalized outgoing volume on the long branch costs at most one ten-thousandth. -/
theorem bond_long_bill_le (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (eqv : Setoid V) (a b : V) (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioi (bondLongCutoff (expOpenRank G eqv r)), bDens L *
      markedPoissonExp r (fun _ π _ u =>
        Real.exp (2 * L) * bondOutVol G eqv r a b L π u / expOpenRank G eqv r)) ≤ 1 / 10000 := by
  have hpos : 0 < expOpenRank G eqv r := (Real.exp_pos _).trans_le hZ
  refine (setIntegral_mono_on (integrableOn_bond_ordinary_bill G eqv a b hr _)
    ((integrableOn_bDens_Ioi _).mul_const 128) measurableSet_Ioi ?_).trans ?_
  · intro L hL
    have hl := Set.mem_Ioi.mp hL
    refine mul_le_mul_of_nonneg_left ?_ (bDens_nonneg L)
    simp only [bondOutVol_def, ite_eq_right hl.not_ge, mul_div_right_comm,
      markedPoissonExp_const_mul]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact (markedPoissonExp_bondChildDeriv_scaled_sq_le G eqv a b hr
      (long_age_nonneg hZ hl)).trans
        (bernExp_termCrossRate_sq_le_128_mul_expOpenRank hCross hG eqv hr a b)
  rw [integral_mul_const]
  refine le_trans ?_ (long_tail_le hZ)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_exp_iff.mpr (by norm_num))) (integral_nonneg bDens_nonneg)

private theorem mean_exp_log_le (G : Network V E) (eqv : Setoid V) (a b : V)
    (hr : ∀ e, 0 ≤ r e) {L : ℝ} (hL : 0 ≤ L) :
    markedPoissonExp r (fun _ π _ u =>
      Real.exp (2 * max (Real.log (bondChildDeriv G eqv r a b L π u)) 0)) ≤
    1 + markedPoissonExp r (fun _ π _ u => bondChildDeriv G eqv r a b L π u ^ 2) := by
  let D := fun (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) => bondChildDeriv G eqv r a b L π u
  let F := fun m π u => Real.exp (2 * max (Real.log (D m π u)) 0)
  let S := fun m π u => D m π u ^ 2
  have hm (m : ℕ) (π : Fin m → E) : Measurable (D m π) := by
    simpa only [Function.comp_def, id_eq, D] using
      (measurable_bondChildDeriv G eqv a b (r := r) π).comp
        ((measurable_const (a := L)).prodMk (measurable_id (α := Fin m → ℝ)))
  have hs (m π u) : |S m π u| ≤ (∑ e, r e) ^ 2 := by
    refine (abs_of_nonneg (sq_nonneg (D m π u))).trans_le ?_
    exact pow_le_pow_left₀ (bondChildDeriv_nonneg G eqv a b π u hr L)
      (bondChildDeriv_le_sum G eqv a b π u hr hL) 2
  have hle (m π u) : F m π u ≤ 1 + S m π u :=
    exp_two_mul_max_log_le (bondChildDeriv_nonneg G eqv a b π u hr L)
  have hb (m π u) : |1 + S m π u| ≤ 1 + (∑ e, r e) ^ 2 :=
    (abs_add_le _ _).trans (add_le_add (abs_one.le) (hs m π u))
  rw [← markedPoissonExp_swap_su r F, ← markedPoissonExp_swap_su r S]
  have ha := markedPoissonExp_add_s hr (f := fun _ _ _ => 1) (g := S)
    (fun _ _ _ => abs_one.le) hs (fun _ _ => measurable_const) (fun m π => (hm m π).pow_const 2)
  rw [markedPoissonExp_const] at ha
  refine le_trans ?_ ha.le
  exact markedPoissonExp_mono_s hr (f := F) (g := fun m π u => 1 + S m π u)
    (fun m π u => (abs_of_pos (Real.exp_pos _)).trans_le
      ((hle m π u).trans ((le_abs_self _).trans (hb m π u)))) hb
    (fun m π => (measurable_const.mul ((hm m π).log.max measurable_const)).exp)
    (fun m π => measurable_const.add ((hm m π).pow_const 2)) hle

/-- The exponential moment of twice the positive logarithmic derivative loss, counting
only long steps. Short steps contribute exactly one before weighting by the age density. -/
theorem bond_long_moment_le (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (eqv : Setoid V) (a b : V) (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioi bL0, bDens L * markedPoissonExp r (fun _ π _ u =>
      Real.exp (if bondLongCutoff (expOpenRank G eqv r) < L then
        2 * max (Real.log (bondChildDeriv G eqv r a b L π u)) 0 else 0))) ≤ 1001 / 1000 := by
  let C := bondLongCutoff (expOpenRank G eqv r)
  have hi := integrableOn_bDens_Ioi bL0
  have ht : IntegrableOn ((Set.Ioi C).indicator (fun L => bDens L * (128 * Real.exp 12)))
      (Set.Ioi bL0) := (hi.mul_const _).indicator measurableSet_Ioi
  refine (setIntegral_mono_on (integrableOn_bond_long_moment G eqv a b hr bL0)
    (hi.add ht) measurableSet_Ioi ?_).trans ?_
  all_goals simp only [Pi.add_apply]
  · intro L _
    by_cases hl : C < L
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hl), ← mul_one_add]
      dsimp only [C] at hl
      simp only [ite_eq_left hl]
      have hL := long_age_nonneg hZ hl
      refine mul_le_mul_of_nonneg_left ((mean_exp_log_le G eqv a b hr hL).trans ?_)
        (bDens_nonneg L)
      refine add_le_add_right ((markedPoissonExp_bondChildDeriv_sq_le hCross hG eqv a b hr hL).trans
        ?_) _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cutoff_rate_le ((Real.exp_pos _).trans_le hZ) hl)
        (by norm_num)
    · simp only [C] at hl ⊢
      simp only [ite_eq_right hl, Real.exp_zero, markedPoissonExp_const, mul_one,
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hl), add_zero, le_refl]
  rw [integral_add hi ht, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (bL0_le_bondLongCutoff hZ)),
    integral_mul_const, integral_bDens_Ioi, sub_self, mul_zero, Real.exp_zero]
  exact (add_le_add_right (long_tail_le hZ) 1).trans (by norm_num)

end Percolation.Influence.BondExponent
