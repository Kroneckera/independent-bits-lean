/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.ClassSumsMeasurable

/-!
# The large-block contribution to the ordinary rank bill

The enlarged likelihood pays for the large components and reserves a credit on the small
ones. The rank bound at the thinned rates controls both sums together. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Real (exp exp_pos)

namespace Percolation.Influence.BondExponent

open RankBill

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ}

private noncomputable def classMean (r : E → ℝ)
    (F : V → ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ) (L : ℝ) : ℝ :=
  markedPoissonExp r (fun n π s _ => classSum eqv F L n π s)

private theorem block_eq (r : E → ℝ) (P : ℕ → Prop) (L : ℝ) :
    bDens L * bondBlockTerm G eqv a b r P L = (expOpenRank G eqv r)⁻¹ *
      (bDens L * classMean eqv r (fun v => charge G eqv a b r v P) L) := by
  classical
  rw [bondBlockTerm, mul_left_comm]
  simp only [classMean, classSum_apply, charge_apply, share_eq, mul_assoc]

/-- For any selection of component ranks, the normalized contribution is integrable against
ordinary age. This also covers zero expected rank and does not require the bond assumption. -/
theorem integrableOn_bondBlockTerm (hr : ∀ e, 0 ≤ r e) (P : ℕ → Prop) :
    IntegrableOn (fun L => bDens L * bondBlockTerm G eqv a b r P L) (Set.Ioi bL0) := by
  simp_rw [block_eq]
  have h := classSum_bound eqv (fun v => charge_bound G eqv a b v hr P) (by positivity)
  exact (h.integrable_mean hr).const_mul _

private theorem credit_eq (r : E → ℝ) :
    bondSmallCredit G eqv a b r = (expOpenRank G eqv r)⁻¹ *
      ∫ L in Set.Ioi bL0, bDens L * classMean eqv r (credit G eqv a b r) L := by
  unfold bondSmallCredit
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun L => mul_left_comm _ _ _)

variable {G}

private theorem integral_payment_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) :
    (∫ L in Set.Ioi bL0, bDens L * classMean eqv r (payment G eqv r) L) ≤
      expOpenRank G eqv r := by
  have hp := classSum_bound eqv (fun v => payment_bound G eqv v hr) (by positivity)
  refine (setIntegral_mono_on (hp.integrable_mean hr)
    ((integrableOn_bDens_Ioi bL0).mul_const (expOpenRank G eqv r)) measurableSet_Ioi ?_).trans_eq ?_
  · intro L hL
    rw [mean_classSum_payment eqv hG hr hL]
    refine mul_le_mul_of_nonneg_left (expOpenRank_mono G eqv ?_ ?_) (dens_nonneg L)
    · exact fun e => mul_nonneg (sub_nonneg.mpr (tilt_lt_one hL le_rfl).le) (hr e)
    · exact fun e => mul_le_of_le_one_left (hr e) (sub_le_self _ (by positivity))
  · rw [integral_mul_const, integral_bDens_Ioi, sub_self, mul_zero, Real.exp_zero, one_mul]

private theorem integrated_balance_le (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)),
      bDens L * classMean eqv r (fun v => charge G eqv a b r v (bKStar ≤ ·)) L) +
      bC * (∫ L in Set.Ioi bL0, bDens L * classMean eqv r (credit G eqv a b r) L) -
      bC * (120 : ℝ) ^ bAlpha * (∫ L in Set.Ioi bL0,
        bDens L * classMean eqv r (payment G eqv r) L) ≤ 1 / 10000 * expOpenRank G eqv r := by
  have hx := classSum_bound eqv (fun v => charge_bound G eqv a b v hr (bKStar ≤ ·))
    (by positivity)
  have hy := classSum_bound eqv (fun v => credit_bound G eqv a b v hr) (by positivity)
  have hz := classSum_bound eqv (fun v => payment_bound G eqv v hr) (by positivity)
  let d := bondLongCutoff (expOpenRank G eqv r)
  have h := (hx.balance hy hz d).integral_mean_le hr
    (fun ω => 1 / 10000 * (openRank G eqv ω : ℝ))
    (integral_classSum_balance_le eqv G a b hr hZ)
  rw [bernExp_const_mul] at h
  refine (integral_balance d (hx.integrable_mean hr) (hy.integrable_mean hr)
    (hz.integrable_mean hr)).symm.le.trans ?_
  refine le_trans (le_of_eq ?_) h
  exact setIntegral_congr_fun measurableSet_Ioi fun L hL =>
    congrArg (bDens L * ·) (hx.mean_balance hy hz hr d hL).symm

private theorem normalize_bill {Z X Y P : ℝ} (hZ : 0 < Z) (hp : P ≤ Z)
    (h : X + bC * Y - bC * (120 : ℝ) ^ bAlpha * P ≤ 1 / 10000 * Z) :
    Z⁻¹ * X ≤ 2173 / 10000 - bC * (Z⁻¹ * Y) := by
  have hc : 0 ≤ bC := by unfold bC; positivity
  have hpay := (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ bC * (120 : ℝ) ^ bAlpha)).trans
    (mul_le_mul_of_nonneg_right payment_coeff_le hZ.le)
  rw [le_sub_iff_add_le, mul_left_comm bC, ← mul_add, inv_mul_le_iff₀ hZ]
  linarith only [h, hpay]

/-- The short-age large-block bill, net of the credit reserved for small nonterminal blocks. -/
theorem bond_large_blocks_bill_le {G : Network V E} (hG : G.IsBond) (eqv : Setoid V) (a b : V)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)),
      bDens L * bondLargeBlockTerm G eqv a b r L) ≤
      2173 / 10000 - bC * bondSmallCredit G eqv a b r := by
  simp_rw [bondLargeBlockTerm_apply, block_eq]
  rw [integral_const_mul, credit_eq]
  exact normalize_bill (lt_of_lt_of_le (exp_pos _) hZ) (integral_payment_le eqv hG hr)
    (integrated_balance_le eqv a b hr hZ)

end Percolation.Influence.BondExponent
