/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.LargeBlocks
public import Percolation.Influence.BondExponent.RankBill.LongSteps
public import Percolation.Influence.BondExponent.RankBill.ShortBlockSums
public import Percolation.Influence.BondExponent.RankBill.ShortSteps

/-!
# The ordinary bond-clock estimate

The low-rank credit cancels between the two block estimates. Only the contribution of long
steps uses the all-pairs second moment. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Percolation.Influence.BondExponent

universe u v

private theorem density_first_term :
    (∫ L in Set.Ioi bL0, bAlpha * exp (-L) / bThresh ^ 2) ≤ 1 / 20000 := by
  have he : ∀ x : ℝ, exp (-x) = exp (-1 * x) := fun x => by rw [neg_one_mul]
  simp_rw [he, integral_div, integral_const_mul]
  rw [integral_exp_mul_Ioi (by norm_num), neg_one_mul, neg_div_neg_eq, div_one]
  unfold bAlpha bThresh
  norm_num
  linarith only [exp_neg_bL0_le]

private theorem short_bonus {Z L : ℝ} (hZ : 0 < Z) (hL : L ≤ bondLongCutoff Z) :
    exp (2 * L) / Z ≤ 1 / 20000 := by
  rw [div_le_iff₀ hZ]
  have h : 2 * L ≤ -bL0 + log Z := by
    rw [bondLongCutoff_def] at hL
    unfold bL0
    linarith only [hL]
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_add, exp_log hZ]
  exact mul_le_mul_of_nonneg_right exp_neg_bL0_le hZ.le

private theorem short_error {Z : ℝ} (hZ : 0 < Z) {L : ℝ}
    (hL : L ∈ Set.Ioc bL0 (bondLongCutoff Z)) :
    bDens L * (exp (-L) / bThresh ^ 2 + exp (2 * L) / Z) ≤
      bAlpha * exp (-L) / bThresh ^ 2 + bDens L * (1 / 20000) := by
  have ha : 0 ≤ bAlpha := by norm_num [bAlpha]
  have h : bDens L ≤ bAlpha := by
    rw [bDens_apply]
    exact mul_le_of_le_one_right ha (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sub_nonneg.mpr hL.1.le)))
  rw [mul_add, ← mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    (sq_nonneg _)) (mul_le_mul_of_nonneg_left (short_bonus hZ hL.2) (bDens_nonneg L))

private theorem first_integrable :
    IntegrableOn (fun L => bAlpha * exp (-L) / bThresh ^ 2) (Set.Ioi bL0) := by
  simpa only [IntegrableOn, neg_one_mul] using
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) bL0).const_mul bAlpha).div_const
      (bThresh ^ 2)

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {r : E → ℝ}

/-- The short-interval contribution is at most `0.2178`, independently of the all-pairs
second moment. -/
theorem bond_short_bill_le (hG : G.IsBond) (eqv : Setoid V) (a b : V) (hr : ∀ e, 0 ≤ r e)
    (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)), bDens L *
      markedPoissonExp r (fun _ ρ _ u =>
        exp (2 * L) * bondOutVol G eqv r a b L ρ u / expOpenRank G eqv r)) ≤ 2178 / 10000 := by
  let S := Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r))
  have sub : S ⊆ Set.Ioi bL0 := Set.Ioc_subset_Ioi_self
  have hi := (integrableOn_bond_ordinary_bill G eqv a b hr bL0).mono_set sub
  have hb := (integrableOn_bDens_Ioi bL0).mul_const (1 / 20000)
  have hl : IntegrableOn (fun L => bDens L * bondLargeBlockTerm G eqv a b r L) S :=
    (integrableOn_bondBlockTerm G eqv a b hr (bKStar ≤ ·)).mono_set sub
  have hs : IntegrableOn (fun L => bDens L * bondSmallBlockTerm G eqv a b r L) S :=
    (integrableOn_bondBlockTerm G eqv a b hr (fun y => 0 < y ∧ y < bKStar)).mono_set sub
  have he := first_integrable.add hb
  refine (setIntegral_mono_on hi (((he.mono_set sub).add hl).add hs) measurableSet_Ioc ?_).trans ?_
  · intro L hL
    have h := mul_le_mul_of_nonneg_left (bond_short_eq5 hG eqv a b hr hZ L hL) (bDens_nonneg L)
    rw [mul_add, mul_add] at h
    exact h.trans (add_le_add_left (add_le_add_left
      (short_error ((exp_pos _).trans_le hZ) hL) _) _)
  · rw [integral_add' ((he.mono_set sub).add hl) hs, integral_add' (he.mono_set sub) hl]
    have h₁ : (∫ L in S, bAlpha * exp (-L) / bThresh ^ 2 + bDens L * (1 / 20000)) ≤
        1 / 20000 + 1 / 20000 := by
      refine (setIntegral_mono_set he (ae_of_all _ fun L => ?_)
        (ae_of_all _ (fun _ h => sub h) : S ≤ᵐ[volume] Set.Ioi bL0)).trans ?_
      · exact add_nonneg (by unfold bAlpha; positivity) (mul_nonneg (bDens_nonneg L) (by norm_num))
      · simp only [Pi.add_apply]
        rw [integral_add first_integrable hb, integral_mul_const, integral_bDens_Ioi,
          sub_self, mul_zero, exp_zero, one_mul]
        exact add_le_add_left density_first_term _
    refine (add_le_add (add_le_add h₁ (bond_large_blocks_bill_le hG eqv a b hr hZ))
      (bond_small_blocks_bill_le hG eqv a b hr hZ)).trans ?_
    ring_nf
    exact le_rfl

/-- Mean normalized outgoing volume under the ordinary exponential age. -/
theorem bond_ordinary_bill_le (hCross : CrossingRateSecondMomentZero.{u, v}) (hG : G.IsBond)
    (eqv : Setoid V) (a b : V) (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    (∫ L in Set.Ioi bL0, bDens L * markedPoissonExp r (fun _ ρ _ mark =>
        exp (2 * L) * bondOutVol G eqv r a b L ρ mark / expOpenRank G eqv r)) ≤ bC0 := by
  rw [bond_ordinary_bill_split G eqv a b hr hZ]
  exact (add_le_add (bond_short_bill_le hG eqv a b hr hZ)
    (bond_long_bill_le hCross hG eqv a b hr hZ)).trans (by norm_num [bC0])

end Percolation.Influence.BondExponent
