/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.IBPIntegrand

/-!
# Integration by parts for the uncensored bill

The weighted charge gap vanishes at both endpoints. Integrate its differential inequality
across the density breakpoints and the finitely many integer thresholds on the age interval.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

/-! ### Integration across finitely many exceptional ages -/

private theorem sub_le_integral_off_finite {a b : ℝ} {f g : ℝ → ℝ} {U : Set ℝ}
    (hU : U.Finite) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hg : IntegrableOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, x ∉ U → ∃ d, HasDerivAt f d x ∧ d ≤ g x) :
    f b - f a ≤ ∫ x in a..b, g x := by
  induction U, hU using Set.Finite.induction_on generalizing a b with
  | empty =>
    have h (x : ℝ) (hx : x ∈ Set.Ioo a b) : HasDerivAt f (deriv f x) x ∧ deriv f x ≤ g x := by
      obtain ⟨d, h, hle⟩ := hd x hx (Set.notMem_empty _)
      rw [h.deriv]
      exact ⟨h, hle⟩
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hf
      (fun x hx => (h x hx).1.hasDerivWithinAt) hg (fun x hx => (h x hx).2)
  | @insert c U _ _ ih =>
    by_cases hc : c ∈ Set.Ioo a b
    · have hl := Set.Icc_subset_Icc (a₁ := a) le_rfl hc.2.le
      have hr := Set.Icc_subset_Icc hc.1.le (b₂ := b) le_rfl
      have h₁ := ih hc.1.le (hf.mono hl) (hg.mono_set hl) fun x hx h =>
        hd x ⟨hx.1, hx.2.trans hc.2⟩ (by simp [hx.2.ne, h])
      have h₂ := ih hc.2.le (hf.mono hr) (hg.mono_set hr) fun x hx h =>
        hd x ⟨hc.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', h])
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.1.le).mpr (hg.mono_set hl))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hc.2.le).mpr (hg.mono_set hr)),
        ← sub_add_sub_cancel (f b) (f c) (f a), add_comm (f b - f c)]
      exact add_le_add h₁ h₂
    · refine ih hab hf hg fun x hx h => hd x hx ?_
      exact fun hmem => (Set.mem_insert_iff.mp hmem).elim (fun he => hc (he ▸ hx)) h

private theorem integral_le_of_primitive {a b : ℝ} {f g F : ℝ → ℝ} {U : Set ℝ}
    (hU : U.Finite) (hab : a ≤ b) (hF : ContinuousOn F (Set.Icc a b)) (ha : F a = 0)
    (hb : F b = 0) (hf : IntegrableOn f (Set.Icc a b)) (hg : IntegrableOn g (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, x ∉ U → ∃ d, HasDerivAt F d x ∧ d ≤ g x - f x) :
    (∫ x in Set.Ioo a b, f x) ≤ ∫ x in Set.Ioo a b, g x := by
  have h := sub_le_integral_off_finite (g := fun x => g x - f x) hU hab hF (hg.sub hf) hd
  rw [ha, hb, sub_zero, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_sub (hg.mono_set Set.Ioo_subset_Icc_self) (hf.mono_set Set.Ioo_subset_Icc_self)] at h
  exact sub_nonneg.mp h

private theorem finite_integer_ages (B : ℝ) :
    {x : ℝ | x ≤ B ∧ ∃ k : ℕ, hThresh ^ 2 * Real.exp (2 * x) = k}.Finite := by
  let S := fun x : ℝ => hThresh ^ 2 * Real.exp (2 * x)
  have hS : StrictMono S := by
    intro x y hxy
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy
      (by norm_num : (0 : ℝ) < 2))) (by norm_num [hThresh])
  have h := (Set.finite_Iic ⌊S B⌋₊).image (fun k : ℕ => (k : ℝ))
  refine (h.preimage hS.injective.injOn).subset ?_
  rintro x ⟨hx, k, hk⟩
  exact ⟨k, Nat.le_floor (hk ▸ hS.monotone hx), hk.symm⟩

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (a b : V) (s : ClockState V E)

private theorem integrableOn_bill_density (hs : ∀ e, 0 ≤ s.rate e) (hM : 0 < s.totalRate)
    {n B : ℝ} (hp : ContinuousOn (ordDensity n) (Set.Icc 12 B)) :
    IntegrableOn (fun L => ordDensity n L * fixedAgeBill G a b s n L false) (Set.Icc 12 B) := by
  refine IntegrableOn.continuousOn_mul hp ?_ isCompact_Icc
  refine Integrable.of_mem_Icc 0 (Real.exp B)
    (measurable_fixedAgeBill G a b s hs hM n false).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  have h := fixedAgeBill_bounds G a b s hs hM n (L := L) (le_trans (by norm_num) hL.1) false
  exact ⟨h.1, h.2.trans (Real.exp_le_exp.mpr hL.2)⟩

/-- Integration by parts bounds the uncensored ordinary bill by the normalized charge gap
and the positive part of the large-component count correction, with the age envelope. -/
theorem uncensoredBill_le_ibp (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) :
    uncensoredBill G a b s n ≤
      ∫ L in Set.Ioo (12 : ℝ) (32 + stepCutoff n),
        hDens L *
          ((5 / 100 : ℝ) / hThresh ^ 2 *
              (chargeG G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) -
                chargeG G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L))) +
            2 / (s.totalRate * Real.exp (-2 * L)) *
              max (largeCountN G a b s (Real.exp (-L)) (hThresh ^ 2 * Real.exp (2 * L)) -
                largeCountN G a b s 0 (hThresh ^ 2 * Real.exp (2 * L)) + 1) 0) := by
  obtain ⟨hH, hlo, hhi, hp, hb, hd, ht⟩ := ordDensity_props_and_tonelli G a b s hs hn hM
  have hm := (stopThreshold_pos n).trans_le hM
  let B := 32 + stepCutoff n
  have hB : 12 ≤ B := by unfold B; linarith only [hH]
  have hU := ((finite_integer_ages B).insert (12 + stepCutoff n)).insert 32
  have hg := (continuousOn_ordinaryChargeGap G a b s hs B).div_const (hThresh ^ 2)
  rw [ht]
  refine integral_le_of_primitive hU hB (hp.mul hg) ?_ ?_
    (integrableOn_bill_density G a b s hs hm hp) (integrableOn_ordinaryIBPBound G a b s hs hm B) ?_
  · rw [Pi.mul_apply, hlo, zero_mul]
  · rw [Pi.mul_apply, hhi, zero_mul]
  · intro L hL h
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or] at h
    have hk : ∀ k : ℕ, hThresh ^ 2 * Real.exp (2 * L) ≠ k :=
      fun k he => h.2.2 ⟨hL.2.le, k, he⟩
    exact exists_weighted_gap_deriv G a b s hs hm hL.1.le hk (hd L hL h.1 h.2.1) (hb L hL)

end Percolation.Influence.HyperedgeClock
