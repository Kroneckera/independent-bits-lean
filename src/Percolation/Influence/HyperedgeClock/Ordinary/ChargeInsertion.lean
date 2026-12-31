/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ChargeTelescope
public import Percolation.Influence.HyperedgeClock.Ordinary.ChargeGain

/-!
# The insertion bound for qualified hyperedges at a fixed threshold

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

open Filter Topology
open Real (sqrt)

private theorem deriv_le_of_thinning {F : ℝ → ℝ} {d C : ℝ} (hd : HasDerivAt F d 1)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → F 1 - F (1 - t) ≤ t * C) : d ≤ C := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1 ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (3 : ℝ) / 4 < 1)] with x hx
  have hpos := sub_pos.mpr hx.2
  have hh := h (1 - x) hpos (by linarith only [hx.1])
  rw [sub_sub_cancel] at hh
  rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hx.2)]
  linarith only [hh]

variable (G : Network V E) (eqv : Setoid V) (a b : V) {r : E → ℝ} {s : ℝ}

open scoped Classical in
private noncomputable def terminalTest (ω : E → Bool) : ℝ :=
  if (eqv ⊔ G.conn ω) a b then 1 else 0

omit [Fintype E] [DecidableEq E] in
private theorem terminalTest_mem (ω : E → Bool) :
    terminalTest G eqv a b ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold terminalTest
  split_ifs <;> simp

private theorem mean_charge_sub_bonus (hr : ∀ e, 0 ≤ r e) (hs : 0 ≤ s) :
    markedPoissonExp r (fun _ π _ _ => totalCharge G eqv a b s π) -
      s * bernExp (rateBias r) (terminalTest G eqv a b) =
        markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, atomCharge G eqv a b s π j) := by
  have hq := summable_poissonTerm_atomSum hr zero_le_one
    (f := fun _ π j => atomCharge G eqv a b s π j) (fun _ π j =>
      ⟨atomCharge_nonneg G eqv a b _ π j, atomCharge_le_one G eqv a b hs π j⟩)
  have hb := split_summable_poissonTerm hr (G := fun _ π => s * terminalTest G eqv a b (occupied π))
    (C := s) (fun _ π => ⟨mul_nonneg hs (terminalTest_mem G eqv a b _).1,
      mul_le_of_le_one_right hs (terminalTest_mem G eqv a b _).2⟩)
  rw [sub_eq_iff_eq_add, ← markedPoissonExp_occupied, ← markedPoissonExp_const_mul,
    ← markedPoissonExp_add_of_summable hq hb]
  simp only [totalCharge, terminalTest, mul_ite, mul_one, mul_zero]

private theorem charge_deriv_le (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s) {d : ℝ}
    (hd : HasDerivAt (fun p => markedPoissonExp (fun e => p * r e)
      (fun _ π _ _ => totalCharge G eqv a b s π)) d 1) :
    d ≤ (∑ e, r e) * (1 + 4 * (1 + sqrt s)) + s * (sqrt (∑ e, r e) / 2) := by
  let F := terminalTest G eqv a b
  have hs0 := zero_le_one.trans hs
  have hb := rateDeriv_le_half_sqrt_totalRate hr (G := F)
    (fun ω => (terminalTest_mem G eqv a b ω).1) (fun ω => (terminalTest_mem G eqv a b ω).2)
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hb hs0))
  rw [← sub_le_iff_le_add]
  refine deriv_le_of_thinning (hd.sub ((hasDerivAt_bernExp_smul_rateBias r F).const_mul s)) ?_
  intro t ht0 ht
  have hq (e : E) := mul_nonneg (show 0 ≤ 1 - t by linarith only [ht]) (hr e)
  simp only [Pi.sub_apply, one_mul, F, mean_charge_sub_bonus G eqv a b hr hs0,
    mean_charge_sub_bonus G eqv a b hq hs0]
  exact atomCharge_thinning_le G eqv a b hr hs ht0 ht

private theorem charge_range (hs : 0 ≤ s) {m : ℕ} (π : Fin m → E) :
    0 ≤ totalCharge G eqv a b s π ∧ totalCharge G eqv a b s π ≤ m + s := by
  unfold totalCharge
  have hb : ∑ j, atomCharge G eqv a b s π j ≤ (m : ℝ) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := univ) (fun j _ => atomCharge_le_one G eqv a b hs π j)
  exact ⟨add_nonneg (sum_nonneg fun j _ => atomCharge_nonneg G eqv a b _ π j)
    (by split_ifs <;> first | exact hs | exact le_rfl),
    add_le_add hb (by split_ifs <;> first | exact hs | exact le_rfl)⟩

private theorem insertion_le (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s) :
    (∑ e, r e * markedPoissonExp r (fun _ π _ _ => totalCharge G eqv a b s (Fin.cons e π) -
      totalCharge G eqv a b s π)) ≤
      (∑ e, r e) * (1 + 4 * (1 + sqrt s)) + s * (sqrt (∑ e, r e) / 2) := by
  have hs0 := zero_le_one.trans hs
  have hd := hasDerivAt_markedPoissonExp_scale hr (fun _ π => totalCharge G eqv a b s π)
    zero_le_one hs0 (fun _ π => by
      obtain ⟨hn, hb⟩ := charge_range G eqv a b hs0 π
      rwa [abs_of_nonneg hn, one_mul]) 1
  simp only [one_mul] at hd
  exact charge_deriv_le G eqv a b hr hs hd

open scoped Classical in
/-- Total qualified rate is paid for by the intensity derivative of total charge. The
estimate is unnormalised, so it also holds at zero total rate. -/
theorem qualified_rate_mul_le (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s) :
    s * markedPoissonExp r (fun _ π _ _ =>
      ∑ e, if isQualOcc G eqv a b s π e then r e else 0) ≤
      (∑ e, r e) * (1 + 4 * (1 + sqrt s)) + s * (sqrt (∑ e, r e) / 2) := by
  let D := fun e m (π : Fin m → E) =>
    totalCharge G eqv a b s (Fin.cons e π) - totalCharge G eqv a b s π
  have hs0 := zero_le_one.trans hs
  have hm (e : E) (m : ℕ) (π : Fin m → E) : 0 ≤ D e m π ∧ D e m π ≤ (1 + s) * (m + 1 : ℝ) := by
    refine ⟨sub_nonneg.mpr (totalCharge_insert_gain G eqv a b hs0 π e).1, ?_⟩
    refine (sub_le_self _ (charge_range G eqv a b hs0 π).1).trans
      ((charge_range G eqv a b hs0 (Fin.cons e π)).2.trans ?_)
    push_cast
    linarith only [mul_nonneg hs0 (Nat.cast_nonneg (α := ℝ) m)]
  refine le_trans ?_ (insertion_le G eqv a b hr hs)
  rw [← markedPoissonExp_sum_of_summable univ r (f := D)
    (fun e _ => summable_poissonTerm_linear hr (hm e)), ← markedPoissonExp_const_mul]
  refine markedPoissonExp_le_of_summable hr ?_ ?_ ?_
  · exact fun _ π => mul_nonneg hs0 (sum_nonneg fun e _ => by split_ifs <;>
      first | exact hr e | exact le_rfl)
  · intro m π
    rw [mul_sum]
    refine sum_le_sum fun e _ => ?_
    split_ifs with h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr
        ((totalCharge_insert_gain G eqv a b hs0 π e).2 h)) (hr e)
    · rw [mul_zero]; exact mul_nonneg (hr e) (hm e m π).1
  · refine summable_poissonTerm_linear hr (C := (∑ e, r e) * (1 + s)) fun m π =>
      ⟨sum_nonneg fun e _ => mul_nonneg (hr e) (hm e m π).1, ?_⟩
    rw [mul_assoc, sum_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hm e m π).2 (hr e)

end Percolation.Influence.HyperedgeClock
