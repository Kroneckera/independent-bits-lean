/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.MellinScan

/-!
# Payment attributed to one initial class

Charge the short-age excess and the ordinary small-block credit against a single enlarged
likelihood. Only a large nonterminal component can use any tail allowance. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory
open Real (exp exp_pos)

namespace Percolation.Influence.BondExponent.RankBill

/-- The share of the rank assigned to each initial class of the component. -/
noncomputable def share (y : ℕ) : ℝ := (y : ℝ) / (y + 1 : ℝ)

/-- Formula for the rank share. -/
theorem share_eq (y : ℕ) : share y = (y : ℝ) / (y + 1 : ℝ) := rfl

/-- A class receives between zero and one rank unit. -/
theorem share_mem (y : ℕ) : share y ∈ Set.Icc 0 1 := by
  rw [share_eq]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)⟩

/-- Signed balance at age `L`: only the excess is cut short. -/
noncomputable def balance (d L x y z : ℝ) : ℝ :=
  (if L ≤ d then x else 0) + bC * y + -(bC * (120 : ℝ) ^ bAlpha) * z

/-- The three terms of the balance. -/
theorem balance_eq (d L x y z : ℝ) : balance d L x y z =
    (if L ≤ d then x else 0) + bC * y + -(bC * (120 : ℝ) ^ bAlpha) * z := rfl

/-- A separate uniform bound for each of the three terms bounds their balance. -/
theorem AgeBound.balance {E : Type*} {X Y Z : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ}
    {A B C : ℝ} (hx : AgeBound X A) (hy : AgeBound Y B) (hz : AgeBound Z C) (d : ℝ) :
    AgeBound (fun L n π s => balance d L (X L n π s) (Y L n π s) (Z L n π s))
      (A + |bC| * B + |-(bC * (120 : ℝ) ^ bAlpha)| * C) :=
  ((hx.cut d).add (hy.const_mul _)).add (hz.const_mul _)

/-- Integrating the balance truncates just its first integral to the short ages. -/
theorem integral_balance (d : ℝ) {x y z : ℝ → ℝ}
    (hx : IntegrableOn (fun L => bDens L * x L) (Set.Ioi bL0))
    (hy : IntegrableOn (fun L => bDens L * y L) (Set.Ioi bL0))
    (hz : IntegrableOn (fun L => bDens L * z L) (Set.Ioi bL0)) :
    (∫ L in Set.Ioi bL0, bDens L * balance d L (x L) (y L) (z L)) =
      (∫ L in Set.Ioc bL0 d, bDens L * x L) + bC * (∫ L in Set.Ioi bL0, bDens L * y L) -
        bC * (120 : ℝ) ^ bAlpha * ∫ L in Set.Ioi bL0, bDens L * z L := by
  have he (L : ℝ) : bDens L * balance d L (x L) (y L) (z L) =
      (Set.Iic d).indicator (fun l => bDens l * x l) L + bC * (bDens L * y L) -
        bC * (120 : ℝ) ^ bAlpha * (bDens L * z L) := by
    rw [balance_eq, Set.indicator_apply, mul_add, mul_add, mul_ite, mul_zero,
      mul_left_comm (bDens L) bC, mul_left_comm (bDens L) (-(bC * _)), neg_mul, sub_eq_add_neg]
    simp only [Set.mem_Iic]
  simp_rw [he]
  have hi := hx.integrable.indicator (measurableSet_Iic (a := d))
  have hxy := hi.add (hy.const_mul bC)
  simp only [Pi.add_def] at hxy
  rw [integral_sub hxy (hz.const_mul _), integral_add hi (hy.const_mul _),
    setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, integral_const_mul,
    integral_const_mul]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (a b : V) (r : E → ℝ) (v : V)

open Classical in
/-- Rank-weighted excess for a nonterminal component in a chosen rank range. -/
noncomputable def charge (P : ℕ → Prop) (L : ℝ) (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : ℝ :=
  let y := bondCompRank G eqv π v
  if bondCompNonterm G eqv a b π v ∧ P y then
    share y * (bKernel (exp (-L) * √y) * (bondScanLikelihood G eqv r π s v (exp (-L)) - 1))
  else 0

open Classical in
/-- Ordinary likelihood reserved for small nonterminal components. -/
noncomputable def credit (L : ℝ) (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : ℝ :=
  let y := bondCompRank G eqv π v
  if bondCompNonterm G eqv a b π v ∧ 0 < y ∧ y < bKStar then
    share y * bondScanLikelihood G eqv r π s v (exp (-L))
  else 0

/-- The enlarged likelihood is paid on every component, including terminal ones. -/
noncomputable def payment (L : ℝ) (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : ℝ :=
  share (bondCompRank G eqv π v) * bondScanLikelihood G eqv r π s v (120 * exp (-L))

open Classical in
/-- The excess is zero outside the selected nonterminal components. -/
theorem charge_apply (P : ℕ → Prop) (L : ℝ) {n : ℕ} (π : Fin n → E) (s : Fin n → ℝ) :
    charge G eqv a b r v P L n π s =
      if bondCompNonterm G eqv a b π v ∧ P (bondCompRank G eqv π v) then
        share (bondCompRank G eqv π v) * (bKernel (exp (-L) * √(bondCompRank G eqv π v)) *
          (bondScanLikelihood G eqv r π s v (exp (-L)) - 1)) else 0 := rfl

open Classical in
/-- Only positive ranks strictly below the cutoff earn credit. -/
theorem credit_apply (L : ℝ) {n : ℕ} (π : Fin n → E) (s : Fin n → ℝ) :
    credit G eqv a b r v L n π s =
      if bondCompNonterm G eqv a b π v ∧ 0 < bondCompRank G eqv π v ∧
        bondCompRank G eqv π v < bKStar then
        share (bondCompRank G eqv π v) * bondScanLikelihood G eqv r π s v (exp (-L)) else 0 := rfl

/-- The class share multiplies the likelihood with thinning parameter enlarged by `120`. -/
theorem payment_apply (L : ℝ) {n : ℕ} (π : Fin n → E) (s : Fin n → ℝ) :
    payment G eqv r v L n π s = share (bondCompRank G eqv π v) *
      bondScanLikelihood G eqv r π s v (120 * exp (-L)) := rfl

variable {r}

omit [Fintype E] [DecidableEq E] in
private theorem weighted_bound {F : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C : ℝ}
    (h : AgeBound F C) (w : ∀ n : ℕ, (Fin n → E) → ℝ) (hw : ∀ n π, w n π ∈ Set.Icc 0 1) :
    AgeBound (fun L n π s => w n π * F L n π s) C := by
  refine ⟨h.nonneg, fun n π => measurable_const.mul (h.meas n π), fun L hL n π s => ?_⟩
  rw [abs_mul, abs_of_nonneg (hw n π).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw n π).2).trans (h.bound L hL n π s)

omit [Fintype E] in
private theorem selected_bound {F : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C : ℝ}
    (h : AgeBound F C) (P : ∀ n : ℕ, (Fin n → E) → Prop) [∀ n, DecidablePred (P n)] :
    AgeBound (fun L n π s => if P n π then share (bondCompRank G eqv π v) * F L n π s else 0)
      C := by
  have hw := weighted_bound h (fun n π => if P n π then share (bondCompRank G eqv π v) else 0)
    (fun n π => by
      split
      · exact share_mem _
      · exact ⟨le_rfl, zero_le_one⟩)
  simpa only [ite_mul, zero_mul] using hw

open Classical in
/-- A uniform bound for any choice of ranks. -/
theorem charge_bound (hr : ∀ e, 0 ≤ r e) (P : ℕ → Prop) :
    AgeBound (charge G eqv a b r v P) (70 * (exp (∑ e, r e) + 1)) :=
  selected_bound G eqv v (excess_bound G eqv v hr)
    (fun _ π => bondCompNonterm G eqv a b π v ∧ P (bondCompRank G eqv π v))

open Classical in
/-- A uniform bound on the reserved likelihood. -/
theorem credit_bound (hr : ∀ e, 0 ≤ r e) :
    AgeBound (credit G eqv a b r v) (exp (∑ e, r e)) := by
  have h := likelihood_bound G eqv v hr (d := 1) (by norm_num [Set.mem_Icc])
  simp only [one_mul] at h
  exact selected_bound G eqv v h (fun _ π => bondCompNonterm G eqv a b π v ∧
    0 < bondCompRank G eqv π v ∧ bondCompRank G eqv π v < bKStar)

/-- A uniform bound on the enlarged likelihood payment. -/
theorem payment_bound (hr : ∀ e, 0 ≤ r e) :
    AgeBound (payment G eqv r v) (exp (∑ e, r e)) :=
  weighted_bound (likelihood_bound G eqv v hr (d := 120) (by norm_num [Set.mem_Icc]))
    (fun _ π => share (bondCompRank G eqv π v)) (fun _ _ => share_mem _)

private theorem weighted_integral (w : ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    (∫ L in S, bDens L * (w * f L)) = w * ∫ L in S, bDens L * f L := by
  simp_rw [mul_left_comm (bDens _) w, integral_const_mul]

private theorem weighted_balance {w x y z : ℝ} (hw : 0 ≤ w)
    (h : x + bC * y ≤ bC * (120 : ℝ) ^ bAlpha * z + 1 / 10000) :
    w * x + bC * (w * y) - bC * (120 : ℝ) ^ bAlpha * (w * z) ≤ 1 / 10000 * w := by
  rw [mul_left_comm bC w, mul_left_comm (bC * _) w, ← mul_add, ← mul_sub, mul_comm _ w]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) hw

/-- On a fixed placement and fixed marks the only possible deficit is the class share of
one tail allowance. Large-block charges and small-block credits have disjoint supports. -/
theorem integral_class_balance_le (hr : ∀ e, 0 ≤ r e) {Z : ℝ} (hZ : bZStar ≤ Z)
    {n : ℕ} (π : Fin n → E) (s : Fin n → ℝ) :
    (∫ L in Set.Ioi bL0, bDens L * balance (bondLongCutoff Z) L
      (charge G eqv a b r v (bKStar ≤ ·) L n π s) (credit G eqv a b r v L n π s)
      (payment G eqv r v L n π s)) ≤ 1 / 10000 * share (bondCompRank G eqv π v) := by
  classical
  rw [integral_balance _ ((charge_bound G eqv a b v hr _).integrable π s)
    ((credit_bound G eqv a b v hr).integrable π s) ((payment_bound G eqv v hr).integrable π s)]
  simp only [charge_apply, credit_apply, payment_apply]
  rw [weighted_integral]
  by_cases hl : bondCompNonterm G eqv a b π v ∧ bKStar ≤ bondCompRank G eqv π v
  · have hs : ¬(bondCompNonterm G eqv a b π v ∧ 0 < bondCompRank G eqv π v ∧
        bondCompRank G eqv π v < bKStar) := fun h => h.2.2.not_ge hl.2
    simp only [ite_eq_left hl, ite_eq_right hs, mul_zero, integral_zero, add_zero,
      weighted_integral]
    have hm := scan_excess_le G eqv π s v hr hZ hl.2
    simpa only [mul_zero, add_zero] using weighted_balance (y := 0)
      (share_mem (bondCompRank G eqv π v)).1 (by rw [mul_zero, add_zero]; exact hm :
        _ + bC * 0 ≤ _)
  simp only [ite_eq_right hl, mul_zero, integral_zero, zero_add]
  have hc : 0 ≤ bC := by unfold bC; positivity
  split_ifs with hs
  · rw [weighted_integral]
    have h := mul_le_mul_of_nonneg_left (scan_credit_le G eqv π s v hr) hc
    rw [← mul_assoc] at h
    have he := weighted_balance (x := 0) (share_mem (bondCompRank G eqv π v)).1
      ((zero_add _).le.trans (h.trans (le_add_of_nonneg_right (by norm_num))))
    simpa only [mul_zero, zero_add] using he
  · simp only [mul_zero, integral_zero, zero_sub]
    have hp := scan_payment_nonneg G eqv π s v hr
    have hw := (share_mem (bondCompRank G eqv π v)).1
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)

end Percolation.Influence.BondExponent.RankBill
