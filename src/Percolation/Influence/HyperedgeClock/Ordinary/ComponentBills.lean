/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.AtomSum
public import Percolation.Influence.HyperedgeClock.Ordinary.SmallSeed
public import Percolation.Influence.HyperedgeClock.Scalar.MellinHigh

/-!
# Large and small components of the ordinary bill

On large components the Mellin comparison pays with a dilated likelihood. On small
components the kernel is constant and the capped scan bounds the positive excess.
The same averaging lemma handles both payments. See `GUIDE.md` §11.6, equations (5)–(6).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock
open Real (exp sqrt)

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (s : ClockState V E) {m : ℕ}

private noncomputable def billPart (P : ∀ n : ℕ, (Fin n → E) → Fin n → Prop) : ℝ := by
  classical
  exact 1 / s.totalRate * markedPoissonExp s.rate (fun n π _ _ =>
    ∑ k, if P n π k then atomMellinBill G s π k else 0)

open scoped Classical in
private theorem part_summable (hs : ∀ e, 0 ≤ s.rate e)
    (P : ∀ n : ℕ, (Fin n → E) → Fin n → Prop) :
    Summable (poissonTerm s.rate (fun n π _ _ =>
      ∑ k, if P n π k then atomMellinBill G s π k else 0)) := by
  have hc : 0 ≤ exp (3 / 100) * (1100 * exp s.totalRate) := by positivity
  refine summable_poissonTerm_atomSum hs hc fun _ π k => ?_
  split_ifs
  · exact atomMellinBill_bounds G s hs π k
  · exact ⟨le_rfl, hc⟩

private theorem split_bill (hs : ∀ e, 0 ≤ s.rate e)
    (P : ∀ n : ℕ, (Fin n → E) → Fin n → Prop) :
    1 / s.totalRate * markedPoissonExp s.rate (fun n π _ _ =>
      ∑ k : Fin n, atomMellinBill G s π k) =
      billPart G s P + billPart G s (fun n π k => ¬P n π k) := by
  classical
  unfold billPart
  rw [← mul_add, ← markedPoissonExp_add_of_summable (part_summable G s hs P)
    (part_summable G s hs (fun n π k => ¬P n π k))]
  congr 2
  funext n π _ _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by by_cases h : P n π k <;> simp [h]

private theorem billPart_le (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate)
    (P : ∀ n : ℕ, (Fin n → E) → Fin n → Prop)
    (f : ℝ → ∀ n : ℕ, (Fin n → E) → Fin n → ℝ)
    (hf : ∀ n π k, Measurable fun L => f L n π k)
    (hb : ∀ L : ℝ, 12 < L → ∀ n π k, 0 ≤ f L n π k ∧ f L n π k ≤ exp s.totalRate)
    {c : ℝ} (hc : 0 ≤ c)
    (hpay : ∀ n π k, P n π k → atomMellinBill G s π k ≤
      c * ∫ L in Set.Ioi 12, hDens L * f L n π k)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioi 12))
    (hcost : ∀ L : ℝ, 12 < L → 1 / s.totalRate * (hDens L *
      markedPoissonExp s.rate (fun n π _ _ => ∑ k, f L n π k)) ≤ g L) :
    billPart G s P ≤ c * ∫ L in Set.Ioi 12, g L := by
  classical
  have hi n π k := (hDens_mul_bounds (hf n π k) (fun L hL => hb L hL n π k)).2
  obtain ⟨hint, he⟩ := integral_hDens_atomSum hs (Real.exp_pos _).le hf hb
  have h := setIntegral_mono_on (hint.const_mul (1 / s.totalRate)) hg measurableSet_Ioi hcost
  rw [integral_const_mul, he] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
  rw [mul_left_comm, ← markedPoissonExp_const_mul]
  unfold billPart
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum]
  refine markedPoissonExp_le_of_summable hs (fun _ π => sum_nonneg fun k _ => ?_)
    (fun n π => sum_le_sum fun k _ => ?_) (summable_poissonTerm_atomSum hs
      (mul_nonneg hc (mul_nonneg (Real.exp_pos (3 / 100)).le (Real.exp_pos s.totalRate).le))
      (fun n π k => ⟨mul_nonneg hc (hi n π k).1, mul_le_mul_of_nonneg_left (hi n π k).2 hc⟩))
  · split_ifs
    · exact (atomMellinBill_bounds G s hs π k).1
    · exact le_rfl
  · split_ifs with hk
    · exact hpay n π k hk
    · exact mul_nonneg hc (hi n π k).1

/-! ### Large components -/

private noncomputable def dilatedPay (L : ℝ) (π : Fin m → E) (k : Fin m) : ℝ :=
  if (G.members (π k)).Nonempty then
    edgeCompLikelihood G s.eqv s.rate π k (200 * exp (-L)) else 0

private theorem dilated_le_one {L : ℝ} (hL : 12 < L) : 200 * exp (-L) ≤ 1 := by
  linarith only [exp_neg_age_le hL.le]

private theorem large_atom_le (π : Fin m → E) (k : Fin m) (hk : isLargeAtom G s π k) :
    atomMellinBill G s π k ≤ hC0 * (200 : ℝ) ^ hAlpha *
      ∫ L in Set.Ioi 12, hDens L * dilatedPay G s L π k := by
  simp only [atomMellinBill, dilatedPay, hk.1, ite_true]
  exact hyperedge_mellin_le (one_le_edgeCompMass G s.eqv π k hk.1)
    (edgeCompRate G s.eqv s.rate π k) hk.2

private theorem large_cost (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate)
    {L : ℝ} (hL : 12 < L) :
    1 / s.totalRate * (hDens L * markedPoissonExp s.rate (fun n π _ _ =>
      ∑ k : Fin n, dilatedPay G s L π k)) ≤ hDens L := by
  have ht : 0 ≤ 200 * exp (-L) := by positivity
  have h := (markedPoissonExp_sum_edgeCompLikelihood_le G s.eqv hs ht
    (dilated_le_one hL)).trans (mul_le_of_le_one_left hm.le (sub_le_self _ ht))
  rw [mul_left_comm]
  refine mul_le_of_le_one_right (hDens_pos L).le ?_
  rw [one_div, inv_mul_le_iff₀ hm, mul_one]
  exact h

private theorem large_constant : hC0 * (200 : ℝ) ^ hAlpha * exp (3 / 100) ≤ 3155 / 10000 := by
  have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  rw [← Real.exp_natCast_mul, mul_one, Nat.cast_ofNat] at h
  have hl : Real.log 200 ≤ 6 := (Real.log_le_iff_le_exp (by norm_num)).mpr
    (le_trans (by norm_num) h)
  have hx : Real.log 200 * hAlpha + 3 / 100 ≤ 39 / 1000 := by
    unfold hAlpha
    linarith only [hl]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 200), mul_assoc, ← Real.exp_add]
  have he := (Real.exp_le_exp.mpr hx).trans
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  exact (mul_le_mul_of_nonneg_left he (by norm_num [hC0] : 0 ≤ hC0)).trans (by norm_num [hC0])

private theorem large_bill_le (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate) :
    billPart G s (fun _ π k => isLargeAtom G s π k) ≤ 3155 / 10000 := by
  refine (billPart_le G s hs hm _ (fun L _ π k => dilatedPay G s L π k) ?_ ?_
    (by unfold hC0; positivity) (fun _ π k => large_atom_le G s π k)
    integrableOn_hDens (fun _ hL => large_cost G s hs hm hL)).trans ?_
  · intro n π k
    unfold dilatedPay edgeCompLikelihood
    split_ifs <;> fun_prop
  · intro L hL n π k
    unfold dilatedPay
    split_ifs
    · exact edgeCompLikelihood_bounds G s hs (by positivity) (dilated_le_one hL) π k
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · rw [integral_hDens]
    exact large_constant

/-! ### Small components -/

private noncomputable def smallPay (L : ℝ) (π : Fin m → E) (k : Fin m) : ℝ := by
  classical
  exact if (G.members (π k)).Nonempty ∧ ¬isLargeAtom G s π k then
    max (edgeCompLikelihood G s.eqv s.rate π k (exp (-L)) - 1) 0 else 0

private theorem small_atom_le (π : Fin m → E) (k : Fin m) (hk : ¬isLargeAtom G s π k) :
    atomMellinBill G s π k ≤ chargeCoeff * ∫ L in Set.Ioi 12, hDens L * smallPay G s L π k := by
  classical
  rw [atomMellinBill_eq_integral, ← integral_const_mul]
  refine le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun L hL => ?_)
  by_cases he : (G.members (π k)).Nonempty
  · have hx : exp (-L) * sqrt (edgeCompMass G s.eqv π k) < hThresh := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (Set.mem_Ioi.mp hL).le)) (Real.sqrt_nonneg _)) ?_
      exact lt_of_lt_of_le (lt_of_not_ge (fun hy => hk ⟨he, hy⟩)) (by norm_num [hThresh])
    simp only [ordinaryAtomLoss, smallPay, he, hk, not_false_eq_true, and_self, ite_true,
      hKernel_apply, max_eq_left hx.le, ite_eq_right hx.not_ge, add_zero, chargeCoeff]
    rw [mul_left_comm]
  · simp only [ordinaryAtomLoss, smallPay, he, false_and, ite_false, mul_zero]

private theorem small_cost (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate)
    {L : ℝ} (hL : 12 < L) :
    1 / s.totalRate * (hDens L * markedPoissonExp s.rate (fun n π _ _ =>
      ∑ k : Fin n, smallPay G s L π k)) ≤
      (155 / 100000 * (102 / 100) * 5000) * exp (-L) := by
  have hu : sqrt 23840033 ≤ 5000 := by
    rw [Real.sqrt_le_iff]; norm_num
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (small_comp_pos_part_le G s hs hm hL)
    (hDens_pos L).le).trans ?_
  refine (mul_le_mul (hDens_le hL.le) (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ 102 / 100 * exp (-L))) (by positivity) (by norm_num)).trans_eq ?_
  ring

private theorem small_bill_le (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate) :
    billPart G s (fun _ π k => ¬isLargeAtom G s π k) ≤ 13 / 10000 := by
  have hi := (integrableOn_exp_neg_Ioi 12).const_mul (155 / 100000 * (102 / 100) * 5000)
  refine (billPart_le G s hs hm _ (fun L _ π k => smallPay G s L π k) ?_ ?_
    chargeCoeff_bounds.1.le (fun _ π k => small_atom_le G s π k)
    hi (fun _ hL => small_cost G s hs hm hL)).trans ?_
  · intro n π k
    unfold smallPay edgeCompLikelihood
    split_ifs <;> fun_prop
  · intro L hL n π k
    have ht := (exp_neg_age_le hL.le).trans (by norm_num : (1 : ℝ) / 160000 ≤ 1)
    have hu := (edgeCompLikelihood_bounds G s hs (Real.exp_pos _).le ht π k).2
    unfold smallPay
    split_ifs
    · exact ⟨le_max_right _ _, max_le ((sub_le_self _ zero_le_one).trans hu) (Real.exp_pos _).le⟩
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  · rw [integral_const_mul, integral_exp_neg_Ioi]
    refine (mul_le_mul chargeCoeff_bounds.2 (mul_le_mul_of_nonneg_left
      (exp_neg_age_le (le_refl 12)) (by norm_num)) (by positivity) (by norm_num)).trans ?_
    norm_num

/-- The integrated positive excess costs at most `0.3155` for large components
and `0.0013` for small ones, normalized by the total intensity. -/
theorem atomMellinBill_sum_le (hs : ∀ e, 0 ≤ s.rate e) (hm : 0 < s.totalRate) :
    1 / s.totalRate * markedPoissonExp s.rate (fun n π _ _ =>
      ∑ k : Fin n, atomMellinBill G s π k) ≤ 3155 / 10000 + 13 / 10000 := by
  rw [split_bill G s hs (fun _ π k => isLargeAtom G s π k)]
  exact add_le_add (large_bill_le G s hs hm) (small_bill_le G s hs hm)

end Percolation.Influence.HyperedgeClock
