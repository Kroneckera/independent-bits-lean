/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Score
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Percolation.Influence.BondExponent.OpenRank.Basic
public import Percolation.Tools.Probability.MarkedPoisson.Marked

/-!
# Scoring only possible mergers

Read the bonds in a fixed order. Skip a bond if its ends are already joined, and otherwise
use its Bernoulli score for a common rescaling of the rates. These terms are orthogonal.
Their total second moment, and also the mean rate of bonds still joining distinct classes
at the end, are bounded by the expected number of actual mergers. See `GUIDE.md` §11.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype E]

/-! ### Counting mergers -/

private noncomputable def earlier (k : ℕ) (ω : E → Bool) (e : E) : Bool :=
  if (Fintype.equivFin E e).val < k then ω e else false

private theorem earlier_le (k : ℕ) (ω : E → Bool) : earlier k ω ≤ ω := by
  intro i
  unfold earlier
  split <;> simp

private theorem earlier_succ [DecidableEq E] (ω : E → Bool) (e : E) :
    earlier ((Fintype.equivFin E e).val + 1) ω =
      Function.update (earlier (Fintype.equivFin E e).val ω) e (ω e) := by
  funext i
  by_cases h : i = e
  · subst i
    simp [earlier]
  · have hne : (Fintype.equivFin E i).val ≠ (Fintype.equivFin E e).val :=
      fun he => h ((Fintype.equivFin E).injective (Fin.ext he))
    rw [Function.update_of_ne h]
    simp only [earlier, Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]

open Classical in
private noncomputable def mergeFlag (G : Network V E) (π : Setoid V) (e : E)
    (ω : E → Bool) : ℝ :=
  if Setoid.block (G.members e : Set V) ≤ π ⊔ G.conn (earlier (Fintype.equivFin E e).val ω)
  then 0 else 1

variable {G : Network V E} (π : Setoid V)

private theorem mergeFlag_update [DecidableEq E] {e f : E}
    (h : Fintype.equivFin E e ≤ Fintype.equivFin E f)
    (ω : E → Bool) (b : Bool) : mergeFlag G π e (Function.update ω f b) = mergeFlag G π e ω := by
  have he : earlier (Fintype.equivFin E e).val (Function.update ω f b) =
      earlier (Fintype.equivFin E e).val ω := by
    funext i
    by_cases hi : i = f
    · subst i
      simp only [earlier, not_lt.mpr (show (Fintype.equivFin E e).val ≤ _ from h), ↓reduceIte]
    · simp only [earlier, Function.update_of_ne hi]
  rw [mergeFlag, he, mergeFlag]

private theorem merge_step [Finite V] (hG : G.IsBond) (ω : E → Bool) (e : E) :
    (openRank G π (earlier ((Fintype.equivFin E e).val + 1) ω) : ℝ) -
        openRank G π (earlier (Fintype.equivFin E e).val ω) = bitInd (ω e) * mergeFlag G π e ω := by
  classical
  rw [earlier_succ]
  cases ω e with
  | false =>
    have h : earlier (Fintype.equivFin E e).val ω e = false := by simp [earlier]
    rw [Function.update_eq_self_iff.2 h.symm, sub_self, bitInd_false, zero_mul]
  | true => rw [openRank_update_sub hG, bitInd_true, one_mul]; rfl

private theorem openRank_eq_sum [Finite V] (hG : G.IsBond) (ω : E → Bool) :
    (openRank G π ω : ℝ) = ∑ e, bitInd (ω e) * mergeFlag G π e ω := by
  let R (k : ℕ) : ℝ := openRank G π (earlier k ω)
  have h0 : earlier 0 ω = (fun _ => false) := by funext i; simp [earlier]
  have hn : earlier (Fintype.card E) ω = ω := by
    funext i
    exact ite_eq_left (Fintype.equivFin E i).isLt
  calc (openRank G π ω : ℝ)
      = R (Fintype.card E) - R 0 := by
        simp only [R, hn, h0, openRank_false, Nat.cast_zero, sub_zero]
    _ = ∑ j : Fin (Fintype.card E), (R (j.val + 1) - R j.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => R (i + 1) - R i), sum_range_sub]
    _ = _ := (Fintype.sum_equiv (Fintype.equivFin E) _ _ fun e => (merge_step π hG ω e).symm).symm

/-- Each actual merger costs one open bond. -/
theorem openRank_le_sum_bitInd [Finite V] (hG : G.IsBond) (ω : E → Bool) :
    (openRank G π ω : ℝ) ≤ ∑ e, bitInd (ω e) := by
  rw [openRank_eq_sum π hG]
  refine sum_le_sum fun e _ => mul_le_of_le_one_right (bitInd_nonneg _) ?_
  unfold mergeFlag
  split <;> simp

variable [DecidableEq E]

private theorem bernExp_mul_mergeFlag (G : Network V E) (p : E → ℝ) (e : E) (f : Bool → ℝ) :
    bernExp p (fun ω => f (ω e) * mergeFlag G π e ω) =
      (p e * f true + (1 - p e) * f false) * bernExp p (mergeFlag G π e) := by
  rw [bernExp_split _ _ e]
  simp only [Function.update_self, mergeFlag_update π le_rfl, bernExp_const_mul, add_mul, mul_assoc]

private theorem expOpenRank_eq_sum [Finite V] (hG : G.IsBond) (r : E → ℝ) :
    expOpenRank G π r = ∑ e, rateBias r e * bernExp (rateBias r) (mergeFlag G π e) := by
  simp only [expOpenRank_def, openRank_eq_sum π hG, bernExp_finset_sum,
    bernExp_mul_mergeFlag, bitInd_true, bitInd_false, mul_zero, mul_one, add_zero]

omit [DecidableEq E] in
private theorem mergeFlag_nonneg (G : Network V E) (e : E) (ω : E → Bool) :
    0 ≤ mergeFlag G π e ω := by
  unfold mergeFlag
  split <;> simp

omit [DecidableEq E] in
private theorem block_le_of_mergeFlag_ne_one {e : E} {ω : E → Bool}
    (h : mergeFlag G π e ω ≠ 1) : Setoid.block (G.members e : Set V) ≤ π ⊔ G.conn ω := by
  unfold mergeFlag at h
  split at h
  · exact le_trans ‹_› (sup_le_sup_left (G.conn_mono (earlier_le _ _)) _)
  · exact (h rfl).elim

open Classical in
/-- Charge a surviving bond to its chance of making a merger when read: its survival requires
both eligibility at that time and a closed answer. -/
theorem bernExp_unlinkedRate_le_expOpenRank [Finite V] (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) :
    bernExp (rateBias r) (fun ω => ∑ e,
      if Setoid.block (G.members e : Set V) ≤ π ⊔ G.conn ω then 0 else r e) ≤
      expOpenRank G π r := by
  have hp := isBias_rateBias hr
  rw [expOpenRank_eq_sum π hG, bernExp_finset_sum]
  refine sum_le_sum fun e _ => ?_
  let f := fun b : Bool => if b then 0 else r e
  refine le_trans (b := bernExp (rateBias r) (fun ω => f (ω e) * mergeFlag G π e ω)) ?_ ?_
  · refine bernExp_mono hp fun ω => ?_
    split_ifs with h
    · refine mul_nonneg ?_ (mergeFlag_nonneg π G e ω)
      cases ω e
      · exact hr e
      · exact le_rfl
    have hc : ω e ≠ true := fun he => h (le_trans
      (Setoid.block_le_iff.2 (Network.linked_of_eq_true (G := G) he)) le_sup_right)
    have hm := not_ne_iff.mp (mt (block_le_of_mergeFlag_ne_one π) h)
    rw [show f (ω e) = r e from ite_eq_right hc, hm, mul_one]
  · rw [bernExp_mul_mergeFlag]
    refine mul_le_mul_of_nonneg_right ?_ (bernExp_nonneg hp (mergeFlag_nonneg π G e))
    simp only [f, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add]
    rw [one_sub_rateBias, rateBias_apply]
    have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r e)) (Real.exp_pos (-r e)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_add, mul_one] at hx
    exact le_sub_iff_add_le.mpr hx

/-! ### One-coordinate scores -/

private theorem sq_mul_exp_neg_le_bias_sq {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (-t) ≤ (1 - Real.exp (-t)) ^ 2 := by
  have hs := Real.self_le_sinh_iff.mpr (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.sinh_eq, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)] at hs
  have h := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-(t / 2))).le
  rw [sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ← neg_add, add_halves] at h
  have hsq := pow_le_pow_left₀ (mul_nonneg ht (Real.exp_pos _).le) h 2
  rwa [mul_pow, sq (Real.exp _), ← Real.exp_add, ← neg_add, add_halves] at hsq

omit [Fintype E] [DecidableEq E] in
private noncomputable def rateScore (r : E → ℝ) (e : E) (b : Bool) : ℝ :=
  (r e * (1 - rateBias r e)) * probeScore (rateBias r) (e, b)

omit [Fintype E] [DecidableEq E] in
private theorem rateScore_moment {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (e : E) :
    rateBias r e * rateScore r e true ^ 2 + (1 - rateBias r e) * rateScore r e false ^ 2 ≤
      rateBias r e := by
  let p := rateBias r
  have hq : 0 < 1 - p e := (one_sub_rateBias r e).symm ▸ Real.exp_pos _
  rw [rateScore, rateScore, mul_pow, mul_pow (r e * _) _, mul_left_comm (p e),
    mul_left_comm (1 - p e), ← mul_add, mean_probeScore_sq]
  unfold p at *
  rcases (isBias_rateBias hr e).1.eq_or_lt with h | h
  · rw [← h, zero_mul, inv_zero, mul_zero]
  · rw [← div_eq_mul_inv, div_le_iff₀ (mul_pos h hq), mul_pow, sq (1 - rateBias r e),
      ← mul_assoc, ← mul_assoc, mul_le_mul_iff_left₀ hq, ← sq, one_sub_rateBias, rateBias_apply]
    exact sq_mul_exp_neg_le_bias_sq (hr e)

private theorem bernExp_mul_rateScore (r : E → ℝ) (e : E) (F : (E → Bool) → ℝ) :
    bernExp (rateBias r) (fun ω => F ω * rateScore r e (ω e)) =
      r e * bernExp (rateBias r) (fun ω => F (Function.update ω e true) - F ω) := by
  have h1 : rateBias r e ≠ 1 := sub_ne_zero.mp (by
    rw [rateBias_apply, sub_right_comm, sub_self, zero_sub]
    exact neg_ne_zero.mpr (Real.exp_pos _).ne')
  by_cases h0 : rateBias r e = 0
  · have hz : r e = 0 := neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp
      (sub_eq_zero.mp h0).symm)
    simp only [rateScore, hz, zero_mul, mul_zero, bernExp_const]
  simp only [rateScore, mul_left_comm (F _) (r e * _), bernExp_const_mul]
  rw [← influence_eq_bernExp_mul_probeScore _ _ h0 h1, influence_eq_sub, bernExp_sub,
    bernExp_split _ F e]
  ring

private noncomputable def scoreTerm (G : Network V E) (π : Setoid V) (r : E → ℝ) (e : E)
    (ω : E → Bool) : ℝ := mergeFlag G π e ω * rateScore r e (ω e)

private theorem bernExp_mul_scoreTerm (G : Network V E) (r : E → ℝ) (e : E)
    (F : (E → Bool) → ℝ) :
    bernExp (rateBias r) (fun ω => F ω * scoreTerm G π r e ω) = r e * bernExp (rateBias r)
      (fun ω => (F (Function.update ω e true) - F ω) * mergeFlag G π e ω) := by
  simp only [scoreTerm, ← mul_assoc, bernExp_mul_rateScore, mergeFlag_update π le_rfl, sub_mul]

private theorem scoreTerm_orth_lt (G : Network V E) (r : E → ℝ) {e f : E}
    (h : Fintype.equivFin E e < Fintype.equivFin E f) :
    bernExp (rateBias r) (fun ω => scoreTerm G π r e ω * scoreTerm G π r f ω) = 0 := by
  have hne : e ≠ f := fun he => h.ne (congrArg _ he)
  rw [bernExp_mul_scoreTerm]
  simp only [scoreTerm, mergeFlag_update π h.le, Function.update_of_ne hne, sub_self, zero_mul,
    bernExp_const, mul_zero]

private theorem bernExp_sq_scoreTerm_le (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (e : E) :
    bernExp (rateBias r) (fun ω => scoreTerm G π r e ω ^ 2) ≤
      rateBias r e * bernExp (rateBias r) (mergeFlag G π e) := by
  have he (ω : E → Bool) :
      scoreTerm G π r e ω ^ 2 = rateScore r e (ω e) ^ 2 * mergeFlag G π e ω := by
    rw [scoreTerm, mul_comm, mul_pow]
    unfold mergeFlag
    split <;> simp
  simp only [he]
  rw [bernExp_mul_mergeFlag π G _ e (fun b => rateScore r e b ^ 2)]
  exact mul_le_mul_of_nonneg_right (rateScore_moment hr e)
    (bernExp_nonneg (isBias_rateBias hr) (mergeFlag_nonneg π G e))

private theorem bernExp_sq_sum_scoreTerm_le [Finite V] (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) :
    bernExp (rateBias r) (fun ω => (∑ e, scoreTerm G π r e ω) ^ 2) ≤ expOpenRank G π r := by
  rw [bernExp_sum_sq_of_orthogonal, expOpenRank_eq_sum π hG]
  · exact sum_le_sum fun e _ => bernExp_sq_scoreTerm_le π G hr e
  · intro e _ f _ hef
    rcases lt_or_gt_of_ne ((Fintype.equivFin E).injective.ne hef) with h | h
    · exact scoreTerm_orth_lt π G r h
    · simp_rw [mul_comm (scoreTerm G π r e _)]
      exact scoreTerm_orth_lt π G r h

private theorem rateDeriv_eq_bernExp_score (G : Network V E) (r : E → ℝ) (F : Setoid V → ℝ) :
    rateDeriv r (fun ω => F (π ⊔ G.conn ω)) =
      bernExp (rateBias r) (fun ω => F (π ⊔ G.conn ω) * ∑ e, scoreTerm G π r e ω) := by
  simp only [rateDeriv, mul_sum, bernExp_finset_sum, bernExp_mul_scoreTerm]
  refine sum_congr rfl fun e _ => congrArg (r e * ·) (bernExp_congr _ fun ω => ?_)
  by_cases h : mergeFlag G π e ω = 1
  · rw [h, mul_one]
  · rw [G.conn_update_true_eq_sup, ← sup_assoc, sup_eq_left.mpr (block_le_of_mergeFlag_ne_one π h),
      sub_self, zero_mul]

/-- The squared rate derivative of any observable of the final partition is bounded by its
second moment times the expected rank. -/
theorem rateDeriv_sq_le_mul_expOpenRank [Finite V] (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (F : Setoid V → ℝ) :
    rateDeriv r (fun ω => F (π ⊔ G.conn ω)) ^ 2 ≤
      bernExp (rateBias r) (fun ω => F (π ⊔ G.conn ω) ^ 2) * expOpenRank G π r := by
  rw [rateDeriv_eq_bernExp_score]
  exact (bernExp_mul_sq_le (isBias_rateBias hr) _ _).trans <|
    mul_le_mul_of_nonneg_left (bernExp_sq_sum_scoreTerm_le π hG hr)
      (bernExp_nonneg (isBias_rateBias hr) fun _ => sq_nonneg _)

end Percolation.Influence.BondExponent
