/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import Percolation.Influence.Clock.Label
public import Percolation.Influence.BondExponent.OpenRank.RateDeriv

/-!
# Second moment of the terminal crossing rate

Expose two independent configurations at half rates. Contract the first partition and set
the rates of its loops to zero. The all-pairs estimate on the contracted network now costs
only the remaining rate, whose mean is bounded by the expected open rank. See `GUIDE.md` §11.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Influence.BondExponent

universe u v

/-- All-pairs crossing estimate at nonnegative rates, including zero rates. Each pair of
different classes is counted once. -/
def CrossingRateSecondMomentZero : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E},
    G.IsBond → ∀ {r : E → ℝ}, (∀ e, 0 ≤ r e) →
      BernoulliCube.bernExp (BernoulliCube.rateBias r)
        (fun ω => ∑ P ∈ (G.conn ω).classPairs, G.crossingRate r (G.conn ω) P ^ 2) ≤
      32 * ∑ e, r e

variable {V : Type u} {E : Type v}

private theorem sup_conn_le_of_agree (G : Network V E) (π : Setoid V) {x y : E → Bool}
    (h : ∀ e, ¬Setoid.block (G.members e : Set V) ≤ π → x e = y e) :
    π ⊔ G.conn x ≤ π ⊔ G.conn y := by
  refine sup_le le_sup_left (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
  by_cases hπ : Setoid.block (G.members e : Set V) ≤ π
  · exact (le_sup_left : π ≤ _) (Setoid.block_le_iff.mp hπ a ha b hb)
  · exact (le_sup_right : G.conn y ≤ _)
      (Network.conn_of_mem_members ((h e hπ).symm.trans he) ha hb)

open Classical in
private noncomputable def remainingRate (G : Network V E) (π : Setoid V) (t : E → ℝ) (e : E) : ℝ :=
  if Setoid.block (G.members e : Set V) ≤ π then 0 else t e

variable [Fintype E]

private theorem termCrossRate_congr (G : Network V E) (r : E → ℝ) {π σ : Setoid V}
    {x y : E → Bool} (h : π ⊔ G.conn x = σ ⊔ G.conn y) (a b : V) :
    termCrossRate G π r x a b = termCrossRate G σ r y a b := by
  rw [termCrossRate_def, termCrossRate_def, h]

variable [DecidableEq E]

/-- The all-pairs bound controls one pair in any contraction, with the same constant. -/
private theorem bernExp_termCrossRate_sq_le_totalRate (hCross : CrossingRateSecondMomentZero.{u, v})
    [Finite V] {G : Network V E} (hG : G.IsBond) (π : Setoid V) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (a b : V) :
    bernExp (rateBias r) (fun ω => termCrossRate G π r ω a b ^ 2) ≤ 32 * ∑ e, r e := by
  classical
  let := Fintype.ofFinite (Quotient π)
  refine le_trans (bernExp_mono (isBias_rateBias hr) fun ω => ?_)
    (hCross (Network.isBond_map hG (Quotient.mk π)) hr)
  rw [termCrossRate_def, ← comap_conn_quotient G π ω]
  split_ifs with h
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · rw [← G.crossingRate_map]
    rw [Setoid.comap_rel] at h
    exact single_le_sum (f := fun P => (G.map (Quotient.mk π)).crossingRate r
      ((G.map (Quotient.mk π)).conn ω) P ^ 2) (fun _ _ => sq_nonneg _)
      (Setoid.mk_mem_classPairs.mpr fun he => h (Quotient.exact he))

/-- Setting the rates of loops to zero does not affect the law of the final partition. -/
private theorem bernExp_sq_remainingRate (G : Network V E) (π : Setoid V) (t : E → ℝ) (a b : V) :
    bernExp (rateBias t) (fun y => termCrossRate G π (remainingRate G π t) y a b ^ 2) =
      bernExp (rateBias (remainingRate G π t))
        (fun y => termCrossRate G π (remainingRate G π t) y a b ^ 2) := by
  apply bernExp_congr_bias (s := {e | ¬Setoid.block (G.members e : Set V) ≤ π})
  · intro x y hxy
    have h := le_antisymm (sup_conn_le_of_agree G π hxy)
      (sup_conn_le_of_agree G π fun e he => (hxy e he).symm)
    exact congrArg (· ^ 2) (termCrossRate_congr G _ h a b)
  · intro e he
    have h : ¬Setoid.block (G.members e : Set V) ≤ π := he
    rw [rateBias_apply, rateBias_apply, remainingRate, ite_eq_right h]

omit [DecidableEq E] in
/-- An edge already internal to the first partition gives zero terminal increment. -/
private theorem termCrossRate_sup (G : Network V E) (π : Setoid V) (r : E → ℝ)
    (x y : E → Bool) (a b : V) :
    termCrossRate G π r (x ⊔ y) a b =
      2 * termCrossRate G (π ⊔ G.conn x)
        (remainingRate G (π ⊔ G.conn x) (fun e => r e / 2)) y a b := by
  classical
  have he : π ⊔ G.conn (x ⊔ y) = (π ⊔ G.conn x) ⊔ G.conn y := by
    rw [Network.conn_sup, sup_assoc]
  rw [termCrossRate_congr G r he, termCrossRate_eq_sum_increment,
    termCrossRate_eq_sum_increment, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold remainingRate
  split_ifs with h
  · have hloop : (π ⊔ G.conn x) ⊔ G.conn (Function.update y e true) =
        (π ⊔ G.conn x) ⊔ G.conn y := by
      rw [Network.conn_update_true_eq_sup, ← sup_assoc, sup_eq_left.mpr (h.trans le_sup_left)]
    have hval := congrArg (fun σ : Setoid V => if σ a b then (1 : ℝ) else 0) hloop
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    rw [hval, sub_self, mul_zero, mul_zero, mul_zero]
  · rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem conditional_sq_le (hCross : CrossingRateSecondMomentZero.{u, v})
    [Finite V] {G : Network V E} (hG : G.IsBond) (π : Setoid V) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (a b : V) (x : E → Bool) :
    bernExp (rateBias (fun e => r e / 2)) (fun y => termCrossRate G π r (x ⊔ y) a b ^ 2) ≤
      128 * ∑ e, remainingRate G (π ⊔ G.conn x) (fun i => r i / 2) e := by
  have hρ (e : E) : 0 ≤ remainingRate G (π ⊔ G.conn x) (fun i => r i / 2) e := by
    unfold remainingRate
    split
    · exact le_rfl
    · exact div_nonneg (hr e) zero_le_two
  simp only [termCrossRate_sup, mul_pow, bernExp_const_mul]
  rw [bernExp_sq_remainingRate]
  refine (mul_le_mul_of_nonneg_left (bernExp_termCrossRate_sq_le_totalRate hCross hG _ hρ a b)
    (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc]
  norm_num

private theorem bernExp_halfRates (r : E → ℝ) (F : (E → Bool) → ℝ) :
    bernExp (rateBias r) F = bernExp (rateBias (fun e => r e / 2)) (fun x =>
      bernExp (rateBias (fun e => r e / 2)) fun y => F (x ⊔ y)) := by
  rw [← bernExp_sup]
  refine congrArg (bernExp · F) (funext fun i => ?_)
  rw [one_sub_rateBias, ← Real.exp_add, ← neg_add, add_halves, rateBias_apply]

/-- The second moment of the terminal crossing rate is at most `128` times the expected
open rank, assuming the all-pairs estimate for finite bond networks at nonnegative rates. -/
theorem bernExp_termCrossRate_sq_le_128_mul_expOpenRank
    (hCross : CrossingRateSecondMomentZero.{u, v}) [Finite V] {G : Network V E} (hG : G.IsBond)
    (π : Setoid V) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (a b : V) :
    bernExp (rateBias r) (fun ω => termCrossRate G π r ω a b ^ 2) ≤ 128 * expOpenRank G π r := by
  let t := fun e => r e / 2
  have ht : ∀ e, 0 ≤ t e := fun e => div_nonneg (hr e) zero_le_two
  have htr : t ≤ r := fun e => half_le_self (hr e)
  rw [bernExp_halfRates]
  refine (bernExp_mono (isBias_rateBias ht) (conditional_sq_le hCross hG π hr a b)).trans ?_
  rw [bernExp_const_mul]
  exact mul_le_mul_of_nonneg_left ((bernExp_unlinkedRate_le_expOpenRank π hG ht).trans
    (expOpenRank_mono G π ht htr)) (by norm_num)

end Percolation.Influence.BondExponent
