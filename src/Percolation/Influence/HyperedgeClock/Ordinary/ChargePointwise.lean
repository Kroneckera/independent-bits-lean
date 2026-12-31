/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.BillIntegrals
public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentLikelihood
public import Percolation.Influence.HyperedgeClock.Ordinary.PoissonTilt

/-!
# A joint comparison for the charge and the component count

Price a nonterminal atom by its deduction plus its share of the count correction.
Changing intensity now requires just one component test. The price is bounded by the
Mellin kernel even if the count correction is dropped. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock
open Real (exp sqrt)

namespace Percolation.Influence.HyperedgeClock

/-- The charge coefficient in the ordinary integration by parts estimate. -/
noncomputable def chargeCoeff : ℝ := (5 / 100) / hThresh ^ 2

/-- The coefficient is positive and is less than 25. -/
theorem chargeCoeff_bounds : 0 < chargeCoeff ∧ chargeCoeff ≤ 25 := by
  norm_num [chargeCoeff, hThresh]

/-- Uniform bounds on the kernel, including its jump at the mass threshold. -/
theorem hKernel_bounds (x : ℝ) : 0 ≤ hKernel x ∧ hKernel x ≤ 1100 := by
  have hh : 0 < hThresh := by norm_num [hThresh]
  rw [hKernel_apply]
  refine ⟨add_nonneg (by positivity) (by split <;> positivity), ?_⟩
  by_cases h : hThresh ≤ x
  · rw [max_eq_right h, ite_eq_left h, ← add_div]
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hh.le h 2)).trans (by norm_num [hThresh])
  · rw [max_eq_left (le_of_not_ge h), ite_eq_right h, add_zero]
    exact chargeCoeff_bounds.2.trans (by norm_num)

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (s : ClockState V E) {m : ℕ}

/-- The positive excess at one atom, weighted by its full component's mass kernel. -/
noncomputable def ordinaryAtomLoss (L : ℝ) (π : Fin m → E) (k : Fin m) : ℝ :=
  if (G.members (π k)).Nonempty then
    hKernel (exp (-L) * sqrt (edgeCompMass G s.eqv π k)) *
      max (edgeCompLikelihood G s.eqv s.rate π k (exp (-L)) - 1) 0 else 0

/-- The mass kernel applies to atoms of nonempty hyperedges only. -/
theorem ordinaryAtomLoss_of_nonempty (L : ℝ) (π : Fin m → E) (k : Fin m)
    (hk : (G.members (π k)).Nonempty) : ordinaryAtomLoss G s L π k =
      hKernel (exp (-L) * sqrt (edgeCompMass G s.eqv π k)) *
        max (edgeCompLikelihood G s.eqv s.rate π k (exp (-L)) - 1) 0 :=
  ite_eq_left hk

/-- Empty edges contribute no loss. -/
@[simp] theorem ordinaryAtomLoss_of_empty (L : ℝ) (π : Fin m → E) (k : Fin m)
    (hk : ¬(G.members (π k)).Nonempty) : ordinaryAtomLoss G s L π k = 0 := ite_eq_right hk

/-- The likelihood is bounded by the exponential of the full rate. -/
theorem edgeCompLikelihood_bounds (hs : ∀ e, 0 ≤ s.rate e) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (π : Fin m → E) (k : Fin m) : 0 ≤ edgeCompLikelihood G s.eqv s.rate π k t ∧
      edgeCompLikelihood G s.eqv s.rate π k t ≤ exp s.totalRate := by
  exact ⟨edgeCompLikelihood_nonneg G s.eqv π k ht',
    (edgeCompLikelihood_le_exp G s.eqv hs π k ht ht').trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left (sum_nonneg fun e _ => hs e) ht'))⟩

/-- An integrable majorant after multiplication by the age envelope. -/
theorem ordinaryAtomLoss_bounds (hs : ∀ e, 0 ≤ s.rate e) {L : ℝ} (hL : 12 < L)
    (π : Fin m → E) (k : Fin m) :
    0 ≤ ordinaryAtomLoss G s L π k ∧ ordinaryAtomLoss G s L π k ≤ 1100 * exp s.totalRate := by
  have ht := (exp_neg_age_le hL.le).trans (by norm_num : (1 : ℝ) / 160000 ≤ 1)
  have hb := edgeCompLikelihood_bounds G s hs (Real.exp_pos _).le ht π k
  unfold ordinaryAtomLoss
  split_ifs
  · exact ⟨mul_nonneg (hKernel_bounds _).1 (le_max_right _ _),
      mul_le_mul (hKernel_bounds _).2 (max_le ((sub_le_self _ zero_le_one).trans hb.2)
        (Real.exp_pos _).le) (le_max_right _ _) (by norm_num)⟩
  · exact ⟨le_rfl, by positivity⟩

variable (a b : V)

/-! The price `w` per large component may vary between zero and `2 exp(2L)`.
For a small component the entire atom is deducted. -/

private noncomputable def scanPrice (S w : ℝ) (U : Finset E) (y : ℕ) : ℝ := by
  classical
  exact if edgeCompHasTerm G s.eqv a b U then 0 else
    if S ≤ (y : ℝ) then chargeCoeff * (S / y) + w * (1 / y) else chargeCoeff

omit [Fintype E] in
private theorem price_bounds {S w : ℝ} (hS : 0 < S) (hw : 0 ≤ w) (U : Finset E) (y : ℕ) :
    0 ≤ scanPrice G s a b S w U y ∧ scanPrice G s a b S w U y ≤ chargeCoeff + w := by
  have hc := chargeCoeff_bounds.1.le
  unfold scanPrice
  split_ifs with _ h
  · exact ⟨le_rfl, add_nonneg hc hw⟩
  · have hy := hS.trans_le h
    have h1 : 1 ≤ (y : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hy)
    exact ⟨by positivity, add_le_add (mul_le_of_le_one_right hc ((div_le_one hy).mpr h))
      (mul_le_of_le_one_right hw ((div_le_one hy).mpr h1))⟩
  · exact ⟨hc, le_add_of_nonneg_right hw⟩

omit [Fintype E] in
private theorem price_le_kernel (L : ℝ) {w : ℝ} (hw : w ≤ 2 * exp (2 * L))
    (U : Finset E) (y : ℕ) :
    scanPrice G s a b (hThresh ^ 2 * exp (2 * L)) w U y ≤ hKernel (exp (-L) * sqrt y) := by
  have hh : 0 < hThresh := by norm_num [hThresh]
  let x := exp (-L) * sqrt y
  have hx : 0 ≤ x := by unfold x; positivity
  have hx2 : x ^ 2 = (y : ℝ) / exp (2 * L) := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      sq, ← Real.exp_add, ← neg_add, ← two_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
  have hiff : hThresh ≤ x ↔ hThresh ^ 2 * exp (2 * L) ≤ (y : ℝ) := by
    rw [← sq_le_sq₀ hh.le hx, hx2, le_div_iff₀ (Real.exp_pos _)]
  change _ ≤ hKernel x
  rw [scanPrice]
  split_ifs with _ h
  · exact (hKernel_bounds _).1
  · have hc := hiff.mpr h
    rw [hKernel_apply, max_eq_right hc, ite_eq_left hc, hx2]
    refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hw (by positivity :
      0 ≤ 1 / (y : ℝ)))).trans_eq ?_
    unfold chargeCoeff
    field_simp
  · rw [hKernel_apply, max_eq_left (le_of_not_ge (mt hiff.mp h)),
      ite_eq_right (mt hiff.mp h), add_zero]
    exact le_rfl

private noncomputable def pricedAtoms (S w : ℝ) (π : Fin m → E) : ℝ :=
  ∑ k, if (G.members (π k)).Nonempty then
    scanPrice G s a b S w (edgeCompOpen G s.eqv (occupied π) (π k))
      (edgeCompMass G s.eqv π k) else 0

private theorem summable_price {S w : ℝ} (hS : 0 < S) (hw : 0 ≤ w)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    Summable (poissonTerm r (fun _ π _ _ => pricedAtoms G s a b S w π)) := by
  have hc := add_nonneg chargeCoeff_bounds.1.le hw
  unfold pricedAtoms
  refine summable_poissonTerm_atomSum hr hc fun _ π k => ?_
  split_ifs
  · exact price_bounds G s a b hS hw _ _
  · exact ⟨le_rfl, hc⟩

private theorem price_change (hs : ∀ e, 0 ≤ s.rate e) {L w : ℝ} (hL : 12 < L)
    (hw : 0 ≤ w) (hw' : w ≤ 2 * exp (2 * L)) :
    let S := hThresh ^ 2 * exp (2 * L)
    markedPoissonExp (fun e => (1 - exp (-L)) * s.rate e)
        (fun _ π _ _ => pricedAtoms G s a b S w π) ≤
      markedPoissonExp s.rate (fun _ π _ _ => pricedAtoms G s a b S w π) +
      markedPoissonExp s.rate (fun m π _ _ => ∑ k : Fin m, ordinaryAtomLoss G s L π k) := by
  intro S
  have hS : 0 < S := by unfold S hThresh; positivity
  have ht := (exp_neg_age_le hL.le).trans (by norm_num : (1 : ℝ) / 160000 ≤ 1)
  have hp := summable_price G s a b hS hw hs
  have hl := summable_poissonTerm_atomSum hs (by positivity : 0 ≤ 1100 * exp s.totalRate)
    (f := fun _ π k => ordinaryAtomLoss G s L π k) (fun _ π k =>
      ordinaryAtomLoss_bounds G s hs hL π k)
  rw [← markedPoissonExp_add_of_summable hp hl]
  unfold pricedAtoms
  rw [markedPoissonExp_compLikelihood_eq G s.eqv hs (Real.exp_pos _).le ht _
    (price_bounds G s a b hS hw)]
  refine markedPoissonExp_le_of_summable hs (fun _ π => sum_nonneg fun k _ => ?_)
    (fun _ π => ?_) ?_
  · split_ifs
    · exact mul_nonneg (edgeCompLikelihood_nonneg G s.eqv π k ht)
        (price_bounds G s a b hS hw _ _).1
    · exact le_rfl
  · rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    unfold ordinaryAtomLoss
    split_ifs
    · rw [← sub_le_iff_le_add', ← sub_one_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (price_bounds G s a b hS hw _ _).1).trans
          (mul_le_mul_of_nonneg_right (price_le_kernel G s a b L hw' _ _) (le_max_right _ _))
    · rw [add_zero]
  · simpa only [pricedAtoms, split_poissonTerm_free, mul_add, sum_add_distrib] using hp.add hl

/-! The baseline counts atoms on nonempty labels, not all Poisson arrivals. The entire
terminal bonus stays outside the change of intensity. -/

private noncomputable def baseCount (π : Fin m → E) : ℝ :=
  ∑ j, if (G.members (π j)).Nonempty then (1 : ℝ) else 0

private noncomputable def joinBonus (S : ℝ) (π : Fin m → E) : ℝ := by
  classical
  exact if (s.eqv ⊔ G.conn (occupied π)) a b then S else 0

private theorem placement_balance (S w : ℝ) (π : Fin m → E) :
    pricedAtoms G s a b S w π + chargeCoeff * totalCharge G s.eqv a b S π =
      chargeCoeff * baseCount G π + w * largeNonTermCount G s.eqv a b S π +
        chargeCoeff * joinBonus G s a b S π := by
  classical
  unfold totalCharge joinBonus
  rw [mul_add, ← add_assoc]
  congr 1
  unfold pricedAtoms baseCount largeNonTermCount
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : (G.members (π k)).Nonempty
  · simp only [atomCharge, hk, ite_true, true_and, scanPrice]
    by_cases ht : edgeCompHasTerm G s.eqv a b (edgeCompOpen G s.eqv (occupied π) (π k))
    · simp only [ht, not_true_eq_false, false_and, ite_true, ite_false, zero_add, mul_zero,
        add_zero]
    simp only [ht, ite_false, not_false_eq_true, true_and]
    have hy : 0 < (edgeCompMass G s.eqv π k : ℝ) := by
      exact_mod_cast one_le_edgeCompMass G s.eqv π k hk
    split_ifs with h
    · rw [max_eq_left (sub_nonneg.mpr ((div_le_one hy).mpr h))]; ring
    · rw [max_eq_right (sub_nonpos.mpr ((one_le_div hy).mpr (le_of_not_ge h)))]; ring
  · simp only [atomCharge, hk, false_and, ite_false, mul_zero]

omit [DecidableEq E] in
private theorem base_mean {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    markedPoissonExp r (fun _ π _ _ => baseCount G π) =
      ∑ e, r e * (if (G.members e).Nonempty then 1 else 0) := by
  have h := markedPoissonExp_palm hr
    (fun _ π _ _ k => if (G.members (π k)).Nonempty then (1 : ℝ) else 0)
    (C := 1) (fun _ _ _ _ _ => by split_ifs <;> simp)
    (fun _ σ π _ _ k => by simp) (fun _ _ _ => aestronglyMeasurable_const)
  simpa only [baseCount, Fin.cons_zero, markedPoissonExp_const, integral_const, probReal_univ,
    one_smul] using h

private theorem mean_balance {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {S w : ℝ}
    (hS : 0 < S) (hw : 0 ≤ w) :
    ∃ B ∈ Set.Icc 0 S,
      markedPoissonExp r (fun _ π _ _ => pricedAtoms G s a b S w π) +
        chargeCoeff * markedPoissonExp r (fun _ π _ _ => totalCharge G s.eqv a b S π) =
      chargeCoeff * (∑ e, r e * (if (G.members e).Nonempty then 1 else 0)) +
        w * markedPoissonExp r (fun _ π _ _ => largeNonTermCount G s.eqv a b S π) +
        chargeCoeff * B := by
  have hb (n : ℕ) (π : Fin n → E) :
      0 ≤ joinBonus G s a b S π ∧ joinBonus G s a b S π ≤ S := by
    unfold joinBonus
    split_ifs <;> exact ⟨by first | exact hS.le | exact le_rfl,
      by first | exact hS.le | exact le_rfl⟩
  refine ⟨markedPoissonExp r (fun _ π _ _ => joinBonus G s a b S π),
    ⟨markedPoissonExp_nonneg hr fun n π _ _ => (hb n π).1, ?_⟩, ?_⟩
  · exact (markedPoissonExp_markFree_mono r hr (G := fun _ _ => S)
      (fun n π => (hb n π).1) (fun n π => (hb n π).2)
      (fun _ _ => ⟨hS.le, le_rfl⟩)).trans_eq (markedPoissonExp_const r S)
  rw [← base_mean G hr]
  have hbase := summable_poissonTerm_atomSum hr zero_le_one
    (f := fun _ π j => if (G.members (π j)).Nonempty then (1 : ℝ) else 0)
    (fun _ _ _ => by split <;> simp)
  change Summable (poissonTerm r (fun _ π _ _ => baseCount G π)) at hbase
  have hp := (summable_price G s a b hS hw hr).hasSum
  have hc := (summable_poissonTerm_totalCharge G a b s hr hS.le).hasSum
  have hn := (summable_poissonTerm_largeNonTermCount G a b s hr S).hasSum
  have hj := (split_summable_poissonTerm hr hb).hasSum
  refine (hp.add (hc.mul_left chargeCoeff)).unique ?_
  refine (((hbase.hasSum.mul_left chargeCoeff).add (hn.mul_left w)).add
    (hj.mul_left chargeCoeff)).congr_fun fun n => ?_
  simp only [split_poissonTerm_free, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun π _ => ?_
  linear_combination (exp (-∑ e, r e) / (n.factorial : ℝ) * ∏ j, r (π j)) *
    placement_balance G s a b S w π

/-- Changing intensity for the priced deduction simultaneously controls the charge gap
and the count difference. The bound includes the removed mass and one terminal bonus. -/
theorem charge_count_price_le (hs : ∀ e, 0 ≤ s.rate e) {L w : ℝ} (hL : 12 < L)
    (hw : 0 ≤ w) (hw' : w ≤ 2 * exp (2 * L)) :
    let S := hThresh ^ 2 * exp (2 * L)
    let q := fun e => (1 - exp (-L)) * s.rate e
    chargeCoeff * (markedPoissonExp s.rate (fun _ π _ _ => totalCharge G s.eqv a b S π) -
        markedPoissonExp q (fun _ π _ _ => totalCharge G s.eqv a b S π)) +
      w * (largeCountN G a b s (exp (-L)) S - largeCountN G a b s 0 S) ≤
      chargeCoeff * (exp (-L) * s.totalRate + S) +
        markedPoissonExp s.rate (fun m π _ _ => ∑ k : Fin m, ordinaryAtomLoss G s L π k) := by
  intro S q
  have ht := (exp_neg_age_le hL.le).trans (by norm_num : (1 : ℝ) / 160000 ≤ 1)
  have hq : ∀ e, 0 ≤ q e := fun e => mul_nonneg (sub_nonneg.mpr ht) (hs e)
  have hS : 0 < S := by unfold S hThresh; positivity
  obtain ⟨B, hB, hf⟩ := mean_balance G s a b hs hS hw
  obtain ⟨B', hB', hthin⟩ := mean_balance G s a b hq hS hw
  have hm : (∑ e, s.rate e * (if (G.members e).Nonempty then 1 else 0)) ≤ s.totalRate :=
    sum_le_sum fun e _ => mul_le_of_le_one_right (hs e) (by split <;> simp)
  have hc := chargeCoeff_bounds.1.le
  have hu := mul_le_mul_of_nonneg_left hm (mul_nonneg hc (Real.exp_pos (-L)).le)
  have hj := mul_le_mul_of_nonneg_left ((sub_le_self B hB'.1).trans hB.2) hc
  have hl := price_change G s a b hs hL hw hw'
  simp only [q, mul_assoc, ← mul_sum] at hthin
  simp only [largeCountN, sub_zero, one_mul, q]
  linarith only [hf, hthin, hu, hj, hl]

end Percolation.Influence.HyperedgeClock
