/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.SeedVariance
public import Percolation.Influence.HyperedgeClock.Ordinary.Charge
public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentLikelihood
public import Percolation.Tools.Analysis.ExcessWeights

/-!
# Telescoping the loss from thinning ordinary atom charges

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

open Filter Topology
open Real (exp sqrt excessWeight relativeExcess)

variable (G : Network V E) (eqv : Setoid V) {r : E → ℝ} {t s : ℝ}

private theorem cappedLoss_le_rate (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (K : ℕ) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, cappedLoss G eqv r t K π j) ≤
      ∑ e, r e := by
  have he := (Real.exp_pos (t * ∑ f, r f)).le
  have hb := markedPoissonExp_sum_edgeCompLikelihood_le G eqv hr ht0 ht1
  refine le_trans ?_ (hb.trans (mul_le_of_le_one_left (sum_nonneg fun e _ => hr e)
    (sub_le_self _ ht0)))
  refine markedPoissonExp_le_of_summable hr (fun _ π => sum_nonneg fun j _ =>
    (cappedLoss_bounds G eqv K hr ht0 ht1 π j).1) (fun _ π => sum_le_sum fun j _ => ?_)
    (summable_poissonTerm_atomSum hr he (fun _ π j => ?_))
  · have hn := edgeCompLikelihood_nonneg G eqv (r := r) π j ht1
    rw [cappedLoss]
    split_ifs with h h'
    · exact max_le (sub_le_self _ zero_le_one) hn
    · exact (h' h.1).elim
    · exact hn
    · exact le_rfl
  · split_ifs
    · exact ⟨edgeCompLikelihood_nonneg G eqv π j ht1,
        edgeCompLikelihood_le_exp G eqv hr π j ht0 ht1⟩
    · exact ⟨le_rfl, he⟩

private theorem loss_variance (K : ℕ) (ht0 : 0 < t) (ht : t ≤ 1 / 4)
    (hk : (K : ℝ) * t ^ 2 ≤ 1 / 4) :
    (1 + t ^ 2 / (1 - 2 * t)) ^ K - 1 ≤ (4 * t * (1 + sqrt K / 2)) ^ 2 := by
  have hd : 1 / 4 ≤ 1 - 2 * t - (K : ℝ) * t ^ 2 := by linarith only [ht, hk]
  refine scan_variance_le K (by linarith only [ht]) (by linarith only [hd]) ?_
  calc
    _ = 1 / 4 * (4 * t * (sqrt K / 2)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

private theorem cappedLoss_le_sqrt (hr : ∀ e, 0 ≤ r e) (ht0 : 0 < t) (ht : t ≤ 1 / 4) (K : ℕ) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, cappedLoss G eqv r t K π j) ≤
      (∑ e, r e) * (4 * t * (1 + sqrt K / 2)) := by
  rcases le_total ((K : ℝ) * t ^ 2) (1 / 4) with hk | hk
  · exact markedPoissonExp_cappedLoss_le G eqv K hr ht0.le (by linarith only [ht])
      (by positivity) (loss_variance K ht0 ht hk)
  refine (cappedLoss_le_rate G eqv hr ht0.le (by linarith only [ht]) K).trans
    (le_mul_of_one_le_right (sum_nonneg fun e _ => hr e) ?_)
  have h : 1 ≤ 2 * t * sqrt K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
    linarith only [hk]
  linarith only [h, ht0]

private theorem excess_tail (hs : 0 ≤ s) (y : ℕ) :
    HasSum (fun i : ℕ => excessWeight s i * (if y < i then 1 else 0)) (1 - relativeExcess s y) := by
  have ht : Tendsto (fun n : ℕ => relativeExcess s n) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => s / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    rw [sub_zero] at he
    refine he.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
    have hn' : 0 < (n : ℝ) := hs.trans_lt hn
    rw [relativeExcess, max_eq_left (sub_nonneg.mpr hn.le), sub_div, div_self hn'.ne']
  have hu : HasSum (excessWeight s) 1 := by
    refine (Real.summable_excessWeight hs).hasSum_iff.mpr ?_
    have hlim := (Real.summable_excessWeight hs).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
    have hsum (n : ℕ) : ∑ i ∈ range (n + 1), excessWeight s i = relativeExcess s n := by
      rw [Real.relativeExcess_eq_tsum s n]
      refine Eq.trans ?_ (tsum_eq_sum (s := range (n + 1)) ?_).symm
      · refine sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_one]
      · intro i hi
        rw [ite_eq_right (fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h))), mul_zero]
    exact tendsto_nhds_unique hlim (ht.congr fun n => (hsum n).symm)
  have htr : HasSum (fun i => excessWeight s i * (if i ≤ y then 1 else 0))
      (relativeExcess s y) := by
    refine (Summable.of_nonneg_of_le ?_ ?_ (Real.summable_excessWeight hs)).hasSum_iff.mpr
      (Real.relativeExcess_eq_tsum s y).symm
    · exact fun i => mul_nonneg (Real.excessWeight_nonneg hs i) (by split_ifs <;> simp)
    · exact fun i => mul_le_of_le_one_right (Real.excessWeight_nonneg hs i)
        (by split_ifs <;> simp)
  refine (hu.sub htr).congr_fun fun i => ?_
  by_cases h : i ≤ y <;> simp [h, ← not_le]

variable {m : ℕ}

private noncomputable def loss (r : E → ℝ) (s t : ℝ) (π : Fin m → E) (j : Fin m) : ℝ :=
  if (G.members (π j)).Nonempty then
    (1 - relativeExcess s (edgeCompMass G eqv π j)) *
      max (edgeCompLikelihood G eqv r π j t - 1) 0 else 0

private theorem loss_limits (hs : 0 ≤ s) (t : ℝ) (π : Fin m → E) (j : Fin m) :
    HasSum (fun i : ℕ => excessWeight s i * cappedLoss G eqv r t (i - 1) π j)
      (loss G eqv r s t π j) := by
  by_cases he : (G.members (π j)).Nonempty
  · rw [loss, ite_eq_left he]
    refine ((excess_tail hs _).mul_right _).congr_fun fun i => ?_
    have hm := one_le_edgeCompMass G eqv π j he
    have hiff : edgeCompMass G eqv π j ≤ i - 1 ↔ edgeCompMass G eqv π j < i := by omega
    simp only [cappedLoss, he, true_and, hiff, mul_ite, ite_mul, zero_mul, mul_zero, mul_one]
  · simp only [cappedLoss, he, false_and, ite_false, mul_zero, loss]
    exact hasSum_zero

private theorem partial_loss_bound (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s)
    (ht0 : 0 < t) (ht : t ≤ 1 / 4) (N : ℕ) :
    markedPoissonExp r (fun m π _ _ => ∑ i ∈ range N,
      excessWeight s i * ∑ j : Fin m, cappedLoss G eqv r t (i - 1) π j) ≤
      (∑ e, r e) * (4 * t * (1 + sqrt s)) := by
  have h1 : t ≤ 1 := by linarith only [ht]
  have hM := sum_nonneg (s := univ) fun e _ => hr e
  rw [markedPoissonExp_sum_of_summable (range N) (excessWeight s)
    (f := fun i m π => ∑ j : Fin m, cappedLoss G eqv r t (i - 1) π j)
    (fun i _ => summable_poissonTerm_cappedLoss G eqv _ hr ht0.le h1)]
  obtain ⟨hsum, hbd⟩ := Real.tsum_excessWeight_mul_sqrt_le hs
  have hw := Real.excessWeight_nonneg (zero_le_one.trans hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hsum.sum_le_tsum (range N) (fun i _ => mul_nonneg (hw i) (by positivity))).trans hbd)
    (by positivity : 0 ≤ 4 * t)) hM)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (cappedLoss_le_sqrt G eqv hr ht0 ht (i - 1)) (hw i)).trans ?_
  exact le_of_eq (by ring)

private theorem loss_bound (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s) (ht0 : 0 < t) (ht : t ≤ 1 / 4) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, loss G eqv r s t π j) ≤
      (∑ e, r e) * (4 * t * (1 + sqrt s)) := by
  have hs0 := zero_le_one.trans hs
  have hw := Real.excessWeight_nonneg hs0
  have h1 : t ≤ 1 := by linarith only [ht]
  have hcap (i : ℕ) {n : ℕ} (π : Fin n → E) := cappedLoss_bounds G eqv (i - 1) hr ht0.le h1 π
  refine markedPoissonExp_le_of_tendsto hr (f := fun N m π => ∑ i ∈ range N,
    excessWeight s i * ∑ j : Fin m, cappedLoss G eqv r t (i - 1) π j) ?_ ?_ ?_
    (partial_loss_bound G eqv hr hs ht0 ht)
  · intro m π
    simp only [mul_sum]
    exact (hasSum_sum fun j (_ : j ∈ (univ : Finset (Fin m))) =>
      loss_limits G eqv hs0 t π j).tendsto_sum_nat
  · exact fun _ _ π => sum_nonneg fun i _ =>
      mul_nonneg (hw i) (sum_nonneg fun j _ => (hcap i π j).1)
  · intro N
    simp only [mul_sum]
    have he := (Real.exp_pos (t * ∑ f, r f)).le
    refine summable_poissonTerm_linear hr
      (C := ∑ i ∈ range N, excessWeight s i * exp (t * ∑ f, r f)) fun m π => ?_
    refine ⟨sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i) (hcap i π j).1, ?_⟩
    rw [sum_mul]
    refine sum_le_sum fun i _ => (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hcap i π j).2 (hw i)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (mul_nonneg (hw i) he)

/-! Work with the deduction rather than the charge. Empty edges are not charged and
contribute neither to the deduction nor to the nonempty-atom baseline. -/

variable (a b : V)

private noncomputable def deduction (s : ℝ) (π : Fin m → E) (j : Fin m) : ℝ :=
  if (G.members (π j)).Nonempty then 1 - atomCharge G eqv a b s π j else 0

private theorem deduction_bounds (hs : 0 ≤ s) (π : Fin m → E) (j : Fin m) :
    0 ≤ deduction G eqv a b s π j ∧ deduction G eqv a b s π j ≤ 1 := by
  rw [deduction]
  split_ifs
  · exact ⟨sub_nonneg.mpr (atomCharge_le_one G eqv a b hs π j),
      sub_le_self _ (atomCharge_nonneg G eqv a b s π j)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem charge_balance (hr : ∀ e, 0 ≤ r e) (hs : 0 ≤ s) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, atomCharge G eqv a b s π j) +
      markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, deduction G eqv a b s π j) =
        ∑ e, r e * (if (G.members e).Nonempty then 1 else 0) := by
  have hp := markedPoissonExp_palm hr
    (fun _ π _ _ j => if (G.members (π j)).Nonempty then (1 : ℝ) else 0)
    (C := 1) (fun _ _ _ _ _ => by split_ifs <;> simp)
    (fun _ σ π _ _ j => by simp) (fun _ _ _ => aestronglyMeasurable_const)
  simp only [Fin.cons_zero, markedPoissonExp_const, integral_const, probReal_univ, one_smul] at hp
  have hq := summable_poissonTerm_atomSum hr zero_le_one
    (f := fun _ π j => atomCharge G eqv a b s π j) (fun _ π j =>
      ⟨atomCharge_nonneg G eqv a b _ π j, atomCharge_le_one G eqv a b hs π j⟩)
  have hd := summable_poissonTerm_atomSum hr zero_le_one
    (f := fun _ π j => deduction G eqv a b s π j) (fun _ π j => deduction_bounds G eqv a b hs π j)
  rw [← markedPoissonExp_add_of_summable hq hd, ← hp]
  congr 1
  funext m π _ _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (G.members (π j)).Nonempty
  · rw [deduction, ite_eq_left h, ite_eq_left h, add_sub_cancel]
  · simp only [deduction, atomCharge, h, ite_false, add_zero]

private theorem deduction_tilt (hr : ∀ e, 0 ≤ r e) (hs : 0 ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    markedPoissonExp (fun e => (1 - t) * r e)
        (fun m π _ _ => ∑ j : Fin m, deduction G eqv a b s π j) =
      markedPoissonExp r (fun m π _ _ => ∑ j : Fin m,
        edgeCompLikelihood G eqv r π j t * deduction G eqv a b s π j) := by
  classical
  let f := fun (S : Finset E) (y : ℕ) => 1 - (if edgeCompHasTerm G eqv a b S then 1
    else max (1 - s / (y : ℝ)) 0)
  have hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ 1 := by
    intro S y
    unfold f
    split_ifs
    · simp
    · exact ⟨sub_nonneg.mpr (max_le (sub_le_self _ (div_nonneg hs (Nat.cast_nonneg _)))
        zero_le_one), sub_le_self _ (le_max_right _ _)⟩
  have he (n : ℕ) (π : Fin n → E) (j : Fin n) : deduction G eqv a b s π j =
      if (G.members (π j)).Nonempty then
        f (edgeCompOpen G eqv (occupied π) (π j)) (edgeCompMass G eqv π j) else 0 := by
    by_cases h : (G.members (π j)).Nonempty <;> simp only [deduction, atomCharge, f, h,
      ite_true, ite_false]
  simpa only [he, mul_ite, mul_zero] using markedPoissonExp_compLikelihood_eq G eqv hr ht0 ht1 f hf

private theorem deduction_loss (hs : 0 ≤ s) (t : ℝ) (π : Fin m → E) (j : Fin m) :
    edgeCompLikelihood G eqv r π j t * deduction G eqv a b s π j ≤
      deduction G eqv a b s π j + loss G eqv r s t π j := by
  by_cases he : (G.members (π j)).Nonempty
  · have hy : 0 < (edgeCompMass G eqv π j : ℝ) := by
      exact_mod_cast one_le_edgeCompMass G eqv π j he
    have hrel : relativeExcess s (edgeCompMass G eqv π j) =
        max (1 - s / (edgeCompMass G eqv π j : ℝ)) 0 := by
      rw [relativeExcess, ← max_div_div_right hy.le, sub_div, div_self hy.ne', zero_div]
    have hd : deduction G eqv a b s π j ≤ 1 - relativeExcess s (edgeCompMass G eqv π j) := by
      rw [deduction, ite_eq_left he, atomCharge, ite_eq_left he]
      split_ifs
      · exact sub_le_sub_left (Real.relativeExcess_le_one hs _) _
      · rw [hrel]
    rw [loss, ite_eq_left he, ← sub_le_iff_le_add', ← sub_one_mul, mul_comm]
    have hn := (deduction_bounds G eqv a b hs π j).1
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hn).trans
      (mul_le_mul_of_nonneg_right hd (le_max_right _ _))
  · simp only [loss, deduction, he, ite_false, mul_zero, add_zero, le_refl]

private theorem deduction_comparison (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s)
    (ht0 : 0 < t) (ht : t ≤ 1 / 4) :
    markedPoissonExp (fun e => (1 - t) * r e)
        (fun m π _ _ => ∑ j : Fin m, deduction G eqv a b s π j) ≤
      markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, deduction G eqv a b s π j) +
        (∑ e, r e) * (4 * t * (1 + sqrt s)) := by
  have ht1 : t ≤ 1 := by linarith only [ht]
  have hs0 := zero_le_one.trans hs
  have hd := summable_poissonTerm_atomSum hr zero_le_one
    (f := fun _ π j => deduction G eqv a b s π j) (fun _ π j => deduction_bounds G eqv a b hs0 π j)
  have he := (Real.exp_pos (t * ∑ f, r f)).le
  have hl := summable_poissonTerm_atomSum hr he (f := fun _ π j => loss G eqv r s t π j)
    (fun _ π j => by
      rw [loss]
      split_ifs
      · refine ⟨mul_nonneg (sub_nonneg.mpr (Real.relativeExcess_le_one hs0 _)) (le_max_right _ _),
          (mul_le_of_le_one_left (le_max_right _ _)
            (sub_le_self _ (Real.relativeExcess_nonneg hs0 _))).trans ?_⟩
        exact max_le ((sub_le_self _ zero_le_one).trans
          (edgeCompLikelihood_le_exp G eqv hr π j ht0.le ht1)) he
      · exact ⟨le_rfl, he⟩)
  rw [deduction_tilt G eqv a b hr hs0 ht0.le ht1]
  refine le_trans ?_ (add_le_add (le_refl _) (loss_bound G eqv hr hs ht0 ht))
  rw [← markedPoissonExp_add_of_summable hd hl]
  refine markedPoissonExp_le_of_summable hr (fun _ π => sum_nonneg fun j _ =>
    mul_nonneg (edgeCompLikelihood_nonneg G eqv π j ht1) (deduction_bounds G eqv a b hs0 π j).1)
    (fun _ π => ?_) ?_
  · rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => deduction_loss G eqv a b hs0 t π j
  · simpa only [split_poissonTerm_free, mul_add, sum_add_distrib] using hd.add hl

/-- At intensity `1 - t` the expected sum of atom charges loses at most the removed
mass plus the telescoped positive likelihood excess. -/
theorem atomCharge_thinning_le (hr : ∀ e, 0 ≤ r e) (hs : 1 ≤ s)
    (ht0 : 0 < t) (ht : t ≤ 1 / 4) :
    markedPoissonExp r (fun m π _ _ => ∑ j : Fin m, atomCharge G eqv a b s π j) -
      markedPoissonExp (fun e => (1 - t) * r e)
        (fun m π _ _ => ∑ j : Fin m, atomCharge G eqv a b s π j) ≤
      t * ((∑ e, r e) * (1 + 4 * (1 + sqrt s))) := by
  have hs0 := zero_le_one.trans hs
  have hq (e : E) := mul_nonneg (show 0 ≤ 1 - t by linarith only [ht]) (hr e)
  have hbase : ∑ e, r e * (if (G.members e).Nonempty then 1 else 0) ≤ ∑ e, r e := by
    exact sum_le_sum fun e _ => mul_le_of_le_one_right (hr e) (by split_ifs <;> simp)
  have hthin := charge_balance G eqv a b hq hs0
  simp only [mul_assoc, ← mul_sum] at hthin
  linarith only [charge_balance G eqv a b hr hs0, hthin, mul_le_mul_of_nonneg_left hbase ht0.le,
    deduction_comparison G eqv a b hr hs ht0 ht]

end Percolation.Influence.HyperedgeClock
