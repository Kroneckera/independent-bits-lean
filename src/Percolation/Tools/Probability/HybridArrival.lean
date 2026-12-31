/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.ArrivalShift
public import Percolation.Tools.Probability.HybridExpLaw

/-!
# Arrival counts across a change of rate

Split the hybrid sequence into its initial block and its independent unit-rate tail.
Given a positive block, the count and residual waits after the last arrival of the block
are obtained by running the tail for the remaining time. Before that arrival the prefix
likelihood factors into a count likelihood and the likelihood of the residual block.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- With no changed waits the hybrid law is the unit-rate sequence law. -/
@[simp]
theorem hybridExpLaw_zero (t : ℝ) : hybridExpLaw t 0 = expSeqLaw 1 := by
  simp [hybridExpLaw, expSeqLaw]

/-- A test of the count and the residual sequence is measurable if each count slice is. -/
theorem measurable_countIn_shiftAfter {α : Type*} [MeasurableSpace α] (L : ℝ)
    {Φ : ℕ → (ℕ → ℝ) → α} (hΦ : ∀ n, Measurable (Φ n)) :
    Measurable fun W => Φ (countIn L W) (shiftAfter L W) := by
  have h : Measurable fun p : (ℕ → ℝ) × ℕ => Φ p.2 p.1 :=
    measurable_from_prod_countable_left hΦ
  exact h.comp ((measurable_shiftAfter L).prodMk (measurable_countIn L))

/-- Integrate first over the unit-rate tail, then over the first `m` waits of rate `1 - t`. -/
theorem lintegral_hybridExpLaw_split {t : ℝ} (ht : t < 1) (m : ℕ)
    {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ W, F W ∂hybridExpLaw t m =
      ∫⁻ x, ∫⁻ y, F (glueBlock m x y) ∂expSeqLaw 1
        ∂(Measure.pi fun _ : range m => expMeasure (1 - t)) := by
  let μ := fun i : ℕ => if i < m then expMeasure (1 - t) else expMeasure 1
  have : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    unfold μ
    split
    · exact isProbabilityMeasure_expMeasure (sub_pos.mpr ht)
    · exact isProbabilityMeasure_expMeasure one_pos
  have hhead : (fun i : range m => μ i) = fun _ => expMeasure (1 - t) :=
    funext fun i => ite_eq_left (mem_range.mp i.property)
  have htail : (fun k => μ (k + m)) = fun _ => expMeasure 1 :=
    funext fun k => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left m k))
  have h := lintegral_infinitePi_split μ m hF
  rw [hhead, htail] at h
  exact h

/-- A finite family of independent exponential waits is almost surely positive. -/
theorem ae_pi_expMeasure_pos {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    ∀ᵐ x ∂(Measure.pi fun i => expMeasure (v i)), ∀ i, 0 < x i := by
  have : ∀ i, IsProbabilityMeasure (expMeasure (v i)) :=
    fun i => isProbabilityMeasure_expMeasure (hv i)
  rw [ae_all_iff]
  intro i
  have h : Set.Ioi 0 ∈ ae (expMeasure (v i)) := by
    rw [mem_ae_iff_prob_eq_one measurableSet_Ioi, expMeasure_Ioi_eq (hv i) le_rfl,
      mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  exact (measurePreserving_eval (fun j => expMeasure (v j)) i).quasiMeasurePreserving.ae
    (p := fun w => 0 < w) h

variable {m : ℕ} {x : range m → ℝ} {y : ℕ → ℝ}

private theorem glueBlock_add (m : ℕ) (x : range m → ℝ) (y : ℕ → ℝ) (j : ℕ) :
    glueBlock m x y (m + j) = y j := by
  simp [glueBlock]

private theorem waitSum_glueBlock_add (m : ℕ) (x : range m → ℝ) (y : ℕ → ℝ) (j : ℕ) :
    waitSum (m + j) (glueBlock m x y) = (∑ i, x i) + waitSum j y := by
  unfold waitSum
  rw [sum_range_add, ← sum_coe_sort (range m) (glueBlock m x y)]
  simp only [glueBlock_add]
  congr 1
  exact sum_congr rfl fun i _ => dite_eq_left i.property

private theorem waitSum_glueBlock (m : ℕ) (x : range m → ℝ) (y : ℕ → ℝ) :
    waitSum m (glueBlock m x y) = ∑ i, x i := by
  simpa only [add_zero, waitSum_zero] using waitSum_glueBlock_add m x y 0

private theorem goodSeq_glueBlock (hx : ∀ i, 0 < x i) (hy : GoodSeq y) :
    GoodSeq (glueBlock m x y) := by
  refine ⟨fun i => ?_, fun M => ?_⟩
  · unfold glueBlock
    split
    · exact hx _
    · exact hy.1 _
  · obtain ⟨j, hj⟩ := hy.2 (M - ∑ i, x i)
    refine ⟨m + j, ?_⟩
    rw [Nat.add_assoc, waitSum_glueBlock_add]
    exact sub_lt_iff_lt_add'.mp hj

/-- At the end of a positive block the count is its length and the residual is the tail. -/
private theorem countIn_shiftAfter_block_end (hx : ∀ i, 0 < x i) (hy : GoodSeq y) :
    countIn (∑ i, x i) (glueBlock m x y) = m ∧ shiftAfter (∑ i, x i) (glueBlock m x y) = y := by
  have hpos := (goodSeq_glueBlock hx hy).1
  have hc : countIn (∑ i, x i) (glueBlock m x y) = m := by
    apply countIn_eq_of_mem hpos
    rw [waitSum_succ, waitSum_glueBlock]
    exact ⟨le_rfl, lt_add_of_pos_right _ (hpos m)⟩
  refine ⟨hc, ?_⟩
  rw [shiftAfter_eq_of_count hc]
  funext j
  simp only [waitSum_glueBlock_add, glueBlock_add, add_sub_cancel_left]
  split
  · subst j
    rw [waitSum_succ, waitSum_zero, zero_add]
  · rfl

/-- Once a positive block has been consumed, only the time left after the block matters. -/
private theorem countIn_shiftAfter_glueBlock (hx : ∀ i, 0 < x i) (hy : GoodSeq y)
    {L : ℝ} (hS : ∑ i, x i ≤ L) :
    countIn L (glueBlock m x y) = m + countIn (L - ∑ i, x i) y ∧
      shiftAfter L (glueBlock m x y) = shiftAfter (L - ∑ i, x i) y := by
  have hpos := sum_nonneg (s := univ) fun i _ => (hx i).le
  have hg := goodSeq_glueBlock hx hy
  obtain ⟨hc, hs⟩ := countIn_shiftAfter_block_end hx hy
  have hcount := countIn_add_eq hg hpos (sub_nonneg.mpr hS)
  have hshift := shiftAfter_add hg hpos (sub_nonneg.mpr hS)
  rw [add_sub_cancel, hc, hs] at hcount
  rw [add_sub_cancel, hs] at hshift
  exact ⟨hcount, hshift.symm⟩

/-- Conditional on a fixed positive block, the contribution from counts at least `m` is
zero if the block ends after `L`. Otherwise the additional count is Poisson with parameter
`v * (L - ∑ i, x i)` and the residual waits have rate `v`, independently of that count. -/
theorem lintegral_countIn_shiftAfter_glueBlock {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L)
    (hx : ∀ i, 0 < x i) {Φ : ℕ → (ℕ → ℝ) → ℝ≥0∞} (hΦ : ∀ n, Measurable (Φ n)) :
    ∫⁻ y, (if m ≤ countIn L (glueBlock m x y) then
        Φ (countIn L (glueBlock m x y)) (shiftAfter L (glueBlock m x y)) else 0) ∂expSeqLaw v =
      if ∑ i, x i ≤ L then
        ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(v * (L - ∑ i, x i))) *
          (v * (L - ∑ i, x i)) ^ j / j.factorial) * ∫⁻ z, Φ (m + j) z ∂expSeqLaw v
      else 0 := by
  split_ifs with hS
  · rw [← lintegral_countIn_shiftAfter hv (sub_nonneg.mpr hS)
      (g := fun j => Φ (m + j)) (fun j => hΦ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_goodSeq hv] with y hy
    obtain ⟨hc, hs⟩ := countIn_shiftAfter_glueBlock hx hy hS
    rw [hc, hs, ite_eq_left (Nat.le_add_right _ _)]
  · refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [ae_goodSeq hv] with y hy
    refine ite_eq_right fun h => hS ?_
    have hg := goodSeq_glueBlock hx hy
    have hc := (countIn_eq_iff hg hL _).mp rfl
    rw [← waitSum_glueBlock m x y]
    exact (waitSum_mono_of_nonneg (fun i => (hg.1 i).le) h).trans hc.1

/-- If `m` waits have not yet been consumed, the likelihood splits at the horizon into
one factor for the observed count and one for the remaining waits. -/
theorem prefixLikelihood_eq_mul_shiftAfter {L : ℝ} {W : ℕ → ℝ} (t : ℝ)
    (h : countIn L W < m) :
    prefixLikelihood t (waitSum m W) m = prefixLikelihood t L (countIn L W) *
      prefixLikelihood t (waitSum (m - countIn L W) (shiftAfter L W)) (m - countIn L W) := by
  have hsum : L + waitSum (m - countIn L W) (shiftAfter L W) = waitSum m W := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt h).ne'
    rw [Nat.succ_eq_add_one] at hj
    rw [hj, waitSum_shiftAfter, Nat.add_assoc, ← hj, Nat.add_sub_of_le h.le, add_sub_cancel]
  unfold prefixLikelihood
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_add, hsum, ← pow_add, Nat.add_sub_of_le h.le]

end ProbabilityTheory
