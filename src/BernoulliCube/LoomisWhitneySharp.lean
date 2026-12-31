/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.GeneratedEvent
public import BernoulliCube.OpenWeight
public import BernoulliCube.Tools.Analysis.ExpBounds
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# The constant in the Loomis–Whitney inequality for equal events is best possible

Outline: `GUIDE.md` §15.

For an increasing event `A` other than the sure event, `Z(A^{□(k+1)}) ^ k` is at most
`k! / (k + 1) ^ k * Z(A^{□k}) ^ (k + 1)` (`BernoulliCube.LoomisWhitney`). No smaller constant works
for all `A` and all weights (`exists_lt_openWeight_boxPow`).

The example is the event that some coordinate is open, on `n` coordinates of weight `1 / n ^ 2`. Its
`k` copies occur disjointly when at least `k` coordinates are open (`boxPow_exists_open`). With
`θ = 1 / n`, the generating function of this event is at most `θ ^ k / k! * exp θ`
(`Real.sum_choose_mul_pow_le`), and at least its first term `n.choose k * (θ / n) ^ k`, which is
asymptotic to `θ ^ k / k!`. Hence the quotient of the two sides tends to
`(k!) ^ (k + 1) / ((k + 1)!) ^ k = k! / (k + 1) ^ k` as `n → ∞`.
-/

@[expose] public section

open Filter Finset
open scoped Nat Topology

namespace BernoulliCube

variable {ι : Type*}

/-- The disjoint occurrence of `k` copies of the event "some coordinate is open" is the event that
at least `k` coordinates are open. -/
theorem boxPow_exists_open [Fintype ι] (k : ℕ) :
    boxPow {x : ι → Bool | ∃ i, x i} k = {x | k ≤ #{i | x i}} := by
  have h : {x : ι → Bool | ∃ i, x i} = generatedEvent fun i => {i} := by
    ext x
    simp [mem_generatedEvent]
  ext x
  simp only [h, mem_boxPow_generatedEvent, disjoint_singleton, mem_singleton, forall_eq,
    Set.mem_ofPred_eq, le_card_iff_exists_injective, mem_filter_univ]
  exact exists_congr fun g => and_congr_left' Function.injective_iff_pairwise_ne.symm

/-- The generating function, at equal weights, of the event that at least `k` coordinates are
open. -/
theorem openWeight_setOf_le_card [Fintype ι] [DecidableEq ι] (a : ℝ) (k : ℕ) :
    openWeight (fun _ : ι => a) {x | k ≤ #{i | x i}} =
      ∑ m ∈ Icc k (Fintype.card ι), (Fintype.card ι).choose m * a ^ m := by
  have h : openWeight (fun _ : ι => a) {x | k ≤ #{i | x i}} =
      ∑ U ∈ (univ : Finset ι).powerset, if k ≤ #U then a ^ #U else 0 := by
    rw [openWeight_eq_sum_finset, sum_filter, powerset_univ]
    exact sum_congr rfl fun U _ => by simp
  rw [h, sum_powerset_apply_card fun m => if k ≤ m then a ^ m else 0, card_univ]
  simp only [nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_congr (ext fun m => ?_) fun _ _ => rfl
  rw [mem_filter, mem_range, mem_Icc]
  lia

/-- For `c` below `k! / (k + 1) ^ k`, some `n ≥ 1` separates the two sides of the limit used in
`exists_lt_openWeight_boxPow`. -/
theorem exists_mul_exp_lt_choose_pow (k : ℕ) {c : ℝ} (hc : c < k ! / (k + 1 : ℝ) ^ k) :
    ∃ n : ℕ, 0 < n ∧ c * Real.exp ((k + 1) * (n : ℝ)⁻¹) / (k ! : ℝ) ^ (k + 1) <
      (n.choose (k + 1) * (n : ℝ)⁻¹ ^ (k + 1)) ^ k := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn =>
      (mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn)).symm
  have hright := (ProbabilityTheory.tendsto_choose_mul_pow_atTop (k + 1) hr).pow k
  have hleft : Tendsto (fun n : ℕ => c * Real.exp ((k + 1) * (n : ℝ)⁻¹) / (k ! : ℝ) ^ (k + 1))
      atTop (𝓝 (c * Real.exp ((k + 1) * 0) / (k ! : ℝ) ^ (k + 1))) :=
    (((Real.continuous_exp.tendsto _).comp
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul _)).const_mul c).div_const _
  have hlt : c * Real.exp ((k + 1) * 0) / (k ! : ℝ) ^ (k + 1) <
      ((1 : ℝ) ^ (k + 1) / (k + 1)!) ^ k := by
    rw [mul_zero, Real.exp_zero, mul_one, one_pow, one_div_pow, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_pow,
      ← mul_assoc, pow_succ' (k ! : ℝ)]
    exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).1 hc) (by positivity)
  exact ((eventually_gt_atTop 0).and (hleft.eventually_lt hright hlt)).exists

/-- The constant `k! / (k + 1) ^ k` in the sharp Loomis–Whitney inequality for equal events cannot
be lowered. -/
theorem exists_lt_openWeight_boxPow (k : ℕ) {c : ℝ} (hc : c < k ! / (k + 1 : ℝ) ^ k) :
    ∃ (n : ℕ) (l : Fin n → ℝ) (A : Set (Fin n → Bool)), (∀ i, 0 ≤ l i) ∧ IsUpperSet A ∧
      A ≠ Set.univ ∧ c * openWeight l (boxPow A k) ^ (k + 1) <
        openWeight l (boxPow A (k + 1)) ^ k := by
  obtain ⟨n, hn, h⟩ := exists_mul_exp_lt_choose_pow k (max_lt hc (by positivity : (0 : ℝ) < _))
  set a : ℝ := (n : ℝ)⁻¹ ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  have hna : n * a = (n : ℝ)⁻¹ := by
    rw [ha, sq, mul_inv_cancel_left₀ (by positivity)]
  have hle : openWeight (fun _ : Fin n => a) (boxPow {x | ∃ i, x i} k) ≤
      (n : ℝ)⁻¹ ^ k / k ! * Real.exp (n : ℝ)⁻¹ := by
    rw [boxPow_exists_open, openWeight_setOf_le_card, Fintype.card_fin]
    simpa only [hna] using Real.sum_choose_mul_pow_le ha0 n k
  have hge : n.choose (k + 1) * a ^ (k + 1) ≤
      openWeight (fun _ : Fin n => a) (boxPow {x | ∃ i, x i} (k + 1)) := by
    rw [boxPow_exists_open, openWeight_setOf_le_card, Fintype.card_fin]
    rcases le_or_gt (k + 1) n with hk | hk
    · exact single_le_sum (f := fun m => (n.choose m : ℝ) * a ^ m) (fun m _ => by positivity)
        (left_mem_Icc.2 hk)
    · simp [Nat.choose_eq_zero_of_lt hk, hk]
  refine ⟨n, fun _ => a, {x | ∃ i, x i}, fun _ => ha0,
    fun x y hxy ⟨i, hi⟩ => ⟨i, hxy i hi⟩, fun h => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.ge (Set.mem_univ fun _ => false)
    exact Bool.false_ne_true hi
  calc c * openWeight (fun _ : Fin n => a) (boxPow {x | ∃ i, x i} k) ^ (k + 1)
      ≤ max c 0 * ((n : ℝ)⁻¹ ^ k / k ! * Real.exp (n : ℝ)⁻¹) ^ (k + 1) := by
        have h0 := openWeight_nonneg (fun _ : Fin n => ha0) (boxPow {x | ∃ i, x i} k)
        gcongr
        exact le_max_left c 0
    _ = ((n : ℝ)⁻¹ ^ (k + 1)) ^ k *
          (max c 0 * Real.exp ((k + 1) * (n : ℝ)⁻¹) / (k ! : ℝ) ^ (k + 1)) := by
        rw [mul_pow, div_pow, ← Real.exp_natCast_mul, Nat.cast_succ, pow_right_comm]
        ring
    _ < ((n : ℝ)⁻¹ ^ (k + 1)) ^ k * (n.choose (k + 1) * (n : ℝ)⁻¹ ^ (k + 1)) ^ k := by gcongr
    _ = (n.choose (k + 1) * a ^ (k + 1)) ^ k := by
        rw [← mul_pow, ha, pow_right_comm _ 2, sq, mul_left_comm]
    _ ≤ _ := by gcongr

end BernoulliCube
