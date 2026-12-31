/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.PoissonTilt

/-!
# The moving component threshold

Between consecutive integer masses every placement has an affine charge. Its slope is the
terminal bonus indicator minus the large-component count. This gives the derivative along
a curve of rates and thresholds without differentiating a moving series. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Filter Topology
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (a b : V) (s : ClockState V E)

open scoped Classical in
private noncomputable def terminalBonus {m : ℕ} (π : Fin m → E) : ℝ :=
  if (s.eqv ⊔ G.conn (occupied π)) a b then 1 else 0

omit [Fintype E] in
private theorem bonus_bounds {m : ℕ} (π : Fin m → E) :
    0 ≤ terminalBonus G a b s π ∧ terminalBonus G a b s π ≤ 1 := by
  unfold terminalBonus
  split <;> simp

private theorem same_masses {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (h : ⌊S⌋₊ = ⌊T⌋₊)
    (k : ℕ) : S < k ↔ T < k := by
  rw [← Nat.floor_lt hS, ← Nat.floor_lt hT, h]

open scoped Classical in
private theorem atomCharge_sub {S T : ℝ} (h : ∀ k : ℕ, S ≤ k ↔ T ≤ k)
    {m : ℕ} (π : Fin m → E) (i : Fin m) :
    atomCharge G s.eqv a b T π i - atomCharge G s.eqv a b S π i =
      -(T - S) * (if (G.members (π i)).Nonempty ∧
        ¬edgeCompHasTerm G s.eqv a b (edgeCompOpen G s.eqv (occupied π) (π i)) ∧
        S ≤ (edgeCompMass G s.eqv π i : ℝ) then 1 / (edgeCompMass G s.eqv π i : ℝ) else 0) := by
  by_cases hi : (G.members (π i)).Nonempty
  · by_cases hb : edgeCompHasTerm G s.eqv a b (edgeCompOpen G s.eqv (occupied π) (π i))
    · simp [atomCharge, hi, hb]
    simp only [atomCharge, hi, hb, ite_true, ite_false, not_false_eq_true, true_and]
    let y := edgeCompMass G s.eqv π i
    have hy : (0 : ℝ) < y := by exact_mod_cast one_le_edgeCompMass G s.eqv π i hi
    by_cases hs : S ≤ y
    · rw [ite_eq_left hs, max_eq_left (sub_nonneg.mpr ((div_le_one hy).mpr ((h y).mp hs))),
        max_eq_left (sub_nonneg.mpr ((div_le_one hy).mpr hs))]
      ring
    · rw [ite_eq_right hs, max_eq_right (sub_nonpos.mpr ((one_le_div hy).mpr
        (lt_of_not_ge (mt (h y).mpr hs)).le)),
        max_eq_right (sub_nonpos.mpr ((one_le_div hy).mpr (lt_of_not_ge hs).le)),
        sub_self, mul_zero]
  · simp [atomCharge, hi]

private theorem totalCharge_sub {S T : ℝ} (h : ∀ k : ℕ, S ≤ k ↔ T ≤ k)
    {m : ℕ} (π : Fin m → E) :
    totalCharge G s.eqv a b T π - totalCharge G s.eqv a b S π =
      (T - S) * (terminalBonus G a b s π - largeNonTermCount G s.eqv a b S π) := by
  classical
  rw [totalCharge, totalCharge, add_sub_add_comm, ← sum_sub_distrib]
  simp_rw [atomCharge_sub G a b s h π]
  rw [← mul_sum, ← largeNonTermCount, terminalBonus]
  split <;> ring

private noncomputable def bonusMean (t : ℝ) : ℝ :=
  markedPoissonExp (fun e => (1 - t) * s.rate e) (fun _ π _ _ => terminalBonus G a b s π)

private theorem bonusMean_bounds (hs : ∀ e, 0 ≤ s.rate e) {t : ℝ} (ht : t ≤ 1) :
    bonusMean G a b s t ∈ Set.Icc (0 : ℝ) 1 := by
  let r := fun e => (1 - t) * s.rate e
  have hr : ∀ e, 0 ≤ r e := fun e => mul_nonneg (sub_nonneg.mpr ht) (hs e)
  refine ⟨markedPoissonExp_nonneg hr fun _ π _ _ => (bonus_bounds G a b s π).1,
    le_trans ?_ (markedPoissonExp_const r 1).le⟩
  exact markedPoissonExp_markFree_mono r hr (C := 1)
    (fun _ π => (bonus_bounds G a b s π).1) (fun _ π => (bonus_bounds G a b s π).2)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)

private theorem chargeG_sub (hs : ∀ e, 0 ≤ s.rate e) {t S T : ℝ} (ht : t ≤ 1)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (h : ∀ k : ℕ, S ≤ k ↔ T ≤ k) :
    chargeG G a b s t T - chargeG G a b s t S =
      1 / s.totalRate * ((T - S) * (bonusMean G a b s t - largeCountN G a b s t S)) := by
  let r := fun e => (1 - t) * s.rate e
  have hr : ∀ e, 0 ≤ r e := fun e => mul_nonneg (sub_nonneg.mpr ht) (hs e)
  have hb := split_summable_poissonTerm hr (G := fun _ π => terminalBonus G a b s π)
    (fun _ π => bonus_bounds G a b s π)
  unfold chargeG bonusMean largeCountN markedPoissonExp
  rw [← mul_sub, ← (summable_poissonTerm_totalCharge G a b s hr hT).tsum_sub
    (summable_poissonTerm_totalCharge G a b s hr hS),
    ← hb.tsum_sub (summable_poissonTerm_largeNonTermCount G a b s hr S)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [split_poissonTerm_free, ← mul_sub, ← sum_sub_distrib, totalCharge_sub G a b s h]
  rw [mul_left_comm (T - S), mul_sum (a := T - S)]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  exact mul_left_comm _ _ _

private theorem differentiable_bonus_sub_count (hs : ∀ e, 0 ≤ s.rate e) (S : ℝ) :
    Differentiable ℝ (fun t => bonusMean G a b s t - largeCountN G a b s t S) := by
  intro t
  have hf := hasDerivAt_markedPoissonExp_scale hs (fun _ π => terminalBonus G a b s π)
    (C₁ := 0) le_rfl zero_le_one (fun m π => by
      rw [abs_of_nonneg (bonus_bounds G a b s π).1, zero_mul, zero_add]
      exact (bonus_bounds G a b s π).2) (1 - t)
  have hg := hasDerivAt_markedPoissonExp_scale hs
    (fun _ π => largeNonTermCount G s.eqv a b S π) zero_le_one (C₂ := 0) le_rfl (fun m π => by
      obtain ⟨ha, hb⟩ := largeNonTermCount_bounds G a b s S m π
      rwa [abs_of_nonneg ha, one_mul, add_zero]) (1 - t)
  exact ((hf.sub hg).comp t ((hasDerivAt_id' t).const_sub 1)).differentiableAt

private theorem eventually_same_threshold {S : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt S x)
    (hp : 0 < S x) (hn : ∀ k : ℕ, S x ≠ k) :
    ∀ᶠ y in 𝓝 x, 0 ≤ S y ∧ ∀ k : ℕ, S x ≤ k ↔ S y ≤ k := by
  let n := ⌊S x⌋₊
  have hl : (n : ℝ) < S x := lt_of_le_of_ne (Nat.floor_le hp.le) (hn n).symm
  filter_upwards [hc (Ioo_mem_nhds hl (Nat.lt_floor_add_one (S x)))] with y hy
  have hy0 := (Nat.cast_nonneg n (α := ℝ)).trans hy.1.le
  have he : ⌊S y⌋₊ = n := (Nat.floor_eq_iff hy0).mpr ⟨hy.1.le, hy.2⟩
  refine ⟨hy0, fun k => ?_⟩
  rw [le_iff_lt_or_eq, or_iff_left (hn k), same_masses hp.le hy0 he.symm]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun heq => ?_⟩
  have hkn : k = n := by rwa [heq, Nat.floor_natCast] at he
  exact hy.1.ne (hkn ▸ heq.symm)

/-- Along a curve of rates and thresholds, only the current large-component count and a
probability in `[0,1]` enter the threshold correction. The fixed-threshold rate derivative
is supplied separately. -/
theorem hasDerivAt_chargeG_curve (hs : ∀ e, 0 ≤ s.rate e) {t S : ℝ → ℝ} {x t' S' d : ℝ}
    (ht : HasDerivAt t t' x) (hS : HasDerivAt S S' x) (ht1 : t x < 1) (hp : 0 < S x)
    (hn : ∀ k : ℕ, S x ≠ k) (hd : HasDerivAt (fun u => chargeG G a b s u (S x)) d (t x)) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y => chargeG G a b s (t y) (S y))
      (d * t' + 1 / s.totalRate * (S' * (p - largeCountN G a b s (t x) (S x)))) x := by
  refine ⟨_, bonusMean_bounds G a b s hs ht1.le, ?_⟩
  have hg := (differentiable_bonus_sub_count G a b s hs (S x) (t x)).hasDerivAt.comp x ht
  have h := (hd.comp x ht).add (((hS.sub_const (S x)).mul hg).const_mul (1 / s.totalRate))
  simp only [sub_self, zero_mul, add_zero, Function.comp_apply] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_same_threshold hS.continuousAt hp hn,
    ht.continuousAt.eventually (gt_mem_nhds ht1)] with y hy hyt
  exact (sub_eq_iff_eq_add'.mp (chargeG_sub G a b s hs (le_of_lt hyt) hp.le hy.1 hy.2))

/-- The large-component count is measurable even at integer thresholds. -/
theorem measurable_largeCountN {t S : ℝ → ℝ} (ht : Measurable t) (hS : Measurable S) :
    Measurable fun x => largeCountN G a b s (t x) (S x) := by
  unfold largeCountN markedPoissonExp
  refine Measurable.tsum fun m => ?_
  simp_rw [split_poissonTerm_free]
  refine Measurable.mul (by fun_prop) (Finset.measurable_sum _ fun π _ =>
    Measurable.mul (by fun_prop) ?_)
  unfold largeNonTermCount
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_le hS measurable_const))

end Percolation.Influence.HyperedgeClock
