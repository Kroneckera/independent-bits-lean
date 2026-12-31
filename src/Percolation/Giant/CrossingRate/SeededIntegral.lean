/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.SeededCluster
public import Percolation.Giant.CrossingRate.ScanBracket

/-!
# Averaging the integrated score of a seeded cluster

A uniform bound permits termwise integration of the seeded expectation. Applying the
seeded count identity at thinning parameters `t` and `0` turns a change in cluster counts
into a score. A pointwise estimate for its integral then passes to the expected count,
with a correction for the mean likelihood on a longer interval. See `GUIDE.md` §8.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Set

namespace Percolation.CrossingRate

variable {E : Type*} [Fintype E] {r : E → ℝ}

private noncomputable def seedWeight (r : E → ℝ) (k : E → ℕ) (e : E) : ℝ :=
  (∑ f, r f)⁻¹ * (r e * poissonWeight 1 r k)

private theorem seedWeight_nonneg (hr : ∀ e, 0 ≤ r e) (k : E → ℕ) (e : E) :
    0 ≤ seedWeight r k e :=
  mul_nonneg (inv_nonneg.mpr (sum_nonneg fun f _ => hr f))
    (mul_nonneg (hr e) (poissonWeight_nonneg zero_le_one hr k))

private theorem hasSum_seededExp (hr : ∀ e, 0 ≤ r e) {F : E → (E → ℕ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hF : ∀ e k, |F e k| ≤ C) :
    HasSum (fun k => ∑ e, seedWeight r k e * F e k) (seededExp r F) := by
  have hs (e : E) : HasSum (fun k => r e * (poissonWeight 1 r k * F e k))
      (r e * poissonExp 1 r (F e)) :=
    (summable_poissonWeight_mul_of_polyGrowth zero_le_one hr
      (polyGrowth_of_bdd hC (hF e))).hasSum.mul_left _
  refine ((hasSum_sum (s := univ) fun e _ => hs e).mul_left (∑ e, r e)⁻¹).congr_fun fun k => ?_
  simp only [seedWeight, mul_sum, mul_assoc]

private theorem hasSum_seedWeight (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) :
    HasSum (fun k => ∑ e, seedWeight r k e) 1 := by
  simpa only [seededExp, poissonExp_const, mul_one, inv_mul_cancel₀ hM.ne'] using
    hasSum_seededExp hr (F := fun _ _ => 1) zero_le_one (fun _ _ => abs_one.le)

private theorem hasSum_integral_seededExp (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e)
    {a b C : ℝ} (hab : a ≤ b) {F : ℝ → E → (E → ℕ) → ℝ} (hm : ∀ e k, Measurable fun L => F L e k)
    (hC : 0 ≤ C) (hb : ∀ L ∈ Icc a b, ∀ e k, |F L e k| ≤ C) :
    HasSum (fun k => ∑ e, seedWeight r k e * ∫ L in a..b, F L e k)
      (∫ L in a..b, seededExp r (F L)) := by
  let W (k : E → ℕ) (L : ℝ) := ∑ e, seedWeight r k e * F L e k
  have hsub : uIoc a b ⊆ Icc a b := by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  have hs := (hasSum_seedWeight hr hM).mul_right C
  have hd (k : E → ℕ) (L : ℝ) (hL : L ∈ uIoc a b) :
      ‖W k L‖ ≤ (∑ e, seedWeight r k e) * C := by
    rw [Real.norm_eq_abs, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    rw [abs_mul, abs_of_nonneg (seedWeight_nonneg hr k e)]
    exact mul_le_mul_of_nonneg_left (hb L (hsub hL) e k) (seedWeight_nonneg hr k e)
  have hsum : HasSum (fun k => ∫ L in a..b, W k L) (∫ L in a..b, seededExp r (F L)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (∑ e, seedWeight r k e) * C) (fun k => ?_)
      (fun k => ae_of_all _ fun L hL => hd k L hL) (ae_of_all _ fun _ _ => hs.summable)
      intervalIntegrable_const (ae_of_all _ fun L hL => hasSum_seededExp hr hC (hb L (hsub hL)))
    exact (Finset.measurable_sum _ fun e _ => (hm e k).const_mul _).aestronglyMeasurable
  refine hsum.congr_fun fun k => ?_
  have hi (e : E) : IntervalIntegrable (fun L => F L e k) volume a b := by
    refine (intervalIntegrable_const (c := C)).mono_fun' (hm e k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with L hL
    rw [Real.norm_eq_abs]
    exact hb L (hsub hL) e k
  unfold W
  rw [intervalIntegral.integral_finsetSum (fun e _ => (hi e).const_mul (seedWeight r k e))]
  exact sum_congr rfl fun e _ => (intervalIntegral.integral_const_mul _ _).symm

private theorem likelihood_bound {t I M : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hI : I ≤ M) (y : ℕ) : |compLikelihood t I y| ≤ exp M :=
  (abs_compLikelihood_le ht.1 ht.2 hI y).trans
    (exp_le_exp.mpr (mul_le_of_le_one_left hM ht.2))

private noncomputable def score (h t I : ℝ) (y : ℕ) : ℝ :=
  if h ≤ t * √(y : ℝ) then 2 * (compLikelihood t I y - 1) / (t ^ 2 * (y : ℝ)) else 0

private theorem score_bound {h t I M : ℝ} (hh : 0 < h) (ht : t ∈ Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hI : I ≤ M) (y : ℕ) : |score h t I y| ≤ 2 * (exp M + 1) / h ^ 2 := by
  unfold score
  split
  · next hc =>
      have hd := pow_le_pow_left₀ hh.le hc 2
      rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)] at hd
      rw [abs_div, abs_of_pos ((sq_pos_of_pos hh).trans_le hd), abs_mul, abs_of_pos two_pos]
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        (sq_pos_of_pos hh) hd
      exact (abs_sub _ _).trans (add_le_add (likelihood_bound ht hM hI y) abs_one.le)
  · rw [abs_zero]; positivity

private theorem score_eq {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (I : ℝ) (y : ℕ) :
    let f (u : ℝ) := if h ^ 2 / t ^ 2 ≤ (y : ℝ) then compLikelihood u I y / y else 0
    score h t I y = 2 / t ^ 2 * (f t - f 0) := by
  have he : h ≤ t * √(y : ℝ) ↔ h ^ 2 / t ^ 2 ≤ (y : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos ht), ← sq_le_sq₀ hh.le (by positivity), mul_pow,
      sq_sqrt (Nat.cast_nonneg _), mul_comm (y : ℝ)]
  simp only [score, he, compLikelihood_zero]
  split <;> simp only [div_sub_div_same, div_mul_div_comm, sub_self, mul_zero]

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] {G : Network V E}

private theorem seededExp_score (hne : ∀ e, (G.members e).Nonempty) (hr : ∀ e, 0 ≤ r e)
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (ht' : t ≤ 1) :
    seededExp r (fun e k => score h t (seededRate G r e k) (seededAtoms G e k)) =
      2 / t ^ 2 * (largeClusterCount G r (1 - t) (h ^ 2 / t ^ 2) -
        largeClusterCount G r 1 (h ^ 2 / t ^ 2)) / (∑ e, r e) := by
  let s := h ^ 2 / t ^ 2
  have hs : 0 < s := by unfold s; positivity
  have hM : 0 ≤ ∑ e, r e := sum_nonneg fun e _ => hr e
  let F (u : ℝ) (e : E) (k : E → ℕ) := if s ≤ (seededAtoms G e k : ℝ) then
    compLikelihood u (seededRate G r e k) (seededAtoms G e k) / (seededAtoms G e k : ℝ) else 0
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasSum (fun k => ∑ e, seedWeight r k e * F u e k)
        ((∑ e, r e)⁻¹ * largeClusterCount G r (1 - u) s) := by
    rw [largeClusterCount_eq_seededExp G hne hr hu.1 hu.2 hs]
    refine hasSum_seededExp hr (C := exp (∑ e, r e) / s) (by positivity) fun e k => ?_
    unfold F
    split
    · next hy =>
        rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (seededAtoms G e k) : (0 : ℝ) ≤ _)]
        exact div_le_div₀ (exp_pos _).le
          (likelihood_bound hu hM (seededRate_mem G hr e k).2 _) hs hy
    · rw [abs_zero]; positivity
  have h₀ := hF 0 ⟨le_rfl, zero_le_one⟩
  rw [sub_zero] at h₀
  have hc := ((hF t ⟨ht.le, ht'⟩).sub h₀).mul_left (2 / t ^ 2)
  have hb := hasSum_seededExp hr (F := fun e k => score h t (seededRate G r e k)
      (seededAtoms G e k)) (C := 2 * (exp (∑ e, r e) + 1) / h ^ 2) (by positivity)
    (fun e k => score_bound hh ⟨ht.le, ht'⟩ hM (seededRate_mem G hr e k).2 _)
  refine (hb.unique (hc.congr_fun ?_)).trans ?_
  · intro k
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [score_eq hh ht, mul_left_comm]
    simp only [F, s, mul_sub]
  · unfold s
    ring

private theorem seededAtoms_pos (G : Network V E) {e : E} (he : (G.members e).Nonempty)
    (k : E → ℕ) : 0 < seededAtoms G e k := by
  rw [seededAtoms_eq_sum G he k _ rfl]
  · exact Nat.succ_pos _
  · exact mem_incEdges.mpr (not_disjoint_iff.mpr
      ⟨he.choose, he.choose_spec, (mem_clusterSet_eq G _ _ _).mpr rfl⟩)

omit [DecidableEq E] in
/-- A uniform integrated score estimate for one seeded cluster implies the corresponding
estimate for the change in large-cluster counts. The additional likelihood costs at most
its coefficient times the length of the integration interval. -/
theorem integral_largeClusterCount_le_of_score (hne : ∀ e, (G.members e).Nonempty)
    (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) {h a b d c C : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hab : a ≤ b) (hd : 0 ≤ d) (hdb : d ≤ b) (hc : 0 ≤ c)
    (hscore : ∀ (I : ℝ) (y : ℕ), 0 < y →
      (∫ L in a..b, if h ≤ exp (-L) * √(y : ℝ) then
          2 * (compLikelihood (exp (-L)) I y - 1) / (exp (-L) ^ 2 * (y : ℝ)) else 0) -
        c * (∫ L in d..b, compLikelihood (exp (-L)) I y) ≤ C) :
    (∫ L in a..b, 2 / exp (-L) ^ 2 * (largeClusterCount G r (1 - exp (-L)) (h ^ 2 / exp (-L) ^ 2) -
      largeClusterCount G r 1 (h ^ 2 / exp (-L) ^ 2)) / (∑ e, r e)) ≤ C + c * (b - d) := by
  classical
  let S (L : ℝ) (e : E) (k : E → ℕ) := score h (exp (-L)) (seededRate G r e k) (seededAtoms G e k)
  let T (L : ℝ) (e : E) (k : E → ℕ) :=
    compLikelihood (exp (-L)) (seededRate G r e k) (seededAtoms G e k)
  have ht {L : ℝ} (hL : 0 ≤ L) : exp (-L) ∈ Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hL)⟩
  have hm (e : E) (k : E → ℕ) : Measurable fun L => S L e k := by
    refine Measurable.ite (measurableSet_le measurable_const (by fun_prop)) ?_ measurable_const
    unfold compLikelihood
    fun_prop
  have hS := hasSum_integral_seededExp hr hM hab (F := S) hm
    (C := 2 * (exp (∑ e, r e) + 1) / h ^ 2) (by positivity) fun L hL e k =>
      score_bound hh (ht (ha.trans hL.1)) hM.le (seededRate_mem G hr e k).2 _
  have hT := hasSum_integral_seededExp hr hM hdb (F := T)
    (fun e k => by unfold T compLikelihood; fun_prop) (exp_pos (∑ e, r e)).le fun L hL e k =>
      likelihood_bound (ht (hd.trans hL.1)) hM.le (seededRate_mem G hr e k).2 _
  have hle : (∫ L in a..b, seededExp r (S L)) ≤ C + c * ∫ L in d..b, seededExp r (T L) := by
    rw [← sub_le_iff_le_add, ← one_mul C]
    refine hasSum_le (fun k => ?_) (hS.sub (hT.mul_left c)) ((hasSum_seedWeight hr hM).mul_right C)
    rw [mul_sum, ← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun e _ => ?_
    rw [mul_left_comm c, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hscore _ _ (seededAtoms_pos G (hne e) k))
      (seedWeight_nonneg hr k e)
  refine le_trans (le_of_eq ?_) (hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)))
  · refine intervalIntegral.integral_congr fun L hL => ?_
    rw [uIcc_of_le hab] at hL
    exact (seededExp_score hne hr hh (exp_pos _) (ht (ha.trans hL.1)).2).symm
  · have he : (∫ L in d..b, seededExp r (T L)) = ∫ L in d..b, 1 - exp (-L) := by
      refine intervalIntegral.integral_congr fun L hL => ?_
      rw [uIcc_of_le hdb] at hL
      exact seededExp_compLikelihood G hne hr hM (exp_pos _).le (ht (hd.trans hL.1)).2
    rw [he]
    refine (intervalIntegral.integral_mono_on hdb
      ((by fun_prop : Continuous fun L : ℝ => 1 - exp (-L)).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ)))
      (fun L _ => sub_le_self _ (exp_pos _).le)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

end Percolation.CrossingRate
