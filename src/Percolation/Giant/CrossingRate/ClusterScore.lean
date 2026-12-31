/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms
public import Percolation.Giant.CrossingRate.ScanBracket
public import Percolation.Giant.CrossingRate.ScoreTail
public import Percolation.Giant.CrossingRate.SeededCluster

/-!
# The second score of empty and occupied clusters

Divide the second score by the cluster atom count before applying the seeded-cluster
identity. On the support of the cutoff the resulting test is uniformly bounded, and the
part above `26` is controlled by the stopped score of the exponential scan. This gives
an upper bound for the normalized second score with the isolates separated out.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Clusters without atoms -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*}

private theorem poissonExp_zero_intensity [Fintype E] (r : E → ℝ) (f : (E → ℕ) → ℝ) :
    poissonExp 0 r f = f 0 := by
  rw [poissonExp_def, tsum_eq_single 0]
  · simp [poissonWeight]
  · intro k hk
    obtain ⟨e, he⟩ := Function.ne_iff.mp hk
    have h : poissonWeight 0 r k = 0 := by
      refine prod_eq_zero (mem_univ e) ?_
      change k e ≠ 0 at he
      rw [zero_mul, zero_pow he, mul_zero, zero_div]
    rw [h, zero_mul]

variable [Fintype V]

open Classical in
private theorem sum_clusters_zero (G : Network V E) (F : Finset V → ℝ) :
    ∑ q : Quotient (G.conn (openOfCount 0)), F (clusterSet G 0 q) = ∑ x : V, F {x} := by
  have hbot : G.conn (openOfCount 0) = ⊥ := by
    rw [show openOfCount (0 : E → ℕ) = fun _ => false by ext; simp [openOfCount]]
    exact G.conn_false
  symm
  refine sum_bij (fun x _ => ⟦x⟧) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro x _ y _ h
    have hxy := Quotient.exact h
    rw [hbot] at hxy
    exact hxy
  · intro q _
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact ⟨x, mem_univ _, hx⟩
  · intro x _
    congr 1
    ext y
    rw [mem_singleton, mem_clusterSet_iff, hbot]
    exact eq_comm

variable [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

open Classical in
/-- At intensity one a cluster without atoms contributes the value on a singleton,
weighted by the probability that all edges meeting that vertex are empty. -/
theorem poissonExp_isolates_eq (G : Network V E) (hr : ∀ e, 0 ≤ r e) (F : Finset V → ℝ) :
    poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      if clusterAtoms G k q = 0 then F (clusterSet G k q) else 0) =
      ∑ x : V, Real.exp (-(∑ e ∈ incEdges G {x}, r e)) * F {x} := by
  let w (A : Finset V) := Real.exp (-(∑ e ∈ incEdges G A, r e)) * F A
  have h := poissonExp_sum_clusters_scale_of_polyGrowth G hr zero_le_one le_rfl
    (φ := fun A _ => w A) (fun A => polyGrowth_clusterTerm G A (d := 0)
      (abs_nonneg (w A)) fun _ => by rw [pow_zero, mul_one])
  rw [sub_self, poissonExp_zero_intensity, sum_clusters_zero G w] at h
  refine Eq.trans ?_ h.symm
  refine congrArg (poissonExp 1 r) (funext fun k => sum_congr rfl fun q _ => ?_)
  rw [compLikelihood, one_mul, sub_self]
  split_ifs with hy
  · unfold w
    rw [hy, pow_zero, mul_one, ← mul_assoc, clusterRate, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  · rw [zero_pow hy, mul_zero, zero_mul]

/-- Counting incidences by edge counts the rate of each edge once per member. -/
theorem sum_singleton_incEdges (G : Network V E) (r : E → ℝ) :
    ∑ x : V, ∑ e ∈ incEdges G {x}, r e = ∑ e, ((G.members e).card : ℝ) * r e := by
  simp only [incEdges, sum_filter, disjoint_singleton_right, not_not]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

open Classical in
/-- The contribution of clusters with no atoms to the second score is at most `2M / e`
for a bond network of total rate `M`. Loops and zero edge rates are allowed. -/
theorem poissonExp_isolates_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) :
    poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      if clusterAtoms G k q = 0 then clusterRate G r k q ^ 2 else 0) ≤
      2 * (∑ e, r e) / Real.exp 1 := by
  let J (A : Finset V) := ∑ e ∈ incEdges G A, r e
  have hJ (A : Finset V) : Real.exp (-J A) * J A ^ 2 ≤ J A / Real.exp 1 := by
    have h0 : 0 ≤ J A := sum_nonneg fun e _ => hr e
    rw [mul_comm, sq, mul_assoc, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.mul_exp_neg_le_exp_neg_one _) h0
  refine (poissonExp_isolates_eq G hr (fun A => J A ^ 2)).le.trans ?_
  refine (sum_le_sum fun x _ => hJ {x}).trans ?_
  rw [← sum_div, show ∑ x : V, J {x} = _ from sum_singleton_incEdges G r, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun e _ => ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG e) (hr e)

end Percolation.CrossingRate

/-! ### The second score of clusters containing atoms -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

private noncomputable def scoreExcess (s I : ℝ) (y : ℕ) : ℝ :=
  if (y : ℝ) ≤ s then max ((|I - (y : ℝ)| / √(y : ℝ)) ^ 2 - 27) 0 else 0

private noncomputable def nonIsoIntegrand (s I : ℝ) (y : ℕ) : ℝ :=
  max (1 - (y : ℝ) / s) 0 * ((I - (y : ℝ)) ^ 2 - (y : ℝ)) / (y : ℝ)

private theorem scoreExcess_nonneg (s I : ℝ) (y : ℕ) : 0 ≤ scoreExcess s I y := by
  unfold scoreExcess
  split
  · exact le_max_right _ _
  · exact le_rfl

private theorem scoreExcess_le {s M I : ℝ} (hI : I ∈ Set.Icc 0 M) (y : ℕ) :
    scoreExcess s I y ≤ (M + s) ^ 2 := by
  unfold scoreExcess
  split_ifs with hs
  · refine max_le (le_trans (sub_le_self _ (by norm_num)) ?_) (sq_nonneg _)
    rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · rw [Nat.cast_zero, div_zero]
      exact sq_nonneg _
    refine (div_le_self (sq_nonneg _) (by exact_mod_cast hy)).trans ?_
    have hb : |I - (y : ℝ)| ≤ M + s := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hI.1, abs_of_nonneg (Nat.cast_nonneg _)]
      exact add_le_add hI.2 hs
    rw [← sq_abs (I - (y : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) hb _
  · exact sq_nonneg _

/-- For a positive count, dividing by the count replaces the score by `Z² - 1`.
The cutoff is a contraction, and the excess above `27` controls both signs. -/
private theorem nonIso_integrand_abs_le {s : ℝ} (hs : 0 < s) (I : ℝ) (y : ℕ) :
    |nonIsoIntegrand s I y| ≤ 26 + scoreExcess s I y := by
  have h0 := add_nonneg (by norm_num : (0 : ℝ) ≤ 26) (scoreExcess_nonneg s I y)
  unfold nonIsoIntegrand
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rw [Nat.cast_zero, div_zero, abs_zero]
    exact h0
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  by_cases hys : (y : ℝ) ≤ s
  · have hg : max (1 - (y : ℝ) / s) 0 ≤ 1 :=
      max_le (sub_le_self _ (div_nonneg hy'.le hs.le)) zero_le_one
    rw [mul_div_assoc, sub_div, div_self hy'.ne', abs_mul, abs_of_nonneg (le_max_right _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) hg).trans ?_
    rw [scoreExcess, ite_eq_left hys, div_pow, sq_abs, Real.sq_sqrt hy'.le]
    have hz := div_nonneg (sq_nonneg (I - (y : ℝ))) hy'.le
    rw [abs_le]
    exact ⟨by linarith only [hz, le_max_right ((I - (y : ℝ)) ^ 2 / y - 27) 0],
      by linarith only [le_max_left ((I - (y : ℝ)) ^ 2 / y - 27) 0]⟩
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div hs).mpr (lt_of_not_ge hys).le)),
      zero_mul, zero_div, abs_zero]
    exact h0

private theorem nonIso_integrand_bounded {s M I : ℝ} (hs : 0 < s) (hI : I ∈ Set.Icc 0 M)
    (y : ℕ) : |nonIsoIntegrand s I y| ≤ 26 + (M + s) ^ 2 :=
  (nonIso_integrand_abs_le hs I y).trans (add_le_add le_rfl (scoreExcess_le hI y))

private theorem measurable_scoreExcess (s : ℝ) :
    Measurable (Function.uncurry fun I y => ENNReal.ofReal (scoreExcess s I y)) := by
  have hy : Measurable fun p : ℝ × ℕ => (p.2 : ℝ) := measurable_from_nat.comp measurable_snd
  have hz : Measurable fun p : ℝ × ℕ => |p.1 - (p.2 : ℝ)| / √(p.2 : ℝ) :=
    (continuous_abs.measurable.comp (measurable_fst.sub hy)).div hy.sqrt
  exact (Measurable.ite (measurableSet_le hy (measurable_const (a := s)))
    (((hz.pow_const 2).sub measurable_const).max measurable_const) measurable_const).ennreal_ofReal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {r : E → ℝ}

open Classical in
/-- Splitting off zero counts makes the remaining summand an atom count times a bounded
function. This is exactly the size bias in the seeded-cluster formula. -/
private theorem poissonExp_trunc_score_eq (hne : ∀ e, (G.members e).Nonempty) (hr : ∀ e, 0 ≤ r e)
    {s : ℝ} (hs : 0 < s) :
    let g (y : ℕ) := max (1 - (y : ℝ) / s) 0
    (∑ e, r e)⁻¹ * poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      g (clusterAtoms G k q) *
        ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 - (clusterAtoms G k q : ℝ))) =
      seededExp r (fun e k => nonIsoIntegrand s (seededRate G r e k) (seededAtoms G e k)) +
      (∑ e, r e)⁻¹ * poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        if clusterAtoms G k q = 0 then clusterRate G r k q ^ 2 else 0) := by
  intro g
  let J (A : Finset V) := ∑ e ∈ incEdges G A, r e
  let B := 26 + ((∑ e, r e) + s) ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ (A : Finset V) : J A ∈ Set.Icc 0 (∑ e, r e) :=
    ⟨sum_nonneg fun e _ => hr e, sum_le_univ_sum_of_nonneg hr⟩
  have hn := polyGrowth_sum_clusters G (φ := fun A y => (y : ℝ) * nonIsoIntegrand s (J A) y)
    fun A => polyGrowth_clusterTerm G A (d := 1) hB fun y => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_one, mul_comm B]
      exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (nonIso_integrand_bounded hs (hJ A) y) (abs_nonneg _) (by positivity)
  have hi := polyGrowth_sum_clusters G (φ := fun A y => if y = 0 then J A ^ 2 else 0)
    fun A => polyGrowth_clusterTerm G A (d := 0) (sq_nonneg (J A)) fun y => by
      rw [pow_zero, mul_one]
      split
      · exact (abs_of_nonneg (sq_nonneg _)).le
      · rw [abs_zero]; exact sq_nonneg _
  rw [seededExp_eq_sum_clusters G hne hr (Φ := nonIsoIntegrand s) hB
    (fun _ hI => nonIso_integrand_bounded hs hI), ← mul_add]
  congr 1
  refine Eq.trans ?_ (poissonExp_add zero_le_one hr hn hi)
  refine congrArg (poissonExp 1 r) (funext fun k => ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hy : clusterAtoms G k q = 0
  · simp only [hy, Nat.cast_zero, zero_mul, zero_add, ↓reduceIte, g, zero_div, sub_zero,
      max_eq_left zero_le_one, one_mul, clusterRate]
  · rw [ite_eq_right hy, add_zero, nonIsoIntegrand, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hy)]

/-- Transfer the scan bound to each possible seed before averaging with the edge rates. -/
private theorem seededExp_nonIso_le (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) :
    seededExp r (fun e k => nonIsoIntegrand (Real.exp 60030) (seededRate G r e k)
      (seededAtoms G e k)) ≤ 26 + 3.87 := by
  let s := Real.exp 60030
  let M := ∑ e, r e
  have hs : 0 < s := Real.exp_pos _
  have hr0 (e : E) := (hr e).le
  let ψ (e : E) (k : E → ℕ) := scoreExcess s (seededRate G r e k) (seededAtoms G e k)
  let Φ (e : E) (k : E → ℕ) := nonIsoIntegrand s (seededRate G r e k) (seededAtoms G e k)
  have hψ (e : E) : PolyGrowth (ψ e) := by
    refine polyGrowth_of_bdd (sq_nonneg (M + s)) fun k => ?_
    rw [abs_of_nonneg (show 0 ≤ ψ e k from scoreExcess_nonneg _ _ _)]
    exact scoreExcess_le (seededRate_mem G hr0 e k) _
  obtain ⟨I, y, hI, hy, hbr, hlaw⟩ := exists_seeded_scan_coupling G hG hG2 hr
  have hscore (e : E) : poissonExp 1 r (ψ e) ≤ 3.87 := by
    have hw (k : E → ℕ) := poissonWeight_nonneg zero_le_one hr0 k
    have hsum := summable_poissonWeight_mul_of_polyGrowth zero_le_one hr0 (hψ e)
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
    rw [poissonExp_def, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (hw k) (scoreExcess_nonneg _ _ _)) hsum]
    refine le_trans (le_of_eq ?_) (lintegral_bracketed_score_excess_le (hI e) (hy e) (hbr e))
    refine Eq.trans ?_ (hlaw e (fun i n => ENNReal.ofReal (scoreExcess s i n))
      (measurable_scoreExcess s)).symm
    exact tsum_congr fun k => ENNReal.ofReal_mul (hw k)
  have hedge (e : E) : poissonExp 1 r (Φ e) ≤ 26 + 3.87 := by
    have hΦ : PolyGrowth (Φ e) := polyGrowth_of_bdd
      (by positivity : 0 ≤ 26 + (M + s) ^ 2) fun k =>
        nonIso_integrand_bounded hs (seededRate_mem G hr0 e k) _
    have hc : PolyGrowth (fun _ : E → ℕ => (26 : ℝ)) :=
      polyGrowth_of_bdd (abs_nonneg 26) fun _ => le_rfl
    refine (poissonExp_mono zero_le_one hr0 hΦ (hc.add (hψ e)) fun k =>
      (le_abs_self _).trans (nonIso_integrand_abs_le hs _ _)).trans ?_
    rw [poissonExp_add zero_le_one hr0 hc (hψ e), poissonExp_const]
    exact add_le_add le_rfl (hscore e)
  unfold seededExp
  rw [inv_mul_le_iff₀ hM, sum_mul]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hedge e) (hr0 e)

omit [DecidableEq E] in
open Classical in
/-- In the normalized truncated score, the part from clusters containing atoms is at most
`26 + 3.87`. The remaining term involves only clusters with no atoms. -/
theorem poissonExp_score_le_add_isolates (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) :
    let g (y : ℕ) := max (1 - (y : ℝ) / Real.exp 60030) 0
    (∑ e, r e)⁻¹ * poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      g (clusterAtoms G k q) *
        ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 - (clusterAtoms G k q : ℝ))) ≤
      26 + 3.87 + (∑ e, r e)⁻¹ * poissonExp 1 r (fun k =>
        ∑ q : Quotient (G.conn (openOfCount k)),
          if clusterAtoms G k q = 0 then clusterRate G r k q ^ 2 else 0) := by
  have hne (e : E) : (G.members e).Nonempty := card_pos.mp ((hG2 e).symm ▸ Nat.zero_lt_two)
  exact (poissonExp_trunc_score_eq hne (fun e => (hr e).le) (Real.exp_pos 60030)).le.trans
    (add_le_add (seededExp_nonIso_le hG hG2 hr hM) le_rfl)

end Percolation.CrossingRate
