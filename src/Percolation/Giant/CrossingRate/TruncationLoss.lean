/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms
public import Percolation.Giant.CrossingRate.Scalar.TailNumbers
public import Percolation.Giant.CrossingRate.TailDefs

/-!
# The cost of the endpoint count test

The normalized tail moment is the mean crossing rate seen from a random edge, with the
logarithmic cutoff imposed. When designation discards such an edge, a deficient endpoint
pays for the entire loss through the likelihood of its cluster at half intensity. Each
fixed vertex has mean likelihood one. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype E] {G : Network V E} {r : E → ℝ}

/-- The part of a rate above the logarithmic cutoff `v`, including equality. -/
noncomputable def rateLayer (v R : ℝ) : ℝ := if Real.exp v ≤ R then R else 0

/-- A retained rate is positive; a discarded rate contributes zero. -/
theorem rateLayer_nonneg (v R : ℝ) : 0 ≤ rateLayer v R := by
  unfold rateLayer
  split
  · next h => exact (Real.exp_pos v).le.trans h
  · exact le_rfl

/-- Truncation never increases a nonnegative rate. -/
theorem rateLayer_le (v : ℝ) {R : ℝ} (hR : 0 ≤ R) : rateLayer v R ≤ R := by
  unfold rateLayer
  split
  · exact le_rfl
  · exact hR

/-- The retained part is increasing in the rate. -/
theorem rateLayer_mono (v : ℝ) : Monotone (rateLayer v) := by
  intro R S h
  by_cases hR : Real.exp v ≤ R
  · simpa only [rateLayer, ite_eq_left hR, ite_eq_left (hR.trans h)] using h
  · rw [rateLayer, ite_eq_right hR]
    exact rateLayer_nonneg _ _

/-- A uniformly bounded nonnegative rate has bounded layers. -/
theorem polyGrowth_rateLayer {W : (E → ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ k, W k ∈ Set.Icc 0 C) (v : ℝ) : PolyGrowth fun k => rateLayer v (W k) := by
  refine polyGrowth_of_bdd hC fun k => ?_
  rw [abs_of_nonneg (rateLayer_nonneg _ _)]
  exact (rateLayer_le v (hW k).1).trans (hW k).2

section Partition

variable [Finite V]

/-- The rate observed at an edge cannot exceed the total edge rate. -/
theorem edgeCrossingRate_le_sum (G : Network V E) (hr : ∀ e, 0 ≤ r e) (π : Setoid V) (e : E) :
    G.edgeCrossingRate r π e ≤ ∑ f, r f := by
  unfold Network.edgeCrossingRate
  split
  · exact G.crossingRate_le_sum hr _ _
  · exact sum_nonneg fun f _ => hr f

private theorem sum_truncated_crossingRate_sq (hG : G.IsBond) (r : E → ℝ) (π : Setoid V)
    (v : ℝ) :
    ∑ P ∈ π.classPairs, (if Real.exp v ≤ G.crossingRate r π P then
      G.crossingRate r π P ^ 2 else 0) =
    ∑ e, r e * rateLayer v (G.edgeCrossingRate r π e) := by
  classical
  have h := hG.sum_crossingRate_mul r π (fun P => rateLayer v (G.crossingRate r π P))
  simp only [rateLayer, mul_ite, mul_zero, ← sq] at h
  rw [h]
  refine sum_congr rfl fun e _ => ?_
  unfold Network.edgeCrossingRate rateLayer
  split <;> simp [mul_ite]

/-- Above level zero, sampling a bond proportionally to its rate accounts for one power
of the crossing rate in the normalized second moment. -/
theorem normTailMoment_eq_seededExp [DecidableEq E] (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    (hM : 0 < ∑ e, r e) {v : ℝ} (hv : 0 < v) :
    normTailMoment G r v = seededExp r fun e k =>
      rateLayer v (G.edgeCrossingRate r (G.conn (openOfCount k)) e) := by
  let F (e : E) (ω : E → Bool) := rateLayer v (G.edgeCrossingRate r (G.conn ω) e)
  rw [normTailMoment, ite_eq_right hM.ne', ite_eq_right (not_le.mpr hv), seededExp]
  congr 1
  simp_rw [sum_truncated_crossingRate_sq hG r _ v]
  rw [bernExp_finset_sum (rateBias r) univ (fun e ω => r e * F e ω)]
  refine sum_congr rfl fun e _ => ?_
  have h := poissonExp_comp_openOfCount zero_le_one hr (F e)
  simp only [one_mul] at h
  rw [bernExp_const_mul, h]

end Partition

variable [Fintype V] [DecidableEq V]

/-- A designated edge has either zero weight or its full crossing rate, at least `exp n`. -/
theorem desigWeight_eq_of_pos {n : ℝ} {e : E} {k : E → ℕ} (h : 0 < desigWeight G r n e k) :
    desigWeight G r n e k = G.edgeCrossingRate r (G.conn (openOfCount k)) e ∧
      Real.exp n ≤ desigWeight G r n e k := by
  unfold desigWeight at h ⊢
  split_ifs at h ⊢ with hc
  · exact ⟨rfl, hc.1⟩
  · exact (lt_irrefl _ h).elim

/-- The crossing rate bounds the designated weight, even if the count test fails. -/
theorem desigWeight_le_edgeCrossingRate (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n : ℝ)
    (e : E) (k : E → ℕ) :
    desigWeight G r n e k ≤ G.edgeCrossingRate r (G.conn (openOfCount k)) e := by
  unfold desigWeight
  split
  · exact le_rfl
  · exact G.edgeCrossingRate_nonneg hr _ _

/-- Every bond contributing to the crossing rate also meets the cluster at either endpoint. -/
theorem edgeCrossingRate_le_clusterRate (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (k : E → ℕ)
    {e : E} {x : V} (hx : x ∈ G.members e) :
    G.edgeCrossingRate r (G.conn (openOfCount k)) e ≤ clusterRate G r k ⟦x⟧ := by
  classical
  unfold Network.edgeCrossingRate
  split
  · next h =>
      obtain ⟨P, hP, a, ha, b, hb, rfl⟩ := id h
      have hab : a ≠ b := fun h => Setoid.mk_mem_classPairs.mp hP (congrArg _ h)
      have hmem : (⟦x⟧ : Quotient (G.conn (openOfCount k))) ∈ s(⟦a⟧, ⟦b⟧) := by
        rcases hG.eq_or_eq_of_mem ha hb hab hx with rfl | rfl <;> simp
      rw [hG.crosses_unique (Setoid.mem_classPairs.mp h.choose_spec.1)
        (Setoid.mem_classPairs.mp hP) h.choose_spec.2 ⟨a, ha, b, hb, rfl⟩]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => hr f)
      intro f hf
      obtain ⟨u, hu, v, hv, huv⟩ := (mem_filter.mp hf).2
      rw [← huv] at hmem
      rw [mem_incEdges, not_disjoint_iff]
      rcases Sym2.mem_iff.mp hmem with h | h
      · exact ⟨u, hu, (mem_clusterSet_eq G k _ u).mpr h.symm⟩
      · exact ⟨v, hv, (mem_clusterSet_eq G k _ v).mpr h.symm⟩
  · exact (clusterRate_mem G hr k _).1

private theorem rate_le_mul_half_likelihood {u I : ℝ} {y : ℕ} (hu : 4 ≤ u) (hI : u ≤ I)
    (hy : (y : ℝ) < u / 4) :
    I ≤ u * Real.exp (-(u / 4)) * compLikelihood (1 / 2) I y := by
  have hu0 : 0 < u := by linarith only [hu]
  have hlik : Real.exp (I / 4) ≤ compLikelihood (1 / 2) I y := by
    calc
      Real.exp (I / 4) ≤ Real.exp (1 / 2 * I + y * (-1 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hy, hI])
      _ ≤ compLikelihood (1 / 2) I y := by
        rw [Real.exp_add, Real.exp_natCast_mul, compLikelihood,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
          Real.exp_neg_one_lt_half.le _) (Real.exp_pos _).le
  have hmono := Real.pow_mul_exp_neg_le (n := 1) (κ := 1 / 4) hu0 (by push_cast; linarith) hI
  simp only [pow_one, one_div, ← div_eq_inv_mul] at hmono
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left hlik (by positivity))

private noncomputable def endpointLikelihood (G : Network V E) (r : E → ℝ) (x : V)
    (k : E → ℕ) : ℝ :=
  compLikelihood (1 / 2) (clusterRate G r k ⟦x⟧) (clusterAtoms G k ⟦x⟧)

private theorem rateLayer_le_desigWeight_add (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    {n : ℝ} (hu : 4 ≤ Real.exp n) (e : E) (k : E → ℕ) :
    rateLayer n (G.edgeCrossingRate r (G.conn (openOfCount k)) e) ≤
      desigWeight G r n e k + Real.exp n * Real.exp (-(Real.exp n / 4)) *
        ∑ x ∈ G.members e, endpointLikelihood G r x k := by
  have hpos (x : V) (_ : x ∈ G.members e) : 0 ≤ endpointLikelihood G r x k :=
    compLikelihood_nonneg (by norm_num) _ _
  have hsum := sum_nonneg hpos
  have hc : 0 ≤ Real.exp n * Real.exp (-(Real.exp n / 4)) := by positivity
  unfold rateLayer
  split
  · next hR =>
      by_cases hall : ∀ x ∈ G.members e, Real.exp n / 4 ≤ (clusterAtoms G k ⟦x⟧ : ℝ)
      · rw [desigWeight, ite_eq_left ⟨hR, hall⟩]
        exact le_add_of_nonneg_right (mul_nonneg hc hsum)
      push Not at hall
      obtain ⟨x, hx, hy⟩ := hall
      have hI := edgeCrossingRate_le_clusterRate hG hr k hx
      exact (hI.trans (rate_le_mul_half_likelihood hu (hR.trans hI) hy)).trans
        ((mul_le_mul_of_nonneg_left (single_le_sum hpos hx) hc).trans
          (le_add_of_nonneg_left (desigWeight_nonneg _ _ _ _ _)))
  · exact add_nonneg (desigWeight_nonneg _ _ _ _ _) (mul_nonneg hc hsum)

private theorem poissonExp_rateLayer_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    {n : ℝ} (hu : 4 ≤ Real.exp n) (e : E) :
    poissonExp 1 r (fun k => rateLayer n (G.edgeCrossingRate r (G.conn (openOfCount k)) e)) ≤
      poissonExp 1 r (desigWeight G r n e) + 2 * Real.exp n * Real.exp (-(Real.exp n / 4)) := by
  let c := Real.exp n * Real.exp (-(Real.exp n / 4))
  have hM : 0 ≤ ∑ f, r f := sum_nonneg fun f _ => hr f
  have hW : PolyGrowth (desigWeight G r n e) := by
    refine polyGrowth_of_bdd hM fun k => ?_
    rw [abs_of_nonneg (desigWeight_nonneg _ _ _ _ _)]
    exact (desigWeight_le_edgeCrossingRate G hr n e k).trans (edgeCrossingRate_le_sum G hr _ e)
  have hL (x : V) (_ : x ∈ G.members e) : PolyGrowth (endpointLikelihood G r x) :=
    polyGrowth_of_bdd (Real.exp_pos _).le fun k => abs_compLikelihood_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (clusterRate_mem G hr k ⟦x⟧).2 _
  have hsum := (PolyGrowth.finset_sum (G.members e) hL).const_mul c
  refine le_trans (poissonExp_mono zero_le_one hr (polyGrowth_rateLayer hM
    (fun k => ⟨G.edgeCrossingRate_nonneg hr _ e, edgeCrossingRate_le_sum G hr _ e⟩) n)
    (hW.add hsum) (rateLayer_le_desigWeight_add hG hr hu e)) ?_
  rw [poissonExp_add zero_le_one hr hW hsum, poissonExp_const_mul,
    poissonExp_finset_sum (G.members e) zero_le_one hr hL]
  have hmean (x : V) : poissonExp 1 r (endpointLikelihood G r x) = 1 :=
    poissonExp_compLikelihood_clusterAt G hr (by norm_num) (by norm_num) x
  simp_rw [hmean]
  rw [sum_const, nsmul_eq_mul, mul_one, mul_assoc (2 : ℝ), mul_comm c]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hG e)
    (by unfold c; positivity))

/-- The endpoint count test costs at most `2 u exp (-u/4)` in the seeded mean, where
`u = exp n`. Only the upper bound of two on the cardinality of a bond is needed. -/
theorem normTailMoment_le_seededExp_add [DecidableEq E] (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    (hM : 0 < ∑ e, r e) {n : ℝ} (hn : 0 < n) (hu : 4 ≤ Real.exp n) :
    normTailMoment G r n ≤ seededExp r (desigWeight G r n) +
      2 * Real.exp n * Real.exp (-(Real.exp n / 4)) := by
  rw [normTailMoment_eq_seededExp hG hr hM hn, seededExp, seededExp]
  let c := 2 * Real.exp n * Real.exp (-(Real.exp n / 4))
  calc
    _ ≤ (∑ e, r e)⁻¹ * ∑ e, r e * (poissonExp 1 r (desigWeight G r n e) + c) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (poissonExp_rateLayer_le hG hr hu e) (hr e)) (by positivity)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, inv_mul_cancel_left₀ hM.ne', c]

/-- A near maximizer retains more than `0.998 B / ψ(n)` after designation. -/
theorem lt_seededExp_desigWeight [DecidableEq E] (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e)
    (hM : 0 < ∑ e, r e) {B n : ℝ} (hB : 32 < B) (hn : 9800 < n)
    (hnear : 0.999 * B < crossingTailPsi n * normTailMoment G r n) :
    0.998 * B / crossingTailPsi n < seededExp r (desigWeight G r n) := by
  have hψ := crossingTailPsi_pos n
  have hloss := normTailMoment_le_seededExp_add hG hr hM (by linarith only [hn] : 0 < n)
    (by linarith only [hn, Real.add_one_le_exp n])
  have htrunc := truncation_loss_lt hn.le le_rfl
  rw [lt_div_iff₀ hψ] at htrunc
  rw [div_lt_iff₀ hψ]
  linarith only [hB, hnear, htrunc, mul_le_mul_of_nonneg_left hloss hψ.le]

end Percolation.CrossingRate
