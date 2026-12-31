/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms

/-!
# Counting clusters by their atoms and differentiating the likelihood

We differentiate the mean of a cluster sum in two ways. Inserting two atoms gives the mixed
finite differences. Restricting each cluster term to its incident edges first gives a score
involving only the rate and count of that cluster. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### The cluster of a seeded atom -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V]

/-- An occupied edge meets exactly the class of any one of its members. -/
theorem not_disjoint_clusterSet_iff (G : Network V E) {k : E → ℕ} {e : E} {x : V}
    (hk : 0 < k e) (hx : x ∈ G.members e) (q : Quotient (G.conn (openOfCount k))) :
    ¬Disjoint (G.members e) (clusterSet G k q) ↔ q = ⟦x⟧ := by
  rw [not_disjoint_iff]
  constructor
  · rintro ⟨y, hy, hyq⟩
    rw [← (mem_clusterSet_eq G k q y).mp hyq]
    exact Quotient.sound (Network.conn_of_mem_members ((openOfCount_apply k e).mpr hk) hy hx)
  · rintro rfl
    exact ⟨x, hx, (mem_clusterSet_eq G k _ x).mpr rfl⟩

variable [Fintype E] [DecidableEq V]

open Classical in
/-- Sum a test once per atom, either grouping by cluster or grouping by edge. -/
theorem sum_clusterAtoms_mul (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty)
    (k : E → ℕ) (F : Quotient (G.conn (openOfCount k)) → ℝ) :
    ∑ q, (clusterAtoms G k q : ℝ) * F q = ∑ e, (k e : ℝ) * F ⟦(hGne e).choose⟧ := by
  simp only [clusterAtoms, Nat.cast_sum, sum_mul]
  simp only [incEdges, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rcases Nat.eq_zero_or_pos (k e) with he | he
  · simp [he]
  · simp only [not_disjoint_clusterSet_iff G he (hGne e).choose_spec, sum_ite_eq', mem_univ,
      ↓reduceIte]

open Classical in
/-- If every edge has a member, each atom is counted by exactly one cluster. -/
theorem sum_clusterAtoms (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty) (k : E → ℕ) :
    ∑ q : Quotient (G.conn (openOfCount k)), (clusterAtoms G k q : ℝ) = ∑ e, (k e : ℝ) := by
  simpa only [mul_one] using sum_clusterAtoms_mul G hGne k (fun _ => 1)

variable [DecidableEq E]

open Classical in
/-- Palm formula for the cluster containing a seed: its law weights each cluster by the
number of atoms in it and divides by the total rate. -/
theorem seededExp_eq_sum_clusters (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {Φ : ℝ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hΦ : ∀ I ∈ Set.Icc 0 (∑ e, r e), ∀ y, |Φ I y| ≤ B) :
    seededExp r (fun e k => Φ (seededRate G r e k) (seededAtoms G e k)) =
      (∑ e, r e)⁻¹ * poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        (clusterAtoms G k q : ℝ) * Φ (clusterRate G r k q) (clusterAtoms G k q)) := by
  let F (k : E → ℕ) (q : Quotient (G.conn (openOfCount k))) :=
    Φ (clusterRate G r k q) (clusterAtoms G k q)
  have hg (e : E) : PolyGrowth (fun k => F k ⟦(hGne e).choose⟧) :=
    polyGrowth_of_bdd hB fun k => hΦ _ (clusterRate_mem G hr k _) _
  unfold seededExp
  congr 1
  refine Eq.trans ?_ (congrArg (poissonExp 1 r) (funext fun k =>
    (sum_clusterAtoms_mul G hGne k (F k)).symm))
  rw [poissonExp_palm zero_le_one hr hg, one_mul]
  refine sum_congr rfl fun e _ => ?_
  simp only [seededRate, seededAtoms, dite_eq_left (hGne e), F]

open Classical in
/-- Tilting the seeded law moves the atom-weighted cluster sum to intensity `1 - t`. -/
theorem seededExp_compLikelihood_mul (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {φ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ y, |φ y| ≤ C) :
    seededExp r (fun e k => compLikelihood t (seededRate G r e k) (seededAtoms G e k) *
      φ (seededAtoms G e k)) =
    (∑ e, r e)⁻¹ * poissonExp (1 - t) r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      (clusterAtoms G k q : ℝ) * φ (clusterAtoms G k q)) := by
  have hb (I : ℝ) (hI : I ∈ Set.Icc 0 (∑ e, r e)) (y : ℕ) :
      |compLikelihood t I y * φ y| ≤ Real.exp (t * ∑ e, r e) * C := by
    rw [abs_mul]
    exact mul_le_mul (abs_compLikelihood_le ht0 ht1 hI.2 y) (hφ y) (abs_nonneg _)
      (Real.exp_pos _).le
  have hpoly (A : Finset V) : PolyGrowth (clusterTerm G A (fun y => (y : ℝ) * φ y)) := by
    refine polyGrowth_clusterTerm G A (d := 1) hC fun y => ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_one, mul_comm C]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (hφ y) (abs_nonneg _) (by positivity)
  rw [seededExp_eq_sum_clusters G hGne hr (Φ := fun I y => compLikelihood t I y * φ y)
      (mul_nonneg (Real.exp_pos _).le hC) hb,
    poissonExp_sum_clusters_scale_of_polyGrowth G hr ht0 ht1 (φ := fun _ y => (y : ℝ) * φ y)
      hpoly]
  congr 1
  refine congrArg (poissonExp 1 r) (funext fun k => sum_congr rfl fun q _ => ?_)
  exact mul_left_comm _ _ _

/-- Dividing out the atom bias recovers the normalized number of clusters above a positive
threshold, even when the intensity is at either endpoint of the thinning interval. -/
theorem largeClusterCount_eq_seededExp (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {s : ℝ} (hs : 0 < s) :
    (∑ e, r e)⁻¹ * largeClusterCount G r (1 - t) s =
      seededExp r (fun e k =>
        if s ≤ (seededAtoms G e k : ℝ) then
          compLikelihood t (seededRate G r e k) (seededAtoms G e k) / (seededAtoms G e k : ℝ)
        else 0) := by
  let φ (y : ℕ) : ℝ := if s ≤ (y : ℝ) then (y : ℝ)⁻¹ else 0
  have hφ (y : ℕ) : |φ y| ≤ 1 := by
    unfold φ
    split
    · next h =>
        have hy : 0 < y := by exact_mod_cast hs.trans_le h
        rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hy)
    · simp
  have hcancel (y : ℕ) : (y : ℝ) * φ y = if s ≤ (y : ℝ) then 1 else 0 := by
    unfold φ
    split
    · next h => exact mul_inv_cancel₀ (hs.trans_le h).ne'
    · exact mul_zero _
  have h := seededExp_compLikelihood_mul G hGne hr ht0 ht1 zero_le_one hφ
  simp_rw [hcancel] at h
  simpa only [largeClusterCount, φ, mul_ite, mul_zero, div_eq_mul_inv] using h.symm

/-- The mean likelihood seen from a seed is the remaining fraction of the intensity. -/
theorem seededExp_compLikelihood (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    seededExp r (fun e k => compLikelihood t (seededRate G r e k) (seededAtoms G e k)) = 1 - t := by
  classical
  have h := seededExp_compLikelihood_mul G hGne hr ht0 ht1 (φ := fun _ => 1) zero_le_one
    (fun _ => (abs_one : |(1 : ℝ)| = 1).le)
  have hmean := poissonExp_palm (sub_nonneg.mpr ht1) hr (g := fun _ _ => 1)
    (fun _ => polyGrowth_of_bdd zero_le_one fun _ => (abs_one : |(1 : ℝ)| = 1).le)
  simp only [mul_one, poissonExp_const] at hmean
  simp only [mul_one, sum_clusterAtoms G hGne, hmean] at h
  rw [h, mul_comm (1 - t), inv_mul_cancel_left₀ hM.ne']

/-- The two seeded cluster identities: a reciprocal atom count removes the size bias,
whereas the likelihood alone has mean `1 - t`. -/
theorem seededExp_eq2 (G : Network V E) (hGne : ∀ e, (G.members e).Nonempty) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (hM : 0 < ∑ e, r e) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {s : ℝ}
    (hs : 0 < s) :
    open Classical in
    (∑ e, r e)⁻¹ * poissonExp (1 - t) r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        if s ≤ (clusterAtoms G k q : ℝ) then (1 : ℝ) else 0) =
      seededExp r (fun e k =>
        if s ≤ (seededAtoms G e k : ℝ) then
          compLikelihood t (seededRate G r e k) (seededAtoms G e k) / (seededAtoms G e k : ℝ)
        else 0) ∧
    seededExp r (fun e k => compLikelihood t (seededRate G r e k) (seededAtoms G e k)) = 1 - t :=
  ⟨largeClusterCount_eq_seededExp G hGne hr ht0.le ht1.le hs,
    seededExp_compLikelihood G hGne hr hM ht0.le ht1.le⟩

end Percolation.CrossingRate

/-! ### Second derivative of a Poisson cluster sum -/

open Finset Filter ProbabilityTheory Topology

namespace Percolation.CrossingRate

variable {V E : Type*}

section

variable [Fintype E]

/-- Differentiate the atom-insertion formula. Swapping the sums puts the updates in the
order of the two indices, without having to distinguish equal and unequal indices. -/
private theorem hasDerivAt_deriv_poissonExp_insert [DecidableEq E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {H : (E → ℕ) → ℝ} (hH : PolyGrowth H) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv fun u => poissonExp u r H)
      (∑ e, ∑ f, r e * r f * poissonExp v r (fun k =>
        H (Function.update (Function.update k e (k e + 1)) f
            (Function.update k e (k e + 1) f + 1)) -
          H (Function.update k e (k e + 1)) - H (Function.update k f (k f + 1)) + H k)) v := by
  have hd (e : E) : PolyGrowth (fun k => H (Function.update k e (k e + 1)) - H k) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using
      (polyGrowth_update_succ e hH).add (hH.const_mul (-1))
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset E)) fun e _ =>
    (hasDerivAt_poissonExp hr (hd e) hv).const_mul (r e)
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
    rw [mul_comm (r f) (r e)]
    congr 1
    refine congrArg (poissonExp v r) (funext fun k => ?_)
    abel
  · filter_upwards [Ioi_mem_nhds hv] with u hu
    exact (hasDerivAt_poissonExp hr hH (show 0 < u from hu)).deriv

/-- Multiplication by the second score preserves polynomial growth. -/
private theorem polyGrowth_mul_secondScore {f : (E → ℕ) → ℝ} (hf : PolyGrowth f) (M : ℝ) :
    PolyGrowth fun a => f a * (((∑ e, (a e : ℝ)) - M) ^ 2 - ∑ e, (a e : ℝ)) := by
  have h := polyGrowth_sum_sub (E := E) M
  simpa only [sq, sub_eq_add_neg, neg_one_mul] using
    hf.mul ((h.mul h).add (polyGrowth_sum_natCast.const_mul (-1)))

end

variable [Fintype V] [Fintype E] [DecidableEq V]

open Classical in
/-- First derivative of a cluster sum as the sum of the scores on the incident edges.
Only the marginal on those edges depends on the intensity in each summand. -/
private theorem hasDerivAt_sum_clusters_score (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {φ : Finset V → ℕ → ℝ} (hφ : ∀ A, PolyGrowth (clusterTerm G A (φ A))) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => poissonExp u r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      φ (clusterSet G k q) (clusterAtoms G k q)))
      (∑ A : Finset V, poissonExp v (fun e : incEdges G A => r e) (fun a =>
        clusterTerm G A (φ A) a * ((∑ e, (a e : ℝ)) / v - ∑ e : incEdges G A, r e))) v := by
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Finset V))) fun A _ =>
    hasDerivAt_poissonExp_score (fun e : incEdges G A => hr e) (hφ A) hv
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hv] with u hu
  exact poissonExp_sum_clusters_eq G hr (le_of_lt hu) hφ

open Classical in
/-- At intensity one the second derivative weights each cluster test by the squared
difference between incident rate and atom count, minus the atom count. The test can depend
on the vertex set and have polynomial growth on each set of incident edges. -/
theorem hasDerivAt_deriv_poissonExp_sum_clusters (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {φ : Finset V → ℕ → ℝ} (hφ : ∀ A, PolyGrowth (clusterTerm G A (φ A))) :
    HasDerivAt (deriv fun u => poissonExp u r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      φ (clusterSet G k q) (clusterAtoms G k q)))
      (poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        φ (clusterSet G k q) (clusterAtoms G k q) *
          ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 -
            (clusterAtoms G k q : ℝ)))) 1 := by
  let weighted (A : Finset V) (y : ℕ) :=
    φ A y * (((∑ e ∈ incEdges G A, r e) - (y : ℝ)) ^ 2 - (y : ℝ))
  have hterm (A : Finset V) : clusterTerm G A (weighted A) = fun a =>
      clusterTerm G A (φ A) a *
        (((∑ e, (a e : ℝ)) - ∑ e : incEdges G A, r e) ^ 2 - ∑ e, (a e : ℝ)) := by
    funext a
    simp only [clusterTerm, weighted, Nat.cast_sum, sum_coe_sort (incEdges G A) r, ite_mul,
      zero_mul]
    rw [sub_sq_comm]
  have hweighted (A : Finset V) : PolyGrowth (clusterTerm G A (weighted A)) := by
    rw [hterm]
    exact polyGrowth_mul_secondScore (hφ A) _
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Finset V))) fun A _ =>
    hasDerivAt_score_second (fun e : incEdges G A => hr e) (hφ A)
  refine (hsum.congr_deriv ?_).congr_of_eventuallyEq ?_
  · refine Eq.trans ?_ (poissonExp_sum_clusters_eq G hr zero_le_one hweighted).symm
    exact sum_congr rfl fun A _ => congrArg (poissonExp 1 _) (hterm A).symm
  · filter_upwards [Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)] with u hu
    exact (hasDerivAt_sum_clusters_score G hr hφ (show 0 < u from hu)).deriv

/-- The mean mixed difference under two insertions equals the mean cluster sum weighted
by the second score. Both are the second intensity derivative at level one. -/
theorem second_deriv_sum_clusters_eq [DecidableEq E] (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |g y| ≤ C) :
    open Classical in
    let H : (E → ℕ) → ℝ := fun k => ∑ q : Quotient (G.conn (openOfCount k)), g (clusterAtoms G k q)
    ∑ e, ∑ f, r e * r f * poissonExp 1 r (fun k =>
        H (Function.update (Function.update k e (k e + 1)) f
            (Function.update k e (k e + 1) f + 1)) -
          H (Function.update k e (k e + 1)) - H (Function.update k f (k f + 1)) + H k) =
      poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        g (clusterAtoms G k q) *
          ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 - (clusterAtoms G k q : ℝ))) := by
  have hg' (A : Finset V) : PolyGrowth (clusterTerm G A g) :=
    polyGrowth_clusterTerm G A (d := 0) hC fun y => by simpa using hg y
  have hsum := polyGrowth_sum_clusters G (φ := fun _ => g) hg'
  exact (hasDerivAt_deriv_poissonExp_insert hr hsum one_pos).unique
    (hasDerivAt_deriv_poissonExp_sum_clusters G hr (φ := fun _ => g) hg')

end Percolation.CrossingRate
