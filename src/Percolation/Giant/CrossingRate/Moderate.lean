/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ExcessUpper
public import Percolation.Giant.CrossingRate.ClusterScore
public import Percolation.Giant.CrossingRate.SeededCluster
public import Percolation.Giant.CrossingRate.ClusterMerge

/-!
# The moderate part of the crossing-rate second moment

If at least one endpoint cluster has few atoms, the mixed insertion difference of a
truncated linear test controls the squared crossing rate. For two large clusters we
charge the crossing rate itself, multiplied by the rate cutoff. The second derivative
and the derivative of the excess bound these two contributions respectively.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.CrossingRate

/-- A moderate rate can be charged either to the full square on a pair with a small
endpoint, or to the rate times the cutoff when both counts are large. -/
private theorem moderate_pair_le {R T : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    {P Q : Prop} [Decidable P] [Decidable Q] (h : P ∨ Q) :
    (if R ≤ T then R ^ 2 else 0) ≤ (if P then R ^ 2 else 0) + T * (if Q then R else 0) := by
  have h0 : 0 ≤ T * (if Q then R else 0) := mul_nonneg hT (by split <;> positivity)
  by_cases hRT : R ≤ T
  · rw [ite_eq_left hRT]
    by_cases hp : P
    · rw [ite_eq_left hp]
      exact le_add_of_nonneg_right h0
    · rw [ite_eq_right hp, zero_add, ite_eq_left (h.resolve_left hp), sq]
      exact mul_le_mul_of_nonneg_right hRT hR
  · rw [ite_eq_right hRT]
    exact add_nonneg (by split <;> positivity) h0

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : Network V E} {r : E → ℝ}

/-- Polynomial growth permits exchanging the two finite insertion sums with expectation.
The common second-derivative identity then gives the local score of each cluster. -/
private theorem poissonExp_insertion_sum [Fintype V] [DecidableEq V] (G : Network V E)
    (hr : ∀ e, 0 ≤ r e) {g : ℕ → ℝ} (hg : ∀ y, |g y| ≤ 1) :
    open Classical in
    let H := fun m => ∑ q : Quotient (G.conn (openOfCount m)), g (clusterAtoms G m q)
    let D := fun k => ∑ e, ∑ f, r e * r f *
      (H (Function.update (Function.update k e (k e + 1)) f
          (Function.update k e (k e + 1) f + 1)) -
        H (Function.update k e (k e + 1)) - H (Function.update k f (k f + 1)) + H k)
    PolyGrowth D ∧ poissonExp 1 r D =
      poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        g (clusterAtoms G k q) *
          ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 - (clusterAtoms G k q : ℝ))) := by
  classical
  intro H D
  let ins (e : E) (k : E → ℕ) := Function.update k e (k e + 1)
  let d (e f : E) (k : E → ℕ) := r e * r f * (H (ins f (ins e k)) - H (ins e k) - H (ins f k) + H k)
  have hH : PolyGrowth H := polyGrowth_sum_clusters G (φ := fun _ => g) fun A =>
    polyGrowth_clusterTerm G A (d := 0) zero_le_one fun y => by simpa using hg y
  have hd (e f : E) : PolyGrowth (d e f) := by
    have he := polyGrowth_update_succ e hH
    have hf := polyGrowth_update_succ f hH
    simpa only [d, ins, sub_eq_add_neg, neg_one_mul] using
      ((((polyGrowth_update_succ e hf).add (he.const_mul (-1))).add
        (hf.const_mul (-1))).add hH).const_mul (r e * r f)
  have hrow (e : E) : PolyGrowth (fun k => ∑ f, d e f k) :=
    PolyGrowth.finset_sum univ fun f _ => hd e f
  refine ⟨PolyGrowth.finset_sum univ fun e _ => hrow e, ?_⟩
  refine Eq.trans ?_ (second_deriv_sum_clusters_eq G hr zero_le_one hg)
  refine (poissonExp_finset_sum univ zero_le_one hr (fun e _ => hrow e)).trans ?_
  refine sum_congr rfl fun e _ => ?_
  rw [poissonExp_finset_sum univ zero_le_one hr (fun f _ => hd e f)]
  exact sum_congr rfl fun f _ => poissonExp_const_mul _ _ (r e * r f) _

section Clusters

variable [Fintype V] [DecidableEq V]

open Classical in
/-- Charge the two kinds of pairs before taking expectations. In particular, no
interchange with expectation is needed for the restricted sum of squares itself. -/
private theorem moderate_le_score_add_candidateRate (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e) :
    let s := Real.exp 60030
    let g (y : ℕ) := max (1 - (y : ℝ) / s) 0
    bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs,
      if G.crossingRate r (G.conn ω) P ≤ Real.exp 30000 then G.crossingRate r (G.conn ω) P ^ 2
      else 0) ≤
      0.999⁻¹ * poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        g (clusterAtoms G k q) *
          ((clusterRate G r k q - (clusterAtoms G k q : ℝ)) ^ 2 - (clusterAtoms G k q : ℝ))) +
      Real.exp 30000 * candidateRate G r 1 (s / 1000) := by
  intro s g
  let T := Real.exp 30000
  let F (ω : E → Bool) := ∑ P ∈ (G.conn ω).classPairs,
    if G.crossingRate r (G.conn ω) P ≤ T then G.crossingRate r (G.conn ω) P ^ 2 else 0
  let L (k : E → ℕ) := ∑ P ∈ (G.conn (openOfCount k)).classPairs,
    if P.lift ⟨fun A B => s / 1000 ≤ (clusterAtoms G k A : ℝ) ∧
        s / 1000 ≤ (clusterAtoms G k B : ℝ), fun _ _ => propext and_comm⟩ then
      G.crossingRate r (G.conn (openOfCount k)) P else 0
  have hr0 (e : E) := (hr e).le
  have hg (y : ℕ) : |g y| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ g y from le_max_right _ _)]
    exact max_le (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)) zero_le_one
  obtain ⟨hD, heq⟩ := poissonExp_insertion_sum G hr0 hg
  have hF : PolyGrowth (fun k => F (openOfCount k)) :=
    polyGrowth_of_bdd (C := ∑ ω, |F ω|) (sum_nonneg fun _ _ => abs_nonneg _) fun k =>
      single_le_sum (f := fun ω => |F ω|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have hL : PolyGrowth L := by
    refine polyGrowth_of_bdd (C := ∑ e, r e) (sum_nonneg fun e _ => hr0 e) fun k => ?_
    unfold L
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
      (hG.sum_crossingRate_le hr0 (G.conn (openOfCount k))))
    intro P _
    have hR := G.crossingRate_nonneg hr0 _ P
    split
    · exact (abs_of_nonneg hR).le
    · rw [abs_zero]; exact hR
  have hbern := poissonExp_comp_openOfCount zero_le_one hr0 F
  simp only [one_mul] at hbern
  refine hbern.symm.le.trans ?_
  refine le_trans (poissonExp_mono zero_le_one hr0 hF
    ((hD.const_mul 0.999⁻¹).add (hL.const_mul T)) ?_) ?_
  · intro k
    have hc : (0 : ℝ) < 0.999 := by norm_num
    refine le_trans ?_ (add_le_add ((le_inv_mul_iff₀ hc).mpr
      (sum_second_diff_trunc_ge hG hG2 hr k)) le_rfl)
    unfold F L
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    apply moderate_pair_le (G.crossingRate_nonneg hr0 _ _) (Real.exp_pos _).le
    induction P using Sym2.ind with
    | _ A B =>
      simp only [Sym2.lift_mk]
      exact (le_total _ _).imp_right le_min_iff.mp
  · rw [poissonExp_add zero_le_one hr0 (hD.const_mul _) (hL.const_mul _),
      poissonExp_const_mul, poissonExp_const_mul, heq]
    exact le_rfl

omit [DecidableEq E] in
/-- The normalized candidate rate at the count cutoff costs less than `0.001` even
after multiplication by the moderate rate cutoff. -/
private theorem moderate_candidateRate_lt (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) :
    (∑ e, r e)⁻¹ * (Real.exp 30000 * candidateRate G r 1 (Real.exp 60030 / 1000)) < 0.001 := by
  let u := Real.exp 60030 / 1000
  have hu : 1 ≤ u := (one_le_div (by norm_num : (0 : ℝ) < 1000)).mpr
    ((by norm_num : (1000 : ℝ) ≤ 60030 + 1).trans (Real.add_one_le_exp _))
  obtain ⟨_, _, hlo, hhi⟩ := hasDerivAt_excessAtoms_bounds G hG hG2 hr hM hu one_pos le_rfl
  have hb : candidateRate G r 1 u / (∑ e, r e) ≤ (1 + √u) / u := by
    rw [le_div_iff₀' (zero_lt_one.trans_le hu), ← mul_div_assoc]
    exact hlo.trans hhi
  rw [mul_left_comm, ← div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_lt ?_
  rw [← mul_div_assoc]
  exact moderate_tail_bound

end Clusters

/-- For a finite loopless bond network with positive rates, the expected sum of squared
crossing rates at most `exp 30000`, divided by the total rate, is less than `31.5`. -/
theorem moderate_crossingRate_sq_lt [Finite V] (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e) :
    (∑ e, r e)⁻¹ * bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs,
      if G.crossingRate r (G.conn ω) P ≤ Real.exp 30000 then G.crossingRate r (G.conn ω) P ^ 2
      else 0) < 31.5 := by
  classical
  let := Fintype.ofFinite V
  have hsplit := mul_le_mul_of_nonneg_left (moderate_le_score_add_candidateRate hG hG2 hr)
    (inv_nonneg.mpr hM.le)
  rw [mul_add, mul_left_comm _ (0.999 : ℝ)⁻¹] at hsplit
  refine hsplit.trans_lt ?_
  refine (add_lt_add (b := 31.5 - 0.001) ?_ (moderate_candidateRate_lt hG hG2 hr hM)).trans_eq
    (sub_add_cancel _ _)
  rw [inv_mul_lt_iff₀ (by norm_num : (0 : ℝ) < 0.999)]
  refine (poissonExp_score_le_add_isolates hG hG2 hr hM).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add (by norm_num) ?_) moderate_const_bound
  rw [inv_mul_le_iff₀ hM, ← mul_div_assoc, mul_comm _ 2]
  exact poissonExp_isolates_le hG (fun e => (hr e).le)

end Percolation.CrossingRate
