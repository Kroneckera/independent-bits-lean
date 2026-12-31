/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.GuardEnergy
public import Percolation.Undecidability.Pair.SiteTrigger.HitProbability

/-!
# Stopping probability of the suppressed exploration

An early stop is charged to a large split mean or to an excursion of a guard mean. The guard
energy controls the latter by the suppressed martingale estimate. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

/-- **Martingale `L¹` bound**: for every port `i` and predictable multiplier `|mult| ≤ 1`,
`supMartingaleAbs` of `guardMean i` on `exploreTree` is at most `25 τ`. -/
theorem supMartingaleAbs_guardMean_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (mult : Finset E → (E → Bool) → List (E × Fin m) → ℝ)
    (hmult : ∀ S v U, |mult S v U| ≤ 1) (i : Fin m) :
    supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i) mult
      (detSet p) (detVal p) [] 0 (exploreTree pt G f p τ) ≤ 25 * τ := by
  have hE := ordEnergy_guardMean_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hhyp i
  have hdens := ExpTree.mul_supOrdEnergy_le_ordEnergy hp
    (fun S' v' => guardMean pt G f p S' v' i) (S := detSet p) (v := detVal p) zero_le_one
    (exploreTree_largeProdGe pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ))
  have hsupE : ExpTree.supOrdEnergy p (fun S' v' => guardMean pt G f p S' v' i)
      (detSet p) (detVal p) (exploreTree pt G f p τ) ≤ 600 * τ ^ 2 := by
    linarith
  have hAM := supMartingaleAbs_le hp (fun S' v' => guardMean pt G f p S' v' i) mult hmult
    (c := 25 * τ) (by positivity) (detSet p) (detVal p) [] (exploreTree pt G f p τ)
  have hdiv : ((25 * τ) ^ 2 + 600 * τ ^ 2) / (2 * (25 * τ)) ≤ 25 * τ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg τ]
  calc _ ≤ ((25 * τ) ^ 2 + ExpTree.supOrdEnergy p (fun S' v' => guardMean pt G f p S' v' i)
            (detSet p) (detVal p) (exploreTree pt G f p τ)) / (2 * (25 * τ)) := hAM
    _ ≤ ((25 * τ) ^ 2 + 600 * τ ^ 2) / (2 * (25 * τ)) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl hsupE) (by positivity)
    _ ≤ 25 * τ := hdiv

/-- **Split abort probability** (`≤ 24 τ²`): Markov + density bound + `ContactHyp`. -/
theorem supExp_split_abort_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (hhyp : pt.ContactHyp (G.termLaw f p) τ) :
    ExpTree.supExp p
      (fun S' _ v' _ => if τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S' v' i then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤ 24 * τ ^ 2 := by
  classical
  set t := exploreTree pt G f p τ
  have hsplit_nn : ∀ S' v', 0 ≤ ∑ i : Fin m, splitMean pt G f p S' v' i := fun S' v' =>
    sum_nonneg fun i _ => by
      rw [splitMean, condOn_eq_bernExp_condBias]
      exact bernExp_nonneg (isBias_condBias hp S' v') fun _ => by
        unfold indSplit indTripleSplit; split_ifs <;> norm_num
  have hmarkov : ExpTree.supExp p
      (fun S' _ v' _ => if τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S' v' i then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] t ≤
      (8 / τ ^ 2) * ExpTree.supExp p
        (fun S' _ v' _ => ∑ i : Fin m, splitMean pt G f p S' v' i)
        (detSet p) (detSet p) (detVal p) [] t := by
    rw [← ExpTree.supExp_const_mul]
    refine ExpTree.supExp_mono hp (fun S' _ v' _ => ?_) _ _ _ _ t
    by_cases h : τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S' v' i
    · rw [ite_eq_left h]
      have h1 : (1 : ℝ) = (8 / τ ^ 2) * (τ ^ 2 / 8) := by field_simp [hτ0.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left h.le (by positivity)
    · rw [ite_eq_right h]
      exact mul_nonneg (by positivity) (hsplit_nn S' v')
  have hdens := ExpTree.mul_supExp_le_normExp hp (c := 1 / 3) (by norm_num) hsplit_nn
    zero_le_one (exploreTree_largeProdGe pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ))
    (S := detSet p) (S_ord := detSet p) (v := detVal p) (U := [])
  have hnorm : ExpTree.normExp p (fun S' v' => ∑ i : Fin m, splitMean pt G f p S' v' i)
      (detSet p) (detVal p) t = ∑ i : Fin m, bernExp p (indSplit pt G f i) := by
    have hsum_eq : ∀ S' v', ∑ i : Fin m, splitMean pt G f p S' v' i =
        condOn p S' (fun ω => ∑ i : Fin m, indSplit pt G f i ω) v' := fun S' v' => by
      simp only [splitMean, condOn_eq_bernExp_condBias, bernExp_finset_sum]
    simp_rw [hsum_eq]
    rw [ExpTree.normExp_condOn p _ (exploreTree_valid pt G f p τ), condOn_detSet,
      bernExp_finset_sum]
  have hsum_split : ∑ i : Fin m, bernExp p (indSplit pt G f i) ≤ τ ^ 4 := by
    have h1 : ∑ i : Fin m, bernExp p (indSplit pt G f i) ≤
        ∑ i : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent i) +
          lawProb (G.termLaw f p) (pt.leakEvent i)) := sum_le_sum fun i _ => by
      have heq : lawProb (G.termLaw f p) (pt.splitEvent i) = bernExp p (indSplit pt G f i) := by
        rw [lawProb_termLaw, bernProb_def]
        refine bernExp_congr p fun ω => ?_
        simp [PortTriple.splitEvent, indSplit, indTripleSplit, Set.indicator_apply]
      rw [heq]
      linarith [lawProb_nonneg (G.termLaw_nonneg f hp) (pt.leakEvent i)]
    have h2 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m with j < k, pt.guardCov (G.termLaw f p) j k :=
      sum_nonneg fun j _ => sum_nonneg fun k _ => by
        rw [PortTriple.guardCov_termLaw]
        exact bernCov_nonneg hp (monotone_indGuard pt G f j) (monotone_indGuard pt G f k)
    unfold PortTriple.ContactHyp at hhyp; linarith
  have hsup_le : ExpTree.supExp p
      (fun S' _ v' _ => ∑ i : Fin m, splitMean pt G f p S' v' i)
      (detSet p) (detSet p) (detVal p) [] t ≤ 3 * τ ^ 4 := by
    change (1 / 3 : ℝ) * ExpTree.supExp p
      (fun S' _ v' _ => ∑ i : Fin m, splitMean pt G f p S' v' i)
      (detSet p) (detSet p) (detVal p) [] t ≤
      1 * ExpTree.normExp p (fun S' v' => ∑ i : Fin m, splitMean pt G f p S' v' i)
        (detSet p) (detVal p) t at hdens
    rw [one_mul, hnorm] at hdens; linarith
  calc _ ≤ (8 / τ ^ 2) * (3 * τ ^ 4) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
    _ = 24 * τ ^ 2 := by field_simp [hτ0.ne']; ring

/-- Auxiliary Lyapunov induction bounding the guard-sum or large-rate abort probability by
`16 * ∑ i, supMartingaleAbs (guardMean i)`. -/
theorem supExp_guardLarge_abort_aux {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (phase : ℕ)
    (s : Fin m → ℝ)
    (hinv : ∑ i : Fin m, guardMean pt G f p S v i + largeWeightSum p U / 2 - ∑ i : Fin m, s i ≤
      1 / 16) :
    let t := exploreTreeAux pt G f p τ S v phase (largeWeightSum p U)
    ExpTree.supExp p
      (fun S' _ v' U' =>
        if (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S' v' i ∨
            1 / 4 ≤ largeWeightSum p U'
        then 1 else 0)
      S S_ord v U t ≤
    16 * ∑ i : Fin m, supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i)
      (fun _ _ _ => 1) S v U (s i) t := by
  classical
  dsimp only
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v (largeWeightSum p U) ∨ m ≤ phase
  · rw [dite_eq_left hstop]
    simp only [ExpTree.supExp, supMartingaleAbs]
    have hnn_sum : 0 ≤ ∑ i : Fin m, |s i| := sum_nonneg fun i _ => abs_nonneg _
    by_cases hab : (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S v i ∨
        1 / 4 ≤ largeWeightSum p U
    · rw [ite_eq_left hab]
      have hgm_nn : 0 ≤ ∑ i : Fin m, guardMean pt G f p S v i := sum_nonneg fun i _ => by
        rw [guardMean, condOn_eq_bernExp_condBias]
        exact bernExp_nonneg (isBias_condBias hp S v) fun ω => (indGuard_mem_Icc pt G f i ω).1
      have hls_nn : 0 ≤ largeWeightSum p U := largeWeightSum_nonneg hp U
      have hge8 : (1 / 8 : ℝ) ≤ ∑ i : Fin m, guardMean pt G f p S v i + largeWeightSum p U / 2 := by
        rcases hab with h1 | h2 <;> linarith
      have hs_le : ∑ i : Fin m, s i ≤ ∑ i : Fin m, |s i| :=
        sum_le_sum fun i _ => le_abs_self (s i)
      linarith
    · rw [ite_eq_right hab]; linarith
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]
        simp only [ExpTree.supExp, supMartingaleAbs]
        have hnab : ¬Aborted pt G f p τ S v (largeWeightSum p U) := fun h => hstop (.inl h)
        have hlb := (large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge).2
        have hle_upd : Function.update v e false ≤ Function.update v e true := fun x => by
          by_cases hx : x = e
          · subst hx; simp
          · simp [Function.update_of_ne hx]
        have hm_drop : ∀ j : Fin m,
            guardMean pt G f p (insert e S) (Function.update v e false) j ≤
              guardMean pt G f p S v j := fun j => by
          have hsp := ExpTree.condOn_split_update p he_not (indGuard pt G f j) v
          have h01 := monotone_condOn hp (insert e S) (monotone_indGuard pt G f j) hle_upd
          change guardMean pt G f p S v j =
            p e * guardMean pt G f p (insert e S) (Function.update v e true) j +
              (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) j at hsp
          change guardMean pt G f p (insert e S) (Function.update v e false) j ≤
            guardMean pt G f p (insert e S) (Function.update v e true) j at h01
          have := mul_le_mul_of_nonneg_left h01 (hp e).1
          linarith
        have hmi0_drop : guardMean pt G f p (insert e S) (Function.update v e false) i0 ≤
            guardMean pt G f p S v i0 - p e / 2 := by
          have hsp := ExpTree.condOn_split_update p he_not (indGuard pt G f i0) v
          change guardMean pt G f p S v i0 =
            p e * guardMean pt G f p (insert e S) (Function.update v e true) i0 +
              (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i0 at hsp
          have := mul_le_mul_of_nonneg_left hlb (hp e).1
          linarith
        have hsum_drop :
            ∑ j : Fin m, guardMean pt G f p (insert e S) (Function.update v e false) j ≤
            (∑ j : Fin m, guardMean pt G f p S v j) - p e / 2 := by
          have h1 : ∑ j ∈ univ.erase i0,
              guardMean pt G f p (insert e S) (Function.update v e false) j ≤
              ∑ j ∈ univ.erase i0, guardMean pt G f p S v j :=
            sum_le_sum fun j _ => hm_drop j
          rw [← add_sum_erase univ _ (mem_univ i0), ← add_sum_erase univ _ (mem_univ i0)]
          linarith
        have hinv' : ∑ j : Fin m, guardMean pt G f p (insert e S) (Function.update v e false) j +
            largeWeightSum p ((e, i0) :: U) / 2 - ∑ j : Fin m, s j ≤ 1 / 16 := by
          rw [largeWeightSum_cons]; linarith
        have hrec := supExp_guardLarge_abort_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) S_ord (Function.update v e false) ((e, i0) :: U) phase s hinv'
        have hls_eq : largeWeightSum p U + p e = largeWeightSum p ((e, i0) :: U) := by
          rw [largeWeightSum_cons]; ring
        rw [hls_eq]; exact hrec
      · rw [ite_eq_right hlarge]
        simp only [ExpTree.supExp, supMartingaleAbs]
        set s1 : Fin m → ℝ := fun j => s j + 1 * (guardMean pt G f p (insert e S)
          (Function.update v e true) j -
          (p e * guardMean pt G f p (insert e S) (Function.update v e true) j +
            (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) j))
        set s0 : Fin m → ℝ := fun j => s j + 1 * (guardMean pt G f p (insert e S)
          (Function.update v e false) j -
          (p e * guardMean pt G f p (insert e S) (Function.update v e true) j +
            (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) j))
        have hpar : ∀ j : Fin m,
            p e * guardMean pt G f p (insert e S) (Function.update v e true) j +
              (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) j =
              guardMean pt G f p S v j := fun j =>
          (ExpTree.condOn_split_update p he_not (indGuard pt G f j) v).symm
        have hinv1 : ∑ j : Fin m, guardMean pt G f p (insert e S) (Function.update v e true) j +
            largeWeightSum p U / 2 - ∑ j : Fin m, s1 j ≤ 1 / 16 := by
          have heq : ∑ j : Fin m, (guardMean pt G f p (insert e S) (Function.update v e true) j -
              s1 j) = ∑ j : Fin m, (guardMean pt G f p S v j - s j) :=
            sum_congr rfl fun j _ => by dsimp only [s1]; rw [hpar j]; ring
          rw [sum_sub_distrib, sum_sub_distrib] at heq; linarith
        have hinv0 : ∑ j : Fin m, guardMean pt G f p (insert e S) (Function.update v e false) j +
            largeWeightSum p U / 2 - ∑ j : Fin m, s0 j ≤ 1 / 16 := by
          have heq : ∑ j : Fin m, (guardMean pt G f p (insert e S) (Function.update v e false) j -
              s0 j) = ∑ j : Fin m, (guardMean pt G f p S v j - s j) :=
            sum_congr rfl fun j _ => by dsimp only [s0]; rw [hpar j]; ring
          rw [sum_sub_distrib, sum_sub_distrib] at heq; linarith
        have hhi := supExp_guardLarge_abort_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (insert e S_ord) (Function.update v e true) U phase s1 hinv1
        have hlo := supExp_guardLarge_abort_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (insert e S_ord) (Function.update v e false) U phase s0 hinv0
        simp only [sum_add_distrib, ← mul_sum]
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        calc _ ≤ _ + _ := add_le_add m1 m0
          _ = _ := by ring
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supExp_guardLarge_abort_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
        S S_ord v U (phase + 1) s hinv
termination_by (Fintype.card E - S.card, m - phase)

open scoped Classical in
/-- **Total abort probability bound**:
`Pr_sup(Aborted) ≤ 400 * m * τ + 24 * τ ^ 2`. -/
theorem supExp_abort_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (hsum_t : ∑ i : Fin m, bernExp p (indGuard pt G f i) ≤ 1 / 16) :
    ExpTree.supExp p
      (fun S' _ v' U' => if Aborted pt G f p τ S' v' (largeWeightSum p U') then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤
      400 * (m : ℝ) * τ + 24 * τ ^ 2 := by
  classical
  have h1 : ExpTree.supExp p
      (fun S' _ v' U' => if Aborted pt G f p τ S' v' (largeWeightSum p U') then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤
      ExpTree.supExp p
        (fun S' _ v' U' =>
          if (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S' v' i ∨
              1 / 4 ≤ largeWeightSum p U' then 1 else 0)
        (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) +
      ExpTree.supExp p
        (fun S' _ v' _ => if τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S' v' i then 1 else 0)
        (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) := by
    rw [← ExpTree.supExp_add]
    refine ExpTree.supExp_mono hp (fun S' _ v' U' => ?_) _ _ _ _ _
    unfold Aborted
    by_cases h1 : (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S' v' i <;>
      by_cases h2 : τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S' v' i <;>
      by_cases h3 : (1 / 4 : ℝ) ≤ largeWeightSum p U' <;>
      simp only [h1, h2, h3, or_true, or_false, ite_true, ite_false] <;>
      norm_num
  have hinv0 : ∑ i : Fin m, guardMean pt G f p (detSet p) (detVal p) i +
      largeWeightSum p ([] : List (E × Fin m)) / 2 - ∑ _i : Fin m, (0 : ℝ) ≤ 1 / 16 := by
    simp only [guardMean, condOn_detSet, largeWeightSum_nil, zero_div, add_zero, sum_const_zero,
      sub_zero]
    exact hsum_t
  have h2 := supExp_guardLarge_abort_aux pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detSet p) (detVal p) [] 0 (fun _ => 0) hinv0
  have h3 : ∑ i : Fin m, supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i)
      (fun _ _ _ => 1) (detSet p) (detVal p) [] 0 (exploreTree pt G f p τ) ≤
      (m : ℝ) * (25 * τ) := by
    calc _ ≤ ∑ _i : Fin m, (25 * τ) := sum_le_sum fun i _ =>
          supMartingaleAbs_guardMean_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hhyp
            (fun _ _ _ => 1) (fun _ _ _ => by simp) i
      _ = (m : ℝ) * (25 * τ) := by simp
  have h4 := supExp_split_abort_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hhyp
  change ExpTree.supExp p
      (fun S' _ v' U' =>
        if (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S' v' i ∨
            1 / 4 ≤ largeWeightSum p U' then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤
    16 * ∑ i : Fin m, supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i)
      (fun _ _ _ => 1) (detSet p) (detVal p) [] 0 (exploreTree pt G f p τ) at h2
  linarith

end Percolation.SiteTrigger
