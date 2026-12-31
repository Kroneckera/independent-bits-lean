/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.ProbeMomentsTwo
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Truncation of the permitted product

See `GUIDE.md` §10. A term lost by excluding unwanted hits has an extra weak coordinate
outside the chosen pair of subsets. Its probability gains one power of the weak scale.
The factors on the intact segments can then be replaced by their first-order rates.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

private theorem subset_pair_count {L R : Finset (Fin 4)} (hLR : Disjoint L R) :
    L.powerset.card * R.powerset.card ≤ 16 := by
    rw [card_powerset, card_powerset, ← pow_add, ← card_union_of_disjoint hLR]
    exact Nat.pow_le_pow_right (by norm_num)
      ((card_le_univ _).trans_eq (Fintype.card_fin 4))

private theorem complement_product_bound {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    {a b : Fin 4 → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 4) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 4)
    (L' R' : Finset (Fin 4)) :
    (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) ≤ 256 := by
    have hp1 : ∏ i ∈ L \ L', a i ≤ 4 ^ (L \ L').card :=
      (prod_le_prod₀ (fun i _ => (ha i).1) (fun i _ => (ha i).2)).trans_eq (by simp)
    have hp2 : ∏ j ∈ R \ R', b j ≤ 4 ^ (R \ R').card :=
      (prod_le_prod₀ (fun j _ => (hb j).1) (fun j _ => (hb j).2)).trans_eq (by simp)
    calc _ ≤ 4 ^ (L \ L').card * 4 ^ (R \ R').card :=
          mul_le_mul hp1 hp2 (prod_nonneg fun j _ => (hb j).1) (by positivity)
      _ = 4 ^ ((L \ L').card + (R \ R').card) := (pow_add _ _ _).symm
      _ ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by
          rw [← card_union_of_disjoint (hLR.mono sdiff_subset sdiff_subset)]
          exact (card_le_univ _).trans_eq (Fintype.card_fin 4))
      _ = 256 := by norm_num

open scoped Classical in
private theorem stage_perm_I_full_le (C : SerialChain (Fin 6)) (h : ℝ) (hh_pos : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ}
    (ha : ∀ i : Fin 4, 0 ≤ a i ∧ a i ≤ 4) (hb : ∀ j : Fin 4, 0 ≤ b j ∧ b j ≤ 4)
    (hHit_le : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ 3 * h)
    (hCov_le : ∀ i j : Fin 4, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * h ^ 2) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    bernExp S.bias (fun ω => if stagePerm S side T ω then
      (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm ≤ 16 * 256 * 82 := by
  classical
  intro S P_perm ξ η
  rw [stage_perm_I_full_expand C h s side T L R a b]
  have hterm_le : ∀ L' ∈ L.powerset, ∀ R' ∈ R.powerset,
      (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
        (bernProb S.bias {ω | stagePerm S side T ω ∧
          (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} / (P_perm * h ^ (L'.card + R'.card))) ≤
      256 * 82 := by
    intro L' hL' R' hR'
    have hdisj' : Disjoint L' R' :=
      hLR.mono (mem_powerset.1 hL') (mem_powerset.1 hR')
    have hmom := stage_perm_weak_moment_le C h hh_pos s hs side T (M := 3) (K := 1)
      (by norm_num) (by norm_num) hHit_le hCov_le L' R' ∅ hdisj'
      (disjoint_empty_right _) (disjoint_empty_right _)
    simp only [notMem_empty, false_imp_iff, implies_true, and_true, card_empty,
      add_zero] at hmom
    have hmom' : bernProb S.bias {ω | stagePerm S side T ω ∧
        (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
        (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))} /
          (P_perm * h ^ (L'.card + R'.card)) ≤ 82 := by
      rw [← div_div, div_le_iff₀ (pow_pos hh_pos _)]
      calc _ ≤ (3 ^ 4 + 1 : ℝ) * h ^ (L'.card + R'.card) := hmom
        _ = 82 * h ^ (L'.card + R'.card) := by norm_num
    exact mul_le_mul (complement_product_bound hLR ha hb L' R')
      hmom' (div_nonneg (bernProb_nonneg S.isBias _)
        (mul_nonneg (bernProb_nonneg S.isBias _) (pow_nonneg hh_pos.le _))) (by norm_num)
  calc _ ≤ ∑ _L' ∈ L.powerset, ∑ _R' ∈ R.powerset, (256 * 82 : ℝ) :=
        sum_le_sum fun L' hL' => sum_le_sum fun R' hR' => hterm_le L' hL' R' hR'
    _ = (L.powerset.card * R.powerset.card : ℕ) * (256 * 82) := by
        simp only [sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ (16 : ℝ) * (256 * 82) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast subset_pair_count hLR) (by norm_num)
    _ = 16 * 256 * 82 := by ring

private lemma exists_extra_hit (S : SerialStage (Fin 6)) {ω : Fin S.numEdges → Bool}
    (hbrk : ω ∈ S.breakEvent) {L R L' R' : Finset (Fin 4)} (hLR : Disjoint L R)
    (hl : L' ⊆ L) (hr : R' ⊆ R)
    (hhit : (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
      (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)))
    (hbad : ¬((∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧
      (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R → ¬S.hitsEnd (weakProbe k) ω))) :
    ∃ k ∈ (L' ∪ R')ᶜ, S.hitsEnd (weakProbe k) ω := by
  by_contra hnone
  have hsub (k) (hk : S.hitsEnd (weakProbe k) ω) : k ∈ L' ∨ k ∈ R' := by
    by_contra h
    exact hnone ⟨k, mem_compl.mpr (mt mem_union.mp h), hk⟩
  apply hbad
  refine ⟨fun i hi h => ?_, fun j hj h => ?_, fun k hkL hkR h => ?_⟩
  · rcases hsub i (.inr h) with h' | h'
    · exact S.not_hit_of_break hbrk (hhit.1 i h') h
    · exact disjoint_left.mp hLR hi (hr h')
  · rcases hsub j (.inl h) with h' | h'
    · exact disjoint_right.mp hLR hj (hl h')
    · exact S.not_hit_of_break hbrk h (hhit.2 j h')
  · exact (hsub k h).elim (fun h' => hkL (hl h')) (fun h' => hkR (hr h'))

open scoped Classical in
private theorem stage_perm_I_diff_le (C : SerialChain (Fin 6)) (h : ℝ) (hh_pos : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ}
    (ha : ∀ i : Fin 4, 0 ≤ a i ∧ a i ≤ 4) (hb : ∀ j : Fin 4, 0 ≤ b j ∧ b j ≤ 4)
    (hHit_le : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ 3 * h)
    (hCov_le : ∀ i j : Fin 4, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * h ^ 2) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    let A_LR' (ω : Fin S.numEdges → Bool) : Prop :=
      (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧
      (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R → ¬S.hitsEnd (weakProbe k) ω)
    bernExp S.bias (fun ω => if stagePerm S side T ω ∧ ¬A_LR' ω then
      (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm ≤
      16 * 256 * 328 * h := by
  classical
  intro S P_perm ξ η A_LR'
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hξ_prod : ∀ (L' : Finset (Fin 4)) (ω : Fin S.numEdges → Bool),
      ∏ i ∈ L', ξ i ω =
        (if ∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i) then (1 : ℝ) else 0) / h ^ L'.card := by
    intro L' ω; simp only [ξ, prod_div_distrib, prod_const, prod_boole]
    congr 1; exact ite_cond_congr rfl
  have hη_prod : ∀ (R' : Finset (Fin 4)) (ω : Fin S.numEdges → Bool),
      ∏ j ∈ R', η j ω =
        (if ∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j) then (1 : ℝ) else 0) / h ^ R'.card := by
    intro R' ω; simp only [η, prod_div_distrib, prod_const, prod_boole]
    congr 1; exact ite_cond_congr rfl
  have hprod_exp_pt : ∀ ω, (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) =
      ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
        (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) * ((∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω)) := by
    intro ω
    have h1 : ∏ i ∈ L, (a i + ξ i ω) = ∏ i ∈ L, (ξ i ω + a i) :=
      prod_congr rfl fun _ _ => add_comm _ _
    have h2 : ∏ j ∈ R, (b j + η j ω) = ∏ j ∈ R, (η j ω + b j) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [h1, h2, prod_add (f := fun i => ξ i ω) (g := a),
      prod_add (f := fun j => η j ω) (g := b), sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hpt_le : ∀ ω, (if stagePerm S side T ω ∧ ¬A_LR' ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) ≤
      ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset, ∑ k ∈ (L' ∪ R')ᶜ,
        ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) / h ^ (L'.card + R'.card)) *
          (if stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω
            then 1 else 0) := by
    intro ω
    by_cases hcond : stagePerm S side T ω ∧ ¬A_LR' ω
    · rw [ite_eq_left_iff.2 fun h => absurd hcond h, hprod_exp_pt ω]
      refine sum_le_sum fun L' hL' => sum_le_sum fun R' hR' => ?_
      by_cases hLR_hit : (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
          (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j))
      · obtain ⟨k, hk, hkE⟩ := exists_extra_hit S hcond.1.1 hLR (mem_powerset.mp hL')
          (mem_powerset.mp hR') hLR_hit hcond.2
        have hterm_eq : (∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) *
            ((∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω)) =
            ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) / h ^ (L'.card + R'.card)) *
              (if stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
                  (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω
                then 1 else 0) := by
          rw [hξ_prod, hη_prod, div_mul_div_comm, ite_zero_mul_ite_zero, one_mul, pow_add,
            ite_eq_left_iff.2 (fun h => absurd hLR_hit h),
            ite_eq_left_iff.2 (fun h => absurd ⟨hcond.1, hLR_hit.1, hLR_hit.2, hkE⟩ h)]
          ring
        rw [hterm_eq]
        refine single_le_sum (f := fun m =>
          ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) / h ^ (L'.card + R'.card)) *
            (if stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
                (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe m) ω
              then 1 else 0)) (fun m _ => mul_nonneg (div_nonneg (mul_nonneg
          (prod_nonneg fun i _ => (ha i).1)
          (prod_nonneg fun j _ => (hb j).1)) (by positivity))
          (by split_ifs <;> norm_num)) hk
      · have hzero : (∏ i ∈ L', ξ i ω) * (∏ j ∈ R', η j ω) = 0 := by
          rw [hξ_prod, hη_prod, div_mul_div_comm, ite_zero_mul_ite_zero,
            ite_eq_right_iff.2 (fun h => absurd h hLR_hit), zero_div]
        rw [hzero, mul_zero]
        exact sum_nonneg fun m _ => mul_nonneg (div_nonneg (mul_nonneg
          (prod_nonneg fun i _ => (ha i).1)
          (prod_nonneg fun j _ => (hb j).1)) (by positivity))
          (by split_ifs <;> norm_num)
    · rw [ite_eq_right_iff.2 fun h => absurd h hcond]
      exact sum_nonneg fun L' _ => sum_nonneg fun R' _ =>
        sum_nonneg fun k _ => mul_nonneg (div_nonneg (mul_nonneg
          (prod_nonneg fun i _ => (ha i).1)
          (prod_nonneg fun j _ => (hb j).1)) (by positivity))
          (by split_ifs <;> norm_num)
  calc bernExp S.bias (fun ω => if stagePerm S side T ω ∧ ¬A_LR' ω then
          (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm
      ≤ bernExp S.bias (fun ω => ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset, ∑ k ∈ (L' ∪ R')ᶜ,
          ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j) / h ^ (L'.card + R'.card)) *
            (if stagePerm S side T ω ∧ (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
                (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω
              then 1 else 0)) / P_perm :=
        div_le_div_of_nonneg_right (bernExp_mono S.isBias hpt_le) hP_pos.le
    _ = ∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset, ∑ k ∈ (L' ∪ R')ᶜ,
          ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j)) *
            (bernProb S.bias {ω | stagePerm S side T ω ∧
              (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω} /
              (P_perm * h ^ (L'.card + R'.card))) := by
        rw [bernExp_finset_sum, sum_div]
        refine sum_congr rfl fun L' _ => ?_
        rw [bernExp_finset_sum, sum_div]
        refine sum_congr rfl fun R' _ => ?_
        rw [bernExp_finset_sum, sum_div]
        refine sum_congr rfl fun k _ => ?_
        rw [bernExp_const_mul, bernExp_ite_one]; ring
    _ ≤ ∑ _L' ∈ L.powerset, ∑ _R' ∈ R.powerset, (256 * 328 * h : ℝ) := by
        refine sum_le_sum fun L' hL' => sum_le_sum fun R' hR' => ?_
        have hdisj' : Disjoint L' R' :=
          hLR.mono (mem_powerset.1 hL') (mem_powerset.1 hR')
        have hk_le : ∀ k ∈ (L' ∪ R')ᶜ,
            ((∏ i ∈ L \ L', a i) * (∏ j ∈ R \ R', b j)) *
              (bernProb S.bias {ω | stagePerm S side T ω ∧
                (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
                (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω} /
                (P_perm * h ^ (L'.card + R'.card))) ≤ 256 * (82 * h) := by
          intro k hk
          simp only [mem_compl, mem_union, not_or] at hk
          have hmom := stage_perm_weak_moment_le C h hh_pos s hs side T (M := 3) (K := 1)
            (by norm_num) (by norm_num) hHit_le hCov_le L' R' {k} hdisj'
            (disjoint_singleton_right.2 hk.1) (disjoint_singleton_right.2 hk.2)
          simp only [mem_singleton, forall_eq, card_singleton] at hmom
          have hmom' : bernProb S.bias {ω | stagePerm S side T ω ∧
              (∀ i ∈ L', ω ∈ S.hitEvent false (weakProbe i)) ∧
              (∀ j ∈ R', ω ∈ S.hitEvent true (weakProbe j)) ∧ S.hitsEnd (weakProbe k) ω} /
              (P_perm * h ^ (L'.card + R'.card)) ≤ 82 * h := by
            rw [← div_div, div_le_iff₀ (pow_pos hh_pos _)]
            calc _ ≤ (3 ^ 4 + 1 : ℝ) * h ^ (L'.card + R'.card + 1) := hmom
              _ = 82 * h * h ^ (L'.card + R'.card) := by rw [pow_succ]; ring
          exact mul_le_mul (complement_product_bound hLR ha hb L' R')
            hmom' (div_nonneg (bernProb_nonneg S.isBias _) (by positivity)) (by norm_num)
        have hcardc : ((L' ∪ R')ᶜ).card ≤ 4 :=
          (card_le_univ _).trans_eq (Fintype.card_fin 4)
        calc _ ≤ ∑ _k ∈ (L' ∪ R')ᶜ, (256 * (82 * h)) := sum_le_sum hk_le
          _ = (((L' ∪ R')ᶜ).card : ℝ) * (256 * (82 * h)) := by simp
          _ ≤ 4 * (256 * (82 * h)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardc)
              (by positivity)
          _ = 256 * 328 * h := by ring
    _ = (L.powerset.card * R.powerset.card : ℕ) * (256 * 328 * h) := by
        simp only [sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ (16 : ℝ) * (256 * 328 * h) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast subset_pair_count hLR) (by positivity)
    _ = 16 * 256 * 328 * h := by ring

open scoped Classical in
/-- Bound the retained expectation and the cost of discarded hits. -/
theorem stage_perm_trunc_bounds (C : SerialChain (Fin 6)) (h : ℝ) (hh_pos : 0 < h)
    (s : Fin C.len) (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    {L R : Finset (Fin 4)} (hLR : Disjoint L R) {a b : Fin 4 → ℝ}
    (ha : ∀ i : Fin 4, 0 ≤ a i ∧ a i ≤ 4) (hb : ∀ j : Fin 4, 0 ≤ b j ∧ b j ≤ 4)
    (hHit_le : ∀ i : Fin 4, (C.stages s).hitProb (weakProbe i) ≤ 3 * h)
    (hCov_le : ∀ i j : Fin 4, i ≠ j → (C.stages s).hitCov (weakProbe i) (weakProbe j) ≤ 1 * h ^ 2) :
    let S := C.stages s
    let P_perm := bernProb S.bias {ω | stagePerm S side T ω}
    let ξ (i : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent false (weakProbe i) then 1 else 0) / h
    let η (j : Fin 4) (ω : Fin S.numEdges → Bool) : ℝ :=
      (if ω ∈ S.hitEvent true (weakProbe j) then 1 else 0) / h
    let A_LR' (ω : Fin S.numEdges → Bool) : Prop :=
      (∀ i ∈ L, ω ∉ S.hitEvent true (weakProbe i)) ∧
      (∀ j ∈ R, ω ∉ S.hitEvent false (weakProbe j)) ∧
      (∀ k : Fin 4, k ∉ L → k ∉ R → ¬S.hitsEnd (weakProbe k) ω)
    let I_LR : ℝ := bernExp S.bias (fun ω => if stagePerm S side T ω ∧ A_LR' ω then
      (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm
    let I_full : ℝ := bernExp S.bias (fun ω => if stagePerm S side T ω then
      (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm
    0 ≤ I_LR ∧ I_full ≤ 16 * 256 * 82 ∧
      0 ≤ I_full - I_LR ∧ I_full - I_LR ≤ 16 * 256 * 328 * h := by
  classical
  intro S P_perm ξ η A_LR' I_LR I_full
  have hP_pos : 0 < P_perm := stagePerm_pos hs side T
  have hI_LR_nn : 0 ≤ I_LR := div_nonneg (bernExp_nonneg S.isBias fun ω => by
    split_ifs
    · exact mul_nonneg
        (prod_nonneg fun i _ => add_nonneg (ha i).1 (by dsimp [ξ]; positivity))
        (prod_nonneg fun j _ => add_nonneg (hb j).1 (by dsimp [η]; positivity))
    · exact le_rfl) hP_pos.le
  have hsub_eq : I_full - I_LR = bernExp S.bias (fun ω =>
      if stagePerm S side T ω ∧ ¬A_LR' ω then
        (∏ i ∈ L, (a i + ξ i ω)) * (∏ j ∈ R, (b j + η j ω)) else 0) / P_perm := by
    dsimp only [I_full, I_LR]
    rw [← sub_div, ← bernExp_sub]
    congr 1; refine bernExp_congr S.bias fun ω => ?_
    by_cases hp : stagePerm S side T ω <;> by_cases hA : A_LR' ω <;> simp [hp, hA]
  have hdiff_nn : 0 ≤ I_full - I_LR := by
    rw [hsub_eq]
    exact div_nonneg (bernExp_nonneg S.isBias fun ω => by
      split_ifs
      · exact mul_nonneg
          (prod_nonneg fun i _ => add_nonneg (ha i).1 (by dsimp [ξ]; positivity))
          (prod_nonneg fun j _ => add_nonneg (hb j).1 (by dsimp [η]; positivity))
      · exact le_rfl) hP_pos.le
  refine ⟨hI_LR_nn, stage_perm_I_full_le C h hh_pos s hs side T hLR ha hb hHit_le hCov_le,
    hdiff_nn, ?_⟩
  rw [hsub_eq]
  exact stage_perm_I_diff_le C h hh_pos s hs side T hLR ha hb hHit_le hCov_le

/-- Estimate both segment products using one product on the disjoint union. -/
theorem stage_perm_prod_approx {L R : Finset (Fin 4)} (hLR : Disjoint L R)
    {u u' v v' : Fin 4 → ℝ} {h : ℝ} (hh_pos : 0 < h)
    (hu : ∀ i : Fin 4, |u i| ≤ 7 ∧ |u' i| ≤ 7 ∧ |u i - u' i| ≤ 18 * h)
    (hv : ∀ j : Fin 4, |v j| ≤ 7 ∧ |v' j| ≤ 7 ∧ |v j - v' j| ≤ 18 * h) :
    |(∏ i ∈ L, u i) * (∏ j ∈ R, v j) - (∏ i ∈ L, u' i) * (∏ j ∈ R, v' j)| ≤ 100000 * h := by
  let mix (u v : Fin 4 → ℝ) (i : Fin 4) := if i ∈ L then u i else v i
  have hp (f g) : (∏ i ∈ L, f i) * (∏ j ∈ R, g j) = ∏ k ∈ L ∪ R, mix f g k := by
    rw [prod_union hLR]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => (ite_eq_left hi).symm)
      (prod_congr rfl fun j hj => (ite_eq_right (disjoint_right.mp hLR hj)).symm)
  have hmix (i) : |mix u v i| ≤ 7 ∧ |mix u' v' i| ≤ 7 ∧
      |mix u v i - mix u' v' i| ≤ 18 * h := by
    unfold mix
    split
    · exact hu i
    · exact hv i
  rw [hp, hp]
  refine (abs_prod_sub_prod_le_of_abs_sub_le _ (fun i _ => (hmix i).1)
    (fun i _ => (hmix i).2.1) (fun i _ => (hmix i).2.2)).trans ?_
  have hc : (L ∪ R).card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
  calc _ ≤ 4 * 7 ^ 3 * (18 * h) := by
          gcongr
          · exact_mod_cast hc
          · norm_num
          · omega
    _ ≤ 100000 * h := by linarith only [hh_pos]

end Percolation.BondChain
