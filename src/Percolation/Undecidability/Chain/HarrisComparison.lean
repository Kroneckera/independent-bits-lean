/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.HNorm
public import Percolation.Undecidability.Chain.HitCovariance

/-!
# Comparing the two stage laws

Parallel stages have independent hits. On an exceptional stage the four possible hit
patterns have errors of the same magnitude, the hit covariance. Erasing a free pair
moves only the mass of that pair. Harris controls the cost of excluding breaks.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {S : SerialStage (Fin 6)} {i j : Fin 6} {h : ℝ}

/-- The weighted cost of the stage, counting each pair once. -/
noncomputable def pairCost (S : SerialStage (Fin 6)) (h : ℝ) :=
  ∑ i : Fin 6, ∑ j : Fin 6, if i < j then
    (S.freePairProb i j + S.hitCov i j) / h ^ (weakWeight i + weakWeight j) else 0

private theorem single_cost (C : SerialChain (Fin 6)) (z : Fin C.len) (hh : 0 < h) (hij : i < j) :
    ((C.stages z).freePairProb i j + (C.stages z).hitCov i j) / h ^ (weakWeight i + weakWeight j) ≤
      pairCost (C.stages z) h := by
  let f (u v : Fin 6) := if u < v then
    ((C.stages z).freePairProb u v + (C.stages z).hitCov u v) / h ^ (weakWeight u + weakWeight v)
    else 0
  have hf (u v) : 0 ≤ f u v := by
    unfold f; split
    · exact div_nonneg (add_nonneg (bernProb_nonneg (C.stages z).isBias _)
        (hitCov_nonneg C z u v)) (pow_nonneg hh.le _)
    · exact le_rfl
  refine le_trans (b := f i j) (by simp only [f, hij, ↓reduceIte, le_refl]) ?_
  exact (single_le_sum (f := f i) (fun v _ => hf i v) (mem_univ j)).trans
    (single_le_sum (f := fun u => ∑ v, f u v) (fun u _ => sum_nonneg fun v _ => hf u v)
      (mem_univ i))

private theorem zero_hit (hs : PairSupport S i j) {k : Fin 6} (hi : k ≠ i) (hj : k ≠ j) :
    S.hitProb k = 0 := by
  have h : {ω | S.hitsEnd k ω} = ∅ := Set.eq_empty_of_forall_notMem fun _ => hs.no_hit hi hj
  rw [SerialStage.hitProb, h, bernProb_empty]

private theorem pattern_cost (hij : i ≠ j) (hs : PairSupport S i j) (H : Finset (Fin 6))
    (hH : H ⊆ {i, j}) (hn : 0 ≤ S.hitCov i j) :
    |(uncondIntactWeight S - S.compIntactWeight) (.intact H)| = S.hitCov i j := by
  classical
  let A (k) := {ω | S.hitsEnd k ω}
  let P (k) := if k ∈ H then A k else (A k)ᶜ
  have hp (k) : bernProb S.bias (P k) = if k ∈ H then S.hitProb k else S.missProb k := by
    unfold P; split
    · rfl
    · exact bernProb_compl _ _
  have he : {ω | hitRecord S ω = .intact H} = P i ∩ P j := by
    ext ω
    have hx (k) : ω ∈ P k ↔ (S.hitsEnd k ω ↔ k ∈ H) := by
      by_cases h : k ∈ H <;> simp [P, A, h]
    simp only [Set.mem_ofPred_eq, hitRecord, StageOutcome.intact.injEq, Finset.ext_iff,
      mem_filter, mem_univ, true_and, Set.mem_inter_iff, hx]
    refine ⟨fun h => ⟨h i, h j⟩, fun h k => ?_⟩
    by_cases hi : k = i
    · exact hi ▸ h.1
    by_cases hj : k = j
    · exact hj ▸ h.2
    exact iff_of_false (hs.no_hit hi hj) (fun hk => by simpa [hi, hj] using hH hk)
  have hc : S.compIntactWeight (.intact H) = bernProb S.bias (P i) * bernProb S.bias (P j) := by
    rw [← prod_pair (f := fun k => bernProb S.bias (P k)) hij,
      prod_subset (subset_univ ({i, j} : Finset (Fin 6))) (f := fun k => bernProb S.bias (P k))]
    · simp_rw [hp]
      rw [prod_ite]
      have h₁ : univ.filter (· ∈ H) = H := by ext; simp
      have h₂ : univ.filter (· ∉ H) = Hᶜ := by ext; simp
      rw [h₁, h₂, SerialStage.compIntactWeight]
    · intro k _ hk
      have hnH : k ∉ H := fun h => hk (hH h)
      simp only [mem_insert, mem_singleton, not_or] at hk
      rw [hp, ite_eq_right hnH, SerialStage.missProb, zero_hit hs hk.1 hk.2, sub_zero]
  rw [Pi.sub_apply, uncondIntactWeight, he, hc, ← bernCov_indicator_one]
  have hn' : |bernCov S.bias ((A i).indicator 1) ((A j).indicator 1)| = S.hitCov i j :=
    abs_of_nonneg hn
  unfold P
  split_ifs
  · exact hn'
  · rw [bernCov_comm, cov_compl_left, abs_neg, bernCov_comm]; exact hn'
  · rw [cov_compl_left, abs_neg]; exact hn'
  · rw [cov_compl_both]; exact hn'

private theorem uncond_error (hh : 0 < h) (hh1 : h ≤ 1) (hij : i ≠ j)
    (hs : PairSupport S i j) (hn : 0 ≤ S.hitCov i j) :
    stageHNorm h (uncondIntactWeight S - S.compIntactWeight) ≤
      4 * (S.hitCov i j / h ^ (weakWeight i + weakWeight j)) := by
  classical
  rw [stageHNorm, sum_stageOutcome]
  have hb (L R : Finset (Fin 6)) (p : Option (Sym2 (Fin 6))) :
      (uncondIntactWeight S - S.compIntactWeight) (.broken L R p) = 0 := by
    simp [uncondIntactWeight, hitRecord, SerialStage.compIntactWeight]
  simp only [hb, abs_zero, mul_zero, sum_const_zero, add_zero]
  rw [← sum_subset (subset_univ ({i, j} : Finset (Fin 6)).powerset)]
  · refine le_trans (b := ∑ _ ∈ ({i, j} : Finset (Fin 6)).powerset,
        S.hitCov i j / h ^ (weakWeight i + weakWeight j)) (sum_le_sum fun H hH => ?_) ?_
    · have hsub := mem_powerset.mp hH
      rw [pattern_cost hij hs H hsub hn, StageOutcome.incidenceCount, zpow_neg, zpow_natCast,
        inv_mul_eq_div, ← sum_pair (f := weakWeight) hij, ← card_inter_weakProbeSet]
      exact div_le_div_of_nonneg_left hn (pow_pos hh _) (pow_le_pow_of_le_one hh.le hh1
        (card_le_card (inter_subset_inter_right hsub)))
    · rw [sum_const, card_powerset, card_pair hij, nsmul_eq_mul]; norm_num
  · intro H _ hnH
    obtain ⟨k, hk, hne⟩ := not_subset.mp (mt mem_powerset.mpr hnH)
    simp only [mem_insert, mem_singleton, not_or] at hne
    have hemp : {ω | hitRecord S ω = .intact H} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hw => ?_
      have he := StageOutcome.intact.inj hw
      rw [← he, mem_filter] at hk
      exact hs.no_hit hne.1 hne.2 hk.2
    rw [Pi.sub_apply, uncondIntactWeight, hemp, bernProb_empty, SerialStage.compIntactWeight,
      prod_eq_zero hk (zero_hit hs hne.1 hne.2), zero_mul, sub_self, abs_zero, mul_zero]

private theorem trueBreak_record (S : SerialStage (Fin 6)) (o : StageOutcome (Fin 6)) :
    S.trueBreakWeight o = bernProb S.bias {ω | ω ∈ S.breakEvent ∧ S.outcome ω = o} := by
  classical
  cases o with
  | intact H =>
    simp only [SerialStage.trueBreakWeight, StageOutcome.isBroken, Bool.false_eq_true, ↓reduceIte]
    have h : {ω | ω ∈ S.breakEvent ∧ S.outcome ω = .intact H} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun ω hw => by
        have he := hw.2; simp only [SerialStage.outcome, hw.1, ↓reduceIte] at he; contradiction
    rw [h, bernProb_empty]
  | broken L R p =>
    simp only [SerialStage.trueBreakWeight, StageOutcome.isBroken, ↓reduceIte]
    congr 1; ext ω
    refine (and_iff_right_of_imp fun he => ?_).symm
    by_contra hn
    simp only [Set.mem_ofPred_eq, SerialStage.outcome, hn, ↓reduceIte] at he; contradiction

private theorem erased_of_no_pair {ω : Fin S.numEdges → Bool} (hb : ω ∈ S.breakEvent)
    (hn : ¬∃ a b, S.isFreePair a b ω) : S.outcome ω = erasedRecord S ω := by
  simp only [SerialStage.outcome, hb, ↓reduceIte, hn, ↓reduceDIte, erasedRecord]

private theorem records_on_pair (hs : PairSupport S i j) {ω : Fin S.numEdges → Bool}
    (hb : ω ∈ S.breakEvent) (hf : S.isFreePair i j ω) :
    S.outcome ω = .broken ∅ ∅ (some s(i, j)) ∧ erasedRecord S ω = .broken ∅ ∅ none := by
  classical
  have hm (k : Fin 6) : ¬S.hitsEnd k ω := by
    by_cases hi : k = i
    · subst k; exact hf.2.2.1
    by_cases hj : k = j
    · subst k; exact hf.2.2.2
    exact hs.no_hit hi hj
  have hl : (univ.filter fun k => ω ∈ S.hitEvent false k) = ∅ :=
    filter_eq_empty_iff.mpr fun k _ hk => hm k (.inl hk)
  have hr : (univ.filter fun k => ω ∈ S.hitEvent true k) = ∅ :=
    filter_eq_empty_iff.mpr fun k _ hk => hm k (.inr hk)
  have he : ∃ a b, S.isFreePair a b ω := ⟨i, j, hf⟩
  have hx := he.choose_spec.choose_spec
  have hp : s(he.choose, he.choose_spec.choose) = s(i, j) := by
    rcases hs.endpoints hx.1 hx.2.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact congrArg₂ (fun x y => s(x, y)) ha hb
    · exact (congrArg₂ (fun x y => s(x, y)) ha hb).trans Sym2.eq_swap
  simp only [SerialStage.outcome, hb, ↓reduceIte, erasedRecord, he, ↓reduceDIte, hl, hr, hp,
    and_self]

private theorem break_error (hh : 0 < h) (hh1 : h ≤ 1) (hij : i ≠ j) (hs : PairSupport S i j)
    (hb : ∀ ω, S.isFreePair i j ω → ω ∈ S.breakEvent) :
    stageHNorm h (S.trueBreakWeight - S.compBreakWeight) ≤
      2 * (S.freePairProb i j / h ^ (weakWeight i + weakWeight j)) := by
  classical
  let F := {ω | S.isFreePair i j ω}
  let a : StageOutcome (Fin 6) := .broken ∅ ∅ (some s(i, j))
  let b : StageOutcome (Fin 6) := .broken ∅ ∅ none
  have hdiff (o) : (S.trueBreakWeight - S.compBreakWeight) o =
      (if a = o then S.freePairProb i j else 0) - (if b = o then S.freePairProb i j else 0) := by
    rw [Pi.sub_apply, trueBreak_record, compBreakWeight_eq_record]
    have h (X : (Fin S.numEdges → Bool) → StageOutcome (Fin 6)) (x : StageOutcome (Fin 6))
        (hx : ∀ ω ∈ F, X ω = x) :
        bernProb S.bias {ω | ω ∈ S.breakEvent ∧ X ω = o} =
          (if x = o then S.freePairProb i j else 0) +
            bernProb S.bias ({ω | ω ∈ S.breakEvent ∧ X ω = o} \ F) := by
      rw [← bernProb_inter_add_bernProb_diff _ _ F]
      congr 1
      split_ifs with he
      · exact congrArg _ (Set.ext fun ω =>
          ⟨And.right, fun hf => ⟨⟨hb ω hf, (hx ω hf).trans he⟩, hf⟩⟩)
      · have hemt : {ω | ω ∈ S.breakEvent ∧ X ω = o} ∩ F = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω hw => he ((hx ω hw.2).symm.trans hw.1.2)
        rw [hemt, bernProb_empty]
    rw [h S.outcome a (fun ω hf => (records_on_pair hs (hb ω hf) hf).1),
      h (erasedRecord S) b (fun ω hf => (records_on_pair hs (hb ω hf) hf).2)]
    have he : {ω | ω ∈ S.breakEvent ∧ S.outcome ω = o} \ F =
        {ω | ω ∈ S.breakEvent ∧ erasedRecord S ω = o} \ F := by
      ext ω; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      by_cases hf : S.isFreePair i j ω
      · simp [F, hf]
      have hn : ¬∃ u v, S.isFreePair u v ω := by
        rintro ⟨u, v, hp⟩
        rcases hs.endpoints hp.1 hp.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf hp
        · exact hf (freePair_symm hp)
      exact and_congr (and_congr_right fun h => by rw [erased_of_no_pair h hn]) Iff.rfl
    rw [he, add_sub_add_right_eq_sub]
  have hne : a ≠ b := by simp [a, b]
  have hn : 0 ≤ S.freePairProb i j := bernProb_nonneg S.isBias _
  have ha : a.incidenceCount weakProbeSet = weakWeight i + weakWeight j := by
    have hp : s(i, j).toFinset = {i, j} := by ext; simp
    simp only [a, StageOutcome.incidenceCount, empty_union, hp, card_inter_weakProbeSet,
      sum_pair hij]
  rw [stageHNorm, ← sum_subset (subset_univ ({a, b} : Finset (StageOutcome (Fin 6))))]
  · rw [sum_pair hne, hdiff, hdiff, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_right hne,
      ite_eq_left rfl,
      sub_zero, zero_sub, abs_neg, abs_of_nonneg hn, ha, zpow_neg, zpow_natCast, inv_mul_eq_div,
      show b.incidenceCount weakProbeSet = 0 by simp [b, StageOutcome.incidenceCount],
      Nat.cast_zero, neg_zero, zpow_zero, one_mul, two_mul]
    exact add_le_add le_rfl ((le_div_iff₀ (pow_pos hh _)).mpr
      (mul_le_of_le_one_right hn (pow_le_one₀ hh.le hh1)))
  · intro o _ ho
    simp only [mem_insert, mem_singleton, not_or] at ho
    rw [hdiff, ite_eq_right (Ne.symm ho.1), ite_eq_right (Ne.symm ho.2), sub_self, abs_zero,
      mul_zero]

/-- Both errors on a stage are controlled by its single pair cost. -/
theorem stage_pair_errors (C : SerialChain (Fin 6)) (z : Fin C.len) (hh : 0 < h) (hh1 : h ≤ 1) :
    let S := C.stages z
    stageHNorm h (uncondIntactWeight S - S.compIntactWeight) ≤ 4 * pairCost S h ∧
      stageHNorm h (S.trueBreakWeight - S.compBreakWeight) ≤ 4 * pairCost S h := by
  intro S
  have hn : 0 ≤ pairCost S h := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact div_nonneg (add_nonneg (bernProb_nonneg S.isBias _) (hitCov_nonneg C z i j))
        (pow_nonneg hh.le _)
    · exact le_rfl
  rcases C.stage_kind z with hp | ⟨i, j, hij, hs⟩
  · have hu : uncondIntactWeight S = S.compIntactWeight := by
      funext o; cases o with
      | intact H =>
        rw [uncondIntactWeight, SerialStage.compIntactWeight,
          ← SerialStage.IsParallel.bernProb_hitsEnd_prod S hp H]
        congr 1; ext; simp [hitRecord, Finset.ext_iff]
      | broken L R p => simp [uncondIntactWeight, hitRecord, SerialStage.compIntactWeight]
    have hb : S.trueBreakWeight = S.compBreakWeight := by
      funext o; rw [trueBreak_record, compBreakWeight_eq_record]
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun h => by
        rw [erased_of_no_pair h (by rintro ⟨i, j, hf⟩; exact hp.no_freePair S i j ω hf)]
    rw [hu, hb]; simp only [sub_self, stageHNorm, Pi.zero_apply, abs_zero, mul_zero, sum_const_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨i, j, hlt, hs⟩ : ∃ i j, i < j ∧ PairSupport S i j := by
    rcases hij.lt_or_gt with h | h
    · exact ⟨i, j, h, hs⟩
    · exact ⟨j, i, h, PairSupport.symm hs⟩
  have hχ := hitCov_nonneg C z i j
  have hf : 0 ≤ S.freePairProb i j := bernProb_nonneg S.isBias _
  have hk := single_cost C z hh hlt
  have hb (ω) (hp : S.isFreePair i j ω) : ω ∈ S.breakEvent :=
    Classical.byContradiction fun hn => C.no_freePair_of_intact z ω i j hn hp
  constructor
  · exact (uncond_error hh hh1 hlt.ne hs hχ).trans (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (le_add_of_nonneg_left hf) (pow_nonneg hh.le _)).trans hk)
      (by norm_num))
  · refine (break_error hh hh1 hlt.ne hs hb).trans ?_
    exact mul_le_mul (by norm_num)
      ((div_le_div_of_nonneg_right (le_add_of_nonneg_right hχ) (pow_nonneg hh.le _)).trans hk)
      (div_nonneg hf (pow_nonneg hh.le _)) (by norm_num)

/-- Harris bounds the cost of breaks by their probability times the unconditional hit norm. -/
theorem stage_break_harris (hh : 0 < h) (hh1 : h ≤ 1) (S : SerialStage (Fin 6)) :
    stageHNorm h S.compBreakWeight ≤ stageHNorm h (uncondIntactWeight S) * S.breakProb := by
  rw [stageHNorm_compBreakWeight_eq, stageHNorm_uncondIntactWeight_eq]
  exact sub_nonpos.mp (bernCov_nonpos S.isBias (monotone_stageHitWeight S hh hh1)
    S.isLowerSet_breakEvent.antitone_indicator_one)

end Percolation.BondChain
