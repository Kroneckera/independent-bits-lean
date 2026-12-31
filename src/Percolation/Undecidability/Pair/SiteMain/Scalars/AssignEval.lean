/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.Rows
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Formulas

/-!
# Evaluation of a cleared assignment at the exact scalars

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (UsesOnly eval_append eval_mul eval_smul eval_sub eval_sum)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact evaluation of `clearedAssignPoly` in terms of `StarData.starReading` -/

/-- Exact 55-node Lagrange interpolation `(2)` of `sd.starReading μ` for cut assignment `id`. -/
noncomputable def starCutInterp {n : ℕ} (hn : siteMainOverhead ≤ n) (r : ℝ)
    (μ : Setoid (Fin n) → ℝ) (id : AssignId) : ℝ :=
  let sd := siteMainStarData n hn r
  let o := assignOptCount (assignRole id)
  ∑ j : Fin siteMainLayers,
    ((lagrangeCoeff 54 j : ℝ) * (∏ i ∈ univ.erase j, (1 - layerV r i)) /
      ((lagrangeFact54 : ℝ) * r ^ 108)) *
    (layerB r j) ^ o * sd.starReading μ (tagIdx id j) (tagIdx id j)

private lemma cleared_term_alg {sc omr rem fac cj pj bj sr delta : ℝ}
    (hread : omr * sr = omr - rem * delta) (hfac : fac ≠ 0) :
    (2 * cj) * (sc * (pj * bj / 2) * omr - sc * (pj * bj / 2) * rem * delta) =
      sc * omr * fac * (cj * pj / fac * bj * sr) := by
  have h1 : (2 * cj) * (sc * (pj * bj / 2) * omr - sc * (pj * bj / 2) * rem * delta) =
      sc * (cj * pj) * bj * (omr - rem * delta) := by ring
  rw [h1, ← hread]
  field_simp [hfac]

/-- Exact evaluation of `clearedAssignPoly scaleIdx id` on `y = exactScalarEnv g H (pairConn μ)`:
`y(scaleIdx) * (1 - r)^4950 * 54! * r^108 * starCutInterp hn r μ id`. -/
theorem eval_clearedAssignPoly_exact {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ} (hsum : ∑ π, μ π = 1)
    (hnn : ∀ π, 0 ≤ μ π) (ha_pos : 0 < exactA g H (pairConn μ (scalarVar idxS))
      (pairConn μ (scalarVar idxX)))
    {scaleIdx : ℕ} (_hs : scaleIdx < siteMainUsedScalars) (id : AssignId) :
    let s := pairConn μ (scalarVar idxS)
    let x := pairConn μ (scalarVar idxX)
    let a := exactA g H s x
    let r := a ^ 2000
    let y := exactScalarEnv g H (pairConn μ)
    (clearedAssignPoly scaleIdx id).eval y =
      y (scalarVar scaleIdx) * (1 - r) ^ 4950 * ((lagrangeFact54 : ℝ) * r ^ 108) *
        starCutInterp hn r μ id := by
  dsimp only
  set s := pairConn μ (scalarVar idxS)
  set x := pairConn μ (scalarVar idxX)
  set a := exactA g H s x
  set r := a ^ 2000
  set y := exactScalarEnv g H (pairConn μ)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    unfold s scalarVar scalarRoot scalarLeaf pairConn
    have hlt := scalarLeaf_lt_overhead_of_lt_used (k := idxS)
      (by unfold idxS siteMainUsedScalars; omega)
    unfold scalarLeaf at hlt
    simp only [show scalarBase < n by omega, show scalarBase + 1 + idxS < n by omega]
    exact ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold x scalarVar scalarRoot scalarLeaf pairConn
    have hlt := scalarLeaf_lt_overhead_of_lt_used (k := idxX)
      (by unfold idxX siteMainUsedScalars; omega)
    unfold scalarLeaf at hlt
    simp only [show scalarBase < n by omega, show scalarBase + 1 + idxX < n by omega]
    exact ⟨lawProb_nonneg hnn _, lawProb_le_one hnn hsum _⟩
  have ha_sm : a ≤ 1 / 1000000 := exactA_le_small hg hH hs_mem hx_mem
  have hr_pos : 0 < r := pow_pos ha_pos 2000
  have h1mr_pos : 0 < 1 - r := sub_pos.2
    ((pow_le_pow_of_le_one ha_pos.le (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 2000)).trans_lt
      (by linarith))
  have hfac_pos : (0 : ℝ) < (lagrangeFact54 : ℝ) * r ^ 108 :=
    mul_pos (by exact_mod_cast Nat.factorial_pos 54) (pow_pos hr_pos 108)
  have hconn_star : ∀ s₁ s₂ : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide,
      (connPoly (starSlotIdx s₁) (starSlotIdx s₂)).eval y =
        connProb μ ((siteMainStarData n hn r).loc s₁) ((siteMainStarData n hn r).loc s₂) := by
    intro s₁ s₂
    have h1 : starSlotIdx s₁ < scalarBase := starSlotIdx_lt_scalarBase s₁
    have h2 : starSlotIdx s₂ < scalarBase := starSlotIdx_lt_scalarBase s₂
    have heq : (connPoly (starSlotIdx s₁) (starSlotIdx s₂)).eval y =
        (connPoly (starSlotIdx s₁) (starSlotIdx s₂)).eval (pairConn μ) := by
      refine UsesOnly.eval_congr (S := {e | y e = pairConn μ e}) ?_ fun _ ha => ha
      intro t ht e he
      refine exactScalarEnv_of_ne_gate g H (pairConn μ) e fun k hEq => ?_
      unfold connPoly at ht
      split_ifs at ht with hEq'
      · simp only [PolyList.const, List.mem_singleton] at ht; subst ht; simp at he
      · simp only [PolyList.var, List.mem_singleton] at ht; subst ht
        simp only [List.mem_singleton] at he; subst he
        have hf := congrArg Prod.fst hEq
        unfold pairVar scalarVar scalarRoot at hf; split_ifs at hf <;> omega
    rw [heq, eval_connPoly_pairConn μ hsum
      (h1.trans_le (by have := scalarBase_add_leaves_lt_overhead; omega))
      (h2.trans_le (by have := scalarBase_add_leaves_lt_overhead; omega))]
    rfl
  set remIdx := match id with | .tripleSepOmit _ _ => idxOneMinusRPow 33 | _ => idxOneMinusRPow 35
  set denExp := match id with | .tripleSepOmit _ _ => 4916 | _ => 4914
  set remExp := match id with | .tripleSepOmit _ _ => 34 | _ => 36
  have hrem_val : y (scalarVar remIdx) = (1 - r) ^ remExp := by
    cases id <;>
    · dsimp only [y, remIdx, remExp]
      rw [exactScalarEnv_scalarVar g H (pairConn μ)
        (by unfold idxOneMinusRPow siteMainUsedScalars; omega)]
      exact exactScalarVal_idxOneMinusRPow g H s x (by omega)
  have h4950_split : (1 - r) ^ 4950 = (1 - r) ^ remExp * (1 - r) ^ denExp := by
    dsimp only [remExp, denExp]; cases id <;> rw [← pow_add] <;> rfl
  have homr4950 : y (scalarVar (idxOMRExp 2)) = (1 - r) ^ 4950 := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ)
      (by unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega)]
    exact exactScalarVal_idxOMRExp g H s x ⟨2, by omega⟩
  have ho_lt : assignOptCount (assignRole id) < 19 := by
    unfold assignOptCount
    exact (card_le_univ _).trans_lt (by rw [card_port18]; omega)
  have hsum_lhs : (clearedAssignPoly scaleIdx id).eval y =
      ∑ j : Fin siteMainLayers,
        let coeff := 2 * lagrangeCoeff 54 j
        let tIdx := tagIdx id j
        let tL := starSlotIdx (.tagL tIdx)
        let tR := starSlotIdx (.tagR tIdx)
        let cIdx := starSlotIdx .rootC
        let dIdx := starSlotIdx .rootD
        let delta := ((PolyList.sub (PolyList.sub (connPoly cIdx dIdx) (connPoly tL dIdx))
          (connPoly cIdx tR)) ++ (connPoly tL tR))
        let prodScale := PolyList.mul (sVar scaleIdx)
          (sVar (idxLagBHalf j.val (assignOptCount (assignRole id))))
        (PolyList.smul coeff (PolyList.sub (PolyList.mul prodScale (sVar (idxOMRExp 2)))
          (PolyList.mul (PolyList.mul prodScale (sVar remIdx)) delta))).eval y := by
    have hmap : ∀ f : Fin siteMainLayers → PolyList (ℕ × ℕ),
        (((List.finRange siteMainLayers).map f).map fun p => p.eval y).sum =
          ∑ j : Fin siteMainLayers, (f j).eval y := fun f => by
      rw [List.map_map, ← Fin.sum_univ_def]; rfl
    unfold clearedAssignPoly
    rw [eval_sum]
    exact hmap _
  rw [hsum_lhs]
  unfold starCutInterp
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt; unfold siteMainLayers at hj
  simp only [eval_smul, eval_sub, eval_mul, eval_append, eval_sVar, hconn_star]
  have hlb : y (scalarVar (idxLagBHalf j.val (assignOptCount (assignRole id)))) =
      (∏ i ∈ univ.erase j, (1 - layerV r i)) * (layerB r j) ^ (assignOptCount (assignRole
        id)) / 2 := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ)
      (by unfold idxLagBHalf siteMainUsedScalars; omega)]
    exact exactScalarVal_idxLagBHalf g H s x j ho_lt
  have hdec : decodeTagIdx (tagIdx id j) = some (j, assignToFin id) := by
    unfold decodeTagIdx tagIdx
    have hne : 1 + j.val * siteMainAssigns + (assignToFin id).val ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    have ha := (assignToFin id).isLt
    exact congrArg some (Prod.ext
      (Fin.ext (by dsimp; unfold siteMainAssigns at ha ⊢; omega))
      (Fin.ext (by dsimp; unfold siteMainAssigns at ha ⊢; omega)))
  have hden_star : (∏ idx ∈ (siteMainStarData n hn r).setL (tagIdx id j),
        (1 - ((siteMainStarData n hn r).arm idx).rateX)) *
      (∏ idx ∈ (siteMainStarData n hn r).setR (tagIdx id j),
        (1 - ((siteMainStarData n hn r).arm idx).rateX)) = (1 - r) ^ denExp := by
    simp only [siteMainStarData, prod_const, ← pow_add, card_disabledArms_false,
      card_disabledArms_true, hdec, finToAssign_assignToFin]
    cases id <;> rfl
  set delta := connProb μ ((siteMainStarData n hn r).loc .rootC)
      ((siteMainStarData n hn r).loc .rootD) -
    connProb μ ((siteMainStarData n hn r).loc (.tagL (tagIdx id j)))
      ((siteMainStarData n hn r).loc .rootD) -
    connProb μ ((siteMainStarData n hn r).loc .rootC)
      ((siteMainStarData n hn r).loc (.tagR (tagIdx id j))) +
    connProb μ ((siteMainStarData n hn r).loc (.tagL (tagIdx id j)))
      ((siteMainStarData n hn r).loc (.tagR (tagIdx id j)))
  have hread_mul : (1 - r) ^ 4950 *
      (siteMainStarData n hn r).starReading μ (tagIdx id j) (tagIdx id j) =
      (1 - r) ^ 4950 - (1 - r) ^ remExp * delta := by
    unfold StarData.starReading StarData.c StarData.d StarData.tagL StarData.tagR
    rw [hden_star]
    have hden_ne : (1 - r) ^ denExp ≠ 0 := pow_ne_zero _ h1mr_pos.ne'
    change (1 - r) ^ 4950 * (1 - delta / (1 - r) ^ denExp) = _
    rw [mul_sub, mul_one, h4950_split, mul_div_assoc', mul_assoc, mul_comm ((1 - r) ^ denExp),
      ← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
  rw [hlb, homr4950, hrem_val]
  push_cast
  exact cleared_term_alg hread_mul hfac_pos.ne'

end Percolation.SiteMain
