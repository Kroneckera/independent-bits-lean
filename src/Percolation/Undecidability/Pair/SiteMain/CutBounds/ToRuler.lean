/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Brackets

/-!
# Recovering ruler tolerances from the weighted cut rows

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma divide_cut_res {a s : ℝ} (hp : RulerParams a s) {g e l : ℕ}
    (he : e ≤ 3) (hl : l ≤ 18) {C : ℝ} (hC : 1 ≤ C) {K : ℝ} (hK : 0 ≤ K) (hK_le : K ≤ 100)
    {raw target : ℝ}
    (hres : |raw| ≤ ((a ^ 2) ^ g * a ^ siteMainM) / 500)
    (happ : |raw - C * (cutWeight a g e l * target)| ≤ K * (cutWeight a g e l * a ^ 10)) :
    |target| ≤ a ^ e := by
  have hM : e ≤ siteMainM := by unfold siteMainM; omega
  have hcw_pos : 0 < cutWeight a g e l := cutWeight_pos hp g e l
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have htri : |C * (cutWeight a g e l * target)| ≤
      |raw| + |raw - C * (cutWeight a g e l * target)| := by
    have := abs_sub_le (C * (cutWeight a g e l * target)) raw 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this
    linarith only [this]
  have hW_le : ((a ^ 2) ^ g * a ^ siteMainM) / 500 ≤
      C * cutWeight a g e l * (4 / 500 * a ^ e) := by
    have h1 := cutWeight_mul_a_pow_ge hp (g := g) hM hl
    have h2 : ((a ^ 2) ^ g * a ^ siteMainM) / 500 ≤ cutWeight a g e l * (4 / 500 * a ^ e) := by
      linarith only [h1]
    have h3 : cutWeight a g e l * (4 / 500 * a ^ e) ≤
        C * cutWeight a g e l * (4 / 500 * a ^ e) := by
      have hnn : 0 ≤ cutWeight a g e l * (4 / 500 * a ^ e) :=
        mul_nonneg hcw_pos.le (mul_nonneg (by norm_num) (pow_nonneg hp.a_pos.le e))
      rw [mul_assoc]
      exact le_mul_of_one_le_left hnn hC
    exact h2.trans h3
  have ha10_le : K * a ^ 10 ≤ C * (1 / 2 * a ^ e) := by
    have ha_sm := a_le_inv_million hp
    have ha7 : a ^ (10 - e) ≤ (1000000 : ℝ)⁻¹ :=
      (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 1 ≤ 10 - e)).trans
        (by rw [pow_one]; exact ha_sm)
    have h1 : a ^ 10 = a ^ e * a ^ (10 - e) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have h2 : K * a ^ 10 ≤ 1 / 2 * a ^ e := by
      rw [h1]
      have : K * a ^ (10 - e) ≤ 1 / 2 := by
        nlinarith only [hK, hK_le, ha7, pow_nonneg hp.a_pos.le (10 - e)]
      nlinarith only [this, pow_nonneg hp.a_pos.le e]
    exact h2.trans (le_mul_of_one_le_left (mul_nonneg (by norm_num) (pow_nonneg hp.a_pos.le e)) hC)
  have hsum : (C * cutWeight a g e l) * |target| ≤ (C * cutWeight a g e l) * a ^ e := by
    have hL : |C * (cutWeight a g e l * target)| = (C * cutWeight a g e l) * |target| := by
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hC_pos hcw_pos)]
    have hR : K * (cutWeight a g e l * a ^ 10) ≤ C * cutWeight a g e l * (1 / 2 * a ^ e) := by
      calc K * (cutWeight a g e l * a ^ 10) = cutWeight a g e l * (K * a ^ 10) := by ring
        _ ≤ cutWeight a g e l * (C * (1 / 2 * a ^ e)) :=
            mul_le_mul_of_nonneg_left ha10_le hcw_pos.le
        _ = C * cutWeight a g e l * (1 / 2 * a ^ e) := by ring
    have htot : (C * cutWeight a g e l) * |target| ≤
        C * cutWeight a g e l * (4 / 500 * a ^ e) + C * cutWeight a g e l * (1 / 2 * a ^ e) := by
      linarith only [htri, hL, hres, hW_le, happ, hR]
    have hcoef : (4 / 500 : ℝ) * a ^ e + 1 / 2 * a ^ e ≤ a ^ e := by
      linarith only [pow_nonneg hp.a_pos.le e]
    calc (C * cutWeight a g e l) * |target|
        ≤ C * cutWeight a g e l * (4 / 500 * a ^ e + 1 / 2 * a ^ e) := by
          rw [mul_add]; exact htot
      _ ≤ (C * cutWeight a g e l) * a ^ e :=
          mul_le_mul_of_nonneg_left hcoef (mul_pos hC_pos hcw_pos).le
  exact le_of_mul_le_mul_left hsum (mul_pos hC_pos hcw_pos)

private theorem CutResidual.to_bound {a s raw target : ℝ} {g e : ℕ}
    (h : CutResidual a g e raw target) (hp : RulerParams a s)
    (hrow : |raw| ≤ ((a ^ 2) ^ g * a ^ siteMainM) / 500) : |target| ≤ a ^ e := by
  obtain ⟨l, C, K, he, hl, hC, -, hK, hk, hres⟩ := h
  exact divide_cut_res hp he hl hC hK hk hrow hres

/-! ### Direction 1 (Soundness): `fixedCutRows` bounds → `RulerCutBounds val a s a (a ^ 3)` -/

/-- **Cut-bound extraction from `fixedCutRows`**:
given `CutInterpApprox` at tolerance `a ^ 50` and `|R.eval y| ≤ y (scalarVar idxW) / 500` on every
`R ∈ fixedCutRows`, deduce all 12 families of `RulerCutBounds val a s a (a ^ 3)`. -/
theorem rulerCutBounds_of_fixedCutRows {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) {val : RulerCut → ℝ}
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    (hcut : ∀ R ∈ fixedCutRows,
      |R.eval (exactScalarEnv g H (pairConn μ))| ≤
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) / 500) :
    RulerCutBounds val a s a (a ^ 3) := by
  set y := exactScalarEnv g H (pairConn μ)
  have hyW : y (scalarVar idxW) = (a ^ 2) ^ g * a ^ siteMainM := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxW siteMainUsedScalars; omega),
      exactScalarVal_idxW, ← ha]
  have hrow : ∀ R ∈ fixedCutRows, |R.eval y| ≤ ((a ^ 2) ^ g * a ^ siteMainM) / 500 := fun R hR => by
    rw [← hyW]; exact hcut R hR
  have hmem_z3 : ∀ u : ZMod 3, u ∈ ([0, 1, 2] : List (ZMod 3)) := fun u => by
    fin_cases u
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
  have hmem_bool : ∀ b : Bool, b ∈ ([false, true] : List Bool) := fun b => by cases b <;> simp
  have hmem_p18 : ∀ x : Port18, x ∈ allPorts18 := fun x =>
    List.mem_map.2 ⟨port18Equiv x, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. forbidden
  · intro e he
    obtain ⟨pq, c, r₁, r₂, rfl⟩ := nonfacingPairs_surj he
    have hmem : PolyList.sub (clearedAssignPoly (idxCutScale 30) (.forbidden pq c r₁ r₂))
        (PolyList.smul (lagrangeFact54 : ℤ) (sVar (idxRHSBase 0))) ∈ fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
        (List.mem_flatMap.2 ⟨pq, List.mem_finRange _, List.mem_flatMap.2 ⟨c, hmem_bool c,
          List.mem_flatMap.2 ⟨r₁, hmem_z3 r₁, List.mem_map.2 ⟨r₂, hmem_z3 r₂, rfl⟩⟩⟩⟩))))))))))
    exact (residual_forbidden hn hg hH hnn hsum ha hp happrox pq c r₁ r₂).to_bound hp (hrow _ hmem)
  -- 2. triple
  · intro t ht
    obtain ⟨g', idx, rfl⟩ := groupTriples_surj ht
    have hmem3 : ∀ R ∈ [
        PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple2 g' idx))
          (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx)),
        PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple3 g' idx))
          (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx)),
        PolyList.sub (PolyList.sub (clearedAssignPoly (idxCutScale 28) (.tripleSepOmit g' idx))
            (clearedAssignPoly (idxCutScale 28) (.tripleSepOff g' idx)))
          (clearedAssignPoly (idxCutScale 28) (.triple1 g' idx)) ], R ∈ fixedCutRows :=
            fun R hR => by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
        (List.mem_flatMap.2 ⟨g', List.mem_finRange _,
          List.mem_flatMap.2 ⟨idx, List.mem_finRange _, hR⟩⟩))))))))))
    refine ⟨?_, ?_, ?_⟩
    · exact (residual_triple2 hn hg hH hnn hsum ha hp happrox g' idx).to_bound hp
        (hrow _ (hmem3 _ (.head _)))
    · exact (residual_triple3 hn hg hH hnn hsum ha hp happrox g' idx).to_bound hp
        (hrow _ (hmem3 _ (.tail _ (.head _))))
    · exact (residual_tripleSep hn hg hH hnn hsum ha hp happrox g' idx).to_bound hp
        (hrow _ (hmem3 _ (.tail _ (.tail _ (.head _)))))
  -- 3. display
  · intro P
    have hmem : PolyList.sub (clearedAssignPoly (idxCutScale 24) (.display P))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 1)) (sVar
          (idxSPow 5)))) ∈
        fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
        (List.mem_map.2 ⟨P, List.mem_finRange _, rfl⟩)))))))))
    simpa only [pow_one] using
      (residual_display hn hg hH hnn hsum hs ha hp happrox P).to_bound hp (hrow _ hmem)
  -- 4. twoDisplay
  · intro P Q hPQ
    obtain ⟨pq, hpq⟩ := orderedGroupPair_surj hPQ
    have hmem : PolyList.sub (clearedAssignPoly (idxCutScale 12) (.twoDisplay pq))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2)) (sVar
          (idxSPow 10)))) ∈
        fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr
        (List.mem_map.2 ⟨pq, List.mem_finRange _, rfl⟩))))))))
    simpa only [pow_one, hpq] using
      (residual_twoDisplay hn hg hH hnn hsum hs ha hp happrox pq).to_bound hp (hrow _ hmem)
  -- 5. isolated
  · intro P Q hPQ c v hv
    obtain ⟨pq, hpq⟩ := orderedGroupPair_surj hPQ
    obtain ⟨side, r, rfl⟩ := board_mem_surj hv
    have hmem : clearedAssignPoly (idxCutScale 10) (.isolated pq c side r) ∈ fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr
        (List.mem_flatMap.2 ⟨pq, List.mem_finRange _, List.mem_flatMap.2 ⟨c, hmem_bool c,
          List.mem_flatMap.2 ⟨side, hmem_bool side, List.mem_map.2 ⟨r, hmem_z3 r, rfl⟩⟩⟩⟩)))))))
    simpa only [assignCut, hpq] using
      (residual_isolated hn hg hH hnn hsum ha hp happrox pq c side r).to_bound hp (hrow _ hmem)
  -- 6. treeSum
  · intro P Q hPQ e he
    obtain ⟨pq, hpq⟩ := orderedGroupPair_surj hPQ
    obtain ⟨eIdx, rfl⟩ := spanningTreeEdges_surj he
    have hmem : PolyList.sub (PolyList.sum (([0, 1, 2] : List (ZMod 3)).map fun r =>
          clearedAssignPoly (idxCutScale 10) (.treeEdge pq eIdx r)))
        (clearedAssignPoly (idxCutScale 10) (.twoDisplay pq)) ∈ fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inl (.inr
        (List.mem_flatMap.2 ⟨pq, List.mem_finRange _,
          List.mem_map.2 ⟨eIdx, List.mem_finRange _, rfl⟩⟩))))))
    simpa only [hpq] using
      (residual_treeSum hn hg hH hnn hsum ha hp happrox pq eIdx).to_bound hp (hrow _ hmem)
  -- 7. mr
  · intro P Q hPQ r
    obtain ⟨pq, hpq⟩ := orderedGroupPair_surj hPQ
    have hmem : PolyList.sub (PolyList.smul 2 (clearedAssignPoly (idxCutScale 12)
        (.treeEdge pq 0 r)))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2))
          (twoPWSPowPoly 10 r))) ∈
        fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inl (.inr
        (List.mem_flatMap.2 ⟨pq, List.mem_finRange _, List.mem_map.2 ⟨r, hmem_z3 r, rfl⟩⟩)))))
    simpa only [pow_one, hpq] using
      (residual_mr hn hg hH hnn hsum hs ha hp happrox pq r).to_bound hp (hrow _ hmem)
  -- 8. fullAgree
  · have hmem : PolyList.sub (clearedAssignPoly (idxCutScale 0) .fullAgree)
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar idxRhsLinear) (sVar
          (idxSPow 17)))) ∈
        fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inl (.inr (by simp))))
    simpa only [pow_one] using
      (residual_fullAgree hn hg hH hnn hsum hs ha hp happrox).to_bound hp (hrow _ hmem)
  -- 9. oneOpp
  · intro x P hP S hSne hSnu
    obtain ⟨opp, rfl⟩ := opponents_mem_cases hP
    obtain ⟨sIdx, rfl⟩ := properSubsetsZ3_surj hSne hSnu
    set P' := if opp then (opponents x.1).2 else (opponents x.1).1
    have hmem : PolyList.sub (PolyList.smul 2 (PolyList.sub (clearedAssignPoly (idxCutScale 24)
        (.display P'))
          (clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp sIdx))))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 1))
          (PolyList.sum ((properSubsetsZ3List sIdx).map (twoPWSPowPoly 5))))) ∈ fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨x, hmem_p18 x, List.mem_flatMap.2 ⟨opp,
        hmem_bool opp, List.mem_map.2 ⟨sIdx, List.mem_finRange _, rfl⟩⟩⟩)))
    simpa only [pow_one] using
      (residual_oneOpp hn hg hH hnn hsum hs ha hp happrox x opp sIdx).to_bound hp (hrow _ hmem)
  -- 10. tieReport
  · intro x
    have hmem : PolyList.sub (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 0)
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 2)) (sVar
          (idxSPow 12)))) ∈
        fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, hmem_p18 x, .head _⟩))
    simpa only [pow_one] using
      (residual_tieReport hn hg hH hnn hsum hs ha hp happrox x).to_bound hp (hrow _ hmem)
  -- 11. tieMismatch
  · intro x
    have hmem : PolyList.sub (((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)) ++
        (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1))))
        (PolyList.smul 2 (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2))) ∈ fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inl (.inr (List.mem_flatMap.2 ⟨x, hmem_p18 x, .tail _ (.head _)⟩))
    simpa only [pow_one] using
      (residual_tieMismatch hn hg hH hnn hsum ha hp happrox x).to_bound hp (hrow _ hmem)
  -- 12. secondHit
  · intro x
    set Hp := PolyList.sum
      [ clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 9 10 11,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 12 13 14,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 15 16 17,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 18 19 20,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 3 4 5,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 6 7 8 ]
    set Jp := PolyList.sum
      [ clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 9,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 13,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 16,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 18,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 3,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 6 ]
    set sPol := PolyList.sub (((PolyList.sub (sVar (idxSPow 10)) (PolyList.smul 2 (sVar (idxSPow
        11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12))))) (PolyList.smul 2 (sVar (idxSPow 13)))
    have hmem : ((PolyList.sub (PolyList.smul 2 Hp) (PolyList.smul 2 Jp)) ++
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 4)) sPol))) ∈
          fixedCutRows := by
      unfold fixedCutRows; simp only [List.mem_append]
      exact .inr (List.mem_map.2 ⟨x, hmem_p18 x, rfl⟩)
    exact (residual_secondHit hn hg hH hnn hsum ha hp hs happrox x).to_bound hp (hrow _ hmem)

end Percolation.SiteMain
