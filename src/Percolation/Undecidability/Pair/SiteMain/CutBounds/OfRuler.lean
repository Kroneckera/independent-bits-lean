/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Brackets

/-!
# Bounding every weighted cut row from the ruler tolerances

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private lemma alg_combine_final {x y z F c a7 W : ℝ}
    (h0 : x ≤ y + z) (h1 : y ≤ (2 * F) * c * W) (h2 : z ≤ (100 * F) * a7 * W)
    (hnn : 0 ≤ F * c * W) : x ≤ (100 * F) * (c + a7) * W := by
  linarith only [h0, h1, h2, hnn]

private lemma combine_cut_res {a s : ℝ} (hp : RulerParams a s) {g e l : ℕ}
    (he : e ≤ 3) {C K c : ℝ} (hC : 0 ≤ C) (hC_le : C ≤ 2) (_hK : 0 ≤ K) (hK_le : K ≤ 100)
    (hc : 0 ≤ c) {raw target : ℝ}
    (htarg : |target| ≤ c * a ^ e)
    (happ : |raw - C * (cutWeight a g e l * target)| ≤ K * (cutWeight a g e l * a ^ 10)) :
    |raw| ≤ (100 * (lagrangeFact54 : ℝ)) * (c + a ^ 7) * ((a ^ 2) ^ g * a ^ siteMainM) := by
  have hM : e ≤ siteMainM := by unfold siteMainM; omega
  have hcw_pos : 0 < cutWeight a g e l := cutWeight_pos hp g e l
  have htri : |raw| ≤ |C * (cutWeight a g e l * target)| +
      |raw - C * (cutWeight a g e l * target)| := by
    have := abs_sub_le raw (C * (cutWeight a g e l * target)) 0
    rw [sub_zero, sub_zero] at this; linarith only [this]
  have hcw_a := cutWeight_mul_a_pow_le hp (g := g) (l := l) hM
  have h1 : |C * (cutWeight a g e l * target)| ≤
      (2 * (lagrangeFact54 : ℝ)) * c * ((a ^ 2) ^ g * a ^ siteMainM) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hC, abs_of_pos hcw_pos]
    calc C * (cutWeight a g e l * |target|)
        ≤ 2 * (cutWeight a g e l * (c * a ^ e)) :=
          mul_le_mul hC_le (mul_le_mul_of_nonneg_left htarg hcw_pos.le)
            (mul_nonneg hcw_pos.le (abs_nonneg _)) (by norm_num)
      _ = 2 * c * (cutWeight a g e l * a ^ e) := by ring
      _ ≤ 2 * c * ((lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM)) :=
          mul_le_mul_of_nonneg_left hcw_a (by positivity)
      _ = (2 * (lagrangeFact54 : ℝ)) * c * ((a ^ 2) ^ g * a ^ siteMainM) := by ring
  have ha10_le : a ^ 10 ≤ a ^ e * a ^ 7 := by
    have h1 : a ^ 10 = a ^ e * a ^ (10 - e) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le (by omega : 7 ≤ 10 - e))
      (pow_nonneg hp.a_pos.le e)
  have h2 : K * (cutWeight a g e l * a ^ 10) ≤
      (100 * (lagrangeFact54 : ℝ)) * a ^ 7 * ((a ^ 2) ^ g * a ^ siteMainM) := by
    calc K * (cutWeight a g e l * a ^ 10)
        ≤ 100 * (cutWeight a g e l * (a ^ e * a ^ 7)) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_left ha10_le hcw_pos.le)
            (by positivity [hp.a_pos]) (by norm_num)
      _ = 100 * a ^ 7 * (cutWeight a g e l * a ^ e) := by ring
      _ ≤ 100 * a ^ 7 * ((lagrangeFact54 : ℝ) * ((a ^ 2) ^ g * a ^ siteMainM)) :=
          mul_le_mul_of_nonneg_left hcw_a (by positivity [hp.a_pos])
      _ = (100 * (lagrangeFact54 : ℝ)) * a ^ 7 * ((a ^ 2) ^ g * a ^ siteMainM) := by ring
  have hnn : 0 ≤ (lagrangeFact54 : ℝ) * c * ((a ^ 2) ^ g * a ^ siteMainM) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc)
      (mul_nonneg (pow_nonneg (sq_nonneg a) g) (pow_nonneg hp.a_pos.le _))
  exact alg_combine_final htri h1 (happ.trans h2) hnn

/-! ### Cleared bracket approximation helpers (`brU`, `brUV`, `rulerH`, `rulerJ`) -/

private theorem CutResidual.of_bound {a s c raw target : ℝ} {g e : ℕ}
    (h : CutResidual a g e raw target) (hp : RulerParams a s) (hc : 0 ≤ c)
    (ht : |target| ≤ c * a ^ e) :
    |raw| ≤ (100 * (lagrangeFact54 : ℝ)) * (c + a ^ 7) * ((a ^ 2) ^ g * a ^ siteMainM) := by
  obtain ⟨l, C, K, he, -, hC, hC', hK, hk, hres⟩ := h
  exact combine_cut_res hp he (zero_le_one.trans hC) hC' hK hk hc ht hres

/-! ### Direction 2 (Completeness): `RulerCutBounds val a s (c * a) (c * a ^ 3)` → `fixedCutRows` -/

/-- **Converse `fixedCutRows` bound for completeness**: under `RulerCutBounds val a s (c * a) (c * a
^ 3)`
and `CutInterpApprox` at tolerance `a ^ 50`, every `R ∈ fixedCutRows` satisfies
`|R.eval y| ≤ 100 * 54! * (c + a ^ 7) * y (scalarVar idxW)`. -/
theorem fixedCutRows_le_of_rulerCutBounds {n g : ℕ} (hn : siteMainOverhead ≤ n)
    (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) {μ : Setoid (Fin n) → ℝ}
    (hnn : ∀ π, 0 ≤ μ π) (hsum : ∑ π, μ π = 1)
    {a s c : ℝ} (hs : s = pairConn μ (scalarVar idxS))
    (ha : a = exactA g H (pairConn μ (scalarVar idxS)) (pairConn μ (scalarVar idxX)))
    (hp : RulerParams a s) (hc : 0 ≤ c) {val : RulerCut → ℝ}
    (hb : RulerCutBounds val a s (c * a) (c * a ^ 3))
    (happrox : CutInterpApprox (starCutInterp hn (a ^ 2000) μ) val a (a ^ 50))
    {R : PolyList (ℕ × ℕ)} (hR : R ∈ fixedCutRows) :
    |R.eval (exactScalarEnv g H (pairConn μ))| ≤
      (100 * (lagrangeFact54 : ℝ)) * (c + a ^ 7) *
        exactScalarEnv g H (pairConn μ) (scalarVar idxW) := by
  set y := exactScalarEnv g H (pairConn μ)
  have hyW : y (scalarVar idxW) = (a ^ 2) ^ g * a ^ siteMainM := by
    dsimp only [y]
    rw [exactScalarEnv_scalarVar g H (pairConn μ) (by unfold idxW siteMainUsedScalars; omega),
      exactScalarVal_idxW, ← ha]
  rw [hyW]
  unfold fixedCutRows at hR
  simp only [List.mem_append] at hR
  rcases hR with (((((((((hR | hR) | hR) | hR) | hR) | hR) | hR) | hR) | hR) | hR) | hR
  · -- rForb
    obtain ⟨pq, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨ch, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨r₁, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨r₂, -, rfl⟩ := List.mem_map.1 hR
    have hnf : ((orderedGroupPair pq).1, ch, r₁) ∈ (univ : Finset Port18) ∧
        (((orderedGroupPair pq).1, ch, r₁),
          ((orderedGroupPair pq).2, !(facingChunk (orderedGroupPair pq).1 (orderedGroupPair
            pq).2 ch), r₂)) ∈
        nonfacingPairs := by
      refine ⟨mem_univ _, ?_⟩
      simp only [nonfacingPairs, mem_filter, mem_univ, true_and]
      exact ⟨orderedGroupPair_lt pq, by cases facingChunk _ _ ch <;> decide⟩
    have htarg := hb.forbidden _ hnf.2
    refine (residual_forbidden hn hg hH hnn hsum ha hp happrox pq ch r₁ r₂).of_bound hp hc ?_
    exact htarg
  · -- rTrip
    obtain ⟨g', -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨idx, -, hR⟩ := List.mem_flatMap.1 hR
    have hgt : let (i, j, k) := triple idx
        (groupPortAt g' i, groupPortAt g' j, groupPortAt g' k) ∈ groupTriples := by
      have hlt := triple_lt idx
      have hpe : ∀ i : Fin 6, (port18Equiv (groupPortAt g' i)).val = 6 * g'.val + i.val :=
        fun i => by
        fin_cases g' <;> fin_cases i <;> decide
      dsimp only
      simp only [groupTriples, mem_filter, mem_univ, true_and]
      refine ⟨rfl, rfl, Fin.mk_lt_mk.2 ?_, Fin.mk_lt_mk.2 ?_⟩
      · change (port18Equiv (groupPortAt g' _)).val < (port18Equiv (groupPortAt g' _)).val
        rw [hpe, hpe]; exact Nat.add_lt_add_left hlt.1 _
      · change (port18Equiv (groupPortAt g' _)).val < (port18Equiv (groupPortAt g' _)).val
        rw [hpe, hpe]; exact Nat.add_lt_add_left hlt.2 _
    have htarg := hb.triple _ hgt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact (residual_triple2 hn hg hH hnn hsum ha hp happrox g' idx).of_bound hp hc htarg.1
    · exact (residual_triple3 hn hg hH hnn hsum ha hp happrox g' idx).of_bound hp hc htarg.2.1
    · exact (residual_tripleSep hn hg hH hnn hsum ha hp happrox g' idx).of_bound hp hc htarg.2.2
  · -- rDisp
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 hR
    refine (residual_display hn hg hH hnn hsum hs ha hp happrox P).of_bound hp hc ?_
    simpa only [pow_one] using hb.display P
  · -- rTwoD
    obtain ⟨pq, -, rfl⟩ := List.mem_map.1 hR
    refine (residual_twoDisplay hn hg hH hnn hsum hs ha hp happrox pq).of_bound hp hc ?_
    simpa only [pow_one] using hb.twoDisplay _ _ (orderedGroupPair_lt pq)
  · -- rIsol
    obtain ⟨pq, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨ch, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨side, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hR
    have hvmem : (if side then ((orderedGroupPair pq).2,
        facingChunk (orderedGroupPair pq).1 (orderedGroupPair pq).2 ch, r)
      else ((orderedGroupPair pq).1, ch, r)) ∈
        board (orderedGroupPair pq).1 (orderedGroupPair pq).2 ch := by
      cases side <;> simp [board]
    refine (residual_isolated hn hg hH hnn hsum ha hp happrox pq ch side r).of_bound hp hc ?_
    exact hb.isolated _ _ (orderedGroupPair_lt pq) ch _ hvmem
  · -- rTree
    obtain ⟨pq, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨eIdx, -, rfl⟩ := List.mem_map.1 hR
    set P := (orderedGroupPair pq).1; set Q := (orderedGroupPair pq).2
    set ed := (spanningTreeEdges P)[eIdx.val]'(by have := eIdx.isLt; simp [spanningTreeEdges])
    have hed : ed ∈ spanningTreeEdges P := List.getElem_mem _
    have htarg := hb.treeSum P Q (orderedGroupPair_lt pq) ed hed
    refine (residual_treeSum hn hg hH hnn hsum ha hp happrox pq eIdx).of_bound hp hc ?_
    exact htarg
  · -- rMr
    obtain ⟨pq, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hR
    set P := (orderedGroupPair pq).1; set Q := (orderedGroupPair pq).2
    refine (residual_mr hn hg hH hnn hsum hs ha hp happrox pq r).of_bound hp hc ?_
    simpa only [pow_one] using hb.mr P Q (orderedGroupPair_lt pq) r
  · -- rFull
    simp only [List.mem_singleton] at hR; subst hR
    refine (residual_fullAgree hn hg hH hnn hsum hs ha hp happrox).of_bound hp hc ?_
    simpa only [pow_one] using hb.fullAgree
  · -- rOneOpp
    obtain ⟨x, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨opp, -, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨sIdx, -, rfl⟩ := List.mem_map.1 hR
    set P' := if opp then (opponents x.1).2 else (opponents x.1).1
    have hPne : P' ≠ x.1 := by
      have hop := opponents_spec x.1; cases opp <;> dsimp [P'] <;> [exact hop.2.1.symm; exact
          hop.2.2.symm]
    have hSne : (properSubsetsZ3 sIdx).Nonempty := by fin_cases sIdx <;> decide
    have hSnu : properSubsetsZ3 sIdx ≠ univ := by fin_cases sIdx <;> decide
    refine (residual_oneOpp hn hg hH hnn hsum hs ha hp happrox x opp sIdx).of_bound hp hc ?_
    simpa only [pow_one] using hb.oneOpp x P' hPne (properSubsetsZ3 sIdx) hSne hSnu
  · -- rTie
    obtain ⟨x, -, hR⟩ := List.mem_flatMap.1 hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · refine (residual_tieReport hn hg hH hnn hsum hs ha hp happrox x).of_bound hp hc ?_
      simpa only [pow_one] using hb.tieReport x
    · refine (residual_tieMismatch hn hg hH hnn hsum ha hp happrox x).of_bound hp hc ?_
      simpa only [pow_one] using hb.tieMismatch x
  · -- rSec
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hR
    exact (residual_secondHit hn hg hH hnn hsum ha hp hs happrox x).of_bound hp hc
      (hb.secondHit x)

end Percolation.SiteMain
