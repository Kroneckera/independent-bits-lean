/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.Rows

/-!
# Support, degree and coefficient bounds for core and star tests

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (UsesOnly coeffSum_append coeffSum_const coeffSum_mul coeffSum_smul
  coeffSum_sub degree_append degree_const degree_mul_le degree_smul degree_sub usesOnly_const)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Row structural, degree, label-usage, and Lipschitz bounds -/

private theorem monitorRows_props {n scaleIdx sigIdx B A z : ℕ} {tested : List ℕ}
    (hn : siteMainOverhead ≤ n) (hscale : scaleIdx < siteMainUsedScalars)
    (hsig : sigIdx < siteMainUsedScalars) (hB : B < n) (hA : A < n) (hz : z < n)
    (htested : ∀ v ∈ tested, v < n) :
    ∀ R ∈ monitorRows scaleIdx sigIdx B A z tested,
      UsesLabels n R ∧ R.degree ≤ 3 ∧ R.coeffSum ≤ 2 := by
  intro R hR
  unfold monitorRows at hR
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_filter] at hR
  rcases hR with (rfl | rfl) | ⟨v, ⟨hv, _⟩, rfl⟩
  · refine ⟨UsesOnly.mul (usesLabels_sVar hscale hn)
      (UsesOnly.sub (usesLabels_connPoly hz hB) (usesLabels_sVar hsig hn)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_sVar _).le)))).trans
        (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · refine ⟨UsesOnly.mul (usesLabels_sVar hscale hn)
      (UsesOnly.sub (usesLabels_connPoly hz hA) (usesLabels_sVar hsig hn)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_sVar _).le)))).trans
        (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · have hvn := htested v hv
    refine ⟨UsesOnly.mul (usesLabels_sVar hscale hn)
      (UsesOnly.sub (usesLabels_connPoly hz hvn)
        (UsesOnly.mul (usesLabels_sVar hsig hn) (usesLabels_connPoly hA hvn))),
      (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by decide : 1 ≤ 2))
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_connPoly_le
            _ _)))))), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]

/-- Label, degree and coefficient bounds for every fixed core row. -/
theorem fixedCoreRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ fixedCoreRows, UsesLabels n R ∧ R.degree ≤ 4 ∧ R.coeffSum ≤ 20 := by
  have hov : 74 ≤ siteMainOverhead := by unfold siteMainOverhead; omega
  have hB : ∀ x : Port18, coreB x < n := fun x => (coreB_lt x).trans_le (by omega)
  have hA : ∀ x : Port18, coreA x < n := fun x => (coreA_lt x).trans_le (by omega)
  have hC : ∀ x : Port18, coreC x < n := fun x => (coreC_lt x).trans_le (by omega)
  have hZ : ∀ x : Port18, coreZ x < n := fun x => (coreZ_lt x).trans_le (by omega)
  have hU : coreU < n := by unfold coreU; omega
  have hW : coreW < n := by unfold coreW; omega
  have hT : ∀ v ∈ coreFixedTested, v < n := fun v hv => by
    simp only [coreFixedTested, List.mem_append, List.mem_range, List.mem_singleton] at hv
    rcases hv with h | rfl
    · omega
    · exact hU
  have hMS : ∀ v ∈ coreMarksAndSockets, v < n := fun v hv => by
    simp only [coreMarksAndSockets, List.mem_range] at hv; omega
  have hs4 : idxScaleE 4 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hs3 : idxScaleE 3 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hs2 : idxScaleE 2 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hsig : idxSigCore < siteMainUsedScalars := by
    unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega
  have ht : idxT < siteMainUsedScalars := by unfold idxT siteMainUsedScalars; omega
  have hqc : idxQCore < siteMainUsedScalars := by
    simp [idxQCore, idxAPow2, siteMainUsedScalars]
  have homt : idxOneMinusTPow 1 < siteMainUsedScalars := by
    unfold idxOneMinusTPow siteMainUsedScalars; omega
  intro R hR
  unfold fixedCoreRows at hR
  simp only [List.mem_append] at hR
  rcases hR with ((((h1 | h2) | h3) | h4) | h5)
  · obtain ⟨x, -, hR⟩ := List.mem_flatMap.1 h1
    have hp := monitorRows_props hn hs4 hsig (hB x) (hA x) (hZ x) hT R hR
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · have hp := monitorRows_props hn hs4 hsig hU (hA _) hW hT R h2
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · obtain ⟨x, -, hR⟩ := List.mem_flatMap.1 h3
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hR
    have hvn := hMS v (List.mem_filter.1 hv).1
    refine ⟨UsesOnly.mul (usesLabels_sVar hs3 hn)
      (UsesOnly.sub (usesLabels_connPoly (hZ x) hvn)
        (UsesOnly.mul (usesLabels_sVar hsig hn) (usesLabels_connPoly (hB x) hvn))),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by decide : 1 ≤ 2))
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_connPoly_le _
            _))))))).trans
        (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · obtain ⟨x, -, hR⟩ := List.mem_flatMap.1 h4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨UsesOnly.mul (usesLabels_sVar hs2 hn) (UsesOnly.sub
        (usesLabels_connPoly (by first | exact hB x | exact hA x | exact hU)
          (by first | exact hA x | exact hC x | exact hB x))
        (by first | exact usesLabels_sVar ht hn | exact usesLabels_sVar hqc hn |
          exact UsesOnly.mul (usesLabels_sVar hqc hn) (usesLabels_sVar ht hn))),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by decide : 1 ≤ 2))
            (by first | exact (degree_sVar _).le.trans (by decide : 1 ≤ 2) |
              exact (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sVar
                _).le)))))).trans
          (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 h5
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR
    have halt_u : UsesLabels n (((PolyList.sub (PolyList.sub
        (connPoly (coreA (port18Equiv.symm i)) (coreA (port18Equiv.symm j)))
        (connPoly (coreA (port18Equiv.symm i)) (coreB (port18Equiv.symm j))))
        (connPoly (coreB (port18Equiv.symm i)) (coreA (port18Equiv.symm j)))) ++
          (connPoly (coreB (port18Equiv.symm i)) (coreB (port18Equiv.symm j))))) :=
      UsesOnly.append (UsesOnly.sub (UsesOnly.sub
        (usesLabels_connPoly (hA _) (hA _)) (usesLabels_connPoly (hA _) (hB _)))
        (usesLabels_connPoly (hB _) (hA _))) (usesLabels_connPoly (hB _) (hB _))
    have halt_d : (((PolyList.sub (PolyList.sub
        (connPoly (coreA (port18Equiv.symm i)) (coreA (port18Equiv.symm j)))
        (connPoly (coreA (port18Equiv.symm i)) (coreB (port18Equiv.symm j))))
        (connPoly (coreB (port18Equiv.symm i)) (coreA (port18Equiv.symm j)))) ++
          (connPoly (coreB (port18Equiv.symm i)) (coreB (port18Equiv.symm j))))).degree ≤ 1 :=
      (degree_append _ _).trans_le (max_le ((degree_sub _ _).trans_le (max_le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_connPoly_le _ _)))
        (degree_connPoly_le _ _))) (degree_connPoly_le _ _))
    refine ⟨UsesOnly.sub (UsesOnly.mul (usesLabels_sVar hs2 hn) halt_u)
      (UsesOnly.mul (UsesOnly.mul (usesLabels_sVar hs2 hn)
        (usesLabels_sVar hqc hn)) (usesLabels_sVar homt hn)),
      (degree_sub _ _).trans_le (max_le
        (((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le halt_d)).trans (by omega))
        (((degree_mul_le _ _).trans (Nat.add_le_add
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sVar _).le))
          (degree_sVar _).le)).trans (by omega))), ?_⟩
    simp [coeffSum_sub, coeffSum_mul, coeffSum_append, coeffSum_connPoly]

private theorem starArmRateYPoly_props {n : ℕ} (hn : siteMainOverhead ≤ n) (j : Fin siteMainArms) :
    UsesLabels n (starArmRateYPoly j) ∧ (starArmRateYPoly j).degree ≤ 1 ∧
    (starArmRateYPoly j).coeffSum ≤ 55 := by
  unfold starArmRateYPoly
  dsimp only
  split_ifs
  · have hl := (decodeArm j).1.isLt; unfold siteMainLayers at hl
    exact ⟨usesLabels_sVar (by unfold idxLayerOptY siteMainUsedScalars; omega) hn,
      by simp, by simp⟩
  · have hl := (decodeArm j).1.isLt; unfold siteMainLayers at hl
    refine ⟨UsesOnly.smul (usesLabels_sVar
        (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega) hn) _,
      (degree_smul _ _).trans_le (by simp), ?_⟩
    simp only [coeffSum_smul, coeffSum_sVar, mul_one, Int.natAbs_natCast]; omega

private theorem starHalfRatePoly_props {n : ℕ} (hn : siteMainOverhead ≤ n)
    (i : Fin (2 * siteMainArms)) :
    UsesLabels n (starHalfRatePoly i) ∧ (starHalfRatePoly i).degree ≤ 1 ∧
    (starHalfRatePoly i).coeffSum ≤ 55 := by
  unfold starHalfRatePoly
  split_ifs
  · exact ⟨usesLabels_sVar (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega) hn,
      by simp, by simp⟩
  · exact starArmRateYPoly_props hn _

private theorem starArmRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ starArmRows, UsesLabels n R ∧ R.degree ≤ 4 ∧
      R.coeffSum ≤ 10000 := by
  have hov : 36 ≤ siteMainOverhead := by unfold siteMainOverhead; omega
  have hExt : ∀ v ∈ starExtList, v < n := fun v hv => by
    simp only [starExtList, List.mem_append, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with h | rfl | rfl
    · omega
    · exact starSlotIdx_lt_n hn _
    · exact starSlotIdx_lt_n hn _
  have hRt : ∀ j, starArmRootIdx j < n := fun j => by
    unfold starArmRootIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hEp : ∀ j, starArmEndptIdx j < n := fun j =>
    (armEndptIdx_lt_36 _ _).trans_le (by omega)
  have hs5 : idxScaleE 5 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hr : idxR < siteMainUsedScalars := by
    unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega
  have homr : idxOneMinusRPow 0 < siteMainUsedScalars := by
    unfold idxOneMinusRPow siteMainUsedScalars; omega
  intro R h7
  unfold starArmRows at h7
  obtain ⟨j, -, hR⟩ := List.mem_flatMap.1 h7
  have hy := starArmRateYPoly_props hn j
  rcases List.mem_append.1 hR with hR1 | hR2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hR1
    rcases hR1 with rfl | rfl | rfl | rfl
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (hRt j)) (usesLabels_sVar hr hn)),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (by simp))))).trans
          (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (usesLabels_sVar hr hn)),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (by simp))))).trans
          (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (hEp j)) hy.1),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) hy.2.1)))).trans
          (by omega), ?_⟩
      simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
      have := hy.2.2; omega
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)) hy.1),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) hy.2.1)))).trans
          (by omega), ?_⟩
      simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
      have := hy.2.2; omega
  · obtain ⟨v, hv, hR2⟩ := List.mem_flatMap.1 hR2
    have hvn := hExt v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR2
    rcases hR2 with rfl | rfl
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (UsesOnly.mul (usesLabels_sVar homr hn) (UsesOnly.sub
          (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)
          (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)))
        (UsesOnly.mul (UsesOnly.mul (usesLabels_sVar hr hn)
          (UsesOnly.sub (usesOnly_const 1) hy.1))
          (UsesOnly.sub (usesLabels_connPoly (hRt j) hvn)
            (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)))),
        (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le
            (((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
              ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
                (degree_connPoly_le _ _))))).trans (by omega))
            ((degree_mul_le _ _).trans (Nat.add_le_add
              ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
                ((degree_sub _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le
                  1)) hy.2.1))))
              ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
                (degree_connPoly_le _ _)))))))), ?_⟩
      simp only [coeffSum_mul, coeffSum_sub, coeffSum_sVar, coeffSum_const, coeffSum_connPoly,
        one_mul, Int.natAbs_one]
      have := hy.2.2; omega
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (UsesOnly.mul (UsesOnly.sub (usesOnly_const 1) hy.1)
          (UsesOnly.sub (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)
            (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)))
        (UsesOnly.mul (UsesOnly.mul hy.1 (usesLabels_sVar homr hn))
          (UsesOnly.sub (usesLabels_connPoly (hEp j) hvn)
            (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)))),
        (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le
            (((degree_mul_le _ _).trans (Nat.add_le_add
              ((degree_sub _ _).trans_le (max_le ((degree_const _).trans_le
                (Nat.zero_le 1)) hy.2.1))
              ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
                (degree_connPoly_le _ _))))).trans (by omega))
            ((degree_mul_le _ _).trans (Nat.add_le_add
              ((degree_mul_le _ _).trans (Nat.add_le_add hy.2.1 (degree_sVar _).le))
              ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
                (degree_connPoly_le _ _)))))))), ?_⟩
      simp only [coeffSum_mul, coeffSum_sub, coeffSum_sVar, coeffSum_const, coeffSum_connPoly,
        one_mul, mul_one, Int.natAbs_one]
      have := hy.2.2; omega

private theorem starTripleRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ starTripleRows, UsesLabels n R ∧ R.degree ≤ 4 ∧
      R.coeffSum ≤ 10000 := by
  have hHB : ∀ i, starHalfBIdx i < n := fun i => by
    unfold starHalfBIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hHA : ∀ i, starHalfAIdx i < n := fun i => by
    unfold starHalfAIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hHC : ∀ i, starHalfCIdx i < n := fun i => by
    unfold starHalfCIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hs6 : idxScaleE 6 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hqs : idxQStar < siteMainUsedScalars := by
    unfold idxQStar idxAExp idxAExpStep siteMainUsedScalars; omega
  intro R h5
  unfold starTripleRows at h5
  obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 h5
  have hsi := starHalfRatePoly_props hn i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs6 hn)
      (UsesOnly.sub (usesLabels_connPoly (hHB i) (hHA i)) hsi.1),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) hsi.2.1)))).trans (by omega),
      ?_⟩
    simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
    have := hsi.2.2; omega
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs6 hn)
      (UsesOnly.sub (usesLabels_connPoly (hHB i) (hHC i)) hsi.1),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) hsi.2.1)))).trans (by omega),
      ?_⟩
    simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
    have := hsi.2.2; omega
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs6 hn)
      (UsesOnly.sub (usesLabels_connPoly (hHA i) (hHC i)) hsi.1),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) hsi.2.1)))).trans (by omega),
      ?_⟩
    simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
    have := hsi.2.2; omega
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs6 hn)
      (UsesOnly.sub (usesLabels_connPoly (starSlotIdx_lt_n hn _) (hHA i))
        (usesLabels_sVar hqs hn)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (by simp))))).trans
        (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs6 hn)
      (UsesOnly.sub (usesLabels_connPoly (starSlotIdx_lt_n hn _) (hHB i))
        (UsesOnly.mul (usesLabels_sVar hqs hn) hsi.1)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by omega))
          ((degree_mul_le _ _).trans
            (Nat.add_le_add (degree_sVar _).le hsi.2.1)))))).trans (by omega),
      ?_⟩
    simp only [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sub, coeffSum_connPoly]
    have := hsi.2.2; omega

/-- Label, degree and coefficient bounds for every fixed probe row. -/
theorem fixedStarRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ fixedStarRows, UsesLabels n R ∧ R.degree ≤ 4 ∧ R.coeffSum ≤ 10000 := by
  have hov : 36 ≤ siteMainOverhead := by unfold siteMainOverhead; omega
  have hExt : ∀ v ∈ starExtList, v < n := fun v hv => by
    simp only [starExtList, List.mem_append, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with h | rfl | rfl
    · omega
    · exact starSlotIdx_lt_n hn _
    · exact starSlotIdx_lt_n hn _
  have hNM : ∀ v ∈ starNonMonList, v < n := fun v hv => by
    simp only [starNonMonList, List.mem_append, List.mem_map, List.mem_singleton] at hv
    rcases hv with (((((((((h | ⟨_, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
    · exact hExt v h
    all_goals exact starSlotIdx_lt_n hn _
  have hHB : ∀ i, starHalfBIdx i < n := fun i => by
    unfold starHalfBIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hHA : ∀ i, starHalfAIdx i < n := fun i => by
    unfold starHalfAIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hHZ : ∀ i, starHalfZIdx i < n := fun i => by
    unfold starHalfZIdx; split_ifs <;> exact starSlotIdx_lt_n hn _
  have hs7 : idxScaleE 7 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hs6 : idxScaleE 6 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hs5 : idxScaleE 5 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hsig : idxSigStar < siteMainUsedScalars := by
    unfold idxSigStar idxAExp idxAExpStep siteMainUsedScalars; omega
  have hsqs : idxScaleQStar < siteMainUsedScalars := by
    unfold idxScaleQStar siteMainUsedScalars; omega
  have hr : idxR < siteMainUsedScalars := by
    unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega
  have htagL : ∀ a, tagLOMRIdx a < siteMainUsedScalars := fun a => by
    unfold tagLOMRIdx; split <;> [skip; split] <;> unfold idxOMRL siteMainUsedScalars <;> omega
  have htagR : ∀ b, tagROMRIdx b < siteMainUsedScalars := fun b => by
    unfold tagROMRIdx; split <;> [skip; split] <;> unfold idxOMRR siteMainUsedScalars <;> omega
  intro R hR
  unfold fixedStarRows fullTagRows at hR
  simp only [List.mem_append] at hR
  rcases hR with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | (h10a | h10b))
  · obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 h1
    have hp := monitorRows_props hn hs7 hsig (hHB i) (hHA i) (hHZ i) hNM R hR
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · have hp := monitorRows_props hn hs7 hsig (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)
      (starSlotIdx_lt_n hn _) hNM R h2
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · obtain ⟨a, -, hR⟩ := List.mem_flatMap.1 h3
    have hp := monitorRows_props hn hs7 hsig (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)
      (starSlotIdx_lt_n hn _) hNM R hR
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · obtain ⟨b, -, hR⟩ := List.mem_flatMap.1 h4
    have hp := monitorRows_props hn hs7 hsig (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)
      (starSlotIdx_lt_n hn _) hNM R hR
    exact ⟨hp.1, hp.2.1.trans (by omega), hp.2.2.trans (by omega)⟩
  · exact starTripleRows_props hn R h5
  · obtain ⟨i, -, hR⟩ := List.mem_flatMap.1 h6
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR
    have hsi := starHalfRatePoly_props hn i; have hsj := starHalfRatePoly_props hn j
    have halt_u : UsesLabels n (((PolyList.sub (PolyList.sub (connPoly (starHalfAIdx i)
        (starHalfAIdx j))
        (connPoly (starHalfAIdx i) (starHalfBIdx j)))
        (connPoly (starHalfBIdx i) (starHalfAIdx j))) ++ (connPoly (starHalfBIdx i)
          (starHalfBIdx j)))) :=
      UsesOnly.append (UsesOnly.sub (UsesOnly.sub
        (usesLabels_connPoly (hHA i) (hHA j)) (usesLabels_connPoly (hHA i) (hHB j)))
        (usesLabels_connPoly (hHB i) (hHA j))) (usesLabels_connPoly (hHB i) (hHB j))
    have halt_d : (((PolyList.sub (PolyList.sub (connPoly (starHalfAIdx i) (starHalfAIdx j))
        (connPoly (starHalfAIdx i) (starHalfBIdx j)))
        (connPoly (starHalfBIdx i) (starHalfAIdx j))) ++ (connPoly (starHalfBIdx i) (starHalfBIdx
          j)))).degree ≤ 1 :=
      (degree_append _ _).trans_le (max_le ((degree_sub _ _).trans_le (max_le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_connPoly_le _ _)))
        (degree_connPoly_le _ _))) (degree_connPoly_le _ _))
    refine ⟨UsesOnly.sub (UsesOnly.mul (usesLabels_sVar hs6 hn) halt_u)
      (UsesOnly.mul (UsesOnly.mul (usesLabels_sVar hsqs hn)
        (UsesOnly.sub (usesOnly_const 1) hsi.1))
        (UsesOnly.sub (usesOnly_const 1) hsj.1)),
      (degree_sub _ _).trans_le (max_le
        (((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le halt_d)).trans (by omega))
        (((degree_mul_le _ _).trans (Nat.add_le_add
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
            ((degree_sub _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le
              1)) hsi.2.1))))
          ((degree_sub _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le 1))
            hsj.2.1)))).trans
          (by omega))), ?_⟩
    simp only [coeffSum_sub, coeffSum_mul, coeffSum_append, coeffSum_sVar, coeffSum_const,
      coeffSum_connPoly, one_mul, Int.natAbs_one]
    have h1 := hsi.2.2; have h2 := hsj.2.2; nlinarith
  · exact starArmRows_props hn R h7
  · obtain ⟨a, -, hR⟩ := List.mem_flatMap.1 h8
    rcases List.mem_cons.1 hR with rfl | hR'
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (UsesOnly.sub (usesOnly_const 1) (usesLabels_sVar (htagL a) hn))),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
            ((degree_sub _ _).trans_le (by simp)))))).trans (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR'
      refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (usesLabels_sVar hr hn)),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (by simp))))).trans
          (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · obtain ⟨b, -, hR⟩ := List.mem_flatMap.1 h9
    rcases List.mem_cons.1 hR with rfl | hR'
    · refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (UsesOnly.sub (usesOnly_const 1) (usesLabels_sVar (htagR b) hn))),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
            ((degree_sub _ _).trans_le (by simp)))))).trans (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hR'
      refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (usesLabels_sVar hr hn)),
        ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
          ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (by simp))))).trans
          (by omega), ?_⟩
      simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h10a
    have hvn := hExt v (List.mem_filter.1 hv).1
    refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
      (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)
      (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
          (degree_connPoly_le _ _))))).trans (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h10b
    have hvn := hExt v (List.mem_filter.1 hv).1
    refine ⟨UsesOnly.mul (usesLabels_sVar hs5 hn) (UsesOnly.sub
      (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)
      (usesLabels_connPoly (starSlotIdx_lt_n hn _) hvn)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _)
          (degree_connPoly_le _ _))))).trans (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]

end Percolation.SiteMain
