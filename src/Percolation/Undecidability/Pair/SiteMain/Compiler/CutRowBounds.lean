/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.CoreStarRowBounds
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Polynomial

/-!
# Bounds for interpolation, output and arithmetic rows

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (UsesOnly coeffSum_append coeffSum_mul coeffSum_pow coeffSum_prod
  coeffSum_smul coeffSum_sub coeffSum_sum degree_append degree_mul_le degree_pow_le degree_prod_le
    degree_smul degree_sub degree_sum_le usesOnly_prod usesOnly_sum)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

private theorem clearedAssignPoly_props {n scaleIdx : ℕ} (hn : siteMainOverhead ≤ n)
    (hs : scaleIdx < siteMainUsedScalars) (id : AssignId) :
    UsesLabels n (clearedAssignPoly scaleIdx id) ∧
    (clearedAssignPoly scaleIdx id).degree ≤ 4 ∧
    (clearedAssignPoly scaleIdx id).coeffSum ≤ 550 * lagrangeFact54 := by
  unfold clearedAssignPoly
  dsimp only
  set o := assignOptCount (assignRole id)
  set remIdx : ℕ := match id with
    | .tripleSepOmit _ _ => idxOneMinusRPow 33
    | _ => idxOneMinusRPow 35
  have ho : o ≤ 18 := by
    dsimp only [o]; unfold assignOptCount; exact (card_le_univ _).trans_eq card_port18
  have hrem : remIdx < siteMainUsedScalars := by
    dsimp only [remIdx]; cases id <;> simp [idxOneMinusRPow, siteMainUsedScalars]
  have homr2 : idxOMRExp 2 < siteMainUsedScalars := by
    unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega
  let termFn : Fin siteMainLayers → PolyList (ℕ × ℕ) := fun j =>
    let coeff := 2 * lagrangeCoeff 54 j
    let tIdx := tagIdx id j
    let tL := starSlotIdx (.tagL tIdx)
    let tR := starSlotIdx (.tagR tIdx)
    let cIdx := starSlotIdx .rootC
    let dIdx := starSlotIdx .rootD
    let delta := ((PolyList.sub (PolyList.sub (connPoly cIdx dIdx) (connPoly tL dIdx))
      (connPoly cIdx tR)) ++ (connPoly tL tR))
    let prodScale := PolyList.mul (sVar scaleIdx) (sVar (idxLagBHalf j.val o))
    PolyList.smul coeff (PolyList.sub (PolyList.mul prodScale (sVar (idxOMRExp 2)))
      (PolyList.mul (PolyList.mul prodScale (sVar remIdx)) delta))
  have hterm : ∀ j : Fin siteMainLayers,
      UsesLabels n (termFn j) ∧ (termFn j).degree ≤ 4 ∧
      (termFn j).coeffSum ≤ 10 * lagrangeFact54 := fun j => by
    have hj := j.isLt; unfold siteMainLayers at hj
    have hlb : idxLagBHalf j.val o < siteMainUsedScalars := by
      unfold idxLagBHalf siteMainUsedScalars; omega
    have hps_u : UsesLabels n (PolyList.mul (sVar scaleIdx) (sVar (idxLagBHalf j.val o))) :=
      UsesOnly.mul (usesLabels_sVar hs hn) (usesLabels_sVar hlb hn)
    have hps_d : (PolyList.mul (sVar scaleIdx) (sVar (idxLagBHalf j.val o))).degree ≤ 2 :=
      (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sVar _).le)
    have hdel_u : UsesLabels n (((PolyList.sub (PolyList.sub
        (connPoly (starSlotIdx .rootC) (starSlotIdx .rootD))
        (connPoly (starSlotIdx (.tagL (tagIdx id j))) (starSlotIdx .rootD)))
        (connPoly (starSlotIdx .rootC) (starSlotIdx (.tagR (tagIdx id j))))) ++
          (connPoly (starSlotIdx (.tagL (tagIdx id j))) (starSlotIdx (.tagR (tagIdx id j)))))) :=
      UsesOnly.append (UsesOnly.sub (UsesOnly.sub
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)))
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _)))
        (usesLabels_connPoly (starSlotIdx_lt_n hn _) (starSlotIdx_lt_n hn _))
    have hdel_d : (((PolyList.sub (PolyList.sub
        (connPoly (starSlotIdx .rootC) (starSlotIdx .rootD))
        (connPoly (starSlotIdx (.tagL (tagIdx id j))) (starSlotIdx .rootD)))
        (connPoly (starSlotIdx .rootC) (starSlotIdx (.tagR (tagIdx id j))))) ++
          (connPoly (starSlotIdx (.tagL (tagIdx id j))) (starSlotIdx (.tagR (tagIdx id
            j)))))).degree ≤ 1 :=
      (degree_append _ _).trans_le (max_le ((degree_sub _ _).trans_le (max_le
        ((degree_sub _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_connPoly_le _ _)))
        (degree_connPoly_le _ _))) (degree_connPoly_le _ _))
    dsimp only [termFn]
    refine ⟨UsesOnly.smul (UsesOnly.sub
      (UsesOnly.mul hps_u (usesLabels_sVar homr2 hn))
      (UsesOnly.mul (UsesOnly.mul hps_u (usesLabels_sVar hrem hn)) hdel_u)) _,
      (degree_smul _ _).trans_le ((degree_sub _ _).trans_le (max_le
        (((degree_mul_le _ _).trans (Nat.add_le_add hps_d (degree_sVar _).le)).trans (by omega))
        ((degree_mul_le _ _).trans (Nat.add_le_add
          ((degree_mul_le _ _).trans (Nat.add_le_add hps_d (degree_sVar _).le)) hdel_d)))), ?_⟩
    simp only [coeffSum_smul, coeffSum_sub, coeffSum_mul, coeffSum_append, coeffSum_sVar,
      coeffSum_connPoly, mul_one, Int.natAbs_mul]
    have hc : (lagrangeCoeff 54 j).natAbs ≤ lagrangeFact54 := lagrangeCoeff_natAbs_le 54 j
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]; omega
  change UsesLabels n (PolyList.sum ((List.finRange siteMainLayers).map termFn)) ∧
    (PolyList.sum ((List.finRange siteMainLayers).map termFn)).degree ≤ 4 ∧
    (PolyList.sum ((List.finRange siteMainLayers).map termFn)).coeffSum ≤ 550 * lagrangeFact54
  refine ⟨usesOnly_sum fun P hP => ?_, degree_sum_le fun P hP => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP; exact (hterm j).1
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hP; exact (hterm j).2.1
  · rw [coeffSum_sum, List.map_map]
    have hsum_le : ∀ (l : List (Fin siteMainLayers)) (f : Fin siteMainLayers → ℕ) (M : ℕ),
        (∀ j ∈ l, f j ≤ M) → (l.map f).sum ≤ l.length * M := fun l f M hM => by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        rw [Nat.add_comm (xs.length * M) M]
        exact Nat.add_le_add (hM x (.head _)) (ih fun y hy => hM y (.tail _ hy))
    have h1 := hsum_le (List.finRange siteMainLayers) (fun j => (termFn j).coeffSum)
      (10 * lagrangeFact54) fun j _ => (hterm j).2.2
    rw [List.length_finRange] at h1
    exact h1.trans (by unfold siteMainLayers; omega)

private theorem secondHitRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ secondHitRows, UsesLabels n R ∧ R.degree ≤ 4 ∧
      R.coeffSum ≤ 50000 * lagrangeFact54 := by
  have hcs : ∀ d ≤ 36, idxCutScale d < siteMainUsedScalars := fun d hd => by
    unfold idxCutScale siteMainUsedScalars; omega
  have homt : ∀ w < 3, idxCutScaleOMT w < siteMainUsedScalars := fun w hw => by
    unfold idxCutScaleOMT siteMainUsedScalars; omega
  have hrhs : ∀ w < 5, idxRHSBase w < siteMainUsedScalars := fun w hw => by
    unfold idxRHSBase siteMainUsedScalars; omega
  have hsp : ∀ j ≤ 17, idxSPow j < siteMainUsedScalars := fun j hj => by
    unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega
  have hbrU : ∀ {mS kS : ℕ} (hm : mS < siteMainUsedScalars) (hk : kS < siteMainUsedScalars)
      (x : Port18) (r : ZMod 3) (qU : Fin 21),
      UsesLabels n (clearedBrUPoly mS kS x r qU) ∧
      (clearedBrUPoly mS kS x r qU).degree ≤ 4 ∧
      (clearedBrUPoly mS kS x r qU).coeffSum ≤ 1100 * lagrangeFact54 := by
    intro mS kS hm hk x r qU
    have h1 := clearedAssignPoly_props hn hm (.treeEdge (opponentsPairIdx x.1) 0 r)
    have h2 := clearedAssignPoly_props hn hk (.twoOpp x qU)
    exact ⟨UsesOnly.sub h1.1 h2.1, (degree_sub _ _).trans_le (max_le h1.2.1 h2.2.1),
      by rw [clearedBrUPoly, coeffSum_sub]; omega⟩
  have hbrUV : ∀ {mS kS : ℕ} (hm : mS < siteMainUsedScalars) (hk : kS < siteMainUsedScalars)
      (x : Port18) (r : ZMod 3) (qU qV qUV : Fin 21),
      UsesLabels n (clearedBrUVPoly mS kS x r qU qV qUV) ∧
      (clearedBrUVPoly mS kS x r qU qV qUV).degree ≤ 4 ∧
      (clearedBrUVPoly mS kS x r qU qV qUV).coeffSum ≤ 2200 * lagrangeFact54 := by
    intro mS kS hm hk x r qU qV qUV
    have h1 := clearedAssignPoly_props hn hm (.treeEdge (opponentsPairIdx x.1) 0 r)
    have h2 := clearedAssignPoly_props hn hk (.twoOpp x qU)
    have h3 := clearedAssignPoly_props hn hk (.twoOpp x qV)
    have h4 := clearedAssignPoly_props hn hk (.twoOpp x qUV)
    exact ⟨UsesOnly.append (UsesOnly.sub (UsesOnly.sub h1.1 h2.1) h3.1) h4.1,
      (degree_append _ _).trans_le (max_le ((degree_sub _ _).trans_le
        (max_le ((degree_sub _ _).trans_le (max_le h1.2.1 h2.2.1)) h3.2.1)) h4.2.1),
      by rw [clearedBrUVPoly, coeffSum_append, coeffSum_sub, coeffSum_sub]; omega⟩
  intro R h11
  unfold secondHitRows at h11
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h11
  have hH1 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 1 9 10 11
  have hH2 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 1 12 13 14
  have hH3 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 2 15 16 17
  have hH4 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 2 18 19 20
  have hH5 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 0 3 4 5
  have hH6 := hbrUV (hcs 10 (by omega)) (homt 2 (by omega)) x 0 6 7 8
  have hJ1 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 1 9
  have hJ2 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 1 13
  have hJ3 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 2 16
  have hJ4 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 2 18
  have hJ5 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 0 3
  have hJ6 := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 0 6
  have hsP_u : UsesLabels n (PolyList.sub (((PolyList.sub (sVar (idxSPow 10))
      (PolyList.smul 2 (sVar (idxSPow 11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12)))))
      (PolyList.smul 2 (sVar (idxSPow 13)))) :=
    UsesOnly.sub (UsesOnly.append (UsesOnly.sub
      (usesLabels_sVar (hsp 10 (by omega)) hn)
      (UsesOnly.smul (usesLabels_sVar (hsp 11 (by omega)) hn) _))
      (UsesOnly.smul (usesLabels_sVar (hsp 12 (by omega)) hn) _))
      (UsesOnly.smul (usesLabels_sVar (hsp 13 (by omega)) hn) _)
  have hsP_d : (PolyList.sub (((PolyList.sub (sVar (idxSPow 10))
      (PolyList.smul 2 (sVar (idxSPow 11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12)))))
      (PolyList.smul 2 (sVar (idxSPow 13)))).degree ≤ 1 :=
    (degree_sub _ _).trans_le (max_le ((degree_append _ _).trans_le (max_le
      ((degree_sub _ _).trans_le (max_le (by simp) ((degree_smul _ _).trans_le (by simp))))
      ((degree_smul _ _).trans_le (by simp)))) ((degree_smul _ _).trans_le (by simp)))
  refine ⟨UsesOnly.append (UsesOnly.sub
      (UsesOnly.smul (usesOnly_sum fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hH1.1, hH2.1, hH3.1, hH4.1, hH5.1, hH6.1]) _)
      (UsesOnly.smul (usesOnly_sum fun P hP => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hJ1.1, hJ2.1, hJ3.1, hJ4.1, hJ5.1, hJ6.1]) _))
    (UsesOnly.smul (UsesOnly.mul
      (usesLabels_sVar (hrhs 4 (by omega)) hn) hsP_u) _),
    (degree_append _ _).trans_le (max_le
      ((degree_sub _ _).trans_le (max_le
        ((degree_smul _ _).trans_le (degree_sum_le fun P hP => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hH1.2.1, hH2.2.1, hH3.2.1, hH4.2.1, hH5.2.1, hH6.2.1]))
        ((degree_smul _ _).trans_le (degree_sum_le fun P hP => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hJ1.2.1, hJ2.2.1, hJ3.2.1, hJ4.2.1, hJ5.2.1, hJ6.2.1]))))
      (((degree_smul _ _).trans_le ((degree_mul_le _ _).trans
        (Nat.add_le_add (degree_sVar _).le hsP_d))).trans (by omega))), ?_⟩
  simp only [coeffSum_append, coeffSum_sub, coeffSum_smul, coeffSum_sum, coeffSum_mul,
    coeffSum_sVar, one_mul, mul_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Int.natAbs_natCast]
  have h2 : (2 : ℤ).natAbs = 2 := rfl
  have h3 : (3 : ℤ).natAbs = 3 := rfl
  rw [h2, h3]
  have := hH1.2.2; have := hH2.2.2; have := hH3.2.2; have := hH4.2.2; have := hH5.2.2
  have := hH6.2.2; have := hJ1.2.2; have := hJ2.2.2; have := hJ3.2.2; have := hJ4.2.2
  have := hJ5.2.2; have := hJ6.2.2
  omega

private theorem oneOpponentRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ oneOpponentRows, UsesLabels n R ∧ R.degree ≤ 4 ∧
      R.coeffSum ≤ 50000 * lagrangeFact54 := by
  have hcs : ∀ d ≤ 36, idxCutScale d < siteMainUsedScalars := fun d hd => by
    unfold idxCutScale siteMainUsedScalars; omega
  have homt : ∀ w < 3, idxCutScaleOMT w < siteMainUsedScalars := fun w hw => by
    unfold idxCutScaleOMT siteMainUsedScalars; omega
  have hrhs : ∀ w < 5, idxRHSBase w < siteMainUsedScalars := fun w hw => by
    unfold idxRHSBase siteMainUsedScalars; omega
  have hsp : ∀ j ≤ 17, idxSPow j < siteMainUsedScalars := fun j hj => by
    unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega
  have htpw : ∀ (d : ℕ) (hd : d ≤ 16) (u : ZMod 3),
      UsesLabels n (twoPWSPowPoly d u) ∧ (twoPWSPowPoly d u).degree ≤ 1 ∧
      (twoPWSPowPoly d u).coeffSum ≤ 2 := fun d hd u => by
    unfold twoPWSPowPoly; split_ifs
    · exact ⟨UsesOnly.smul (usesLabels_sVar (hsp (d + 1) (by omega)) hn) _,
        (degree_smul _ _).trans_le (by simp), by simp [coeffSum_smul]⟩
    · exact ⟨UsesOnly.sub (usesLabels_sVar (hsp d (by omega)) hn)
        (usesLabels_sVar (hsp (d + 1) (by omega)) hn),
        (degree_sub _ _).trans_le (by simp), by simp [coeffSum_sub]⟩
  intro R h9
  unfold oneOpponentRows at h9
  obtain ⟨x, -, h9⟩ := List.mem_flatMap.1 h9
  obtain ⟨opp, -, h9⟩ := List.mem_flatMap.1 h9
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 h9
  have ha := clearedAssignPoly_props hn (hcs 24 (by omega))
    (.display (if opp then (opponents x.1).2 else (opponents x.1).1))
  have hb := clearedAssignPoly_props hn (homt 0 (by omega)) (.oneOpp x opp s)
  have hps_u : UsesLabels n (PolyList.sum ((properSubsetsZ3List s).map (twoPWSPowPoly 5))) :=
    usesOnly_sum fun P hP => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hP; exact (htpw 5 (by omega) u).1
  have hps_d : (PolyList.sum ((properSubsetsZ3List s).map (twoPWSPowPoly 5))).degree ≤ 1 :=
    degree_sum_le fun P hP => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hP; exact (htpw 5 (by omega) u).2.1
  have hps_c : (PolyList.sum ((properSubsetsZ3List s).map (twoPWSPowPoly 5))).coeffSum ≤ 4 := by
    rw [coeffSum_sum, List.map_map]
    fin_cases s <;> simp only [properSubsetsZ3List, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Function.comp_apply]
    all_goals
      have h0 := (htpw 5 (by omega) 0).2.2; have h1 := (htpw 5 (by omega) 1).2.2
      have h2 := (htpw 5 (by omega) 2).2.2; omega
  refine ⟨UsesOnly.sub (UsesOnly.smul (UsesOnly.sub ha.1 hb.1) _)
    (UsesOnly.smul (UsesOnly.mul
      (usesLabels_sVar (hrhs 1 (by omega)) hn) hps_u) _),
    (degree_sub _ _).trans_le (max_le ((degree_smul _ _).trans_le
      ((degree_sub _ _).trans_le (max_le ha.2.1 hb.2.1)))
      (((degree_smul _ _).trans_le ((degree_mul_le _ _).trans
        (Nat.add_le_add (degree_sVar _).le hps_d))).trans (by omega))), ?_⟩
  simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, one_mul,
    Int.natAbs_natCast]
  have h2 : (2 : ℤ).natAbs = 2 := rfl
  rw [h2]; have := ha.2.2; have := hb.2.2; nlinarith

/-- Label, degree and coefficient bounds for every cleared cut row. -/
theorem fixedCutRows_props {n : ℕ} (hn : siteMainOverhead ≤ n) :
    ∀ R ∈ fixedCutRows, UsesLabels n R ∧ R.degree ≤ 4 ∧ R.coeffSum ≤ 50000 * lagrangeFact54 := by
  have hcs : ∀ d ≤ 36, idxCutScale d < siteMainUsedScalars := fun d hd => by
    unfold idxCutScale siteMainUsedScalars; omega
  have homt : ∀ w < 3, idxCutScaleOMT w < siteMainUsedScalars := fun w hw => by
    unfold idxCutScaleOMT siteMainUsedScalars; omega
  have hrhs : ∀ w < 5, idxRHSBase w < siteMainUsedScalars := fun w hw => by
    unfold idxRHSBase siteMainUsedScalars; omega
  have hsp : ∀ j ≤ 17, idxSPow j < siteMainUsedScalars := fun j hj => by
    unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega
  have hr49 : idxRhsLinear < siteMainUsedScalars := by
    unfold idxRhsLinear siteMainUsedScalars; omega
  have htpw : ∀ (d : ℕ) (hd : d ≤ 16) (u : ZMod 3),
      UsesLabels n (twoPWSPowPoly d u) ∧ (twoPWSPowPoly d u).degree ≤ 1 ∧
      (twoPWSPowPoly d u).coeffSum ≤ 2 := fun d hd u => by
    unfold twoPWSPowPoly; split_ifs
    · exact ⟨UsesOnly.smul (usesLabels_sVar (hsp (d + 1) (by omega)) hn) _,
        (degree_smul _ _).trans_le (by simp), by simp [coeffSum_smul]⟩
    · exact ⟨UsesOnly.sub (usesLabels_sVar (hsp d (by omega)) hn)
        (usesLabels_sVar (hsp (d + 1) (by omega)) hn),
        (degree_sub _ _).trans_le (by simp), by simp [coeffSum_sub]⟩
  have hbrU : ∀ {mS kS : ℕ} (hm : mS < siteMainUsedScalars) (hk : kS < siteMainUsedScalars)
      (x : Port18) (r : ZMod 3) (qU : Fin 21),
      UsesLabels n (clearedBrUPoly mS kS x r qU) ∧
      (clearedBrUPoly mS kS x r qU).degree ≤ 4 ∧
      (clearedBrUPoly mS kS x r qU).coeffSum ≤ 1100 * lagrangeFact54 := by
    intro mS kS hm hk x r qU
    have h1 := clearedAssignPoly_props hn hm (.treeEdge (opponentsPairIdx x.1) 0 r)
    have h2 := clearedAssignPoly_props hn hk (.twoOpp x qU)
    exact ⟨UsesOnly.sub h1.1 h2.1, (degree_sub _ _).trans_le (max_le h1.2.1 h2.2.1),
      by rw [clearedBrUPoly, coeffSum_sub]; omega⟩
  intro R hR
  unfold fixedCutRows at hR
  simp only [List.mem_append] at hR
  rcases hR with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11)
  · obtain ⟨pq, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨c, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨r₁, -, h1⟩ := List.mem_flatMap.1 h1
    obtain ⟨r₂, -, rfl⟩ := List.mem_map.1 h1
    have ha := clearedAssignPoly_props hn (hcs 30 (by omega)) (.forbidden pq c r₁ r₂)
    refine ⟨UsesOnly.sub ha.1 (UsesOnly.smul (usesLabels_sVar (hrhs 0 (by omega)) hn) _),
      (degree_sub _ _).trans_le (max_le ha.2.1 ((degree_smul _ _).trans_le (by simp))), ?_⟩
    simp only [coeffSum_sub, coeffSum_smul, coeffSum_sVar, mul_one, Int.natAbs_natCast]
    have := ha.2.2; omega
  · obtain ⟨g, -, h2⟩ := List.mem_flatMap.1 h2
    obtain ⟨t, -, h2⟩ := List.mem_flatMap.1 h2
    have h1' := clearedAssignPoly_props hn (hcs 28 (by omega)) (.triple1 g t)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl
    · have h2' := clearedAssignPoly_props hn (hcs 28 (by omega)) (.triple2 g t)
      exact ⟨UsesOnly.sub h2'.1 h1'.1, (degree_sub _ _).trans_le (max_le h2'.2.1 h1'.2.1),
        by rw [coeffSum_sub]; omega⟩
    · have h3' := clearedAssignPoly_props hn (hcs 28 (by omega)) (.triple3 g t)
      exact ⟨UsesOnly.sub h3'.1 h1'.1, (degree_sub _ _).trans_le (max_le h3'.2.1 h1'.2.1),
        by rw [coeffSum_sub]; omega⟩
    · have ho := clearedAssignPoly_props hn (hcs 28 (by omega)) (.tripleSepOmit g t)
      have hf := clearedAssignPoly_props hn (hcs 28 (by omega)) (.tripleSepOff g t)
      exact ⟨UsesOnly.sub (UsesOnly.sub ho.1 hf.1) h1'.1,
        (degree_sub _ _).trans_le (max_le ((degree_sub _ _).trans_le (max_le ho.2.1 hf.2.1))
          h1'.2.1), by rw [coeffSum_sub, coeffSum_sub]; omega⟩
  · obtain ⟨P, -, rfl⟩ := List.mem_map.1 h3
    have ha := clearedAssignPoly_props hn (hcs 24 (by omega)) (.display P)
    refine ⟨UsesOnly.sub ha.1 (UsesOnly.smul (UsesOnly.mul
        (usesLabels_sVar (hrhs 1 (by omega)) hn) (usesLabels_sVar (hsp 5 (by omega)) hn)) _),
      (degree_sub _ _).trans_le (max_le ha.2.1
        ((degree_smul _ _).trans_le ((degree_mul_le _ _).trans (by simp)))), ?_⟩
    simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, mul_one,
      Int.natAbs_natCast]
    have := ha.2.2; omega
  · obtain ⟨pq, -, rfl⟩ := List.mem_map.1 h4
    have ha := clearedAssignPoly_props hn (hcs 12 (by omega)) (.twoDisplay pq)
    refine ⟨UsesOnly.sub ha.1 (UsesOnly.smul (UsesOnly.mul
        (usesLabels_sVar (hrhs 2 (by omega)) hn) (usesLabels_sVar (hsp 10 (by omega)) hn)) _),
      (degree_sub _ _).trans_le (max_le ha.2.1
        ((degree_smul _ _).trans_le ((degree_mul_le _ _).trans (by simp)))), ?_⟩
    simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, mul_one,
      Int.natAbs_natCast]
    have := ha.2.2; omega
  · obtain ⟨pq, -, h5⟩ := List.mem_flatMap.1 h5
    obtain ⟨c, -, h5⟩ := List.mem_flatMap.1 h5
    obtain ⟨side, -, h5⟩ := List.mem_flatMap.1 h5
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 h5
    have ha := clearedAssignPoly_props hn (hcs 10 (by omega)) (.isolated pq c side r)
    exact ⟨ha.1, ha.2.1, ha.2.2.trans (by omega)⟩
  · obtain ⟨pq, -, h6⟩ := List.mem_flatMap.1 h6
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 h6
    have hd := clearedAssignPoly_props hn (hcs 10 (by omega)) (.twoDisplay pq)
    have h0 := clearedAssignPoly_props hn (hcs 10 (by omega)) (.treeEdge pq e 0)
    have h1' := clearedAssignPoly_props hn (hcs 10 (by omega)) (.treeEdge pq e 1)
    have h2' := clearedAssignPoly_props hn (hcs 10 (by omega)) (.treeEdge pq e 2)
    refine ⟨UsesOnly.sub (usesOnly_sum fun P hP => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hP
        exact (clearedAssignPoly_props hn (hcs 10 (by omega)) (.treeEdge pq e r)).1) hd.1,
      (degree_sub _ _).trans_le (max_le (degree_sum_le fun P hP => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hP
        exact (clearedAssignPoly_props hn (hcs 10 (by omega)) (.treeEdge pq e r)).2.1) hd.2.1), ?_⟩
    rw [coeffSum_sub, coeffSum_sum]; simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega
  · obtain ⟨pq, -, h7⟩ := List.mem_flatMap.1 h7
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 h7
    have ha := clearedAssignPoly_props hn (hcs 12 (by omega)) (.treeEdge pq 0 r)
    have hpw := htpw 10 (by omega) r
    refine ⟨UsesOnly.sub (UsesOnly.smul ha.1 _)
      (UsesOnly.smul (UsesOnly.mul
        (usesLabels_sVar (hrhs 2 (by omega)) hn) hpw.1) _),
      (degree_sub _ _).trans_le (max_le ((degree_smul _ _).trans_le ha.2.1)
        (((degree_smul _ _).trans_le ((degree_mul_le _ _).trans
          (Nat.add_le_add (degree_sVar _).le hpw.2.1))).trans (by omega))), ?_⟩
    simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, one_mul,
      Int.natAbs_natCast]
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2]; have := ha.2.2; have := hpw.2.2; nlinarith
  · simp only [List.mem_singleton] at h8; subst h8
    have ha := clearedAssignPoly_props hn (hcs 0 (by omega)) .fullAgree
    refine ⟨UsesOnly.sub ha.1 (UsesOnly.smul (UsesOnly.mul
        (usesLabels_sVar hr49 hn) (usesLabels_sVar (hsp 17 (by omega)) hn)) _),
      (degree_sub _ _).trans_le (max_le ha.2.1
        ((degree_smul _ _).trans_le ((degree_mul_le _ _).trans (by simp)))), ?_⟩
    simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, mul_one,
      Int.natAbs_natCast]
    have := ha.2.2; omega
  · exact oneOpponentRows_props hn R h9
  · obtain ⟨x, -, h10⟩ := List.mem_flatMap.1 h10
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
    rcases h10 with rfl | rfl
    · have hu := hbrU (hcs 12 (by omega)) (homt 1 (by omega)) x 0 0
      refine ⟨UsesOnly.sub hu.1 (UsesOnly.smul (UsesOnly.mul
          (usesLabels_sVar (hrhs 2 (by omega)) hn)
          (usesLabels_sVar (hsp 12 (by omega)) hn)) _),
        (degree_sub _ _).trans_le (max_le hu.2.1
          ((degree_smul _ _).trans_le ((degree_mul_le _ _).trans (by simp)))), ?_⟩
      simp only [coeffSum_sub, coeffSum_smul, coeffSum_mul, coeffSum_sVar, mul_one,
        Int.natAbs_natCast]
      have := hu.2.2; omega
    · have ha := clearedAssignPoly_props hn (homt 1 (by omega)) (.twoOpp x 0)
      have hb := clearedAssignPoly_props hn (homt 1 (by omega)) (.twoOpp x 1)
      have hc := clearedAssignPoly_props hn (homt 1 (by omega)) (.twoOpp x 2)
      refine ⟨UsesOnly.sub (UsesOnly.append ha.1 hb.1) (UsesOnly.smul hc.1 _),
        (degree_sub _ _).trans_le (max_le ((degree_append _ _).trans_le (max_le ha.2.1 hb.2.1))
          ((degree_smul _ _).trans_le hc.2.1)), ?_⟩
      simp only [coeffSum_sub, coeffSum_append, coeffSum_smul]
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [h2]; have := ha.2.2; have := hb.2.2; have := hc.2.2; omega
  · exact secondHitRows_props hn R h11

/-- Label, degree and coefficient bounds for the rows of the unknowns. -/
theorem dynOutRows_props {n b : ℕ} (hn : b + siteMainOverhead ≤ n) :
    ∀ R ∈ dynOutRows b, UsesLabels n R ∧ R.degree ≤ 4 ∧ R.coeffSum ≤ 4 := by
  have hov : siteMainOverhead ≤ n := by omega
  have h74 : 74 ≤ siteMainOverhead := by unfold siteMainOverhead; omega
  have hs4 : idxScaleE 4 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hs1 : idxScaleE 1 < siteMainUsedScalars := by unfold idxScaleE siteMainUsedScalars; omega
  have hsig : idxSigCore < siteMainUsedScalars := by
    unfold idxSigCore idxAExp idxAExpStep siteMainUsedScalars; omega
  have ht : idxT < siteMainUsedScalars := by unfold idxT siteMainUsedScalars; omega
  intro R hR
  obtain ⟨i, hi, hR⟩ := List.mem_flatMap.1 hR
  have hi' : i < b := List.mem_range.1 hi
  have hzi : outLabel i < n := outLabel_lt hi' hn
  unfold dynOutRowsOne at hR
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with ⟨x, -, rfl⟩ | rfl | rfl
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs4 hov)
      (UsesOnly.sub (usesLabels_connPoly ((coreZ_lt x).trans_le (by omega)) hzi)
        (UsesOnly.mul (usesLabels_sVar hsig hov)
          (usesLabels_connPoly ((coreA_lt x).trans_le (by omega)) hzi))),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by omega))
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
            (degree_connPoly_le _ _))))))).trans (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs4 hov)
      (UsesOnly.sub (usesLabels_connPoly (by unfold coreW; omega) hzi)
        (UsesOnly.mul (usesLabels_sVar hsig hov)
          (usesLabels_connPoly ((coreA_lt _).trans_le (by omega)) hzi))),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le ((degree_connPoly_le _ _).trans (by omega))
          ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
            (degree_connPoly_le _ _))))))).trans (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_connPoly]
  · refine ⟨UsesOnly.mul (usesLabels_sVar hs1 hov)
      (UsesOnly.sub (UsesOnly.append
        (usesLabels_connPoly ((coreB_lt _).trans_le (by omega)) hzi)
        (usesLabels_connPoly ((coreB_lt _).trans_le (by omega)) hzi))
        (usesLabels_sVar ht hov)),
      ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
        ((degree_sub _ _).trans_le (max_le
          ((degree_append _ _).trans_le (max_le (degree_connPoly_le _ _) (degree_connPoly_le _ _)))
          (by simp))))).trans (by omega), ?_⟩
    simp [coeffSum_mul, coeffSum_sub, coeffSum_append, coeffSum_connPoly]

/-- Label, degree and coefficient bounds for the arithmetic row. -/
theorem arithRow_props {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g) :
    UsesLabels n (arithRow g P) ∧ (arithRow g P).degree ≤ g + 1 ∧
    (arithRow g P).coeffSum ≤ 2 ^ g * P.coeffSum := by
  have hov : siteMainOverhead ≤ n := by omega
  have h74 : 74 ≤ siteMainOverhead := by unfold siteMainOverhead; omega
  have hhs : idxHstar < siteMainUsedScalars := by unfold idxHstar siteMainUsedScalars; omega
  have ham : idxAMMinus1 < siteMainUsedScalars := by
    unfold idxAMMinus1 idxAExp idxAExpStep siteMainUsedScalars; omega
  have hmono : ∀ t ∈ P, UsesLabels n (clearedMonomial g t.2) ∧
      (clearedMonomial g t.2).degree ≤ g ∧ (clearedMonomial g t.2).coeffSum ≤ 2 ^ g :=
        fun t ht => by
    have hlen : t.2.length ≤ g := PolyList.degree_le_iff.1 hdeg t ht
    refine ⟨UsesOnly.mul (UsesOnly.pow (usesLabels_sVar hhs hov) _)
      (usesOnly_prod fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        exact UsesOnly.append (usesLabels_sVar hhs hov)
          (usesLabels_connPoly ((coreB_lt _).trans_le (by omega)) (outLabel_lt (hP t ht i hi) hn))),
      ?_, ?_⟩
    · have h1 : (PolyList.pow (sVar idxHstar) (g - t.2.length)).degree ≤ g - t.2.length :=
        (degree_pow_le _ _).trans (by simp)
      have h2 : (PolyList.prod (t.2.map fun i =>
          ((sVar idxHstar) ++ (connPoly (coreB outPortX0) (outLabel i))))).degree ≤ t.2.length := by
        refine (degree_prod_le _).trans ?_
        rw [List.map_map]
        have hle : ∀ (l : List ℕ) (f : ℕ → ℕ), (∀ i ∈ l, f i ≤ 1) → (l.map f).sum ≤ l.length := by
          intro l f hf; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := hf a (.head _); have := ih fun b hb => hf b (.tail _ hb); omega
        exact hle t.2 _ fun i _ =>
          (degree_append _ _).trans_le (max_le (by simp) (degree_connPoly_le _ _))
      exact (degree_mul_le _ _).trans ((Nat.add_le_add h1 h2).trans (by omega))
    · rw [clearedMonomial, coeffSum_mul, coeffSum_pow, coeffSum_sVar, one_pow, one_mul,
        coeffSum_prod, List.map_map]
      have heq : (t.2.map (PolyList.coeffSum ∘ fun i =>
          ((sVar idxHstar) ++ (connPoly (coreB outPortX0) (outLabel i))))).prod =
          2 ^ t.2.length := by
        induction t.2 with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, Function.comp_apply,
            coeffSum_append, coeffSum_sVar, coeffSum_connPoly, pow_succ']
          rw [ih]
      rw [heq]
      exact Nat.pow_le_pow_right (by omega) hlen
  unfold arithRow clearedDPoly
  refine ⟨UsesOnly.mul (usesLabels_sVar ham hov)
    (usesOnly_sum fun q hq => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact UsesOnly.smul (hmono t ht).1 _),
    ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sum_le fun q hq => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact (degree_smul _ _).trans_le (hmono t ht).2.1))).trans (by omega), ?_⟩
  rw [coeffSum_mul, coeffSum_sVar, one_mul, coeffSum_sum, List.map_map]
  have hsum : ∀ (L : List (ℤ × List ℕ)),
      (∀ t ∈ L, (clearedMonomial g t.2).coeffSum ≤ 2 ^ g) →
      (L.map (PolyList.coeffSum ∘ fun t => PolyList.smul t.1 (clearedMonomial g t.2))).sum ≤
        2 ^ g * (L.map fun t => t.1.natAbs).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [coeffSum_smul]
      have h1 := hL t (.head _)
      have h2 := ih fun u hu => hL u (.tail _ hu)
      calc t.1.natAbs * (clearedMonomial g t.2).coeffSum +
            (ts.map (PolyList.coeffSum ∘ fun u => PolyList.smul u.1 (clearedMonomial g u.2))).sum
          ≤ t.1.natAbs * 2 ^ g + 2 ^ g * (ts.map fun u => u.1.natAbs).sum :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ = 2 ^ g * (t.1.natAbs + (ts.map fun u => u.1.natAbs).sum) := by ring
  exact hsum P fun t ht => (hmono t ht).2.2

/-- One Lipschitz constant bounds the degree times the coefficient mass of every row. -/
theorem allRows_lip {b g : ℕ} {P : PolyList ℕ} (hdeg : P.degree ≤ g) :
    ∀ R ∈ allRows b g P, R.degree * R.coeffSum ≤ siteMainLip g P := by
  have hn : b + siteMainOverhead ≤ b + siteMainOverhead := le_rfl
  have hov : siteMainOverhead ≤ b + siteMainOverhead := by omega
  have hfac : 1 ≤ lagrangeFact54 := Nat.factorial_pos 54
  intro R hR
  unfold allRows fixedRows at hR
  simp only [List.mem_append, List.mem_singleton] at hR
  rcases hR with (((h1 | h2) | h3) | h4) | rfl
  · have hp := fixedCoreRows_props hov R h1
    have hmul : R.degree * R.coeffSum ≤ 80 := Nat.mul_le_mul hp.2.1 hp.2.2
    unfold siteMainLip; omega
  · have hp := fixedStarRows_props hov R h2
    have hmul : R.degree * R.coeffSum ≤ 40000 := Nat.mul_le_mul hp.2.1 hp.2.2
    unfold siteMainLip; omega
  · have hp := fixedCutRows_props hov R h3
    have hmul : R.degree * R.coeffSum ≤ 4 * (50000 * lagrangeFact54) :=
      Nat.mul_le_mul hp.2.1 hp.2.2
    unfold siteMainLip; omega
  · have hp := dynOutRows_props hn R h4
    have hmul : R.degree * R.coeffSum ≤ 16 := Nat.mul_le_mul hp.2.1 hp.2.2
    unfold siteMainLip; omega
  · have hP : P.UsesOnly {i | i < P.varBound} := fun t ht i hi => PolyList.lt_varBound ht hi
    have hp := arithRow_props (n := P.varBound + siteMainOverhead) le_rfl hP hdeg
    have hmul : (arithRow g P).degree * (arithRow g P).coeffSum ≤
        (g + 1) * (2 ^ g * P.coeffSum) := Nat.mul_le_mul hp.2.1 hp.2.2
    unfold siteMainLip
    have hle : (g + 1) * (2 ^ g * P.coeffSum) ≤ (g + 1) * 2 ^ g * (1 + P.coeffSum) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    omega

end Percolation.SiteMain
