/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Interpolation.ExtrapolationAtOne
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Gates
public import Percolation.Undecidability.Pair.SiteMain.Layout.DisabledArms

/-!
# Monitor, calibration, output and cleared cut polynomials

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Core ruler monitor, calibration, and output rows -/

/-- All 18 ports in canonical order `0 .. 17`. -/
def allPorts18 : List Port18 :=
  (List.finRange 18).map port18Equiv.symm

/-- Fixed non-output tested core terminals (`B_x, A_x, C_x, U`). -/
def coreFixedTested : List ℕ :=
  List.range 54 ++ [coreU]

/-- Core marks and sockets (`B_x, A_x`, indices `0 .. 35`). -/
def coreMarksAndSockets : List ℕ :=
  List.range 36

/-- Monitor residual rows `scale * (P_{z B} - σ)`, `scale * (P_{z A} - σ)`, and
`scale * (P_{z v} - σ * P_{A v})` for `v ∈ tested` (`v ≠ B, A`). -/
def monitorRows (scaleIdx sigIdx B A z : ℕ) (tested : List ℕ) : List (PolyList (ℕ × ℕ)) :=
  [ PolyList.mul (sVar scaleIdx) (PolyList.sub (connPoly z B) (sVar sigIdx)),
    PolyList.mul (sVar scaleIdx) (PolyList.sub (connPoly z A) (sVar sigIdx)) ] ++
  ((tested.filter fun v => decide (v ≠ B ∧ v ≠ A)).map fun v =>
    PolyList.mul (sVar scaleIdx) (PolyList.sub (connPoly z v) (PolyList.mul (sVar sigIdx)
      (connPoly A v))))

/-- Monitor rows for the eighteen core ports. -/
def corePortRows : List (PolyList (ℕ × ℕ)) := allPorts18.flatMap fun x =>
    monitorRows (idxScaleE 4) idxSigCore (coreB x) (coreA x) (coreZ x) coreFixedTested

/-- Reverse monitor checks on the core marks and sockets. -/
def coreReverseRows : List (PolyList (ℕ × ℕ)) := allPorts18.flatMap fun x =>
    ((coreMarksAndSockets.filter fun v => decide (v ≠ coreB x ∧ v ≠ coreA x)).map fun v =>
      PolyList.mul (sVar (idxScaleE 3))
        (PolyList.sub (connPoly (coreZ x) v) (PolyList.mul (sVar idxSigCore) (connPoly
          (coreB x) v))))

/-- Guard and switch calibrations on core triples. -/
def coreTripleRows : List (PolyList (ℕ × ℕ)) := allPorts18.flatMap fun x =>
    [ PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreB x) (coreA x)) (sVar idxT)),
      PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreB x) (coreC x)) (sVar idxT)),
      PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly (coreA x) (coreC x)) (sVar idxT)),
      PolyList.mul (sVar (idxScaleE 2)) (PolyList.sub (connPoly coreU (coreA x)) (sVar idxQCore)),
      PolyList.mul (sVar (idxScaleE 2))
        (PolyList.sub (connPoly coreU (coreB x)) (PolyList.mul (sVar idxQCore) (sVar idxT))) ]

/-- Pairwise alternating sums of core readings. -/
def coreAlternatingRows : List (PolyList (ℕ × ℕ)) := (List.finRange 18).flatMap fun i =>
    ((List.finRange 18).filter fun j => decide (i < j)).map fun j =>
      let xi := port18Equiv.symm i
      let xj := port18Equiv.symm j
      let alt := ((PolyList.sub (PolyList.sub (connPoly (coreA xi) (coreA xj)) (connPoly (coreA xi)
          (coreB xj)))
        (connPoly (coreB xi) (coreA xj))) ++ (connPoly (coreB xi) (coreB xj)))
      PolyList.sub (PolyList.mul (sVar (idxScaleE 2)) alt)
        (PolyList.mul (PolyList.mul (sVar (idxScaleE 2)) (sVar idxQCore)) (sVar
          (idxOneMinusTPow 1)))

/-- Fixed core ruler rows (monitors, reverse anchor-leak monitors, triple/switch calibrations,
and pairwise alternating sums). -/
def fixedCoreRows : List (PolyList (ℕ × ℕ)) :=
  let monPorts := corePortRows
  let a0 := coreA (port18Equiv.symm 0)
  let monSwitch := monitorRows (idxScaleE 4) idxSigCore coreU a0 coreW coreFixedTested
  let revPorts := coreReverseRows
  let calTriple := coreTripleRows
  let calAlt := coreAlternatingRows
  monPorts ++ monSwitch ++ revPorts ++ calTriple ++ calAlt

/-- Designated same-group output reading ports `x₀, y₀`. -/
def outPortX0 : Port18 := (0, false, 0)

/-- The second output port in the same group as the first. -/
def outPortY0 : Port18 := (0, false, 1)

/-- Output monitor and complementarity rows for unknown `i` (`outLabel i`). -/
def dynOutRowsOne (i : ℕ) : List (PolyList (ℕ × ℕ)) :=
  let z := outLabel i
  let a0 := coreA (port18Equiv.symm 0)
  (allPorts18.map fun x =>
    PolyList.mul (sVar (idxScaleE 4))
      (PolyList.sub (connPoly (coreZ x) z) (PolyList.mul (sVar idxSigCore) (connPoly
        (coreA x) z)))) ++
  [ PolyList.mul (sVar (idxScaleE 4))
      (PolyList.sub (connPoly coreW z) (PolyList.mul (sVar idxSigCore) (connPoly a0 z))),
    PolyList.mul (sVar (idxScaleE 1))
      (PolyList.sub (((connPoly (coreB outPortX0) z) ++ (connPoly (coreB outPortY0) z)))
        (sVar idxT)) ]

/-- Dynamic output rows for unknowns `0 .. b - 1`. -/
def dynOutRows (b : ℕ) : List (PolyList (ℕ × ℕ)) :=
  (List.range b).flatMap dynOutRowsOne

/-! ### Two-star probe rows (`fixedStarRows`, completely symbolic) -/

/-- Exterior star terminal indices `V ∪ {c, d}`. -/
def starExtList : List ℕ :=
  List.range 36 ++ [starSlotIdx .rootC, starSlotIdx .rootD]

/-- All non-monitor star terminal indices (`sd.nonMonSet`). -/
def starNonMonList : List ℕ :=
  starExtList ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.mid j)) ++
  [starSlotIdx .switchU] ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.markM j)) ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.sockM j)) ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.witM j)) ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.markH j)) ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.sockH j)) ++
  ((List.finRange siteMainArms).map fun j => starSlotIdx (.witH j)) ++
  ((List.finRange siteMainTagsPerSide).map fun a => starSlotIdx (.tagL a)) ++
  ((List.finRange siteMainTagsPerSide).map fun b => starSlotIdx (.tagR b))

/-- Half-port terminal indices `B, A, C, z` for `i : Fin (2 * siteMainArms)`. -/
def starHalfBIdx (i : Fin (2 * siteMainArms)) : ℕ :=
  if hi : i.val < siteMainArms then starSlotIdx (.markM ⟨i.val, hi⟩)
  else starSlotIdx (.markH ⟨i.val - siteMainArms, by omega⟩)

/-- Socket label of a half-port. -/
def starHalfAIdx (i : Fin (2 * siteMainArms)) : ℕ :=
  if hi : i.val < siteMainArms then starSlotIdx (.sockM ⟨i.val, hi⟩)
  else starSlotIdx (.sockH ⟨i.val - siteMainArms, by omega⟩)

/-- Witness label of a half-port. -/
def starHalfCIdx (i : Fin (2 * siteMainArms)) : ℕ :=
  if hi : i.val < siteMainArms then starSlotIdx (.witM ⟨i.val, hi⟩)
  else starSlotIdx (.witH ⟨i.val - siteMainArms, by omega⟩)

/-- Monitor label of a half-port. -/
def starHalfZIdx (i : Fin (2 * siteMainArms)) : ℕ :=
  if hi : i.val < siteMainArms then starSlotIdx (.monM ⟨i.val, hi⟩)
  else starSlotIdx (.monH ⟨i.val - siteMainArms, by omega⟩)

/-- Symbolic scalar polynomial representing the nominal rate `y` of arm `j : Fin 4950`. -/
def starArmRateYPoly (j : Fin siteMainArms) : PolyList (ℕ × ℕ) :=
  let (layer, _, k) := decodeArm j
  if k.isOptional then sVar (idxLayerOptY layer.val)
  else PolyList.smul ((layer.val + 1 : ℕ) : ℤ) (sVar idxR)

/-- Symbolic scalar polynomial representing `sd.halfRate i`. -/
def starHalfRatePoly (i : Fin (2 * siteMainArms)) : PolyList (ℕ × ℕ) :=
  if hi : i.val < siteMainArms then sVar idxR
  else starArmRateYPoly ⟨i.val - siteMainArms, by omega⟩

/-- Root index (`c` or `d`) of arm `j : Fin 4950`. -/
def starArmRootIdx (j : Fin siteMainArms) : ℕ :=
  if (decodeArm j).2.2.side then starSlotIdx .rootD else starSlotIdx .rootC

/-- Core endpoint index (`0 .. 35`) of arm `j : Fin 4950`. -/
def starArmEndptIdx (j : Fin siteMainArms) : ℕ :=
  armEndptIdx (decodeArm j).2.1 (decodeArm j).2.2

/-- Scalar leaf index for `(1 - r) ^ |setL a|`. -/
def tagLOMRIdx (a : Fin siteMainTagsPerSide) : ℕ :=
  match decodeTagIdx a with
  | none => idxOMRL 36
  | some (_, aFin) =>
      match finToAssign aFin with
      | .tripleSepOmit _ _ => idxOMRL 19
      | _ => idxOMRL 18

/-- Scalar leaf index for `(1 - r) ^ |setR b|`. -/
def tagROMRIdx (b : Fin siteMainTagsPerSide) : ℕ :=
  match decodeTagIdx b with
  | none => idxOMRR 36
  | some (_, aFin) =>
      match finToAssign aFin with
      | .tripleSepOmit _ _ => idxOMRR 19
      | _ => idxOMRR 18

/-- Endpoint and midpoint calibrations for the two halves of each arm. -/
def starArmRows : List (PolyList (ℕ × ℕ)) := (List.finRange siteMainArms).flatMap fun j =>
    let bm := starSlotIdx (.markM j); let bh := starSlotIdx (.markH j)
    let uj := starSlotIdx (.mid j); let rt := starArmRootIdx j; let ep := starArmEndptIdx j
    let yP := starArmRateYPoly j; let omr := sVar (idxOneMinusRPow 0)
    let omy := PolyList.sub (PolyList.const 1) yP
    [ PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly bm rt) (sVar idxR)),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly bm uj) (sVar idxR)),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly bh ep) yP),
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly bh uj) yP) ] ++
    starExtList.flatMap fun v =>
      [ PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (PolyList.mul omr (PolyList.sub (connPoly uj v) (connPoly bh v)))
            (PolyList.mul (PolyList.mul (sVar idxR) omy) (PolyList.sub (connPoly rt v)
              (connPoly bm v)))),
        PolyList.mul (sVar (idxScaleE 5))
          (PolyList.sub (PolyList.mul omy (PolyList.sub (connPoly uj v) (connPoly bm v)))
            (PolyList.mul (PolyList.mul yP omr) (PolyList.sub (connPoly ep v) (connPoly bh v)))) ]

/-- Triple and switch tests on half-ports. -/
def starTripleRows : List (PolyList (ℕ × ℕ)) := (List.finRange (2 * siteMainArms)).flatMap fun i =>
    let bi := starHalfBIdx i; let ai := starHalfAIdx i; let ci := starHalfCIdx i
    let si := starHalfRatePoly i; let u := starSlotIdx .switchU
    [ PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly bi ai) si),
      PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly bi ci) si),
      PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly ai ci) si),
      PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly u ai) (sVar idxQStar)),
      PolyList.mul (sVar (idxScaleE 6)) (PolyList.sub (connPoly u bi) (PolyList.mul (sVar
        idxQStar) si)) ]

/-- Alternating sums between half-ports. -/
def starAlternatingRows : List (PolyList (ℕ × ℕ)) := (List.finRange (2 *
    siteMainArms)).flatMap fun i =>
    ((List.finRange (2 * siteMainArms)).filter fun j => decide (i < j)).map fun j =>
      let bi := starHalfBIdx i; let ai := starHalfAIdx i
      let bj := starHalfBIdx j; let aj := starHalfAIdx j
      let alt := ((PolyList.sub (PolyList.sub (connPoly ai aj) (connPoly ai bj)) (connPoly bi aj))
          ++ (connPoly bi bj))
      let rhs := PolyList.mul (PolyList.mul (sVar idxScaleQStar) (PolyList.sub (PolyList.const 1)
          (starHalfRatePoly i)))
        (PolyList.sub (PolyList.const 1) (starHalfRatePoly j))
      PolyList.sub (PolyList.mul (sVar (idxScaleE 6)) alt) rhs

/-- The left tag readings and checks on disabled arms. -/
def leftTagRows : List (PolyList (ℕ × ℕ)) := (List.finRange siteMainTagsPerSide).flatMap fun a =>
    let tl := starSlotIdx (.tagL a); let c := starSlotIdx .rootC
    PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly tl c) (PolyList.sub (PolyList.const 1)
      (sVar (tagLOMRIdx a)))) ::
    (((List.finRange siteMainArms).filter fun j => isDisabledArm false a j).map fun j =>
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly tl (starSlotIdx (.markM j)))
        (sVar idxR)))

/-- The right tag readings and checks on disabled arms. -/
def rightTagRows : List (PolyList (ℕ × ℕ)) := (List.finRange siteMainTagsPerSide).flatMap fun b =>
    let tr := starSlotIdx (.tagR b); let d := starSlotIdx .rootD
    PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly tr d) (PolyList.sub (PolyList.const 1)
      (sVar (tagROMRIdx b)))) ::
    (((List.finRange siteMainArms).filter fun j => isDisabledArm true b j).map fun j =>
      PolyList.mul (sVar (idxScaleE 5)) (PolyList.sub (connPoly tr (starSlotIdx (.markM j)))
        (sVar idxR)))

/-- Isolation rows on both sides when all arms are disabled. -/
def fullTagRows : List (PolyList (ℕ × ℕ)) :=
    ((starExtList.filter fun v => decide (v ≠ starSlotIdx .rootC)).map fun v =>
      PolyList.mul (sVar (idxScaleE 5))
        (PolyList.sub (connPoly (starSlotIdx .rootC) v) (connPoly (starSlotIdx (.tagL
          fullTagIdx)) v))) ++
    ((starExtList.filter fun v => decide (v ≠ starSlotIdx .rootD)).map fun v =>
      PolyList.mul (sVar (idxScaleE 5))
        (PolyList.sub (connPoly (starSlotIdx .rootD) v) (connPoly (starSlotIdx (.tagR
          fullTagIdx)) v)))

/-- Fixed two-star probe pair-test rows (`StarPairTestsAt` scaled by `scaleE 7, 6, 5`). -/
def fixedStarRows : List (PolyList (ℕ × ℕ)) :=
  let h0 : Fin siteMainArms := ⟨0, by unfold siteMainArms; omega⟩
  let monHalf := (List.finRange (2 * siteMainArms)).flatMap fun i =>
    monitorRows (idxScaleE 7) idxSigStar (starHalfBIdx i) (starHalfAIdx i) (starHalfZIdx i)
      starNonMonList
  let monSw := monitorRows (idxScaleE 7) idxSigStar (starSlotIdx .switchU)
    (starSlotIdx (.sockM h0)) (starSlotIdx .switchW) starNonMonList
  let monTL := (List.finRange siteMainTagsPerSide).flatMap fun a =>
    monitorRows (idxScaleE 7) idxSigStar (starSlotIdx (.tagL a)) (starSlotIdx .rootC)
      (starSlotIdx (.monL a)) starNonMonList
  let monTR := (List.finRange siteMainTagsPerSide).flatMap fun b =>
    monitorRows (idxScaleE 7) idxSigStar (starSlotIdx (.tagR b)) (starSlotIdx .rootD)
      (starSlotIdx (.monR b)) starNonMonList
  let calTrip := starTripleRows
  let calAlt := starAlternatingRows
  let armRows := starArmRows
  let tagLRows := leftTagRows
  let tagRRows := rightTagRows
  let fullRows := fullTagRows
  monHalf ++ monSw ++ monTL ++ monTR ++ calTrip ++ calAlt ++ armRows ++ tagLRows ++ tagRRows ++
    fullRows

/-! ### Cleared 55-node Lagrange cut-test rows (`fixedCutRows`) -/

/-- Index `pq : Fin 3` such that `orderedGroupPair pq = opponents g`. -/
def opponentsPairIdx : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0

/-- The chosen ordered pair consists of the other two groups. -/
theorem orderedGroupPair_opponentsPairIdx (g : Fin 3) :
    orderedGroupPair (opponentsPairIdx g) = opponents g := by
  fin_cases g <;> decide

/-- Explicit list of elements of `properSubsetsZ3 s` (computable without `Finset.toList`). -/
def properSubsetsZ3List : Fin 6 → List (ZMod 3)
  | ⟨0, _⟩ => [0]
  | ⟨1, _⟩ => [1]
  | ⟨2, _⟩ => [2]
  | ⟨3, _⟩ => [0, 1]
  | ⟨4, _⟩ => [0, 2]
  | ⟨5, _⟩ => [1, 2]

/-- Symbolic polynomial for `2 * s ^ d * pairWeightZ s u` (`2 s^{d+1}` if `u = 0`, else
`s^d - s^{d+1}`). -/
def twoPWSPowPoly (d : ℕ) (u : ZMod 3) : PolyList (ℕ × ℕ) :=
  if u = 0 then PolyList.smul 2 (sVar (idxSPow (d + 1)))
  else PolyList.sub (sVar (idxSPow d)) (sVar (idxSPow (d + 1)))

/-- Degree-`≤ 4` cleared-interpolation polynomial for a single cut assignment `id : AssignId` at
scale leaf `scaleIdx`: on exact scalars `y`, evaluates to
`y(scaleIdx) * (1 - r)^4950 * 54! * r^108 * C(id)`. -/
def clearedAssignPoly (scaleIdx : ℕ) (id : AssignId) : PolyList (ℕ × ℕ) :=
  let o := assignOptCount (assignRole id)
  let remIdx := match id with
    | .tripleSepOmit _ _ => idxOneMinusRPow 33
    | _ => idxOneMinusRPow 35
  PolyList.sum ((List.finRange siteMainLayers).map fun j =>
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
      (PolyList.mul (PolyList.mul prodScale (sVar remIdx)) delta)))

/-- Cleared bracket `[U_S]_r` polynomial at scales `(mScale, kScale)`. -/
def clearedBrUPoly (mScale kScale : ℕ) (x : Port18) (r : ZMod 3) (qU : Fin 21) :
    PolyList (ℕ × ℕ) :=
  PolyList.sub (clearedAssignPoly mScale (.treeEdge (opponentsPairIdx x.1) 0 r))
    (clearedAssignPoly kScale (.twoOpp x qU))

/-- Cleared bracket `[U_S V_T]_r` polynomial at scales `(mScale, kScale)`. -/
def clearedBrUVPoly (mScale kScale : ℕ) (x : Port18) (r : ZMod 3) (qU qV qUV : Fin 21) :
    PolyList (ℕ × ℕ) :=
  ((PolyList.sub (PolyList.sub (clearedAssignPoly mScale (.treeEdge (opponentsPairIdx x.1) 0 r))
    (clearedAssignPoly kScale (.twoOpp x qU)))
    (clearedAssignPoly kScale (.twoOpp x qV))) ++ (clearedAssignPoly kScale (.twoOpp x qUV)))

/-- Second-hit rows comparing the six pairs of opposing reports. -/
def secondHitRows : List (PolyList (ℕ × ℕ)) := allPorts18.map fun x =>
    let H := PolyList.sum
      [ clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 9 10 11,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 1 12 13 14,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 15 16 17,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 2 18 19 20,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 3 4 5,
        clearedBrUVPoly (idxCutScale 10) (idxCutScaleOMT 2) x 0 6 7 8 ]
    let J := PolyList.sum
      [ clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 9,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 1 13,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 16,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 2 18,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 3,
        clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 6 ]
    let sPol := PolyList.sub (((PolyList.sub (sVar (idxSPow 10)) (PolyList.smul 2 (sVar (idxSPow
        11)))) ++ (PolyList.smul 3 (sVar (idxSPow 12))))) (PolyList.smul 2 (sVar (idxSPow 13)))
    ((PolyList.sub (PolyList.smul 2 H) (PolyList.smul 2 J)) ++ (PolyList.smul (lagrangeFact54 : ℤ)
      (PolyList.mul (sVar (idxRHSBase 4)) sPol)))

/-- Calibrations for observations of one opponent. -/
def oneOpponentRows : List (PolyList (ℕ × ℕ)) := allPorts18.flatMap fun x => [false,
    true].flatMap fun opp =>
    (List.finRange 6).map fun s =>
      let P := if opp then (opponents x.1).2 else (opponents x.1).1
      PolyList.sub (PolyList.smul 2 (PolyList.sub (clearedAssignPoly (idxCutScale 24) (.display P))
          (clearedAssignPoly (idxCutScaleOMT 0) (.oneOpp x opp s))))
        (PolyList.smul (lagrangeFact54 : ℤ) (PolyList.mul (sVar (idxRHSBase 1))
          (PolyList.sum ((properSubsetsZ3List s).map (twoPWSPowPoly 5)))))

/-- All 12 families of cleared cut-test rows corresponding to `RulerCutBounds`. -/
def fixedCutRows : List (PolyList (ℕ × ℕ)) :=
  let fac : ℤ := (lagrangeFact54 : ℤ)
  let z3List : List (ZMod 3) := [0, 1, 2]
  let boolList : List Bool := [false, true]
  let rForb := (List.finRange 3).flatMap fun pq => boolList.flatMap fun c =>
    z3List.flatMap fun r₁ => z3List.map fun r₂ =>
      PolyList.sub (clearedAssignPoly (idxCutScale 30) (.forbidden pq c r₁ r₂))
        (PolyList.smul fac (sVar (idxRHSBase 0)))
  let rTrip := (List.finRange 3).flatMap fun g => (List.finRange 20).flatMap fun t =>
    let c1 := clearedAssignPoly (idxCutScale 28) (.triple1 g t)
    [ PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple2 g t)) c1,
      PolyList.sub (clearedAssignPoly (idxCutScale 28) (.triple3 g t)) c1,
      PolyList.sub (PolyList.sub (clearedAssignPoly (idxCutScale 28) (.tripleSepOmit g t))
        (clearedAssignPoly (idxCutScale 28) (.tripleSepOff g t))) c1 ]
  let rDisp := (List.finRange 3).map fun P =>
    PolyList.sub (clearedAssignPoly (idxCutScale 24) (.display P))
      (PolyList.smul fac (PolyList.mul (sVar (idxRHSBase 1)) (sVar (idxSPow 5))))
  let rTwoD := (List.finRange 3).map fun pq =>
    PolyList.sub (clearedAssignPoly (idxCutScale 12) (.twoDisplay pq))
      (PolyList.smul fac (PolyList.mul (sVar (idxRHSBase 2)) (sVar (idxSPow 10))))
  let rIsol := (List.finRange 3).flatMap fun pq => boolList.flatMap fun c =>
    boolList.flatMap fun side => z3List.map fun r =>
      clearedAssignPoly (idxCutScale 10) (.isolated pq c side r)
  let rTree := (List.finRange 3).flatMap fun pq => (List.finRange 5).map fun e =>
    PolyList.sub (PolyList.sum (z3List.map fun r => clearedAssignPoly (idxCutScale 10)
      (.treeEdge pq e r)))
      (clearedAssignPoly (idxCutScale 10) (.twoDisplay pq))
  let rMr := (List.finRange 3).flatMap fun pq => z3List.map fun r =>
    PolyList.sub (PolyList.smul 2 (clearedAssignPoly (idxCutScale 12) (.treeEdge pq 0 r)))
      (PolyList.smul fac (PolyList.mul (sVar (idxRHSBase 2)) (twoPWSPowPoly 10 r)))
  let rFull := [ PolyList.sub (clearedAssignPoly (idxCutScale 0) .fullAgree)
    (PolyList.smul fac (PolyList.mul (sVar idxRhsLinear) (sVar (idxSPow 17)))) ]
  let rOneOpp := oneOpponentRows
  let rTie := allPorts18.flatMap fun x =>
    [ PolyList.sub (clearedBrUPoly (idxCutScale 12) (idxCutScaleOMT 1) x 0 0)
        (PolyList.smul fac (PolyList.mul (sVar (idxRHSBase 2)) (sVar (idxSPow 12)))),
      PolyList.sub (((clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 0)) ++
        (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 1))))
        (PolyList.smul 2 (clearedAssignPoly (idxCutScaleOMT 1) (.twoOpp x 2))) ]
  let rSec := secondHitRows
  rForb ++ rTrip ++ rDisp ++ rTwoD ++ rIsol ++ rTree ++ rMr ++ rFull ++ rOneOpp ++ rTie ++ rSec

end Percolation.SiteMain
