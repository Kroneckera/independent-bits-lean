/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyListOps
public import Percolation.Undecidability.Pair.SiteMain.Layout.Labels
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Canonical pair variables and the triangular gate system

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (eval_append eval_const eval_pow eval_sum eval_var usesOnly_const
  usesOnly_var)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Canonical pair variables and `PolyList (ℕ × ℕ)` constructors -/

/-- Canonical off-diagonal pair variable `(min i j, max i j)`. -/
def pairVar (i j : ℕ) : ℕ × ℕ :=
  if i < j then (i, j) else (j, i)

/-- Sorting distinct labels gives an admissible increasing pair. -/
theorem pairVar_lt {n i j : ℕ} (hne : i ≠ j) (hi : i < n) (hj : j < n) :
    (pairVar i j).1 < (pairVar i j).2 ∧ (pairVar i j).2 < n := by
  unfold pairVar; split_ifs <;> dsimp only <;> constructor <;> omega

/-- Sorting the labels preserves a pair reading by symmetry of connection. -/
theorem pairConn_pairVar {n : ℕ} (μ : Setoid (Fin n) → ℝ)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    pairConn μ (pairVar i j) = connProb μ ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold pairVar
  split_ifs
  · exact pairConn_of_lt μ hi hj
  · rw [pairConn_of_lt μ hj hi, connProb_comm]

/-- Connection polynomial for terminals `i, j`: constant `1` if `i = j`, else `PolyList.var (pairVar
i j)`. -/
def connPoly (i j : ℕ) : PolyList (ℕ × ℕ) :=
  if i = j then PolyList.const 1 else PolyList.var (pairVar i j)

/-- Scalar leaf variable polynomial for index `k < siteMainUsedScalars`. -/
def sVar (k : ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.var (scalarVar k)

/-- A scalar variable reads its root-to-leaf coordinate. -/
@[simp] theorem eval_sVar (k : ℕ) (x : ℕ × ℕ → ℝ) : (sVar k).eval x = x (scalarVar k) := by
  simp [sVar]

/-- On a normalized law the connection polynomial reads the specified pair. -/
theorem eval_connPoly_pairConn {n : ℕ} (μ : Setoid (Fin n) → ℝ)
    (hsum : ∑ π, μ π = 1) {i j : ℕ} (hi : i < n) (hj : j < n) :
    (connPoly i j).eval (pairConn μ) = connProb μ ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold connPoly
  split_ifs with hEq
  · subst hEq
    simp only [eval_const, Int.cast_one, connProb_def]
    have huniv : ({π : Setoid (Fin n) | π ⟨i, hi⟩ ⟨i, hi⟩} : Set (Setoid (Fin n))) = Set.univ := by
      ext π; simp [Setoid.refl]
    rw [huniv, lawProb_univ, hsum]
  · rw [eval_var]
    exact pairConn_pairVar μ hi hj

/-! ### The `2016` Binary-DAG scalar gates (`idx = 2 .. 2017`) -/

/-- Number of scalar gate equations (`2018 - 2 = 2016`). -/
def siteMainNumGates : ℕ := 2016

/-- Fixed (parameter-independent) gate specifications `(lhs, rhs)` for `m = k.val + 2`,
with placeholders at the 3 dynamic indices `m ∈ {2, 3, 28}` (`k ∈ {0, 1, 26}`). -/
@[irreducible] def fixedGateSpec (k : Fin siteMainNumGates) : PolyList (ℕ × ℕ) × PolyList (ℕ × ℕ) :=
  let m := k.val + 2
  if m < 26 then
    if m < 4 then (PolyList.const 1, PolyList.const 0)
    else if m = 4 then (PolyList.const 1, PolyList.mul (sVar idxUg) (sVar idxUg))
    else (PolyList.const 1, PolyList.mul (sVar (m - 1)) (sVar (m - 1)))
  else if m = 26 then (PolyList.const 1, PolyList.mul (sVar idxA) (sVar idxA))
  else if m = 27 then (PolyList.const 1, PolyList.mul (sVar idxT) (sVar idxS))
  else if m = 28 then (PolyList.const 1, PolyList.const 0)
  else if m < 45 then
    let j := m - 27
    (PolyList.const 1, PolyList.mul (sVar (idxSPow (j - 1))) (sVar idxS))
  else if m < 72 then
    let e := m - 43
    (PolyList.const 1, PolyList.mul (sVar (idxAPow2 (e - 1))) (sVar (idxAPow2 (e - 1))))
  else if m = 72 then (PolyList.const 1, PolyList.mul (sVar idxTg) (sVar (idxAPow2 28)))
  else if h465 : m < 465 then
    let which := (m - 73) / 28
    let bit := (m - 73) % 28
    let E := aTargetExp ⟨which, by omega⟩
    if bit = 0 then
      (PolyList.const 1, if E % 2 = 1 then sVar idxA else PolyList.const 1)
    else
      let prev := sVar (idxAExpStep which (bit - 1))
      (PolyList.const 1, if (E / 2 ^ bit) % 2 = 1 then PolyList.mul prev (sVar (idxAPow2
        bit)) else prev)
  else if m < 473 then
    let i := m - 465
    (PolyList.const 1, PolyList.mul (sVar idxTg) (sVar (idxAExp (i + 5))))
  else if m = 473 then (PolyList.const 1, PolyList.mul (sVar (idxScaleE 6)) (sVar idxQStar))
  else if m < 511 then
    let d := m - 474
    if d = 0 then (PolyList.const 1, PolyList.mul (sVar idxTg) (sVar (idxAExp 13)))
    else (PolyList.const 1, PolyList.mul (sVar (idxCutScale (d - 1))) (sVar idxA))
  else if m < 527 then
    let t := m - 511
    if t = 0 then (PolyList.const 1, PolyList.sub (PolyList.const 1) (sVar idxT))
    else (PolyList.const 1, PolyList.mul (sVar (idxOneMinusTPow (t -
      1))) (sVar (idxOneMinusTPow 0)))
  else if m < 530 then
    let w := m - 527
    let base := if w = 0 then idxCutScale 22 else if w = 1 then idxCutScale 10 else idxCutScale 8
    (PolyList.const 1, PolyList.mul (sVar base) (sVar (idxOneMinusTPow 0)))
  else if m < 566 then
    let t := m - 530
    if t = 0 then (PolyList.const 1, PolyList.sub (PolyList.const 1) (sVar idxR))
    else (PolyList.const 1, PolyList.mul (sVar (idxOneMinusRPow (t -
      1))) (sVar (idxOneMinusRPow 0)))
  else if m < 578 then
    let e := m - 565
    (PolyList.const 1, PolyList.mul (sVar (idxOneMinusRPow2 (e - 1))) (sVar (idxOneMinusRPow2 (e -
      1))))
  else if h617 : m < 617 then
    let which := (m - 578) / 13
    let bit := (m - 578) % 13
    let E := omrTargetExp ⟨which, by omega⟩
    if bit = 0 then
      (PolyList.const 1, if E % 2 = 1 then sVar (idxOneMinusRPow 0) else PolyList.const 1)
    else
      let prev := sVar (idxOMRExpStep which (bit - 1))
      (PolyList.const 1, if (E / 2 ^ bit) % 2 = 1 then PolyList.mul prev (sVar (idxOneMinusRPow2
        bit)) else prev)
  else if m < 654 then
    let t := m - 617
    if t = 0 then (PolyList.const 1, sVar (idxOMRExp 1))
    else (PolyList.const 1, PolyList.mul (sVar (idxOMRL (t - 1))) (sVar (idxOneMinusRPow 0)))
  else if m < 691 then
    let t := m - 654
    if t = 0 then (PolyList.const 1, sVar (idxOMRExp 0))
    else (PolyList.const 1, PolyList.mul (sVar (idxOMRR (t - 1))) (sVar (idxOneMinusRPow 0)))
  else if m = 691 then (PolyList.const 1, PolyList.mul (sVar (idxScaleE 0)) (sVar (idxOMRExp 2)))
  else if m = 692 then (PolyList.const 1, PolyList.mul (sVar (idxScaleE 1)) (sVar (idxOMRExp 2)))
  else if m < 698 then
    let w := m - 693
    if w = 0 then (PolyList.const 1, PolyList.mul (sVar idxRhsCubic) (sVar (idxOneMinusTPow 15)))
    else if w = 1 then (PolyList.const 1, PolyList.mul (sVar idxRhsLinear) (sVar
      (idxOneMinusTPow 11)))
    else if w = 2 then (PolyList.const 1, PolyList.mul (sVar idxRhsLinear) (sVar
      (idxOneMinusTPow 5)))
    else if w = 3 then (PolyList.const 1, PolyList.mul (sVar idxRhsCubic) (sVar
      (idxOneMinusTPow 5)))
    else (PolyList.const 1, PolyList.mul (sVar (idxRHSBase 3)) (sVar idxT))
  else if m < 753 then
    let c : ℤ := ((m - 698) + 1 : ℕ)
    (PolyList.const 1, PolyList.sub (PolyList.smul c (sVar idxRSq))
      (PolyList.smul (2 * c ^ 2) (PolyList.mul (sVar idxRSq) (sVar idxRSq))))
  else if m < 808 then
    let c : ℤ := ((m - 753) + 1 : ℕ)
    (PolyList.const 1, PolyList.sub (PolyList.smul c (sVar idxR))
      (PolyList.smul (2 * c ^ 2) (PolyList.mul (sVar idxR) (sVar idxRSq))))
  else if m < 863 then
    let j := m - 808
    (((PolyList.const 1) ++ (sVar (idxLayerC j))), sVar (idxLayerOptNum j))
  else if m < 918 then
    let j := m - 863
    if j = 0 then (PolyList.const 1, PolyList.sub (PolyList.const 1) (sVar idxRSq))
    else (PolyList.const 1, PolyList.mul (sVar (idxLagPrefix (j - 1)))
      (PolyList.sub (PolyList.const 1) (PolyList.smul ((j + 1 : ℕ) : ℤ) (sVar idxRSq))))
  else if m < 973 then
    let j := m - 918
    (PolyList.sub (PolyList.const 1) (PolyList.smul ((j + 1 : ℕ) : ℤ) (sVar idxRSq)),
      sVar (idxLagPrefix 54))
  else
    let j := (m - 973) / 19
    let o := (m - 973) % 19
    if o = 0 then (PolyList.const 2, sVar (idxLagProd j))
    else (PolyList.const 1, PolyList.mul (sVar (idxLagBHalf j (o - 1))) (((PolyList.const 1) ++
      (sVar (idxLayerC j)))))

/-- Complete specification `(lhs, rhs)` of gate `k : Fin 2016` (defining `scalarLeaf (k + 2)`). -/
def gateSpec (g : ℕ) (H : ℤ) (k : Fin siteMainNumGates) : PolyList (ℕ × ℕ) × PolyList (ℕ × ℕ) :=
  if k.val = 0 then (PolyList.const (2 * H), PolyList.mul (sVar idxS) (sVar idxX))
  else if k.val = 1 then (PolyList.const 1, PolyList.pow (sVar idxU0) g)
  else if k.val = 26 then (PolyList.const 1, PolyList.pow (sVar idxT) g)
  else fixedGateSpec k

/-- Gate equation polynomial `lhs * sVar (k + 2) - rhs`. -/
def gatePoly (g : ℕ) (H : ℤ) (k : Fin siteMainNumGates) : PolyList (ℕ × ℕ) :=
  let (l, r) := gateSpec g H k
  PolyList.sub (PolyList.mul l (sVar (k.val + 2))) r

/-- Constant sum of squares of the `2013` parameter-independent gates. -/
def fixedGateSqSum : PolyList (ℕ × ℕ) :=
  PolyList.sum (((List.finRange siteMainNumGates).filter
      fun k => decide (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26)).map fun k =>
    let (l, r) := fixedGateSpec k
    PolyList.pow (PolyList.sub (PolyList.mul l (sVar (k.val + 2))) r) 2)

/-- Sum of squares of the `3` dynamic gates (`u₀`, `u_g`, `t_g`). -/
def dynGateSqSum (g : ℕ) (H : ℤ) : PolyList (ℕ × ℕ) :=
  let e0 := PolyList.sub (PolyList.mul (PolyList.const (2 * H)) (sVar idxU0)) (PolyList.mul (sVar
      idxS) (sVar idxX))
  let e1 := PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxUg)) (PolyList.pow
      (sVar idxU0) g)
  let e26 := PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxTg)) (PolyList.pow
      (sVar idxT) g)
  PolyList.pow e0 2 ++ PolyList.pow e1 2 ++ PolyList.pow e26 2

/-- The fixed and parameter-dependent sums account for exactly one square per gate. -/
theorem eval_fixedGateSqSum_add_dynGateSqSum (g : ℕ) (H : ℤ) (x : ℕ × ℕ → ℝ) :
    (fixedGateSqSum ++ dynGateSqSum g H).eval x =
      ∑ k : Fin siteMainNumGates, ((gatePoly g H k).eval x) ^ 2 := by
  let f : Fin siteMainNumGates → ℝ := fun k => ((gatePoly g H k).eval x) ^ 2
  have hk0 : (⟨0, by unfold siteMainNumGates; omega⟩ : Fin siteMainNumGates) ∈ univ := mem_univ _
  have hk1 : (⟨1, by unfold siteMainNumGates; omega⟩ : Fin siteMainNumGates) ∈ univ := mem_univ _
  have hk26 : (⟨26, by unfold siteMainNumGates; omega⟩ : Fin siteMainNumGates) ∈ univ := mem_univ _
  have hpart : ∑ k : Fin siteMainNumGates, f k =
      (∑ k ∈ univ.filter (fun k : Fin siteMainNumGates => k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26),
        f k) + (f ⟨0, by unfold siteMainNumGates; omega⟩ +
          f ⟨1, by unfold siteMainNumGates; omega⟩ +
          f ⟨26, by unfold siteMainNumGates; omega⟩) := by
    rw [← sum_filter_add_sum_filter_not univ
      (fun k : Fin siteMainNumGates => k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26)]
    refine congrArg (_ + ·) ?_
    have hset : univ.filter (fun k : Fin siteMainNumGates =>
        ¬(k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26)) =
        {⟨0, by unfold siteMainNumGates; omega⟩,
         ⟨1, by unfold siteMainNumGates; omega⟩,
         ⟨26, by unfold siteMainNumGates; omega⟩} := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    have h0126 : (⟨0, by unfold siteMainNumGates; omega⟩ : Fin siteMainNumGates) ∉
        ({⟨1, by unfold siteMainNumGates; omega⟩,
          ⟨26, by unfold siteMainNumGates; omega⟩} : Finset (Fin siteMainNumGates)) := by
      simp [Fin.ext_iff]
    have h126 : (⟨1, by unfold siteMainNumGates; omega⟩ : Fin siteMainNumGates) ∉
        ({⟨26, by unfold siteMainNumGates; omega⟩} : Finset (Fin siteMainNumGates)) := by
      simp [Fin.ext_iff]
    rw [hset, sum_insert h0126, sum_insert h126, sum_singleton]
    ring
  rw [eval_append, hpart]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold fixedGateSqSum
    rw [eval_sum, List.map_map]
    have hlist : ((List.finRange siteMainNumGates).filter
        (fun k => decide (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26))).Nodup :=
      (List.nodup_finRange _).filter _
    have hsum_eq := List.sum_toFinset (f := fun k =>
      ((PolyList.pow (PolyList.sub (PolyList.mul (fixedGateSpec k).1 (sVar (k.val +
        2))) (fixedGateSpec k).2) 2).eval x)) hlist
    change (List.map (fun k =>
      ((PolyList.pow (PolyList.sub (PolyList.mul (fixedGateSpec k).1 (sVar (k.val +
        2))) (fixedGateSpec k).2) 2).eval x))
        ((List.finRange siteMainNumGates).filter
          (fun k => decide (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26)))).sum = _
    rw [← hsum_eq]
    have hfinset : ((List.finRange siteMainNumGates).filter
        (fun k => decide (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26))).toFinset =
        univ.filter (fun k : Fin siteMainNumGates => k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 26) := by
      ext k
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, mem_filter, mem_univ]
    rw [hfinset]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h0, h1, h26⟩ := (mem_filter.1 hk).2
    simp only [f, gatePoly, gateSpec, h0, h1, h26, ↓reduceIte, eval_pow]
  · simp only [dynGateSqSum, f, gatePoly, gateSpec, idxU0, idxUg, idxTg,
      eval_append, eval_pow, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero]

/-- The connection polynomial respects any budget containing both labels. -/
theorem usesLabels_connPoly {n i j : ℕ} (hi : i < n) (hj : j < n) :
    UsesLabels n (connPoly i j) := by
  unfold connPoly
  split_ifs with hEq
  · exact usesOnly_const 1
  · exact usesOnly_var (pairVar_lt hEq hi hj)

/-- Each allocated scalar reads an increasing pair of labels in the budget. -/
theorem usesLabels_sVar {n k : ℕ} (hk : k < siteMainUsedScalars)
    (hn : siteMainOverhead ≤ n) : UsesLabels n (sVar k) := by
  intro t ht e he
  simp only [sVar, PolyList.var, List.mem_singleton] at ht
  subst ht; simp only [List.mem_singleton] at he; subst he
  unfold scalarVar scalarRoot scalarLeaf
  have hlt := scalarLeaf_lt_overhead_of_lt_used hk
  unfold scalarLeaf at hlt
  exact ⟨by omega, by omega⟩

/-- Each scalar variable has degree one. -/
@[simp] theorem degree_sVar (k : ℕ) : (sVar k).degree = 1 := by simp [sVar]

/-- A connection polynomial is constant or linear. -/
theorem degree_connPoly_le (i j : ℕ) : (connPoly i j).degree ≤ 1 := by
  unfold connPoly; split_ifs <;> simp

/-- Every scalar variable has coefficient mass one. -/
@[simp] theorem coeffSum_sVar (k : ℕ) : (sVar k).coeffSum = 1 := by
  simp [sVar, PolyList.var, PolyList.coeffSum]

/-- Every connection polynomial has coefficient mass one, including on the diagonal. -/
theorem coeffSum_connPoly (i j : ℕ) : (connPoly i j).coeffSum = 1 := by
  unfold connPoly; split_ifs <;> simp [PolyList.const, PolyList.var, PolyList.coeffSum]

/-- Symbolic closed-form Lipschitz bound `L₀` covering every gate and every row. -/
def siteMainLip (g : ℕ) (P : PolyList ℕ) : ℕ :=
  1000000 * lagrangeFact54 + (g + 1) * 2 ^ g * (1 + P.coeffSum)

/-- Symbolic gate weight `B = 10000 * (2 + 2 * L₀) ^ 2017`. -/
def siteMainB (g : ℕ) (P : PolyList ℕ) : ℤ :=
  10000 * (2 + 2 * (siteMainLip g P : ℤ)) ^ (siteMainNumGates + 1)

end Percolation.SiteMain
