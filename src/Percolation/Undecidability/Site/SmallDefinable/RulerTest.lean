/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.RulerCuts

/-!
# Clearing the denominators of the ruler tests

See `GUIDE.md` §10. Each reading is divided by the probability of its guard pattern. Successive
pattern sizes give a common positive denominator for the two-opponent brackets. The cleared
inequalities thus have integral polynomial expressions.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open Percolation.SiteRuler
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-! ### The 36-terminal rational spectrum test `SiteRuler36Passes` -/

/-- Cleared-denominator cut probability `N(c) = lawProb μ' (rulerCutEvent c)`. -/
noncomputable def cutMass (μ' : Setoid (Fin 18 × Bool) → ℝ) (c : RulerCut) : ℝ :=
  lawProb μ' (rulerCutEvent c)

/-- Cleared-denominator cut evaluation `cutMass / patternProb`. -/
noncomputable def cutVal (μ' : Setoid (Fin 18 × Bool) → ℝ) (a : ℝ) (c : RulerCut) : ℝ :=
  cutMass μ' c / patternProb (fun _ => a ^ 2) c.viewFin

/-- Algebraic pattern probability `(a ^ 2) ^ k * (1 - a ^ 2) ^ (18 - k)`. -/
def patPow (a : ℝ) (k : ℕ) : ℝ :=
  (a ^ 2) ^ k * (1 - a ^ 2) ^ (18 - k)

/-- For equal rates only the number of active ports affects the pattern probability. -/
theorem patternProb_eq_patPow (a : ℝ) (S : Finset (Fin 18)) :
    patternProb (fun _ : Fin 18 => a ^ 2) S = patPow a S.card := by
  unfold patternProb patPow
  rw [prod_const, prod_const, card_compl, Fintype.card_fin]

/-- Cleared-denominator integer-polynomial form of the 18-port (`36`-terminal) ruler test at
scale `a` and candidate reciprocal `s` (half tolerances `a / 2` and `a ^ 3 / 2`, cleared by `2`).
-/
def SiteRuler36Passes {T : Type*} [Finite T] (ι : Fin 18 × Bool ↪ T) (s a : ℝ)
    (μ : Setoid T → ℝ) : Prop :=
  let μ' := lawComap ι μ
  let t := a ^ 2
  let N := cutMass μ'
  lawProb μ {π | ∃ u ∈ Set.range ι, ∃ v ∉ Set.range ι, π u v} = 0 ∧
  lawProb μ' (pairSupportForbidden 18) = 0 ∧
  (∀ S : Finset (Fin 18), lawProb μ' (exactGuardEvent S) = patPow a S.card) ∧
  (∀ e ∈ nonfacingPairs, |2 * (N (forbiddenPairCut e) - patPow a 2)| ≤ patPow a 2 * a ^ 3) ∧
  (∀ tr ∈ groupTriples,
    |2 * (N (tripleCut2 tr.1 tr.2.1 tr.2.2) - N (tripleCut1 tr.1 tr.2.1 tr.2.2))| ≤
      patPow a 3 * a ^ 3 ∧
    |2 * (N (tripleCut3 tr.1 tr.2.1 tr.2.2) - N (tripleCut1 tr.1 tr.2.1 tr.2.2))| ≤
      patPow a 3 * a ^ 3 ∧
    |2 * (N (tripleSepCut tr.1 tr.2.1 tr.2.2) - N (tripleCut1 tr.1 tr.2.1 tr.2.2))| ≤
      patPow a 3 * a ^ 3) ∧
  (∀ P : Fin 3, |2 * (N (displayCut P) - patPow a 6 * s ^ 5)| ≤ patPow a 6 * a) ∧
  (∀ P Q : Fin 3, P < Q →
    |2 * (N (twoGroupDisplayCut P Q) - patPow a 12 * s ^ 10)| ≤ patPow a 12 * a) ∧
  (∀ P Q : Fin 3, P < Q → ∀ c : Bool, ∀ v ∈ board P Q c,
    |2 * N (isolatedBoardCut P Q c v)| ≤ patPow a 12 * a ^ 3) ∧
  (∀ P Q : Fin 3, P < Q → ∀ e ∈ spanningTreeEdges P,
    |2 * ((∑ r : ZMod 3, N (treeEdgeCut P Q e r)) - N (twoGroupDisplayCut P Q))| ≤
      patPow a 12 * a ^ 3) ∧
  (∀ P Q : Fin 3, P < Q → ∀ r : ZMod 3,
    |2 * N (treeEdgeCut P Q (fixedTreeEdge P) r) -
        patPow a 12 * s ^ 10 * (if r = 0 then 2 * s else 1 - s)| ≤ patPow a 12 * a) ∧
  |2 * (N fullAgreeCut - patPow a 18 * s ^ 17)| ≤ patPow a 18 * a ∧
  (∀ (x : Port18) (P : Fin 3), P ≠ x.1 →
    ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
      |2 * (t * N (displayCut P) - (1 - t) * N (oneOppCut x P S)) -
          t * patPow a 6 * s ^ 5 * ∑ u ∈ S, (if u = 0 then 2 * s else 1 - s)| ≤
        t * patPow a 6 * a) ∧
  (∀ x : Port18,
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    let m0 := t * N (treeEdgeCut P Q (fixedTreeEdge P) 0)
    let kU0 := (1 - t) * N (twoOppCut x 0 {0} ∅)
    let kV0 := (1 - t) * N (twoOppCut x 0 ∅ {0})
    let kUV0 := (1 - t) * N (twoOppCut x 0 {0} {0})
    let denom := t * patPow a 12
    |2 * (m0 - kU0 - denom * s ^ 12)| ≤ denom * a ∧
    |2 * (kU0 + kV0 - 2 * kUV0)| ≤ denom * a ∧
    let brU' (r : ZMod 3) (S : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r S ∅)
    let brV' (r : ZMod 3) (T : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r ∅ T)
    let brUV' (r : ZMod 3) (S T : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r S ∅) -
        (1 - t) * N (twoOppCut x r ∅ T) + (1 - t) * N (twoOppCut x r S T)
    let J' := (brU' 1 {1} + brV' 1 {2}) + (brV' 2 {1} + brU' 2 {2}) +
      (brU' 0 {1} + brU' 0 {2})
    let H' := (brUV' 1 {1} {0, 2} + brUV' 1 {0, 1} {2}) +
      (brUV' 2 {0, 2} {1} + brUV' 2 {2} {0, 1}) +
      (brUV' 0 {1} {2} + brUV' 0 {2} {1})
    |2 * H' - t * (2 * J' - denom * s ^ 10 * ((1 - s) ^ 2 + 2 * s ^ 2 * (1 - s)))| ≤
      denom * a ^ 3)

/-! ### Equivalence of `SiteRuler36Passes` with `RulerCutBounds` on `cutVal` -/

private lemma card_viewFin_eq (c : RulerCut) : c.viewFin.card = c.view.card :=
  card_map _

private lemma card_groupPorts_union {P Q : Fin 3} (hPQ : P < Q) :
    (groupPorts P ∪ groupPorts Q).card = 12 := by
  have hdisj : Disjoint (groupPorts P) (groupPorts Q) :=
    Finset.disjoint_left.2 fun x h1 h2 =>
      hPQ.ne ((mem_groupPorts.1 h1).symm.trans (mem_groupPorts.1 h2))
  rw [card_union_of_disjoint hdisj, card_groupPorts, card_groupPorts]

private lemma card_insert_groupPorts {x : Port18} {P : Fin 3} (hP : P ≠ x.1) :
    (insert x (groupPorts P)).card = 7 := by
  rw [card_insert_of_notMem (fun h => hP (mem_groupPorts.1 h).symm), card_groupPorts]

private lemma card_insert_opponents (x : Port18) :
    (insert x (groupPorts (opponents x.1).1 ∪ groupPorts (opponents x.1).2)).card = 13 := by
  have hsp := opponents_spec x.1
  have hnm : x ∉ groupPorts (opponents x.1).1 ∪ groupPorts (opponents x.1).2 := by
    simp only [mem_union, mem_groupPorts, not_or]
    exact ⟨hsp.2.1, hsp.2.2⟩
  rw [card_insert_of_notMem hnm, card_groupPorts_union hsp.1]

private lemma abs_mul_two_div_iff {x d tol : ℝ} (hd : 0 < d) :
    |x / d| ≤ tol / 2 ↔ |2 * x| ≤ d * tol := by
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
  constructor <;> intro h <;> linarith

private lemma abs_div_two_mul_iff {y d tol : ℝ} (hd : 0 < d) :
    |y / (2 * d)| ≤ tol / 2 ↔ |y| ≤ d * tol := by
  have h2d : 0 < 2 * d := mul_pos zero_lt_two hd
  rw [abs_div, abs_of_pos h2d, div_le_iff₀ h2d]
  constructor <;> intro h <;> linarith

private lemma div_patPow_succ {a : ℝ} {k : ℕ} (ha0 : 0 < a) (ha1 : a < 1) (hk : k < 18) (x : ℝ) :
    x / patPow a (k + 1) = ((1 - a ^ 2) * x) / (a ^ 2 * patPow a k) := by
  have ht0 : 0 < a ^ 2 := sq_pos_of_pos ha0
  have h1mt0 : 0 < 1 - a ^ 2 := by nlinarith
  have hstep : a ^ 2 * patPow a k = (1 - a ^ 2) * patPow a (k + 1) := by
    unfold patPow
    have hsub : 18 - k = (18 - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ, pow_succ]; ring
  have hp1 : 0 < patPow a (k + 1) := mul_pos (pow_pos ht0 _) (pow_pos h1mt0 _)
  have hp0 : 0 < patPow a k := mul_pos (pow_pos ht0 _) (pow_pos h1mt0 _)
  rw [div_eq_div_iff hp1.ne' (mul_pos ht0 hp0).ne']
  calc x * (a ^ 2 * patPow a k) = x * ((1 - a ^ 2) * patPow a (k + 1)) := by rw [hstep]
    _ = (1 - a ^ 2) * x * patPow a (k + 1) := by ring

private lemma cutVal_eq (μ' : Setoid (Fin 18 × Bool) → ℝ) (a : ℝ)
    (c : RulerCut) (k : ℕ) (hk : c.view.card = k) : cutVal μ' a c = cutMass μ' c / patPow a k := by
  unfold cutVal; rw [patternProb_eq_patPow, card_viewFin_eq, hk]

private lemma two_pairWeight (s : ℝ) (r : ZMod 3) :
    2 * pairWeightZ s r = if r = 0 then 2 * s else 1 - s := by
  unfold pairWeightZ; split_ifs <;> ring

private lemma patPow_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) : 0 < patPow a k :=
  mul_pos (pow_pos (sq_pos_of_pos ha0) k) (pow_pos (by nlinarith : 0 < 1 - a ^ 2) _)

private lemma cutBounds_iff (val : RulerCut → ℝ) (a s ε₁ ε₃ : ℝ) :
    RulerCutBounds val a s ε₁ ε₃ ↔
    (∀ e ∈ nonfacingPairs, |val (forbiddenPairCut e) - 1| ≤ ε₃) ∧
    (∀ t ∈ groupTriples,
    |val (tripleCut2 t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃ ∧
    |val (tripleCut3 t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃ ∧
    |val (tripleSepCut t.1 t.2.1 t.2.2) - val (tripleCut1 t.1 t.2.1 t.2.2)| ≤ ε₃) ∧
    (∀ P : Fin 3, |val (displayCut P) - s ^ 5| ≤ ε₁) ∧
    (∀ P Q : Fin 3, P < Q → |val (twoGroupDisplayCut P Q) - s ^ 10| ≤ ε₁) ∧
    (∀ P Q : Fin 3, P < Q → ∀ c : Bool, ∀ v ∈ board P Q c,
    |val (isolatedBoardCut P Q c v)| ≤ ε₃) ∧
    (∀ P Q : Fin 3, P < Q → ∀ e ∈ spanningTreeEdges P,
    |(∑ r : ZMod 3, val (treeEdgeCut P Q e r)) - val (twoGroupDisplayCut P Q)| ≤ ε₃) ∧
    (∀ P Q : Fin 3, P < Q → ∀ r : ZMod 3,
    |cutMr val P Q r - s ^ 10 * pairWeightZ s r| ≤ ε₁) ∧
    (|val fullAgreeCut - s ^ 17| ≤ ε₁) ∧
    (∀ (x : Port18) (P : Fin 3), P ≠ x.1 →
    ∀ S : Finset (ZMod 3), S.Nonempty → S ≠ univ →
      |(val (displayCut P) - val (oneOppCut x P S)) - s ^ 5 * ∑ u ∈ S, pairWeightZ s u| ≤ ε₁) ∧
    ∀ x : Port18,
      |brU val x 0 {0} - s ^ 10 * s ^ 2| ≤ ε₁ ∧
      |brU val x 0 {0} + brV val x 0 {0} - 2 * brUV val x 0 {0} {0}| ≤ ε₁ ∧
      |rulerH val x - a ^ 2 * (rulerJ val x - s ^ 10 *
        ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))| ≤ ε₃ := by
  constructor
  · intro h
    exact ⟨h.forbidden, h.triple, h.display, h.twoDisplay, h.isolated, h.treeSum, h.mr, h.fullAgree,
      h.oneOpp, fun x => ⟨h.tieReport x, h.tieMismatch x, h.secondHit x⟩⟩
  · rintro ⟨hf, ht, hd, hd', hi, htree, hm, ha, ho, hr⟩
    exact ⟨hf, ht, hd, hd', hi, htree, hm, ha, ho, fun x => (hr x).1,
      fun x => (hr x).2.1, fun x => (hr x).2.2⟩

private lemma cleared_reports_iff {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (μ' : Setoid (Fin 18 × Bool) → ℝ) (x : Port18) :
    let t := a ^ 2
    let N := cutMass μ'
    let val := cutVal μ' a
    (|brU val x 0 {0} - s ^ 10 * s ^ 2| ≤ a / 2 ∧
      |brU val x 0 {0} + brV val x 0 {0} - 2 * brUV val x 0 {0} {0}| ≤ a / 2 ∧
      |rulerH val x - a ^ 2 * (rulerJ val x - s ^ 10 *
        ((1 - s) ^ 2 / 2 + s ^ 2 * (1 - s)))| ≤ a ^ 3 / 2) ↔
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    let m0 := t * N (treeEdgeCut P Q (fixedTreeEdge P) 0)
    let kU0 := (1 - t) * N (twoOppCut x 0 {0} ∅)
    let kV0 := (1 - t) * N (twoOppCut x 0 ∅ {0})
    let kUV0 := (1 - t) * N (twoOppCut x 0 {0} {0})
    let denom := t * patPow a 12
    |2 * (m0 - kU0 - denom * s ^ 12)| ≤ denom * a ∧
    |2 * (kU0 + kV0 - 2 * kUV0)| ≤ denom * a ∧
    let brU' (r : ZMod 3) (S : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r S ∅)
    let brV' (r : ZMod 3) (T : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r ∅ T)
    let brUV' (r : ZMod 3) (S T : Finset (ZMod 3)) :=
      t * N (treeEdgeCut P Q (fixedTreeEdge P) r) - (1 - t) * N (twoOppCut x r S ∅) -
        (1 - t) * N (twoOppCut x r ∅ T) + (1 - t) * N (twoOppCut x r S T)
    let J' := (brU' 1 {1} + brV' 1 {2}) + (brV' 2 {1} + brU' 2 {2}) +
      (brU' 0 {1} + brU' 0 {2})
    let H' := (brUV' 1 {1} {0, 2} + brUV' 1 {0, 1} {2}) +
      (brUV' 2 {0, 2} {1} + brUV' 2 {2} {0, 1}) +
      (brUV' 0 {1} {2} + brUV' 0 {2} {1})
    |2 * H' - t * (2 * J' - denom * s ^ 10 * ((1 - s) ^ 2 + 2 * s ^ 2 * (1 - s)))| ≤
      denom * a ^ 3 := by
  dsimp only
  let N := cutMass μ'
  have hval : ∀ (c : RulerCut) (k : ℕ), c.view.card = k →
      cutVal μ' a c = N c / patPow a k := cutVal_eq μ' a
  have ht0 := sq_pos_of_pos ha0
  have hpat_pos := patPow_pos ha0 ha1
  have hsp := opponents_spec x.1
  have hden : 0 < a ^ 2 * patPow a 12 := mul_pos ht0 (hpat_pos 12)
  have h12 := (hpat_pos 12).ne'
  have hbrU : ∀ (r : ZMod 3) (S : Finset (ZMod 3)), S.Nonempty →
      brU (cutVal μ' a) x r S =
      (a ^ 2 * N (treeEdgeCut (opponents x.1).1 (opponents x.1).2
          (fixedTreeEdge (opponents x.1).1) r) -
        (1 - a ^ 2) * N (twoOppCut x r S ∅)) / (a ^ 2 * patPow a 12) := fun r S hS => by
    unfold brU cutMr cutKr
    simp only [hS.ne_empty, false_and, ↓reduceIte]
    rw [hval _ 12 (card_groupPorts_union hsp.1), hval _ 13 (card_insert_opponents x),
      div_patPow_succ (k := 12) ha0 ha1 (by omega)]
    field_simp [h12, ht0.ne']
  have hbrV : ∀ (r : ZMod 3) (T : Finset (ZMod 3)), T.Nonempty →
      brV (cutVal μ' a) x r T =
      (a ^ 2 * N (treeEdgeCut (opponents x.1).1 (opponents x.1).2
          (fixedTreeEdge (opponents x.1).1) r) -
        (1 - a ^ 2) * N (twoOppCut x r ∅ T)) / (a ^ 2 * patPow a 12) := fun r T hT => by
    unfold brV cutMr cutKr
    simp only [hT.ne_empty, and_false, ↓reduceIte]
    rw [hval _ 12 (card_groupPorts_union hsp.1), hval _ 13 (card_insert_opponents x),
      div_patPow_succ (k := 12) ha0 ha1 (by omega)]
    field_simp [h12, ht0.ne']
  have hbrUV : ∀ (r : ZMod 3) (S T : Finset (ZMod 3)), S.Nonempty → T.Nonempty →
      brUV (cutVal μ' a) x r S T =
      (a ^ 2 * N (treeEdgeCut (opponents x.1).1 (opponents x.1).2
          (fixedTreeEdge (opponents x.1).1) r) -
        (1 - a ^ 2) * N (twoOppCut x r S ∅) - (1 - a ^ 2) * N (twoOppCut x r ∅ T) +
        (1 - a ^ 2) * N (twoOppCut x r S T)) / (a ^ 2 * patPow a 12) := fun r S T hS hT => by
    unfold brUV cutMr cutKr
    simp only [hS.ne_empty, hT.ne_empty, false_and, and_false, ↓reduceIte]
    rw [hval _ 12 (card_groupPorts_union hsp.1),
      hval (twoOppCut x r S ∅) 13 (card_insert_opponents x),
      hval (twoOppCut x r ∅ T) 13 (card_insert_opponents x),
      hval (twoOppCut x r S T) 13 (card_insert_opponents x),
      div_patPow_succ (k := 12) ha0 ha1 (by omega),
      div_patPow_succ (k := 12) ha0 ha1 (by omega),
      div_patPow_succ (k := 12) ha0 ha1 (by omega)]
    field_simp [h12, ht0.ne']
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [hbrU 0 {0} (by simp)]
    rw [← abs_mul_two_div_iff hden]
    apply iff_of_eq
    congr 2
    field_simp [hden.ne']; ring
  · rw [hbrU 0 {0} (by simp), hbrV 0 {0} (by simp), hbrUV 0 {0} {0} (by simp) (by simp)]
    rw [← abs_mul_two_div_iff hden]
    apply iff_of_eq
    congr 2
    field_simp [hden.ne']; ring
  · unfold rulerH rulerJ
    rw [hbrUV 1 {1} {0, 2} (by simp) (by simp),
      hbrUV 1 {0, 1} {2} (by simp) (by simp),
      hbrUV 2 {0, 2} {1} (by simp) (by simp),
      hbrUV 2 {2} {0, 1} (by simp) (by simp),
      hbrUV 0 {1} {2} (by simp) (by simp),
      hbrUV 0 {2} {1} (by simp) (by simp),
      hbrU 1 {1} (by simp), hbrV 1 {2} (by simp),
      hbrV 2 {1} (by simp), hbrU 2 {2} (by simp),
      hbrU 0 {1} (by simp), hbrU 0 {2} (by simp)]
    rw [← abs_div_two_mul_iff hden]
    apply iff_of_eq
    congr 2
    field_simp [hden.ne']; ring

/-- On `0 < a < 1`, the cut inequalities in `SiteRuler36Passes` are equivalent to
`RulerCutBounds (cutVal (lawComap ι μ) a) a s (a / 2) (a ^ 3 / 2)`. -/
theorem siteRuler36Passes_iff_rulerCutBounds {T : Type*} [Finite T] (ι : Fin 18 × Bool ↪ T)
    {s a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (μ : Setoid T → ℝ) :
    SiteRuler36Passes ι s a μ ↔
      lawProb μ {π | ∃ u ∈ Set.range ι, ∃ v ∉ Set.range ι, π u v} = 0 ∧
      lawProb (lawComap ι μ) (pairSupportForbidden 18) = 0 ∧
      (∀ S : Finset (Fin 18), lawProb (lawComap ι μ) (exactGuardEvent S) = patPow a S.card) ∧
      RulerCutBounds (cutVal (lawComap ι μ) a) a s (a / 2) (a ^ 3 / 2) := by
  have ht0 := sq_pos_of_pos ha0
  have hpat_pos := patPow_pos ha0 ha1
  set μ' := lawComap ι μ
  set N := cutMass μ'
  have hval : ∀ (c : RulerCut) (k : ℕ), c.view.card = k →
      cutVal μ' a c = N c / patPow a k := cutVal_eq μ' a
  have htwo_pw := two_pairWeight s
  rw [cutBounds_iff]
  unfold SiteRuler36Passes
  dsimp only
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  symm
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))))
  · refine forall₂_congr fun e he => ?_
    have hc : (forbiddenPairCut e).view.card = 2 := by
      have hne : e.1 ≠ e.2 := fun h => by
        have hlt := (mem_filter.1 he).2.1; rw [h] at hlt; exact lt_irrefl _ hlt
      exact card_pair hne
    rw [hval _ 2 hc, show N (forbiddenPairCut e) / patPow a 2 - 1 =
      (N (forbiddenPairCut e) - patPow a 2) / patPow a 2 by
        field_simp [(hpat_pos 2).ne']]
    exact abs_mul_two_div_iff (hpat_pos 2)
  · refine forall₂_congr fun tr htr => ?_
    have hmem := (mem_filter.1 htr).2
    have h12 : tr.1 ≠ tr.2.1 := fun h => ne_of_lt hmem.2.2.1 (congrArg port18Equiv h)
    have h23 : tr.2.1 ≠ tr.2.2 := fun h => ne_of_lt hmem.2.2.2 (congrArg port18Equiv h)
    have h13 : tr.1 ≠ tr.2.2 := fun h =>
      ne_of_lt (hmem.2.2.1.trans hmem.2.2.2) (congrArg port18Equiv h)
    have hc3 : ({tr.1, tr.2.1, tr.2.2} : Finset Port18).card = 3 := by
      rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    refine and_congr ?_ (and_congr ?_ ?_) <;>
      rw [hval _ 3 hc3, hval _ 3 hc3, ← sub_div, abs_mul_two_div_iff (hpat_pos 3)]
  · refine forall_congr' fun P => ?_
    rw [hval _ 6 (card_groupPorts P), show N (displayCut P) / patPow a 6 - s ^ 5 =
      (N (displayCut P) - patPow a 6 * s ^ 5) / patPow a 6 by
        field_simp [(hpat_pos 6).ne']]
    exact abs_mul_two_div_iff (hpat_pos 6)
  · refine forall_congr' fun P => forall₂_congr fun Q hPQ => ?_
    rw [hval _ 12 (card_groupPorts_union hPQ),
      show N (twoGroupDisplayCut P Q) / patPow a 12 - s ^ 10 =
        (N (twoGroupDisplayCut P Q) - patPow a 12 * s ^ 10) / patPow a 12 by
          field_simp [(hpat_pos 12).ne']]
    exact abs_mul_two_div_iff (hpat_pos 12)
  · refine forall_congr' fun P => forall₂_congr fun Q hPQ => forall_congr' fun c =>
      forall₂_congr fun v _ => ?_
    rw [hval _ 12 (card_groupPorts_union hPQ), abs_mul_two_div_iff (hpat_pos 12)]
  · refine forall_congr' fun P => forall₂_congr fun Q hPQ => forall₂_congr fun e _ => ?_
    simp_rw [hval (treeEdgeCut P Q e _) 12 (card_groupPorts_union hPQ), ← sum_div]
    rw [hval _ 12 (card_groupPorts_union hPQ), ← sub_div]
    exact abs_mul_two_div_iff (hpat_pos 12)
  · refine forall_congr' fun P => forall₂_congr fun Q hPQ => forall_congr' fun r => ?_
    unfold cutMr
    rw [hval _ 12 (card_groupPorts_union hPQ)]
    have hd := (hpat_pos 12).ne'
    have heq : 2 * (N (treeEdgeCut P Q (fixedTreeEdge P) r) -
        patPow a 12 * (s ^ 10 * pairWeightZ s r)) =
      2 * N (treeEdgeCut P Q (fixedTreeEdge P) r) -
        patPow a 12 * s ^ 10 * (if r = 0 then 2 * s else 1 - s) := by
      rw [← htwo_pw r]; ring
    rw [show N (treeEdgeCut P Q (fixedTreeEdge P) r) / patPow a 12 - s ^ 10 * pairWeightZ s r =
      (N (treeEdgeCut P Q (fixedTreeEdge P) r) - patPow a 12 * (s ^ 10 * pairWeightZ s r)) /
        patPow a 12 by field_simp [hd]]
    rw [abs_mul_two_div_iff (hpat_pos 12), heq]
  · have hc : fullAgreeCut.view.card = 18 := by simp [fullAgreeCut, RulerCut.ofRed]
    rw [hval _ 18 hc, show N fullAgreeCut / patPow a 18 - s ^ 17 =
      (N fullAgreeCut - patPow a 18 * s ^ 17) / patPow a 18 by
        field_simp [(hpat_pos 18).ne']]
    exact abs_mul_two_div_iff (hpat_pos 18)
  · refine forall_congr' fun x => forall₂_congr fun P hP => forall_congr' fun S =>
      imp_congr_right fun _ => imp_congr_right fun _ => ?_
    have hden : 0 < a ^ 2 * patPow a 6 := mul_pos ht0 (hpat_pos 6)
    rw [hval (displayCut P) 6 (card_groupPorts P),
      hval (oneOppCut x P S) 7 (card_insert_groupPorts hP)]
    have hdiff : N (displayCut P) / patPow a 6 - N (oneOppCut x P S) / patPow a 7 -
        s ^ 5 * ∑ u ∈ S, pairWeightZ s u =
      (a ^ 2 * N (displayCut P) - (1 - a ^ 2) * N (oneOppCut x P S) -
        a ^ 2 * patPow a 6 * (s ^ 5 * ∑ u ∈ S, pairWeightZ s u)) / (a ^ 2 * patPow a 6) := by
      rw [div_patPow_succ (k := 6) ha0 ha1 (by omega)]
      have h6 := (hpat_pos 6).ne'
      field_simp [h6, ht0.ne']
    rw [hdiff, abs_mul_two_div_iff hden]
    have hsum2 : 2 * (a ^ 2 * N (displayCut P) - (1 - a ^ 2) * N (oneOppCut x P S) -
        a ^ 2 * patPow a 6 * (s ^ 5 * ∑ u ∈ S, pairWeightZ s u)) =
      2 * (a ^ 2 * N (displayCut P) - (1 - a ^ 2) * N (oneOppCut x P S)) -
        a ^ 2 * patPow a 6 * s ^ 5 * ∑ u ∈ S, (if u = 0 then 2 * s else 1 - s) := by
      simp_rw [← htwo_pw, ← mul_sum]; ring
    rw [hsum2]
  · exact forall_congr' (cleared_reports_iff (s := s) ha0 ha1 μ')

end Percolation.SmallDefinable
