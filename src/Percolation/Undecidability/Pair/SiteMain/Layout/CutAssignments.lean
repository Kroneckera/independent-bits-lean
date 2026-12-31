/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Layout.Arms

/-!
# Indexing cuts, increasing triples and probe tags

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset
open Percolation.SiteRuler Percolation.SiteStars

namespace Percolation.SiteMain

/-! ### Explicit `1036` cut assignments (`AssignId`) -/

/-- The three ordered group pairs `(P, Q)` with `P < Q`. -/
def orderedGroupPair : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

/-- Every enumerated pair is strictly increasing. -/
theorem orderedGroupPair_lt (pq : Fin 3) : (orderedGroupPair pq).1 < (orderedGroupPair pq).2 := by
  fin_cases pq <;> decide

/-- The strictly increasing triples of positions in a group, in lexicographic order. -/
def triple : Fin 20 → Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1, 2)
  | ⟨1, _⟩ => (0, 1, 3)
  | ⟨2, _⟩ => (0, 1, 4)
  | ⟨3, _⟩ => (0, 1, 5)
  | ⟨4, _⟩ => (0, 2, 3)
  | ⟨5, _⟩ => (0, 2, 4)
  | ⟨6, _⟩ => (0, 2, 5)
  | ⟨7, _⟩ => (0, 3, 4)
  | ⟨8, _⟩ => (0, 3, 5)
  | ⟨9, _⟩ => (0, 4, 5)
  | ⟨10, _⟩ => (1, 2, 3)
  | ⟨11, _⟩ => (1, 2, 4)
  | ⟨12, _⟩ => (1, 2, 5)
  | ⟨13, _⟩ => (1, 3, 4)
  | ⟨14, _⟩ => (1, 3, 5)
  | ⟨15, _⟩ => (1, 4, 5)
  | ⟨16, _⟩ => (2, 3, 4)
  | ⟨17, _⟩ => (2, 3, 5)
  | ⟨18, _⟩ => (2, 4, 5)
  | _ => (3, 4, 5)

/-- The three positions returned by the triple enumeration are strictly increasing. -/
lemma triple_lt (t : Fin 20) :
    let tr := triple t
    tr.1 < tr.2.1 ∧ tr.2.1 < tr.2.2 := by
  fin_cases t <;> decide

/-- Every strictly increasing triple of positions occurs in the enumeration. -/
lemma triple_surjective : ∀ i j k : Fin 6, i < j → j < k →
    ∃ idx : Fin 20, triple idx = (i, j, k) := by
  decide

/-- Map `(g, i)` (`g : Fin 3`, `i : Fin 6`) to the `i`-th port of group `g`. -/
def groupPortAt (g : Fin 3) (i : Fin 6) : Port18 :=
  (g, decide (3 ≤ i.val), (i.val % 3 : ℕ))

/-- Different positions of one group give different ports. -/
lemma groupPortAt_injective (g : Fin 3) : Function.Injective (groupPortAt g) := by
  intro i j h
  have h1 : ∀ i j : Fin 6, decide (3 ≤ i.val) = decide (3 ≤ j.val) → i.val % 3 = j.val % 3 →
      i = j := by decide
  have hc : decide (3 ≤ i.val) = decide (3 ≤ j.val) := congrArg (fun p : Port18 => p.2.1) h
  have hr : ((i.val % 3 : ℕ) : ZMod 3) = ((j.val % 3 : ℕ) : ZMod 3) :=
    congrArg (fun p : Port18 => p.2.2) h
  have hr' : i.val % 3 = j.val % 3 := by
    have hval := congrArg ZMod.val hr
    simpa [ZMod.val_natCast, Nat.mod_mod] using hval
  exact h1 i j hc hr'

/-- The `6` nonempty proper subsets of `ZMod 3`. -/
def properSubsetsZ3 : Fin 6 → Finset (ZMod 3)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {2}
  | ⟨3, _⟩ => {0, 1}
  | ⟨4, _⟩ => {0, 2}
  | ⟨5, _⟩ => {1, 2}

/-- Explicit computable enumeration of all `1036` cut assignments needed for `RulerCutBounds`. -/
inductive AssignId : Type
  | forbidden (pq : Fin 3) (c : Bool) (r₁ r₂ : ZMod 3)
  | triple1 (g : Fin 3) (t : Fin 20)
  | triple2 (g : Fin 3) (t : Fin 20)
  | triple3 (g : Fin 3) (t : Fin 20)
  | tripleSepOmit (g : Fin 3) (t : Fin 20)
  | tripleSepOff (g : Fin 3) (t : Fin 20)
  | display (P : Fin 3)
  | twoDisplay (pq : Fin 3)
  | isolated (pq : Fin 3) (c : Bool) (side : Bool) (r : ZMod 3)
  | treeEdge (pq : Fin 3) (e : Fin 5) (r : ZMod 3)
  | fullAgree
  | oneOpp (x : Port18) (opp : Bool) (s : Fin 6)
  | twoOpp (x : Port18) (q : Fin 21)
deriving DecidableEq

/-- `O(1)` injective numbering of all `1036` `AssignId` values into `Fin 1036`. -/
def assignToFin : AssignId → Fin siteMainAssigns
  | .forbidden pq c r₁ r₂ =>
      ⟨pq.val * 18 + (if c then 9 else 0) + r₁.val * 3 + r₂.val, by
        have := pq.isLt; have := r₁.val_lt; have := r₂.val_lt
        unfold siteMainAssigns; split_ifs <;> omega⟩
  | .triple1 g t =>
      ⟨54 + g.val * 20 + t.val, by have := g.isLt; have := t.isLt; unfold siteMainAssigns; omega⟩
  | .triple2 g t =>
      ⟨114 + g.val * 20 + t.val, by have := g.isLt; have := t.isLt; unfold siteMainAssigns; omega⟩
  | .triple3 g t =>
      ⟨174 + g.val * 20 + t.val, by have := g.isLt; have := t.isLt; unfold siteMainAssigns; omega⟩
  | .tripleSepOmit g t =>
      ⟨234 + g.val * 20 + t.val, by have := g.isLt; have := t.isLt; unfold siteMainAssigns; omega⟩
  | .tripleSepOff g t =>
      ⟨294 + g.val * 20 + t.val, by have := g.isLt; have := t.isLt; unfold siteMainAssigns; omega⟩
  | .display P => ⟨354 + P.val, by have := P.isLt; unfold siteMainAssigns; omega⟩
  | .twoDisplay pq => ⟨357 + pq.val, by have := pq.isLt; unfold siteMainAssigns; omega⟩
  | .isolated pq c side r =>
      ⟨360 + pq.val * 12 + (if c then 6 else 0) + (if side then 3 else 0) + r.val, by
        have := pq.isLt; have := r.val_lt; unfold siteMainAssigns; split_ifs <;> omega⟩
  | .treeEdge pq e r =>
      ⟨396 + pq.val * 15 + e.val * 3 + r.val, by
        have := pq.isLt; have := e.isLt; have := r.val_lt; unfold siteMainAssigns; omega⟩
  | .fullAgree => ⟨441, by unfold siteMainAssigns; omega⟩
  | .oneOpp x opp s =>
      ⟨442 + (port18Equiv x).val * 12 + (if opp then 6 else 0) + s.val, by
        have := (port18Equiv x).isLt; have := s.isLt; unfold siteMainAssigns; split_ifs <;> omega⟩
  | .twoOpp x q =>
      ⟨658 + (port18Equiv x).val * 21 + q.val, by
        have := (port18Equiv x).isLt; have := q.isLt; unfold siteMainAssigns; omega⟩

/-- The `Port18 → PortRole` assignment attached to each `AssignId`. -/
def assignRole : AssignId → Port18 → PortRole
  | .forbidden pq c r₁ r₂ =>
      let (P, Q) := orderedGroupPair pq
      roleOfCut (forbiddenPairCut ((P, c, r₁), (Q, !(facingChunk P Q c), r₂))) true
  | .triple1 g t =>
      let (i, j, k) := triple t
      roleOfCut (tripleCut1 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)) true
  | .triple2 g t =>
      let (i, j, k) := triple t
      roleOfCut (tripleCut2 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)) true
  | .triple3 g t =>
      let (i, j, k) := triple t
      roleOfCut (tripleCut3 (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)) true
  | .tripleSepOmit g t =>
      let (i, j, k) := triple t
      roleOfCut (tripleSepCut (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)) true
  | .tripleSepOff g t =>
      let (i, j, k) := triple t
      roleOfCut (tripleSepCut (groupPortAt g i) (groupPortAt g j) (groupPortAt g k)) false
  | .display P => roleOfCut (displayCut P) true
  | .twoDisplay pq =>
      let (P, Q) := orderedGroupPair pq
      roleOfCut (twoGroupDisplayCut P Q) true
  | .isolated pq c side r =>
      let (P, Q) := orderedGroupPair pq
      let v : Port18 := if side then (Q, facingChunk P Q c, r) else (P, c, r)
      roleOfCut (isolatedBoardCut P Q c v) true
  | .treeEdge pq e r =>
      let (P, Q) := orderedGroupPair pq
      let ed := (spanningTreeEdges P)[e.val]'(by have := e.isLt; simp [spanningTreeEdges])
      roleOfCut (treeEdgeCut P Q ed r) true
  | .fullAgree => roleOfCut fullAgreeCut true
  | .oneOpp x opp s =>
      let P := if opp then (opponents x.1).2 else (opponents x.1).1
      roleOfCut (oneOppCut x P (properSubsetsZ3 s)) true
  | .twoOpp x q =>
      let (r, S, T) := twoOppQueries[q.val]'(by have := q.isLt; decide +revert)
      roleOfCut (twoOppCut x r S T) true

/-- Number of optional arms in a role assignment (`∑_x [role x ∈ {red, blue}]`). -/
def assignOptCount (role : Port18 → PortRole) : ℕ :=
  (univ.filter fun x : Port18 => role x = .red ∨ role x = .blue).card

/-- Tag index (`Fin 56981`) for assignment `id : AssignId` and layer `j : Fin 55`:
index `0` is the full set; `1 + j * 1036 + assignToFin id` is `(id, j)`. -/
def tagIdx (id : AssignId) (j : Fin siteMainLayers) : Fin siteMainTagsPerSide :=
  ⟨1 + j.val * siteMainAssigns + (assignToFin id).val, by
    have hj := j.isLt; have ha := (assignToFin id).isLt
    unfold siteMainTagsPerSide siteMainLayers siteMainAssigns at *; omega⟩

/-- Full-subset tag index (`0`). -/
def fullTagIdx : Fin siteMainTagsPerSide :=
  ⟨0, by unfold siteMainTagsPerSide; omega⟩

/-- Decode a nonzero tag index `1 ≤ t < 56981` into `(layer, assignFin)`. -/
def decodeTagIdx (t : Fin siteMainTagsPerSide) :
    Option (Fin siteMainLayers × Fin siteMainAssigns) :=
  if h : t.val = 0 then none
  else
    let k := t.val - 1
    some (⟨k / siteMainAssigns, by
      have ht := t.isLt; unfold siteMainTagsPerSide siteMainLayers siteMainAssigns at *; omega⟩,
      ⟨k % siteMainAssigns, by unfold siteMainAssigns; omega⟩)

/-- Helper decoding a bounded natural number `< 1036` into `AssignId`. -/
def finToAssignVal (v : ℕ) (hv : v < siteMainAssigns) : AssignId :=
  if h354 : v < 354 then
    if h174 : v < 174 then
      if h54 : v < 54 then
        .forbidden ⟨v / 18, by omega⟩ (decide (v % 18 ≥ 9)) ((v % 9 / 3 : ℕ)) ((v % 3 : ℕ))
      else if h114 : v < 114 then
        let u := v - 54; .triple1 ⟨u / 20, by omega⟩ ⟨u % 20, by omega⟩
      else
        let u := v - 114; .triple2 ⟨u / 20, by omega⟩ ⟨u % 20, by omega⟩
    else
      if h234 : v < 234 then
        let u := v - 174; .triple3 ⟨u / 20, by omega⟩ ⟨u % 20, by omega⟩
      else if h294 : v < 294 then
        let u := v - 234; .tripleSepOmit ⟨u / 20, by omega⟩ ⟨u % 20, by omega⟩
      else
        let u := v - 294; .tripleSepOff ⟨u / 20, by omega⟩ ⟨u % 20, by omega⟩
  else
    if h441 : v < 441 then
      if h360 : v < 360 then
        if h357 : v < 357 then .display ⟨v - 354, by omega⟩
        else .twoDisplay ⟨v - 357, by omega⟩
      else if h396 : v < 396 then
        let u := v - 360
        .isolated ⟨u / 12, by omega⟩ (decide (u % 12 ≥ 6)) (decide (u % 6 ≥ 3)) ((u % 3 : ℕ))
      else
        let u := v - 396; .treeEdge ⟨u / 15, by omega⟩ ⟨u % 15 / 3, by omega⟩ ((u % 3 : ℕ))
    else
      if heq : v = 441 then
        .fullAgree
      else if h658 : v < 658 then
        let u := v - 442
        .oneOpp (port18Equiv.symm ⟨u / 12, by omega⟩) (decide (u % 12 ≥ 6)) ⟨u % 6, by omega⟩
      else
        let u := v - 658
        .twoOpp (port18Equiv.symm ⟨u / 21, by unfold siteMainAssigns at hv; omega⟩)
          ⟨u % 21, by omega⟩

/-- Inverse of `assignToFin` (explicit balanced `O(1)` decoding of `Fin 1036 → AssignId`). -/
def finToAssign (a : Fin siteMainAssigns) : AssignId :=
  finToAssignVal a.val a.isLt

/-- Decoding an encoded cut assignment returns that assignment. -/
theorem finToAssign_assignToFin (id : AssignId) : finToAssign (assignToFin id) = id := by
  cases id with
  | forbidden pq c r₁ r₂ =>
    have hpq := pq.isLt; have hr1 := r₁.val_lt; have hr2 := r₂.val_lt
    set v := pq.val * 18 + (if c then 9 else 0) + r₁.val * 3 + r₂.val
    have hv : v < 54 := by cases c <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_left (by omega : v < 174), dite_eq_left hv]
    have h1 : (⟨v / 18, by omega⟩ : Fin 3) = pq :=
      Fin.ext (by cases c <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have h2 : decide (v % 18 ≥ 9) = c := by
      cases c <;> simp only [v, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega
    have h3 : ((v % 9 / 3 : ℕ) : ZMod 3) = r₁ := by
      have : v % 9 / 3 = r₁.val := by
        cases c <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [this, ZMod.natCast_zmod_val]
    have h4 : ((v % 3 : ℕ) : ZMod 3) = r₂ := by
      have : v % 3 = r₂.val := by
        cases c <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [this, ZMod.natCast_zmod_val]
    rw [h1, h2, h3, h4]
  | triple1 g t =>
    have hg := g.isLt; have ht := t.isLt
    set v := 54 + g.val * 20 + t.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_left (by omega : v < 174),
      dite_eq_right (by omega : ¬v < 54), dite_eq_left (by omega : v < 114)]
    have h1 : (⟨(v - 54) / 20, by omega⟩ : Fin 3) = g := Fin.ext (by dsimp only [v]; omega)
    have h2 : (⟨(v - 54) % 20, by omega⟩ : Fin 20) = t := Fin.ext (by dsimp only [v]; omega)
    dsimp only; rw [h1, h2]
  | triple2 g t =>
    have hg := g.isLt; have ht := t.isLt
    set v := 114 + g.val * 20 + t.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_left (by omega : v < 174),
      dite_eq_right (by omega : ¬v < 54), dite_eq_right (by omega : ¬v < 114)]
    have h1 : (⟨(v - 114) / 20, by omega⟩ : Fin 3) = g := Fin.ext (by dsimp only [v]; omega)
    have h2 : (⟨(v - 114) % 20, by omega⟩ : Fin 20) = t := Fin.ext (by dsimp only [v]; omega)
    dsimp only; rw [h1, h2]
  | triple3 g t =>
    have hg := g.isLt; have ht := t.isLt
    set v := 174 + g.val * 20 + t.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_right (by omega : ¬v < 174),
      dite_eq_left (by omega : v < 234)]
    have h1 : (⟨(v - 174) / 20, by omega⟩ : Fin 3) = g := Fin.ext (by dsimp only [v]; omega)
    have h2 : (⟨(v - 174) % 20, by omega⟩ : Fin 20) = t := Fin.ext (by dsimp only [v]; omega)
    dsimp only; rw [h1, h2]
  | tripleSepOmit g t =>
    have hg := g.isLt; have ht := t.isLt
    set v := 234 + g.val * 20 + t.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_right (by omega : ¬v < 174),
      dite_eq_right (by omega : ¬v < 234), dite_eq_left (by omega : v < 294)]
    have h1 : (⟨(v - 234) / 20, by omega⟩ : Fin 3) = g := Fin.ext (by dsimp only [v]; omega)
    have h2 : (⟨(v - 234) % 20, by omega⟩ : Fin 20) = t := Fin.ext (by dsimp only [v]; omega)
    dsimp only; rw [h1, h2]
  | tripleSepOff g t =>
    have hg := g.isLt; have ht := t.isLt
    set v := 294 + g.val * 20 + t.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_left (by omega : v < 354), dite_eq_right (by omega : ¬v < 174),
      dite_eq_right (by omega : ¬v < 234), dite_eq_right (by omega : ¬v < 294)]
    have h1 : (⟨(v - 294) / 20, by omega⟩ : Fin 3) = g := Fin.ext (by dsimp only [v]; omega)
    have h2 : (⟨(v - 294) % 20, by omega⟩ : Fin 20) = t := Fin.ext (by dsimp only [v]; omega)
    dsimp only; rw [h1, h2]
  | display P =>
    have hP := P.isLt
    set v := 354 + P.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_left (by omega : v < 441),
      dite_eq_left (by omega : v < 360), dite_eq_left (by omega : v < 357)]
    exact congrArg AssignId.display (Fin.ext (by dsimp; omega))
  | twoDisplay pq =>
    have hpq := pq.isLt
    set v := 357 + pq.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_left (by omega : v < 441),
      dite_eq_left (by omega : v < 360), dite_eq_right (by omega : ¬v < 357)]
    exact congrArg AssignId.twoDisplay (Fin.ext (by dsimp; omega))
  | isolated pq c side r =>
    have hpq := pq.isLt; have hr := r.val_lt
    set v := 360 + pq.val * 12 + (if c then 6 else 0) + (if side then 3 else 0) + r.val
    have hv : 360 ≤ v ∧ v < 396 := by
      cases c <;> cases side <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_left (by omega : v < 441),
      dite_eq_right (by omega : ¬v < 360), dite_eq_left hv.2]
    have h1 : (⟨(v - 360) / 12, by omega⟩ : Fin 3) = pq :=
      Fin.ext (by cases c <;> cases side <;> simp only [v, Bool.false_eq_true,
        ↓reduceIte] <;> omega)
    have h2 : decide ((v - 360) % 12 ≥ 6) = c := by
      cases c <;> cases side <;> simp only [v, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega
    have h3 : decide ((v - 360) % 6 ≥ 3) = side := by
      cases c <;> cases side <;> simp only [v, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega
    have h4 : (((v - 360) % 3 : ℕ) : ZMod 3) = r := by
      have : (v - 360) % 3 = r.val := by
        cases c <;> cases side <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [this, ZMod.natCast_zmod_val]
    dsimp only; rw [h1, h2, h3, h4]
  | treeEdge pq e r =>
    have hpq := pq.isLt; have he := e.isLt; have hr := r.val_lt
    set v := 396 + pq.val * 15 + e.val * 3 + r.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_left (by omega : v < 441),
      dite_eq_right (by omega : ¬v < 360), dite_eq_right (by omega : ¬v < 396)]
    have h1 : (⟨(v - 396) / 15, by omega⟩ : Fin 3) = pq := Fin.ext (by dsimp; omega)
    have h2 : (⟨(v - 396) % 15 / 3, by omega⟩ : Fin 5) = e := Fin.ext (by dsimp; omega)
    have h3 : (((v - 396) % 3 : ℕ) : ZMod 3) = r := by
      have : (v - 396) % 3 = r.val := by omega
      rw [this, ZMod.natCast_zmod_val]
    dsimp only; rw [h1, h2, h3]
  | fullAgree =>
    unfold finToAssign finToAssignVal assignToFin
    simp
  | oneOpp x opp s =>
    have hx := (port18Equiv x).isLt; have hs := s.isLt
    set v := 442 + (port18Equiv x).val * 12 + (if opp then 6 else 0) + s.val
    have hv : 442 ≤ v ∧ v < 658 := by
      cases opp <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_right (by omega : ¬v < 441),
      dite_eq_right (by omega : v ≠ 441), dite_eq_left hv.2]
    have hx' : (⟨(v - 442) / 12, by omega⟩ : Fin 18) = port18Equiv x :=
      Fin.ext (by cases opp <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega)
    have ho' : decide ((v - 442) % 12 ≥ 6) = opp := by
      cases opp <;> simp only [v, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
        decide_eq_false_iff_not] <;> omega
    have hs' : (⟨(v - 442) % 6, by omega⟩ : Fin 6) = s :=
      Fin.ext (by cases opp <;> simp only [v, Bool.false_eq_true, ↓reduceIte] <;> omega)
    dsimp only; rw [hx', Equiv.symm_apply_apply, ho', hs']
  | twoOpp x q =>
    have hx := (port18Equiv x).isLt; have hq := q.isLt
    set v := 658 + (port18Equiv x).val * 21 + q.val
    change finToAssignVal v _ = _
    unfold finToAssignVal
    rw [dite_eq_right (by omega : ¬v < 354), dite_eq_right (by omega : ¬v < 441),
      dite_eq_right (by omega : v ≠ 441), dite_eq_right (by omega : ¬v < 658)]
    have hx' : (⟨(v - 658) / 21, by omega⟩ : Fin 18) = port18Equiv x := Fin.ext (by dsimp; omega)
    have hq' : (⟨(v - 658) % 21, by omega⟩ : Fin 21) = q := Fin.ext (by dsimp; omega)
    dsimp only; rw [hx', Equiv.symm_apply_apply, hq']

end Percolation.SiteMain
