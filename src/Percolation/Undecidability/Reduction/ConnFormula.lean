/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Register

/-!
# Boolean combinations of connections

A finite Boolean combination of the events "`a` and `b` are joined" is given by a formula
(`ConnFormula`). The probability of the event of a formula is an integer combination of the
probabilities of connection events, by inclusion and exclusion. The algorithm `ConnFormula.expand`
finds this combination, as a list of monomials `(c, l)`, each standing for `c` times the probability
that all pairs of the list `l` are joined (`lawProb_event`).

So conditions on a law that are written with formulas become rows of a register (`FormulaRow`,
`FormulaRow.toRow`), with the same values (`FormulaRow.value_toRow`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {α : Type*}

/-! ### Formulas -/

/-- A Boolean combination of the events "`a` and `b` are joined". -/
inductive ConnFormula (α : Type*)
  /-- `a` and `b` are joined. -/
  | conn (a b : α)
  /-- The sure event. -/
  | top
  /-- Both formulas hold. -/
  | and (φ ψ : ConnFormula α)
  /-- The formula does not hold. -/
  | not (φ : ConnFormula α)

namespace ConnFormula

/-- The formula holds for a partition. -/
def Holds (σ : Setoid α) : ConnFormula α → Prop
  | conn a b => σ a b
  | top => True
  | and φ ψ => φ.Holds σ ∧ ψ.Holds σ
  | not φ => ¬φ.Holds σ

/-- The event of a formula. -/
def event (φ : ConnFormula α) : Set (Setoid α) :=
  {σ | φ.Holds σ}

/-- One of two formulas holds. -/
def or (φ ψ : ConnFormula α) : ConnFormula α :=
  not (and (not φ) (not ψ))

/-- All formulas of a list hold. -/
def all (l : List (ConnFormula α)) : ConnFormula α :=
  l.foldr and top

/-- Some formula of a list holds. -/
def any (l : List (ConnFormula α)) : ConnFormula α :=
  not (all (l.map not))

variable {φ ψ : ConnFormula α} {σ : Setoid α}

/-- Membership in the event of a formula. -/
theorem mem_event : σ ∈ φ.event ↔ φ.Holds σ :=
  Iff.rfl

/-- The formula of a connection. -/
@[simp]
theorem holds_conn {a b : α} : (conn a b).Holds σ ↔ σ a b :=
  Iff.rfl

/-- The sure formula holds. -/
@[simp]
theorem holds_top : (top : ConnFormula α).Holds σ :=
  trivial

/-- A conjunction. -/
@[simp]
theorem holds_and : (and φ ψ).Holds σ ↔ φ.Holds σ ∧ ψ.Holds σ :=
  Iff.rfl

/-- A negation. -/
@[simp]
theorem holds_not : (not φ).Holds σ ↔ ¬φ.Holds σ :=
  Iff.rfl

/-- A disjunction. -/
@[simp]
theorem holds_or : (or φ ψ).Holds σ ↔ φ.Holds σ ∨ ψ.Holds σ := by
  simp only [or, holds_not, holds_and]
  tauto

/-- A conjunction over a list. -/
@[simp]
theorem holds_all {l : List (ConnFormula α)} : (all l).Holds σ ↔ ∀ φ ∈ l, φ.Holds σ := by
  induction l with
  | nil => simp [all]
  | cons φ l ih => rw [List.forall_mem_cons, ← ih]; rfl

/-- A disjunction over a list. -/
@[simp]
theorem holds_any {l : List (ConnFormula α)} : (any l).Holds σ ↔ ∃ φ ∈ l, φ.Holds σ := by
  simp [any]

/-! ### Expansion -/

/-- **Inclusion and exclusion**: the event of a formula as an integer combination of connection
events. A monomial `(c, l)` stands for `c` times the event that all pairs of `l` are joined. -/
def expand : ConnFormula α → PolyList (α × α)
  | conn a b => .var (a, b)
  | top => .const 1
  | and φ ψ => φ.expand.mul ψ.expand
  | not φ => .const 1 ++ φ.expand.smul (-1)

open scoped Classical in
/-- The value of the expansion at the indicators of the pairs is the indicator of the formula. -/
private theorem eval_expand (φ : ConnFormula α) (σ : Setoid α) :
    φ.expand.eval (fun e => if σ e.1 e.2 then (1 : ℝ) else 0) = if φ.Holds σ then 1 else 0 := by
  induction φ with
  | conn a b => simp [expand]
  | top => simp [expand]
  | and φ ψ hφ hψ =>
    rw [expand, PolyList.eval_mul, hφ, hψ]
    by_cases h₁ : φ.Holds σ <;> by_cases h₂ : ψ.Holds σ <;> simp [h₁, h₂]
  | not φ hφ =>
    rw [expand, PolyList.eval_append, PolyList.eval_smul, hφ]
    by_cases h₁ : φ.Holds σ <;> simp [h₁]

/-- **The probability of the event of a formula** is the combination of the probabilities of the
connection events in its expansion. -/
theorem lawProb_event [Finite α] (φ : ConnFormula α) (μ : Setoid α → ℝ) : lawProb μ φ.event =
    (φ.expand.map fun t => (t.1 : ℝ) * lawProb μ {σ | ∀ e ∈ t.2, σ e.1 e.2}).sum := by
  classical
  have hprod (l : List (α × α)) (σ : Setoid α) :
      (l.map fun e => if σ e.1 e.2 then (1 : ℝ) else 0).prod =
        if ∀ e ∈ l, σ e.1 e.2 then 1 else 0 := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      simp only [List.forall_mem_cons]
      by_cases h₁ : σ e.1 e.2 <;> simp [h₁]
  have h₁ (E : Set (Setoid α)) : lawProb μ E = ∑ σ, μ σ * if σ ∈ E then 1 else 0 := by
    rw [lawProb_def]
    exact sum_congr rfl fun σ _ => by simp [Set.indicator_apply]
  have h₂ (Q : PolyList (α × α)) :
      (Q.map fun t => (t.1 : ℝ) * lawProb μ {σ | ∀ e ∈ t.2, σ e.1 e.2}).sum =
        ∑ σ, μ σ * Q.eval fun e => if σ e.1 e.2 then 1 else 0 := by
    induction Q with
    | nil => simp
    | cons t Q ih =>
      rw [List.map_cons, List.sum_cons, ih, h₁]
      simp only [PolyList.eval_cons, mul_add, sum_add_distrib, hprod, mul_sum, Set.mem_ofPred_eq]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
  rw [h₁, h₂]
  exact sum_congr rfl fun σ _ => by rw [eval_expand]; rfl

end ConnFormula

/-! ### Rows of formulas -/

/-- A row of formulas: a list of terms `((c, i, k), φ)`, each standing for `c s ^ i t ^ k` times the
probability of the event of `φ`. -/
abbrev FormulaRow (α : Type*) : Type _ :=
  List ((ℤ × ℕ × ℕ) × ConnFormula α)

namespace FormulaRow

/-- The row of a register for a row of formulas, where `num` numbers the terminals of the register
and `t = T ^ w`. -/
def toRow (num : α → ℕ) (w : ℕ) (r : FormulaRow α) : RegisterRow :=
  r.flatMap fun m => m.2.expand.map fun t =>
    ((m.1.1 * t.1, m.1.2.1, w * m.1.2.2), t.2.map (Prod.map num num))

/-- The value of a row of formulas at the parameters `s`, `t` and the law `μ`. -/
noncomputable def eval [Finite α] (r : FormulaRow α) (s t : ℝ) (μ : Setoid α → ℝ) : ℝ :=
  (r.map fun m => (m.1.1 : ℝ) * s ^ m.1.2.1 * t ^ m.1.2.2 * lawProb μ m.2.event).sum

variable {num : α → ℕ} {R w : ℕ}

/-- **The value of the row** in a law of numbered terminals is the value of the row of formulas at
the trace on the register. -/
theorem value_toRow [Finite α] {n o : ℕ} (hnum : ∀ a, num a < R) (ho : o + R ≤ n)
    (r : FormulaRow α) (s T : ℝ) (μ : Setoid (Fin n) → ℝ) :
    (r.toRow num w).value s T (fun l => connReading μ (shiftPairs o l)) =
      r.eval s (T ^ w) (lawComap (fun a => (⟨o + num a, by have := hnum a; omega⟩ : Fin n)) μ) := by
  rw [toRow, RegisterRow.value, eval, List.map_flatMap, List.flatMap_def, List.sum_flatten,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [ConnFormula.lawProb_event, ← List.sum_map_mul_left, Function.comp_apply, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  have h : connReading μ (shiftPairs o (t.2.map (Prod.map num num))) = lawProb (lawComap
      (fun a => (⟨o + num a, by have := hnum a; omega⟩ : Fin n)) μ)
        {σ | ∀ e ∈ t.2, σ e.1 e.2} := by
    rw [connReading_def, lawProb_lawComap]
    congr 1
    ext π
    simp only [mem_connEvent, shiftPairs, List.map_map, List.forall_mem_map, Set.mem_ofPred_eq]
    refine forall₂_congr fun e _ => ?_
    have h₁ := hnum e.1
    have h₂ := hnum e.2
    exact ⟨fun h' => h' (by simp only [Function.comp_apply, Prod.map_fst]; omega)
      (by simp only [Function.comp_apply, Prod.map_snd]; omega), fun h' _ _ => h'⟩
  rw [Function.comp_apply, h, pow_mul]
  push_cast
  ring

/-- The pairs in the row of a register are numbers of terminals. -/
theorem lt_of_mem_toRow (hnum : ∀ a, num a < R) {r : FormulaRow α} :
    ∀ m ∈ r.toRow num w, ∀ e ∈ m.2, e.1 < R ∧ e.2 < R := by
  intro m hm e he
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
  exact ⟨hnum _, hnum _⟩

/-- The degrees in the row of a register. -/
theorem degree_of_mem_toRow {r : FormulaRow α} {d k : ℕ} (hr : ∀ m ∈ r, m.1.2.1 ≤ d ∧ m.1.2.2 ≤ k) :
    ∀ m ∈ r.toRow num w, m.1.2.1 ≤ d ∧ m.1.2.2 ≤ w * k := by
  intro m hm
  obtain ⟨m, hm', hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm
  exact ⟨(hr m hm').1, Nat.mul_le_mul_left w (hr m hm').2⟩

end FormulaRow

end Percolation
