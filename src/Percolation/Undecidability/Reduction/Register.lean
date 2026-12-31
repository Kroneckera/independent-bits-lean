/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.ConnectionForms
public import Percolation.Undecidability.Reduction.Witness

/-!
# Registers with explicit constants

A *register* is a group of terminals on which a law can store a positive integer `k`: finitely many
approximate equations between the probabilities of connection events of the group, a parameter `s`
and a small scale `T` hold for `s = 1 / k`, and they force `1 / s` to be close to an integer.

* `RegisterRow`: such an equation as syntax, a list of terms `((c, i, j), l)`. A term stands for
  `c s ^ i T ^ j` times the probability of the connection event `l`; the terminals of the register
  have the numbers `0, …, R - 1`. `RegisterRow.value` is the value of a row.
* `RegisterData`: the number `R` of terminals, the rows, each with an order `m`, and the explicit
  constants of a register. All of them are data, so they can be used by an algorithm.
* `RegisterData.IsFor r V outer`: the data `r` describe a register for the class of laws `V`. If in
  a law of the closure of the class all rows of a group of `R` terminals are at most `T ^ m`, then
  `1 / s` is within `C T s ^ (-p)` of an integer (`sound`). For every `k` some laws of the class
  have rows of size `O(T ^ (m + 1))` at `s = 1 / k` (`witness`). Some classes need as a further
  condition that the group is hardly ever joined to one of the terminals with a number less than
  `outer n` (`leak`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Rows -/

/-- A row of a register: a list of terms `((c, i, j), l)`, each standing for `c s ^ i T ^ j` times
the probability of the connection event `l`. -/
abbrev RegisterRow : Type :=
  List ((ℤ × ℕ × ℕ) × List (ℕ × ℕ))

/-- The value of a row at the parameter `s`, the scale `T` and the probabilities `P` of the
connection events. -/
noncomputable def RegisterRow.value (r : RegisterRow) (s T : ℝ) (P : List (ℕ × ℕ) → ℝ) : ℝ :=
  (r.map fun m => (m.1.1 : ℝ) * s ^ m.1.2.1 * T ^ m.1.2.2 * P m.2).sum

/-- The sum of the absolute values of the coefficients of a row. -/
def RegisterRow.coeffSum (r : RegisterRow) : ℕ :=
  (r.map fun m => m.1.1.natAbs).sum

/-- The pairs of a connection event, with all numbers of terminals shifted by `o`. -/
def shiftPairs (o : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  l.map fun e => (o + e.1, o + e.2)

/-- A shift by zero. -/
@[simp]
theorem shiftPairs_zero (l : List (ℕ × ℕ)) : shiftPairs 0 l = l := by
  simp [shiftPairs]

/-- Shifting is primitive recursive. -/
@[fun_prop]
theorem primrec_shiftPairs {α : Type*} [Primcodable α] {o : α → ℕ} {l : α → List (ℕ × ℕ)}
    (ho : Primrec o) (hl : Primrec l) : Primrec fun a => shiftPairs (o a) (l a) := by
  unfold shiftPairs
  primrec

/-- The connection event of the shifted pairs is an event of the trace on the shifted terminals. -/
theorem connReading_shiftPairs {n R o : ℕ} (h : o + R ≤ n) {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, e.1 < R ∧ e.2 < R) (μ : Setoid (Fin n) → ℝ) : connReading μ (shiftPairs o l) =
      connReading (lawComap (fun a : Fin R => (⟨o + a, by omega⟩ : Fin n)) μ) l := by
  rw [connReading_def, connReading_def, lawProb_lawComap]
  congr 1
  ext π
  simp only [mem_connEvent, shiftPairs, List.forall_mem_map, Set.mem_ofPred_eq]
  refine forall₂_congr fun e he => ?_
  have h₁ := (hl e he).1
  have h₂ := (hl e he).2
  exact ⟨fun h' _ _ => h' (by omega) (by omega), fun h' _ _ => h' h₁ h₂⟩

/-! ### Leaks -/

/-- The pairs of a terminal of the group `o, …, o + R - 1` and a terminal with a number less than
`n₀` outside of the group. -/
def leakPairs (n₀ o R : ℕ) : List (ℕ × ℕ) :=
  (List.range R).flatMap fun a =>
    ((List.range n₀).filter fun k => k < o ∨ o + R ≤ k).map fun k => (o + a, k)

/-- Membership in `leakPairs`. -/
theorem mem_leakPairs {n₀ o R : ℕ} {e : ℕ × ℕ} : e ∈ leakPairs n₀ o R ↔
    (o ≤ e.1 ∧ e.1 < o + R) ∧ e.2 < n₀ ∧ (e.2 < o ∨ o + R ≤ e.2) := by
  simp only [leakPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, k, ⟨hk, hk'⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, hk, hk'⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨e.1 - o, by omega, e.2, ⟨h₃, h₄⟩, Prod.ext (by dsimp only; omega) rfl⟩

/-- `leakPairs` is primitive recursive. -/
@[fun_prop]
theorem primrec_leakPairs {α : Type*} [Primcodable α] {n₀ o R : α → ℕ} (hn₀ : Primrec n₀)
    (ho : Primrec o) (hR : Primrec R) : Primrec fun x => leakPairs (n₀ x) (o x) (R x) := by
  have h₁ : PrimrecRel fun (k : ℕ) (y : ℕ × ℕ) => k < y.1 ∨ y.1 + y.2 ≤ k :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).or
      (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) Primrec.fst)
  have h₂ : Primrec fun x => (List.range (n₀ x)).filter fun k => k < o x ∨ o x + R x ≤ k :=
    h₁.listFilter.comp (by primrec) (ho.pair hR)
  have h₃ : Primrec fun y : α × ℕ => (List.range (n₀ y.1)).filter fun k =>
      k < o y.1 ∨ o y.1 + R y.1 ≤ k := h₂.comp Primrec.fst
  exact Primrec.fun_listFlatMap (by primrec) (Primrec.fun_listMap h₃ (by primrec))

/-- The sum of the probabilities that a terminal of the group `o, …, o + R - 1` is joined to a
terminal with a number less than `n₀` outside of the group. -/
noncomputable def leak {n : ℕ} (n₀ o R : ℕ) (μ : Setoid (Fin n) → ℝ) : ℝ :=
  ((leakPairs n₀ o R).map fun e => connReading μ [e]).sum

/-- The leak bounds the probability that the group is joined to another terminal. -/
theorem lawProb_le_leak {n o R : ℕ} {μ : Setoid (Fin n) → ℝ} (hμ : ∀ π, 0 ≤ μ π) :
    lawProb μ {π | ∃ j k : Fin n, π j k ∧ (o ≤ (j : ℕ) ∧ (j : ℕ) < o + R) ∧
      ((k : ℕ) < o ∨ o + R ≤ (k : ℕ))} ≤ leak n o R μ := by
  classical
  -- a union bound over the list of the pairs
  have key : ∀ l : List (ℕ × ℕ), lawProb μ {π | ∃ e ∈ l, π ∈ connEvent n [e]} ≤
      (l.map fun e => connReading μ [e]).sum := by
    intro l
    induction l with
    | nil => simp [lawProb_def]
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons]
      refine le_trans ?_ (add_le_add_right ih _)
      rw [connReading_def, lawProb_def, lawProb_def, lawProb_def, ← sum_add_distrib]
      refine sum_le_sum fun π _ => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, List.exists_mem_cons_iff]
      have := hμ π
      by_cases h₁ : π ∈ connEvent n [e] <;>
        by_cases h₂ : ∃ e ∈ l, π ∈ connEvent n [e] <;>
          simp only [h₁, h₂, true_or, false_or, ite_true, ite_false] <;> linarith
  refine le_trans (lawProb_mono hμ ?_) (key _)
  rintro π ⟨j, k, hjk, hj, hk⟩
  refine ⟨((j : ℕ), (k : ℕ)), mem_leakPairs.2 ⟨hj, k.isLt, hk⟩, ?_⟩
  simpa [mem_connEvent] using hjk

/-! ### Registers -/

/-- The data of a register: numbers and rows that an algorithm can use. -/
structure RegisterData where
  /-- The number of terminals. -/
  size : ℕ
  /-- The rows, each with its order. -/
  rows : List (RegisterRow × ℕ)
  /-- A bound for the orders. -/
  order : ℕ
  /-- A bound for the degrees in `s`. -/
  degree : ℕ
  /-- The exponent of `1 / s` in the error. -/
  loss : ℕ
  /-- The factor of the error. -/
  const : ℕ
  /-- The scales `T` with `threshold * T ≤ 1` are small enough. -/
  threshold : ℕ

/-- **A register for a class of laws** `V`, with explicit constants. -/
structure RegisterData.IsFor (r : RegisterData) (V : (n : ℕ) → Set (Setoid (Fin n) → ℝ))
    (outer : ℕ → ℕ) : Prop where
  /-- The rows use the terminals `0, …, size - 1`. -/
  labels : ∀ q ∈ r.rows, ∀ m ∈ q.1, ∀ e ∈ m.2, e.1 < r.size ∧ e.2 < r.size
  /-- The degrees in `s`. -/
  degree_le : ∀ q ∈ r.rows, ∀ m ∈ q.1, m.1.2.1 ≤ r.degree
  /-- The degrees in `T` are at most the order of the row. -/
  scale_le : ∀ q ∈ r.rows, ∀ m ∈ q.1, m.1.2.2 ≤ q.2
  /-- The orders. -/
  order_le : ∀ q ∈ r.rows, q.2 ≤ r.order
  /-- The order is positive. -/
  order_pos : 0 < r.order
  /-- The factor of the error is positive. -/
  const_pos : 0 < r.const
  /-- Only terminals are tested for leaks. -/
  outer_le : ∀ n, outer n ≤ n
  /-- The laws of the class are limits of laws of increasing functions of independent bits. -/
  subset : ∀ n, V n ⊆ closure (finiteImageLaws (Setoid (Fin n)))
  /-- **Soundness**: small rows force `1 / s` to be close to an integer. -/
  sound : ∀ {n : ℕ} {μ : Setoid (Fin n) → ℝ}, μ ∈ closure (V n) → ∀ o, o + r.size ≤ n →
    ∀ {s T : ℝ}, 0 < T → r.threshold * T ≤ 1 → 0 < s → s ≤ 1 →
      leak (outer n) o r.size μ ≤ T ^ r.order →
      (∀ q ∈ r.rows, |q.1.value s T fun l => connReading μ (shiftPairs o l)| ≤ T ^ q.2) →
        ∃ k : ℕ, |s⁻¹ - k| ≤ r.const * T * s⁻¹ ^ r.loss
  /-- **Witnesses**: every positive integer can be stored. -/
  witness : ∀ k : ℕ, 0 < k → ∃ K T₁ : ℝ, 0 < T₁ ∧ ∀ T : ℝ, 0 < T → T < T₁ →
    ∃ ρ ∈ V r.size, ∀ q ∈ r.rows, |q.1.value (k : ℝ)⁻¹ T (connReading ρ)| ≤ K * T ^ (q.2 + 1)
  /-- Registers and leaves can be put together independently. -/
  joint : ∀ {n b : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (ι : (Fin b × Fin r.size) ⊕ Option Λ ↪ Fin n) {q : Λ → ℝ}, (∀ l, q l ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {ρ : Fin b → Setoid (Fin r.size) → ℝ}, (∀ i, ρ i ∈ V r.size) → witnessLaw ι q ρ ∈ V n

end Percolation
