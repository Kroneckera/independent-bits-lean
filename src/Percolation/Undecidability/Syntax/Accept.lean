/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Basic
public import Percolation.Undecidability.Syntax.RatForm.Complexity

/-!
# Tests: finitely many residuals, combined into one polynomial

Outline: `GUIDE.md` §10.15.

A *test* is a finite list `L` of rational expressions, its residuals. The point `μ` is accepted,
`Accepts L μ`, if all residuals are defined at `μ` (every divisor in them is nonzero) and the sum
of their squares is less than `1`. In particular each residual has absolute value less than `1`.
`AcceptsWithin c L μ` is the same with a bound `c` for the sum of the squares; the bounds of two
lists add up (`AcceptsWithin.append`), and residuals that vanish along a sequence of points
(`RatForm.Vanishes`: eventually defined, with the limit `0`) are eventually within every `c > 0`
(`eventually_acceptsWithin`).

The condition `a ≠ 0` is the residual `RatForm.neZero a = 0 / a`, of value `0`.

* `testPoly L` is the integer polynomial `∑ᵢ Nᵢ² ∏_{j ≠ i} Mⱼ² - ∏ⱼ Mⱼ²` for the residuals
  `Nᵢ / Mᵢ`, read off from the formal sum of the squares.
* `eval_testPoly_neg_iff`: it is negative at `μ` exactly if `μ` is accepted. If some divisor
  vanishes, it is nonnegative (`eval_testPoly_nonneg`).
* `degree_testPoly_le`, `usesOnly_testPoly`, `primrec_testPoly`: its degree, its variables and its
  computability.
-/

@[expose] public section

open Filter
open scoped Topology
open PosetLaws

namespace Percolation

variable {V : Type*}

/-! ### Acceptance -/

/-- The residuals of `L` are defined at `μ` and the sum of their squares is less than `c`. -/
def AcceptsWithin (c : ℝ) (L : List (RatForm V)) (μ : V → ℝ) : Prop :=
  (∀ r ∈ L, r.Defined μ) ∧ (L.map fun r => r.eval μ ^ 2).sum < c

/-- The point `μ` is accepted by the test `L`: the residuals of `L` are defined at `μ` and the sum
of their squares is less than `1`. -/
def Accepts (L : List (RatForm V)) (μ : V → ℝ) : Prop :=
  AcceptsWithin 1 L μ

/-- The residual `r` vanishes along the points `ν i` for the filter `l`: it is eventually defined,
and its value tends to `0`. -/
def RatForm.Vanishes {ι : Type*} (l : Filter ι) (ν : ι → V → ℝ) (r : RatForm V) : Prop :=
  (∀ᶠ i in l, r.Defined (ν i)) ∧ Tendsto (fun i => r.eval (ν i)) l (𝓝 0)

/-- The residual `0 / a`: it has the value `0`, and it is defined if `a` is defined and nonzero. -/
def RatForm.neZero (a : RatForm V) : RatForm V :=
  0 / a

section Accepts

variable {c c' : ℝ} {L L' : List (RatForm V)} {μ : V → ℝ} {r : RatForm V}

/-- Unfolding of `AcceptsWithin`. -/
theorem acceptsWithin_iff :
    AcceptsWithin c L μ ↔ (∀ r ∈ L, r.Defined μ) ∧ (L.map fun r => r.eval μ ^ 2).sum < c :=
  Iff.rfl

/-- Unfolding of `Accepts`. -/
theorem accepts_iff :
    Accepts L μ ↔ (∀ r ∈ L, r.Defined μ) ∧ (L.map fun r => r.eval μ ^ 2).sum < 1 :=
  Iff.rfl

/-- The value of the residual `0 / a`. -/
@[simp]
theorem RatForm.eval_neZero : r.neZero.eval μ = 0 := by
  simp [neZero]

/-- The condition for the residual `0 / a` to be defined. -/
@[simp]
theorem RatForm.defined_neZero : r.neZero.Defined μ ↔ r.Defined μ ∧ r.eval μ ≠ 0 := by
  simp [neZero]

private theorem sum_sq_nonneg (L : List (RatForm V)) (μ : V → ℝ) :
    0 ≤ (L.map fun r => r.eval μ ^ 2).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    exact sq_nonneg _

/-- The residuals of an accepted point are defined. -/
theorem AcceptsWithin.defined (h : AcceptsWithin c L μ) (hr : r ∈ L) : r.Defined μ :=
  h.1 r hr

/-- The square of each residual of a point accepted within `c` is less than `c`. -/
theorem AcceptsWithin.sq_eval_lt (h : AcceptsWithin c L μ) (hr : r ∈ L) : r.eval μ ^ 2 < c :=
  (List.single_le_sum (fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 hx
    exact sq_nonneg _) _ (List.mem_map_of_mem hr)).trans_lt h.2

/-- The residuals of an accepted point are defined. -/
theorem Accepts.defined (h : Accepts L μ) (hr : r ∈ L) : r.Defined μ :=
  AcceptsWithin.defined h hr

/-- **Each residual of an accepted point has absolute value less than `1`.** -/
theorem Accepts.abs_eval_lt_one (h : Accepts L μ) (hr : r ∈ L) : |r.eval μ| < 1 :=
  (sq_lt_one_iff_abs_lt_one _).1 (AcceptsWithin.sq_eval_lt h hr)

/-- Acceptance within a larger bound. -/
theorem AcceptsWithin.mono (h : AcceptsWithin c L μ) (hc : c ≤ c') : AcceptsWithin c' L μ :=
  ⟨h.1, h.2.trans_le hc⟩

/-- A point accepted within `c ≤ 1` is accepted. -/
theorem AcceptsWithin.accepts (h : AcceptsWithin c L μ) (hc : c ≤ 1) : Accepts L μ :=
  h.mono hc

/-- The bounds of two lists of residuals add up. -/
theorem AcceptsWithin.append (h : AcceptsWithin c L μ) (h' : AcceptsWithin c' L' μ) :
    AcceptsWithin (c + c') (L ++ L') μ := by
  refine ⟨fun r hr => (List.mem_append.1 hr).elim (h.1 r) (h'.1 r), ?_⟩
  rw [List.map_append, List.sum_append]
  exact add_lt_add h.2 h'.2

/-- The first part of an accepted list is accepted. -/
theorem AcceptsWithin.left (h : AcceptsWithin c (L ++ L') μ) : AcceptsWithin c L μ := by
  refine ⟨fun r hr => h.1 r (List.mem_append_left _ hr), lt_of_le_of_lt ?_ h.2⟩
  rw [List.map_append, List.sum_append]
  exact le_add_of_nonneg_right (sum_sq_nonneg L' μ)

/-- The second part of an accepted list is accepted. -/
theorem AcceptsWithin.right (h : AcceptsWithin c (L ++ L') μ) : AcceptsWithin c L' μ := by
  refine ⟨fun r hr => h.1 r (List.mem_append_right _ hr), lt_of_le_of_lt ?_ h.2⟩
  rw [List.map_append, List.sum_append]
  exact le_add_of_nonneg_left (sum_sq_nonneg L μ)

/-- `n` defined residuals of absolute value at most `ε` are accepted within `c` if `n ε² < c`. -/
theorem acceptsWithin_of_abs_le {ε : ℝ} (hd : ∀ r ∈ L, r.Defined μ)
    (h : ∀ r ∈ L, |r.eval μ| ≤ ε) (hc : L.length * ε ^ 2 < c) : AcceptsWithin c L μ := by
  refine ⟨hd, lt_of_le_of_lt ?_ hc⟩
  refine (List.sum_le_length_nsmul _ (ε ^ 2) fun x hx => ?_).trans_eq (by simp)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact sq_le_sq' (abs_le.1 (h r hr)).1 (abs_le.1 (h r hr)).2

/-- The residual of the condition `a ≠ 0` vanishes if `a` is eventually defined and nonzero. -/
theorem RatForm.vanishes_neZero {ι : Type*} {l : Filter ι} {ν : ι → V → ℝ}
    (h : ∀ᶠ i in l, r.Defined (ν i) ∧ r.eval (ν i) ≠ 0) : r.neZero.Vanishes l ν :=
  ⟨h.mono fun _ hi => defined_neZero.2 hi, by
    simpa only [eval_neZero] using tendsto_const_nhds⟩

/-- **Residuals that vanish are eventually accepted**, within every positive bound. -/
theorem eventually_acceptsWithin {ι : Type*} {l : Filter ι} {ν : ι → V → ℝ} (hc : 0 < c)
    (h : ∀ r ∈ L, r.Vanishes l ν) : ∀ᶠ i in l, AcceptsWithin c L (ν i) := by
  have hsum : Tendsto (fun i => (L.map fun r => r.eval (ν i) ^ 2).sum) l (𝓝 0) := by
    simpa using tendsto_list_sum L (f := fun r i => r.eval (ν i) ^ 2) (a := fun _ => (0 : ℝ))
      fun r hr => by simpa using (h r hr).2.pow 2
  have hd' : ∀ᶠ i in l, ∀ r ∈ L, r.Defined (ν i) := by
    simpa using (L.finite_toSet.eventually_all (l := l) (p := fun r i => r.Defined (ν i))).2
      fun r hr => (h r hr).1
  exact hd'.and (hsum.eventually_lt_const hc)

end Accepts

/-! ### The polynomial of a test -/

section TestPoly

/-- The formal sum of the squares of the residuals of a test. -/
def sumSquares (L : List (RatForm V)) : RatForm V :=
  (L.map fun r => r * r).sum

/-- The polynomial `∑ᵢ Nᵢ² ∏_{j ≠ i} Mⱼ² - ∏ⱼ Mⱼ²` of a test with the residuals `Nᵢ / Mᵢ`. -/
def testPoly (L : List (RatForm V)) : PolyList V :=
  (sumSquares L).num ++ (sumSquares L).den.smul (-1)

variable {L : List (RatForm V)} {μ : V → ℝ}

/-- The denominator of the sum of the squares is `∏ⱼ Mⱼ²`. -/
theorem eval_den_sumSquares (L : List (RatForm V)) (μ : V → ℝ) :
    (sumSquares L).den.eval μ = (L.map fun r => r.den.eval μ ^ 2).prod := by
  induction L with
  | nil => simp [sumSquares, RatForm.zero_def, RatForm.const]
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    simp [sumSquares, RatForm.add_def, RatForm.mul_def, sq]

private theorem eval_den_sumSquares_nonneg (L : List (RatForm V)) (μ : V → ℝ) :
    0 ≤ (sumSquares L).den.eval μ := by
  rw [eval_den_sumSquares]
  exact List.prod_nonneg fun x hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hx
    exact sq_nonneg _

private theorem eval_num_sumSquares_nonneg (L : List (RatForm V)) (μ : V → ℝ) :
    0 ≤ (sumSquares L).num.eval μ := by
  induction L with
  | nil => simp [sumSquares, RatForm.zero_def, RatForm.const]
  | cons r L ih =>
    have h : (sumSquares (r :: L)).num.eval μ = r.num.eval μ ^ 2 * (sumSquares L).den.eval μ +
        (sumSquares L).num.eval μ * r.den.eval μ ^ 2 := by
      simp [sumSquares, RatForm.add_def, RatForm.mul_def, sq]
    rw [h]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (eval_den_sumSquares_nonneg L μ))
      (mul_nonneg ih (sq_nonneg _))

/-- The formal sum of the squares is defined if all residuals are defined. -/
theorem defined_sumSquares : (sumSquares L).Defined μ ↔ ∀ r ∈ L, r.Defined μ := by
  simp [sumSquares]

/-- The value of the formal sum of the squares. -/
theorem eval_sumSquares (h : ∀ r ∈ L, r.Defined μ) :
    (sumSquares L).eval μ = (L.map fun r => r.eval μ ^ 2).sum := by
  rw [sumSquares, RatForm.eval_list_sum (by simpa using h), List.map_map]
  simp only [Function.comp_def, RatForm.eval_mul, sq]

/-- The value of the polynomial of a test is the difference of the numerator and the denominator of
the formal sum of the squares. -/
theorem eval_testPoly (L : List (RatForm V)) (μ : V → ℝ) :
    (testPoly L).eval μ = (sumSquares L).num.eval μ - (sumSquares L).den.eval μ := by
  simp [testPoly, sub_eq_add_neg]

/-- Where all residuals are defined, `testPoly L` is `∏ⱼ Mⱼ² (∑ᵢ (Nᵢ / Mᵢ)² - 1)`. -/
theorem eval_testPoly_of_defined (h : ∀ r ∈ L, r.Defined μ) :
    (testPoly L).eval μ =
      (L.map fun r => r.den.eval μ ^ 2).prod * ((L.map fun r => r.eval μ ^ 2).sum - 1) := by
  have hd : (sumSquares L).den.eval μ ≠ 0 := defined_sumSquares.2 h
  rw [eval_testPoly, ← eval_sumSquares h, ← eval_den_sumSquares, RatForm.eval_def, mul_sub,
    mul_div_cancel₀ _ hd, mul_one]

/-- If some divisor of a residual vanishes, `testPoly L` is nonnegative. -/
theorem eval_testPoly_nonneg (h : ¬∀ r ∈ L, r.Defined μ) : 0 ≤ (testPoly L).eval μ := by
  have hd : (sumSquares L).den.eval μ = 0 := not_not.1 (mt defined_sumSquares.1 h)
  rw [eval_testPoly, hd, sub_zero]
  exact eval_num_sumSquares_nonneg L μ

/-- **The polynomial of a test is negative exactly at the accepted points.** -/
theorem eval_testPoly_neg_iff : (testPoly L).eval μ < 0 ↔ Accepts L μ := by
  by_cases h : ∀ r ∈ L, r.Defined μ
  · have hd : 0 < (L.map fun r => r.den.eval μ ^ 2).prod := by
      refine lt_of_le_of_ne ?_ ?_ <;> rw [← eval_den_sumSquares]
      · exact eval_den_sumSquares_nonneg L μ
      · exact (defined_sumSquares.2 h).symm
    rw [eval_testPoly_of_defined h, ← smul_eq_mul, smul_neg_iff_of_pos_left hd, sub_neg,
      accepts_iff, and_iff_right h]
  · exact iff_of_false (eval_testPoly_nonneg h).not_gt fun h' => h h'.1

/-- The degree of the polynomial of a test is at most twice the sum of the degrees of the
residuals. -/
theorem degree_testPoly_le (L : List (RatForm V)) :
    (testPoly L).degree ≤ 2 * (L.map RatForm.degree).sum := by
  rw [testPoly, PolyList.degree_append, PolyList.degree_smul]
  refine (RatForm.degree_list_sum_le _).trans ?_
  rw [List.map_map, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun r _ => (RatForm.degree_mul_le r r).trans_eq (two_mul _).symm

/-- The variables of the polynomial of a test are variables of the residuals. -/
theorem usesOnly_testPoly {S : Set V} (h : ∀ r ∈ L, r.UsesOnly S) : (testPoly L).UsesOnly S := by
  have h' : (sumSquares L).UsesOnly S := RatForm.usesOnly_list_sum fun s hs => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact (h r hr).mul (h r hr)
  exact h'.1.append (h'.2.smul _)

variable [Primcodable V] {α : Type*} [Primcodable α]

/-- `neZero` is primitive recursive. -/
@[fun_prop]
theorem RatForm.primrec_neZero {a : α → RatForm V} (ha : Primrec a) :
    Primrec fun x => (a x).neZero := by
  unfold neZero
  primrec

/-- **The polynomial of a test is primitive recursive in the test.** -/
@[fun_prop]
theorem primrec_testPoly {L : α → List (RatForm V)} (hL : Primrec L) :
    Primrec fun x => testPoly (L x) := by
  unfold testPoly sumSquares
  primrec

end TestPoly

/-- The variables of the residual `0 / a`. -/
theorem RatForm.UsesOnly.neZero {S : Set V} {a : RatForm V} (h : a.UsesOnly S) :
    a.neZero.UsesOnly S :=
  usesOnly_zero.div h

end Percolation
