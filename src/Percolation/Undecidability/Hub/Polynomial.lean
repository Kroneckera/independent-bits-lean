/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.ExplicitRegister
public import Percolation.Undecidability.Reduction.Equations
public import Percolation.Undecidability.Syntax.Accept
public import Percolation.Undecidability.Syntax.Comp
public import Percolation.Undecidability.Syntax.Rounding

/-!
# Equations as polynomial inequalities for hub networks with four terminals for every unknown

An equation in `b` unknowns becomes a polynomial inequality for the bond networks with `n ≥ 4 b`
terminals and without an edge between two hidden vertices. The register `i` consists of the
terminals `4 i, …, 4 i + 3` and stores the unknown `i`. No other terminals are used: with
`zᵢ = P(4 i ∼ 4 i + 1)` and the probability `c` that `0, 1, 2` are joined, the test computes
`t = z₀² / c`, the parameters `sᵢ = zᵢ / t²` and the numbers `wᵢ = t² / zᵢ` (`massForm`,
`slopeForm`, `countForm`).

The residuals of the test (`hubResiduals`) are rational expressions in the probabilities of
connection events:

* `G t (1 + ∑ wᵢ) ^ (4 (g + 5))` with the explicit number `G = hubScale g (‖P‖₁ + 1) ^ 4`, which
  says that `t` is tiny against the numbers that are read;
* `2 P(w₀, …, w_{b - 1})`;
* `ρ ^ 4 / t ^ 3` for the errors `ρ` of the block probabilities, of the covariance and of the leak
  of every register, relative to the powers of `t`.

`hubPolynomial n b g P` is the polynomial `testPoly` of these residuals. It is executable and
primitive recursive (`primrec_hubPolynomial`), of degree at most `100 b g + 9652 b + 8`
(`degree_hubPolynomial_le`), and

* `solvable_of_eval_hubPolynomial_neg`: if it is negative at a law of the closure of the hub laws,
  then the equation is solvable in positive integers;
* `exists_eval_hubPolynomial_neg`: if the equation is solvable, then it is negative at a hub law.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Definition -/

/-- The variable `zᵢ`: the terminals `4 i` and `4 i + 1` are joined. -/
def massForm (i : ℕ) : RatForm (List (ℕ × ℕ)) :=
  .var (shiftPairs (4 * i) [(0, 1)])

/-- The exposure `t = z₀² / c`, where `c` is the probability that `0, 1, 2` are joined. -/
def exposureForm : RatForm (List (ℕ × ℕ)) :=
  massForm 0 ^ 2 / .var (shiftPairs 0 (starPairs [0, 1, 2]))

/-- The parameter `sᵢ = zᵢ / t²`. -/
def slopeForm (i : ℕ) : RatForm (List (ℕ × ℕ)) :=
  massForm i / exposureForm ^ 2

/-- The number `wᵢ = t² / zᵢ` that is stored in the register `i`. -/
def countForm (i : ℕ) : RatForm (List (ℕ × ℕ)) :=
  exposureForm ^ 2 / massForm i

/-- The error `P(B) / t ^ c - sᵢ ^ (c - 1)` of a set `B` of `c` terminals of the register `i`. -/
def blockError (i : ℕ) (l : List ℕ) : RatForm (List (ℕ × ℕ)) :=
  .var (shiftPairs (4 * i) (starPairs l)) / exposureForm ^ l.length -
    slopeForm i ^ (l.length - 1)

/-- The error `Cov / t ^ 5 - 8 sᵢ ^ 3 (1 - sᵢ)` of the covariance of the register `i`. -/
def covError (i : ℕ) : RatForm (List (ℕ × ℕ)) :=
  (.var (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
      massForm i * .var (shiftPairs (4 * i) [(2, 3)])) / exposureForm ^ 5 -
    .const 8 * slopeForm i ^ 3 * (1 - slopeForm i)

/-- The leak of the register `i`, divided by `t ^ 5`. -/
def leakError (n i : ℕ) : RatForm (List (ℕ × ℕ)) :=
  ⟨(leakPairs n (4 * i) 4).flatMap fun e => PolyList.var [e], .const 1⟩ / exposureForm ^ 5

/-- The residual `ρ ^ 4 / t ^ 3` of an error `ρ`. -/
def errorResidual (ρ : RatForm (List (ℕ × ℕ))) : RatForm (List (ℕ × ℕ)) :=
  ρ ^ 4 / exposureForm ^ 3

/-- The number `h` of the scale test. -/
def hubScale (g N : ℕ) : ℕ :=
  20 * g * 2 ^ g * N * registerConst + 4

/-- The residual `G t (1 + ∑ wᵢ) ^ (4 (g + 5))`. -/
def hubScaleResidual (b g N : ℕ) : RatForm (List (ℕ × ℕ)) :=
  .const ((hubScale g N ^ 4 : ℕ) : ℚ) * exposureForm *
    (1 + ((List.range b).map countForm).sum) ^ (4 * (g + 5))

/-- The residuals of the test. -/
def hubResiduals (n b g : ℕ) (P : PolyList ℕ) : List (RatForm (List (ℕ × ℕ))) :=
  [hubScaleResidual b g (P.coeffSum + 1), .const 2 * PolyList.comp b g P countForm] ++
    (List.range b).flatMap fun i => errorResidual (leakError n i) :: errorResidual (covError i) ::
      hubBlocks.map fun l => errorResidual (blockError i l)

/-- **The polynomial of the equation `P = 0`** for hub networks with `n` terminals, in the
probabilities of connection events. -/
def hubPolynomial (n b g : ℕ) (P : PolyList ℕ) : PolyList (List (ℕ × ℕ)) :=
  testPoly (hubResiduals n b g P)

/-! ### Degree and computability -/

section Syntax

theorem degree_massForm (i : ℕ) : (massForm i).degree = 1 :=
  rfl

private theorem degree_exposureForm_le : exposureForm.degree ≤ 4 := by
  refine (RatForm.degree_div_le _ _).trans ?_
  have h := RatForm.degree_pow_le (massForm 0) 2
  rw [degree_massForm] at h
  rw [RatForm.degree_var]
  omega

private theorem degree_exposureForm_pow_le (k : ℕ) : (exposureForm ^ k).degree ≤ k * 4 :=
  (RatForm.degree_pow_le _ _).trans (Nat.mul_le_mul_left k degree_exposureForm_le)

private theorem degree_slopeForm_le (i : ℕ) : (slopeForm i).degree ≤ 17 := by
  refine (RatForm.degree_div_le _ _).trans ?_
  have h := degree_exposureForm_pow_le 2
  rw [degree_massForm]
  omega

private theorem degree_countForm_le (i : ℕ) : (countForm i).degree ≤ 10 := by
  refine (RatForm.degree_div_le _ _).trans ?_
  have h := degree_exposureForm_pow_le 2
  rw [degree_massForm]
  omega

private theorem degree_slopeForm_pow_le (i k : ℕ) : (slopeForm i ^ k).degree ≤ k * 17 :=
  (RatForm.degree_pow_le _ _).trans (Nat.mul_le_mul_left k (degree_slopeForm_le i))

private theorem degree_errorResidual_le {ρ : RatForm (List (ℕ × ℕ))} {d : ℕ} (h : ρ.degree ≤ d) :
    (errorResidual ρ).degree ≤ 4 * d + 24 := by
  refine (RatForm.degree_div_le _ _).trans ?_
  have h₁ := RatForm.degree_pow_le ρ 4
  have h₂ := degree_exposureForm_pow_le 3
  omega

private theorem degree_blockError_le (i : ℕ) : ∀ l ∈ hubBlocks, (blockError i l).degree ≤ 84 := by
  intro l hl
  refine (RatForm.degree_sub_le _ _).trans ?_
  have h₁ := RatForm.degree_div_le
    (.var (shiftPairs (4 * i) (starPairs l))) (exposureForm ^ l.length)
  have h₂ := degree_exposureForm_pow_le l.length
  have h₃ := degree_slopeForm_pow_le i (l.length - 1)
  rw [RatForm.degree_var] at h₁
  rcases (of_mem_hubBlocks l hl).1 with h | h | h <;> rw [h] at h₁ h₂ h₃ ⊢ <;> omega

private theorem degree_covError_le (i : ℕ) : (covError i).degree ≤ 111 := by
  refine (RatForm.degree_sub_le _ _).trans ?_
  have h₁ := RatForm.degree_div_le (.var (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
      massForm i * .var (shiftPairs (4 * i) [(2, 3)])) (exposureForm ^ 5)
  have h₂ := degree_exposureForm_pow_le 5
  have h₃ := RatForm.degree_sub_le (.var (shiftPairs (4 * i) [(0, 1), (2, 3)]))
    (massForm i * .var (shiftPairs (4 * i) [(2, 3)]))
  have h₄ := RatForm.degree_mul_le (massForm i) (.var (shiftPairs (4 * i) [(2, 3)]))
  have h₅ := RatForm.degree_mul_le (.const 8 * slopeForm i ^ 3) (1 - slopeForm i)
  have h₆ := RatForm.degree_mul_le (.const 8) (slopeForm i ^ 3)
  have h₇ := degree_slopeForm_pow_le i 3
  have h₈ := RatForm.degree_sub_le 1 (slopeForm i)
  have h₉ := degree_slopeForm_le i
  rw [RatForm.degree_var] at h₃ h₄
  rw [degree_massForm] at h₄
  rw [RatForm.degree_const] at h₆
  rw [RatForm.degree_one] at h₈
  omega

private theorem degree_leakError_le (n i : ℕ) : (leakError n i).degree ≤ 41 := by
  refine (RatForm.degree_div_le _ _).trans ?_
  have h₁ : (⟨(leakPairs n (4 * i) 4).flatMap fun e => PolyList.var [e], .const 1⟩ :
      RatForm (List (ℕ × ℕ))).degree ≤ 1 :=
    max_le (PolyList.degree_flatMap_le fun e _ => le_rfl) (Nat.zero_le _)
  have h₂ := degree_exposureForm_pow_le 5
  omega

/-- **The degree of the polynomial of an equation** in `b` unknowns and of degree at most `g`. -/
theorem degree_hubPolynomial_le {n b g : ℕ} {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) : (hubPolynomial n b g P).degree ≤ 100 * b * g + 9652 * b + 8 := by
  refine (degree_testPoly_le _).trans ?_
  have h₁ : (hubScaleResidual b g (P.coeffSum + 1)).degree ≤ 4 + 4 * (g + 5) * (b * 10) := by
    have h₂ : (1 + ((List.range b).map countForm).sum).degree ≤ b * 10 := by
      refine (RatForm.degree_add_le _ _).trans ?_
      rw [RatForm.degree_one, zero_add]
      exact RatForm.degree_sum_range_le fun i _ => degree_countForm_le i
    have h₃ := (RatForm.degree_pow_le (1 + ((List.range b).map countForm).sum)
      (4 * (g + 5))).trans (Nat.mul_le_mul_left _ h₂)
    refine (RatForm.degree_mul_le _ _).trans (add_le_add ((RatForm.degree_mul_le _ _).trans ?_) h₃)
    rw [RatForm.degree_const, zero_add]
    exact degree_exposureForm_le
  have h₂ : (.const 2 * PolyList.comp b g P countForm).degree ≤ (g + 1) * (b * 10) := by
    refine (RatForm.degree_mul_le _ _).trans ?_
    rw [RatForm.degree_const, zero_add]
    refine (PolyList.degree_comp_le hP hg).trans (Nat.mul_le_mul_left _ ?_)
    refine (List.sum_le_length_nsmul _ 10 fun d hd => ?_).trans_eq (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    exact degree_countForm_le i
  have h₃ : ((((List.range b).flatMap fun i => errorResidual (leakError n i) ::
      errorResidual (covError i) :: hubBlocks.map fun l =>
        errorResidual (blockError i l))).map RatForm.degree).sum ≤ b * 4616 := by
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine (List.sum_le_length_nsmul _ 4616 fun d hd => ?_).trans_eq (by simp)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    have h₄ := degree_errorResidual_le (degree_leakError_le n i)
    have h₅ := degree_errorResidual_le (degree_covError_le i)
    have h₆ : ((hubBlocks.map fun l => errorResidual (blockError i l)).map RatForm.degree).sum ≤
        11 * 360 := by
      refine (List.sum_le_length_nsmul _ 360 fun d hd => ?_).trans_eq (by simp [hubBlocks])
      simp only [List.map_map, List.mem_map] at hd
      obtain ⟨l, hl, rfl⟩ := hd
      exact degree_errorResidual_le (degree_blockError_le i l hl)
    simp only [Function.comp_apply, List.map_cons, List.sum_cons]
    omega
  simp only [hubResiduals, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero]
  calc _ ≤ 2 * (4 + 4 * (g + 5) * (b * 10) + (g + 1) * (b * 10) + b * 4616) := by omega
    _ = _ := by ring

/-- The pairs of a block are primitive recursive. -/
@[fun_prop]
theorem primrec_starPairs {α : Type*} [Primcodable α] {l : α → List ℕ} (hl : Primrec l) :
    Primrec fun x => starPairs (l x) := by
  have h : Primrec fun y : (α × ℕ × List ℕ) => y.2.2.map fun b => (y.2.1, b) := by primrec
  refine (Primrec.list_casesOn hl (.const []) h.to₂).of_eq fun x => ?_
  cases l x <;> rfl

/-- **The polynomial of an equation is primitive recursive** in all data. -/
@[fun_prop]
theorem primrec_hubPolynomial {α : Type*} [Primcodable α] {n b g : α → ℕ} {P : α → PolyList ℕ}
    (hn : Primrec n) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => hubPolynomial (n x) (b x) (g x) (P x) := by
  unfold hubPolynomial hubResiduals hubScaleResidual errorResidual leakError covError blockError
    countForm slopeForm massForm hubScale
  primrec

end Syntax

end Percolation
