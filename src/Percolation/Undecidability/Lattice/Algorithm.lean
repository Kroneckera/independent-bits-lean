/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Tests.Variables
public import Percolation.Undecidability.Syntax.ZeroTest

/-!
# The algorithm: one pair polynomial for a Diophantine equation

Outline: `GUIDE.md` §10.12.

`pairPolynomial d b g P` is an integer polynomial in the variables `T(i, j)`, `i < j < N`, of the
pairs of `N = pairLabels d b` labels. It is computed from the dimension `d` and an integer
polynomial `P` in the unknowns `0, …, b - 1` of degree at most `g`. The main theorem
(`not_valid_pairPolynomial_iff` in `Percolation.Undecidability.Lattice.Main`) says that it is
negative at the two-point function of bond percolation on `ℤ^d` with the bias `p`, for some
placement of the labels, exactly if `0 < p < p_c` and `P` has a zero in positive integers.

The algorithm has three steps.

1. The labels are numbered: the chain of the phase test, the anchor, the two clocks, the grid, the
   probes, the unknowns (`Layout`). The constants are functions of `d`, `b`, `g`: the bound
   `stepBound d` for the short steps, the sides of the clocks and of the grid, the denominator
   `Layout.denom d` of the values of the reader, the degree `Layout.arithDegree d b g` of the
   arithmetic test, and the factor `Layout.margin d b g` in the comparison of the scales.
2. `testList d b g P` is the list of all residuals. The polynomial `P` enters only through the
   arithmetic test and through the sum of the absolute values of the coefficients of its polynomial.
3. `testPoly` combines the residuals `Nᵢ / Mᵢ` into `∑ᵢ Nᵢ² ∏_{j ≠ i} Mⱼ² - ∏ⱼ Mⱼ²`.

This file proves that the algorithm is primitive recursive (`primrec_pairPolynomial`), that it uses
only the pairs of the labels `0, …, pairLabels d b - 1` (`usesLabels_pairPolynomial`), and that the
degree is at most `pairDegree d b g` (`degree_pairPolynomial_le`), a primitive recursive function.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice

/-! ### Constants and labels -/

namespace Layout

/-- The side of the grid of the reader. -/
def side (d : ℕ) : ℕ := Reader.gridSide d (stepBound d)

/-- The common denominator of the values of the reader. -/
def denom (d : ℕ) : ℕ := Reader.denom d (stepBound d)

/-- The degree of the arithmetic test. -/
def arithDegree (d b g : ℕ) : ℕ := zeroDegree (denom d) b g

/-- The factor in the comparison of the scales. -/
def margin (d b g : ℕ) : ℕ := Reader.margin d (stepBound d) (arithDegree d b g)

/-- The number of the labels of one clock. -/
def clockSize (d : ℕ) : ℕ := (clockSide d + 1) ^ d + 2 * d

/-- The first label of the anchor. The labels before it belong to the chain. -/
def anchor (d : ℕ) : ℕ := phaseLength d + 3

/-- The first label of the first clock. -/
def clock₁ (d : ℕ) : ℕ := anchor d + 3

/-- The first label of the second clock. -/
def clock₂ (d : ℕ) : ℕ := clock₁ d + clockSize d

/-- The first label of the grid. -/
def grid (d : ℕ) : ℕ := clock₂ d + clockSize d

/-- The first label of the probes. -/
def probe (d : ℕ) : ℕ := grid d + (side d + 1) ^ d

/-- The first label of the unknowns. -/
def unknown (d : ℕ) : ℕ := probe d + 2 * d

/-- The pairs of labels that are designated short. -/
def short (d : ℕ) : List (ℕ × ℕ) := shortPairs (grid d) (probe d) d (side d)

/-- The value of the unknown `j`. -/
def value (d j : ℕ) : RatForm (ℕ × ℕ) := valueForm (grid d) (probe d) (unknown d) d (side d) j

/-- The number `H` that bounds the coefficients of the arithmetic test. -/
def height (d b : ℕ) (P : PolyList ℕ) : ℕ := (P.zeroPoly (denom d) b).coeffSum + 1

/-- The comparisons of the scales that depend on the number `H`. -/
def heights (d b g H : ℕ) : List (LogForm (ℕ × ℕ)) :=
  heightForms (clock₁ d) (clock₂ d) d (clockSide d) (margin d b g) H (scaleForm 0 d)

/-- The residuals of the phase test, of the anchor, of the short pairs and of the first clock. -/
def startTests (d b g : ℕ) : List (RatForm (ℕ × ℕ)) :=
  phaseTests 0 d ++ (anchorTests (anchor d) d ++
    (shortTests (anchor d) ((short d).length + 2) (short d) ++
      (clockTests (clock₁ d) d (clockSide d) ++
        [(firstForm (clock₁ d) (margin d b g) (scaleForm 0 d)).testPos])))

/-- The residuals of the second clock and of the reader that do not depend on `H`. -/
def readerTests (d b : ℕ) : List (RatForm (ℕ × ℕ)) :=
  clockTests (clock₂ d) d (clockSide d) ++
    ((orderForms (clock₂ d) (grid d) (probe d) d (clockSide d)).map LogForm.testPos ++
      (distinctTests (grid d) ((side d + 1) ^ d) ++
        (inverseTests (clock₂ d) (grid d) (probe d) d (side d) ++
          (fitTests (clock₂ d) (grid d) (probe d) d (side d) ++
            (rangeForms (clock₂ d) (grid d) (unknown d) d (4 * b)).map LogForm.testPos))))

/-- The arithmetic residual `2 Q̂(q₀, …, q_{4 b - 1})`. -/
def arithTest (d b g : ℕ) (P : PolyList ℕ) : RatForm (ℕ × ℕ) :=
  zeroTest (denom d) b g P (value d)

end Layout

open Layout

/-- The list of all residuals of the algorithm. -/
def testList (d b g : ℕ) (P : PolyList ℕ) : List (RatForm (ℕ × ℕ)) :=
  startTests d b g ++ (readerTests d b ++
    ((heights d b g (height d b P)).map LogForm.testPos ++ [arithTest d b g P]))

/-- **The algorithm.** The integer polynomial in the pairs of labels that belongs to the dimension
`d` and to the integer polynomial `P` in the unknowns `0, …, b - 1` of degree at most `g`. -/
def pairPolynomial (d b g : ℕ) (P : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  testPoly (testList d b g P)

/-- The number of labels of `pairPolynomial d b g P`. -/
def pairLabels (d b : ℕ) : ℕ :=
  unknown d + 4 * b

/-- A bound for the degree of `pairPolynomial d b g P`: twice the sum of the degrees of the
residuals that do not depend on `P`, and of the bounds for the other ones. -/
def pairDegree (d b g : ℕ) : ℕ :=
  2 * (((startTests d b g ++ readerTests d b).map RatForm.degree).sum +
    ((heights d b g 1).map LogForm.degreeBound).sum +
      (arithDegree d b g + 1) * ((List.range (4 * b)).map fun j => (value d j).degree).sum)

/-! ### Computability -/

section Primrec

variable {α : Type*} [Primcodable α] {d b g H j : α → ℕ} {P : α → PolyList ℕ}

namespace Layout

/-- `side` is primitive recursive. -/
@[fun_prop]
theorem primrec_side (hd : Primrec d) : Primrec fun x => side (d x) := by
  unfold side
  primrec

/-- `denom` is primitive recursive. -/
@[fun_prop]
theorem primrec_denom (hd : Primrec d) : Primrec fun x => denom (d x) := by
  unfold denom
  primrec

/-- `arithDegree` is primitive recursive. -/
@[fun_prop]
theorem primrec_arithDegree (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => arithDegree (d x) (b x) (g x) := by
  unfold arithDegree
  primrec

/-- `margin` is primitive recursive. -/
@[fun_prop]
theorem primrec_margin (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => margin (d x) (b x) (g x) := by
  unfold margin
  primrec

/-- `anchor` is primitive recursive. -/
@[fun_prop]
theorem primrec_anchor (hd : Primrec d) : Primrec fun x => anchor (d x) := by
  unfold anchor
  primrec

/-- `clock₁` is primitive recursive. -/
@[fun_prop]
theorem primrec_clock₁ (hd : Primrec d) : Primrec fun x => clock₁ (d x) := by
  unfold clock₁
  primrec

/-- `clock₂` is primitive recursive. -/
@[fun_prop]
theorem primrec_clock₂ (hd : Primrec d) : Primrec fun x => clock₂ (d x) := by
  unfold clock₂ clockSize
  primrec

/-- `grid` is primitive recursive. -/
@[fun_prop]
theorem primrec_grid (hd : Primrec d) : Primrec fun x => grid (d x) := by
  unfold grid clockSize
  primrec

/-- `probe` is primitive recursive. -/
@[fun_prop]
theorem primrec_probe (hd : Primrec d) : Primrec fun x => probe (d x) := by
  unfold probe
  primrec

/-- `unknown` is primitive recursive. -/
@[fun_prop]
theorem primrec_unknown (hd : Primrec d) : Primrec fun x => unknown (d x) := by
  unfold unknown
  primrec

/-- `short` is primitive recursive. -/
@[fun_prop]
theorem primrec_short (hd : Primrec d) : Primrec fun x => short (d x) := by
  unfold short
  primrec

/-- `value` is primitive recursive. -/
@[fun_prop]
theorem primrec_value (hd : Primrec d) (hj : Primrec j) :
    Primrec fun x => value (d x) (j x) := by
  unfold value
  primrec

/-- `height` is primitive recursive. -/
@[fun_prop]
theorem primrec_height (hd : Primrec d) (hb : Primrec b) (hP : Primrec P) :
    Primrec fun x => height (d x) (b x) (P x) := by
  unfold height
  primrec

/-- `heights` is primitive recursive. -/
@[fun_prop]
theorem primrec_heights (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) (hH : Primrec H) :
    Primrec fun x => heights (d x) (b x) (g x) (H x) := by
  unfold heights
  primrec

/-- `startTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_startTests (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => startTests (d x) (b x) (g x) := by
  unfold startTests
  primrec

/-- `readerTests` is primitive recursive. -/
@[fun_prop]
theorem primrec_readerTests (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => readerTests (d x) (b x) := by
  unfold readerTests
  primrec

/-- `arithTest` is primitive recursive. -/
@[fun_prop]
theorem primrec_arithTest (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => arithTest (d x) (b x) (g x) (P x) := by
  unfold arithTest
  primrec

end Layout

/-- `testList` is primitive recursive. -/
@[fun_prop]
theorem primrec_testList (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => testList (d x) (b x) (g x) (P x) := by
  unfold testList
  primrec

/-- **The algorithm is primitive recursive** in the dimension, the number of unknowns, the bound for
the degree, and the polynomial. -/
@[fun_prop]
theorem primrec_pairPolynomial (hd : Primrec d) (hb : Primrec b) (hg : Primrec g)
    (hP : Primrec P) : Primrec fun x => pairPolynomial (d x) (b x) (g x) (P x) := by
  unfold pairPolynomial
  primrec

/-- `pairLabels` is primitive recursive. -/
@[fun_prop]
theorem primrec_pairLabels (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => pairLabels (d x) (b x) := by
  unfold pairLabels
  primrec

/-- `pairDegree` is primitive recursive. -/
@[fun_prop]
theorem primrec_pairDegree (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => pairDegree (d x) (b x) (g x) := by
  unfold pairDegree
  primrec

end Primrec

/-! ### The degree -/

section Degree

variable {d b g : ℕ} {P : PolyList ℕ}

/-- The bound for the degrees of the comparisons with `H` does not depend on `H`. -/
private theorem map_degreeBound_heights (d b g H H' : ℕ) :
    (heights d b g H).map LogForm.degreeBound = (heights d b g H').map LogForm.degreeBound := by
  have h : ∀ (E : LogForm (ℕ × ℕ)) (M : ℚ) (w : RatForm (ℕ × ℕ)) (c c' : ℚ),
      (E - M • (.log (.const c) - .log w)).degreeBound =
        (E - M • (.log (.const c') - .log w)).degreeBound := fun E M w c c' => by
    have h₁ : (M • (.log (.const c) - .log w) : LogForm (ℕ × ℕ)).clearing =
        (M • (.log (.const c') - .log w) : LogForm (ℕ × ℕ)).clearing := rfl
    simp only [LogForm.degreeBound, LogForm.clearing_sub, h₁, LogForm.weight_sub,
      LogForm.weight_smul, LogForm.weight_log, LogForm.size_sub, LogForm.size_smul,
      LogForm.size_log, RatForm.degree_const]
  simp only [heights, heightForms, List.map_flatMap, List.map_map, Function.comp_def]
  exact List.flatMap_congr fun k _ => List.flatMap_congr fun i _ =>
    List.map_congr_left fun s _ => h _ _ _ _ _

/-- **The degree of the pair polynomial** depends only on `d`, `b` and `g`. -/
theorem degree_pairPolynomial_le (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) :
    (pairPolynomial d b g P).degree ≤ pairDegree d b g := by
  have h₁ : (((heights d b g (height d b P)).map LogForm.testPos).map RatForm.degree).sum ≤
      ((heights d b g 1).map LogForm.degreeBound).sum := by
    rw [← map_degreeBound_heights d b g (height d b P), List.map_map]
    exact List.sum_le_sum fun E _ => LogForm.degree_testPos_le_degreeBound E
  have h₂ : (arithTest d b g P).degree ≤ _ := degree_zeroTest_le hP hg
  refine (degree_testPoly_le _).trans (Nat.mul_le_mul_left 2 ?_)
  simp only [testList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, arithDegree] at h₁ ⊢
  linarith

end Degree

/-! ### The labels -/

section Labels

variable {d b g : ℕ} {P : PolyList ℕ}

/-- The side of the grid of the reader is positive. -/
theorem Layout.side_pos (d : ℕ) : 0 < side d := by
  rw [side, Reader.gridSide, frequentIncrementSide]
  exact Nat.succ_pos _

/-- **The pair polynomial uses only the pairs of its labels.** -/
theorem usesLabels_pairPolynomial (hd : 0 < d) (hP : P.UsesOnly {i | i < b}) :
    UsesLabels (pairLabels d b) (pairPolynomial d b g P) := by
  have hm := two_le_clockSide hd
  have hl := side_pos d
  have h₁ : clock₁ d + ((clockSide d + 1) ^ d + 2 * d) ≤ pairLabels d b := by
    unfold pairLabels unknown probe grid clock₂ clockSize
    omega
  have h₂ : clock₂ d + ((clockSide d + 1) ^ d + 2 * d) ≤ pairLabels d b := by
    unfold pairLabels unknown probe grid clockSize
    omega
  have hg : grid d + (side d + 1) ^ d ≤ pairLabels d b := by
    unfold pairLabels unknown probe
    omega
  have hp : probe d + 2 * d ≤ pairLabels d b := by
    unfold pairLabels unknown
    omega
  have ha : anchor d + 3 ≤ pairLabels d b := by
    unfold clock₁ at h₁
    omega
  have hc : 0 + phaseLength d + 3 ≤ pairLabels d b := by
    unfold anchor at ha
    omega
  have hg₀ : grid d < pairLabels d b := by
    have : 0 < (side d + 1) ^ d := Nat.pow_pos (side d).succ_pos
    omega
  have hw := usesOnly_scaleForm hc
  have hpos : ∀ {l : List (LogForm (ℕ × ℕ))},
      (∀ E ∈ l, E.UsesOnly (labelPairs (pairLabels d b))) →
        ∀ r ∈ l.map LogForm.testPos, r.UsesOnly (labelPairs (pairLabels d b)) := fun h =>
    List.forall_mem_map.2 fun E hE => (h E hE).testPos
  refine usesLabels_testPoly ?_
  simp only [testList, startTests, readerTests, List.forall_mem_append]
  refine ⟨⟨usesOnly_phaseTests hc, usesOnly_anchorTests ha,
    usesOnly_shortTests (by omega) (lt_of_mem_shortPairs hg hp), usesOnly_clockTests h₁ hd hm,
    List.forall_mem_singleton.2 (usesOnly_firstForm hw h₁ hd hm).testPos⟩,
    ⟨usesOnly_clockTests h₂ hd hm, hpos (usesOnly_orderForms h₂ hg₀ hp),
      usesOnly_distinctTests hg, usesOnly_inverseTests h₂ hg hp hd hm hl,
      usesOnly_fitTests h₂ hg hp hd hm hl, hpos (usesOnly_rangeForms h₂ hg₀ le_rfl hd hm)⟩,
    hpos (usesOnly_heightForms hw h₁ h₂ hd hm), List.forall_mem_singleton.2 ?_⟩
  exact usesOnly_zeroTest hP fun j hj =>
    usesOnly_valueForm hg hp (Nat.add_lt_add_left hj _) hl

end Labels

end Percolation.Lattice
