/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.LinForm
public import PosetLaws.Syntax.PolyListOps
public import Percolation.Undecidability.Reduction.PairQuadratic.Gates
public import Percolation.Undecidability.Pair.Statements
public import Percolation.Undecidability.Definability.PositivePrimitive

/-!
# Compilation to a reduced quadratic

The gate constraints consist of squares of linear forms and Harris slacks.
Only increasing pairs occur in the output on well-labelled input.
See `GUIDE.md` §10, quadratic inequalities in pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

local notation "sortedPairs" => List.insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b)

/-- Output pair coordinate of a monomial (sorted) under the gate table `gates`:
- `[]` maps to `t = (0, n + 1)`;
- `[e]` maps to `e`;
- longer monomials map to `(n + 3 + 2 * idx, n + 3 + 2 * idx + 1)`. -/
def gateOutPair (n : ℕ) (gates : List (List (ℕ × ℕ))) (m : List (ℕ × ℕ)) : ℕ × ℕ :=
  match sortedPairs m with
  | [] => (0, n + 1)
  | [e] => e
  | e :: e' :: rest =>
      let idx := gates.idxOf (e :: e' :: rest)
      (n + 3 + 2 * idx, n + 3 + 2 * idx + 1)


/-- The square of a pair reading, formed by the general linear-form product. -/
def squareForm (L : LinForm (ℕ × ℕ)) : PolyList (ℕ × ℕ) := L.mul L

private theorem eval_squareForm (L : LinForm (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) :
    (squareForm L).eval x = ((L.map fun t => (t.2 : ℝ) * x t.1).sum) ^ 2 := by
  rw [squareForm, LinForm.eval_mul, sq]; rfl

private theorem mem_squareForm_length {L : LinForm (ℕ × ℕ)} {t : ℤ × List (ℕ × ℕ)}
    (ht : t ∈ squareForm L) : t.2.length = 2 := by
  obtain ⟨t1, -, ht2⟩ := List.mem_flatMap.1 ht
  obtain ⟨t2, -, rfl⟩ := List.mem_map.1 ht2
  rfl

/-- **The explicit degree-two pair-probability compiler.** For `Q` of degree at most `D` on `n`
labels, produces a degree-`≤ 2` polynomial with zero constant term and nonnegative linear
coefficients on `pairQuadraticLabels n D` labels. -/
def pairQuadraticPoly (n D : ℕ) (Q : PolyList (ℕ × ℕ)) : PolyList (ℕ × ℕ) :=
  let gates := allPairGates n D
  let S : ℤ := 1 + (Q.coeffSum : ℤ)
  let H : ℤ := 10 * ((D : ℤ) + 1)
  let HS2 : ℤ := (H * S) ^ 2
  let vPair : ℕ × ℕ := (0, n)
  let tPair : ℕ × ℕ := (0, n + 1)
  let uPair : ℕ × ℕ := (0, n + 2)
  let gateTerms : PolyList (ℕ × ℕ) :=
    (List.range gates.length).flatMap fun idx =>
      let g := gates.getD idx []
      let a := n + 3 + 2 * idx
      let b := n + 3 + 2 * idx + 1
      let X := gateOutPair n gates (g.take 1)
      let Y := gateOutPair n gates (g.drop 1)
      (squareForm [((0, a), 1), (X, -1)]).smul HS2 ++
      (squareForm [((0, b), 1), (Y, -1)]).smul HS2 ++
      [(HS2, [(a, b)]), (-HS2, [(0, a), (0, b)])]
  let linList : LinForm (ℕ × ℕ) :=
    (vPair, S) :: Q.map fun t => (gateOutPair n gates t.2, t.1)
  let vLTerm : PolyList (ℕ × ℕ) := (squareForm linList).smul (H ^ 2)
  let vutTerm : PolyList (ℕ × ℕ) :=
    (squareForm [(vPair, 1), (uPair, 1), (tPair, -1)]).smul HS2
  let tTerm : PolyList (ℕ × ℕ) := [(HS2, [tPair]), (-HS2, [tPair, tPair])]
  let negV2 : PolyList (ℕ × ℕ) := [(-(S ^ 2), [vPair, vPair])]
  gateTerms ++ vLTerm ++ vutTerm ++ tTerm ++ negV2

/-! ### Structural properties of `pairQuadraticPoly` -/
/-- The output pair of a monomial with entries `e.1 < e.2 < n` and at most `D` factors lies in the
label range `pairQuadraticLabels n D`. -/
private theorem gateOutPair_bounds {n D : ℕ} {m : List (ℕ × ℕ)}
    (hm : ∀ e ∈ m, e.1 < e.2 ∧ e.2 < n) (hD : m.length ≤ D) :
    (gateOutPair n (allPairGates n D) m).1 < (gateOutPair n (allPairGates n D) m).2 ∧
      (gateOutPair n (allPairGates n D) m).2 < pairQuadraticLabels n D := by
  have hcases : sortedPairs m = [] ∨ (∃ e, sortedPairs m = [e]) ∨
      ∃ e e' rest, sortedPairs m = e :: e' :: rest := by
    rcases sortedPairs m with _ | ⟨e, _ | ⟨e', rest⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨e, rfl⟩)
    · exact Or.inr (Or.inr ⟨e, e', rest, rfl⟩)
  unfold pairQuadraticLabels
  rcases hcases with h | ⟨e, h⟩ | ⟨e, e', rest, h⟩
  · simp only [gateOutPair, h]
    constructor <;> omega
  · have hmem : e ∈ m := (List.mem_insertionSort _).1 (by rw [h]; exact List.mem_singleton_self e)
    obtain ⟨h1, h2⟩ := hm e hmem
    simp only [gateOutPair, h]
    exact ⟨h1, by omega⟩
  · have hlen : 2 ≤ m.length := by
      have h' := List.length_insertionSort (fun a b : ℕ × ℕ => toLex a ≤ toLex b) m
      rw [h] at h'
      simp only [List.length_cons] at h'
      omega
    have hmem : e :: e' :: rest ∈ allPairGates n D := by
      rw [← h]
      exact sortedPairs_mem_allPairGates hm hlen hD
    have hidx : List.idxOf (e :: e' :: rest) (allPairGates n D) < (allPairGates n D).length :=
      List.idxOf_lt_length_iff.2 hmem
    simp only [gateOutPair, h]
    constructor <;> omega

/-- Monomials of a scalar multiple of a square of a linear form have exactly two factors. -/
private theorem length_of_mem_smul_squareForm {c : ℤ} {L : LinForm (ℕ × ℕ)}
    {t : ℤ × List (ℕ × ℕ)} (ht : t ∈ PolyList.smul c (squareForm L)) : t.2.length = 2 := by
  simp only [PolyList.smul, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact mem_squareForm_length (t := t') ht'

/-- The entries of the monomials of `squareForm L` are entries of `L`. -/
private theorem pairs_of_mem_squareForm {L : LinForm (ℕ × ℕ)} {P : ℕ × ℕ → Prop}
    (hL : ∀ p ∈ L, P p.1) {t : ℤ × List (ℕ × ℕ)} (ht : t ∈ squareForm L) :
    ∀ e ∈ t.2, P e := by
  obtain ⟨t1, ht1, ht2⟩ := List.mem_flatMap.1 ht
  obtain ⟨t2, ht2', rfl⟩ := List.mem_map.1 ht2
  intro e he
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl
  · exact hL t1 ht1
  · exact hL t2 ht2'

/-- The entries of the monomials of a scalar multiple of `squareForm L` are entries of `L`. -/
private theorem pairs_of_mem_smul_squareForm {c : ℤ} {L : LinForm (ℕ × ℕ)}
    {P : ℕ × ℕ → Prop} (hL : ∀ p ∈ L, P p.1) {t : ℤ × List (ℕ × ℕ)}
    (ht : t ∈ PolyList.smul c (squareForm L)) : ∀ e ∈ t.2, P e := by
  simp only [PolyList.smul, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact pairs_of_mem_squareForm (t := t') hL ht'

/-- The compiler never produces constants or negative linear terms. -/
theorem isReducedQuadratic_pairQuadraticPoly (n D : ℕ) (Q : PolyList (ℕ × ℕ)) :
    (pairQuadraticPoly n D Q).IsReducedQuadratic := by
  have key : ∀ t ∈ pairQuadraticPoly n D Q, t.2.length = 2 ∨ (t.2.length = 1 ∧ 0 ≤ t.1) := by
    intro t ht
    unfold pairQuadraticPoly at ht
    simp only [List.mem_append] at ht
    rcases ht with ((((hG | hLt) | hV) | hT) | hN)
    · obtain ⟨idx, -, hG⟩ := List.mem_flatMap.1 hG
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hG
      rcases hG with (hA | hB) | rfl | rfl
      · exact Or.inl (length_of_mem_smul_squareForm hA)
      · exact Or.inl (length_of_mem_smul_squareForm hB)
      · exact Or.inr ⟨rfl, sq_nonneg _⟩
      · exact Or.inl rfl
    · exact Or.inl (length_of_mem_smul_squareForm hLt)
    · exact Or.inl (length_of_mem_smul_squareForm hV)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
      rcases hT with rfl | rfl
      · exact Or.inr ⟨rfl, sq_nonneg _⟩
      · exact Or.inl rfl
    · simp only [List.mem_singleton] at hN
      subst hN
      exact Or.inl rfl
  refine ⟨PolyList.degree_le_iff.2 fun t ht => ?_, fun t ht hnil => ?_, fun t ht h1 => ?_⟩
  · rcases key t ht with h | ⟨h, -⟩ <;> omega
  · rcases key t ht with h | ⟨h, -⟩ <;> simp [hnil] at h
  · rcases key t ht with h | ⟨-, h'⟩
    · omega
    · exact h'

/-- `pairQuadraticPoly n D Q` uses only off-diagonal pairs of `pairQuadraticLabels n D` labels. -/
theorem usesLabels_pairQuadraticPoly {n D : ℕ} (hn : 1 ≤ n)
    {Q : PolyList (ℕ × ℕ)} (hL : UsesLabels n Q) (hdeg : Q.degree ≤ D) :
    UsesLabels (pairQuadraticLabels n D) (pairQuadraticPoly n D Q) := by
  have hLdef : pairQuadraticLabels n D = n + 3 + 2 * (allPairGates n D).length := rfl
  have hLn : n + 3 ≤ pairQuadraticLabels n D := by rw [hLdef]; omega
  have hLbig : ∀ idx, idx < (allPairGates n D).length →
      n + 3 + 2 * idx + 1 < pairQuadraticLabels n D := by
    intro idx hidx
    rw [hLdef]
    omega
  have hQlen : ∀ t ∈ Q, t.2.length ≤ D := PolyList.degree_le_iff.1 hdeg
  rw [usesLabels_iff] at hL ⊢
  intro t ht e he
  unfold pairQuadraticPoly at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((hG | hLt) | hV) | hT) | hN)
  · obtain ⟨idx, hidx, hG⟩ := List.mem_flatMap.1 hG
    rw [List.mem_range] at hidx
    have hL1 := hLbig idx hidx
    have hgM : (allPairGates n D).getD idx [] ∈ allPairGates n D := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    obtain ⟨hg2, hgD, hgb⟩ := mem_allPairGates_bounds hgM
    have hXb := gateOutPair_bounds (n := n) (D := D)
      (m := ((allPairGates n D).getD idx []).take 1)
      (fun e he => hgb e (List.mem_of_mem_take he)) (by rw [List.length_take]; omega)
    have hYb := gateOutPair_bounds (n := n) (D := D)
      (m := ((allPairGates n D).getD idx []).drop 1)
      (fun e he => hgb e (List.mem_of_mem_drop he)) (by rw [List.length_drop]; omega)
    generalize gateOutPair n (allPairGates n D) (((allPairGates n D).getD idx []).take 1) = X
      at hXb hG
    generalize gateOutPair n (allPairGates n D) (((allPairGates n D).getD idx []).drop 1) = Y
      at hYb hG
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hG
    rcases hG with (hA | hB) | rfl | rfl
    · refine pairs_of_mem_smul_squareForm
        (P := fun e : ℕ × ℕ => e.1 < e.2 ∧ e.2 < pairQuadraticLabels n D) ?_ hA e he
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only
        constructor <;> omega
      · exact hXb
    · refine pairs_of_mem_smul_squareForm
        (P := fun e : ℕ × ℕ => e.1 < e.2 ∧ e.2 < pairQuadraticLabels n D) ?_ hB e he
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only
        constructor <;> omega
      · exact hYb
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rw [he]
      dsimp only
      exact ⟨by omega, hL1⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · dsimp only
        constructor <;> omega
      · dsimp only
        constructor <;> omega
  · refine pairs_of_mem_smul_squareForm
      (P := fun e : ℕ × ℕ => e.1 < e.2 ∧ e.2 < pairQuadraticLabels n D) ?_ hLt e he
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · dsimp only
      constructor <;> omega
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hp
      exact gateOutPair_bounds (hL t' ht') (hQlen t' ht')
  · refine pairs_of_mem_smul_squareForm
      (P := fun e : ℕ × ℕ => e.1 < e.2 ∧ e.2 < pairQuadraticLabels n D) ?_ hV e he
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> constructor <;> omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
    rcases hT with rfl | rfl
    · simp only [List.mem_singleton] at he
      rw [he]
      dsimp only
      constructor <;> omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> dsimp only <;> constructor <;> omega
  · simp only [List.mem_singleton] at hN
    subst hN
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> constructor <;> omega

/-- The gate output of the empty monomial is the terminal `(0, n + 1)`. -/
theorem gateOutPair_nil (n : ℕ) (gates : List (List (ℕ × ℕ))) :
    gateOutPair n gates [] = (0, n + 1) := by
  simp [gateOutPair]

/-- The gate output of a single pair is that pair. -/
theorem gateOutPair_single (n : ℕ) (gates : List (List (ℕ × ℕ))) (e : ℕ × ℕ) :
    gateOutPair n gates [e] = e := by
  simp [gateOutPair]

/-- The gate output of a monomial whose sorted form starts with `e, e'` is the gate pair. -/
theorem gateOutPair_of_sortedPairs (n : ℕ) (gates : List (List (ℕ × ℕ)))
    {m : List (ℕ × ℕ)} {e e' : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (hs : sortedPairs m = e :: e' :: rest) :
    gateOutPair n gates m = (n + 3 + 2 * gates.idxOf (e :: e' :: rest),
      n + 3 + 2 * gates.idxOf (e :: e' :: rest) + 1) := by
  unfold gateOutPair
  rw [hs]

/-- The value of the gate block `idx` of `pairQuadraticPoly` at `x`, with `C` the coefficient sum
`Q.coeffSum` as a real number. -/
noncomputable def pqGate (n D : ℕ) (C : ℝ) (x : ℕ × ℕ → ℝ) (idx : ℕ) : ℝ :=
  (10 * ((D : ℝ) + 1) * (1 + C)) ^ 2 *
    ((x (0, n + 3 + 2 * idx) - x (gateOutPair n (allPairGates n D)
        (((allPairGates n D).getD idx []).take 1))) ^ 2 +
      (x (0, n + 3 + 2 * idx + 1) - x (gateOutPair n (allPairGates n D)
        (((allPairGates n D).getD idx []).drop 1))) ^ 2 +
      (x (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) -
        x (0, n + 3 + 2 * idx) * x (0, n + 3 + 2 * idx + 1)))

/-- The value of `pairQuadraticPoly` at a point: the gate blocks and the four remaining blocks. -/
theorem eval_pairQuadraticPoly (n D : ℕ) (Q : PolyList (ℕ × ℕ)) (x : ℕ × ℕ → ℝ) :
    (pairQuadraticPoly n D Q).eval x =
      ((List.range (allPairGates n D).length).map (pqGate n D (Q.coeffSum : ℝ) x)).sum +
      (10 * ((D : ℝ) + 1)) ^ 2 *
          ((1 + (Q.coeffSum : ℝ)) * x (0, n) +
            (Q.map fun t => (t.1 : ℝ) * x (gateOutPair n (allPairGates n D) t.2)).sum) ^ 2 +
        (10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 *
          (x (0, n) + x (0, n + 2) - x (0, n + 1)) ^ 2 +
        ((10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 * x (0, n + 1) -
          (10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 * (x (0, n + 1) * x (0, n + 1))) -
        (1 + (Q.coeffSum : ℝ)) ^ 2 * (x (0, n) * x (0, n)) := by
  unfold pairQuadraticPoly
  simp only [PolyList.eval_append, PolyList.eval_flatMap, PolyList.eval_smul, eval_squareForm,
    PolyList.eval_cons, PolyList.eval_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_map, Function.comp_def, add_zero]
  push_cast
  simp only [List.prod_cons, List.prod_nil, mul_one]
  have hgate :
      ((List.range (allPairGates n D).length).map fun idx =>
        ((10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 *
          (1 * x (0, n + 3 + 2 * idx) + -1 * x (gateOutPair n (allPairGates n D)
            (((allPairGates n D).getD idx []).take 1))) ^ 2 +
        (10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 *
          (1 * x (0, n + 3 + 2 * idx + 1) + -1 * x (gateOutPair n (allPairGates n D)
            (((allPairGates n D).getD idx []).drop 1))) ^ 2 +
        ((10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2 *
          x (n + 3 + 2 * idx, n + 3 + 2 * idx + 1) +
        -((10 * ((D : ℝ) + 1) * (1 + (Q.coeffSum : ℝ))) ^ 2) *
          (x (0, n + 3 + 2 * idx) * x (0, n + 3 + 2 * idx + 1))))).sum =
      ((List.range (allPairGates n D).length).map (pqGate n D (Q.coeffSum : ℝ) x)).sum := by
    congr 1
    refine List.map_congr_left fun idx _ => ?_
    simp only [pqGate]
    ring
  rw [hgate]
  ring

end Percolation
