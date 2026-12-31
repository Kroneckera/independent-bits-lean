/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyListOps
public import Percolation.Tools.NumberTheory.Checksum
public import Percolation.Undecidability.Lattice.Tests.Sound
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Blocks

/-!
# Arithmetic checks for the substitution rule

Outline: `GUIDE.md` §10.18. The extra variables encode a multiplier, a sum of quotients and a
weighted power sum. Each input is scaled by a different linear polynomial. We prove the
multipliers are pairwise coprime and evaluate the cleared equation over any commutative ring.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- Cofactor denominator bound `D_0 = d! * (stepBound d) ^ d`. -/
def frameDenom (d : ℕ) : ℕ := d.factorial * stepBound d ^ d

/-- `1 ≤ frameDenom d` for `1 ≤ d`. -/
theorem one_le_frameDenom {d : ℕ} (hd : 1 ≤ d) : 1 ≤ frameDenom d := by
  unfold frameDenom
  exact Nat.mul_pos (Nat.factorial_pos d) (Nat.pow_pos (one_le_stepBound (by omega)))


/-- Every allowed step fits within the determinant bound. -/
theorem stepBound_le_frameDenom {d : ℕ} (hd : 1 ≤ d) : stepBound d ≤ frameDenom d := by
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d))
  exact le_self_pow₀ (one_le_stepBound hd) (by omega)

/-- The `p`-adic integrality exponent `a = b + 2 + D_0`. -/
def intExp (d b : ℕ) : ℕ := b + 2 + frameDenom d

/-- Upper degree `k = max (intExp d b) (max (b + 1) (b * g))` of the three arithmetic
polynomials. -/
def arithDeg (d b g : ℕ) : ℕ := max (intExp d b) (max (b + 1) (b * g))

/-- Comparison margin for the kernel expansion and the three arithmetic checks. -/
@[irreducible, no_expose] def ruleMargin (d b g C_cl : ℕ) : ℕ :=
  100 * max C_cl 1 *
    (max C_cl 1 + expansionExponent d + arithDeg d b g * (frameDenom d + 1) + d + 20)

/-- Symbolic formula for the margin between the two clock readings. -/
theorem ruleMargin_def (d b g C_cl : ℕ) :
    ruleMargin d b g C_cl = 100 * max C_cl 1 *
      (max C_cl 1 + expansionExponent d + arithDeg d b g * (frameDenom d + 1) + d + 20) := by
  unfold ruleMargin
  rfl

/-- The margin is at least a hundred times the clock constant. -/
theorem ruleMargin_ge (d b g C_cl : ℕ) :
    100 * max C_cl 1 ≤ ruleMargin d b g C_cl := by
  rw [ruleMargin_def]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Linear multiplier for the `i`-th input variable, evaluated at the extra variable `b`. -/
def multPoly (b i : ℕ) : PolyList ℕ :=
  PolyList.const 1 ++ (PolyList.var b).smul (((i + 1) * b.factorial : ℕ) : ℤ)

/-- The product used to clear all denominators at once. -/
def commonFactor (b : ℕ) : PolyList ℕ := PolyList.prod ((List.range b).map (multPoly b))

/-- The numerator of the `i`-th quotient over the common denominator. -/
def clearedVar (b i : ℕ) : PolyList ℕ :=
  PolyList.mul (.var i)
    (PolyList.prod ((List.range b).map fun j => if j = i then .const 1 else multPoly b j))

/-- Checksum 1: `v - ∑_{i < b + 2} W ^ i * y_i ^ a` in unknowns `0, …, b + 2`. -/
def intCheckPoly (d b : ℕ) : PolyList ℕ :=
  let W : ℕ := primorial (frameDenom d)
  let a : ℕ := intExp d b
  let sumTerm : PolyList ℕ := (List.range (b + 2)).flatMap fun i =>
    (PolyList.pow (.var i) a).smul ((W ^ i : ℕ) : ℤ)
  PolyList.sub (.var (b + 2)) sumTerm

/-- A single cofactor identity checks divisibility by all the multipliers. -/
def coprimeCheckPoly (b : ℕ) : PolyList ℕ :=
  PolyList.sub (PolyList.mul (.var (b + 1)) (commonFactor b))
    ((List.range b).flatMap (clearedVar b))

/-- Homogenization of the target after division by the individual multipliers. -/
def clearedTargetPoly (b g : ℕ) (P : PolyList ℕ) : PolyList ℕ :=
  P.flatMap fun t =>
    PolyList.smul t.1 <| PolyList.mul (PolyList.pow (commonFactor b) (g - t.2.length))
      (PolyList.prod (t.2.map (clearedVar b)))

/-- Height parameter `H = 1 + ‖G_1‖_1 + ‖G_2‖_1 + ‖G_3‖_1`. -/
def arithHeight (d b g : ℕ) (P : PolyList ℕ) : ℕ :=
  1 + (intCheckPoly d b).coeffSum + (coprimeCheckPoly b).coeffSum +
    (clearedTargetPoly b g P).coeffSum


section Evaluation

variable {R : Type*} [CommRing R] {b g : ℕ} {y k : ℕ → R}

/-- Value of a multiplier at an arbitrary tuple. -/
theorem eval_multPoly (y : ℕ → R) (b i : ℕ) :
    (multPoly b i).eval y = 1 + (((i + 1) * b.factorial : ℕ) : R) * y b := by
  rw [multPoly, PolyList.eval_append, PolyList.eval_const, PolyList.eval_smul,
    PolyList.eval_var, Int.cast_one, Int.cast_natCast]

/-- The common denominator evaluates to the product of the multipliers. -/
theorem eval_commonFactor (y : ℕ → R) (b : ℕ) :
    (commonFactor b).eval y = ∏ i ∈ range b, (multPoly b i).eval y := by
  rw [commonFactor, PolyList.eval_prod, List.map_map, List.prod_map_range]; rfl

/-- Each cleared input contains all but its own multiplier. -/
theorem eval_clearedVar (y : ℕ → R) (b i : ℕ) :
    (clearedVar b i).eval y = y i * ∏ j ∈ (range b).erase i, (multPoly b j).eval y := by
  rw [clearedVar, PolyList.eval_mul, PolyList.eval_var, PolyList.eval_prod, List.map_map,
    List.prod_map_range, ← prod_ite_eq_prod_erase]
  refine congrArg (y i * ·) (prod_congr rfl fun j _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs <;> simp

/-- Multiples of the individual denominators give a common factor in every cleared input. -/
theorem eval_clearedVar_of_mul (h : ∀ i < b, y i = (multPoly b i).eval y * k i)
    {i : ℕ} (hi : i < b) : (clearedVar b i).eval y = k i * (commonFactor b).eval y := by
  rw [eval_clearedVar, h i hi, eval_commonFactor,
    ← mul_prod_erase (range b) (fun j => (multPoly b j).eval y) (mem_range.mpr hi)]
  ring

/-- Evaluation of the weighted power check, before any integrality assumption. -/
theorem eval_intCheckPoly (y : ℕ → R) (d b : ℕ) :
    (intCheckPoly d b).eval y = y (b + 2) -
      ∑ i ∈ range (b + 2), (primorial (frameDenom d) : R) ^ i * y i ^ intExp d b := by
  rw [intCheckPoly, PolyList.eval_sub, PolyList.eval_var, PolyList.eval_flatMap,
    List.sum_map_range]
  simp only [PolyList.eval_smul, PolyList.eval_pow, PolyList.eval_var,
    Int.cast_pow, Int.cast_natCast, Nat.cast_pow]

/-- Evaluation of the cofactor check. -/
theorem eval_coprimeCheckPoly (y : ℕ → R) (b : ℕ) :
    (coprimeCheckPoly b).eval y = y (b + 1) * (commonFactor b).eval y -
      ∑ i ∈ range b, (clearedVar b i).eval y := by
  rw [coprimeCheckPoly, PolyList.eval_sub, PolyList.eval_mul, PolyList.eval_var,
    PolyList.eval_flatMap, List.sum_map_range]

/-- Homogenization multiplies the value at the quotients by the same power for every term. -/
theorem eval_clearedTargetPoly_of_mul {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b})
    (hg : P.degree ≤ g) (h : ∀ i < b, y i = (multPoly b i).eval y * k i) :
    (clearedTargetPoly b g P).eval y = (commonFactor b).eval y ^ g * P.eval k := by
  set M := (commonFactor b).eval y
  have hprod : ∀ l : List ℕ, (∀ i ∈ l, i < b) →
      (PolyList.prod (l.map (clearedVar b))).eval y = (l.map k).prod * M ^ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons, PolyList.prod_cons, PolyList.eval_mul,
        eval_clearedVar_of_mul h hl.1, ih hl.2, List.map_cons, List.prod_cons,
        List.length_cons, pow_succ]
      unfold M; ring
  rw [clearedTargetPoly, PolyList.eval_flatMap, PolyList.eval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hlen := PolyList.degree_le_iff.mp hg t ht
  rw [PolyList.eval_smul, PolyList.eval_mul, PolyList.eval_pow, hprod t.2 (hP t ht)]
  have hpow : M ^ (g - t.2.length) * M ^ t.2.length = M ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  change (t.1 : R) * (M ^ (g - t.2.length) * ((t.2.map k).prod * M ^ t.2.length)) = _
  rw [← hpow]
  ring

end Evaluation

/-- The difference of two multipliers is a multiple of the common factorial step.
Its other factor divides the step, so the two multipliers are coprime. -/
theorem pairwise_coprime_multPoly (b : ℕ) (y : ℕ → ℤ) :
    Set.Pairwise ↑(range b) (fun i j => IsCoprime ((multPoly b i).eval y)
      ((multPoly b j).eval y)) := by
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  let A := (b.factorial : ℤ) * y b
  have hA : IsCoprime ((multPoly b i).eval y) A := by
    rw [eval_multPoly, Nat.cast_mul, mul_assoc]
    exact isCoprime_one_left.add_mul_right_left _
  have hd : (j : ℤ) - i ∣ A := by
    refine dvd_mul_of_dvd_left ?_ _
    rw [← Int.natAbs_dvd, Int.natCast_dvd_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr (by omega)) (by omega)
  have hdiff : (multPoly b j).eval y = ((j : ℤ) - i) * A + (multPoly b i).eval y := by
    rw [eval_multPoly, eval_multPoly]; unfold A; push_cast; ring
  rw [hdiff, ← one_mul ((multPoly b i).eval y)]
  simpa only [one_mul] using
    ((hA.of_isCoprime_of_dvd_right hd).mul_right hA).add_mul_right_right 1

end Percolation.Lattice.UniformFlag
