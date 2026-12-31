/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Bond.RationalResiduals
public import Percolation.Undecidability.Syntax.Accept
public import Percolation.Undecidability.Syntax.Zeros

/-!
# Clearing the strict polynomial test on the serial face

Reflecting the arguments of the residue product gives all downward shifts. Substitution
uses a common denominator, so the degree bound does not depend on the number of monomials.
Multiplying the final numerator by its denominator preserves the sign without any choice
of denominator signs. The two reference masses exclude the boundary. See `GUIDE.md` §10.
-/

@[expose] public section

open Finset PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondChain

open WordCode

noncomputable section

local notation "Form" => RatForm (Setoid (Fin 8))

/-! ### Downward residue shifts -/

/-- Product over the downward shifts `Q(Dx - a)` for all nine-digit residue vectors `a`. -/
@[irreducible, no_expose]
def shiftedProductPoly (D : ℕ) (Q : PolyList ℕ) : PolyList ℕ :=
  let neg := fun i : ℕ => (PolyList.var i).smul (-1)
  (PolyList.residueProd D 9 (Q.subst neg)).subst neg

/-- Reflect both the input and the variables of the ordinary residue product. -/
theorem shiftedProductPoly_def (D : ℕ) (Q : PolyList ℕ) :
    shiftedProductPoly D Q =
      let neg := fun i : ℕ => (PolyList.var i).smul (-1)
      (PolyList.residueProd D 9 (Q.subst neg)).subst neg := by
  rw [shiftedProductPoly]

/-- The downward residue product is primitive recursive for a fixed modulus. -/
theorem primrec_shiftedProductPoly (D : ℕ) : Primrec (shiftedProductPoly D) := by
  rw [show shiftedProductPoly D = _ from funext (shiftedProductPoly_def D)]
  primrec

/-- Support, degree and value of the shifted product. The modulus remains symbolic. -/
theorem shiftedProductPoly_spec (D : ℕ) (Q : PolyList ℕ) (hQ : Q.UsesOnly {i | i < 9}) :
    (shiftedProductPoly D Q).UsesOnly {i | i < 9} ∧
    (shiftedProductPoly D Q).degree ≤ D ^ 9 * Q.degree ∧
    ∀ x : ℕ → ℝ,
      (shiftedProductPoly D Q).eval x =
        ∏ a : Fin 9 → Fin D, Q.eval fun i =>
          if hi : i < 9 then (D : ℝ) * x i - ((a ⟨i, hi⟩ : ℕ) : ℝ) else 0 := by
  let neg := fun i : ℕ => (PolyList.var i).smul (-1)
  have hdeg (P : PolyList ℕ) : (P.subst neg).degree ≤ P.degree :=
    (PolyList.degree_subst_le (n := 1) (fun _ => by simp [neg]) P).trans_eq (mul_one _)
  have hu (i : ℕ) (hi : i ∈ {j | j < 9}) : (neg i).UsesOnly {j | j < 9} :=
    (PolyList.usesOnly_var hi).smul _
  rw [shiftedProductPoly_def]
  refine ⟨((hQ.subst hu).residueProd D 9).subst hu, (hdeg _).trans
    ((PolyList.degree_residueProd_le _ _ _).trans (Nat.mul_le_mul_left _ (hdeg Q))), ?_⟩
  intro x
  rw [PolyList.eval_subst, PolyList.eval_residueProd, ← finFunctionFinEquiv.symm.prod_comp,
    Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [PolyList.eval_subst]
  refine hQ.eval_congr fun i (hi : i < 9) => ?_
  rw [dite_eq_left hi, finFunctionFinEquiv_symm_apply_eq_digit]
  simp only [PolyList.eval_smul, PolyList.eval_var, Int.cast_neg, Int.cast_one, neg_one_mul,
    mul_neg, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm]

/-! ### A single rational margin -/

/-- The nine parameter forms as a list lookup, with zero outside the nine coordinates. -/
def nineMAt (i : ℕ) : Form := (List.ofFn nineMRat).getD i 0

/-- Reading an in-range coordinate returns the corresponding parameter. -/
theorem nineMAt_of_lt {i : ℕ} (hi : i < 9) : nineMAt i = nineMRat ⟨i, hi⟩ := by
  rw [nineMAt, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]

/-- The rational margin is the fourth power of the tolerance minus the squared equation
and the sum of all squared residuals. Here `d` bounds the shifted degree and `p` is the
tolerance exponent. -/
def faceMargin (d p H : ℕ) (P : PolyList ℕ) : Form :=
  let scale : Form := RatForm.const ((H * (1 + P.coeffSum) : ℕ) : ℚ)
  ((nineSRat / scale) ^ p) ^ 4 - (PolyList.comp 9 d P nineMAt) ^ 2 - sumSquares nineTestRatList

/-- The margin has a bound on the degree independent of the scale factor and coefficients. -/
theorem degree_faceMargin_le {d : ℕ} (p H : ℕ) {P : PolyList ℕ}
    (hu : P.UsesOnly {i | i < 9}) (hd : P.degree ≤ d) :
    (faceMargin d p H P).degree ≤
      4 * (p * nineSRat.degree) + 2 * ((d + 1) * ((List.range 9).map fun i =>
        (nineMAt i).degree).sum) + (sumSquares nineTestRatList).degree := by
  have hdiv (c : ℚ) : (nineSRat / RatForm.const c).degree ≤ nineSRat.degree := by
    simpa only [RatForm.degree_const, mul_zero, add_zero] using
      RatForm.degree_div_le nineSRat (RatForm.const c)
  refine (RatForm.degree_sub_le _ _).trans (add_le_add ?_ le_rfl)
  refine (RatForm.degree_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (RatForm.degree_pow_le _ _).trans (Nat.mul_le_mul_left _
      ((RatForm.degree_pow_le _ _).trans (Nat.mul_le_mul_left _ (hdiv _))))
  · exact (RatForm.degree_pow_le _ _).trans (Nat.mul_le_mul_left _
      (PolyList.degree_comp_le hu hd))

/-- Evaluation on the open part of the simplex gives the real margin. -/
theorem eval_faceMargin {d : ℕ} (p : ℕ) {H : ℕ} (hH : 1 ≤ H) {P : PolyList ℕ}
    (hu : P.UsesOnly {i | i < 9}) (hd : P.degree ≤ d) {μ : Setoid (Fin 8) → ℝ}
    (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ) (hO : 0 < massO μ) :
    (faceMargin d p H P).eval μ =
      ((nineSRat.eval μ / ((H * (1 + P.coeffSum) : ℕ) : ℝ)) ^ p) ^ 4 -
        (P.eval fun i => if hi : i < 9 then (nineMRat ⟨i, hi⟩).eval μ else 0) ^ 2 -
        (nineTestRatList.map fun r => (r.eval μ) ^ 2).sum := by
  have hm : ∀ i < 9, (nineMAt i).Defined μ := by
    intro i hi
    rw [nineMAt_of_lt hi]
    exact (nineMRat_spec hμS hA hO _).1
  have he : P.eval (fun i => (nineMAt i).eval μ) =
      P.eval (fun i => if hi : i < 9 then (nineMRat ⟨i, hi⟩).eval μ else 0) := by
    refine hu.eval_congr fun i (hi : i < 9) => ?_
    rw [nineMAt_of_lt hi, dite_eq_left hi]
  have ht := (nineTestRatList_spec hμS hA hO).1
  have hs := (nineSRat_spec hμS hA).1
  have hscale : (nineSRat / RatForm.const ((H * (1 + P.coeffSum) : ℕ) : ℚ)).Defined μ := by
    refine RatForm.defined_div.2 ⟨hs, RatForm.defined_const _, ?_⟩
    rw [RatForm.eval_const, Rat.cast_natCast]
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos hH (Nat.add_pos_left Nat.one_pos _)).ne'
  have hy := (hscale.pow p).pow 4
  have hq := ((PolyList.defined_comp (Q := P) (g := d)).2 hm).pow 2
  rw [faceMargin, RatForm.eval_sub (RatForm.defined_sub.2 ⟨hy, hq⟩) (defined_sumSquares.2 ht),
    RatForm.eval_sub hy hq, RatForm.eval_pow, RatForm.eval_pow, RatForm.eval_div,
    RatForm.eval_const, Rat.cast_natCast, RatForm.eval_pow, PolyList.eval_comp hu hd hm, he,
    eval_sumSquares ht]

private theorem primrec_faceMargin (d p H : ℕ) : Primrec (faceMargin d p H) := by
  have hM : Primrec nineMAt :=
    (Primrec.list_getD 0).comp (Primrec.const (List.ofFn nineMRat)) Primrec.id
  have hcomp : Primrec fun P : PolyList ℕ => PolyList.comp 9 d P nineMAt :=
    PolyList.primrec_comp (q := fun _ => nineMAt) (Primrec.const _) (Primrec.const _)
      Primrec.id (hM.comp Primrec.snd)
  unfold faceMargin
  primrec

/-! ### Clearing the sign test -/

/-- An integer polynomial for strict positivity of the margin. Multiply its numerator and
its denominator together and gate the product by the two reference masses. -/
@[irreducible, no_expose]
def clearFacePosPoly (g H : ℕ) (Q : PolyList ℕ) : PolyList (Setoid (Fin 8)) :=
  let d := wordCodeDenom ^ 9 * g
  let R := faceMargin d (72 * (d + 4 * 8 + 30)) H (shiftedProductPoly wordCodeDenom Q)
  ((PolyList.var anchorPairPart).mul (.var ⊥)).mul (R.num.mul R.den)

/-- The defining equation with the degree and the tolerance exponent left symbolic. -/
theorem clearFacePosPoly_def (g H : ℕ) (Q : PolyList ℕ) :
    clearFacePosPoly g H Q =
      let d := wordCodeDenom ^ 9 * g
      let R := faceMargin d (72 * (d + 4 * 8 + 30)) H (shiftedProductPoly wordCodeDenom Q)
      ((PolyList.var anchorPairPart).mul (.var ⊥)).mul (R.num.mul R.den) := by
  rw [clearFacePosPoly]

/-- Uniform degree bound for the cleared test, depending only on the input degree bound. -/
def clearFacePosDeg (g : ℕ) : ℕ :=
  let d := wordCodeDenom ^ 9 * g
  let p := 72 * (d + 4 * 8 + 30)
  2 + 2 * (4 * (p * nineSRat.degree) +
    2 * ((d + 1) * ((List.range 9).map fun i => (nineMAt i).degree).sum) +
    (sumSquares nineTestRatList).degree)

/-- For fixed degree bound and scale factor, clearing is primitive recursive in the input. -/
theorem primrec_clearFacePosPoly (g H : ℕ) : Primrec (clearFacePosPoly g H) := by
  let d := wordCodeDenom ^ 9 * g
  have hR := (primrec_faceMargin d (72 * (d + 4 * 8 + 30)) H).comp
    (primrec_shiftedProductPoly wordCodeDenom)
  rw [show clearFacePosPoly g H = _ from funext (clearFacePosPoly_def g H)]
  exact PolyList.primrec_mul (Primrec.const _) (PolyList.primrec_mul
    (RatForm.primrec_num hR) (RatForm.primrec_den hR))

private theorem sign_test (R : Form) {μ : Setoid (Fin 8) → ℝ}
    (hμS : μ ∈ simplex (Setoid (Fin 8))) :
    0 < massA μ * massO μ * (R.num.eval μ * R.den.eval μ) ↔
      0 < massA μ ∧ 0 < massO μ ∧ 0 < R.eval μ := by
  have ha : 0 ≤ massA μ := hμS.1 _
  have ho : 0 ≤ massO μ := hμS.1 _
  rw [RatForm.eval_def, div_pos_iff, mul_pos_iff, mul_pos_iff, mul_pos_iff]
  simp only [not_lt_of_ge ha, not_lt_of_ge ho, not_lt_of_ge (mul_nonneg ha ho),
    false_and, or_false, and_assoc]

/-- Degree, vanishing on the discrete-mass boundary, and the exact strict sign criterion
for the cleared equation. -/
theorem clearFacePosPoly_spec {g H : ℕ} (hH : 1 ≤ H) {Q : PolyList ℕ}
    (hU : Q.UsesOnly {i | i < 9}) (hdeg : Q.degree ≤ g) :
    (clearFacePosPoly g H Q).degree ≤ clearFacePosDeg g ∧
    (∀ μ ∈ simplex (Setoid (Fin 8)), μ ⊥ = 0 → (clearFacePosPoly g H Q).eval μ = 0) ∧
    (∀ μ ∈ simplex (Setoid (Fin 8)), 0 < (clearFacePosPoly g H Q).eval μ ↔
      0 < massA μ ∧ 0 < massO μ ∧
      let d : ℕ := wordCodeDenom ^ 9 * g
      let pExp : ℕ := 72 * (d + 4 * 8 + 30)
      let PQ := shiftedProductPoly wordCodeDenom Q
      let BQ : ℕ := 1 + PQ.coeffSum
      let y : ℝ := (nineSRat.eval μ / ((H * BQ : ℕ) : ℝ)) ^ pExp
      0 < y ^ 4 -
        (PQ.eval fun i => if hi : i < 9 then (nineMRat ⟨i, hi⟩).eval μ else 0) ^ 2 -
        (nineTestRatList.map fun r => (r.eval μ) ^ 2).sum) := by
  let d := wordCodeDenom ^ 9 * g
  let p := 72 * (d + 4 * 8 + 30)
  let P := shiftedProductPoly wordCodeDenom Q
  let R := faceMargin d p H P
  obtain ⟨hu, hP, _⟩ := shiftedProductPoly_spec wordCodeDenom Q hU
  have hd : P.degree ≤ d := hP.trans (Nat.mul_le_mul_left _ hdeg)
  rw [clearFacePosPoly_def]
  refine ⟨?_, ?_, ?_⟩
  · have hb := degree_faceMargin_le p H hu hd
    have ha : ((PolyList.var anchorPairPart).mul (.var (⊥ : Setoid (Fin 8)))).degree ≤ 2 :=
      (PolyList.degree_mul_le _ _).trans (by simp)
    dsimp only [clearFacePosDeg]
    rw [two_mul]
    exact (PolyList.degree_mul_le _ _).trans (add_le_add ha ((PolyList.degree_mul_le _ _).trans
      (add_le_add (R.num_degree_le.trans hb) (R.den_degree_le.trans hb))))
  · intro μ _ hbot
    rw [PolyList.eval_mul, PolyList.eval_mul, PolyList.eval_var, PolyList.eval_var, hbot,
      mul_zero, zero_mul]
  · intro μ hμS
    rw [PolyList.eval_mul, PolyList.eval_mul, PolyList.eval_var, PolyList.eval_var,
      PolyList.eval_mul]
    change 0 < massA μ * massO μ * (R.num.eval μ * R.den.eval μ) ↔ _
    rw [sign_test R hμS]
    refine and_congr_right fun hA => and_congr_right fun hO => ?_
    rw [eval_faceMargin p hH hu hd hμS hA hO]

end

end Percolation.BondChain
