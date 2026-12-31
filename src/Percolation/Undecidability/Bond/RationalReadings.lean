/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.Defs
public import Percolation.Undecidability.Syntax.RatForm.Complexity
public import Percolation.Undecidability.Syntax.LawProbPoly

/-!
# Rational readings of an eight-terminal law

Event probabilities are linear polynomials. Dividing them by powers of the two reference
masses gives the weak and screened rows. The screen ratio and eight successive splits
then give the scale and nine parameters of the word test. See `GUIDE.md` §10.
-/

@[expose] public section

open Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation.BondChain

noncomputable section

local notation "Form" => RatForm (Setoid (Fin 8))

variable {μ : Setoid (Fin 8) → ℝ}

/-- The event mass as a fraction with denominator one. -/
def eventRat (E : Set (Setoid (Fin 8))) : Form := ⟨lawProbPoly E, .const 1⟩

/-- Event masses have no exceptional points. -/
@[simp] theorem defined_eventRat (E : Set (Setoid (Fin 8))) : (eventRat E).Defined μ := by
  simp [RatForm.Defined, eventRat]

/-- Evaluation recovers the mass of the event. -/
@[simp] theorem eval_eventRat (E : Set (Setoid (Fin 8))) : (eventRat E).eval μ = lawProb μ E := by
  simp [RatForm.eval, eventRat]

/-- The ratio of the discrete mass to the isolated anchor-pair mass. -/
def ratioRhoRat : Form := RatForm.var ⊥ / RatForm.var anchorPairPart

/-- A positive anchor-pair mass suffices to define the ratio. -/
theorem defined_ratioRhoRat (hA : 0 < massA μ) : ratioRhoRat.Defined μ := by
  simp [ratioRhoRat, show μ anchorPairPart ≠ 0 from hA.ne']

/-- Value of the mass ratio. -/
@[simp] theorem eval_ratioRhoRat : ratioRhoRat.eval μ = ratioRho μ := by
  simp [ratioRhoRat, ratioRho, massO, massA]

/-- Fourth power of the mass ratio, the weak-probe scale. -/
def scaleHRat : Form := ratioRhoRat ^ 4

/-- A positive anchor-pair mass also suffices to define the weak scale. -/
theorem defined_scaleHRat (hA : 0 < massA μ) : scaleHRat.Defined μ :=
  (defined_ratioRhoRat hA).pow 4

/-- Value of the weak scale. -/
@[simp] theorem eval_scaleHRat : scaleHRat.eval μ = scaleH μ := by
  rw [scaleHRat, RatForm.eval_pow, eval_ratioRhoRat, scaleH_def]

/-- Loss under conditioning on the other terminals being separate. -/
def weakLossRat (i : Fin 4) : Form :=
  let G := probeHitEvent (weakProbe i)
  let E := sepOtherEvent (weakProbe i)
  (eventRat G - eventRat (G ∩ E) / eventRat E) / (ratioRhoRat * scaleHRat)

/-- The conditioning event contains the discrete partition, so the loss is defined. -/
theorem weakLossRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) (i : Fin 4) :
    (weakLossRat i).Defined μ ∧ (weakLossRat i).eval μ = weakLoss μ i := by
  have he : lawProb μ (sepOtherEvent (weakProbe i)) ≠ 0 :=
    (hO.trans_le (massO_le_sepOtherProb hμS.1 i)).ne'
  simp [weakLossRat, weakLoss, probeHitProb, hitAndSepOtherProb, sepOtherProb, he,
    defined_ratioRhoRat hA, defined_scaleHRat hA, (ratioRho_pos hA hO).ne', (scaleH_pos hA hO).ne']

/-! ### Rows normalized by the order of a break and the number of weak probes -/

private def rowRat (E : Set (Setoid (Fin 8))) (b n : ℕ) : Form :=
  eventRat E / (RatForm.var ⊥ * ratioRhoRat ^ b * scaleHRat ^ n)

private theorem rowRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ)
    (E : Set (Setoid (Fin 8))) (b n : ℕ) :
    (rowRat E b n).Defined μ ∧
    (rowRat E b n).eval μ = lawProb μ E / (massO μ * ratioRho μ ^ b * scaleH μ ^ n) := by
  refine ⟨RatForm.defined_div.2 ⟨defined_eventRat E, RatForm.defined_mul.2
    ⟨RatForm.defined_mul.2 ⟨RatForm.defined_var _, (defined_ratioRhoRat hA).pow b⟩,
      (defined_scaleHRat hA).pow n⟩, ?_⟩, ?_⟩
  · rw [RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_var, RatForm.eval_pow,
      RatForm.eval_pow, eval_ratioRhoRat, eval_scaleHRat]
    exact mul_ne_zero (mul_ne_zero hO.ne' (pow_ne_zero _ (ratioRho_pos hA hO).ne'))
      (pow_ne_zero _ (scaleH_pos hA hO).ne')
  · simp [rowRat, massO]

/-- Oriented one-break row with left and right weak-probe sets `L` and `R`. -/
@[no_expose] def orientedRowRat (L R : Finset (Fin 4)) : Form :=
  rowRat (orientedEvent L R) 0 (L.card + R.card)

/-- Evaluation of an oriented one-break row. -/
theorem orientedRowRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ) (L R : Finset (Fin 4)) :
    (orientedRowRat L R).Defined μ ∧ (orientedRowRat L R).eval μ = orientedRow μ L R := by
  simpa only [orientedRowRat, orientedRow, pow_zero, mul_one] using
    rowRat_spec hA hO (orientedEvent L R) 0 (L.card + R.card)

/-- One-break row with all selected probes on the left. -/
def leftRowRat (B : Finset (Fin 4)) : Form := orientedRowRat B ∅

/-- Evaluation of the all-left row. -/
theorem leftRowRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ) (B : Finset (Fin 4)) :
    (leftRowRat B).Defined μ ∧ (leftRowRat B).eval μ = leftRow μ B :=
  orientedRowRat_spec hA hO B ∅

/-- Two-break row with a specified middle block. -/
@[no_expose] def middleRowRat (B : Finset (Fin 4)) : Form := rowRat (middleEvent B) 1 B.card

/-- Evaluation of the middle-block row. -/
theorem middleRowRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ) (B : Finset (Fin 4)) :
    (middleRowRat B).Defined μ ∧ (middleRowRat B).eval μ = middleRow μ B := by
  simpa only [middleRowRat, middleRow, pow_one] using rowRat_spec hA hO (middleEvent B) 1 B.card

private def missRat (i : Fin 6) : Form := eventRat (probeHitEvent i)ᶜ

@[simp] private theorem defined_missRat (i : Fin 6) : (missRat i).Defined μ := by
  simp [missRat]

private theorem eval_missRat (hμS : μ ∈ simplex (Setoid (Fin 8))) (i : Fin 6) :
    (missRat i).eval μ = probeMissProb μ i := by
  rw [missRat, eval_eventRat, probeMissProb, probeHitProb, eq_sub_iff_add_eq, add_comm,
    ← lawProb_union μ disjoint_compl_right, Set.union_compl_self, lawProb_univ, hμS.2]

private def bilinRat (h q u u' v v' : Form) : Form :=
  ((1 - q) / h) * u * v - q * (u' * v + u * v' + h * u' * v')

private theorem bilinRat_spec {h q u u' v v' : Form} (hh : h.Defined μ) (hp : 0 < h.eval μ)
    (hq : q.Defined μ) (hu : u.Defined μ) (hu' : u'.Defined μ) (hv : v.Defined μ)
    (hv' : v'.Defined μ) :
    (bilinRat h q u u' v v').Defined μ ∧ (bilinRat h q u u' v v').eval μ =
      screenBilin (h.eval μ) (q.eval μ) (u.eval μ) (u'.eval μ) (v.eval μ) (v'.eval μ) := by
  simp [bilinRat, screenBilin, hh, hp.ne', hq, hu, hu', hv, hv']

private def correctionRat (j : Fin 4) (B K : Finset (Fin 4)) (T : Finset (Fin 2)) : Form :=
  (-1 : Form) ^ T.card * (T.toList.map fun s => missRat (screenProbe s)).prod *
    bilinRat scaleHRat (missRat (weakProbe j))
      (rowRat (screenArmLeftEvent B T none) 0 B.card)
      (rowRat (screenArmLeftEvent B T (some j)) 0 (B.card + 1))
      (rowRat (screenArmRightEvent K T none) 0 K.card)
      (rowRat (screenArmRightEvent K T (some j)) 0 (K.card + 1))

private theorem correctionRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) (j : Fin 4) (B K : Finset (Fin 4)) (T : Finset (Fin 2)) :
    (correctionRat j B K T).Defined μ ∧ (correctionRat j B K T).eval μ =
      (-1 : ℝ) ^ T.card * (∏ s ∈ T, probeMissProb μ (screenProbe s)) *
        screenBilin (scaleH μ) (probeMissProb μ (weakProbe j))
          (screenArmLeft μ B T) (screenArmLeftPrime μ j B T)
          (screenArmRight μ K T) (screenArmRightPrime μ j K T) := by
  have u := rowRat_spec hA hO (screenArmLeftEvent B T none) 0 B.card
  have u' := rowRat_spec hA hO (screenArmLeftEvent B T (some j)) 0 (B.card + 1)
  have v := rowRat_spec hA hO (screenArmRightEvent K T none) 0 K.card
  have v' := rowRat_spec hA hO (screenArmRightEvent K T (some j)) 0 (K.card + 1)
  have hb := bilinRat_spec (defined_scaleHRat hA) (by rw [eval_scaleHRat]; exact scaleH_pos hA hO)
    (defined_missRat (weakProbe j)) u.1 u'.1 v.1 v'.1
  refine ⟨RatForm.defined_mul.2 ⟨RatForm.defined_mul.2 ⟨?_, ?_⟩, hb.1⟩, ?_⟩
  · exact (RatForm.defined_neg.2 RatForm.defined_one).pow _
  · exact RatForm.defined_list_prod.2 (List.forall_mem_map.2 fun _ _ => defined_missRat _)
  · simp only [correctionRat, RatForm.eval_mul, RatForm.eval_pow, RatForm.eval_neg,
      RatForm.eval_one, RatForm.eval_list_prod, List.map_map, Function.comp_def,
      eval_missRat hμS,
      Finset.prod_map_toList, hb.2, eval_scaleHRat, u.2, u'.2, v.2, v'.2, pow_zero, mul_one,
      screenArmLeft, screenArmLeftPrime, screenArmRight, screenArmRightPrime]

/-- The screened row: the forward term plus the alternating sum over the two screens. -/
@[no_expose] def screenRowRat (j : Fin 4) (B K : Finset (Fin 4)) : Form :=
  rowRat (screenForwardEvent j B K) 1 (B.card + K.card + 1) +
    ((univ : Finset (Finset (Fin 2))).toList.map (correctionRat j B K)).sum

/-- Evaluation commutes with the screen correction and the sum over screen subsets. -/
theorem screenRowRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) (j : Fin 4) (B K : Finset (Fin 4)) :
    (screenRowRat j B K).Defined μ ∧ (screenRowRat j B K).eval μ = screenRow μ j B K := by
  have hf := rowRat_spec hA hO (screenForwardEvent j B K) 1 (B.card + K.card + 1)
  have hc := correctionRat_spec hμS hA hO j B K
  have hd : ∀ r ∈ (univ : Finset (Finset (Fin 2))).toList.map (correctionRat j B K),
      r.Defined μ := List.forall_mem_map.2 fun T _ => (hc T).1
  have hs := RatForm.defined_list_sum.2 hd
  refine ⟨RatForm.defined_add.2 ⟨hf.1, hs⟩, ?_⟩
  rw [screenRowRat, RatForm.eval_add hf.1 hs, hf.2, pow_one, RatForm.eval_list_sum hd,
    List.map_map, Finset.sum_map_toList, screenRow, screenForward]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun T _ => (hc T).2)

/-- Difference of the two diagonal and two off-diagonal screened rows. -/
def contrastRowRat (j i l : Fin 4) : Form :=
  screenRowRat j {i} {i} + screenRowRat j {l} {l} -
    screenRowRat j {i} {l} - screenRowRat j {l} {i}

/-- Evaluation of the screen contrast. -/
theorem contrastRowRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) (j i l : Fin 4) :
    (contrastRowRat j i l).Defined μ ∧ (contrastRowRat j i l).eval μ = contrastRow μ j i l := by
  have hd := fun B K => (screenRowRat_spec hμS hA hO j B K).1
  have he := fun B K => (screenRowRat_spec hμS hA hO j B K).2
  simp [contrastRowRat, contrastRow, hd, he]

/-! ### Scale and stick-breaking parameters -/

/-- Mesh parameter from the two screen miss probabilities. -/
@[no_expose] def nineSRat : Form :=
  missRat screenProbeC / (missRat screenProbeC + missRat screenProbeD) /
    (RatForm.const 9 * RatForm.const 76)

/-- Both screen miss probabilities dominate the anchor-pair mass. In particular the mesh
is defined and strictly positive even without assuming a positive discrete mass. -/
theorem nineSRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ) :
    nineSRat.Defined μ ∧ 0 < nineSRat.eval μ ∧ nineSRat.eval μ = auxV μ / (9 * 76) := by
  have hp (i) := hA.trans_le (massA_le_probeMissProb hμS.1 hμS.2 i)
  have hsum := add_pos (hp screenProbeC) (hp screenProbeD)
  have hv : 0 < auxV μ := div_pos (hp screenProbeC) hsum
  have he : nineSRat.eval μ = auxV μ / (9 * 76) := by
    simp [nineSRat, auxV, eval_missRat hμS]
  refine ⟨?_, he.symm ▸ div_pos hv (by positivity), he⟩
  simp [nineSRat, eval_missRat hμS, hsum.ne']

private def splitRat (i : Fin 8) : Form :=
  if hi : i.val < 4 then
    let j : Fin 4 := ⟨i.val, hi⟩
    let d := eventRat (probeHitEvent (weakProbe j)) / scaleHRat - 1
    d ^ 2 / (d ^ 2 + ratioRhoRat)
  else
    let j : Fin 4 := ⟨i.val - 4, by omega⟩
    let d := orientedRowRat {j} ∅ - orientedRowRat ∅ {j}
    d ^ 2 / (d ^ 2 + RatForm.const 4 * ratioRhoRat)

private theorem splitRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ) (i : Fin 8) :
    (splitRat i).Defined μ ∧ (splitRat i).eval μ = auxU μ i := by
  have hr := ratioRho_pos hA hO
  have hh := scaleH_pos hA hO
  rw [splitRat, auxU]
  split
  · have hp (x : ℝ) := (add_pos_of_nonneg_of_pos (sq_nonneg x) hr).ne'
    simp [probeHitProb, defined_scaleHRat hA, hh.ne', defined_ratioRhoRat hA, hp]
  · have hp (x : ℝ) := (add_pos_of_nonneg_of_pos (sq_nonneg x)
      (mul_pos (show (0 : ℝ) < 4 by positivity) hr)).ne'
    have hd := fun L R => (orientedRowRat_spec hA hO L R).1
    have he := fun L R => (orientedRowRat_spec hA hO L R).2
    simp [hd, he, defined_ratioRhoRat hA, hp]

/-- The first eight weights take the indicated fraction of what remains; the ninth takes
all that remains. -/
@[no_expose] def nineWRat (i : Fin 9) : Form :=
  (if hi : i.val < 8 then splitRat ⟨i.val, hi⟩ else 1) *
    ((List.range i.val).map fun l => if hl : l < 8 then 1 - splitRat ⟨l, hl⟩ else 1).prod

/-- The rational weights evaluate to the successive products of the unused fractions. -/
theorem nineWRat_spec (hA : 0 < massA μ) (hO : 0 < massO μ) (i : Fin 9) :
    (nineWRat i).Defined μ ∧
    (nineWRat i).eval μ =
      (if hi : i.val < 8 then auxU μ ⟨i.val, hi⟩ else 1) *
        ∏ l ∈ Finset.range i.val, if hl : l < 8 then 1 - auxU μ ⟨l, hl⟩ else 1 := by
  have hd := fun j => (splitRat_spec hA hO j).1
  have he := fun j => (splitRat_spec hA hO j).2
  rw [nineWRat]
  refine ⟨RatForm.defined_mul.2 ⟨?_, RatForm.defined_list_prod.2 ?_⟩, ?_⟩
  · split <;> simp [hd]
  · refine List.forall_mem_map.2 fun l _ => ?_
    split <;> simp [hd]
  · rw [RatForm.eval_mul, RatForm.eval_prod_range]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun l _ => ?_)
    · split <;> simp [he]
    · split <;> simp [hd, he]

/-- Real parameters obtained by apportioning the excess block count with the nine weights. -/
def nineMRat (i : Fin 9) : Form :=
  1 + (1 / (RatForm.const 76 * nineSRat) - RatForm.const 9) * nineWRat i

/-- The nine rational parameters evaluate to one plus their share of the excess. -/
theorem nineMRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) (i : Fin 9) :
    (nineMRat i).Defined μ ∧
    (nineMRat i).eval μ =
      1 + (1 / (76 * (auxV μ / (9 * 76))) - 9) * (nineWRat i).eval μ := by
  obtain ⟨hs, hp, he⟩ := nineSRat_spec hμS hA
  have hw := (nineWRat_spec hA hO i).1
  rw [← he]
  simp [nineMRat, hs, hp.ne', hw]

end

end Percolation.BondChain
