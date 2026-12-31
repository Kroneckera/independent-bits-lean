/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Bond.RationalReadings
public import Percolation.Undecidability.Syntax.Comp

/-!
# Rational residuals of the serial-face test

The residuals record the weak-probe constraints, midpoint moments and screen contrasts.
The last nine compare the word decoded from the screen moments with the parameters read
from the law. Evaluation preserves the order and multiplicities of the lists.
See `GUIDE.md` §10.
-/

@[expose] public section

open Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation.BondChain

open WordCode

noncomputable section

local notation "Form" => RatForm (Setoid (Fin 8))

variable {μ : Setoid (Fin 8) → ℝ}

private theorem append_spec {L R : List Form} {l r : List ℝ}
    (hl : (∀ a ∈ L, a.Defined μ) ∧ (L.map fun a => a.eval μ) = l)
    (hr : (∀ a ∈ R, a.Defined μ) ∧ (R.map fun a => a.eval μ) = r) :
    (∀ a ∈ L ++ R, a.Defined μ) ∧ ((L ++ R).map fun a => a.eval μ) = l ++ r :=
  ⟨List.forall_mem_append.2 ⟨hl.1, hr.1⟩, by rw [List.map_append, hl.2, hr.2]⟩

private theorem map_spec {ι : Type*} {L : List ι} {f : ι → Form} {g : ι → ℝ}
    (h : ∀ i, (f i).Defined μ ∧ (f i).eval μ = g i) :
    (∀ a ∈ L.map f, a.Defined μ) ∧ ((L.map f).map fun a => a.eval μ) = L.map g := by
  refine ⟨List.forall_mem_map.2 fun i _ => (h i).1, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left fun i _ => (h i).2

/-! ### Weak-probe constraints -/

/-- The reference ratio, single and paired hits, oriented rows, middle rows and losses,
in the order of `baseResidualList`. -/
def baseResidualRatList : List Form :=
  let ρ := ratioRhoRat
  let h := scaleHRat
  let hit := fun i => eventRat (probeHitEvent (weakProbe i)) / h
  let pairs := fun n => ((univ : Finset (Fin n)).product univ).filter (fun p => p.1 < p.2)
  [ρ / RatForm.var anchorPairPart ^ 100] ++
  ((univ : Finset (Fin 4)).toList.map fun i => hit i - 1) ++
  ((pairs 6).toList.map fun p => eventRat (exactPairEvent p.1 p.2) /
    (ρ ^ 2 * h ^ (weakWeight p.1 + weakWeight p.2))) ++
  ((univ : Finset (Fin 4)).toList.map fun i =>
    (orientedRowRat {i} ∅ + orientedRowRat ∅ {i} - hit i) ^ 2 / ρ) ++
  ((pairs 4).toList.map fun p =>
    orientedRowRat {p.1, p.2} ∅ + orientedRowRat {p.1} {p.2} +
      orientedRowRat {p.2} {p.1} + orientedRowRat ∅ {p.1, p.2} - 1) ++
  ((pairs 4).toList.map fun p =>
    leftRowRat {p.1, p.2} - leftRowRat {p.1} * leftRowRat {p.2} - middleRowRat {p.1, p.2}) ++
  ((univ : Finset (Fin 4)).toList.map fun i => weakLossRat i - screenRowRat i ∅ ∅)

/-- The base test is defined at positive reference masses and has the prescribed values. -/
theorem baseResidualRatList_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) :
    (∀ r ∈ baseResidualRatList, r.Defined μ) ∧
    (baseResidualRatList.map fun r => r.eval μ) = baseResidualList μ := by
  have hρ := defined_ratioRhoRat hA
  have hh := defined_scaleHRat hA
  have hr := (ratioRho_pos hA hO).ne'
  have hp := (scaleH_pos hA hO).ne'
  have hd := fun L R => (orientedRowRat_spec hA hO L R).1
  have he := fun L R => (orientedRowRat_spec hA hO L R).2
  rw [baseResidualRatList, baseResidualList]
  refine append_spec (append_spec (append_spec (append_spec (append_spec (append_spec
    ?_ (map_spec ?_)) (map_spec ?_)) (map_spec ?_)) (map_spec ?_)) (map_spec ?_)) (map_spec ?_)
  · simp [hρ, massA, show μ anchorPairPart ≠ 0 from hA.ne']
  · intro i
    simp [hh, hp, probeHitProb]
  · intro p
    have hs := hh.pow (weakWeight p.1 + weakWeight p.2)
    simp [hρ, hr, hs, pow_ne_zero _ hp, exactPairProb]
  · intro i
    simp [hd, he, hh, hp, hρ, hr, probeHitProb]
  · intro p
    simp [hd, he]
  · intro p
    have hl := fun B => (leftRowRat_spec hA hO B).1
    have hl' := fun B => (leftRowRat_spec hA hO B).2
    have hm := middleRowRat_spec hA hO {p.1, p.2}
    simp [hl, hl', hm.1, hm.2]
  · intro i
    have hl := weakLossRat_spec hμS hA hO i
    have hs := screenRowRat_spec hμS hA hO i ∅ ∅
    simp [hl.1, hl.2, hs.1, hs.2]

/-! ### The midpoint polynomials at a rational mesh -/

private def coeff (d i : ℕ) : ℚ :=
  if i = 0 then 1 / ((d : ℚ) + 1) else if i = 1 then -(d : ℚ) / 24
  else if i = 2 then 7 * d * ((d : ℚ) - 1) * ((d : ℚ) - 2) / 5760 else 0

private theorem cast_coeff (d i : ℕ) : (coeff d i : ℝ) = midpointCoeff d i := by
  simp [coeff, midpointCoeff, apply_ite Rat.cast]

private def momentRat (d : ℕ) (s : Form) : Form :=
  ((List.range (d / 2 + 1)).map fun i => RatForm.const (coeff d i) * s ^ (2 * i)).sum

private theorem momentRat_spec {s : Form} (hs : s.Defined μ) (d : ℕ) :
    (momentRat d s).Defined μ ∧ (momentRat d s).eval μ = midpointMoment d (s.eval μ) := by
  have ht (i : ℕ) : (RatForm.const (coeff d i) * s ^ (2 * i)).Defined μ :=
    RatForm.defined_mul.2 ⟨RatForm.defined_const _, hs.pow _⟩
  refine ⟨RatForm.defined_list_sum.2 (List.forall_mem_map.2 fun i _ => ht i), ?_⟩
  rw [momentRat, RatForm.eval_sum_range (fun i _ => ht i), midpointMoment]
  simp only [RatForm.eval_mul, RatForm.eval_const, cast_coeff, RatForm.eval_pow]

private def weightedRat (d : ℕ) (s : Form) : Form :=
  RatForm.const (1 / 2) * (momentRat (d + 2) s - s ^ 2 * momentRat d s / RatForm.const 4)

private theorem weightedRat_spec {s : Form} (hs : s.Defined μ) (d : ℕ) :
    (weightedRat d s).Defined μ ∧ (weightedRat d s).eval μ = midpointWeightedInc d (s.eval μ) := by
  have hd := fun n => (momentRat_spec hs n).1
  have he := fun n => (momentRat_spec hs n).2
  simp [weightedRat, midpointWeightedInc, hs, hd, he]

private def firstRat (s : Form) : Form := (1 - s ^ 2) / RatForm.const 6

private def thirdRat (s : Form) : Form :=
  (RatForm.const 3 - RatForm.const 5 * s ^ 2 + RatForm.const 2 * s ^ 4) / RatForm.const 60

private theorem firstRat_spec {s : Form} (hs : s.Defined μ) :
    (firstRat s).Defined μ ∧ (firstRat s).eval μ = targetD 1 (s.eval μ) := by
  simp [firstRat, targetD, hs]

private theorem thirdRat_spec {s : Form} (hs : s.Defined μ) :
    (thirdRat s).Defined μ ∧ (thirdRat s).eval μ = targetD 3 (s.eval μ) := by
  simp [thirdRat, targetD, hs]

/-- The weak-probe list extended by midpoint, contrast and total screen constraints. -/
@[no_expose] def colourWordRatList (s : Form) : List Form :=
  let triples := (univ : Finset (Fin 4)).product ((univ : Finset (Fin 4)).product univ)
  baseResidualRatList ++
  (((univ : Finset (Finset (Fin 4))).filter Finset.Nonempty).toList.map fun B =>
    leftRowRat B - momentRat B.card s) ++
  ((triples.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)).toList.map fun t =>
    middleRowRat {t.1, t.2.1, t.2.2} - thirdRat s) ++
  ((triples.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2)).toList.map fun t =>
    contrastRowRat t.1 t.2.1 t.2.2) ++
  [screenRowRat 0 ∅ ∅ - firstRat s,
   screenRowRat 1 ∅ ∅ + screenRowRat 2 ∅ ∅ + screenRowRat 3 ∅ ∅ -
     (RatForm.const 3 * firstRat s + s ^ 2 / RatForm.const 2 - s ^ 3 / RatForm.const 3)]

private theorem colourWordRatList_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) {s : Form} (hs : s.Defined μ) :
    (∀ r ∈ colourWordRatList s, r.Defined μ) ∧
    ((colourWordRatList s).map fun r => r.eval μ) = colourWordResiduals μ (s.eval μ) := by
  rw [colourWordRatList, colourWordResiduals, midpointResiduals]
  refine append_spec (append_spec (append_spec (append_spec (baseResidualRatList_spec hμS hA hO)
    (map_spec ?_)) (map_spec ?_)) (map_spec ?_)) ?_
  · intro B
    have hl := leftRowRat_spec hA hO B
    have hm := momentRat_spec hs B.card
    simp [hl.1, hl.2, hm.1, hm.2]
  · intro t
    have hm := middleRowRat_spec hA hO {t.1, t.2.1, t.2.2}
    have ht := thirdRat_spec hs
    simp [hm.1, hm.2, ht.1, ht.2]
  · exact fun t => contrastRowRat_spec hμS hA hO t.1 t.2.1 t.2.2
  · have hd := fun i => (screenRowRat_spec hμS hA hO i ∅ ∅).1
    have he := fun i => (screenRowRat_spec hμS hA hO i ∅ ∅).2
    have hf := firstRat_spec hs
    simp [hd, he, hs, hf.1, hf.2]

/-! ### Colour moments and the integer decoder -/

private def colourTermRat (s : Form) (j : Fin 4) (r d : ℕ) : Form :=
  RatForm.const (Nat.choose r d) * RatForm.const (-1 / 2) ^ (r - d) * (s ^ d)⁻¹ *
    (screenRowRat j (avoidSubset j d) ∅ - weightedRat d s)

private def colourMomentRat (s : Form) (j : Fin 4) (r : ℕ) : Form :=
  (RatForm.const 6 / s ^ 3) * ((List.range (r + 1)).map (colourTermRat s j r)).sum

private theorem colourMomentRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) {s : Form} (hs : s.Defined μ) (hp : 0 < s.eval μ) (j : Fin 4) (r : ℕ) :
    (colourMomentRat s j r).Defined μ ∧
    (colourMomentRat s j r).eval μ = netColourMoment μ (s.eval μ) j r := by
  have hd (d : ℕ) : (colourTermRat s j r d).Defined μ := by
    have hr := (screenRowRat_spec hμS hA hO j (avoidSubset j d) ∅).1
    have hc : (RatForm.const (-1 / 2) ^ (r - d) : Form).Defined μ :=
      (RatForm.defined_const _).pow _
    simp [colourTermRat, hc, hs.pow d, pow_ne_zero d hp.ne', hr, (weightedRat_spec hs d).1]
  refine ⟨RatForm.defined_mul.2 ⟨?_, RatForm.defined_list_sum.2
    (List.forall_mem_map.2 fun i _ => hd i)⟩, ?_⟩
  · simp [hs, hp.ne']
  · rw [colourMomentRat, RatForm.eval_mul, RatForm.eval_div, RatForm.eval_const,
      Rat.cast_ofNat, RatForm.eval_pow, RatForm.eval_sum_range (fun d _ => hd d), netColourMoment]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun d _ => ?_)
    have hr := screenRowRat_spec hμS hA hO j (avoidSubset j d) ∅
    have hw := weightedRat_spec hs d
    simp [colourTermRat, hr.1, hr.2, hw.1, hw.2, zpow_neg]

private def wordRat (s : Form) : Fin 9 → Form
  | ⟨0, _⟩ => 1 / s
  | ⟨1, _⟩ => colourMomentRat s 1 0
  | ⟨2, _⟩ => colourMomentRat s 1 1
  | ⟨3, _⟩ => colourMomentRat s 1 2
  | ⟨4, _⟩ => colourMomentRat s 1 3
  | ⟨5, _⟩ => colourMomentRat s 2 0
  | ⟨6, _⟩ => colourMomentRat s 2 1
  | ⟨7, _⟩ => colourMomentRat s 2 2
  | ⟨8, _⟩ => colourMomentRat s 2 3

private theorem wordRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) {s : Form} (hs : s.Defined μ) (hp : 0 < s.eval μ) (i : Fin 9) :
    (wordRat s i).Defined μ ∧ (wordRat s i).eval μ = netWordReadings μ (s.eval μ) i := by
  have h := colourMomentRat_spec hμS hA hO hs hp
  fin_cases i
  · simp [wordRat, netWordReadings, hs, hp.ne']
  all_goals exact h _ _

private def decodeRat (s : Form) (i : Fin 9) : Form :=
  PolyList.comp 9 8 ((wordCodeDecodeIntPoly i).relabel Fin.val)
    (fun j => if hj : j < 9 then wordRat s ⟨j, hj⟩ else 0) / RatForm.const wordCodeDenom

private theorem decodeRat_spec (hμS : μ ∈ simplex (Setoid (Fin 8))) (hA : 0 < massA μ)
    (hO : 0 < massO μ) {s : Form} (hs : s.Defined μ) (hp : 0 < s.eval μ) (i : Fin 9) :
    (decodeRat s i).Defined μ ∧
    (decodeRat s i).eval μ = wordCodeDecode (netWordReadings μ (s.eval μ)) i := by
  let P := wordCodeDecodeIntPoly i
  let q := fun j : ℕ => if hj : j < 9 then wordRat s ⟨j, hj⟩ else 0
  have hw := wordRat_spec hμS hA hO hs hp
  have hd : ∀ j < 9, (q j).Defined μ := by
    intro j hj
    rw [show q j = wordRat s ⟨j, hj⟩ from dite_eq_left hj]
    exact (hw _).1
  have hU : (P.relabel Fin.val).UsesOnly {j | j < 9} := by
    intro t ht j hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hj
    exact k.isLt
  have hdeg : (P.relabel Fin.val).degree ≤ 8 := by
    rw [PolyList.degree_relabel]
    exact degree_wordCodeDecodeIntPoly_le i
  have hq : (fun j => (q j).eval μ) ∘ Fin.val = netWordReadings μ (s.eval μ) := by
    funext j
    simp only [Function.comp_apply, q, dite_eq_left j.isLt, Fin.eta, (hw j).2]
  have hn : (wordCodeDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr wordCodeDenom_pos.ne'
  refine ⟨RatForm.defined_div.2 ⟨PolyList.defined_comp.2 hd, RatForm.defined_const _, ?_⟩, ?_⟩
  · rw [RatForm.eval_const, Rat.cast_natCast]
    exact hn
  · rw [decodeRat, RatForm.eval_div, PolyList.eval_comp hU hdeg hd, PolyList.eval_relabel,
      hq, eval_wordCodeDecodeIntPoly, RatForm.eval_const, Rat.cast_natCast,
      mul_div_cancel_left₀ _ hn]

/-- All residuals for the nine-parameter test, with mesh read from the screens. -/
@[no_expose] def nineTestRatList : List Form :=
  colourWordRatList nineSRat ++ (List.finRange 9).map fun i => decodeRat nineSRat i - nineMRat i

/-- The rational test evaluates to the colour-word residuals followed by the nine decoder
errors, with all denominators nonzero. -/
theorem nineTestRatList_spec (hμS : μ ∈ simplex (Setoid (Fin 8)))
    (hA : 0 < massA μ) (hO : 0 < massO μ) :
    (∀ r ∈ nineTestRatList, r.Defined μ) ∧
    (nineTestRatList.map fun r => r.eval μ) =
      colourWordResiduals μ (nineSRat.eval μ) ++ (List.finRange 9).map fun i =>
        wordCodeDecode (netWordReadings μ (nineSRat.eval μ)) i - (nineMRat i).eval μ := by
  obtain ⟨hs, hp, _⟩ := nineSRat_spec hμS hA
  rw [nineTestRatList]
  refine append_spec (colourWordRatList_spec hμS hA hO hs) (map_spec fun i => ?_)
  have hd := decodeRat_spec hμS hA hO hs hp i
  have hm := (nineMRat_spec hμS hA hO i).1
  exact ⟨RatForm.defined_sub.2 ⟨hd.1, hm⟩, by rw [RatForm.eval_sub hd.1 hm, hd.2]⟩

end

end Percolation.BondChain
