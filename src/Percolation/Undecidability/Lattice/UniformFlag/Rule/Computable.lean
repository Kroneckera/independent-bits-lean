/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.List
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Tests

/-!
# Primitive recursiveness of the uniform compiler

Outline: `GUIDE.md` §10.18. The scale and clock blocks are given by their projections. Primitive
recursive projections suffice to compute the margin, the polynomial and the degree bound.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

section Primrec

variable {α : Type*} [Primcodable α]

/-- Primality can be decided by testing the proper divisors. -/
private theorem primrecPred_prime : PrimrecPred Nat.Prime := by
  have hdiv : PrimrecRel fun n m : ℕ => m ∣ n :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)).of_eq
      fun _ => Nat.dvd_iff_mod_eq_zero.symm
  have htest : PrimrecRel fun n m : ℕ => m ∣ n → m = 1 :=
    (hdiv.not.or (Primrec.eq.comp Primrec.snd (Primrec.const 1))).of_eq
      fun _ => imp_iff_not_or.symm
  exact ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (PrimrecRel.forall_lt_comp Primrec.id htest)).of_eq fun _ => Nat.prime_def_lt.symm

/-- Mathlib's primorial is a bounded product of primitive recursive factors. -/
@[fun_prop] theorem primrec_primorial {n : α → ℕ} (hn : Primrec n) :
    Primrec fun x => primorial (n x) := by
  have h : (fun x => primorial (n x)) = fun x =>
      ((List.range (n x + 1)).map fun k => if k.Prime then k else 1).prod := by
    funext x
    rw [primorial, Finset.prod_filter, List.prod_map_range]
  rw [h]
  exact (Primrec.list_prod_of_mul (by primrec)).comp (Primrec.list_map (by primrec)
    (Primrec.ite (primrecPred_prime.comp Primrec.snd) Primrec.snd (Primrec.const 1)))

/-- `frameDenom` is primitive recursive. -/
@[fun_prop] theorem primrec_frameDenom {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => frameDenom (d x) := by
  unfold frameDenom
  primrec

/-- `intExp` is primitive recursive. -/
@[fun_prop] theorem primrec_intExp {d b : α → ℕ} (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => intExp (d x) (b x) := by
  unfold intExp; primrec

/-- `arithDeg` is primitive recursive. -/
@[fun_prop] theorem primrec_arithDeg {d b g : α → ℕ} (hd : Primrec d) (hb : Primrec b)
    (hg : Primrec g) : Primrec fun x => arithDeg (d x) (b x) (g x) := by
  unfold arithDeg; primrec

/-- `expansionExponent` is primitive recursive. -/
@[fun_prop] theorem primrec_expansionExponent {d : α → ℕ} (hd : Primrec d) :
    Primrec fun x => expansionExponent (d x) := by
  unfold expansionExponent cutExponent; primrec

/-- `ruleMargin` is primitive recursive. -/
@[fun_prop] theorem primrec_ruleMargin {d b g C_cl : α → ℕ} (hd : Primrec d) (hb : Primrec b)
    (hg : Primrec g) (hC : Primrec C_cl) :
    Primrec fun x => ruleMargin (d x) (b x) (g x) (C_cl x) := by
  simp only [ruleMargin_def]; primrec

/-- `multPoly` is primitive recursive. -/
@[fun_prop] theorem primrec_multPoly {b i : α → ℕ} (hb : Primrec b) (hi : Primrec i) :
    Primrec fun x => multPoly (b x) (i x) := by
  unfold multPoly; primrec

@[fun_prop] private theorem primrec_commonFactor {b : α → ℕ} (hb : Primrec b) :
    Primrec fun x => commonFactor (b x) := by
  unfold commonFactor; primrec

@[fun_prop] private theorem primrec_clearedVar {b i : α → ℕ} (hb : Primrec b) (hi : Primrec i) :
    Primrec fun x => clearedVar (b x) (i x) := by
  unfold clearedVar; primrec

/-- `intCheckPoly` is primitive recursive. -/
@[fun_prop] theorem primrec_intCheckPoly {d b : α → ℕ} (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => intCheckPoly (d x) (b x) := by
  unfold intCheckPoly; primrec

/-- `coprimeCheckPoly` is primitive recursive. -/
@[fun_prop] theorem primrec_coprimeCheckPoly {b : α → ℕ} (hb : Primrec b) :
    Primrec fun x => coprimeCheckPoly (b x) := by
  unfold coprimeCheckPoly; primrec

/-- `clearedTargetPoly` is primitive recursive. -/
@[fun_prop] theorem primrec_clearedTargetPoly {b g : α → ℕ} {P : α → PolyList ℕ}
    (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => clearedTargetPoly (b x) (g x) (P x) := by
  unfold clearedTargetPoly; primrec

/-- `arithHeight` is primitive recursive. -/
@[fun_prop] theorem primrec_arithHeight {d b g : α → ℕ} {P : α → PolyList ℕ}
    (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => arithHeight (d x) (b x) (g x) (P x) := by
  unfold arithHeight; primrec

@[fun_prop] private theorem primrec_rForm {nP nC d i X : α → ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hi : Primrec i) (hX : Primrec X) :
    Primrec fun x => rForm (nP x) (nC x) (d x) (i x) (X x) := by
  unfold rForm yLabel frameOff; primrec

@[fun_prop] private theorem primrec_vForm {nP nC d i X : α → ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hi : Primrec i) (hX : Primrec X) :
    Primrec fun x => vForm (nP x) (nC x) (d x) (i x) (X x) := by
  unfold vForm y'Label yLabel frameOff; primrec

@[fun_prop] private theorem primrec_slotCoordForm {nP nC d j X : α → ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hj : Primrec j) (hX : Primrec X) :
    Primrec fun x => slotCoordForm (nP x) (nC x) (d x) (j x) (X x) := by
  unfold slotCoordForm uLabel frameOff; primrec

@[fun_prop] private theorem primrec_slotForm {nP nC d s : α → ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hs : Primrec s) :
    Primrec fun x => slotForm (nP x) (nC x) (d x) (s x) := by
  unfold slotForm markLabel markOff frameOff; primrec

@[fun_prop] private theorem primrec_frameTestsRaw {nP nC d : α → ℕ} {w : α → RatForm (ℕ × ℕ)}
    (hnP : Primrec nP) (hnC : Primrec nC) (hw : Primrec w) (hd : Primrec d) :
    Primrec fun x => frameTestsRaw (nP x) (nC x) (w x) (d x) := by
  unfold frameTestsRaw uLabel cLabel y'Label yLabel frameOff; primrec

@[fun_prop] private theorem primrec_readoutTestsRaw {nP nC d b : α → ℕ}
    {w : α → RatForm (ℕ × ℕ)} {S2 : α → LogForm (ℕ × ℕ)}
    (hnP : Primrec nP) (hnC : Primrec nC) (hw : Primrec w) (hS2 : Primrec S2)
    (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => readoutTestsRaw (nP x) (nC x) (w x) (S2 x) (d x) (b x) := by
  unfold readoutTestsRaw numMarks markLabel markOff uLabel y'Label yLabel frameOff; primrec

@[fun_prop] private theorem primrec_scaleFormsRaw {nP nC N d H : α → ℕ}
    {w : α → RatForm (ℕ × ℕ)} {S1 S2 : α → LogForm (ℕ × ℕ)}
    {D1s D2s : α → List (LogForm (ℕ × ℕ))}
    (hnP : Primrec nP) (hnC : Primrec nC) (hw : Primrec w) (hS1 : Primrec S1) (hS2 : Primrec S2)
    (hD1 : Primrec D1s) (hD2 : Primrec D2s) (hN : Primrec N) (hd : Primrec d) (hH : Primrec H) :
    Primrec fun x =>
      scaleFormsRaw (nP x) (nC x) (w x) (S1 x) (S2 x) (D1s x) (D2s x) (N x) (d x) (H x) := by
  unfold scaleFormsRaw yLabel frameOff; primrec

@[fun_prop] private theorem primrec_arithTests {nP nC d b g : α → ℕ} {P : α → PolyList ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hb : Primrec b) (hg : Primrec g)
    (hP : Primrec P) :
    Primrec fun x => arithTests (nP x) (nC x) (d x) (b x) (g x) (P x) := by
  unfold arithTests; primrec

private theorem primrec_clockOffsets {β : Type*} [Primcodable β] {n m : α → ℕ}
    {f : α → ℕ → β} (hn : Primrec n) (hm : Primrec m)
    (hf : Primrec fun y : α × ℕ => f y.1 y.2) :
    (Primrec fun x => f x (clock1Off (n x))) ∧
    (Primrec fun x => f x (clock2Off (n x) (m x))) :=
  ⟨hf.comp (Primrec.id.pair hn), hf.comp (Primrec.id.pair (Primrec.nat_add.comp hn hm))⟩

/-- **The substitution-rule compiler is primitive recursive** whenever the scale and clock block
syntaxes are primitive recursive in the parameters. -/
theorem primrec_rulePoly {ph : α → ScaleBlock} {cl : α → ClockBlock} {N d b g : α → ℕ}
    {P : α → PolyList ℕ}
    (hnP : Primrec fun x => (ph x).labels)
    (hphT : Primrec fun x => (ph x).tests)
    (hphS : Primrec fun x => (ph x).scale)
    (hnC : Primrec fun x => (cl x).extraLabels)
    (hclT : Primrec fun y : α × ℕ => (cl y.1).tests y.2)
    (hclTime : Primrec fun y : α × ℕ => (cl y.1).time y.2)
    (hclDists : Primrec fun y : α × ℕ => (cl y.1).dists y.2)
    (hN : Primrec N) (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => rulePoly (ph x) (cl x) (N x) (d x) (b x) (g x) (P x) := by
  obtain ⟨hclT1, hclT2⟩ := primrec_clockOffsets (f := fun x => (cl x).tests) hnP hnC hclT
  obtain ⟨hS1, hS2⟩ := primrec_clockOffsets (f := fun x => (cl x).time) hnP hnC hclTime
  obtain ⟨hD1, hD2⟩ := primrec_clockOffsets (f := fun x => (cl x).dists) hnP hnC hclDists
  unfold rulePoly ruleTests staticTests frameTests readoutTests scaleForms
  primrec

@[fun_prop] private theorem primrec_slotDegSum {nP nC d b : α → ℕ}
    (hnP : Primrec nP) (hnC : Primrec nC) (hd : Primrec d) (hb : Primrec b) :
    Primrec fun x => slotDegSum (nP x) (nC x) (d x) (b x) := by
  unfold slotDegSum; primrec

/-- `ruleDegree` is primitive recursive whenever the scale and clock block syntaxes are primitive
recursive. -/
theorem primrec_ruleDegree {ph : α → ScaleBlock} {cl : α → ClockBlock} {N d b g : α → ℕ}
    (hnP : Primrec fun x => (ph x).labels)
    (hphT : Primrec fun x => (ph x).tests)
    (hphS : Primrec fun x => (ph x).scale)
    (hnC : Primrec fun x => (cl x).extraLabels)
    (hclT : Primrec fun y : α × ℕ => (cl y.1).tests y.2)
    (hclTime : Primrec fun y : α × ℕ => (cl y.1).time y.2)
    (hclDists : Primrec fun y : α × ℕ => (cl y.1).dists y.2)
    (hN : Primrec N) (hd : Primrec d) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => ruleDegree (ph x) (cl x) (N x) (d x) (b x) (g x) := by
  obtain ⟨hclT1, hclT2⟩ := primrec_clockOffsets (f := fun x => (cl x).tests) hnP hnC hclT
  obtain ⟨hS1, hS2⟩ := primrec_clockOffsets (f := fun x => (cl x).time) hnP hnC hclTime
  obtain ⟨hD1, hD2⟩ := primrec_clockOffsets (f := fun x => (cl x).dists) hnP hnC hclDists
  unfold ruleDegree staticTests frameTests readoutTests scaleForms
  primrec

end Primrec

end Percolation.Lattice.UniformFlag
