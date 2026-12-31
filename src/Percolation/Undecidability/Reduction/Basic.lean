/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import ComputableAnalysis.Computability.Primrec.Int
public import PosetLaws.Syntax.LinForm
public import Percolation.Undecidability.Codes

/-!
# From a reduction to undecidability on all sets between a set and its closure

Outline: `GUIDE.md` §10.6 and §10.7. Catalog:
`docs/06-law-spaces-computability-and-undecidability.md`,
Theorems 6.3 and 6.4.

Let `V₀` be a set of real vectors, for instance a class of laws. This file contains the last step
of the undecidability theorems for `V₀`: the algebra and the computability of the instances, and
the passage from `V₀` to every set `V` with `V₀ ⊆ V ⊆ closure V₀`. It does not depend on
percolation.

* A continuous function is negative somewhere on `V` exactly when it is negative somewhere on `V₀`
  (`exists_mem_lt_zero_iff_of_subset_closure`).
* The form `∑ⱼ Lⱼ² - Z²` of a pair `(L, Z)` is a polynomial in the coordinates
  (`PosetLaws.oneNegSquarePoly`), primitive recursive in the pair; so its violation is computably
  enumerable as soon as that of polynomials is.
* Strict negativity of the form gives `0 < Z` and `|Lⱼ| ≤ Z` for every `j`, a linear system
  (`LinSystem.sandwich`). Conversely, forms that are small against `Z` give strict negativity
  (`sum_sq_lt_of_abs_le`).
* `polynomial_of_reduction`: if every computably enumerable set reduces to violation on `V₀` of
  polynomials of degree at most `D`, then violation on `V` is c.e.-complete, and nonnegativity on
  `V` is neither computably enumerable nor decidable.
* `quadratic_of_reduction`: the same for the forms `∑ⱼ Lⱼ² - Z²` with `Z` of nonnegative
  coefficients, together with the undecidability of linear feasibility on `V`.
-/

@[expose] public section

open Nat.Partrec (Code)
open PosetLaws

namespace Percolation

/-! ### Between a set and its closure -/

/-- A continuous function that is negative somewhere on a set `V ⊆ closure V₀` is negative
somewhere on `V₀`. -/
theorem exists_mem_lt_zero_iff_of_subset_closure {X : Type*} [TopologicalSpace X] {φ : X → ℝ}
    (hφ : Continuous φ) {V₀ V : Set X} (h₁ : V₀ ⊆ V) (h₂ : V ⊆ closure V₀) :
    (∃ x ∈ V, φ x < 0) ↔ ∃ x ∈ V₀, φ x < 0 := by
  refine ⟨fun ⟨x, hx, hneg⟩ => ?_, fun ⟨x, hx, hneg⟩ => ⟨x, h₁ hx, hneg⟩⟩
  obtain ⟨y, hy, hyV⟩ :=
    mem_closure_iff.1 (h₂ hx) {y | φ y < 0} (isOpen_lt hφ continuous_const) hneg
  exact ⟨y, hyV, hy⟩

/-- Numbers whose squares add up to less than `z ^ 2`, with `0 ≤ z`, are at most `z` in absolute
value, and `z` is positive. -/
theorem pos_and_abs_le_of_sum_sq_lt {l : List ℝ} {z : ℝ} (hz : 0 ≤ z)
    (h : (l.map (· ^ 2)).sum < z ^ 2) : 0 < z ∧ ∀ a ∈ l, |a| ≤ z := by
  have hnn : ∀ x ∈ l.map (· ^ 2), 0 ≤ x := by simp [sq_nonneg]
  refine ⟨hz.lt_of_ne fun h0 => ?_, fun a ha => abs_le_of_sq_le_sq ?_ hz⟩
  · rw [← h0, zero_pow two_ne_zero] at h
    exact h.not_ge (List.sum_nonneg hnn)
  · exact (List.single_le_sum hnn _ (List.mem_map_of_mem ha)).trans h.le

/-- Numbers of size `K y z`, where `K² y²` times their number is less than one, have squares that
add up to less than `z ^ 2`. -/
theorem sum_sq_lt_of_abs_le {l : List ℝ} {K y z : ℝ} (hz : 0 < z) (h : ∀ a ∈ l, |a| ≤ K * (y * z))
    (hy : l.length * K ^ 2 * y ^ 2 < 1) : (l.map (· ^ 2)).sum < z ^ 2 := by
  calc (l.map (· ^ 2)).sum ≤ l.length • (K * (y * z)) ^ 2 := by
        rw [← List.length_map (· ^ 2)]
        refine List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun a ha => ?_)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg a) (h a ha) 2
    _ = l.length * K ^ 2 * y ^ 2 * z ^ 2 := by
        rw [nsmul_eq_mul]
        ring
    _ < z ^ 2 := mul_lt_of_lt_one_left (pow_pos hz 2) hy

/-! ### The linear system of a pair -/

section Sandwich

variable {P : Type*}

/-- The linear system of a pair `(L, Z)`: no equalities, the inequalities `0 ≤ Z + L` and
`0 ≤ Z - L` for every `L`, and `0 < Z`. -/
def LinSystem.sandwich (e : List (LinForm P) × LinForm P) : LinSystem P :=
  ([], e.1.flatMap fun L => [e.2 ++ L, e.2 ++ L.smul (-1)], e.2)

/-- The linear system of a pair is feasible exactly when `Z > 0` and `|L| ≤ Z` for every `L`. -/
theorem LinSystem.feasible_sandwich_iff (e : List (LinForm P) × LinForm P) (X : Set (P → ℝ)) :
    (LinSystem.sandwich e).Feasible X ↔
      ∃ μ ∈ X, 0 < e.2.eval μ ∧ ∀ L ∈ e.1, |L.eval μ| ≤ e.2.eval μ := by
  rw [LinSystem.feasible_iff]
  refine exists_congr fun μ => and_congr_right fun _ => ?_
  simp only [LinSystem.sandwich, List.not_mem_nil, false_imp_iff, implies_true, true_and,
    List.forall_mem_flatMap, List.forall_mem_cons, and_true, LinForm.eval_append,
    LinForm.eval_smul, Int.cast_neg, Int.cast_one, abs_le]
  rw [and_comm]
  refine and_congr_right fun _ => forall₂_congr fun L _ => ?_
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Forming the linear system of a pair is primitive recursive. -/
theorem LinSystem.primrec_sandwich [Primcodable P] :
    Primrec (LinSystem.sandwich (P := P)) := by
  have h : Primrec₂ fun (e : List (LinForm P) × LinForm P) (L : LinForm P) =>
      [e.2 ++ L, e.2 ++ L.smul (-1)] :=
    Primrec.list_cons.comp
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
          (LinForm.primrec₂_smul.comp (Primrec.const (-1)) Primrec.snd))
        (Primrec.const []))
  exact Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.list_flatMap Primrec.fst h)
    Primrec.snd)

end Sandwich

/-! ### The last step -/

section Reduction

variable {P : Type*} [Primcodable P] {V₀ : Set (P → ℝ)}

/-- **Undecidability of polynomial nonnegativity from a reduction.** Suppose that the violation of
polynomials on `V₀` is computably enumerable, and that every computably enumerable set reduces to
the violation on `V₀` of polynomials of degree at most `D`. Then on every set between `V₀` and its
closure the violation of polynomials of degree at most `D` is c.e.-complete, their nonnegativity is
not computably enumerable, and nonnegativity is not decidable. -/
theorem polynomial_of_reduction (hre : REPred fun Q : PolyList P => ∃ μ ∈ V₀, Q.eval μ < 0) {D : ℕ}
    (h : ∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → PolyList P, Computable f ∧ ∀ j,
      (f j).degree ≤ D ∧ (W j ↔ ∃ μ ∈ V₀, (f j).eval μ < 0))
    {V : Set (P → ℝ)} (h₁ : V₀ ⊆ V) (h₂ : V ⊆ closure V₀) :
    (REPred fun Q : PolyList P => Q.degree ≤ D ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W →
        W ≤₀ fun Q : PolyList P => Q.degree ≤ D ∧ ∃ μ ∈ V, Q.eval μ < 0) ∧
      (¬REPred fun Q : PolyList P => Q.degree ≤ D ∧ ∀ μ ∈ V, 0 ≤ Q.eval μ) ∧
      ¬ComputablePred fun Q : PolyList P => ∀ μ ∈ V, 0 ≤ Q.eval μ := by
  have hV (Q : PolyList P) : (∃ μ ∈ V, Q.eval μ < 0) ↔ ∃ μ ∈ V₀, Q.eval μ < 0 :=
    exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval h₁ h₂
  obtain ⟨f, hf, hfj⟩ := h _ Code.rePred_haltSet
  have hneg (j : ℕ) : ¬Code.haltSet j ↔ ∀ μ ∈ V, 0 ≤ (f j).eval μ := by
    rw [(hfj j).2, ← hV]
    push Not
    rfl
  refine ⟨?_, fun W hW => ?_, ?_, ?_⟩
  · simp only [hV]
    exact (Primrec.nat_le.comp PolyList.primrec_degree (Primrec.const D)).computablePred.to_re.and
      hre
  · obtain ⟨g, hg, hgj⟩ := h W hW
    exact ⟨g, hg, fun j => ((hgj j).2.trans (hV _).symm).trans (and_iff_right (hgj j).1).symm⟩
  · exact Code.not_rePred_of_manyOneReducible
      ⟨f, hf, fun j => (hneg j).trans (and_iff_right (hfj j).1).symm⟩
  · intro hcomp
    refine Code.not_computablePred_of_manyOneReducible ⟨f, hf, fun j => ?_⟩ hcomp.not
    rw [← hneg, not_not]

/-- **Undecidability of quadratic nonnegativity and of linear feasibility from a reduction.** Let
`V₀` consist of nonnegative vectors, let the violation of polynomials on `V₀` be computably
enumerable, and let every computably enumerable set `W` have a computable map `f` to pairs
`(L, Z)`, `Z` with nonnegative coefficients, such that `W j` gives a vector of `V₀` with
`∑ L² < Z²`, and a vector of the closure with `0 < Z` and `|L| ≤ Z` for every `L` gives `W j`.

Then on every set between `V₀` and its closure the violation of the forms `∑ L² - Z²` with `Z` of
nonnegative coefficients is c.e.-complete, their nonnegativity is not computably enumerable and not
decidable, and feasibility of linear systems with one strict inequality is not decidable. Moreover
every computably enumerable set has a computable reduction to linear systems that are feasible on
`V₀` in the yes-instances and not even on its closure in the no-instances. -/
theorem quadratic_of_reduction (hnn : ∀ μ ∈ V₀, ∀ a, 0 ≤ μ a)
    (hre : REPred fun Q : PolyList P => ∃ μ ∈ V₀, Q.eval μ < 0)
    (h : ∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → List (LinForm P) × LinForm P, Computable f ∧ ∀ j,
      (∀ t ∈ (f j).2, 0 ≤ t.2) ∧
      (W j → ∃ μ ∈ V₀, ((f j).1.map fun L => L.eval μ ^ 2).sum < (f j).2.eval μ ^ 2) ∧
      ((∃ μ ∈ closure V₀, 0 < (f j).2.eval μ ∧ ∀ L ∈ (f j).1, |L.eval μ| ≤ (f j).2.eval μ) →
        W j)) :
    (∀ V : Set (P → ℝ), V₀ ⊆ V → V ⊆ closure V₀ →
      (REPred fun e : List (LinForm P) × LinForm P =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (∀ W : ℕ → Prop, REPred W → W ≤₀ fun e : List (LinForm P) × LinForm P =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∃ μ ∈ V, oneNegSquare e μ < 0) ∧
      (¬REPred fun e : List (LinForm P) × LinForm P =>
        (∀ t ∈ e.2, 0 ≤ t.2) ∧ ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      (¬ComputablePred fun e : List (LinForm P) × LinForm P => ∀ μ ∈ V, 0 ≤ oneNegSquare e μ) ∧
      ¬ComputablePred fun s : LinSystem P => s.Feasible V) ∧
    ∀ W : ℕ → Prop, REPred W → ∃ f : ℕ → LinSystem P, Computable f ∧ ∀ j,
      (W j → (f j).Feasible V₀) ∧ ((f j).Feasible (closure V₀) → W j) := by
  -- strict negativity on `V₀` gives the linear system
  have hpos {e : List (LinForm P) × LinForm P} (he : ∀ t ∈ e.2, 0 ≤ t.2) {μ : P → ℝ} (hμ : μ ∈ V₀)
      (hlt : (e.1.map fun L => L.eval μ ^ 2).sum < e.2.eval μ ^ 2) :
      0 < e.2.eval μ ∧ ∀ L ∈ e.1, |L.eval μ| ≤ e.2.eval μ := by
    simpa using pos_and_abs_le_of_sum_sq_lt (l := e.1.map fun L => L.eval μ)
      (LinForm.eval_nonneg he (hnn μ hμ)) (by simpa [Function.comp_def] using hlt)
  -- the reduction to linear systems
  have hlin (W : ℕ → Prop) (hW : REPred W) : ∃ f : ℕ → LinSystem P, Computable f ∧ ∀ j,
      (W j → (f j).Feasible V₀) ∧ ((f j).Feasible (closure V₀) → W j) := by
    obtain ⟨f, hf, hfj⟩ := h W hW
    refine ⟨fun j => .sandwich (f j), LinSystem.primrec_sandwich.to_comp.comp hf, fun j =>
      ⟨fun hj => ?_, fun hfeas => (hfj j).2.2 ((LinSystem.feasible_sandwich_iff _ _).1 hfeas)⟩⟩
    obtain ⟨μ, hμ, hlt⟩ := (hfj j).2.1 hj
    exact (LinSystem.feasible_sandwich_iff _ _).2 ⟨μ, hμ, hpos (hfj j).1 hμ hlt⟩
  refine ⟨fun V h₁ h₂ => ?_, hlin⟩
  have hV (e : List (LinForm P) × LinForm P) :
      (∃ μ ∈ V, oneNegSquare e μ < 0) ↔ ∃ μ ∈ V₀, oneNegSquare e μ < 0 :=
    exists_mem_lt_zero_iff_of_subset_closure (continuous_oneNegSquare e) h₁ h₂
  -- the reduction to pairs
  have hred (W : ℕ → Prop) (hW : REPred W) : ∃ f : ℕ → List (LinForm P) × LinForm P,
      Computable f ∧ ∀ j, (∀ t ∈ (f j).2, 0 ≤ t.2) ∧
        (W j ↔ ∃ μ ∈ V, oneNegSquare (f j) μ < 0) := by
    obtain ⟨f, hf, hfj⟩ := h W hW
    refine ⟨f, hf, fun j => ⟨(hfj j).1, ?_⟩⟩
    rw [hV]
    simp only [oneNegSquare_def, sub_neg]
    exact ⟨(hfj j).2.1, fun ⟨μ, hμ, hlt⟩ =>
      (hfj j).2.2 ⟨μ, subset_closure hμ, hpos (hfj j).1 hμ hlt⟩⟩
  obtain ⟨f, hf, hfj⟩ := hred _ Code.rePred_haltSet
  have hneg (j : ℕ) : ¬Code.haltSet j ↔ ∀ μ ∈ V, 0 ≤ oneNegSquare (f j) μ := by
    rw [(hfj j).2]
    push Not
    rfl
  refine ⟨?_, fun W hW => ?_, ?_, fun hcomp => ?_, ?_⟩
  · refine computablePred_snd_nonneg.to_re.and
      ((hre.preimage primrec_oneNegSquarePoly.to_comp).of_eq fun e => ?_)
    simp only [eval_oneNegSquarePoly]
    exact (hV e).symm
  · obtain ⟨g, hg, hgj⟩ := hred W hW
    exact ⟨g, hg, fun j => (hgj j).2.trans (and_iff_right (hgj j).1).symm⟩
  · exact Code.not_rePred_of_manyOneReducible
      ⟨f, hf, fun j => (hneg j).trans (and_iff_right (hfj j).1).symm⟩
  · refine Code.not_computablePred_of_manyOneReducible ⟨f, hf, fun j => ?_⟩ hcomp.not
    rw [← hneg, not_not]
  · obtain ⟨g, hg, hgj⟩ := hlin _ Code.rePred_haltSet
    exact Code.not_computablePred_of_manyOneReducible
      ⟨g, hg, fun j => ⟨fun hj => ((hgj j).1 hj).mono h₁, fun hj => (hgj j).2 (hj.mono h₂)⟩⟩

end Reduction

end Percolation
