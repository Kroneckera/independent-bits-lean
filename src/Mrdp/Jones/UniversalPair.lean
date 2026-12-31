/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.Solutions
public import Mrdp.Jones.Statements
public import Mrdp.NumberTheory.Dioph.DegreeFour
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Jones's universal pair `(58, 4)`

This file proves Jones (1982), Theorem 4 for the pair `(58, 4)` (`Mrdp.JonesUniversalPair`),
§4–§5. It starts from the degree-four normal form of recursively enumerable sets
(`Dioph.exists_degree_four_of_rePred`) and the multinomial coding (3.4)–(3.5)
(`MvPolynomial.factorial_mul_eval_eq_sum_piAntidiag`).

Given a set `W`, the normal form gives `P(x, z₁, …, z_ν)` of degree at most `4`; after one dummy
unknown (so that `ν ≥ 1`) and the choice of `P_α` and `z = 2 ^ p`, this is a
`Mrdp.Jones.UniversalPair.Setup`. Its solutions are those of Jones's system (D1)–(D37)
(`Setup.exists_eval_eq_zero_iff_exists_holds`), hence of the degree-`2` system in `58` unknowns
(`Setup.exists_holds_iff_exists_eqs`), hence the zeros of the sum of squares `Setup.jonesPoly`,
of degree at most `4` (`Setup.eval_jonesPoly_eq_zero_iff`). Renaming its unknowns to
`Fin 59` (`x` first) gives the polynomial of the universal pair.

## Main statements

* `Mrdp.Jones.jonesUniversalPair`: the pair `(58, 4)` is universal.
-/

@[expose] public section

open Finset MvPolynomial

namespace Mrdp.Jones

namespace UniversalPair

/-- The unknowns of the degree-`2` system, with `x` (`none`) first, as `Fin 59`. -/
private noncomputable def varEquiv : Option Var ≃ Fin 59 :=
  (Equiv.optionCongr (Fintype.equivFinOfCardEq Var.card)).trans (finSuccEquiv 58).symm

/-- A point of `Fin 59` with `x` first, read through `varEquiv`. -/
private theorem comp_varEquiv (x : ℕ) (f : Fin 58 → ℕ) :
    (Fin.cons (x : ℤ) (fun i => (f i : ℤ)) : Fin 59 → ℤ) ∘ varEquiv =
      val x (f ∘ Fintype.equivFinOfCardEq Var.card) := by
  funext o
  cases o <;> simp [varEquiv, val]

/-- A polynomial in `x, z₁, …, z_ν` has the same natural zeros as the polynomial in
`x, z₁, …, z_{ν+1}` that ignores `z_{ν+1}`. -/
private theorem exists_eval_rename_castSucc_eq_zero_iff {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (x : ℕ) :
    (∃ f : Fin (ν + 1) → ℕ,
        eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) (rename Fin.castSucc P) = 0) ↔
      ∃ z : Fin ν → ℕ, eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0 := by
  have key : ∀ f : Fin (ν + 1) → ℕ,
      (Fin.cons (x : ℤ) (fun i => (f i : ℤ)) : Fin (ν + 2) → ℤ) ∘ Fin.castSucc =
        Fin.cons (x : ℤ) fun i => (f (Fin.castSucc i) : ℤ) := by
    intro f
    funext i
    cases i using Fin.cases <;> simp
  simp only [eval_rename, key]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, hf⟩
  · rintro ⟨z, hz⟩
    exact ⟨Fin.snoc z 0, by simpa using hz⟩

/-- A bound `p` with `|P_α| + 1 < 2 ^ p` for the finitely many `α`. -/
private theorem exists_abs_add_one_lt {ι : Type*} (s : Finset ι) (c : ι → ℤ) :
    ∃ p : ℕ, ∀ i ∈ s, |c i| + 1 < 2 ^ p := by
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (∑ i ∈ s, |c i| + 1) (one_lt_two (α := ℤ))
  exact ⟨p, fun i hi => hp.trans_le' (by
    gcongr
    exact single_le_sum (fun j _ => abs_nonneg (c j)) hi)⟩

/-- At all unknowns `0`, Jones's polynomial is at least `1`: its summand `(b₂ − b · b)²` is
`(1 + x) ^ 4` there. -/
private theorem Setup.one_le_eval_jonesPoly (d : Setup) (x : ℕ) :
    1 ≤ eval (val x fun _ => 0) d.jonesPoly := by
  set pt : Option Var → ℤ := val x fun _ => 0
  have hmem : (V .b2 - bP * bP) ∈ d.eqns := by
    unfold Setup.eqns
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hfun : (eval pt ∘ fun e : MvPolynomial (Option Var) ℤ => e ^ 2) =
      fun e => eval pt e ^ 2 := by
    funext e
    simp
  rw [Setup.jonesPoly, map_list_sum, List.map_map, hfun]
  have hnn : ∀ y ∈ d.eqns.map (fun e => eval pt e ^ 2), 0 ≤ y := by
    intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
    positivity
  refine le_trans ?_ (List.single_le_sum hnn _ (List.mem_map_of_mem hmem))
  have hval : eval pt (V .b2 - bP * bP) = -(1 + (x : ℤ)) ^ 2 := by
    simp only [pt, map_sub, map_mul, eval_V, eval_bP, bZ]
    push_cast
    ring
  rw [hval]
  have hx : (0 : ℤ) ≤ x := Nat.cast_nonneg x
  have : (1 : ℤ) ≤ (1 + x) ^ 2 := by nlinarith
  nlinarith

/-- **Every recursively enumerable set has a setup**: by the degree-four normal form and one dummy
unknown, a `Mrdp.Jones.UniversalPair.Setup` whose polynomial `P` represents `W`, with
`z = 2 ^ p` chosen so large that `4 (|P_α| + 1) < z` for every `α`. -/
theorem exists_setup (W : Set ℕ) (hW : REPred (· ∈ W)) :
    ∃ d : Setup, (∀ α ∈ univ.piAntidiag 4, 4 * (|d.Pc α| + 1) < d.z) ∧ ∀ x : ℕ,
      (x ∈ W ↔ ∃ f : Fin d.ν → ℕ, eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0) := by
  obtain ⟨ν, P, hdeg, -, -, hrep⟩ := Dioph.exists_degree_four_of_rePred hW
  set P' : MvPolynomial (Fin (ν + 1 + 1)) ℤ := rename Fin.castSucc P with hP'
  have hdeg' : P'.totalDegree ≤ 4 := (totalDegree_rename_le _ _).trans hdeg
  let Pc := fun α : Fin (ν + 1 + 2) → ℕ =>
    P'.coeff (Finsupp.equivFunOnFinite.symm (Fin.tail α)) * ∏ i, ((α i).factorial : ℤ)
  obtain ⟨p, hp⟩ := exists_abs_add_one_lt (univ.piAntidiag 4) Pc
  have hp4 : ∀ α ∈ univ.piAntidiag 4, 4 * (|Pc α| + 1) < 2 ^ (p + 2) := fun α hα => by
    have := hp α hα
    rw [pow_add]
    linarith
  have hp2 : ∀ α ∈ univ.piAntidiag 4, |Pc α| + 1 < 2 ^ (p + 2) := fun α hα => by
    have := hp4 α hα
    have : 0 ≤ |Pc α| := abs_nonneg _
    linarith
  let d : Setup :=
    ⟨ν + 1, by omega, P', Pc, fun z => factorial_mul_eval_eq_sum_piAntidiag hdeg' z, p + 2, hp2⟩
  refine ⟨d, fun α hα => ?_, fun x => ?_⟩
  · change 4 * (|Pc α| + 1) < ((2 ^ (p + 2) : ℕ) : ℤ)
    push_cast
    exact hp4 α hα
  · rw [hrep x, ← exists_eval_rename_castSucc_eq_zero_iff P x]

/-- **The normal form behind the pair `(58, 4)`**: every recursively enumerable set `W` has an
integer polynomial `P(x, z₁, …, z₅₈)` of total degree at most `4` with `P(x, 0, …, 0) ≥ 1` such
that `x ∈ W` if and only if `P(x, z) = 0` for some natural numbers `z`. -/
theorem exists_rep_fiftyEight (W : Set ℕ) (hW : REPred (· ∈ W)) :
    ∃ P : MvPolynomial (Fin 59) ℤ, P.totalDegree ≤ 4 ∧
      (∀ x : ℕ, 1 ≤ eval (Fin.cons (x : ℤ) fun _ => 0) P) ∧ ∀ x : ℕ,
        (x ∈ W ↔ ∃ z : Fin 58 → ℕ, eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) P = 0) := by
  obtain ⟨d, -, hrep⟩ := exists_setup W hW
  refine ⟨rename varEquiv d.jonesPoly,
    (totalDegree_rename_le _ _).trans d.totalDegree_jonesPoly_le, fun x => ?_, fun x => ?_⟩
  · have h := comp_varEquiv x fun _ => 0
    simp only [Nat.cast_zero] at h
    rw [eval_rename, h]
    exact d.one_le_eval_jonesPoly x
  · rw [hrep x, d.exists_eval_eq_zero_iff_exists_holds x, d.exists_holds_iff_exists_eqs]
    simp only [eval_rename, comp_varEquiv, d.eval_jonesPoly_eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a ∘ (Fintype.equivFinOfCardEq Var.card).symm, ?_⟩
      simpa [Function.comp_def] using ha
    · rintro ⟨f, hf⟩
      exact ⟨_, hf⟩

end UniversalPair

open UniversalPair in
/-- **Jones (1982), Theorem 4, the pair `(58, 4)`**: every recursively enumerable set is the set
of `x` for which a fixed polynomial of degree at most `4` in `x` and `58` unknowns has a zero in
natural numbers. -/
theorem jonesUniversalPair : JonesUniversalPair := by
  intro W hW
  obtain ⟨P, hdeg, -, hrep⟩ := exists_rep_fiftyEight W hW
  exact ⟨P, hdeg, fun x _ => hrep x⟩

end Mrdp.Jones
