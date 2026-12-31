/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Line
public import Percolation.Undecidability.Line.Polynomial
public import Percolation.Undecidability.Line.Statements
public import Percolation.Undecidability.Reduction.Equations

/-!
# Equations as inequalities for the line

`Line.equation n b δ M` is the inequality of the equation `M = 0` in `b` unknowns, for `n + 1` sites
of the line and a bound `δ ≥ 1` of the degree, with the constant of the scale test. It is an
executable function, primitive recursive in `b`, `δ` and `M` (`Line.primrec_equation`).

* `Line.tfae_equation`: for `b ≤ n` the equation is solvable in positive integers exactly if the
  inequality fails for some bias `p ∈ [0, 1]` and some positions of the sites, and exactly if it
  fails for every bias `p < 1` close to `1`.
* `Line.isEquationReduction`: this is a reduction in the sense of `IsEquationReduction`, for every
  set of biases that contains numbers `p < 1` arbitrarily close to `1`.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Line

open Percolation.Lattice

variable {n b δ : ℕ} {M : PolyList ℕ}

/-- **The inequality of the equation `M = 0`** in `b` unknowns, for a bound `δ` of the degree and
`n + 1` sites of the line. -/
def equation (n b δ : ℕ) (M : PolyList ℕ) : PolyList (Fin (n + 1)) :=
  polynomial n b δ (2 ^ (δ + 2) * δ * (M.coeffSum + 1)) M

/-- **The inequality of an equation is primitive recursive** in the number of unknowns, the bound of
the degree and the equation. -/
@[fun_prop]
theorem primrec_equation {α : Type*} [Primcodable α] {b δ : α → ℕ} {M : α → PolyList ℕ}
    (hb : Primrec b) (hδ : Primrec δ) (hM : Primrec M) :
    Primrec fun a => equation n (b a) (δ a) (M a) := by
  have hv : ∀ {β : Type _} [Primcodable β] {f : β → ℕ}, Primrec f →
      Primrec fun a => Fin.ofNat (n + 1) (f a + 1) := fun hf =>
    Primrec.fin_val_iff.1 (Primrec.nat_mod.comp (Primrec.succ.comp hf) (.const (n + 1)))
  unfold equation polynomial scalePoly equationPoly gapPoly closedPoly
  primrec

/-- The value of the variable `0` is the bias. -/
theorem reading_zero (p : unitInterval) (a : Fin (n + 1) → Site 1) : reading p a 0 = p :=
  rfl

/-- The value of the variable `i + 1` is the bias to the power of the distance. -/
theorem reading_ofNat (p : unitInterval) (a : Fin (n + 1) → Site 1) {i : ℕ} (hi : i < n) :
    reading p a (Fin.ofNat (n + 1) (i + 1)) =
      (p : ℝ) ^ (a (Fin.ofNat (n + 1) (i + 1)) 0 - a 0 0).natAbs := by
  have h : Fin.ofNat (n + 1) (i + 1) = (⟨i, hi⟩ : Fin n).succ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hi))
  rw [h, reading, Fin.cons_succ, twoPoint_line]

/-- **A violation gives a zero.** If the inequality of an equation in `b ≤ n` unknowns fails for
some bias and some positions of the sites, then the equation has a solution in positive integers. -/
theorem exists_zero_of_not_valid (hb : b ≤ n) (hM : M.UsesOnly {i | i < b}) (hδ₁ : 1 ≤ δ)
    (hδ : M.degree ≤ δ) {p : unitInterval} (h : ¬Valid p (equation n b δ M)) : M.HasPosRoot := by
  obtain ⟨a, ha⟩ := not_forall.1 h
  exact (PolyList.hasPosRoot_iff ℝ).2 ⟨_, fun i => Nat.succ_pos _,
    eval_eq_zero_of_eval_neg hM hδ₁ hδ (Nat.succ_pos _) (Nat.le_succ _) rfl
      (unitInterval.nonneg p) (unitInterval.le_one p) (reading_zero p a)
      (fun i hi => reading_ofNat p a (hi.trans_le hb)) (not_le.1 ha)⟩

/-- **A zero gives violations.** If an equation in `b ≤ n` unknowns has a solution in positive
integers, then its inequality fails at all biases `p < 1` that are close enough to `1`. -/
theorem exists_forall_not_valid (hb : b ≤ n) (hM : M.UsesOnly {i | i < b}) (hδ : M.degree ≤ δ)
    (hsol : M.HasPosRoot) :
    ∃ p₀ < (1 : ℝ), ∀ p : unitInterval, p₀ < p → p < 1 → ¬Valid p (equation n b δ M) := by
  obtain ⟨z, hz, h₀⟩ := (PolyList.hasPosRoot_iff ℝ).1 hsol
  have h₁ : M.eval (fun i => ((z i - 1 + 1 : ℕ) : ℝ)) = 0 := by
    simpa only [Nat.sub_add_cancel (hz _)] using h₀
  obtain ⟨p₀, hp₀, h⟩ := exists_forall_eval_polynomial_neg (n := n)
    (2 ^ (δ + 2) * δ * (M.coeffSum + 1)) hM hδ h₁
  -- the site number `i + 1` has the distance `z i - 1` from the site number `0`
  let a : Fin (n + 1) → Site 1 := Fin.cons 0 fun i _ => ((z i - 1 : ℕ) : ℤ)
  refine ⟨p₀, hp₀, fun p hp hp₁ hv =>
    (h p (reading p a) hp hp₁ (reading_zero p a) fun i hi => ?_).not_ge (hv a)⟩
  have h₂ : Fin.ofNat (n + 1) (i + 1) = (⟨i, hi.trans_le hb⟩ : Fin n).succ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (hi.trans_le hb)))
  have h₃ : a (⟨i, hi.trans_le hb⟩ : Fin n).succ 0 - a 0 0 = ((z i - 1 : ℕ) : ℤ) := sub_zero _
  rw [reading_ofNat p a (hi.trans_le hb), h₂, h₃, Int.natAbs_natCast]

/-- **Equations become inequalities for the line.** Let `M` be an integer polynomial of degree at
most `δ`, `δ ≥ 1`, in the unknowns `0, …, b - 1`, and let `b ≤ n`. The following are equivalent: `M`
has a zero in positive integers; the inequality `equation n b δ M` fails for some bias and some
positions of `n + 1` sites; it fails for every bias `p < 1` that is close enough to `1`. -/
theorem tfae_equation (hb : b ≤ n) (hM : M.UsesOnly {i | i < b}) (hδ₁ : 1 ≤ δ)
    (hδ : M.degree ≤ δ) :
    [M.HasPosRoot, ∃ p : unitInterval, ¬Valid p (equation n b δ M),
      ∃ p₀ : unitInterval, p₀ < 1 ∧
        ∀ p : unitInterval, p₀ < p → p < 1 → ¬Valid p (equation n b δ M)].TFAE := by
  tfae_have 1 → 3 := fun hsol => by
    obtain ⟨p₀, hp₀, h⟩ := exists_forall_not_valid hb hM hδ hsol
    exact ⟨⟨max p₀ 0, le_max_right _ _, max_le hp₀.le zero_le_one⟩,
      Subtype.coe_lt_coe.1 (max_lt hp₀ zero_lt_one), fun p hp hp₁ =>
        h p ((le_max_left _ _).trans_lt (Subtype.coe_lt_coe.2 hp)) hp₁⟩
  tfae_have 3 → 2 := fun ⟨p₀, hp₀, h⟩ => by
    obtain ⟨p, hp, hp₁⟩ := exists_between hp₀
    exact ⟨p, h p hp hp₁⟩
  tfae_have 2 → 1 := fun ⟨p, h⟩ => exists_zero_of_not_valid hb hM hδ₁ hδ h
  tfae_finish

/-- **The reduction for the line**, for every set `I` of biases that contains numbers `p < 1`
arbitrarily close to `1`: the inequality of an equation has degree at most `2 δ + 2`, and it fails
for some bias of `I` and some positions exactly if the equation is solvable. -/
theorem isEquationReduction (hb : b ≤ n) (hδ₁ : 1 ≤ δ) {I : Set unitInterval}
    (hI : ∀ ε < 1, ∃ p ∈ I, ε < p ∧ p < 1) :
    IsEquationReduction b δ (equation n b δ) (fun f => f.degree ≤ 2 * δ + 2)
      fun f => ∃ p ∈ I, ¬Valid p f := fun M hM hδ => by
  refine ⟨degree_polynomial_le _ hδ, fun ⟨p, _, h⟩ => exists_zero_of_not_valid hb hM hδ₁ hδ h,
    fun h => ?_⟩
  obtain ⟨p₀, hp₀, h⟩ := ((tfae_equation hb hM hδ₁ hδ).out 1 3).1 h
  obtain ⟨p, hpI, hp, hp₁⟩ := hI p₀ hp₀
  exact ⟨p, hpI, h p hp hp₁⟩

end Percolation.Line
