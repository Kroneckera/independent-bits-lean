/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Computability.PolyExpr
public import Mrdp.NumberTheory.Dioph.Hilbert10
public import Mrdp.NumberTheory.Dioph.REPred
public import Mathlib.Computability.Reduce
public import Mathlib.NumberTheory.SumFourSquares

/-!
# Hilbert's tenth problem, uniform form

No algorithm decides, for a polynomial equation with integer coefficients given as syntax
(`Mrdp.PolyExpr`), whether it has a solution in natural numbers
(`Mrdp.PolyExpr.not_computablePred_exists_nat_root`), or in integers
(`Mrdp.PolyExpr.not_computablePred_exists_int_root`, Hilbert's own formulation).

The proof many-one reduces (Mathlib's `ManyOneReducible`) an undecidable Diophantine set
`S ⊆ ℕ` (`Dioph.exists_not_computablePred`) to these problems: if `a ∈ S ↔ ∃ t, p(a, t) = 0`,
then `a ∈ S` iff the equation `p(x₀, x₁, …)² + (x₀ - a)² = 0` has a solution in natural numbers,
and the expression of this equation depends computably on `a`. For integer solutions, each
unknown is replaced by a sum of four squares of new unknowns (Lagrange's four-square theorem,
`Nat.sum_four_squares`).

M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973): Theorem 7.4
(§7, p. 262) for solutions in natural numbers, and the introduction (p. 234) for the passage to
integer solutions by Lagrange's four-square theorem.
-/

@[expose] public section

namespace Mrdp

namespace PolyExpr

/-- Every polynomial of Mathlib's `Poly`, with its variables renamed into `ℕ`, is the value of a
polynomial expression. -/
theorem exists_eval_eq_poly {α : Type*} (ι : α → ℕ) (p : Poly α) :
    ∃ e : PolyExpr, ∀ x : ℕ → ℕ, (e.eval fun i => (x i : ℤ)) = p (x ∘ ι) := by
  refine Poly.induction
    (C := fun p : Poly α => ∃ e : PolyExpr, ∀ x : ℕ → ℕ, (e.eval fun i => (x i : ℤ)) = p (x ∘ ι))
    ?_ ?_ ?_ ?_ p
  · intro i
    exact ⟨var (ι i), fun x => by simp⟩
  · intro n
    exact ⟨const n, fun x => by simp⟩
  · rintro f g ⟨ef, hf⟩ ⟨eg, hg⟩
    refine ⟨add ef (mul (const (-1)) eg), fun x => ?_⟩
    simp only [eval_add, eval_mul, eval_const, Int.cast_id, hf, hg]
    change _ = f (x ∘ ι) - g (x ∘ ι)
    ring
  · rintro f g ⟨ef, hf⟩ ⟨eg, hg⟩
    exact ⟨mul ef eg, fun x => by simp only [eval_mul, hf, hg]; rfl⟩

/-- The sum of the squares of the four variables `x (4 i), …, x (4 i + 3)`. -/
def fourSquares (i : ℕ) : PolyExpr :=
  add (add (mul (var (4 * i)) (var (4 * i))) (mul (var (4 * i + 1)) (var (4 * i + 1))))
    (add (mul (var (4 * i + 2)) (var (4 * i + 2))) (mul (var (4 * i + 3)) (var (4 * i + 3))))

/-- `fourSquares i` is the sum of the squares of the variables `4 i, …, 4 i + 3`. -/
theorem eval_fourSquares (i : ℕ) (y : ℕ → ℤ) :
    (fourSquares i).eval y =
      y (4 * i) ^ 2 + y (4 * i + 1) ^ 2 + y (4 * i + 2) ^ 2 + y (4 * i + 3) ^ 2 := by
  simp only [fourSquares, eval_add, eval_mul, eval_var, sq]
  ring

/-- Four sequences of natural numbers interleaved into one sequence of integers. -/
theorem exists_four_squares_fun (a b c d : ℕ → ℕ) :
    ∃ y : ℕ → ℤ, ∀ i, y (4 * i) = (a i : ℤ) ∧ y (4 * i + 1) = (b i : ℤ) ∧
      y (4 * i + 2) = (c i : ℤ) ∧ y (4 * i + 3) = (d i : ℤ) := by
  refine ⟨fun j => if j % 4 = 0 then (a (j / 4) : ℤ) else if j % 4 = 1 then (b (j / 4) : ℤ)
    else if j % 4 = 2 then (c (j / 4) : ℤ) else (d (j / 4) : ℤ), fun i => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [ite_eq_left (by omega), show 4 * i / 4 = i by omega]
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * i + 1) / 4 = i by omega]
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (4 * i + 2) / 4 = i by omega]
  · dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (4 * i + 3) / 4 = i by omega]

/-- A polynomial equation has a solution in natural numbers if and only if the equation obtained
by replacing each unknown by a sum of four squares has a solution in integers (Lagrange). -/
theorem exists_nat_root_iff_exists_int_root_subst (p : PolyExpr) :
    (∃ x : ℕ → ℕ, (p.eval fun i => (x i : ℤ)) = 0) ↔
      ∃ y : ℕ → ℤ, (p.subst fourSquares).eval y = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    choose a b c d ha using fun i => Nat.sum_four_squares (x i)
    obtain ⟨y, hy⟩ := exists_four_squares_fun a b c d
    refine ⟨y, ?_⟩
    have hfun : (fun i => (fourSquares i).eval y) = fun i => (x i : ℤ) := by
      funext i
      rw [eval_fourSquares, (hy i).1, (hy i).2.1, (hy i).2.2.1, (hy i).2.2.2]
      exact_mod_cast ha i
    rw [eval_subst, hfun]
    exact hx
  · rintro ⟨y, hy⟩
    have hnn : ∀ i, 0 ≤ (fourSquares i).eval y := fun i => by
      rw [eval_fourSquares]
      positivity
    have hfun : (fun i : ℕ => (((fourSquares i).eval y).toNat : ℤ)) =
        fun i => (fourSquares i).eval y :=
      funext fun i => Int.toNat_of_nonneg (hnn i)
    refine ⟨fun i => ((fourSquares i).eval y).toNat, ?_⟩
    change p.eval (fun i => (((fourSquares i).eval y).toNat : ℤ)) = 0
    rw [hfun, ← eval_subst]
    exact hy

/-- The expression `e * e + (g - a) * (g - a)`, which vanishes exactly when `e = 0` and `g = a`. -/
def eqParam (e g : PolyExpr) (a : ℕ) : PolyExpr :=
  add (mul e e) (mul (add g (const (-(a : ℤ)))) (add g (const (-(a : ℤ)))))

/-- `eqParam e g a` vanishes if and only if `e` vanishes and `g = a`. -/
theorem eval_eqParam_eq_zero_iff (e g : PolyExpr) (a : ℕ) (x : ℕ → ℤ) :
    (eqParam e g a).eval x = 0 ↔ e.eval x = 0 ∧ g.eval x = a := by
  simp only [eqParam, eval_add, eval_mul, eval_const, Int.cast_id]
  generalize e.eval x = E
  generalize g.eval x = G
  constructor
  · intro h
    have h1 : E * E = 0 := by nlinarith [mul_self_nonneg E, mul_self_nonneg (G + -(a : ℤ))]
    have h2 : (G + -(a : ℤ)) * (G + -(a : ℤ)) = 0 := by
      nlinarith [mul_self_nonneg E, mul_self_nonneg (G + -(a : ℤ))]
    exact ⟨mul_self_eq_zero.1 h1, by linarith [mul_self_eq_zero.1 h2]⟩
  · rintro ⟨h1, h2⟩
    subst h1
    subst h2
    ring

/-- Substitution commutes with `eqParam`. -/
theorem subst_eqParam (σ : ℕ → PolyExpr) (e g : PolyExpr) (a : ℕ) :
    (eqParam e g a).subst σ = eqParam (e.subst σ) (g.subst σ) a := rfl

/-- `eqParam e g` is primitive recursive in the parameter `a`. -/
theorem primrec_eqParam (e g : PolyExpr) : Primrec (eqParam e g) := by
  have hd : Primrec fun a : ℕ => add g (const (-(a : ℤ))) :=
    primrec₂_add.comp (Primrec.const g) primrec_const_neg_natCast
  have hm : Primrec fun a : ℕ => mul (add g (const (-(a : ℤ)))) (add g (const (-(a : ℤ)))) :=
    primrec₂_mul.comp hd hd
  exact primrec₂_add.comp (Primrec.const (mul e e)) hm

/-- A set of natural numbers that is Diophantine, as a set of `Fin 1 → ℕ`, is recursively
enumerable. -/
theorem rePred_of_dioph_fin_one {S : Set ℕ} (h : Dioph {v : Fin 1 → ℕ | v 0 ∈ S}) :
    REPred (· ∈ S) := by
  have hf : Computable fun a : ℕ => fun _ : Fin 1 => a :=
    (Primrec.fin_curry.2 (show Primrec₂ fun (a : ℕ) (_ : Fin 1) => a from Primrec.fst)).to_comp
  exact (Dioph.rePred h).comp hf |>.of_eq fun a => Iff.rfl

/-- An undecidable set of natural numbers reduces to the solvability of
`e(x₀, x₁, …)² + (x₀ - a)² = 0` in natural numbers, for one fixed expression `e`. -/
theorem exists_not_computablePred_reduction :
    ∃ (S : Set ℕ) (e : PolyExpr), REPred (· ∈ S) ∧ ¬ComputablePred (· ∈ S) ∧
      ∀ a, a ∈ S ↔ ∃ x : ℕ → ℕ, ((eqParam e (var 0) a).eval fun i => (x i : ℤ)) = 0 := by
  obtain ⟨S, hd, hS⟩ := Dioph.exists_not_computablePred
  have hre : REPred (· ∈ S) := rePred_of_dioph_fin_one hd
  obtain ⟨m, p, hp⟩ := Dioph.exists_poly_fin hd
  -- The parameter `v 0` becomes the variable `x 0`, the witness `t j` the variable `x (j + 1)`.
  let ι : Fin 1 ⊕ Fin m → ℕ := Sum.elim (fun _ => 0) fun j => j + 1
  obtain ⟨e, he⟩ := exists_eval_eq_poly ι p
  refine ⟨S, e, hre, hS, fun a => ?_⟩
  simp only [eval_eqParam_eq_zero_iff, eval_var, Nat.cast_inj]
  constructor
  · intro ha
    obtain ⟨t, ht⟩ := (hp fun _ => a).1 ha
    refine ⟨fun i => if i = 0 then a else if h : i - 1 < m then t ⟨i - 1, h⟩ else 0, ?_, rfl⟩
    rw [he]
    convert ht using 2
    funext j
    rcases j with j | j
    · simp [ι]
    · simp [ι, j.isLt]
  · rintro ⟨x, hx, hx0⟩
    refine (hp fun _ => a).2 ⟨fun j => x (j + 1), ?_⟩
    rw [he] at hx
    convert hx using 2
    funext j
    rcases j with j | j
    · simp [ι, hx0]
    · rfl

/-- **Hilbert's tenth problem**, uniform form for natural numbers: the solvability in natural
numbers of polynomial equations with integer coefficients is undecidable. -/
theorem not_computablePred_exists_nat_root :
    ¬ComputablePred fun p : PolyExpr => ∃ x : ℕ → ℕ, (p.eval fun i => (x i : ℤ)) = 0 := by
  obtain ⟨S, e, -, hS, he⟩ := exists_not_computablePred_reduction
  exact fun h => hS (ComputablePred.computable_of_manyOneReducible
    ⟨eqParam e (var 0), (primrec_eqParam e (var 0)).to_comp, he⟩ h)

/-- **Hilbert's tenth problem**, uniform form, as Hilbert posed it: the solvability in integers
of polynomial equations with integer coefficients is undecidable. -/
theorem not_computablePred_exists_int_root :
    ¬ComputablePred fun p : PolyExpr => ∃ x : ℕ → ℤ, p.eval x = 0 := by
  obtain ⟨S, e, -, hS, he⟩ := exists_not_computablePred_reduction
  refine fun h => hS (ComputablePred.computable_of_manyOneReducible
    ⟨eqParam (e.subst fourSquares) ((var 0).subst fourSquares),
      (primrec_eqParam _ _).to_comp, fun a => (he a).trans ?_⟩ h)
  rw [exists_nat_root_iff_exists_int_root_subst, subst_eqParam]

/-- The polynomial equations with integer coefficients and no solution in natural numbers do
not form a computably enumerable set (their complement does, so this is equivalent to
`not_computablePred_exists_nat_root`). -/
theorem not_rePred_not_exists_nat_root :
    ¬REPred fun p : PolyExpr => ¬∃ x : ℕ → ℕ, (p.eval fun i => (x i : ℤ)) = 0 := by
  intro h
  obtain ⟨S, e, hre, hS, he⟩ := exists_not_computablePred_reduction
  have hc : REPred fun a : ℕ => ¬ a ∈ S :=
    (h.comp (primrec_eqParam e (var 0)).to_comp).of_eq fun a => (not_congr (he a)).symm
  exact hS (ComputablePred.computable_iff_re_compl_re'.2 ⟨hre, hc⟩)

end PolyExpr

end Mrdp
