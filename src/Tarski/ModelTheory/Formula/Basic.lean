/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.List.Basic

/-!
# Derived connectives, free variables and universal closure

For the formulas of ordered rings of `Tarski.ModelTheory.Formula.Defs`: the derived connectives
(`Formula.top`, `Formula.bot`, `Formula.or`, `Formula.all`, finite conjunctions `Formula.conj`
and disjunctions `Formula.disj`, `n` leading quantifiers `Formula.allN`, `Formula.exN`, and the
order atom `Formula.le s t` for `s ≤ t`) with their semantics, and the term `Term.pow t k` for
`t ^ k`; the environment `joinEnv x c` that
lists `x₀, …, x_{n-1}` before `c`; a bound `varBound` on the indices of the free variables of a
term or formula, and the fact that the value of a term or formula depends only on the variables
below it (`Term.eval_congr`, `Formula.holds_congr`); the universal closure `Formula.closure φ`,
which holds iff `φ` holds under every environment (`Formula.holds_closure`); and the fact that
evaluation commutes with ring homomorphisms (`Term.eval_comp_ringHom`), so that an injective one
preserving and reflecting positivity preserves and reflects quantifier-free formulas
(`Formula.holds_comp_ringHom_of_isQF`).

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1.
-/

@[expose] public section

namespace Tarski

/-- The environment `x₀, …, x_{n-1}, c 0, c 1, …`. -/
def joinEnv {K : Type*} {n : ℕ} (x : Fin n → K) (c : ℕ → K) : ℕ → K :=
  fun i => if h : i < n then x ⟨i, h⟩ else c (i - n)

theorem joinEnv_of_lt {K : Type*} {n : ℕ} (x : Fin n → K) (c : ℕ → K) {i : ℕ} (h : i < n) :
    joinEnv x c i = x ⟨i, h⟩ := dite_eq_left h

theorem joinEnv_add {K : Type*} {n : ℕ} (x : Fin n → K) (c : ℕ → K) (j : ℕ) :
    joinEnv x c (n + j) = c j := by
  rw [joinEnv, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Extending `joinEnv x c` by `y` as the variable `var 0` is joining `Fin.cons y x` and `c`. -/
theorem consEnv_joinEnv {K : Type*} {n : ℕ} (y : K) (x : Fin n → K) (c : ℕ → K) :
    consEnv y (joinEnv x c) = joinEnv (Fin.cons y x : Fin (n + 1) → K) c := by
  funext i
  cases i with
  | zero => rw [consEnv, joinEnv_of_lt _ _ (Nat.succ_pos n)]; rfl
  | succ i =>
    rw [consEnv]
    by_cases hi : i < n
    · rw [joinEnv_of_lt _ _ hi, joinEnv_of_lt _ _ (Nat.succ_lt_succ hi)]
      exact (Fin.cons_succ (α := fun _ => K) y x ⟨i, hi⟩).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      rw [joinEnv_add, show n + j + 1 = n + 1 + j by omega, joinEnv_add]

/-- A map applied to `joinEnv x c` is `joinEnv` of the maps applied to `x` and `c`. -/
theorem comp_joinEnv {K L : Type*} {n : ℕ} (f : K → L) (x : Fin n → K) (c : ℕ → K) :
    f ∘ joinEnv x c = joinEnv (f ∘ x) (f ∘ c) := by
  funext i
  simp only [Function.comp_apply, joinEnv]
  split_ifs <;> rfl

namespace Term

/-- The term `-t`, written `(-1) * t`. -/
def neg (t : Term) : Term := mul (const (-1)) t

/-- The term `s - t`. -/
def sub (s t : Term) : Term := add s t.neg

/-- The term `t ^ k`. -/
def pow (t : Term) : ℕ → Term
  | 0 => .const 1
  | k + 1 => .mul (t.pow k) t

/-- One more than the largest index of a variable of the term (`0` if there is none). -/
def varBound : Term → ℕ
  | var n => n + 1
  | const _ => 0
  | add s t => max s.varBound t.varBound
  | mul s t => max s.varBound t.varBound

section eval

variable {K : Type*} [CommRing K] (env : ℕ → K)

@[simp] theorem eval_var (n : ℕ) : (var n).eval env = env n := rfl

@[simp] theorem eval_const (c : ℤ) : (const c).eval env = c := rfl

@[simp] theorem eval_add (s t : Term) : (add s t).eval env = s.eval env + t.eval env := rfl

@[simp] theorem eval_mul (s t : Term) : (mul s t).eval env = s.eval env * t.eval env := rfl

@[simp] theorem eval_neg (t : Term) : t.neg.eval env = -t.eval env := by
  simp only [Term.neg, eval_mul, eval_const, Int.cast_neg, Int.cast_one, neg_one_mul]

@[simp] theorem eval_sub (s t : Term) : (s.sub t).eval env = s.eval env - t.eval env := by
  simp only [Term.sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_pow (t : Term) (k : ℕ) : (t.pow k).eval env = t.eval env ^ k := by
  induction k with
  | zero => simp [Term.pow]
  | succ k ih => rw [Term.pow, Term.eval, ih, pow_succ]

/-- The value of a term depends only on the variables below its `varBound`. -/
theorem eval_congr {env env' : ℕ → K} (t : Term) (h : ∀ n < t.varBound, env n = env' n) :
    t.eval env = t.eval env' := by
  induction t with
  | var n => exact h n (Nat.lt_succ_self n)
  | const c => rfl
  | add s t ihs iht =>
    rw [eval_add, eval_add,
      ihs (fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _))),
      iht (fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _)))]
  | mul s t ihs iht =>
    rw [eval_mul, eval_mul,
      ihs (fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _))),
      iht (fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _)))]

end eval

/-- Evaluating a term commutes with a ring homomorphism. -/
theorem eval_comp_ringHom {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L) (env : ℕ → K)
    (t : Term) : t.eval (ι ∘ env) = ι (t.eval env) := by
  induction t with
  | var n => rfl
  | const c => simp [Term.eval]
  | add s t hs ht => simp [Term.eval, hs, ht]
  | mul s t hs ht => simp [Term.eval, hs, ht]

end Term

namespace Formula

/-- The true formula `0 = 0`. -/
def top : Formula := eqZero (.const 0)

/-- The false formula. -/
def bot : Formula := not top

/-- Disjunction. -/
def or (φ ψ : Formula) : Formula := not (and (not φ) (not ψ))

/-- Universal quantification; it binds the variable `var 0` of its body. -/
def all (φ : Formula) : Formula := not (ex (not φ))

/-- The conjunction of a list of formulas. -/
def conj (l : List Formula) : Formula := l.foldr and top

/-- The disjunction of a list of formulas. -/
def disj (l : List Formula) : Formula := l.foldr or bot

/-- `n` universal quantifiers in front of a formula. -/
def allN : ℕ → Formula → Formula
  | 0, φ => φ
  | n + 1, φ => allN n (all φ)

/-- `∃ x₀ … x_{n-1}, φ`, the variables `var 0, …, var (n - 1)` of `φ` being bound. -/
def exN (n : ℕ) (φ : Formula) : Formula := (allN n φ.not).not

/-- The formula `s ≤ t`, as `¬ 0 < s - t`. -/
def le (s t : Term) : Formula := not (pos (s.sub t))

/-- One more than the largest index of a free variable of the formula (`0` if there is none). -/
def varBound : Formula → ℕ
  | eqZero t => t.varBound
  | pos t => t.varBound
  | not φ => φ.varBound
  | and φ ψ => max φ.varBound ψ.varBound
  | ex φ => φ.varBound - 1

/-- The universal closure of a formula. -/
def closure (φ : Formula) : Formula := allN φ.varBound φ

section Holds

variable {K : Type*} [CommRing K] [LT K] {env : ℕ → K}

@[simp] theorem holds_eqZero (t : Term) : (eqZero t).Holds env ↔ t.eval env = 0 := Iff.rfl

@[simp] theorem holds_pos (t : Term) : (pos t).Holds env ↔ 0 < t.eval env := Iff.rfl

@[simp] theorem holds_not (φ : Formula) : φ.not.Holds env ↔ ¬φ.Holds env := Iff.rfl

@[simp] theorem holds_and (φ ψ : Formula) : (φ.and ψ).Holds env ↔ φ.Holds env ∧ ψ.Holds env :=
  Iff.rfl

@[simp] theorem holds_ex (φ : Formula) : φ.ex.Holds env ↔ ∃ x, φ.Holds (consEnv x env) := Iff.rfl

@[simp] theorem holds_top : top.Holds env := by
  change ((0 : ℤ) : K) = 0
  exact Int.cast_zero

@[simp] theorem holds_bot : ¬bot.Holds env := by
  intro h
  exact h holds_top

@[simp] theorem holds_or (φ ψ : Formula) : (φ.or ψ).Holds env ↔ φ.Holds env ∨ ψ.Holds env := by
  simp only [Formula.or, holds_not, holds_and, not_and_or, not_not]

@[simp] theorem holds_all (φ : Formula) : φ.all.Holds env ↔ ∀ x, φ.Holds (consEnv x env) := by
  simp only [Formula.all, holds_not, holds_ex, not_exists, not_not]

@[simp] theorem holds_conj (l : List Formula) : (conj l).Holds env ↔ ∀ φ ∈ l, φ.Holds env := by
  induction l with
  | nil => simp [conj]
  | cons a l ih =>
    change (a.and (conj l)).Holds env ↔ ∀ φ ∈ a :: l, φ.Holds env
    rw [holds_and, ih, List.forall_mem_cons]

@[simp] theorem holds_disj (l : List Formula) : (disj l).Holds env ↔ ∃ φ ∈ l, φ.Holds env := by
  induction l with
  | nil => simp [disj]
  | cons a l ih =>
    change (a.or (disj l)).Holds env ↔ ∃ φ ∈ a :: l, φ.Holds env
    rw [holds_or, ih]
    simp

/-- `allN n φ` holds iff `φ` holds for all values of the variables `0, …, n - 1`, the other
variables being shifted by `n`. -/
theorem holds_allN (n : ℕ) (φ : Formula) :
    (allN n φ).Holds env ↔ ∀ env' : ℕ → K, (∀ i, env' (n + i) = env i) → φ.Holds env' := by
  induction n generalizing φ env with
  | zero =>
    simp only [allN, Nat.zero_add]
    exact ⟨fun h env' henv => (funext henv : env' = env) ▸ h, fun H => H env fun _ => rfl⟩
  | succ n ih =>
    simp only [allN, ih, holds_all]
    constructor
    · intro H env' henv
      have key : consEnv (env' 0) (fun j => env' (j + 1)) = env' := funext fun j => by
        cases j <;> rfl
      rw [← key]
      exact H _ (fun i => by rw [← henv i, Nat.add_right_comm]) _
    · intro H env' henv x
      exact H _ fun i => by rw [← henv i, Nat.add_right_comm]; rfl

/-- `exN n φ` holds iff `φ` holds for some values `x₀, …, x_{n-1}` of its first `n` variables. -/
theorem holds_exN (n : ℕ) (φ : Formula) (c : ℕ → K) :
    (exN n φ).Holds c ↔ ∃ x : Fin n → K, φ.Holds (joinEnv x c) := by
  simp only [exN, holds_not, holds_allN, not_forall, not_not, exists_prop]
  constructor
  · rintro ⟨env', henv, hφ⟩
    refine ⟨fun i => env' i, ?_⟩
    convert hφ using 1
    funext i
    by_cases hi : i < n
    · rw [joinEnv_of_lt _ _ hi]
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      rw [joinEnv_add, henv j]
  · rintro ⟨x, hx⟩
    exact ⟨joinEnv x c, joinEnv_add x c, hx⟩

/-- The value of a formula depends only on the variables below its `varBound`. -/
theorem holds_congr {env' : ℕ → K} (φ : Formula) (h : ∀ n < φ.varBound, env n = env' n) :
    φ.Holds env ↔ φ.Holds env' := by
  induction φ generalizing env env' with
  | eqZero t =>
    change t.eval env = 0 ↔ t.eval env' = 0
    rw [Term.eval_congr t h]
  | pos t =>
    change 0 < t.eval env ↔ 0 < t.eval env'
    rw [Term.eval_congr t h]
  | not φ ih =>
    rw [holds_not, holds_not]
    exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    rw [holds_and, holds_and]
    exact and_congr (ihφ (fun n hn => h n (lt_of_lt_of_le hn (le_max_left _ _))))
      (ihψ (fun n hn => h n (lt_of_lt_of_le hn (le_max_right _ _))))
  | ex φ ih =>
    change (∃ x, φ.Holds (consEnv x env)) ↔ ∃ x, φ.Holds (consEnv x env')
    refine exists_congr fun x => ih (env := consEnv x env) (env' := consEnv x env') ?_
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      exact h m (by change m < φ.varBound - 1; omega)

/-- The universal closure of `φ` holds iff `φ` holds under every environment. -/
theorem holds_closure (φ : Formula) : φ.closure.Holds env ↔ ∀ env' : ℕ → K, φ.Holds env' := by
  rw [Formula.closure, holds_allN]
  constructor
  · intro H env'
    let e2 : ℕ → K := fun j => if j < φ.varBound then env' j else env (j - φ.varBound)
    have hE : ∀ i, e2 (φ.varBound + i) = env i := by
      intro i
      simp [e2]
    have hc : ∀ n < φ.varBound, env' n = e2 n := by
      intro n hn
      simp [e2, hn]
    exact (holds_congr (env := env') φ hc).mpr (H e2 hE)
  · intro H env' _
    exact H env'

end Holds

/-- `le s t` holds iff the value of `s` is at most the value of `t`. -/
@[simp] theorem holds_le {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {env : ℕ → K} (s t : Term) : (le s t).Holds env ↔ s.eval env ≤ t.eval env := by
  simp only [le, holds_not, holds_pos, Term.eval_sub, sub_pos, not_lt]

@[simp] theorem isQF_eqZero (t : Term) : (eqZero t).IsQF := trivial

@[simp] theorem isQF_pos (t : Term) : (pos t).IsQF := trivial

@[simp] theorem isQF_not {φ : Formula} : φ.not.IsQF ↔ φ.IsQF := Iff.rfl

@[simp] theorem isQF_and {φ ψ : Formula} : (φ.and ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl

@[simp] theorem not_isQF_ex (φ : Formula) : ¬φ.ex.IsQF := id

@[simp] theorem isQF_top : top.IsQF := trivial

@[simp] theorem isQF_bot : bot.IsQF := trivial

@[simp] theorem isQF_or {φ ψ : Formula} : (φ.or ψ).IsQF ↔ φ.IsQF ∧ ψ.IsQF := Iff.rfl

@[simp] theorem isQF_le (s t : Term) : (le s t).IsQF := trivial

theorem isQF_conj {l : List Formula} (h : ∀ φ ∈ l, φ.IsQF) : (conj l).IsQF := by
  induction l with
  | nil => exact isQF_top
  | cons a l ih =>
    exact isQF_and.mpr ⟨h a (by simp), ih fun φ hφ => h φ (by simp [hφ])⟩

theorem isQF_disj {l : List Formula} (h : ∀ φ ∈ l, φ.IsQF) : (disj l).IsQF := by
  induction l with
  | nil => exact isQF_bot
  | cons a l ih =>
    exact isQF_or.mpr ⟨h a (by simp), ih fun φ hφ => h φ (by simp [hφ])⟩

/-- An injective ring homomorphism that preserves and reflects positivity preserves and reflects
quantifier-free formulas. -/
theorem holds_comp_ringHom_of_isQF {K L : Type*} [CommRing K] [CommRing L] [LT K] [LT L]
    (ι : K →+* L) (hinj : Function.Injective ι) (hpos : ∀ a, 0 < ι a ↔ 0 < a) (env : ℕ → K)
    {φ : Formula} (hφ : φ.IsQF) : φ.Holds (ι ∘ env) ↔ φ.Holds env := by
  induction φ with
  | eqZero t =>
    rw [holds_eqZero, holds_eqZero, Term.eval_comp_ringHom]
    exact map_eq_zero_iff ι hinj
  | pos t =>
    rw [holds_pos, holds_pos, Term.eval_comp_ringHom]
    exact hpos _
  | not φ ih => exact not_congr (ih hφ)
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | ex φ _ => exact hφ.elim

end Formula

end Tarski
