/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList

/-!
# Differences, finite sums and reduced quadratics

`PolyList` keeps repeated terms even when their coefficients cancel. Thus subtraction preserves
both lists of variables, and reduction is a property of the displayed terms, not the polynomial
function. See `GUIDE.md`, polynomial syntax.
-/

@[expose] public section

namespace PosetLaws.PolyList

variable {σ τ : Type*} {R : Type*} [CommRing R] {S : Set σ} {P Q : PolyList σ}

/-- Subtract by negating the terms on the right, without collecting like terms. -/
def sub (P Q : PolyList σ) : PolyList σ := P ++ smul (-1) Q

/-- Add a list of polynomials in the given order. -/
def sum (l : List (PolyList σ)) : PolyList σ := l.flatten

/-- The sum of no polynomials has no terms. -/
@[simp] theorem sum_nil : sum ([] : List (PolyList σ)) = [] := rfl

/-- Each summand contributes all its terms. -/
@[simp] theorem sum_cons (P : PolyList σ) (l : List (PolyList σ)) :
    sum (P :: l) = P ++ sum l := rfl

/-- Evaluation commutes with subtraction. -/
@[simp] theorem eval_sub (μ : σ → R) (P Q : PolyList σ) :
    (P.sub Q).eval μ = P.eval μ - Q.eval μ := by
  simp [sub, sub_eq_add_neg]

/-- Evaluation commutes with a finite sum. -/
@[simp] theorem eval_sum (μ : σ → R) (l : List (PolyList σ)) :
    (sum l).eval μ = (l.map fun Q => Q.eval μ).sum := by
  simpa only [sum, List.flatMap_id, id_eq] using eval_flatMap μ l id

/-- Syntactic subtraction keeps the greater of the two degrees. -/
@[simp] theorem degree_sub (P Q : PolyList σ) : (P.sub Q).degree = max P.degree Q.degree := by
  rw [sub, degree_append, degree_smul]

/-- A common bound on the degrees bounds the sum. -/
theorem degree_sum_le {l : List (PolyList σ)} {n : ℕ} (h : ∀ P ∈ l, P.degree ≤ n) :
    (sum l).degree ≤ n := by
  simpa only [sum, List.flatMap_id] using degree_flatMap_le (Q := id) h

/-- A difference introduces no new variables. -/
theorem UsesOnly.sub (hP : UsesOnly S P) (hQ : UsesOnly S Q) : UsesOnly S (P.sub Q) :=
  hP.append (hQ.smul _)

/-- A sum introduces no new variables. -/
theorem usesOnly_sum {l : List (PolyList σ)} (h : ∀ P ∈ l, UsesOnly S P) : UsesOnly S (sum l) := by
  simpa only [sum, List.flatMap_id] using usesOnly_flatMap (F := id) h

/-- The coefficient norm of the syntax is additive even for subtraction. -/
@[simp] theorem coeffSum_sub (P Q : PolyList σ) : (P.sub Q).coeffSum = P.coeffSum + Q.coeffSum := by
  simp [sub]

/-- The coefficient norm adds over a list of summands. -/
@[simp] theorem coeffSum_sum (l : List (PolyList σ)) :
    (sum l).coeffSum = (l.map coeffSum).sum := by
  induction l <;> simp_all

/-- Degree at most two, no constant terms, and nonnegative linear coefficients. -/
def IsReducedQuadratic (Q : PolyList σ) : Prop :=
  Q.degree ≤ 2 ∧ (∀ t ∈ Q, t.2 ≠ []) ∧ ∀ t ∈ Q, t.2.length = 1 → 0 ≤ t.1

/-- Renaming preserves reduced quadratics, even if it identifies variables. -/
theorem IsReducedQuadratic.relabel (h : Q.IsReducedQuadratic) (f : σ → τ) :
    (Q.relabel f).IsReducedQuadratic := by
  refine ⟨(degree_relabel f Q).trans_le h.1, fun t ht h0 => ?_, fun t ht h1 => ?_⟩ <;>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  · exact h.2.1 u hu (List.map_eq_nil_iff.1 h0)
  · exact h.2.2 u hu (by simpa using h1)

section Computability

variable [Primcodable σ] {α : Type*} [Primcodable α]

/-- Subtraction on syntax is primitive recursive. -/
@[fun_prop] theorem primrec_sub {P Q : α → PolyList σ} (hP : Primrec P) (hQ : Primrec Q) :
    Primrec fun x => (P x).sub (Q x) :=
  (Primrec.list_append.comp hP (primrec_smul (Primrec.const (-1)) hQ)).of_eq fun _ => rfl

/-- Summing a list of polynomials is primitive recursive. -/
@[fun_prop] theorem primrec_sum {l : α → List (PolyList σ)} (hl : Primrec l) :
    Primrec fun x => sum (l x) :=
  Primrec.list_flatten.comp hl

/-- The test for a reduced quadratic is primitive recursive. -/
theorem primrecPred_isReducedQuadratic : PrimrecPred (IsReducedQuadratic (σ := σ)) := by
  have h1 : PrimrecPred fun t : ℤ × List σ => t.2 ≠ [] :=
    (Primrec.eq.comp Primrec.snd (Primrec.const [])).not
  have h2 : PrimrecPred fun t : ℤ × List σ => t.2.length = 1 → 0 ≤ t.1 :=
    ((Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)).not.or
      (Primrec.int_le.comp (Primrec.const 0) Primrec.fst)).of_eq fun t => by tauto
  exact (Primrec.nat_le.comp primrec_degree (Primrec.const 2)).and
    (h1.forall_mem_list.and h2.forall_mem_list)

end Computability

end PosetLaws.PolyList
