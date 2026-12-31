/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Tactic
public import PosetLaws.Syntax.Defs
public import PosetLaws.Tools.Algebra.ProductEstimates
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Arithmetic of integer polynomials given as syntax

`PolyList σ` is a list of monomials `(c, l)`: an integer coefficient and the list of the factors.
Sums are concatenations of lists. This file defines constants, variables, multiples, products,
powers and substitution, and for each operation it records

* the value (`PolyList.eval`), in any commutative ring; the value at integers is an integer
  (`PolyList.eval_intCast`), and values are continuous in the arguments
  (`PolyList.continuous_eval`);
* a bound for the degree (`PolyList.degree`) that does not involve the coefficients, and the degree
  of homogeneous polynomials (`PolyList.IsHomogeneous`);
* the sum of the absolute values of the coefficients (`PolyList.coeffSum`);
* the unknowns that occur (`PolyList.UsesOnly S`: all unknowns lie in `S`), and the change of the
  value under a change of their values (`PolyList.UsesOnly.abs_eval_sub_le`);
* primitive recursiveness, in the form used by the tactic `primrec`.

`PolyList.relabel f` renames the unknowns, and `PolyList.varBound` is a bound for the unknowns
`0, 1, 2, …` that occur in a polynomial.

There is no cancellation: monomials are never merged, so all four quantities are read off from the
operations.
-/

@[expose] public section

namespace PosetLaws.PolyList

variable {σ σ' : Type*}

/-! ### Operations -/

/-- The constant polynomial `c`. -/
def const (c : ℤ) : PolyList σ :=
  [(c, [])]

/-- The variable `a`. -/
def var (a : σ) : PolyList σ :=
  [(1, [a])]

/-- The multiple `c * Q`. -/
def smul (c : ℤ) (Q : PolyList σ) : PolyList σ :=
  Q.map fun t => (c * t.1, t.2)

/-- The product of two polynomials. -/
def mul (Q Q' : PolyList σ) : PolyList σ :=
  Q.flatMap fun t => Q'.map fun t' => (t.1 * t'.1, t.2 ++ t'.2)

/-- The product of a list of polynomials. -/
def prod (l : List (PolyList σ)) : PolyList σ :=
  l.foldr mul (const 1)

/-- The power `Q ^ n`. -/
def pow (Q : PolyList σ) (n : ℕ) : PolyList σ :=
  prod (List.replicate n Q)

/-- The polynomial `Q` with the polynomial `τ a` substituted for every variable `a`. -/
def subst (τ : σ → PolyList σ') (Q : PolyList σ) : PolyList σ' :=
  Q.flatMap fun t => smul t.1 (prod (t.2.map τ))

/-- The product of the empty list. -/
@[simp]
theorem prod_nil : prod ([] : List (PolyList σ)) = const 1 :=
  rfl

/-- The product of a list with a first member. -/
@[simp]
theorem prod_cons (Q : PolyList σ) (l : List (PolyList σ)) : prod (Q :: l) = mul Q (prod l) :=
  rfl

/-- Substitution into the empty sum. -/
@[simp]
theorem subst_nil (τ : σ → PolyList σ') : subst τ [] = [] :=
  rfl

/-- Substitution into a sum with a first monomial. -/
@[simp]
theorem subst_cons (τ : σ → PolyList σ') (t : ℤ × List σ) (Q : PolyList σ) :
    subst τ (t :: Q) = smul t.1 (prod (t.2.map τ)) ++ subst τ Q :=
  List.flatMap_cons

/-! ### Values -/

section Eval

variable {R : Type*} [CommRing R] (μ : σ → R)

/-- The value of a sum. -/
@[simp]
theorem eval_append (Q Q' : PolyList σ) : eval (Q ++ Q') μ = Q.eval μ + Q'.eval μ := by
  simp [eval]

/-- The value of a joined list of polynomials is the sum of the values. -/
theorem eval_flatMap {α : Type*} (l : List α) (Q : α → PolyList σ) :
    eval (l.flatMap Q) μ = (l.map fun a => (Q a).eval μ).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, eval_append, ih, List.map_cons, List.sum_cons]

/-- The value of a constant. -/
@[simp]
theorem eval_const (c : ℤ) : (const c).eval μ = c := by
  simp [const]

/-- The value of a variable. -/
@[simp]
theorem eval_var (a : σ) : (var a).eval μ = μ a := by
  simp [var]

/-- The value of a multiple. -/
@[simp]
theorem eval_smul (c : ℤ) (Q : PolyList σ) : (smul c Q).eval μ = c * Q.eval μ := by
  simp only [smul, eval, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp [mul_assoc])

/-- The value of a product. -/
@[simp]
theorem eval_mul (Q Q' : PolyList σ) : (mul Q Q').eval μ = Q.eval μ * Q'.eval μ := by
  rw [mul, eval_flatMap, eval, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  rw [eval, eval, List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t' _ => ?_)
  simp only [Function.comp_apply, List.map_append, List.prod_append, Int.cast_mul]
  ring

/-- The value of the product of a list. -/
@[simp]
theorem eval_prod (l : List (PolyList σ)) :
    (prod l).eval μ = (l.map fun Q => Q.eval μ).prod := by
  induction l with
  | nil => simp
  | cons Q l ih => simp [ih]

/-- The value of a power. -/
@[simp]
theorem eval_pow (Q : PolyList σ) (n : ℕ) : (pow Q n).eval μ = Q.eval μ ^ n := by
  simp [pow]

/-- The value after a substitution is the value at the values of the substituted polynomials. -/
@[simp]
theorem eval_subst (τ : σ → PolyList σ') (Q : PolyList σ) (ν : σ' → R) :
    (subst τ Q).eval ν = Q.eval fun a => (τ a).eval ν := by
  induction Q with
  | nil => rfl
  | cons t Q ih => simp [ih, List.map_map, Function.comp_def]

/-- A ring homomorphism maps the value at `μ` to the value at the image of `μ`. -/
theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (Q : PolyList σ) :
    f (Q.eval μ) = Q.eval fun a => f (μ a) := by
  induction Q with
  | nil => simp
  | cons t Q ih => simp [ih, map_list_prod, Function.comp_def]

/-- The value at integers is an integer. -/
theorem eval_intCast (Q : PolyList σ) (z : σ → ℤ) :
    Q.eval (fun a => (z a : R)) = (Q.eval z : ℤ) :=
  (map_eval z (Int.castRingHom R) Q).symm

/-- The value at natural numbers is an integer. -/
theorem eval_natCast (Q : PolyList σ) (n : σ → ℕ) :
    Q.eval (fun a => (n a : R)) = (Q.eval (fun a => (n a : ℤ)) : ℤ) := by
  simp [← eval_intCast]

/-- The real value at rational numbers is the rational value. -/
theorem eval_ratCast (Q : PolyList σ) (q : σ → ℚ) :
    Q.eval (fun a => (q a : ℝ)) = (Q.eval q : ℚ) :=
  (map_eval q (Rat.castHom ℝ) Q).symm

/-- The value is continuous in the arguments. -/
theorem continuous_eval [TopologicalSpace R] [IsTopologicalRing R] (Q : PolyList σ) :
    Continuous fun μ : σ → R => Q.eval μ :=
  continuous_list_sum Q fun _ _ =>
    continuous_const.mul (continuous_list_prod _ fun a _ => continuous_apply a)

end Eval

/-! ### Degrees -/

section Degree

/-- The degree of a constant. -/
@[simp]
theorem degree_const (c : ℤ) : (const c : PolyList σ).degree = 0 :=
  rfl

/-- The degree of a variable. -/
@[simp]
theorem degree_var (a : σ) : (var a).degree = 1 :=
  rfl

/-- The degree of a sum. -/
@[simp]
theorem degree_append (Q Q' : PolyList σ) :
    degree (Q ++ Q') = max Q.degree Q'.degree := by
  induction Q with
  | nil => simp
  | cons t Q ih => rw [List.cons_append, degree_cons, degree_cons, ih, max_assoc]

/-- The degree of a multiple. -/
@[simp]
theorem degree_smul (c : ℤ) (Q : PolyList σ) : (smul c Q).degree = Q.degree := by
  simp [smul, degree, Function.comp_def]

/-- The degree of a joined list of polynomials is at most a common bound of the degrees. -/
theorem degree_flatMap_le {α : Type*} {l : List α} {Q : α → PolyList σ} {n : ℕ}
    (h : ∀ a ∈ l, (Q a).degree ≤ n) : degree (l.flatMap Q) ≤ n :=
  degree_le_iff.2 fun t ht =>
    let ⟨a, ha, hta⟩ := List.mem_flatMap.1 ht
    degree_le_iff.1 (h a ha) t hta

/-- A bound for the degree of a product. -/
theorem degree_mul_le (Q Q' : PolyList σ) : (mul Q Q').degree ≤ Q.degree + Q'.degree := by
  refine degree_flatMap_le fun t ht => degree_le_iff.2 fun s hs => ?_
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hs
  rw [List.length_append]
  exact add_le_add (degree_le_iff.1 le_rfl t ht) (degree_le_iff.1 le_rfl t' ht')

/-- A bound for the degree of the product of a list. -/
theorem degree_prod_le (l : List (PolyList σ)) :
    (prod l).degree ≤ (l.map degree).sum := by
  induction l with
  | nil => simp
  | cons Q l ih =>
    rw [prod_cons, List.map_cons, List.sum_cons]
    exact (degree_mul_le _ _).trans (Nat.add_le_add_left ih _)

/-- A bound for the degree of a power. -/
theorem degree_pow_le (Q : PolyList σ) (n : ℕ) : (pow Q n).degree ≤ n * Q.degree := by
  unfold pow
  exact (degree_prod_le _).trans_eq (by simp)

/-- Substituting polynomials of degree at most `n` multiplies the degree by at most `n`. -/
theorem degree_subst_le {τ : σ → PolyList σ'} {n : ℕ} (hτ : ∀ a, (τ a).degree ≤ n)
    (Q : PolyList σ) : (subst τ Q).degree ≤ Q.degree * n := by
  refine degree_flatMap_le fun t ht => ?_
  rw [degree_smul]
  refine (degree_prod_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ n fun m hm => ?_).trans ?_
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hm
    exact hτ a
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (degree_le_iff.1 le_rfl t ht)

end Degree

/-! ### Homogeneous polynomials -/

section IsHomogeneous

variable {d e : ℕ} {Q Q' : PolyList σ}

/-- A sum of homogeneous polynomials. -/
theorem IsHomogeneous.append (hQ : Q.IsHomogeneous d) (hQ' : Q'.IsHomogeneous d) :
    IsHomogeneous d (Q ++ Q') := fun t ht =>
  (List.mem_append.1 ht).elim (hQ t) (hQ' t)

/-- A joined list of homogeneous polynomials. -/
theorem IsHomogeneous.flatMap {α : Type*} {l : List α} {F : α → PolyList σ}
    (h : ∀ a ∈ l, (F a).IsHomogeneous d) : IsHomogeneous d (l.flatMap F) := fun t ht =>
  let ⟨a, ha, hta⟩ := List.mem_flatMap.1 ht
  h a ha t hta

/-- A multiple of a homogeneous polynomial. -/
theorem IsHomogeneous.smul (hQ : Q.IsHomogeneous d) (c : ℤ) : (smul c Q).IsHomogeneous d :=
  List.forall_mem_map.2 hQ

/-- The degrees of homogeneous factors add up. -/
theorem IsHomogeneous.mul (hQ : Q.IsHomogeneous d) (hQ' : Q'.IsHomogeneous e) :
    (mul Q Q').IsHomogeneous (d + e) :=
  .flatMap fun s hs => List.forall_mem_map.2 fun t ht => by
    rw [List.length_append, hQ s hs, hQ' t ht]

/-- Substituting homogeneous polynomials of degree `e` multiplies the degree by `e`. -/
theorem IsHomogeneous.subst {τ : σ → PolyList σ'} (hQ : Q.IsHomogeneous d)
    (hτ : ∀ a, (τ a).IsHomogeneous e) : (subst τ Q).IsHomogeneous (d * e) :=
  .flatMap fun t ht => IsHomogeneous.smul (c := t.1) <| by
    rw [← hQ t ht]
    generalize t.2 = l
    induction l with
    | nil => simp [IsHomogeneous, const]
    | cons a l ih =>
      rw [List.map_cons, prod_cons, List.length_cons, add_one_mul, add_comm]
      exact (hτ a).mul ih

/-- Being homogeneous of a given degree is decidable. -/
theorem primrecPred_isHomogeneous [Primcodable σ] (d : ℕ) :
    PrimrecPred fun Q : PolyList σ => Q.IsHomogeneous d :=
  (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const d)).forall_mem_list

end IsHomogeneous

/-! ### Sums of coefficients -/

section CoeffSum

/-- The sum of the absolute values of the coefficients of a polynomial, as syntax. -/
def coeffSum (Q : PolyList σ) : ℕ :=
  (Q.map fun t => t.1.natAbs).sum

/-- The sum of the absolute values of the coefficients of the empty sum. -/
@[simp]
theorem coeffSum_nil : coeffSum ([] : PolyList σ) = 0 :=
  rfl

/-- The sum of the absolute values of the coefficients of a sum with one more monomial. -/
@[simp]
theorem coeffSum_cons (t : ℤ × List σ) (Q : PolyList σ) :
    coeffSum (t :: Q) = t.1.natAbs + coeffSum Q :=
  List.sum_cons

/-- The sum of the absolute values of the coefficients of a constant. -/
@[simp]
theorem coeffSum_const (c : ℤ) : (const c : PolyList σ).coeffSum = c.natAbs := by
  simp [const]

/-- The sum of the absolute values of the coefficients of a variable. -/
@[simp]
theorem coeffSum_var (a : σ) : (var a).coeffSum = 1 := by
  simp [var]

/-- The sum of the absolute values of the coefficients of a sum. -/
@[simp]
theorem coeffSum_append (Q Q' : PolyList σ) :
    coeffSum (Q ++ Q') = coeffSum Q + coeffSum Q' := by
  simp [coeffSum]

/-- The sum of the absolute values of the coefficients of a multiple. -/
@[simp]
theorem coeffSum_smul (c : ℤ) (Q : PolyList σ) : (smul c Q).coeffSum = c.natAbs * Q.coeffSum := by
  simp only [smul, coeffSum, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun t _ => Int.natAbs_mul _ _)

/-- The sum of the absolute values of the coefficients of a product. -/
@[simp]
theorem coeffSum_mul (Q Q' : PolyList σ) : (mul Q Q').coeffSum = Q.coeffSum * Q'.coeffSum := by
  induction Q with
  | nil => simp [mul]
  | cons t Q ih =>
    have h : mul (t :: Q) Q' = Q'.map (fun t' => (t.1 * t'.1, t.2 ++ t'.2)) ++ mul Q Q' :=
      List.flatMap_cons
    have h' : coeffSum (Q'.map fun t' => (t.1 * t'.1, t.2 ++ t'.2)) = t.1.natAbs * Q'.coeffSum := by
      simp only [coeffSum, List.map_map, Function.comp_def, Int.natAbs_mul, List.sum_map_mul_left]
    rw [h, coeffSum_append, ih, h', coeffSum_cons, add_mul]

/-- The sum of the absolute values of the coefficients of the product of a list. -/
@[simp]
theorem coeffSum_prod (l : List (PolyList σ)) : (prod l).coeffSum = (l.map coeffSum).prod := by
  induction l with
  | nil => simp
  | cons Q l ih => simp [ih]

/-- The sum of the absolute values of the coefficients of a power. -/
@[simp]
theorem coeffSum_pow (Q : PolyList σ) (n : ℕ) : (pow Q n).coeffSum = Q.coeffSum ^ n := by
  simp [pow]

end CoeffSum

/-! ### Variables -/

section UsesOnly

/-- Every variable that occurs in the polynomial `Q` lies in `S`. -/
def UsesOnly (S : Set σ) (Q : PolyList σ) : Prop :=
  ∀ t ∈ Q, ∀ a ∈ t.2, a ∈ S

variable {S : Set σ} {Q Q' : PolyList σ}

/-- The variables of the empty sum. -/
theorem usesOnly_nil : UsesOnly S [] := by
  simp [UsesOnly]

/-- The variables of a sum with a first monomial. -/
theorem usesOnly_cons {t : ℤ × List σ} :
    UsesOnly S (t :: Q) ↔ (∀ a ∈ t.2, a ∈ S) ∧ UsesOnly S Q :=
  List.forall_mem_cons

/-- The variables of a constant. -/
theorem usesOnly_const (c : ℤ) : UsesOnly S (const c) := by
  simp [UsesOnly, const]

/-- The variables of a variable. -/
theorem usesOnly_var {a : σ} (ha : a ∈ S) : UsesOnly S (var a) := by
  simpa [UsesOnly, var] using ha

/-- Enlarging the set of variables. -/
theorem UsesOnly.mono {S' : Set σ} (h : UsesOnly S Q) (hS : S ⊆ S') : UsesOnly S' Q :=
  fun t ht a ha => hS (h t ht a ha)

/-- The variables of a joined list of polynomials. -/
theorem usesOnly_flatMap {α : Type*} {l : List α} {F : α → PolyList σ}
    (h : ∀ a ∈ l, UsesOnly S (F a)) : UsesOnly S (l.flatMap F) := fun t ht =>
  let ⟨a, ha, hta⟩ := List.mem_flatMap.1 ht
  h a ha t hta

/-- The variables of a sum. -/
theorem UsesOnly.append (h : UsesOnly S Q) (h' : UsesOnly S Q') : UsesOnly S (Q ++ Q') :=
  fun t ht => (List.mem_append.1 ht).elim (h t) (h' t)

/-- The variables of a multiple. -/
theorem UsesOnly.smul (h : UsesOnly S Q) (c : ℤ) : UsesOnly S (PolyList.smul c Q) := fun _ ht =>
  let ⟨t', ht', e⟩ := List.mem_map.1 ht
  e ▸ h t' ht'

/-- The variables of a product. -/
theorem UsesOnly.mul (h : UsesOnly S Q) (h' : UsesOnly S Q') : UsesOnly S (PolyList.mul Q Q') :=
  usesOnly_flatMap fun t ht _ hs => by
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hs
    exact fun a ha => (List.mem_append.1 ha).elim (h t ht a) (h' t' ht' a)

/-- The variables of the product of a list. -/
theorem usesOnly_prod {l : List (PolyList σ)} (h : ∀ Q ∈ l, UsesOnly S Q) :
    UsesOnly S (prod l) := by
  induction l with
  | nil => exact usesOnly_const 1
  | cons Q l ih =>
    rw [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

/-- The variables of a power. -/
theorem UsesOnly.pow (h : UsesOnly S Q) (n : ℕ) : UsesOnly S (PolyList.pow Q n) :=
  usesOnly_prod fun _ hQ => List.eq_of_mem_replicate hQ ▸ h

/-- The variables after a substitution are variables of the substituted polynomials. -/
theorem UsesOnly.subst {S' : Set σ'} {τ : σ → PolyList σ'} (h : UsesOnly S Q)
    (hτ : ∀ a ∈ S, UsesOnly S' (τ a)) : UsesOnly S' (PolyList.subst τ Q) :=
  usesOnly_flatMap fun t ht => (usesOnly_prod fun _ hR => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hR
    exact hτ a (h t ht a ha)).smul _

/-- The value of a polynomial depends only on the values of its variables. -/
theorem UsesOnly.eval_congr {R : Type*} [CommRing R] (h : UsesOnly S Q) {μ ν : σ → R}
    (hμ : ∀ a ∈ S, μ a = ν a) :
    Q.eval μ = Q.eval ν :=
  congrArg List.sum <| List.map_congr_left fun t ht => by
    rw [List.map_congr_left fun a ha => hμ a (h t ht a ha)]

/-- **Change of the value.** If two families of arguments have absolute values at most `T`, where
`T ≥ 1`, and differ by at most `ε`, then the values of `Q` differ by at most
`‖Q‖₁ m T ^ (m - 1) ε`, where `m` is a bound for the degree. -/
theorem UsesOnly.abs_eval_sub_le (hQ : UsesOnly S Q) {m : ℕ} (hm : Q.degree ≤ m) {μ ν : σ → ℝ}
    {T ε : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε) (hμ : ∀ a ∈ S, |μ a| ≤ T) (hν : ∀ a ∈ S, |ν a| ≤ T)
    (h : ∀ a ∈ S, |μ a - ν a| ≤ ε) :
    |Q.eval μ - Q.eval ν| ≤ Q.coeffSum * m * T ^ (m - 1) * ε := by
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  induction Q with
  | nil => simp
  | cons t Q ih =>
    rw [usesOnly_cons] at hQ
    rw [degree_cons, max_le_iff] at hm
    have h₁ : |(t.2.map μ).prod - (t.2.map ν).prod| ≤ m * T ^ (m - 1) * ε :=
      (List.abs_prod_map_sub_prod_map_le_of_abs_sub_le t.2 (fun a ha => hμ a (hQ.1 a ha))
        (fun a ha => hν a (hQ.1 a ha)) fun a ha => h a (hQ.1 a ha)).trans (by
          gcongr
          exacts [hm.1, hm.1])
    rw [eval_cons, eval_cons, coeffSum_cons]
    calc |(t.1 * (t.2.map μ).prod + eval Q μ) - (t.1 * (t.2.map ν).prod + eval Q ν)|
        = |t.1 * ((t.2.map μ).prod - (t.2.map ν).prod) + (eval Q μ - eval Q ν)| := by ring_nf
      _ ≤ |(t.1 : ℝ)| * (m * T ^ (m - 1) * ε) + coeffSum Q * m * T ^ (m - 1) * ε := by
          refine (abs_add_le _ _).trans (add_le_add ?_ (ih hQ.2 hm.2))
          rw [abs_mul]
          gcongr
      _ = _ := by
          rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
          ring

/-- The value at a point whose coordinates in `S` are integers is an integer. -/
theorem UsesOnly.exists_int_eval_eq {R : Type*} [CommRing R] (h : UsesOnly S Q) {μ : σ → R}
    (hμ : ∀ a ∈ S, ∃ z : ℤ, μ a = z) : ∃ z : ℤ, Q.eval μ = z := by
  classical
  choose! z hz using hμ
  exact ⟨Q.eval z, (h.eval_congr hz).trans (eval_intCast Q z)⟩

end UsesOnly

/-! ### Renaming the variables -/

section Relabel

/-- Rename the variables of a polynomial by `f`. -/
def relabel (f : σ → σ') (Q : PolyList σ) : PolyList σ' :=
  Q.map fun m => (m.1, m.2.map f)

/-- The value after renaming: the vector is read through `f`. -/
theorem eval_relabel {R : Type*} [CommRing R] (f : σ → σ') (Q : PolyList σ) (μ : σ' → R) :
    (Q.relabel f).eval μ = Q.eval (μ ∘ f) := by
  simp [relabel, eval, Function.comp_def]

/-- Renaming keeps the degree. -/
theorem degree_relabel (f : σ → σ') (Q : PolyList σ) : (Q.relabel f).degree = Q.degree := by
  simp [relabel, degree, Function.comp_def]

/-- Renaming by a primitive recursive map is primitive recursive. -/
theorem primrec_relabel [Primcodable σ] [Primcodable σ'] {f : σ → σ'} (hf : Primrec f) :
    Primrec (relabel f) :=
  Primrec.list_map Primrec.id ((Primrec.fst.comp Primrec.snd).pair
    (Primrec.list_map (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.snd).to₂)).to₂

end Relabel

/-! ### Computability -/

section Primrec

variable [Primcodable σ] [Primcodable σ'] {α : Type*} [Primcodable α]

/-- `const` is primitive recursive. -/
@[fun_prop]
theorem primrec_const {c : α → ℤ} (hc : Primrec c) :
    Primrec fun x => (const (c x) : PolyList σ) := by
  unfold const
  primrec

/-- `var` is primitive recursive. -/
@[fun_prop]
theorem primrec_var {a : α → σ} (ha : Primrec a) : Primrec fun x => var (a x) := by
  unfold var
  primrec

/-- `smul` is primitive recursive. -/
@[fun_prop]
theorem primrec_smul {c : α → ℤ} {Q : α → PolyList σ} (hc : Primrec c) (hQ : Primrec Q) :
    Primrec fun x => smul (c x) (Q x) := by
  unfold smul
  primrec

/-- `mul` is primitive recursive. -/
@[fun_prop]
theorem primrec_mul {Q Q' : α → PolyList σ} (hQ : Primrec Q) (hQ' : Primrec Q') :
    Primrec fun x => mul (Q x) (Q' x) := by
  unfold mul
  primrec

/-- `prod` is primitive recursive. -/
@[fun_prop]
theorem primrec_prod {l : α → List (PolyList σ)} (hl : Primrec l) :
    Primrec fun x => prod (l x) :=
  have h : Primrec fun y : α × PolyList σ × PolyList σ => mul y.2.1 y.2.2 := by primrec
  Primrec.list_foldr hl (Primrec.const _) h.to₂

/-- `pow` is primitive recursive. -/
@[fun_prop]
theorem primrec_pow {Q : α → PolyList σ} {n : α → ℕ} (hQ : Primrec Q) (hn : Primrec n) :
    Primrec fun x => pow (Q x) (n x) := by
  have h : Primrec fun x => prod ((List.range (n x)).map fun _ => Q x) := by primrec
  exact h.of_eq fun x => by rw [List.map_const', List.length_range, pow]

/-- `subst` is primitive recursive. -/
@[fun_prop]
theorem primrec_subst {τ : α → σ → PolyList σ'} {Q : α → PolyList σ}
    (hτ : Primrec fun y : α × σ => τ y.1 y.2) (hQ : Primrec Q) :
    Primrec fun x => subst (τ x) (Q x) := by
  unfold subst
  primrec

/-- The degree is primitive recursive. -/
theorem primrec_degree : Primrec (degree : PolyList σ → ℕ) :=
  (Primrec.list_foldr (Primrec.list_map Primrec.id
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

/-- The degree is primitive recursive, in the form used by the tactic `primrec`. -/
@[fun_prop]
theorem fun_primrec_degree {Q : α → PolyList σ} (hQ : Primrec Q) :
    Primrec fun x => (Q x).degree :=
  primrec_degree.comp hQ

/-- `coeffSum` is primitive recursive. -/
@[fun_prop]
theorem primrec_coeffSum {Q : α → PolyList σ} (hQ : Primrec Q) :
    Primrec fun x => (Q x).coeffSum := by
  unfold coeffSum
  primrec

end Primrec

/-! ### A bound for the unknowns -/

/-- A bound for the unknowns: every unknown that occurs in `P` is below `P.varBound`. -/
def varBound (P : PolyList ℕ) : ℕ :=
  (P.flatMap (·.2)).foldr (fun i m => max (i + 1) m) 0

theorem lt_varBound {P : PolyList ℕ} {t : ℤ × List ℕ} (ht : t ∈ P) {i : ℕ} (hi : i ∈ t.2) :
    i < P.varBound := by
  have key : ∀ l : List ℕ, i ∈ l → i < l.foldr (fun i m => max (i + 1) m) 0 := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      rw [List.foldr_cons, lt_max_iff]
      rcases List.mem_cons.1 hl with rfl | h
      exacts [.inl (Nat.lt_succ_self _), .inr (ih h)]
  exact key _ (List.mem_flatMap.2 ⟨t, ht, hi⟩)

theorem primrec_varBound : Primrec varBound :=
  Primrec.list_foldr (Primrec.list_flatMap Primrec.id (Primrec.snd.comp Primrec.snd).to₂)
    (Primrec.const 0) (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

end PosetLaws.PolyList
