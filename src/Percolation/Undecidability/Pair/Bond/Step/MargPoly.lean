/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Enumeration.PairViolation
public import Percolation.Undecidability.Reduction.Monitor.Polynomial
public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Syntax.RatPolyFun

/-!
# Polynomials in pairs and prescribed marginals

The variables form a finite disjoint union, with a summand for each listed marginal and
one for the whole pair matrix. Each variable is the probability of an event on partitions.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair

/-- A list of labelled sets of terminals to be read as marginals. -/
abbrev MargSpec (n : ℕ) := List (Σ k : ℕ, Fin k ↪ Fin n)

variable {n m k : ℕ}

/-- Transport a list of readings to a larger network. -/
def MargSpec.mapLabels (f : Fin n ↪ Fin m) (ms : MargSpec n) : MargSpec m :=
  ms.map fun s => ⟨s.1, s.2.trans f⟩

/-- Variables of the specified marginals followed by the matrix entries. -/
def MargVar : MargSpec n → Type
  | [] => Fin n × Fin n
  | s :: ms => Setoid (Fin s.1) ⊕ MargVar ms

/-- There are only finitely many coordinates at a fixed layout. -/
instance (ms : MargSpec n) : Finite (MargVar ms) := by
  induction ms with
  | nil => exact inferInstanceAs (Finite (Fin n × Fin n))
  | cons s ms ih => exact inferInstanceAs (Finite (Setoid (Fin s.1) ⊕ MargVar ms))

/-- Use a fixed finite numbering for the polynomial variables. -/
noncomputable instance (ms : MargSpec n) : Primcodable (MargVar ms) :=
  letI := Fintype.ofFinite (MargVar ms)
  Primcodable.ofEquiv (Fin (Fintype.card (MargVar ms))) (Fintype.equivFin _)

/-- Read either a marginal atom or a matrix entry. -/
noncomputable def evalMarg (ms : MargSpec n) (μ : Setoid (Fin n) → ℝ) : MargVar ms → ℝ :=
  match ms with
  | [] => connMatrix μ
  | s :: rest => Sum.elim (lawComap s.2 μ) (evalMarg rest μ)

/-- For an empty list of marginals only pair readings remain. -/
@[simp] theorem evalMarg_nil (μ : Setoid (Fin n) → ℝ) : evalMarg [] μ = connMatrix μ := rfl

/-- A variable of the first marginal. -/
def headVar (f : Fin k ↪ Fin n) (ms : MargSpec n) (π : Setoid (Fin k)) :
    MargVar (⟨k, f⟩ :: ms) := Sum.inl π

/-- Shift an existing variable past a new marginal. -/
def tailVar (f : Fin k ↪ Fin n) {ms : MargSpec n} (v : MargVar ms) :
    MargVar (⟨k, f⟩ :: ms) := Sum.inr v

/-- Reading a head variable amounts to restricting the law. -/
@[simp] theorem evalMarg_head (f : Fin k ↪ Fin n) (ms : MargSpec n) (μ : Setoid (Fin n) → ℝ)
    (π : Setoid (Fin k)) : evalMarg _ μ (headVar f ms π) = lawComap f μ π := rfl

/-- Adding a marginal does not affect the remaining readings. -/
@[simp] theorem evalMarg_tail (f : Fin k ↪ Fin n) {ms : MargSpec n} (μ : Setoid (Fin n) → ℝ)
    (v : MargVar ms) : evalMarg _ μ (tailVar f v) = evalMarg ms μ v := rfl

/-- A matrix entry, independently of the number of marginals. -/
def pairVar (ms : MargSpec n) (i j : Fin n) : MargVar ms :=
  match ms with
  | [] => (i, j)
  | _ :: rest => Sum.inr (pairVar rest i j)

/-- Reading a pair variable gives its connection probability. -/
@[simp] theorem evalMarg_pairVar (ms : MargSpec n) (μ : Setoid (Fin n) → ℝ) (i j : Fin n) :
    evalMarg ms μ (pairVar ms i j) = connProb μ i j := by
  induction ms with
  | nil => rfl
  | cons s rest ih => exact ih

/-- Transport the whole alphabet along a terminal embedding. -/
def liftVar (f : Fin n ↪ Fin m) (ms : MargSpec n) : MargVar ms → MargVar (ms.mapLabels f) :=
  match ms with
  | [] => Prod.map f f
  | _ :: rest => Sum.map id (liftVar f rest)

/-- Relabelling variables is dual to taking a trace. -/
@[simp] theorem evalMarg_liftVar (f : Fin n ↪ Fin m) (ms : MargSpec n)
    (μ : Setoid (Fin m) → ℝ) (v : MargVar ms) :
    evalMarg _ μ (liftVar f ms v) = evalMarg ms (lawComap f μ) v := by
  induction ms with
  | nil => exact (connProb_lawComap f μ v.1 v.2).symm
  | cons s rest ih =>
    change Setoid (Fin s.1) ⊕ MargVar rest at v
    cases v with
    | inl π => exact congrFun (lawComap_comp f s.2 μ) π
    | inr w => exact ih w

/-- Event represented by a single variable. -/
def margEvent (ms : MargSpec n) : MargVar ms → Set (Setoid (Fin n)) :=
  match ms with
  | [] => fun e => {π | π e.1 e.2}
  | s :: rest => Sum.elim (fun σ => {π | π.comap s.2 = σ}) (margEvent rest)

/-- Each reading is an event probability. -/
theorem evalMarg_apply (ms : MargSpec n) (μ : Setoid (Fin n) → ℝ) (v : MargVar ms) :
    evalMarg ms μ v = lawProb μ (margEvent ms v) := by
  induction ms with
  | nil => rfl
  | cons s rest ih =>
    change Setoid (Fin s.1) ⊕ MargVar rest at v
    cases v with
    | inl π => exact lawComap_apply_eq_lawProb s.2 μ π
    | inr w => exact ih w

/-- The vector of readings depends continuously on the law. -/
theorem continuous_evalMarg (ms : MargSpec n) : Continuous (evalMarg ms) :=
  continuous_pi fun v => by simp only [evalMarg_apply]; exact continuous_lawProb _

/-- Every reading on a bond law belongs to the unit interval. -/
theorem evalMarg_mem_Icc (ms : MargSpec n) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ bondClosure (Fin n)) (v : MargVar ms) : evalMarg ms μ v ∈ Set.Icc (0 : ℝ) 1 := by
  rw [evalMarg_apply]
  obtain ⟨h, hs⟩ := bondClosure_subset_simplex hμ
  exact ⟨lawProb_nonneg h _, lawProb_le_one h hs _⟩

/-- Pull a polynomial on readings back to a polynomial on the law itself. -/
noncomputable def margToPartPoly (ms : MargSpec n) (P : PolyList (MargVar ms)) :
    PolyList (Setoid (Fin n)) := P.subst (fun v => lawProbPoly (margEvent ms v))

/-- The fixed finite substitution is primitive recursive. -/
theorem primrec_margToPartPoly (ms : MargSpec n) : Primrec (margToPartPoly ms) :=
  PolyList.primrec_subst (τ := fun _ v => lawProbPoly (margEvent ms v))
    ((Primrec.dom_finite (fun v => lawProbPoly (margEvent ms v))).comp Primrec.snd) Primrec.id

/-- Exact evaluation after pullback. -/
@[simp] theorem eval_margToPartPoly (ms : MargSpec n) (P : PolyList (MargVar ms))
    (μ : Setoid (Fin n) → ℝ) : (margToPartPoly ms P).eval μ = P.eval (evalMarg ms μ) := by
  rw [margToPartPoly, PolyList.eval_subst]
  exact congrArg P.eval (funext fun v => (eval_lawProbPoly _ _).trans (evalMarg_apply ms μ v).symm)

/-- Strict positivity of a polynomial at the readings of some finite bond network. -/
def IsPosSomewhere (ms : MargSpec n) (P : PolyList (MargVar ms)) : Prop :=
  ∃ μ ∈ bondLaws (Fin n), 0 < P.eval (evalMarg ms μ)

/-- Witness criterion for strict positivity. -/
theorem isPosSomewhere_iff (ms : MargSpec n) (P : PolyList (MargVar ms)) :
    IsPosSomewhere ms P ↔ ∃ μ ∈ bondLaws (Fin n), 0 < P.eval (evalMarg ms μ) := Iff.rfl

/-! ### Rational functions of a prescribed set of readings -/

variable {X V : Type*}

/-- Functions representable on `s` by fractions of rational polynomials in the readings `x`,
with no poles on `s`. Values outside `s` are unrestricted. -/
noncomputable def readingFractions (x : X → V → ℝ) (s : Set X) : Subalgebra ℚ (X → ℝ) where
  carrier := {f | ∃ p ∈ ratPolyFun (Set.univ : Set V), ∃ d ∈ ratPolyFun (Set.univ : Set V),
    ∀ a ∈ s, d (x a) ≠ 0 ∧ f a = p (x a) / d (x a)}
  algebraMap_mem' q := ⟨_, Subalgebra.algebraMap_mem _ q, 1, one_mem _, fun _ _ =>
    ⟨one_ne_zero, (div_one _).symm⟩⟩
  add_mem' := by
    rintro f g ⟨p, hp, d, hd, hf⟩ ⟨q, hq, e, he, hg⟩
    refine ⟨p * e + d * q, add_mem (mul_mem hp he) (mul_mem hd hq), d * e, mul_mem hd he,
      fun a ha => ⟨mul_ne_zero (hf a ha).1 (hg a ha).1, ?_⟩⟩
    rw [Pi.add_apply, (hf a ha).2, (hg a ha).2]
    exact div_add_div _ _ (hf a ha).1 (hg a ha).1
  mul_mem' := by
    rintro f g ⟨p, hp, d, hd, hf⟩ ⟨q, hq, e, he, hg⟩
    refine ⟨p * q, mul_mem hp hq, d * e, mul_mem hd he,
      fun a ha => ⟨mul_ne_zero (hf a ha).1 (hg a ha).1, ?_⟩⟩
    rw [Pi.mul_apply, (hf a ha).2, (hg a ha).2]
    exact div_mul_div_comm _ _ _ _

namespace readingFractions

variable {x : X → V → ℝ} {s : Set X} {f g : X → ℝ}

/-- A fraction needs just one denominator, nonzero at all readings in the set. -/
theorem mem_iff : f ∈ readingFractions x s ↔
    ∃ p ∈ ratPolyFun (Set.univ : Set V), ∃ d ∈ ratPolyFun (Set.univ : Set V),
      ∀ a ∈ s, d (x a) ≠ 0 ∧ f a = p (x a) / d (x a) := Iff.rfl

/-- Every input reading has denominator one. -/
theorem coord (x : X → V → ℝ) (s : Set X) (v : V) : (fun a => x a v) ∈ readingFractions x s :=
  ⟨_, coord_mem_ratPolyFun (Set.mem_univ v), 1, one_mem _, fun _ _ =>
    ⟨one_ne_zero, (div_one _).symm⟩⟩

/-- Division is allowed by a function with no zeros on the domain. -/
theorem div (hf : f ∈ readingFractions x s) (hg : g ∈ readingFractions x s)
    (hne : ∀ a ∈ s, g a ≠ 0) : (fun a => f a / g a) ∈ readingFractions x s := by
  obtain ⟨q, hq, e, he, hg⟩ := hg
  simp only [div_eq_mul_inv]
  refine mul_mem hf (show (fun a => (g a)⁻¹) ∈ readingFractions x s from ?_)
  refine ⟨e, he, q, hq, fun a ha => ⟨?_, ?_⟩⟩
  · exact (div_ne_zero_iff.mp ((hg a ha).2 ▸ hne a ha : q (x a) / e (x a) ≠ 0)).1
  · simp only [(hg a ha).2, inv_div]

/-- Summing a finite family of functions in a subalgebra pointwise. -/
theorem sum_mem {ι : Type*} {A : Subalgebra ℚ (X → ℝ)} {t : Finset ι}
    {u : X → ι → ℝ} (h : ∀ i ∈ t, (fun a => u a i) ∈ A) : (fun a => ∑ i ∈ t, u a i) ∈ A := by
  rw [show (fun a => ∑ i ∈ t, u a i) = ∑ i ∈ t, fun a => u a i from
    funext fun a => (Finset.sum_apply a t (fun i a => u a i)).symm]
  exact A.sum_mem h

/-- Multiplying a finite family of functions in a subalgebra pointwise. -/
theorem prod_mem {ι : Type*} {A : Subalgebra ℚ (X → ℝ)} {t : Finset ι}
    {u : X → ι → ℝ} (h : ∀ i ∈ t, (fun a => u a i) ∈ A) : (fun a => ∏ i ∈ t, u a i) ∈ A := by
  rw [show (fun a => ∏ i ∈ t, u a i) = ∏ i ∈ t, fun a => u a i from
    funext fun a => (Finset.prod_apply a t (fun i a => u a i)).symm]
  exact A.prod_mem h

end readingFractions

end Percolation.BondPair
