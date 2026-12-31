/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Syntax.RatForm.Complexity

/-!
# Substitution of rational expressions into an integer polynomial

Outline: `GUIDE.md` §10.15.

`PolyList.comp n g Q q` is the rational expression `Q (q 0, …, q (n - 1))` for an integer polynomial
`Q` of degree at most `g` in the unknowns `0, …, n - 1`. All monomials are written over the common
denominator `(∏ⱼ Mⱼ) ^ (g + 1)` of the arguments `q j = Nⱼ / Mⱼ`. Hence the degree is at most
`(g + 1) ∑ⱼ deg (q j)` (`PolyList.degree_comp_le`), whatever the number of monomials and the
coefficients of `Q`; adding the monomials as separate fractions would not have this property.
-/

@[expose] public section

open Percolation

namespace PosetLaws.PolyList

variable {V : Type*}

/-- The product `∏ⱼ Mⱼ` of the denominators of `q 0, …, q (n - 1)`. -/
def commonDen (n : ℕ) (q : ℕ → RatForm V) : PolyList V :=
  prod ((List.range n).map fun j => (q j).den)

/-- The numerator `Nⱼ ∏_{i ≠ j} Mᵢ` of `q j` over the common denominator. -/
def commonNum (n : ℕ) (q : ℕ → RatForm V) (j : ℕ) : PolyList V :=
  mul (q j).num (prod ((List.range n).map fun i => if i = j then const 1 else (q i).den))

/-- The rational expression `Q (q 0, …, q (n - 1))` for an integer polynomial `Q` of degree at most
`g`, over the common denominator `(∏ⱼ Mⱼ) ^ (g + 1)`. -/
def comp (n g : ℕ) (Q : PolyList ℕ) (q : ℕ → RatForm V) : RatForm V where
  num := Q.flatMap fun t => smul t.1 <|
    mul (prod (t.2.map (commonNum n q))) (pow (commonDen n q) (g + 1 - t.2.length))
  den := pow (commonDen n q) (g + 1)

variable {n g : ℕ} {Q : PolyList ℕ} {q : ℕ → RatForm V}

section Eval

variable {μ : V → ℝ}

private theorem eval_commonDen :
    (commonDen n q).eval μ = ∏ j ∈ Finset.range n, (q j).den.eval μ := by
  rw [commonDen, eval_prod, List.map_map, ← List.prod_map_range]
  rfl

private theorem commonDen_ne_zero_iff :
    (commonDen n q).eval μ ≠ 0 ↔ ∀ j < n, (q j).Defined μ := by
  simp only [eval_commonDen, Finset.prod_ne_zero_iff, Finset.mem_range, RatForm.Defined]

private theorem eval_commonNum {j : ℕ} (hj : j < n) (h : (q j).Defined μ) :
    (commonNum n q j).eval μ = (q j).eval μ * (commonDen n q).eval μ := by
  have h₁ : (commonDen n q).eval μ = (q j).den.eval μ *
      ∏ i ∈ Finset.range n, if i = j then 1 else (q i).den.eval μ := by
    have h₂ : (q j).den.eval μ = ∏ i ∈ Finset.range n, if i = j then (q i).den.eval μ else 1 := by
      rw [Finset.prod_ite_eq' (Finset.range n) j, ite_eq_left (Finset.mem_range.2 hj)]
    rw [eval_commonDen, h₂, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  rw [h₁, commonNum, eval_mul, eval_prod, List.map_map, ← List.prod_map_range, RatForm.eval_def,
    ← mul_assoc, div_mul_cancel₀ _ h]
  refine congrArg _ (congrArg List.prod (List.map_congr_left fun i _ => ?_))
  rw [Function.comp_apply]
  split_ifs <;> simp

/-- The substitution is defined exactly if all arguments are defined. -/
@[simp]
theorem defined_comp : (comp n g Q q).Defined μ ↔ ∀ j < n, (q j).Defined μ := by
  rw [RatForm.Defined, comp, eval_pow, pow_ne_zero_iff g.succ_ne_zero, commonDen_ne_zero_iff]

/-- **The value of the substitution** is the value of `Q` at the values of the arguments. -/
theorem eval_comp (hQ : Q.UsesOnly {j | j < n}) (hg : Q.degree ≤ g)
    (h : ∀ j < n, (q j).Defined μ) :
    (comp n g Q q).eval μ = Q.eval fun j => (q j).eval μ := by
  have hE := commonDen_ne_zero_iff.2 h
  rw [RatForm.eval_def, comp, eval_pow, div_eq_iff (pow_ne_zero _ hE), eval_flatMap,
    PolyList.eval, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hprod : ∀ l : List ℕ, (∀ j ∈ l, j < n) → (prod (l.map (commonNum n q))).eval μ =
      (l.map fun j => (q j).eval μ).prod * (commonDen n q).eval μ ^ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.forall_mem_cons] at hl
      rw [List.map_cons, prod_cons, eval_mul, ih hl.2, eval_commonNum hl.1 (h j hl.1),
        List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      ring
  have hlen : t.2.length ≤ g + 1 := ((degree_le_iff.1 hg) t ht).trans g.le_succ
  rw [eval_smul, eval_mul, hprod _ (hQ t ht), eval_pow, mul_assoc, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' hlen]

end Eval

private theorem degree_commonDen_le :
    (commonDen n q).degree ≤ ((List.range n).map fun j => (q j).degree).sum := by
  refine (degree_prod_le _).trans ?_
  rw [List.map_map]
  exact List.sum_le_sum fun j _ => (q j).den_degree_le

private theorem degree_commonNum_le {j : ℕ} (hj : j < n) :
    (commonNum n q j).degree ≤ ((List.range n).map fun j => (q j).degree).sum := by
  have h₁ : (q j).num.degree =
      ((List.range n).map fun i => if i = j then (q i).num.degree else 0).sum := by
    rw [List.sum_map_range, Finset.sum_ite_eq' (Finset.range n) j,
      ite_eq_left (Finset.mem_range.2 hj)]
  refine (degree_mul_le _ _).trans ((add_le_add h₁.le (degree_prod_le _)).trans ?_)
  rw [List.map_map, ← List.sum_map_add]
  refine List.sum_le_sum fun i _ => ?_
  rw [Function.comp_apply]
  split_ifs
  · simpa using (q i).num_degree_le
  · simpa using (q i).den_degree_le

/-- **The degree of the substitution** is at most `(g + 1) ∑ⱼ deg (q j)`. -/
theorem degree_comp_le (hQ : Q.UsesOnly {j | j < n}) (hg : Q.degree ≤ g) :
    (comp n g Q q).degree ≤ (g + 1) * ((List.range n).map fun j => (q j).degree).sum := by
  set S := ((List.range n).map fun j => (q j).degree).sum
  refine max_le (degree_flatMap_le fun t ht => ?_)
    ((degree_pow_le _ _).trans (Nat.mul_le_mul_left _ degree_commonDen_le))
  have hlen : t.2.length ≤ g + 1 := ((degree_le_iff.1 hg) t ht).trans g.le_succ
  have h₁ : (prod (t.2.map (commonNum n q))).degree ≤ t.2.length * S := by
    refine (degree_prod_le _).trans ((List.sum_le_length_nsmul _ S fun m hm => ?_).trans_eq ?_)
    · simp only [List.map_map, List.mem_map] at hm
      obtain ⟨j, hj, rfl⟩ := hm
      exact degree_commonNum_le (hQ t ht j hj)
    · rw [List.length_map, List.length_map, smul_eq_mul]
  have h₂ : (pow (commonDen n q) (g + 1 - t.2.length)).degree ≤ (g + 1 - t.2.length) * S :=
    (degree_pow_le _ _).trans (Nat.mul_le_mul_left _ degree_commonDen_le)
  rw [degree_smul]
  refine (degree_mul_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [← add_mul, Nat.add_sub_cancel' hlen]

/-- The variables of the substitution are variables of the arguments. -/
theorem usesOnly_comp {S : Set V} (hQ : Q.UsesOnly {j | j < n})
    (hq : ∀ j < n, (q j).UsesOnly S) : (comp n g Q q).UsesOnly S := by
  have hden : (commonDen n q).UsesOnly S :=
    usesOnly_prod (List.forall_mem_map.2 fun j hj => (hq j (List.mem_range.1 hj)).2)
  refine ⟨usesOnly_flatMap fun t ht => ((usesOnly_prod (List.forall_mem_map.2 fun j hj => ?_)).mul
    (hden.pow _)).smul _, hden.pow _⟩
  refine (hq j (hQ t ht j hj)).1.mul (usesOnly_prod (List.forall_mem_map.2 fun i hi => ?_))
  split_ifs
  exacts [usesOnly_const 1, (hq i (List.mem_range.1 hi)).2]

/-- **The substitution is primitive recursive** in the polynomial, the arguments, their number and
the bound for the degree. -/
@[fun_prop]
theorem primrec_comp [Primcodable V] {α : Type*} [Primcodable α] {n g : α → ℕ} {Q : α → PolyList ℕ}
    {q : α → ℕ → RatForm V} (hn : Primrec n) (hg : Primrec g) (hQ : Primrec Q)
    (hq : Primrec fun y : α × ℕ => q y.1 y.2) :
    Primrec fun x => comp (n x) (g x) (Q x) (q x) := by
  unfold comp commonNum commonDen
  primrec

end PosetLaws.PolyList
