/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Syntax.LogForm
public import Percolation.Undecidability.Syntax.RatForm.Complexity

/-!
# Degrees, variables and computability of combinations of logarithms

Outline: `GUIDE.md` §10.15.

The degree of the rational expression `E.exp` is at most `2 k w + 3 s`, where `k = E.clearing` is
the common denominator of the coefficients, and the weight `w = ∑ᵢ |qᵢ| deg aᵢ`
(`LogForm.weight`) and the size `s = ∑ᵢ deg aᵢ` (`LogForm.size`) are additive in `E`
(`LogForm.degree_exp_le_of_le`). The number `LogForm.degreeBound E` is this bound.
`LogForm.UsesOnly S` says that all variables of `E` lie in `S`, and all operations are primitive
recursive.
-/

@[expose] public section

namespace Percolation

namespace RatForm

variable {V : Type*} {a : RatForm V}

/-- A bound for the degree of a power with an integer exponent. -/
theorem degree_zpow_le (a : RatForm V) (z : ℤ) :
    (a.zpow z).degree ≤ (2 * z.natAbs + 3) * a.degree := by
  have h₁ := a.degree_pow_le (z.toNat + 1)
  have h₂ := (a⁻¹.degree_pow_le ((-z).toNat + 1)).trans (Nat.mul_le_mul_left _ a.degree_inv_le)
  refine (degree_mul_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The variables of a power with an integer exponent. -/
theorem UsesOnly.zpow {S : Set V} (h : a.UsesOnly S) (z : ℤ) : (a.zpow z).UsesOnly S :=
  (h.pow _).mul (h.inv.pow _)

/-- `zpow` is primitive recursive. -/
@[fun_prop]
theorem primrec_zpow [Primcodable V] {α : Type*} [Primcodable α] {a : α → RatForm V} {z : α → ℤ}
    (ha : Primrec a) (hz : Primrec z) : Primrec fun x => (a x).zpow (z x) := by
  unfold zpow
  primrec

end RatForm

namespace LogForm

variable {V : Type*}

/-! ### Degrees -/

section Degree

/-- The weight `∑ᵢ |qᵢ| deg aᵢ` of a combination of logarithms. -/
def weight (E : LogForm V) : ℚ :=
  (E.terms.map fun t => |t.1| * (t.2.degree : ℚ)).sum

/-- The sum `∑ᵢ deg aᵢ` of the degrees of the arguments of the logarithms. -/
def size (E : LogForm V) : ℕ :=
  (E.terms.map fun t => t.2.degree).sum

variable (E F : LogForm V) (a : RatForm V) (q : ℚ)

/-- The weight of the logarithm of an expression. -/
@[simp]
theorem weight_log : (log a).weight = a.degree := by
  simp [weight]

/-- The weight of `0`. -/
@[simp]
theorem weight_zero : (0 : LogForm V).weight = 0 := by
  simp [weight]

/-- The weight of a sum. -/
@[simp]
theorem weight_add : (E + F).weight = E.weight + F.weight := by
  simp [weight]

/-- The weight of an opposite. -/
@[simp]
theorem weight_neg : (-E).weight = E.weight := by
  simp [weight, Function.comp_def]

/-- The weight of a difference. -/
@[simp]
theorem weight_sub : (E - F).weight = E.weight + F.weight := by
  rw [sub_def, weight_add, weight_neg]

/-- The weight of a multiple. -/
@[simp]
theorem weight_smul : (q • E).weight = |q| * E.weight := by
  simp only [weight, terms_smul, List.map_map, ← List.sum_map_mul_left, Function.comp_def, abs_mul,
    mul_assoc]

/-- The weight is nonnegative. -/
theorem weight_nonneg : 0 ≤ E.weight :=
  List.sum_nonneg fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    positivity

/-- The size of the logarithm of an expression. -/
@[simp]
theorem size_log : (log a).size = a.degree := by
  simp [size]

/-- The size of `0`. -/
@[simp]
theorem size_zero : (0 : LogForm V).size = 0 := by
  simp [size]

/-- The size of a sum. -/
@[simp]
theorem size_add : (E + F).size = E.size + F.size := by
  simp [size]

/-- The size of an opposite. -/
@[simp]
theorem size_neg : (-E).size = E.size := by
  simp [size, Function.comp_def]

/-- The size of a difference. -/
@[simp]
theorem size_sub : (E - F).size = E.size + F.size := by
  rw [sub_def, size_add, size_neg]

/-- The size of a multiple. -/
@[simp]
theorem size_smul : (q • E).size = E.size := by
  simp [size, Function.comp_def]

/-- The degree of `E.exp` is at most `2 k w + 3 s` for the common denominator `k`, the weight `w`
and the size `s` of `E`. -/
theorem degree_exp_le : (E.exp.degree : ℚ) ≤ 2 * E.clearing * E.weight + 3 * E.size := by
  have h : ∀ t ∈ E.terms, ((t.2.zpow (t.1 * E.clearing).num).degree : ℚ) ≤
      2 * E.clearing * (|t.1| * t.2.degree) + 3 * t.2.degree := fun t ht => by
    have hz : (((t.1 * E.clearing).num.natAbs : ℕ) : ℚ) = |t.1| * E.clearing := by
      rw [Nat.cast_natAbs, Int.cast_abs, cast_num_mul_clearing ht, abs_mul, Nat.abs_cast]
    have h₁ : ((t.2.zpow (t.1 * E.clearing).num).degree : ℚ) ≤
        (2 * ((t.1 * E.clearing).num.natAbs : ℕ) + 3) * t.2.degree := by
      exact_mod_cast t.2.degree_zpow_le _
    rw [hz] at h₁
    exact h₁.trans_eq (by ring)
  have h₂ : (E.exp.degree : ℚ) ≤
      (E.terms.map fun t => ((t.2.zpow (t.1 * E.clearing).num).degree : ℚ)).sum := by
    have := RatForm.degree_list_prod_le (E.terms.map fun t => t.2.zpow (t.1 * E.clearing).num)
    rw [List.map_map] at this
    refine (Nat.cast_le.2 this).trans_eq ?_
    rw [Nat.cast_list_sum, List.map_map]
    rfl
  refine h₂.trans ((List.sum_le_sum h).trans_eq ?_)
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, weight, size,
    Nat.cast_list_sum, List.map_map]
  rfl

variable {E} {k w s : ℕ}

/-- The degree of `E.exp` is at most `2 k w + 3 s` if `k`, `w` and `s` are upper bounds for the
common denominator, the weight and the size of `E`. -/
theorem degree_exp_le_of_le (hk : E.clearing ≤ k) (hw : E.weight ≤ w) (hs : E.size ≤ s) :
    E.exp.degree ≤ 2 * k * w + 3 * s := by
  have hw' := E.weight_nonneg
  have h : (E.exp.degree : ℚ) ≤ 2 * k * w + 3 * s := (degree_exp_le E).trans (by gcongr)
  exact_mod_cast h

/-- An explicit bound for the degree of `E.exp`, which depends only on the coefficients of `E` and
on the degrees of the arguments of the logarithms. -/
def degreeBound (E : LogForm V) : ℕ :=
  2 * E.clearing * ⌈E.weight⌉.toNat + 3 * E.size

/-- The degree of `E.exp` is at most `E.degreeBound`. -/
theorem degree_exp_le_degreeBound (E : LogForm V) : E.exp.degree ≤ E.degreeBound :=
  degree_exp_le_of_le le_rfl ((Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)) le_rfl

end Degree

/-! ### Variables -/

section UsesOnly

/-- Every variable that occurs in `E` lies in `S`. -/
def UsesOnly (S : Set V) (E : LogForm V) : Prop :=
  ∀ t ∈ E.terms, t.2.UsesOnly S

variable {S : Set V} {E F : LogForm V} {a : RatForm V}

/-- The variables of the logarithm of an expression. -/
theorem usesOnly_log (h : a.UsesOnly S) : (log a).UsesOnly S := by
  simpa [UsesOnly] using h

/-- The variables of `0`. -/
theorem usesOnly_zero : (0 : LogForm V).UsesOnly S := by
  simp [UsesOnly]

/-- The variables of a sum. -/
theorem UsesOnly.add (hE : E.UsesOnly S) (hF : F.UsesOnly S) : (E + F).UsesOnly S :=
  List.forall_mem_append.2 ⟨hE, hF⟩

/-- The variables of an opposite. -/
theorem UsesOnly.neg (hE : E.UsesOnly S) : (-E).UsesOnly S :=
  List.forall_mem_map.2 hE

/-- The variables of a difference. -/
theorem UsesOnly.sub (hE : E.UsesOnly S) (hF : F.UsesOnly S) : (E - F).UsesOnly S :=
  hE.add hF.neg

/-- The variables of a multiple. -/
theorem UsesOnly.smul (hE : E.UsesOnly S) (q : ℚ) : (q • E).UsesOnly S :=
  List.forall_mem_map.2 hE

/-- The variables of the exponential of a combination of logarithms. -/
theorem UsesOnly.exp (hE : E.UsesOnly S) : E.exp.UsesOnly S :=
  RatForm.usesOnly_list_prod (List.forall_mem_map.2 fun t ht => (hE t ht).zpow _)

end UsesOnly

/-! ### Computability -/

section Primrec

variable [Primcodable V] {α : Type*} [Primcodable α]

/-- A combination of logarithms as the list of its terms. -/
def equivList : LogForm V ≃ List (ℚ × RatForm V) where
  toFun E := E.terms
  invFun l := ⟨l⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable (LogForm V) :=
  Primcodable.ofEquiv _ equivList

/-- `terms` is primitive recursive. -/
@[fun_prop]
theorem primrec_terms {E : α → LogForm V} (hE : Primrec E) : Primrec fun x => (E x).terms :=
  Primrec.of_equiv.comp hE

/-- `mk` is primitive recursive. -/
@[fun_prop]
theorem primrec_mk {l : α → List (ℚ × RatForm V)} (hl : Primrec l) :
    Primrec fun x => LogForm.mk (l x) :=
  Primrec.of_equiv_symm.comp hl

variable {E F : α → LogForm V}

/-- `log` is primitive recursive. -/
@[fun_prop]
theorem primrec_log {a : α → RatForm V} (ha : Primrec a) : Primrec fun x => log (a x) := by
  unfold log
  primrec

/-- `add` is primitive recursive. -/
@[fun_prop]
theorem primrec_add (hE : Primrec E) (hF : Primrec F) : Primrec fun x => E x + F x := by
  change Primrec fun x => LogForm.mk ((E x).terms ++ (F x).terms)
  primrec

/-- `neg` is primitive recursive. -/
@[fun_prop]
theorem primrec_neg (hE : Primrec E) : Primrec fun x => -E x := by
  change Primrec fun x => LogForm.mk ((E x).terms.map fun t => (-t.1, t.2))
  primrec

/-- `sub` is primitive recursive. -/
@[fun_prop]
theorem primrec_sub (hE : Primrec E) (hF : Primrec F) : Primrec fun x => E x - F x := by
  simp only [sub_def]
  primrec

/-- `smul` is primitive recursive. -/
@[fun_prop]
theorem primrec_smul {q : α → ℚ} (hq : Primrec q) (hE : Primrec E) :
    Primrec fun x => q x • E x := by
  change Primrec fun x => LogForm.mk ((E x).terms.map fun t => (q x * t.1, t.2))
  primrec

/-- `clearing` is primitive recursive. -/
@[fun_prop]
theorem primrec_clearing (hE : Primrec E) : Primrec fun x => (E x).clearing := by
  unfold clearing
  primrec

/-- `degreeBound` is primitive recursive. -/
@[fun_prop]
theorem primrec_degreeBound (hE : Primrec E) : Primrec fun x => (E x).degreeBound := by
  unfold degreeBound weight size
  primrec

/-- `exp` is primitive recursive. -/
@[fun_prop]
theorem primrec_exp (hE : Primrec E) : Primrec fun x => (E x).exp := by
  unfold exp
  primrec

end Primrec

end LogForm

end Percolation
