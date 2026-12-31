/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.PositivePolynomials
public import PosetLaws.Sahi.Orders.Scale
public import PosetLaws.Tools.Algebra.BinomialPower

/-!
# Removing one bit by a geometric mean

Let `G` be a function on the cube whose values are power series without constant term. *Removing the
bit `i`* means to take the geometric mean of `1 - G` over the two values of this bit:
`removeBit p i G = 1 - (1 - G_{i→0})^(1 - p_i) (1 - G_{i→1})^(p_i)`.

* `coeff_removeBit`: with `u = G_{i→0}` and `d = G_{i→1} - G_{i→0}` the new series is
  `u + ∑_{k ≥ 1} c_k d^k (1 - u)^(-(k - 1))`, where `c_k = p (1 - p) (2 - p) ⋯ (k - 1 - p) / k!`. In
  every coefficient only finitely many `k` count.
* `isPositivePolynomial_coeff_removeBit`: if all coefficients of `G` are polynomials in the bits
  with nonnegative coefficients, then so are those of `removeBit p i G`.

Both facts are due to Sahi. The mathematics is in *Monotone Functions of Independent Bits*, the
chapter on more than three increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube Finset MvPowerSeries

variable {ι κ : Type*}

/-! ### The geometric mean of two series -/

section Series

variable {u d : MvPowerSeries ι ℝ}

/-- The geometric mean of `1 - u` and `1 - u - d` with the weights `1 - p` and `p`. -/
theorem onePlusPow_neg_mul_onePlusPow_neg (hu : constantCoeff u = 0) (hd : constantCoeff d = 0)
    (p : ℝ) : onePlusPow (-u) (1 - p) * onePlusPow (-(u + d)) p =
      (1 - u) * onePlusPow (-(d * (1 - u)⁻¹)) p := by
  have hv : (1 - u) * (1 - u)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [hu])
  have hu' : constantCoeff (-u) = 0 := by simp [hu]
  have h1 : onePlusPow (-(u + d)) p = onePlusPow (-u) p * onePlusPow (-(d * (1 - u)⁻¹)) p :=
    onePlusPow_mul hu' (by simp [hd]) (by linear_combination d * hv) p
  have h2 : onePlusPow (-u) (1 - p) * onePlusPow (-u) p = 1 - u := by
    rw [← onePlusPow_add hu', sub_add_cancel]
    simpa [sub_eq_add_neg] using onePlusPow_natCast hu' 1
  rw [h1, ← mul_assoc, h2]

/-- **The geometric mean as a series in the difference.** The coefficient of `1 - (1 - u)^(1 - p)
(1 - u - d)^p` is that of `u + ∑_{k ≥ 1} c_k d^k (1 - u)^(-(k - 1))` with
`c_k = p (1 - p) (2 - p) ⋯ (k - 1 - p) / k!`. -/
theorem coeff_one_sub_geomMean (hu : constantCoeff u = 0) (hd : constantCoeff d = 0) (p : ℝ)
    (e : ι →₀ ℕ) : coeff e (1 - onePlusPow (-u) (1 - p) * onePlusPow (-(u + d)) p) =
      coeff e u + ∑ k ∈ range e.degree, p * blockWeight p (k + 1) / (k + 1).factorial *
        coeff e (d ^ (k + 1) * (1 - u)⁻¹ ^ k) := by
  have hv : (1 - u) * (1 - u)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [hu])
  rw [onePlusPow_neg_mul_onePlusPow_neg hu hd, map_sub,
    coeff_mul_onePlusPow (by simp [hd]) _ _ le_rfl, sum_range_succ']
  have hk : ∀ k, Ring.choose p (k + 1) • coeff e ((1 - u) * (-(d * (1 - u)⁻¹)) ^ (k + 1)) =
      -(p * blockWeight p (k + 1) / (k + 1).factorial * coeff e (d ^ (k + 1) * (1 - u)⁻¹ ^ k)) := by
    intro k
    have h1 : (1 - u) * (-(d * (1 - u)⁻¹)) ^ (k + 1) =
        C ((-1) ^ (k + 1)) * (d ^ (k + 1) * (1 - u)⁻¹ ^ k) := by
      rw [map_pow, map_neg, map_one]
      linear_combination (-1) ^ (k + 1) * d ^ (k + 1) * (1 - u)⁻¹ ^ k * hv
    have h0 : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
    have h2 := prod_range_sub_mul p (Nat.le_add_left 1 k)
    rw [← Ring.factorial_mul_choose_eq_prod] at h2
    rw [h1, coeff_C_mul, smul_eq_mul]
    field_simp
    linear_combination coeff e (d ^ (k + 1) * (1 - u)⁻¹ ^ k) * h2
  rw [sum_congr rfl fun k _ => hk k, sum_neg_distrib, Ring.choose_zero_right, one_smul,
    _root_.pow_zero, mul_one, map_sub]
  ring

end Series

/-! ### Removing a bit -/

variable [DecidableEq κ]

/-- **Removing the bit `i`**: the geometric mean of `1 - G` over the two values of the bit `i`, with
the weights `1 - p i` and `p i`, subtracted from one. The result does not depend on the bit `i`. -/
noncomputable def removeBit (p : κ → ℝ) (i : κ) (G : (κ → Bool) → MvPowerSeries ι ℝ)
    (x : κ → Bool) : MvPowerSeries ι ℝ :=
  1 - onePlusPow (-G (Function.update x i false)) (1 - p i) *
    onePlusPow (-G (Function.update x i true)) (p i)

/-- **The formula for the removal of a bit**: with `u = G_{i→0}` and `d = G_{i→1} - G_{i→0}` the
coefficients of `removeBit p i G` are those of `u + ∑_{k ≥ 1} c_k d^k (1 - u)^(-(k - 1))`, where
`c_k = p (1 - p) (2 - p) ⋯ (k - 1 - p) / k!` with `p = p i`. In the coefficient of a monomial of
degree `n` only `k ≤ n` counts. -/
theorem coeff_removeBit (p : κ → ℝ) (i : κ) {G : (κ → Bool) → MvPowerSeries ι ℝ}
    (hG : ∀ x, constantCoeff (G x) = 0) (x : κ → Bool) (e : ι →₀ ℕ) :
    coeff e (removeBit p i G x) = coeff e (G (Function.update x i false)) +
      ∑ k ∈ range e.degree, p i * blockWeight (p i) (k + 1) / (k + 1).factorial *
        coeff e ((G (Function.update x i true) - G (Function.update x i false)) ^ (k + 1) *
          (1 - G (Function.update x i false))⁻¹ ^ k) := by
  have h := coeff_one_sub_geomMean
    (d := G (Function.update x i true) - G (Function.update x i false))
    (hG (Function.update x i false)) (by rw [map_sub, hG, hG, sub_zero]) (p i) e
  rwa [add_sub_cancel] at h

/-! ### Polynomials with nonnegative coefficients -/

section Positive

/-- A function on the cube that is a polynomial in the bits with nonnegative coefficients. -/
def IsPositivePolynomial (g : (κ → Bool) → ℝ) : Prop :=
  ∃ P : MvPolynomial κ ℝ, (∀ d, 0 ≤ P.coeff d) ∧
    ∀ x, g x = MvPolynomial.eval (fun e => bitInd (x e)) P

namespace IsPositivePolynomial

variable {g h : (κ → Bool) → ℝ}

omit [DecidableEq κ] in
theorem const {c : ℝ} (hc : 0 ≤ c) : IsPositivePolynomial fun _ : κ → Bool => c := by
  classical
  refine ⟨MvPolynomial.C c, fun d => ?_, fun x => by simp⟩
  rw [MvPolynomial.coeff_C]
  split_ifs
  exacts [hc, le_rfl]

omit [DecidableEq κ] in
theorem add (hg : IsPositivePolynomial g) (hh : IsPositivePolynomial h) :
    IsPositivePolynomial fun x => g x + h x := by
  obtain ⟨P, hP, hgP⟩ := hg
  obtain ⟨Q, hQ, hhQ⟩ := hh
  exact ⟨P + Q, fun d => by rw [AddMonoidAlgebra.coeff_add]; exact add_nonneg (hP d) (hQ d),
    fun x => by simp only [hgP, hhQ, map_add]⟩

omit [DecidableEq κ] in
theorem mul (hg : IsPositivePolynomial g) (hh : IsPositivePolynomial h) :
    IsPositivePolynomial fun x => g x * h x := by
  classical
  obtain ⟨P, hP, hgP⟩ := hg
  obtain ⟨Q, hQ, hhQ⟩ := hh
  exact ⟨P * Q, fun d => by
    rw [MvPolynomial.coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (hP _) (hQ _),
    fun x => by simp only [hgP, hhQ, map_mul]⟩

omit [DecidableEq κ] in
theorem sum {α : Type*} {s : Finset α} {g : α → (κ → Bool) → ℝ}
    (hg : ∀ a ∈ s, IsPositivePolynomial (g a)) : IsPositivePolynomial fun x => ∑ a ∈ s, g a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const le_rfl
  | insert a s ha ih =>
    simp only [forall_mem_insert] at hg
    simpa only [sum_insert ha] using hg.1.add (ih hg.2)

omit [DecidableEq κ] in
/-- A product of bits. -/
theorem prod_bitInd (T : Finset κ) : IsPositivePolynomial fun x => ∏ e ∈ T, bitInd (x e) := by
  classical
  refine ⟨∏ e ∈ T, MvPolynomial.X e, ?_, fun x => by simp [map_prod]⟩
  induction T using Finset.induction_on with
  | empty =>
    intro d
    rw [prod_empty, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | insert e T he ih =>
    intro d
    rw [prod_insert he, MvPolynomial.coeff_X_mul']
    split_ifs
    exacts [ih _, le_rfl]

/-- The function without its monomials that contain the bit `i`. -/
theorem update_false (hg : IsPositivePolynomial g) (i : κ) :
    IsPositivePolynomial fun x => g (Function.update x i false) := by
  obtain ⟨P, hP, hgP⟩ := hg
  have h : (fun x => g (Function.update x i false)) = fun x => ∑ d ∈ P.support,
      P.coeff d * if i ∈ d.support then 0 else ∏ e ∈ d.support, bitInd (x e) := by
    funext x
    rw [hgP, eval_bitInd]
    refine sum_congr rfl fun d _ => congrArg _ ?_
    split_ifs with hi
    · exact prod_eq_zero hi (by simp)
    · exact prod_congr rfl fun e he => by rw [Function.update_of_ne (ne_of_mem_of_not_mem he hi)]
  rw [h]
  refine sum fun d _ => (const (hP d)).mul ?_
  split_ifs
  exacts [const le_rfl, prod_bitInd _]

/-- The monomials that contain the bit `i`, divided by this bit. -/
theorem update_true_sub (hg : IsPositivePolynomial g) (i : κ) :
    IsPositivePolynomial fun x => g (Function.update x i true) - g (Function.update x i false) := by
  obtain ⟨P, hP, hgP⟩ := hg
  have h : (fun x => g (Function.update x i true) - g (Function.update x i false)) =
      fun x => ∑ d ∈ P.support,
        P.coeff d * if i ∈ d.support then ∏ e ∈ d.support.erase i, bitInd (x e) else 0 := by
    funext x
    rw [hgP, hgP, eval_bitInd, eval_bitInd, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sub]
    refine congrArg _ ?_
    split_ifs with hi
    · rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hi, Function.update_self,
        Function.update_self, bitInd_true, bitInd_false, one_mul, zero_mul, sub_zero]
      exact prod_congr rfl fun e he => by rw [Function.update_of_ne (ne_of_mem_erase he)]
    · rw [sub_eq_zero]
      exact prod_congr rfl fun e he => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem he hi),
          Function.update_of_ne (ne_of_mem_of_not_mem he hi)]
  rw [h]
  refine sum fun d _ => (const (hP d)).mul ?_
  split_ifs
  exacts [prod_bitInd _, const le_rfl]

end IsPositivePolynomial

section Series

variable {F H : (κ → Bool) → MvPowerSeries ι ℝ}

omit [DecidableEq κ] in
private theorem coeff_mul_pos (hF : ∀ e, IsPositivePolynomial fun x => coeff e (F x))
    (hH : ∀ e, IsPositivePolynomial fun x => coeff e (H x)) (e : ι →₀ ℕ) :
    IsPositivePolynomial fun x => coeff e (F x * H x) := by
  classical
  simp only [coeff_mul]
  exact .sum fun y _ => (hF y.1).mul (hH y.2)

omit [DecidableEq κ] in
private theorem coeff_one_pos (e : ι →₀ ℕ) :
    IsPositivePolynomial fun _ : κ → Bool => coeff e (1 : MvPowerSeries ι ℝ) := by
  classical
  rw [coeff_one]
  split_ifs
  exacts [.const zero_le_one, .const le_rfl]

omit [DecidableEq κ] in
private theorem coeff_pow_pos (hF : ∀ e, IsPositivePolynomial fun x => coeff e (F x)) (k : ℕ) :
    ∀ e, IsPositivePolynomial fun x => coeff e (F x ^ k) := by
  induction k with
  | zero => simpa only [_root_.pow_zero] using coeff_one_pos
  | succ k ih => simpa only [_root_.pow_succ] using coeff_mul_pos ih hF

omit [DecidableEq κ] in
/-- The geometric series `(1 - F)⁻¹`. -/
private theorem coeff_inv_pos (hF0 : ∀ x, constantCoeff (F x) = 0)
    (hF : ∀ e, IsPositivePolynomial fun x => coeff e (F x)) (e : ι →₀ ℕ) :
    IsPositivePolynomial fun x => coeff e ((1 - F x)⁻¹) := by
  classical
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    have h : ∀ x, coeff e ((1 - F x)⁻¹) = coeff e (1 : MvPowerSeries ι ℝ) +
        ∑ y ∈ antidiagonal e with y.1 ≠ 0, coeff y.1 (F x) * coeff y.2 ((1 - F x)⁻¹) := by
      intro x
      have hv : (1 - F x) * (1 - F x)⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [hF0])
      rw [sum_filter_of_ne (p := fun y : (ι →₀ ℕ) × (ι →₀ ℕ) => y.1 ≠ 0) fun y _ hy h0 => hy (by
        rw [h0, coeff_zero_eq_constantCoeff_apply, hF0, zero_mul]), ← coeff_mul, ← map_add]
      exact congrArg _ (by linear_combination hv)
    simp only [h]
    refine (coeff_one_pos e).add (.sum fun y hy => (hF y.1).mul (ih y.2 ?_))
    obtain ⟨hy, hy0⟩ := mem_filter.1 hy
    rw [← mem_antidiagonal.1 hy]
    exact lt_add_of_pos_left _ (pos_iff_ne_zero.2 hy0)

end Series

/-- **Sahi's induction.** If all coefficients of the series `G` are polynomials in the bits with
nonnegative coefficients, then so are all coefficients of the series that remains when a bit is
removed. -/
theorem isPositivePolynomial_coeff_removeBit {p : κ → ℝ} {i : κ} (hp : p i ∈ Set.Icc 0 1)
    {G : (κ → Bool) → MvPowerSeries ι ℝ} (hG0 : ∀ x, constantCoeff (G x) = 0)
    (hG : ∀ e, IsPositivePolynomial fun x => coeff e (G x)) (e : ι →₀ ℕ) :
    IsPositivePolynomial fun x => coeff e (removeBit p i G x) := by
  simp only [coeff_removeBit p i hG0]
  have hu : ∀ e, IsPositivePolynomial fun x => coeff e (G (Function.update x i false)) :=
    fun e => (hG e).update_false i
  have hd : ∀ e, IsPositivePolynomial fun x =>
      coeff e (G (Function.update x i true) - G (Function.update x i false)) := fun e => by
    simpa only [map_sub] using (hG e).update_true_sub i
  refine (hu e).add (.sum fun k _ => (IsPositivePolynomial.const ?_).mul ?_)
  · exact div_nonneg (mul_nonneg hp.1 (blockWeight_nonneg hp.2 _)) (Nat.cast_nonneg _)
  · exact coeff_mul_pos (coeff_pow_pos hd _) (coeff_pow_pos (coeff_inv_pos (fun x => hG0 _) hu) _) e

end Positive

end PosetLaws.Sahi
