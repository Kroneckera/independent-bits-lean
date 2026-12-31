/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Name

/-!
# Arithmetic of computable families of reals

Sums, negations, differences and products of computable families of real numbers are computable;
inverses and quotients are computable given a computable exponent `m` with `2⁻ᵐ ≤ |denominator|`
(the inverse is not computable on names alone, since `0` cannot be told apart from small numbers).
Each operation computes a Cauchy name from names of the arguments read at a shifted index: the
shift is constant for sums, and for products and inverses it is computed from a bound on the
arguments or from `m`.

## Main statements

* `ComputableRealOn.add`, `neg`, `sub`, `mul`.
* `ComputableRealOn.inv`, `div`: with a computable lower bound `2⁻ᵐ` on the absolute value.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000, §4.3 (computable real functions:
  arithmetic operations).
-/

@[expose] public section

namespace ComputableRealOn

variable {α : Type*} [Primcodable α] {f g : α → ℝ} {s : Set α}

/-- The sum of computable families is computable. -/
theorem add (hf : ComputableRealOn f s) (hg : ComputableRealOn g s) :
    ComputableRealOn (fun a => f a + g a) s := by
  obtain ⟨qf, hqf, hf'⟩ := hf
  obtain ⟨qg, hqg, hg'⟩ := hg
  refine ⟨fun a n => qf a (n + 1) + qg a (n + 1), ?_, fun a ha n => ?_⟩
  · exact Primrec.rat_add.to_comp.comp
      (hqf.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
      (hqg.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
  · change |((qf a (n + 1) + qg a (n + 1) : ℚ) : ℝ) - (f a + g a)| ≤ ((2 : ℝ) ^ n)⁻¹
    have h2 : ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      rw [pow_succ]; ring
    rw [Rat.cast_add]
    calc |((qf a (n + 1) : ℝ) + (qg a (n + 1) : ℝ)) - (f a + g a)|
        = |((qf a (n + 1) : ℝ) - f a) + ((qg a (n + 1) : ℝ) - g a)| := by congr 1; ring
      _ ≤ |(qf a (n + 1) : ℝ) - f a| + |(qg a (n + 1) : ℝ) - g a| := abs_add_le _ _
      _ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ :=
          add_le_add (hf' a ha (n + 1)) (hg' a ha (n + 1))
      _ = ((2 : ℝ) ^ n)⁻¹ := h2

/-- The negation of a computable family is computable. -/
theorem neg (hf : ComputableRealOn f s) : ComputableRealOn (fun a => -f a) s := by
  obtain ⟨qf, hqf, hf'⟩ := hf
  refine ⟨fun a n => -qf a n, Primrec.rat_neg.to_comp.comp hqf, fun a ha n => ?_⟩
  change |((-qf a n : ℚ) : ℝ) - -f a| ≤ ((2 : ℝ) ^ n)⁻¹
  rw [Rat.cast_neg, neg_sub_neg, abs_sub_comm]
  exact hf' a ha n

/-- The difference of computable families is computable. -/
theorem sub (hf : ComputableRealOn f s) (hg : ComputableRealOn g s) :
    ComputableRealOn (fun a => f a - g a) s :=
  (hf.add hg.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

/-- The absolute value of a rational is at most its natural bound `(⌈|r|⌉).toNat`. -/
private theorem abs_cast_le_ceil_toNat (r : ℚ) : |(r : ℝ)| ≤ ((Int.ceil |r|).toNat : ℝ) := by
  have h1 : |r| ≤ ((Int.ceil |r|).toNat : ℚ) := by
    have h2 : |r| ≤ ((Int.ceil |r| : ℤ) : ℚ) := Int.le_ceil _
    have h3 : (Int.ceil |r| : ℤ) ≤ ((Int.ceil |r|).toNat : ℤ) := Int.self_le_toNat _
    exact h2.trans (by exact_mod_cast h3)
  rw [← Rat.cast_abs]
  exact_mod_cast h1

/-- A real is bounded by the absolute value of a rational approximation plus the error. -/
private theorem abs_le_add_of_approx {x : ℝ} {q : ℚ} {d : ℝ} (h : |(q : ℝ) - x| ≤ d) :
    |x| ≤ |(q : ℝ)| + d := by
  have h1 := abs_sub_abs_le_abs_sub x (q : ℝ)
  rw [abs_sub_comm x (q : ℝ)] at h1
  linarith

/-- The natural bound `(⌈|q a 0|⌉).toNat` of a computable family is computable. -/
private theorem computable_toNat_ceil_abs {q : α → ℕ → ℚ} (hq : Computable₂ q) :
    Computable fun a => (Int.ceil |q a 0|).toNat := by
  have h0 : Computable fun a => q a 0 := hq.comp Computable.id (Computable.const 0)
  exact Primrec.int_toNat.to_comp.comp
    ((Primrec.rat_ceil.comp Primrec.rat_abs).to_comp.comp h0)

/-- The error of a product of two approximations is at most `(2B + 1) d`, when the factors are
bounded by `B` and the errors by `d ≤ 1`. -/
private theorem abs_mul_sub_mul_le (x y x' y' d B : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hx' : |x' - x| ≤ d) (hy' : |y' - y| ≤ d) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hB : 0 ≤ B) :
    |x' * y' - x * y| ≤ (2 * B + 1) * d := by
  have h1 : |x'| ≤ B + 1 := by
    have := abs_sub_abs_le_abs_sub x' x
    linarith
  calc |x' * y' - x * y| = |x' * (y' - y) + (x' - x) * y| := by congr 1; ring
    _ ≤ |x' * (y' - y)| + |(x' - x) * y| := abs_add_le _ _
    _ = |x'| * |y' - y| + |x' - x| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ (B + 1) * d + d * B :=
        add_le_add (mul_le_mul h1 hy' (abs_nonneg _) (by linarith))
          (mul_le_mul hx' hy (abs_nonneg _) hd)
    _ = (2 * B + 1) * d := by ring

/-- One step of the product: an approximation of a product with shift `n + (B + 1)` has error
at most `2⁻ⁿ`, when both factors are bounded by the natural number `B`. -/
private theorem abs_mul_sub_mul_le_inv_two_pow (x y x' y' : ℝ) (n B : ℕ) (hx : |x| ≤ (B : ℝ))
    (hy : |y| ≤ (B : ℝ))
    (hx' : |x' - x| ≤ ((2 : ℝ) ^ (n + (B + 1)))⁻¹)
    (hy' : |y' - y| ≤ ((2 : ℝ) ^ (n + (B + 1)))⁻¹) :
    |x' * y' - x * y| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hd1 : ((2 : ℝ) ^ (n + (B + 1)))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine (abs_mul_sub_mul_le x y x' y' _ B hx hy hx' hy' (by positivity) hd1
    (by positivity)).trans ?_
  have hnat : 2 * B + 1 ≤ 2 ^ (B + 1) := by
    have := Nat.lt_two_pow_self (n := B)
    rw [pow_succ]
    omega
  have hreal : 2 * (B : ℝ) + 1 ≤ (2 : ℝ) ^ (B + 1) := by exact_mod_cast hnat
  have h3 : (2 * (B : ℝ) + 1) * ((2 : ℝ) ^ (B + 1))⁻¹ ≤ 1 :=
    mul_inv_le_one_of_le₀ hreal (by positivity)
  have hpow : ((2 : ℝ) ^ (n + (B + 1)))⁻¹ =
      ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (B + 1))⁻¹ := by
    rw [pow_add, mul_inv]
  rw [hpow]
  calc (2 * (B : ℝ) + 1) * (((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ (B + 1))⁻¹)
      = ((2 : ℝ) ^ n)⁻¹ * ((2 * (B : ℝ) + 1) * ((2 : ℝ) ^ (B + 1))⁻¹) := by ring
    _ ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ((2 : ℝ) ^ n)⁻¹ := mul_one _

/-- The shifted product `q a n = qf a (n + K a) * qg a (n + K a)` is computable in `(a, n)`. -/
private theorem computable₂_mul_shift {qf qg : α → ℕ → ℚ} {K : α → ℕ}
    (hqf : Computable₂ qf)
    (hqg : Computable₂ qg) (hK : Computable K) :
    Computable₂ fun a n => qf a (n + K a) * qg a (n + K a) := by
  have hN : Computable fun p : α × ℕ => p.2 + K p.1 :=
    Primrec.nat_add.to_comp.comp Computable.snd (hK.comp Computable.fst)
  exact Primrec.rat_mul.to_comp.comp (hqf.comp Computable.fst hN) (hqg.comp Computable.fst hN)

/-- The product of computable families is computable. -/
theorem mul (hf : ComputableRealOn f s) (hg : ComputableRealOn g s) :
    ComputableRealOn (fun a => f a * g a) s := by
  obtain ⟨qf, hqf, hf'⟩ := hf
  obtain ⟨qg, hqg, hg'⟩ := hg
  obtain ⟨Bn, hBn, hBnq⟩ : ∃ Bn : α → ℕ, Computable Bn ∧
      ∀ a, Bn a = (Int.ceil |qf a 0|).toNat + (Int.ceil |qg a 0|).toNat + 2 :=
    ⟨_, Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (computable_toNat_ceil_abs hqf)
        (computable_toNat_ceil_abs hqg)) (Computable.const 2), fun a => rfl⟩
  have hK : Computable fun a => Bn a + 1 :=
    Primrec.nat_add.to_comp.comp hBn (Computable.const 1)
  refine ⟨fun a n => qf a (n + (Bn a + 1)) * qg a (n + (Bn a + 1)),
    computable₂_mul_shift hqf hqg hK, fun a ha n => ?_⟩
  change |((qf a (n + (Bn a + 1)) * qg a (n + (Bn a + 1)) : ℚ) : ℝ) - f a * g a|
      ≤ ((2 : ℝ) ^ n)⁻¹
  rw [Rat.cast_mul]
  have hfB : |f a| ≤ (Bn a : ℝ) := by
    have h2 := abs_le_add_of_approx (hf' a ha 0)
    have h1 := abs_cast_le_ceil_toNat (qf a 0)
    have h3 : (0 : ℝ) ≤ ((Int.ceil |qg a 0|).toNat : ℝ) := Nat.cast_nonneg _
    rw [pow_zero, inv_one] at h2
    rw [hBnq a]
    push_cast
    linarith
  have hgB : |g a| ≤ (Bn a : ℝ) := by
    have h2 := abs_le_add_of_approx (hg' a ha 0)
    have h1 := abs_cast_le_ceil_toNat (qg a 0)
    have h3 : (0 : ℝ) ≤ ((Int.ceil |qf a 0|).toNat : ℝ) := Nat.cast_nonneg _
    rw [pow_zero, inv_one] at h2
    rw [hBnq a]
    push_cast
    linarith
  exact abs_mul_sub_mul_le_inv_two_pow (f a) (g a) (qf a (n + (Bn a + 1)))
    (qg a (n + (Bn a + 1))) n (Bn a) hfB hgB (hf' a ha _) (hg' a ha _)

/-- The error of inverses: if `|y| ≥ c > 0` and `|y' - y| ≤ d ≤ c / 2`, then
`|y'⁻¹ - y⁻¹| ≤ 2 d / c²`. -/
private theorem abs_inv_sub_inv_le (y y' d c : ℝ) (hc : 0 < c) (hy : c ≤ |y|) (hyy : |y' - y| ≤ d)
    (hd : d ≤ c / 2) : |y'⁻¹ - y⁻¹| ≤ 2 * d / c ^ 2 := by
  have hy0 : 0 < |y| := lt_of_lt_of_le hc hy
  have hyne : y ≠ 0 := abs_pos.mp hy0
  have hy'1 : c / 2 ≤ |y'| := by
    have h1 := abs_sub_abs_le_abs_sub y y'
    rw [abs_sub_comm y y'] at h1
    linarith
  have hy'0 : 0 < |y'| := by linarith
  have hy'ne : y' ≠ 0 := abs_pos.mp hy'0
  have hd0 : 0 ≤ d := le_trans (abs_nonneg _) hyy
  rw [inv_sub_inv hy'ne hyne, abs_div, abs_mul]
  calc |y - y'| / (|y'| * |y|) ≤ d / (c / 2 * c) := by
        apply div_le_div₀ hd0 (by rw [abs_sub_comm]; exact hyy) (by positivity)
        exact mul_le_mul hy'1 hy (by linarith) (abs_nonneg _)
    _ = 2 * d / c ^ 2 := by field_simp

/-- The inverse of a computable family is computable, given a computable lower bound `2⁻ᵐ` on
its absolute value. -/
theorem inv (hf : ComputableRealOn f s) {m : α → ℕ} (hm : Computable m)
    (hfm : ∀ a ∈ s, ((2 : ℝ) ^ m a)⁻¹ ≤ |f a|) : ComputableRealOn (fun a => (f a)⁻¹) s := by
  obtain ⟨qf, hqf, hf'⟩ := hf
  have hN : Computable fun p : α × ℕ => p.2 + (2 * m p.1 + 1) :=
    Primrec.nat_add.to_comp.comp Computable.snd
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) (hm.comp Computable.fst))
        (Computable.const 1))
  refine ⟨fun a n => (qf a (n + (2 * m a + 1)))⁻¹,
    Primrec.rat_inv.to_comp.comp (hqf.comp Computable.fst hN), fun a ha n => ?_⟩
  change |(((qf a (n + (2 * m a + 1)))⁻¹ : ℚ) : ℝ) - (f a)⁻¹| ≤ ((2 : ℝ) ^ n)⁻¹
  have hc : (0 : ℝ) < ((2 : ℝ) ^ m a)⁻¹ := by positivity
  have hd : ((2 : ℝ) ^ (n + (2 * m a + 1)))⁻¹ ≤ ((2 : ℝ) ^ m a)⁻¹ / 2 := by
    calc ((2 : ℝ) ^ (n + (2 * m a + 1)))⁻¹ ≤ ((2 : ℝ) ^ (m a + 1))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      _ = ((2 : ℝ) ^ m a)⁻¹ / 2 := by rw [pow_succ]; ring
  have key := abs_inv_sub_inv_le (f a) (qf a (n + (2 * m a + 1)))
    (((2 : ℝ) ^ (n + (2 * m a + 1)))⁻¹) (((2 : ℝ) ^ m a)⁻¹) hc (hfm a ha) (hf' a ha _) hd
  have heq : 2 * ((2 : ℝ) ^ (n + (2 * m a + 1)))⁻¹ / (((2 : ℝ) ^ m a)⁻¹) ^ 2
      = ((2 : ℝ) ^ n)⁻¹ := by
    have h2 : (2 : ℝ) ^ (n + (2 * m a + 1)) =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ m a * (2 : ℝ) ^ m a * 2) := by
      ring
    rw [h2]
    field_simp
  rw [Rat.cast_inv, ← heq]
  exact key

/-- The quotient of computable families is computable, given a computable lower bound `2⁻ᵐ` on
the absolute value of the denominator. -/
theorem div (hf : ComputableRealOn f s) (hg : ComputableRealOn g s) {m : α → ℕ}
    (hm : Computable m) (hgm : ∀ a ∈ s, ((2 : ℝ) ^ m a)⁻¹ ≤ |g a|) :
    ComputableRealOn (fun a => f a / g a) s :=
  (hf.mul (hg.inv hm hgm)).congr fun _ _ => (div_eq_mul_inv _ _).symm

end ComputableRealOn
