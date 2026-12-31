/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Differences of products

Telescoping bounds for products of bounded factors in a linearly ordered commutative ring.

Statements in words:
* `List.abs_prod_map_le_pow`: a product of `n` factors of absolute value at most `B` has absolute
  value at most `B ^ n`;
* `List.abs_prod_map_sub_prod_map_le` (**telescoping**): if all factors have absolute value at
  most `B`, then `|∏ fᵢ - ∏ gᵢ| ≤ B ^ (n - 1) ∑ |fᵢ - gᵢ|`; `Finset.abs_prod_sub_prod_le` is the
  same bound over a finite set;
* `List.abs_prod_map_sub_prod_map_le_of_abs_sub_le`, `Finset.abs_prod_sub_prod_le_of_abs_sub_le`:
  with termwise differences at most `δ`, the bound `n B ^ (n - 1) δ`;
* for two factors, `abs_mul_sub_mul_le_add_mul`: the product rule
  `|x y - u v| ≤ |x - u| |y| + |u| |y - v|`, and `abs_mul_sub_mul_le_add`: the second-order bound
  `|p q - a b| ≤ |a| |q - b| + |b| |p - a| + |p - a| |q - b|`;
* `abs_div_sub_div_le`: `|N/D - A/D₀| ≤ (1 + c) ε / D₀` if `N`, `D` are within `ε` of `A`, `D₀` and
  `|N| ≤ c D`;
* for factors in the unit interval the products move by at most the sum of the moves of the factors
  (`abs_mul_sub_mul_le_of_abs_le_one`, `Finset.abs_prod_sub_prod_le_of_mem_Icc`).

No hypothesis `0 ≤ B` is needed: a nonempty list of factors forces it, and the empty products
agree.
-/

@[expose] public section

open Finset

variable {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Two factors -/

/-- **The product rule**: `|x y - u v| ≤ |x - u| |y| + |u| |y - v|`. -/
theorem abs_mul_sub_mul_le_add_mul (x y u v : R) :
    |x * y - u * v| ≤ |x - u| * |y| + |u| * |y - v| :=
  calc |x * y - u * v| = |(x - u) * y + u * (y - v)| := by ring_nf
    _ ≤ |(x - u) * y| + |u * (y - v)| := abs_add_le _ _
    _ = |x - u| * |y| + |u| * |y - v| := by rw [abs_mul, abs_mul]

/-- **The second-order bound of a product**: `|p q - a b|` is at most
`|a| |q - b| + |b| |p - a| + |p - a| |q - b|`. -/
theorem abs_mul_sub_mul_le_add (p q a b : R) :
    |p * q - a * b| ≤ |a| * |q - b| + |b| * |p - a| + |p - a| * |q - b| :=
  calc |p * q - a * b| = |a * (q - b) + b * (p - a) + (p - a) * (q - b)| := by ring_nf
    _ ≤ |a * (q - b)| + |b * (p - a)| + |(p - a) * (q - b)| := abs_add_three _ _ _
    _ = |a| * |q - b| + |b| * |p - a| + |p - a| * |q - b| := by rw [abs_mul, abs_mul, abs_mul]

/-- Products of two numbers move by at most the sum of the moves, if the middle factors are in
`[-1, 1]`. -/
theorem abs_mul_sub_mul_le_of_abs_le_one {a b c d : R} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| :=
  (abs_mul_sub_mul_le_add_mul a b c d).trans (add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) hb) (mul_le_of_le_one_left (abs_nonneg _) hc))

/-- Perturbation of a ratio: `|N/D - A/D₀| ≤ (1 + c) ε / D₀` for `|N| ≤ c D`. -/
theorem abs_div_sub_div_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {N A D D₀ c ε : K} (hD : 0 < D) (hD₀ : 0 < D₀) (hN : |N| ≤ c * D)
    (hNA : |N - A| ≤ ε) (hDD : |D - D₀| ≤ ε) : |N / D - A / D₀| ≤ (1 + c) * ε / D₀ := by
  have hND : |N / D| ≤ c := by rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; exact hN
  have hid : N / D - A / D₀ = (N - A) / D₀ + N / D * ((D₀ - D) / D₀) := by
    field_simp
    ring
  rw [hid, add_mul, one_mul, add_div, mul_div_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hD₀]
    exact div_le_div_of_nonneg_right hNA hD₀.le
  · rw [abs_mul, abs_div (D₀ - D), abs_of_pos hD₀, abs_sub_comm]
    exact mul_le_mul hND (div_le_div_of_nonneg_right hDD hD₀.le) (by positivity)
      ((abs_nonneg _).trans hND)

/-! ### Many factors -/

namespace List

/-- A product of factors of absolute value at most `B` has absolute value at most `B ^ length`. -/
theorem abs_prod_map_le_pow (l : List ι) {f : ι → R} {B : R} (hf : ∀ i ∈ l, |f i| ≤ B) :
    |(l.map f).prod| ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [forall_mem_cons] at hf
    rw [map_cons, prod_cons, abs_mul, length_cons, pow_succ']
    exact mul_le_mul hf.1 (ih hf.2) (abs_nonneg _) ((abs_nonneg _).trans hf.1)

/-- **Telescoping**: if all factors have absolute value at most `B`, two products differ by at
most `B ^ (length - 1)` times the sum of the termwise differences. -/
theorem abs_prod_map_sub_prod_map_le (l : List ι) {f g : ι → R} {B : R}
    (hf : ∀ i ∈ l, |f i| ≤ B) (hg : ∀ i ∈ l, |g i| ≤ B) :
    |(l.map f).prod - (l.map g).prod| ≤ B ^ (l.length - 1) * (l.map fun i => |f i - g i|).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [forall_mem_cons] at hf hg
    have hB : 0 ≤ B := (abs_nonneg _).trans hf.1
    have key : f i * (l.map f).prod - g i * (l.map g).prod =
        f i * ((l.map f).prod - (l.map g).prod) + (f i - g i) * (l.map g).prod := by ring
    rw [map_cons, map_cons, map_cons, prod_cons, prod_cons, sum_cons, key, length_cons,
      Nat.add_sub_cancel]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    by_cases hl0 : l = []
    · simp [hl0]
    have hl := length_pos_iff.2 hl0
    have h1 : |f i| * |(l.map f).prod - (l.map g).prod| ≤
        B ^ l.length * (l.map fun i => |f i - g i|).sum := by
      rw [← Nat.sub_add_cancel hl, pow_succ']
      rw [mul_assoc]
      exact mul_le_mul hf.1 (ih hf.2 hg.2) (abs_nonneg _) hB
    have h2 : |f i - g i| * |(l.map g).prod| ≤ B ^ l.length * |f i - g i| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_prod_map_le_pow l hg.2) (abs_nonneg _)
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Two products of factors of absolute value at most `B`, which differ termwise by at most `δ`,
differ by at most `length * B ^ (length - 1) * δ`. -/
theorem abs_prod_map_sub_prod_map_le_of_abs_sub_le (l : List ι) {f g : ι → R} {B δ : R}
    (hf : ∀ i ∈ l, |f i| ≤ B) (hg : ∀ i ∈ l, |g i| ≤ B) (hfg : ∀ i ∈ l, |f i - g i| ≤ δ) :
    |(l.map f).prod - (l.map g).prod| ≤ l.length * B ^ (l.length - 1) * δ := by
  refine (abs_prod_map_sub_prod_map_le l hf hg).trans ?_
  by_cases hl0 : l = []
  · simp [hl0]
  have hl := length_pos_iff.2 hl0
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf _ (getElem_mem hl))
  have hsum : (l.map fun i => |f i - g i|).sum ≤ l.length * δ := by
    simpa using sum_le_length_nsmul (l.map fun i => |f i - g i|) δ (by simpa using hfg)
  calc B ^ (l.length - 1) * (l.map fun i => |f i - g i|).sum
      ≤ B ^ (l.length - 1) * (l.length * δ) := mul_le_mul_of_nonneg_left hsum (pow_nonneg hB _)
    _ = l.length * B ^ (l.length - 1) * δ := by ring

end List

namespace Finset

/-- **Telescoping** over a finite set: if all factors have absolute value at most `B`, two
products differ by at most `B ^ (#s - 1)` times the sum of the termwise differences. -/
theorem abs_prod_sub_prod_le (s : Finset ι) {f g : ι → R} {B : R} (hf : ∀ i ∈ s, |f i| ≤ B)
    (hg : ∀ i ∈ s, |g i| ≤ B) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ (#s - 1) * ∑ i ∈ s, |f i - g i| := by
  have h := List.abs_prod_map_sub_prod_map_le s.toList (f := f) (g := g) (B := B)
    (by simpa using hf) (by simpa using hg)
  rwa [prod_map_toList, prod_map_toList, sum_map_toList, length_toList] at h

/-- Products of numbers in `[0, 1]` move by at most the sum of the moves of the factors. -/
theorem abs_prod_sub_prod_le_of_mem_Icc (s : Finset ι) {f g : ι → R}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  simpa using abs_prod_sub_prod_le s (B := 1)
    (fun i hi => (abs_of_nonneg (hf i hi).1).trans_le (hf i hi).2)
    (fun i hi => (abs_of_nonneg (hg i hi).1).trans_le (hg i hi).2)

/-- Two products over `s` of factors of absolute value at most `B`, which differ termwise by at
most `δ`, differ by at most `#s * B ^ (#s - 1) * δ`. -/
theorem abs_prod_sub_prod_le_of_abs_sub_le (s : Finset ι) {f g : ι → R} {B δ : R}
    (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B) (hfg : ∀ i ∈ s, |f i - g i| ≤ δ) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ #s * B ^ (#s - 1) * δ := by
  have h := List.abs_prod_map_sub_prod_map_le_of_abs_sub_le s.toList (f := f) (g := g) (B := B)
    (by simpa using hf) (by simpa using hg) (by simpa using hfg)
  rwa [prod_map_toList, prod_map_toList, length_toList] at h

end Finset
