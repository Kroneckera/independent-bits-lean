/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Data.Nat.Choose.Kummer
public import Mrdp.Jones.NineUnknowns.Quantities

/-!
# Jones's nine unknowns: the code and the divisibility `N² ∣ C(2R, R)`

This file formalizes J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982),
549–571, §3, pp. 560–562, (3.5)–(3.13), for the quantities (M1)–(M16) of
`Mrdp.Jones.NineUnknowns.Quantities`: `x` lies in `W` if and only if for some power of two `b > x`
and some `g < 2 b B ^ 5 ^ ν` the number `N²` divides the central binomial coefficient `C(2R, R)`,
* `Mrdp.Jones.NineUnknowns.Setup.rep_of_dvd` (sufficiency) and
  `Mrdp.Jones.NineUnknowns.Setup.exists_of_rep` (necessity; then also `0 < g` and
  `g < b B ^ 5 ^ ν`, which the stacked inequality (B3′) of §3 needs).

For `b = 2 ^ r` all quantities are natural numbers. The divisibility says that `S` and `T` have no
common binary digit (`dvd_iff_land`); for the lower digits this means that the coefficient `4! P(z)`
of `c(X) ^ 4 D₀(X)` vanishes (`code_spec`), for the upper digits that `g` is the code of digits
less than `b`.
-/

@[expose] public section

open Finset Polynomial

namespace Mrdp.Jones.NineUnknowns.Setup

variable (d : Setup)

/-! ### Powers of two: the natural-number forms -/

/-- For `b = 2 ^ r`: `N = 2 ^ (1 + k L + k 5 ^ (ν + 1))` with `k = t + 4 r`. -/
theorem N_two_pow (r : ℕ) :
    d.N ((2 : ℤ) ^ r) = 2 ^ (1 + (d.t + 4 * r) * d.len + (d.t + 4 * r) * d.top) := by
  rw [N, N₁, N₂, B_two_pow]
  ring

/-- For `b = 2 ^ r`: `N₁ = 2 ^ (1 + k L)` with `k = t + 4 r`. -/
theorem N₁_two_pow (r : ℕ) : d.N₁ ((2 : ℤ) ^ r) = 2 ^ (1 + (d.t + 4 * r) * d.len) := by
  rw [N₁, B_two_pow]
  ring

/-- For `b = 2 ^ r`: `N₂ = (2 ^ k) ^ 5 ^ (ν + 1)` with `k = t + 4 r`. -/
theorem N₂_two_pow (r : ℕ) : d.N₂ ((2 : ℤ) ^ r) = (2 ^ (d.t + 4 * r)) ^ d.top := by
  rw [N₂, B_two_pow]

/-- For `b = 2 ^ r`: `T₁` is the natural number `(2 ^ k - 2) (2 ^ k) ^ 5 ^ (ν + 1)`. -/
theorem T₁_two_pow (r : ℕ) :
    d.T₁ ((2 : ℤ) ^ r) = (((2 ^ (d.t + 4 * r) - 2) * (2 ^ (d.t + 4 * r)) ^ d.top : ℕ) : ℤ) := by
  have ht1 : 1 ≤ d.t := by
    by_contra h
    have h0 : d.t = 0 := by omega
    have h := d.le_two_pow_t
    rw [h0, pow_zero] at h
    have := d.m_nonneg
    norm_num at h
    linarith
  have hk2 : 2 ≤ 2 ^ (d.t + 4 * r) :=
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d.t + 4 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [T₁, B_two_pow]
  push_cast [Nat.cast_sub hk2]
  ring

/-- For `b = 2 ^ r`: `M₁` is the natural number `maskNat k r` of `Nat.land_mask_eq_zero_iff`. -/
theorem M₁_two_pow (r : ℕ) : d.M₁ ((2 : ℤ) ^ r) = (d.maskNat (d.t + 4 * r) r : ℤ) := by
  have hM := (d.M₁_nonneg_lt (b := 2 ^ r) Nat.one_le_two_pow).1
  push_cast at hM
  rw [M₁, B_two_pow] at hM
  have hkey : 1 + (2 ^ r - 1) * ∑ j ∈ d.maskSet, (2 ^ (d.t + 4 * r)) ^ j ≤
      (2 ^ (d.t + 4 * r)) ^ (5 ^ d.ν + 1) := by
    have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h : ((1 + (2 ^ r - 1) * ∑ j ∈ d.maskSet, (2 ^ (d.t + 4 * r)) ^ j : ℕ) : ℤ) ≤
        (((2 ^ (d.t + 4 * r)) ^ (5 ^ d.ν + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub h1r]
      push_cast
      linarith
    exact_mod_cast h
  have h1r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [M₁, B_two_pow]
  unfold maskNat
  rw [Nat.sub_sub, Nat.cast_sub hkey]
  push_cast [Nat.cast_sub h1r]
  ring

/-- A digit bound for the sum `E + A * g`: `E < A` and `g < B` give `E + A * g < A * B`. -/
private theorem nat_add_mul_lt_mul {E g A B : ℕ} (hE : E < A) (hg : g < B) : E + A * g < A * B := by
  have h : A * (g + 1) ≤ A * B := Nat.mul_le_mul_left A hg
  nlinarith

/-- (M13)–(M16) and Lemmas 2.10, 2.16: for `b = 2 ^ r`, `x < b`, `S₁ = E < N₁` and
`g < B ^ 5 ^ (ν + 1)`, `N² ∣ C(2R, R)` if and only if `τ₂(S₁, T₁) = 0` and `τ₂(g, M₁) = 0`. -/
theorem dvd_iff_land {x r g E : ℕ}
    (hE : (E : ℤ) = d.S₁ (x : ℤ) ((2 : ℤ) ^ r) g) (hElt : E < 2 * (2 ^ (d.t + 4 * r)) ^ d.len)
    (hg : g < (2 ^ (d.t + 4 * r)) ^ d.top) :
    ((d.N ((2 : ℤ) ^ r)).toNat ^ 2 ∣ (d.R (x : ℤ) ((2 : ℤ) ^ r) g).toNat.centralBinom ↔
      E &&& ((2 ^ (d.t + 4 * r) - 2) * (2 ^ (d.t + 4 * r)) ^ d.top) = 0 ∧
        g &&& d.maskNat (d.t + 4 * r) r = 0) := by
  obtain ⟨k, hk⟩ : ∃ k, k = d.t + 4 * r := ⟨_, rfl⟩
  rw [← hk] at hElt hg ⊢
  have hN := d.N_two_pow r
  have hN₁ := d.N₁_two_pow r
  have hN₂ := d.N₂_two_pow r
  have hT₁ := d.T₁_two_pow r
  have hM₁ := d.M₁_two_pow r
  rw [← hk] at hN hN₁ hN₂ hT₁ hM₁
  have hb : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hTb := d.T₁_nonneg_lt (b := 2 ^ r) hb
  have hMb := d.M₁_nonneg_lt (b := 2 ^ r) hb
  push_cast at hTb hMb
  -- the natural-number bounds on the digits
  have hT₁lt : (2 ^ k - 2) * (2 ^ k) ^ d.top < 2 ^ (1 + k * d.len) := by
    have h := hTb.2
    rw [hN₁, hT₁] at h
    exact_mod_cast h
  have hMlt : d.maskNat k r < 2 ^ (k * d.top) := by
    have h := hMb.2
    rw [hN₂, hM₁, ← pow_mul] at h
    exact_mod_cast h
  have hE₁ : E < 2 ^ (1 + k * d.len) := by
    rw [pow_add, pow_one]
    rw [← pow_mul] at hElt
    exact hElt
  have hgt : g < 2 ^ (k * d.top) := by
    rw [← pow_mul] at hg
    exact hg
  have hSlt : E + 2 ^ (1 + k * d.len) * g < 2 ^ (1 + k * d.len + k * d.top) := by
    rw [pow_add (2 : ℕ) (1 + k * d.len) (k * d.top)]
    exact nat_add_mul_lt_mul hE₁ hgt
  have hTlt : (2 ^ k - 2) * (2 ^ k) ^ d.top + 2 ^ (1 + k * d.len) * d.maskNat k r <
      2 ^ (1 + k * d.len + k * d.top) := by
    rw [pow_add (2 : ℕ) (1 + k * d.len) (k * d.top)]
    exact nat_add_mul_lt_mul hT₁lt hMlt
  -- the integer values are casts of natural numbers
  have hNc : d.N ((2 : ℤ) ^ r) = ((2 ^ (1 + k * d.len + k * d.top) : ℕ) : ℤ) := by
    simp only [hN, Nat.cast_pow, Nat.cast_ofNat]
  have hS : d.S (x : ℤ) ((2 : ℤ) ^ r) g = ((E + 2 ^ (1 + k * d.len) * g : ℕ) : ℤ) := by
    rw [Setup.S, ← hE, hN₁]
    push_cast
    ring
  have hT : d.T ((2 : ℤ) ^ r) =
      ((((2 ^ k - 2) * (2 ^ k) ^ d.top + 2 ^ (1 + k * d.len) * d.maskNat k r : ℕ)) : ℤ) := by
    rw [Setup.T, hT₁, hM₁, hN₁]
    push_cast
    ring
  have h1 : 2 ^ (1 + k * d.len + k * d.top) ≤ (2 ^ (1 + k * d.len + k * d.top)) ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  have h2 : 1 ≤ (2 ^ (1 + k * d.len + k * d.top)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have hR : d.R (x : ℤ) ((2 : ℤ) ^ r) g =
      ((((E + 2 ^ (1 + k * d.len) * g) * ((2 ^ (1 + k * d.len + k * d.top)) ^ 2 -
          2 ^ (1 + k * d.len + k * d.top)) +
        ((2 ^ k - 2) * (2 ^ k) ^ d.top + 2 ^ (1 + k * d.len) * d.maskNat k r + 1) *
          ((2 ^ (1 + k * d.len + k * d.top)) ^ 2 - 1) : ℕ) : ℤ)) := by
    rw [Setup.R, hS, hT, hNc]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
    ring
  rw [hNc, Int.toNat_natCast, hR, Int.toNat_natCast]
  rw [← Nat.land_eq_zero_iff_sq_dvd_centralBinom hSlt hTlt]
  exact Nat.land_add_two_pow_mul_eq_zero_iff hE₁ hT₁lt

/-! ### The code: coefficient extraction and the digit lemma -/

/-- The value of the code polynomial at `B` is `1 + x B + ∑_{j ∈ maskSet} f j B ^ j` ((3.7),
(M2)). -/
theorem eval_codePoly_codeOf (x : ℕ) (f : ℕ → ℕ) (B : ℤ) :
    (codePoly 4 (d.codeOf x f)).eval B = 1 + x * B + ∑ j ∈ d.maskSet, (f j : ℤ) * B ^ j := by
  rw [eval_codePoly, Fin.sum_univ_succ, maskSet, sum_map, Finset.sum_range, add_assoc]
  simp [codeOf]
  rfl

/-- The value of `D₀(X)` at `X = B` is `D₀`. -/
theorem eval_D₀poly (b : ℤ) : d.D₀poly.eval (d.B b) = d.D₀ b := by
  simp only [D₀poly, D₀, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, expo]
  norm_num

/-- The coefficients of `D₀(X)` are at most `m` in absolute value. -/
theorem abs_coeff_D₀poly_le (n : ℕ) : |d.D₀poly.coeff n| ≤ d.m := by
  rw [D₀poly, finsetSum_coeff]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  rw [coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- `c(X) ^ 4 D₀(X)` has degree `< L = 9 · 5 ^ ν + 1`. -/
theorem natDegree_lt_len (z : Fin (d.ν + 1) → ℕ) :
    (codePoly 4 z ^ 4 * d.D₀poly).natDegree < d.len := by
  have h1 : (codePoly 4 z).natDegree ≤ 5 ^ d.ν := natDegree_codePoly_le 4 z
  have h2 : d.D₀poly.natDegree ≤ d.top :=
    natDegree_sum_le_of_forall_le _ _ fun α _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  calc _ ≤ (codePoly 4 z ^ 4).natDegree + d.D₀poly.natDegree := natDegree_mul_le
    _ ≤ 4 * 5 ^ d.ν + 5 ^ (d.ν + 1) :=
      add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left 4 h1)) h2
    _ < d.len := by rw [len, pow_succ]; omega

/-- (M1) and the choice of `β`: if `x < b = 2 ^ r` and all digits `f j < b`, the coefficients of
`c(X) ^ 4 D₀(X)` are less than `B / 2` in absolute value. -/
theorem two_mul_abs_coeff_lt {x r : ℕ} {f : ℕ → ℕ}
    (hx : x < 2 ^ r) (hf : ∀ j, f j < 2 ^ r) (n : ℕ) :
    2 * |(codePoly 4 (d.codeOf x f) ^ 4 * d.D₀poly).coeff n| < 2 ^ (d.t + 4 * r) := by
  have hcode : ∀ k : Fin (d.ν + 1), d.codeOf x f k < 2 ^ r := by
    intro k
    induction k using Fin.cases with
    | zero => simpa [codeOf] using hx
    | succ i =>
      simp only [codeOf, Fin.cons_succ]
      exact hf _
  have hZ : ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ) ≤
      ((d.ν : ℤ) + 1) * 2 ^ r := by
    have h := Finset.sum_le_sum (s := univ) (f := fun k => ((d.codeOf x f k : ℕ) : ℤ))
      (g := fun _ => (2 : ℤ) ^ r) fun k _ => by exact_mod_cast (hcode k).le
    simpa using h
  have hb1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hZ0 : 0 ≤ ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ) :=
    Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hT : 1 + ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ) ≤
      ((d.ν : ℤ) + 2) * 2 ^ r := by
    nlinarith
  have hT4 : (1 + ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ)) ^ 4 ≤
      ((d.ν : ℤ) + 2) ^ 4 * 2 ^ (4 * r) := by
    calc _ ≤ (((d.ν : ℤ) + 2) * 2 ^ r) ^ 4 := pow_le_pow_left₀ (by linarith) hT 4
      _ = ((d.ν : ℤ) + 2) ^ 4 * 2 ^ (4 * r) := by ring
  have hm0 : 0 ≤ d.m := d.m_nonneg
  have hcoef : |(codePoly 4 (d.codeOf x f) ^ 4 * d.D₀poly).coeff n| ≤
      (1 + ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ)) ^ 4 * d.m :=
    abs_coeff_codePoly_pow_mul_le 4 (d.codeOf x f) d.abs_coeff_D₀poly_le n
  have hQ : 0 < ((d.ν : ℤ) + 2) ^ 4 * 2 ^ (4 * r) := by positivity
  have hle : 2 ^ 8 * ((d.ν : ℤ) + 2) ^ 4 * (d.m + 1) ≤ 2 ^ d.t := d.le_two_pow
  have hpow : (2 : ℤ) ^ (d.t + 4 * r) = 2 ^ d.t * 2 ^ (4 * r) := pow_add _ _ _
  have h1 : (1 + ∑ k : Fin (d.ν + 1), ((d.codeOf x f k : ℕ) : ℤ)) ^ 4 * d.m ≤
      ((d.ν : ℤ) + 2) ^ 4 * 2 ^ (4 * r) * d.m :=
    mul_le_mul_of_nonneg_right hT4 hm0
  have h2 : 2 * (((d.ν : ℤ) + 2) ^ 4 * 2 ^ (4 * r) * d.m) <
      2 ^ 8 * ((d.ν : ℤ) + 2) ^ 4 * (d.m + 1) * 2 ^ (4 * r) := by
    nlinarith [mul_nonneg hQ.le hm0]
  have h3 : 2 ^ 8 * ((d.ν : ℤ) + 2) ^ 4 * (d.m + 1) * 2 ^ (4 * r) ≤ 2 ^ d.t * 2 ^ (4 * r) :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  rw [hpow]
  linarith

/-- (3.10), (M5): the coefficient of `X ^ 5 ^ (ν + 1)` in `c(X) ^ 4 D₀(X)` is `4! P(z)`. -/
theorem coeff_top (z : Fin (d.ν + 1) → ℕ) :
    (codePoly 4 z ^ 4 * d.D₀poly).coeff d.top =
      ((4 : ℕ).factorial : ℤ) * MvPolynomial.eval (fun i => (z i : ℤ)) d.P := by
  have hK : 4 * (4 + 1) ^ d.ν ≤ d.top := by
    unfold top
    rw [pow_succ]
    norm_num
    linarith [Nat.zero_le (5 ^ d.ν)]
  exact (coeff_codePoly_pow_mul_sum 4 z hK d.Pc).trans (d.coding (fun i => (z i : ℤ))).symm

/-- `S₁` is `2 f(B) + B ∑_{i < L} B ^ i` for `f = c(X) ^ 4 D₀(X)`, when `g` is the code of the
digits `f`. -/
theorem S₁_eq_eval (x r : ℕ) (f : ℕ → ℕ) :
    d.S₁ (x : ℤ) ((2 : ℤ) ^ r) (∑ j ∈ d.maskSet, f j * (2 ^ (d.t + 4 * r)) ^ j : ℕ) =
      2 * (codePoly 4 (d.codeOf x f) ^ 4 * d.D₀poly).eval (2 ^ (d.t + 4 * r)) +
        2 ^ (d.t + 4 * r) * ∑ i ∈ range d.len, (2 ^ (d.t + 4 * r) : ℤ) ^ i := by
  have hB : d.B ((2 : ℤ) ^ r) = 2 ^ (d.t + 4 * r) := d.B_two_pow r
  have hev : (codePoly 4 (d.codeOf x f) ^ 4 * d.D₀poly).eval (2 ^ (d.t + 4 * r)) =
      (1 + (x : ℤ) * 2 ^ (d.t + 4 * r) +
        ∑ j ∈ d.maskSet, (f j : ℤ) * (2 ^ (d.t + 4 * r) : ℤ) ^ j) ^ 4 *
        d.D₀ ((2 : ℤ) ^ r) := by
    rw [← hB, eval_mul, eval_pow, d.eval_codePoly_codeOf, d.eval_D₀poly]
  simp only [S₁, code]
  rw [hev, hB]
  push_cast
  ring

/-- The candidate solution as integers is `Fin.cons x z`. -/
theorem cast_codeOf (x : ℕ) (f : ℕ → ℕ) :
    (fun i => (d.codeOf x f i : ℤ)) = Fin.cons (x : ℤ) fun i => (f (5 ^ ((i : ℕ) + 1)) : ℤ) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [codeOf]

/-- (3.11)–(3.12), by the digit lemma (Lemma 2.8): if `x < b = 2 ^ r` and `g` is the code of
digits `f j < b`, then `S₁ = 2 E₀` is a natural number `< N₁`, and `τ₂(S₁, T₁) = 0` if and only if
the coded tuple is a solution. -/
theorem code_spec {x r : ℕ} {f : ℕ → ℕ} (hx : x < 2 ^ r) (hf : ∀ j, f j < 2 ^ r) :
    ∃ E : ℕ,
      (E : ℤ) = d.S₁ (x : ℤ) ((2 : ℤ) ^ r) (∑ j ∈ d.maskSet, f j * (2 ^ (d.t + 4 * r)) ^ j : ℕ) ∧
      E < 2 * (2 ^ (d.t + 4 * r)) ^ d.len ∧
      (E &&& ((2 ^ (d.t + 4 * r) - 2) * (2 ^ (d.t + 4 * r)) ^ d.top) = 0 ↔
        MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f (5 ^ ((i : ℕ) + 1)) : ℤ)) d.P = 0) := by
  set k := d.t + 4 * r
  have hk : 0 < k := by
    have := d.le_two_pow_t
    have hm := d.m_nonneg
    have : (2 : ℤ) ^ 12 ≤ 2 ^ d.t := by nlinarith
    have : 12 ≤ d.t := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 this
    omega
  have hf' := d.two_mul_abs_coeff_lt hx hf
  have hL := d.natDegree_lt_len (d.codeOf x f)
  obtain ⟨h0, hlt⟩ := two_mul_eval_add_mem_Ico hk hf' hL
  obtain ⟨E, hEeq⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨E, by rw [← hEeq, d.S₁_eq_eval], by rw [hEeq] at hlt; exact_mod_cast hlt, ?_⟩
  rw [land_eq_zero_iff_coeff_eq_zero hk hf' hL hEeq.symm, d.coeff_top, d.cast_codeOf]
  simp [Nat.factorial_ne_zero]

/-! ### Sufficiency and necessity -/

/-- Jones (1982), §3, sufficiency: if `b = 2 ^ r > x`, `g < 2 b B ^ 5 ^ ν` and `N² ∣ C(2R, R)`,
then `x` is represented. -/
theorem rep_of_dvd {x r g : ℕ} (hx : x < 2 ^ r) (hg : (g : ℤ) < d.cap ((2 : ℤ) ^ r))
    (h : (d.N ((2 : ℤ) ^ r)).toNat ^ 2 ∣ (d.R (x : ℤ) ((2 : ℤ) ^ r) g).toNat.centralBinom) :
    d.Rep x := by
  set k := d.t + 4 * r
  have hb : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; rfl
  -- `S₁` is a natural number below `N₁`
  have hS₁pos := d.S₁_pos x g hb
  have hS₁lt := d.S₁_lt_N₁ (g := g) hx (by rw [hcast]; exact hg)
  rw [hcast, d.N₁_two_pow] at hS₁lt
  rw [hcast] at hS₁pos
  obtain ⟨E, hE⟩ := Int.eq_ofNat_of_zero_le hS₁pos.le
  have hElt : E < 2 * (2 ^ k) ^ d.len := by
    have : (E : ℤ) < 2 ^ (1 + k * d.len) := hE ▸ hS₁lt
    rw [pow_add, pow_mul, pow_one] at this
    exact_mod_cast this
  -- `g < B ^ (5 ^ ν + 1) ≤ B ^ 5 ^ (ν + 1)`
  have hcap := d.cap_le_N₂ hb
  rw [hcast, d.B_two_pow, d.N₂_two_pow] at hcap
  have hg' : (g : ℤ) < (2 ^ k) ^ (5 ^ d.ν + 1) := hg.trans_le hcap.1
  have hgk : g < (2 ^ k) ^ (5 ^ d.ν + 1) := by exact_mod_cast hg'
  have hgtop : g < (2 ^ k) ^ d.top := by exact_mod_cast hg'.trans_le hcap.2
  obtain ⟨hτ₁, hτ₂⟩ := (d.dvd_iff_land hE.symm hElt hgtop).1 h
  -- the mask: `g` is the code of digits `f j < b`
  obtain ⟨f, hf, rfl⟩ :=
    (Nat.land_mask_eq_zero_iff (show r ≤ d.t + 4 * r by omega) d.maskSet_subset hgk).1 hτ₂
  -- the code
  obtain ⟨E', hE', -, hiff⟩ := d.code_spec hx hf
  have : E' = E := by exact_mod_cast hE'.trans hE
  subst this
  exact ⟨_, hiff.1 hτ₁⟩

/-- A function on `Fin ν` read off at the places `5 ^ (i + 1)`. -/
private theorem extend_apply_pow {ν : ℕ} (z : Fin ν → ℕ) (i : Fin ν) :
    Function.extend (fun i : Fin ν => 5 ^ ((i : ℕ) + 1)) z 0 (5 ^ ((i : ℕ) + 1)) = z i :=
  Function.Injective.extend_apply (fun a b h => Fin.ext (by
    simpa using Nat.pow_right_injective (by norm_num : 2 ≤ 5) h)) z (0 : ℕ → ℕ) i

/-- Digits `c j ≤ b - 1` placed at the places of `s ⊆ range (N + 1)` in base `B > b ≥ 1`
sum to less than `b B ^ N`. -/
private theorem digit_sum_lt (B b : ℤ) (N : ℕ) (s : Finset ℕ) (c : ℕ → ℤ)
    (hs : s ⊆ range (N + 1))
    (hc : ∀ j, c j ≤ b - 1) (hb : 1 ≤ b) (hBb : b < B) :
    ∑ j ∈ s, c j * B ^ j < b * B ^ N := by
  have hB0 : 0 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hstep1 : ∑ j ∈ s, c j * B ^ j ≤ ∑ j ∈ s, (b - 1) * B ^ j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (pow_nonneg hB0 j)
  have hstep2 : ∑ j ∈ s, (b - 1) * B ^ j ≤ (b - 1) * ∑ j ∈ range (N + 1), B ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun j _ _ =>
      mul_nonneg (by linarith) (pow_nonneg hB0 j)
  have hgeom : (∑ j ∈ range (N + 1), B ^ j) * (B - 1) = B ^ (N + 1) - 1 := geom_sum_mul B (N + 1)
  have hP : 0 < B ^ N := pow_pos hBpos N
  have hG : ∑ j ∈ s, c j * B ^ j ≤ (b - 1) * ∑ j ∈ range (N + 1), B ^ j :=
    hstep1.trans hstep2
  have h1 : (B - 1) * ∑ j ∈ s, c j * B ^ j ≤
      (B - 1) * ((b - 1) * ∑ j ∈ range (N + 1), B ^ j) :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  have h2 : (B - 1) * ((b - 1) * ∑ j ∈ range (N + 1), B ^ j) =
      (b - 1) * (B ^ (N + 1) - 1) := by
    rw [← hgeom]
    ring
  have h3 : (b - 1) * (B ^ (N + 1) - 1) < (B - 1) * (b * B ^ N) := by
    rw [pow_succ]
    nlinarith [mul_pos hP (show (0 : ℤ) < B - b by linarith)]
  have h4 : (B - 1) * ∑ j ∈ s, c j * B ^ j < (B - 1) * (b * B ^ N) := by linarith
  exact lt_of_mul_lt_mul_left h4 (by linarith)

/-- The code `g = ∑ z_i B ^ 5 ^ i` of digits `z_i < b` satisfies `g < b B ^ 5 ^ ν`
(Jones, p. 563: "`g < b B ^ (δ + 1) ^ ν` is necessary"). -/
theorem two_mul_code_lt_cap {r : ℕ} {f : ℕ → ℕ} (hf : ∀ j, f j < 2 ^ r) :
    2 * ((∑ j ∈ d.maskSet, f j * (2 ^ (d.t + 4 * r)) ^ j : ℕ) : ℤ) < d.cap ((2 : ℤ) ^ r) := by
  have hb1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hBb := d.two_mul_le_B hb1
  push_cast at hBb
  rw [B_two_pow] at hBb
  have hcap : d.cap ((2 : ℤ) ^ r) = 2 * 2 ^ r * (2 ^ (d.t + 4 * r)) ^ (5 ^ d.ν) := by
    rw [cap, B_two_pow]
  have hb : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hlt : (2 : ℤ) ^ r < 2 ^ (d.t + 4 * r) := by linarith
  have hc : ∀ j, (f j : ℤ) ≤ (2 : ℤ) ^ r - 1 := fun j => by
    have h : (f j : ℤ) < 2 ^ r := by exact_mod_cast hf j
    linarith
  have hG : ∑ j ∈ d.maskSet, (f j : ℤ) * ((2 : ℤ) ^ (d.t + 4 * r)) ^ j <
      (2 : ℤ) ^ r * ((2 : ℤ) ^ (d.t + 4 * r)) ^ (5 ^ d.ν) :=
    digit_sum_lt ((2 : ℤ) ^ (d.t + 4 * r)) ((2 : ℤ) ^ r) (5 ^ d.ν) d.maskSet
      (fun j => (f j : ℤ)) d.maskSet_subset hc hb hlt
  rw [hcap]
  push_cast
  linarith

/-- The code of digits that are not all zero is positive. -/
theorem code_pos {r : ℕ} {z : Fin d.ν → ℕ} (hz : ∃ i, z i ≠ 0) :
    0 < ∑ j ∈ d.maskSet,
      Function.extend (fun i : Fin d.ν => 5 ^ ((i : ℕ) + 1)) z 0 j * (2 ^ (d.t + 4 * r)) ^ j := by
  obtain ⟨i, hi⟩ := hz
  have hmem : (5 : ℕ) ^ ((i : ℕ) + 1) ∈ d.maskSet := by
    unfold maskSet
    exact Finset.mem_map.2 ⟨i, Finset.mem_range.2 i.isLt, rfl⟩
  have hterm : 0 < Function.extend (fun i : Fin d.ν => 5 ^ ((i : ℕ) + 1)) z 0
      (5 ^ ((i : ℕ) + 1)) * (2 ^ (d.t + 4 * r)) ^ (5 ^ ((i : ℕ) + 1)) := by
    rw [extend_apply_pow]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (by positivity)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun j =>
    Function.extend (fun i : Fin d.ν => 5 ^ ((i : ℕ) + 1)) z 0 j * (2 ^ (d.t + 4 * r)) ^ j)
    (fun _ _ => Nat.zero_le _) hmem)

/-- Jones (1982), §3, necessity: if `x` is represented, then there are a power of two `b > x` and
a positive `g < b B ^ 5 ^ ν` with `N² ∣ C(2R, R)`. -/
theorem exists_of_rep {x : ℕ} (h : d.Rep x) :
    ∃ r g : ℕ, x < 2 ^ r ∧ 0 < g ∧ 2 * (g : ℤ) < d.cap ((2 : ℤ) ^ r) ∧
      (d.N ((2 : ℤ) ^ r)).toNat ^ 2 ∣ (d.R (x : ℤ) ((2 : ℤ) ^ r) g).toNat.centralBinom := by
  obtain ⟨z, hz⟩ := h
  set r := x + ∑ i, z i
  have hx : x < 2 ^ r := (Nat.le_add_right x _).trans_lt Nat.lt_two_pow_self
  set f := Function.extend (fun i : Fin d.ν => 5 ^ ((i : ℕ) + 1)) z 0 with hfdef
  have hf : ∀ j, f j < 2 ^ r := by
    intro j
    by_cases hj : ∃ i : Fin d.ν, 5 ^ ((i : ℕ) + 1) = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hfdef, extend_apply_pow]
      exact ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ x)).trans_lt Nat.lt_two_pow_self
    · rw [hfdef, Function.extend_apply' _ _ _ hj]
      exact Nat.two_pow_pos r
  have hzf : (fun i : Fin d.ν => (f (5 ^ ((i : ℕ) + 1)) : ℤ)) = fun i => (z i : ℤ) := by
    funext i
    rw [hfdef, extend_apply_pow]
  set k := d.t + 4 * r
  have hz0 : ∃ i, z i ≠ 0 := by
    by_contra! h0
    have h1 := d.one_le_eval x
    have : (fun i => ((z i : ℕ) : ℤ)) = fun _ => 0 := by
      funext i
      simp [h0 i]
    rw [this] at hz
    omega
  refine ⟨r, _, hx, d.code_pos hz0, d.two_mul_code_lt_cap hf, ?_⟩
  obtain ⟨E, hE, hElt, hiff⟩ := d.code_spec hx hf
  have hb : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hcast : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; rfl
  have hcap := d.cap_le_N₂ hb
  rw [hcast, d.B_two_pow, d.N₂_two_pow] at hcap
  have hg' := (d.two_mul_code_lt_cap (r := r) hf)
  have hgk : (∑ j ∈ d.maskSet, f j * (2 ^ k) ^ j) < (2 ^ k) ^ (5 ^ d.ν + 1) := by
    have : ((∑ j ∈ d.maskSet, f j * (2 ^ k) ^ j : ℕ) : ℤ) < (2 ^ k) ^ (5 ^ d.ν + 1) := by
      have h0 : (0 : ℤ) ≤ ((∑ j ∈ d.maskSet, f j * (2 ^ k) ^ j : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith [hcap.1]
    exact_mod_cast this
  have hgtop : (∑ j ∈ d.maskSet, f j * (2 ^ k) ^ j) < (2 ^ k) ^ d.top := by
    have : ((∑ j ∈ d.maskSet, f j * (2 ^ k) ^ j : ℕ) : ℤ) < (2 ^ k) ^ d.top := by
      have := hcap.2
      push_cast at hgk ⊢
      exact_mod_cast hgk.trans_le (by exact_mod_cast this)
    exact_mod_cast this
  refine (d.dvd_iff_land hE hElt hgtop).2 ⟨hiff.2 ?_, ?_⟩
  · rw [hzf]
    exact hz
  · exact (Nat.land_mask_eq_zero_iff (show r ≤ d.t + 4 * r by omega) d.maskSet_subset
      hgk).2 ⟨f, hf, rfl⟩

end Mrdp.Jones.NineUnknowns.Setup
