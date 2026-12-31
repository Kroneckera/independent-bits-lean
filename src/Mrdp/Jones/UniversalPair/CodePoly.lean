/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.Basic
public import Mrdp.Jones.Coding

/-!
# Jones's universal pair: the polynomial `-c ^ 4 D₀` and its middle coefficient

For a `Mrdp.Jones.UniversalPair.Setup` (a representation `P(x, z₁, …, z_ν)` of degree at most
`4`, Jones's integers `P_α` and `z = 2 ^ p`), this file studies the polynomial whose value at
`X = B` is `-c ^ 4 D₀` in Jones (1982), §4 (4.6)–(4.11) and §5 (D12), (D15), p. 569:
* `Mrdp.Jones.codePoly 4 zs = 1 + ∑ₖ zₖ X ^ 5 ^ k`, the code (3.7);
* `Setup.negD₀Poly = ∑* (z + P_α) X ^ (B₁ - e(α)) - z ∑_{j ≤ B₁} X ^ j`, the polynomial `-D₀`;
* `Setup.codeTimesPoly zs = codePoly 4 zs ^ 4 * negD₀Poly`.

The coefficient of `X ^ B₁` in `codeTimesPoly zs` is `4! P(zs)` (`Setup.coeff_codeTimesPoly`),
its coefficients are less than `B / 2` in absolute value and its degree is less than `2 B₁`. By
the digit lemma (Jones's Lemma 2.8), the condition `τ₂(S₃, T₃) = 0` of (D15) says exactly that
`P(zs) = 0` (`Setup.land_eq_zero_iff_eval_eq_zero`).
-/

@[expose] public section

open Finset Polynomial

namespace Mrdp.Jones.UniversalPair

namespace Setup

variable (d : Setup)

/-! ### Basic facts on the constants -/

private theorem one_lt_z : 1 < d.z := by
  have h := d.abs_Pc_add_one_lt (Pi.single (0 : Fin (d.ν + 2)) 4 : Fin (d.ν + 2) → ℕ)
    (by simp [Finset.mem_piAntidiag])
  have h1 : (1 : ℤ) < 2 ^ d.p := by
    have := abs_nonneg (d.Pc (Pi.single (0 : Fin (d.ν + 2)) 4 : Fin (d.ν + 2) → ℕ))
    linarith
  unfold z
  exact_mod_cast h1

/-- `z = 2 ^ p` is at least `2`, since it exceeds `|P_α| + 1`. -/
theorem two_le_z : 2 ≤ d.z := d.one_lt_z

/-- `B₁ = 5 ^ (ν + 1)` is `5 · 5 ^ ν`. -/
theorem B₁_eq : d.B₁ = 5 * 5 ^ d.ν := by
  rw [B₁, pow_succ, mul_comm]

/-- `B₁ ≥ 25`, since `ν ≥ 1`. -/
theorem twentyfive_le_B₁ : 25 ≤ d.B₁ := by
  have h := Nat.pow_le_pow_right (show 0 < 5 by norm_num) d.one_le_ν
  rw [B₁_eq]; omega

/-- The digit of `y` with the index `α` is `z + P_α`; no truncation occurs. -/
theorem digit_cast {α : Fin (d.ν + 2) → ℕ} (hα : α ∈ univ.piAntidiag 4) :
    (d.digit α : ℤ) = d.z + d.Pc α := by
  have h := d.abs_Pc_add_one_lt α hα
  have hz : (d.z : ℤ) = 2 ^ d.p := by simp [Setup.z]
  have hnn : (0 : ℤ) ≤ (d.z : ℤ) + d.Pc α := by
    have := neg_abs_le (d.Pc α)
    rw [hz]; linarith
  unfold digit
  exact Int.toNat_of_nonneg hnn

/-- The digits `z + P_α` of `y` are at most `2z - 2`. -/
theorem digit_add_two_le {α : Fin (d.ν + 2) → ℕ} (hα : α ∈ univ.piAntidiag 4) :
    d.digit α + 2 ≤ 2 * d.z := by
  have h := d.abs_Pc_add_one_lt α hα
  have hz : (d.z : ℤ) = 2 ^ d.p := by simp [Setup.z]
  have hc := d.digit_cast hα
  have hle := le_abs_self (d.Pc α)
  have : (d.digit α : ℤ) + 2 ≤ 2 * d.z := by
    rw [hz] at hc ⊢
    linarith
  exact_mod_cast this

private theorem expo_le {α : Fin (d.ν + 2) → ℕ} (hα : α ∈ univ.piAntidiag 4) :
    d.expo α ≤ 4 * 5 ^ d.ν :=
  Nat.sum_mul_succ_pow_le hα

private theorem expo_le_B₁ {α : Fin (d.ν + 2) → ℕ}
    (hα : α ∈ univ.piAntidiag 4) : d.expo α ≤ d.B₁ := by
  have := d.expo_le hα; rw [B₁_eq]; omega

private theorem injOn_expo : Set.InjOn d.expo (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)) :=
  Nat.injOn_sum_mul_succ_pow d.ν 4

/-- The places `B₁ - e(α)` of the digits of `y` are distinct. -/
theorem injOn_B₁_sub_expo :
    Set.InjOn (fun α => d.B₁ - d.expo α) (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)) := by
  intro α hα β hβ h
  have h1 := d.expo_le_B₁ hα
  have h2 := d.expo_le_B₁ hβ
  exact d.injOn_expo hα hβ (by simp only at h; omega)

/-! ### The polynomial `-D₀` -/

/-- The polynomial `-D₀(X) = ∑* (z + P_α) X ^ (B₁ - e(α)) - z ∑_{j ≤ B₁} X ^ j` of (4.6), (D12):
its value at `X = B` is `e - z (λ + Q)` when `e`, `λ` and `Q` have their intended values. -/
noncomputable def negD₀Poly : ℤ[X] :=
  ∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α) -
    C (d.z : ℤ) * ∑ j ∈ range (d.B₁ + 1), X ^ j

/-- The polynomial `-c(X) ^ 4 D₀(X)` of (4.9) and (D15). -/
noncomputable def codeTimesPoly (zs : Fin (d.ν + 1) → ℕ) : ℤ[X] := codePoly 4 zs ^ 4 * d.negD₀Poly

/-- The value of `-D₀(X)` at `B`. -/
theorem eval_negD₀Poly (B : ℕ) :
    d.negD₀Poly.eval (B : ℤ) =
      ((∑ α ∈ univ.piAntidiag 4, d.digit α * B ^ (d.B₁ - d.expo α) : ℕ) : ℤ) -
        d.z * ((∑ j ∈ range (d.B₁ + 1), B ^ j : ℕ) : ℤ) := by
  simp [negD₀Poly, eval_finsetSum]

/-- The coefficients of `∑* (z + P_α) X ^ (B₁ - e(α))` lie in `[0, 2z - 2]` (the exponents are
distinct). -/
theorem coeff_digitPoly_mem (n : ℕ) :
    0 ≤ (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)).coeff n ∧
      (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)).coeff n ≤
        2 * (d.z : ℤ) - 2 := by
  have hz : (2 : ℤ) ≤ d.z := by exact_mod_cast d.two_le_z
  rw [finsetSum_coeff]
  by_cases h : ∃ α ∈ univ.piAntidiag 4, n = d.B₁ - d.expo α
  · obtain ⟨α, hα, hn⟩ := h
    have hval : ∑ β ∈ univ.piAntidiag 4, (C (d.digit β : ℤ) * X ^ (d.B₁ - d.expo β)).coeff n
        = (d.digit α : ℤ) := by
      rw [Finset.sum_eq_single_of_mem α hα]
      · rw [coeff_C_mul_X_pow, ite_eq_left hn]
      · intro β hβ hne
        have hnb : n ≠ d.B₁ - d.expo β := fun hnb =>
          hne (d.injOn_B₁_sub_expo hβ hα (hnb.symm.trans hn))
        rw [coeff_C_mul_X_pow, ite_eq_right hnb]
    rw [hval]
    have h2 := d.digit_add_two_le hα
    constructor
    · positivity
    · omega
  · push Not at h
    have hval : ∑ β ∈ univ.piAntidiag 4, (C (d.digit β : ℤ) * X ^ (d.B₁ - d.expo β)).coeff n
        = 0 :=
      Finset.sum_eq_zero fun β hβ => by
        have hnb : n ≠ d.B₁ - d.expo β := h β hβ
        rw [coeff_C_mul_X_pow, ite_eq_right hnb]
    rw [hval]
    constructor <;> omega

/-- The polynomial `∑* (z + P_α) X ^ (B₁ - e(α))` has no coefficient beyond `X ^ B₁`. -/
theorem coeff_digitPoly_eq_zero (n : ℕ) (hn : d.B₁ < n) :
    (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)).coeff n = 0 := by
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun α _ => ?_
  have hne : n ≠ d.B₁ - d.expo α := by omega
  rw [coeff_C_mul_X_pow, ite_eq_right hne]

private theorem abs_coeff_negD₀Poly_le (n : ℕ) :
    |d.negD₀Poly.coeff n| ≤ d.z := by
  have hG : (∑ j ∈ range (d.B₁ + 1), (X : ℤ[X]) ^ j).coeff n = if n ≤ d.B₁ then 1 else 0 := by
    rw [finsetSum_coeff]
    simp [coeff_X_pow]
  have hcoef : d.negD₀Poly.coeff n =
      (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)).coeff n -
        (d.z : ℤ) * (if n ≤ d.B₁ then 1 else 0) := by
    rw [negD₀Poly, coeff_sub, coeff_C_mul, hG]
  rw [hcoef]
  by_cases hn : n ≤ d.B₁
  · obtain ⟨h0, h1⟩ := d.coeff_digitPoly_mem n
    rw [ite_eq_left hn, abs_le]
    constructor <;> linarith
  · have h0 := d.coeff_digitPoly_eq_zero n (by omega)
    rw [ite_eq_right hn, h0]
    simp

private theorem natDegree_negD₀Poly_le : d.negD₀Poly.natDegree ≤ d.B₁ := by
  unfold negD₀Poly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun α _ => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.sub_le _ _
  · refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine (le_of_eq (natDegree_X_pow j)).trans ?_
    have := Finset.mem_range.mp hj
    omega

private theorem natDegree_codeTimesPoly_lt (zs : Fin (d.ν + 1) → ℕ) :
    (d.codeTimesPoly zs).natDegree < 2 * d.B₁ := by
  unfold codeTimesPoly
  have h1 : (codePoly 4 zs ^ 4).natDegree ≤ 4 * 5 ^ d.ν :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_codePoly_le 4 zs))
  have h2 := natDegree_mul_le (p := codePoly 4 zs ^ 4) (q := d.negD₀Poly)
  have h3 := d.natDegree_negD₀Poly_le
  have h4 : 0 < 5 ^ d.ν := by positivity
  rw [B₁_eq] at h3 ⊢
  omega

/-- **The middle coefficient** (Jones (1982), p. 566 and p. 569): the coefficient of `X ^ B₁` in
`-c(X) ^ 4 D₀(X)` is `4! P(zs)`. -/
theorem coeff_codeTimesPoly (zs : Fin (d.ν + 1) → ℕ) :
    (d.codeTimesPoly zs).coeff d.B₁ = 24 * MvPolynomial.eval (fun k => (zs k : ℤ)) d.P := by
  have h : 4 * (4 + 1) ^ d.ν ≤ d.B₁ := by
    rw [B₁_eq]; norm_num
  have hE' : (codePoly 4 zs ^ 4 *
      ∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)).coeff d.B₁ =
      ∑ α ∈ univ.piAntidiag 4,
        (Nat.multinomial univ α : ℤ) * (d.digit α : ℤ) *
          ∏ k : Fin (d.ν + 1), (zs k : ℤ) ^ α k.succ :=
    coeff_codePoly_pow_mul_sum 4 zs h fun α => (d.digit α : ℤ)
  have hG' : (codePoly 4 zs ^ 4 * ∑ j ∈ range (d.B₁ + 1), (X : ℤ[X]) ^ j).coeff d.B₁ =
      ∑ α ∈ univ.piAntidiag 4,
        (Nat.multinomial univ α : ℤ) * ∏ k : Fin (d.ν + 1), (zs k : ℤ) ^ α k.succ :=
    coeff_codePoly_pow_mul_geom 4 zs h
  have hc : (24 : ℤ) * MvPolynomial.eval (fun k => (zs k : ℤ)) d.P =
      ∑ α ∈ univ.piAntidiag 4,
        (Nat.multinomial univ α : ℤ) * d.Pc α * ∏ k : Fin (d.ν + 1), (zs k : ℤ) ^ α k.succ := by
    have := d.coding (fun k => (zs k : ℤ))
    rw [show ((4 : ℕ).factorial : ℤ) = 24 by norm_num [Nat.factorial]] at this
    exact this
  have hsplit : codePoly 4 zs ^ 4 *
      (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α) -
        C (d.z : ℤ) * ∑ j ∈ range (d.B₁ + 1), (X : ℤ[X]) ^ j) =
      codePoly 4 zs ^ 4 * (∑ α ∈ univ.piAntidiag 4, C (d.digit α : ℤ) * X ^ (d.B₁ - d.expo α)) -
        C (d.z : ℤ) * (codePoly 4 zs ^ 4 * ∑ j ∈ range (d.B₁ + 1), (X : ℤ[X]) ^ j) := by
    ring
  rw [codeTimesPoly, negD₀Poly, hsplit, coeff_sub, coeff_C_mul, hE', hG', hc, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro α hα
  rw [digit_cast d hα]
  ring

/-- Arithmetic for the coefficient bound: `(ν + 1) ^ 4 z < (2z) ^ (B₁ + 1)`. -/
theorem pow_four_mul_z_lt : (d.ν + 1) ^ 4 * d.z < (2 * d.z) ^ (d.B₁ + 1) := by
  have hz : 1 < d.z := d.one_lt_z
  have h45 : ∀ m : ℕ, 4 * m ≤ 5 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      linarith
  have hA : (d.ν + 1) ^ 4 < 2 ^ (d.B₁ + 1) := by
    have h1 : d.ν + 1 < 2 ^ (d.ν + 1) := Nat.lt_two_pow_self
    have h2 : (d.ν + 1) ^ 4 < (2 ^ (d.ν + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : 4 * (d.ν + 1) ≤ d.B₁ + 1 := by
      have := h45 (d.ν + 1)
      unfold B₁
      omega
    have h4 : (2 ^ (d.ν + 1)) ^ 4 = 2 ^ (4 * (d.ν + 1)) := by
      rw [← pow_mul, mul_comm]
    have h5 : 2 ^ (4 * (d.ν + 1)) ≤ 2 ^ (d.B₁ + 1) :=
      Nat.pow_le_pow_right (by norm_num) h3
    omega
  have hzpos : 0 < d.z := by omega
  have hpow : d.z ≤ d.z ^ (d.B₁ + 1) := le_self_pow hz.le (by omega)
  calc (d.ν + 1) ^ 4 * d.z < 2 ^ (d.B₁ + 1) * d.z := by nlinarith
    _ ≤ 2 ^ (d.B₁ + 1) * d.z ^ (d.B₁ + 1) := Nat.mul_le_mul_left _ hpow
    _ = (2 * d.z) ^ (d.B₁ + 1) := by rw [mul_pow]

/-- **The coefficient bound** (Jones (1982), p. 566): if every `zₖ < b`, every coefficient of
`-c(X) ^ 4 D₀(X)` is less than `B / 2` in absolute value, `B = 2 b ^ 4 (2z) ^ (B₁ + 1)`. -/
theorem two_mul_abs_coeff_codeTimesPoly_lt {b : ℕ} (zs : Fin (d.ν + 1) → ℕ) (hzs : ∀ k, zs k < b)
    (n : ℕ) :
    2 * |(d.codeTimesPoly zs).coeff n| < 2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := by
  have hM' := abs_coeff_codePoly_pow_mul_le 4 zs d.abs_coeff_negD₀Poly_le n
  have hsumN : ∑ k : Fin (d.ν + 1), zs k + (d.ν + 1) ≤ (d.ν + 1) * b := by
    calc ∑ k : Fin (d.ν + 1), zs k + (d.ν + 1) = ∑ k : Fin (d.ν + 1), (zs k + 1) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ k : Fin (d.ν + 1), b := Finset.sum_le_sum fun k _ => Nat.succ_le_of_lt (hzs k)
      _ = (d.ν + 1) * b := by simp
  have hsumZ : ((∑ k : Fin (d.ν + 1), zs k : ℕ) : ℤ) + ((d.ν : ℤ) + 1) ≤
      ((d.ν : ℤ) + 1) * (b : ℤ) := by
    exact_mod_cast hsumN
  have hT : (1 + ∑ k : Fin (d.ν + 1), (zs k : ℤ)) ≤ ((d.ν : ℤ) + 1) * b := by
    push_cast at hsumZ
    linarith
  have hT0 : (0 : ℤ) ≤ 1 + ∑ k : Fin (d.ν + 1), (zs k : ℤ) := by
    have : (0 : ℤ) ≤ ∑ k : Fin (d.ν + 1), (zs k : ℤ) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith
  have h4 : (1 + ∑ k : Fin (d.ν + 1), (zs k : ℤ)) ^ 4 ≤ (((d.ν : ℤ) + 1) * b) ^ 4 :=
    pow_le_pow_left₀ hT0 hT 4
  have hz0 : (0 : ℤ) ≤ d.z := by positivity
  have h2 : (1 + ∑ k : Fin (d.ν + 1), (zs k : ℤ)) ^ 4 * (d.z : ℤ) ≤
      (b : ℤ) ^ 4 * (((d.ν : ℤ) + 1) ^ 4 * (d.z : ℤ)) := by
    have := mul_le_mul_of_nonneg_right h4 hz0
    calc _ ≤ _ := this
      _ = _ := by ring
  have hP : ((d.ν : ℤ) + 1) ^ 4 * (d.z : ℤ) < (2 * (d.z : ℤ)) ^ (d.B₁ + 1) := by
    exact_mod_cast d.pow_four_mul_z_lt
  have hbz : (0 : ℤ) < (b : ℤ) ^ 4 := by
    have hb : (0 : ℤ) < b := by
      have := hzs 0
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) this
    positivity
  have h3 : (b : ℤ) ^ 4 * (((d.ν : ℤ) + 1) ^ 4 * (d.z : ℤ)) <
      (b : ℤ) ^ 4 * (2 * (d.z : ℤ)) ^ (d.B₁ + 1) := mul_lt_mul_of_pos_left hP hbz
  have hcode : d.codeTimesPoly zs = codePoly 4 zs ^ 4 * d.negD₀Poly := rfl
  rw [hcode]
  linarith [hM', h2, h3]

/-- **The digit condition of (D15)** (Jones (1982), Lemma 2.8, (4.10)–(4.11), p. 569): if
`B = 2 ^ k = 2 b ^ 4 (2z) ^ (B₁ + 1)`, every `zₖ < b`, and
`S₃ = 2 (-c ^ 4 D₀) + B ∑_{i < 2B₁} B ^ i`, then `τ₂(S₃, (B - 2) B ^ B₁) = 0` if and only if
`P(zs) = 0`. -/
theorem land_eq_zero_iff_eval_eq_zero {b k : ℕ} (hB : 2 ^ k = 2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1))
    (zs : Fin (d.ν + 1) → ℕ) (hzs : ∀ i, zs i < b) (s₃ : ℕ)
    (hs₃ : (s₃ : ℤ) = 2 * (d.codeTimesPoly zs).eval (2 ^ k) +
      2 ^ k * ∑ i ∈ range (2 * d.B₁), (2 ^ k : ℤ) ^ i) :
    s₃ &&& ((2 ^ k - 2) * (2 ^ k) ^ d.B₁) = 0 ↔
      MvPolynomial.eval (fun i => (zs i : ℤ)) d.P = 0 := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [pow_zero, mul_assoc] at hB
      omega
    · exact h
  have hBZ : (2 : ℤ) ^ k = 2 * (b : ℤ) ^ 4 * (2 * (d.z : ℤ)) ^ (d.B₁ + 1) := by
    exact_mod_cast hB
  have hbound : ∀ n, 2 * |(d.codeTimesPoly zs).coeff n| < (2 : ℤ) ^ k := fun n => by
    rw [hBZ]
    exact d.two_mul_abs_coeff_codeTimesPoly_lt zs hzs n
  have hdeg := d.natDegree_codeTimesPoly_lt zs
  rw [land_eq_zero_iff_coeff_eq_zero hk hbound hdeg hs₃ d.B₁, d.coeff_codeTimesPoly zs]
  simp

end Setup

end Mrdp.Jones.UniversalPair
