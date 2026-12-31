/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.CodeDigits

/-!
# Jones's universal pair: the size estimates of §5

This file proves the inequalities of Jones (1982), §5, p. 568–569:
* from (D2), (D7) and the stacked inequality (D8), the blocks of (D13)–(D15) satisfy
  `0 ≤ Sᵢ < Nᵢ` and `0 ≤ Tᵢ < Nᵢ` (the case of `S₃`, where `D₀` may be negative, is
  `S₃_bounds`), so that Lemma 2.11 and Lemma 2.16 apply;
* conversely, the intended values `l = lSum B`, `e = eSum B` and the code `c` of a solution with
  bound `b` satisfy (D8) ("(D8) can be satisfied", p. 569; here `ν ≥ 1` is used).
It also records the geometric series `λ = ∑_{j < B₁} B ^ j` of (D7) (Jones's (4.3)).
-/

@[expose] public section

open Finset

namespace Mrdp.Jones.UniversalPair

/-! ### The geometric series `λ` of (D7) -/

/-- The geometric series: `1 + (∑_{j < n} B ^ j) (B - 1) = B ^ n`. -/
theorem one_add_geom_mul_sub_one {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    1 + (∑ j ∈ range n, B ^ j) * (B - 1) = B ^ n := by
  rw [geom_sum_mul_of_one_le hB n, add_tsub_cancel_of_le (Nat.one_le_pow _ _ hB)]

/-- `1 + λ (B - 1) = B ^ n` determines `λ`. -/
theorem eq_geom_of_one_add_mul {B lam n : ℕ} (hB : 2 ≤ B) (h : 1 + lam * (B - 1) = B ^ n) :
    lam = ∑ j ∈ range n, B ^ j := by
  have h2 := one_add_geom_mul_sub_one (by omega : 1 ≤ B) n
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < B - 1) ?_
  exact Nat.add_left_cancel (h.trans h2.symm)

/-! ### Consequences of (D2), (D7), (D8) -/

/-! ### Consequences of (D2), (D7), (D8) -/

/-- (D7) with `B ≥ 2`, `λ ≥ 1`: `λ < Q`, `B ≤ Q ≤ B λ < 2Q`. -/
theorem Q_facts {B lam Q : ℕ} (hB : 2 ≤ B) (hlam : 0 < lam) (hQ : Q = 1 + lam * (B - 1)) :
    lam < Q ∧ B ≤ Q ∧ Q ≤ B * lam ∧ B * lam < 2 * Q := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 2 := ⟨B - 2, by omega⟩
  obtain ⟨lam', rfl⟩ : ∃ lam', lam = lam' + 1 := ⟨lam - 1, by omega⟩
  have hB1 : B' + 2 - 1 = B' + 1 := by omega
  subst hQ
  rw [hB1]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The three parts of the stacked inequality (D8). -/
theorem lt_of_D8 {z B b l e c Q : ℕ}
    (h8 : e + 2 * z * b * l + 2 * z * B * c ^ 4 < 2 * z * Q) :
    e < 2 * z * Q ∧ b * l < Q ∧ B * c ^ 4 < Q := by
  have h2 : 2 * z * (b * l) < 2 * z * Q := by
    have e1 : 2 * z * (b * l) = 2 * z * b * l := by ring
    omega
  have h5 : 2 * z * (B * c ^ 4) < 2 * z * Q := by
    have e1 : 2 * z * (B * c ^ 4) = 2 * z * B * c ^ 4 := by ring
    omega
  exact ⟨by omega, lt_of_mul_lt_mul_left h2 (by positivity),
    lt_of_mul_lt_mul_left h5 (by positivity)⟩

/-- The code `g` is less than `Q`, by (D6) and (D8). -/
theorem g_lt_of {B c x g Q : ℕ} (hB : 1 ≤ B) (hc : c = 1 + x * B + g) (hBc : B * c ^ 4 < Q) :
    g < Q := by
  have h1 : g ≤ c := by omega
  have h2 : c ≤ c ^ 4 := Nat.le_self_pow (by norm_num) c
  have h3 : 1 * c ^ 4 ≤ B * c ^ 4 := Nat.mul_le_mul hB le_rfl
  rw [one_mul] at h3
  exact lt_of_le_of_lt (h1.trans (h2.trans h3)) hBc

/-- The block `T₁ = M₁ = Q - 1 - (b - 1) l` of (D11), (D13). -/
theorem M₁_bounds {Q b l : ℕ} (hb : 0 < b) (hbl : b * l < Q) :
    0 ≤ (Q : ℤ) - 1 - ((b : ℤ) - 1) * l ∧ (Q : ℤ) - 1 - ((b : ℤ) - 1) * l < Q := by
  have hbl' : (b : ℤ) * (l : ℤ) < (Q : ℤ) := by exact_mod_cast hbl
  have hbl'' : (b : ℤ) * (l : ℤ) + 1 ≤ (Q : ℤ) := Int.add_one_le_of_lt hbl'
  have hb1 : 1 ≤ b := by omega
  have hb' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
  have hl' : (0 : ℤ) ≤ (l : ℤ) := by positivity
  constructor <;> nlinarith

/-- The block `S₂ = l + e Q` of (D14). -/
theorem S₂_lt {z Q l e : ℕ} (hl : l < Q) (he : e < 2 * z * Q) :
    l + e * Q < 2 * z * Q ^ 2 := by
  have he1 : e + 1 ≤ 2 * z * Q := by omega
  have h1 : (e + 1) * Q ≤ (2 * z * Q) * Q := Nat.mul_le_mul he1 le_rfl
  nlinarith

/-- The mask `(B - 2z) λ` of (D14) is less than `Q`. -/
theorem mask_lt {z B lam Q : ℕ} (hz : 1 ≤ z) (hQ : Q = 1 + lam * (B - 1)) :
    (B - 2 * z) * lam < Q := by
  have h1 : B - 2 * z ≤ B - 1 := by omega
  have h2 : (B - 2 * z) * lam ≤ (B - 1) * lam := Nat.mul_le_mul h1 le_rfl
  have h3 : (B - 1) * lam = lam * (B - 1) := mul_comm _ _
  rw [hQ]
  omega

/-- The block `T₂ = (B - 2z) λ (1 + Q)` of (D14). -/
theorem T₂_lt {z B lam Q : ℕ} (hz : 2 ≤ z)
    (hQ : Q = 1 + lam * (B - 1)) :
    (B - 2 * z) * lam * (1 + Q) < 2 * z * Q ^ 2 := by
  have hm := mask_lt (by omega : 1 ≤ z) hQ
  have hm1 : (B - 2 * z) * lam + 1 ≤ Q := by omega
  have h1 : ((B - 2 * z) * lam + 1) * (1 + Q) ≤ Q * (1 + Q) := Nat.mul_le_mul hm1 le_rfl
  have h2 : 1 * Q ^ 2 ≤ z * Q ^ 2 := Nat.mul_le_mul (by omega) le_rfl
  nlinarith

/-- **The block `S₃ = -2 c ^ 4 D₀ + B λ (1 + Q)` of (D15)** (Jones (1982), p. 569): although
`D₀ = z (λ + Q) - e` may be negative, `0 ≤ S₃ < 8 Q ^ 2`. -/
theorem S₃_bounds {z B lam c e Q : ℕ} (hz : 2 ≤ z) (hB : 4 * z ≤ B) (hlam : 0 < lam)
    (hQ : Q = 1 + lam * (B - 1)) (he : e < 2 * z * Q) (hBc : B * c ^ 4 < Q) :
    0 ≤ -2 * (c : ℤ) ^ 4 * (z * ((lam : ℤ) + Q) - e) + B * lam * (1 + Q) ∧
      -2 * (c : ℤ) ^ 4 * (z * ((lam : ℤ) + Q) - e) + B * lam * (1 + Q) < 8 * Q ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := Q_facts (show 2 ≤ B by omega) hlam hQ
  have hQ8 : 8 ≤ Q := by omega
  have hQ8i : (8 : ℤ) ≤ Q := by exact_mod_cast hQ8
  have hlamQ : (lam : ℤ) < Q := by exact_mod_cast h1
  have hBQ : (Q : ℤ) ≤ B * lam := by exact_mod_cast h3
  have hBQ2 : (B : ℤ) * lam < 2 * Q := by exact_mod_cast h4
  have hBz : (4 * z : ℤ) ≤ B := by exact_mod_cast hB
  have hBc' : (B : ℤ) * (c : ℤ) ^ 4 < Q := by exact_mod_cast hBc
  have heQ : (e : ℤ) < 2 * z * Q := by exact_mod_cast he
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hzI : (0 : ℤ) < z := by exact_mod_cast (show 0 < z by omega)
  have hQpos : (0 : ℤ) < Q := by linarith
  have hC0 : (0 : ℤ) ≤ (c : ℤ) ^ 4 := by positivity
  have hC4 : 4 * (z : ℤ) * (c : ℤ) ^ 4 < Q :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hBz hC0) hBc'
  have hzlam : (0 : ℤ) ≤ z * ((lam : ℤ) + Q) := by positivity
  have hD1 : (z : ℤ) * ((lam : ℤ) + Q) - e < 2 * z * Q := by
    have : (z : ℤ) * ((lam : ℤ) + Q) < z * (2 * Q) :=
      mul_lt_mul_of_pos_left (by linarith) hzI
    linarith
  have hD2 : -(2 * z * Q : ℤ) < (z : ℤ) * ((lam : ℤ) + Q) - e := by linarith
  generalize hD : (z : ℤ) * ((lam : ℤ) + Q) - e = D at hD1 hD2 ⊢
  have hQQ : (Q : ℤ) ≤ Q * Q := by nlinarith
  have hA4 : 4 * (z : ℤ) * (c : ℤ) ^ 4 * Q < Q * Q := mul_lt_mul_of_pos_right hC4 hQpos
  constructor
  · have hA1 : 2 * (c : ℤ) ^ 4 * D ≤ 2 * (c : ℤ) ^ 4 * (2 * z * Q) :=
      mul_le_mul_of_nonneg_left hD1.le (by positivity)
    have hA3 : (Q : ℤ) * (1 + Q) ≤ B * lam * (1 + Q) :=
      mul_le_mul_of_nonneg_right hBQ (by positivity)
    linarith
  · have hA1 : 2 * (c : ℤ) ^ 4 * (-(2 * z * Q)) ≤ 2 * (c : ℤ) ^ 4 * D :=
      mul_le_mul_of_nonneg_left hD2.le (by positivity)
    have hA3 : (B : ℤ) * lam * (1 + Q) < 2 * Q * (1 + Q) :=
      mul_lt_mul_of_pos_right hBQ2 (by positivity)
    nlinarith [mul_self_nonneg (Q : ℤ)]

/-- The block `T₃ = (B - 2) Q` of (D15). -/
theorem T₃_lt {B Q : ℕ} (hB : 2 ≤ B) (hBQ : B ≤ Q) : (B - 2) * Q < 8 * Q ^ 2 := by
  have h1 : B - 2 ≤ Q := by omega
  have h2 : (B - 2) * Q ≤ Q * Q := Nat.mul_le_mul h1 le_rfl
  have h3 : 0 < Q := by omega
  nlinarith

/-- The concatenation (D16) of three blocks stays below `N₁ N₂ N₃`. -/
theorem add_mul_add_mul_lt {s₁ s₂ s₃ N₁ N₂ N₃ : ℕ} (h₁ : s₁ < N₁) (h₂ : s₂ < N₂) (h₃ : s₃ < N₃) :
    s₁ + s₂ * N₁ + s₃ * N₁ * N₂ < N₁ * N₂ * N₃ := by
  have hA : s₁ + s₂ * N₁ < N₁ * N₂ := by
    have h4 : N₁ * (s₂ + 1) ≤ N₁ * N₂ := Nat.mul_le_mul le_rfl (by omega)
    nlinarith
  have hB : N₁ * N₂ * (s₃ + 1) ≤ N₁ * N₂ * N₃ := Nat.mul_le_mul le_rfl (by omega)
  nlinarith

/-- From (D2): the base `B = 2 b ^ 4 (2z) ^ (B₁ + 1)` is large. -/
theorem le_of_D2 {z b K B : ℕ} (hz : 2 ≤ z) (hb : 0 < b) (hK : 1 ≤ K)
    (hB : B = 2 * b ^ 4 * (2 * z) ^ (K + 1)) :
    (2 * z) ^ (K + 1) + 2 * z ≤ B ∧ 4 * z ≤ B ∧ b ≤ B := by
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * z) ^ (K + 1) := ⟨_, rfl⟩
  rw [← hX]
  rw [← hX] at hB
  have hX2 : (2 * z) ^ 2 ≤ X := by
    rw [hX]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hX1 : 2 * z ≤ X := by nlinarith
  have hb4 : 1 ≤ b ^ 4 := Nat.one_le_pow _ _ hb
  have hbb : b ≤ b ^ 4 := Nat.le_self_pow (by norm_num) b
  have h1 : 1 * X ≤ b ^ 4 * X := Nat.mul_le_mul hb4 le_rfl
  have h2 : b ^ 4 * 1 ≤ b ^ 4 * X := Nat.mul_le_mul le_rfl (by omega)
  rw [mul_one] at h2
  have hB2 : 2 * X ≤ B := by rw [hB]; nlinarith
  have hB3 : b ^ 4 ≤ B := by rw [hB]; nlinarith
  exact ⟨by omega, by omega, le_trans hbb hB3⟩

/-! ### (D8) can be satisfied (necessity) -/

namespace Setup

variable {d : Setup}

/-- `e = ∑* (z + P_α) B ^ (B₁ - e(α)) < (t + 1) B ^ B₁` when every digit `z + P_α` is at most
`t ≤ B - 1`: the digits sit at distinct places `≤ B₁`. -/
theorem eSum_lt_of_digit_le {B t : ℕ} (hB1 : 1 ≤ B) (htB : t ≤ B - 1)
    (hdig : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)), d.digit α ≤ t) :
    d.eSum B < (t + 1) * B ^ d.B₁ := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range d.B₁, B ^ j := ⟨_, rfl⟩
  have hgeom : 1 + S * (B - 1) = B ^ d.B₁ := by
    rw [hS]; exact one_add_geom_mul_sub_one hB1 d.B₁
  have h1 : d.eSum B ≤ t * ∑ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      B ^ (d.B₁ - d.expo α) := by
    unfold Setup.eSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α hα
    exact Nat.mul_le_mul (hdig α hα) le_rfl
  have h2 : ∑ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)), B ^ (d.B₁ - d.expo α) =
      ∑ j ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)).image
        (fun α => d.B₁ - d.expo α), B ^ j := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact d.injOn_B₁_sub_expo hx hy hxy
  have h3 : ∑ j ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)).image
      (fun α => d.B₁ - d.expo α), B ^ j ≤ ∑ j ∈ range (d.B₁ + 1), B ^ j := by
    apply Finset.sum_le_sum_of_subset
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨α, _, rfl⟩ := hj
    simp only [Finset.mem_range]
    omega
  have h4 : ∑ j ∈ range (d.B₁ + 1), B ^ j = S + B ^ d.B₁ := by
    rw [Finset.sum_range_succ, hS]
  have hsum : d.eSum B ≤ t * (S + B ^ d.B₁) := by
    calc d.eSum B ≤ t * ∑ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
          B ^ (d.B₁ - d.expo α) := h1
      _ = t * ∑ j ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)).image
          (fun α => d.B₁ - d.expo α), B ^ j := by rw [h2]
      _ ≤ t * ∑ j ∈ range (d.B₁ + 1), B ^ j := Nat.mul_le_mul le_rfl h3
      _ = t * (S + B ^ d.B₁) := by rw [h4]
  have htS : t * S < B ^ d.B₁ := by
    have hmul : t * S ≤ (B - 1) * S := Nat.mul_le_mul htB le_rfl
    have hcomm : (B - 1) * S = S * (B - 1) := Nat.mul_comm _ _
    linarith
  nlinarith

/-- `e = ∑* (z + P_α) B ^ (B₁ - e(α)) < (2z - 1) B ^ B₁`: the digits are at most `2z - 2` at
distinct places `≤ B₁`. -/
theorem eSum_lt {B : ℕ} (hB : 4 * d.z ≤ B) :
    d.eSum B < (2 * d.z - 1) * B ^ d.B₁ := by
  have hz := d.two_le_z
  have h := eSum_lt_of_digit_le (d := d) (B := B) (t := 2 * d.z - 2) (by omega) (by omega)
    fun α hα => by have := d.digit_add_two_le hα; omega
  rwa [show 2 * d.z - 2 + 1 = 2 * d.z - 1 by omega] at h

private theorem lSum_le {B : ℕ} (hB : 1 ≤ B) : d.lSum B ≤ d.ν * B ^ 5 ^ d.ν := by
  unfold Setup.lSum
  calc ∑ k : Fin d.ν, B ^ 5 ^ ((k : ℕ) + 1) ≤ ∑ _k : Fin d.ν, B ^ 5 ^ d.ν := by
        apply Finset.sum_le_sum
        intro k _
        apply Nat.pow_le_pow_right (by omega)
        apply Nat.pow_le_pow_right (by norm_num)
        have := k.isLt
        omega
    _ = d.ν * B ^ 5 ^ d.ν := by simp

private theorem one_add_mul_add_gSum_le {B b x : ℕ} (hB : 1 ≤ B) (f : Fin d.ν → ℕ) (hx : x < b)
    (hf : ∀ k, f k < b) : 1 + x * B + d.gSum B f ≤ (d.ν + 1) * b * B ^ 5 ^ d.ν := by
  have hpow : B ≤ B ^ 5 ^ d.ν := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 5 ^ d.ν := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by norm_num))
  have hX : 1 + x * B ≤ b * B ^ 5 ^ d.ν := by
    have h1 : (x + 1) * B ≤ b * B := Nat.mul_le_mul (by omega) le_rfl
    have h2 : b * B ≤ b * B ^ 5 ^ d.ν := Nat.mul_le_mul le_rfl hpow
    nlinarith
  have hg : d.gSum B f ≤ d.ν * (b * B ^ 5 ^ d.ν) := by
    unfold Setup.gSum
    calc ∑ k : Fin d.ν, f k * B ^ 5 ^ ((k : ℕ) + 1) ≤ ∑ _k : Fin d.ν, b * B ^ 5 ^ d.ν := by
          apply Finset.sum_le_sum
          intro k _
          apply Nat.mul_le_mul (le_of_lt (hf k))
          apply Nat.pow_le_pow_right (by omega)
          apply Nat.pow_le_pow_right (by norm_num)
          have := k.isLt
          omega
      _ = d.ν * (b * B ^ 5 ^ d.ν) := by simp
  nlinarith

/-- Arithmetic of (D8): if `c ≤ (n + 1) b Y`, `l ≤ n Y` and `4 z (n + 1) ^ 4 b ^ 4 < 2 B`,
`2 B ^ 2 ≤ Y`, then `2 z b l + 2 z B c ^ 4 < Y ^ 5`. -/
private theorem D8_arith {z b B l c n Y : ℕ} (hB : 2 ≤ B) (hY : 2 * B ^ 2 ≤ Y)
    (hl : l ≤ n * Y) (hc : c ≤ (n + 1) * b * Y)
    (hW : 4 * z * ((n + 1) ^ 4 * b ^ 4) < 2 * B) :
    2 * z * b * l + 2 * z * B * c ^ 4 < Y ^ 5 := by
  have hBpos : 0 < B := by omega
  have hB2pos : 0 < 2 * B ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hBpos 2)
  have hYpos : 0 < Y := lt_of_lt_of_le hB2pos hY
  have hT : 0 < B * Y ^ 4 := Nat.mul_pos hBpos (pow_pos hYpos 4)
  have hbn : b * n ≤ (n + 1) ^ 4 * b ^ 4 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (le_trans (Nat.le_succ n) (Nat.le_self_pow (by norm_num) (n + 1)))
      (Nat.le_self_pow (by norm_num) b)
  have hc4 : c ^ 4 ≤ (n + 1) ^ 4 * b ^ 4 * Y ^ 4 := by
    calc c ^ 4 ≤ ((n + 1) * b * Y) ^ 4 := Nat.pow_le_pow_left hc 4
      _ = (n + 1) ^ 4 * b ^ 4 * Y ^ 4 := by ring
  have hYT : Y ≤ B * Y ^ 4 :=
    le_trans (Nat.le_self_pow (by norm_num) Y) (Nat.le_mul_of_pos_left _ hBpos)
  have hR1 : b * l ≤ (n + 1) ^ 4 * b ^ 4 * (B * Y ^ 4) := by
    calc b * l ≤ b * (n * Y) := Nat.mul_le_mul le_rfl hl
      _ = (b * n) * Y := by ring
      _ ≤ ((n + 1) ^ 4 * b ^ 4) * Y := Nat.mul_le_mul hbn le_rfl
      _ ≤ ((n + 1) ^ 4 * b ^ 4) * (B * Y ^ 4) := Nat.mul_le_mul le_rfl hYT
  have h2 : B * c ^ 4 ≤ (n + 1) ^ 4 * b ^ 4 * (B * Y ^ 4) := by
    calc B * c ^ 4 ≤ B * ((n + 1) ^ 4 * b ^ 4 * Y ^ 4) := Nat.mul_le_mul le_rfl hc4
      _ = (n + 1) ^ 4 * b ^ 4 * (B * Y ^ 4) := by ring
  have hR : 2 * z * b * l + 2 * z * B * c ^ 4 ≤
      4 * z * ((n + 1) ^ 4 * b ^ 4) * (B * Y ^ 4) := by
    calc 2 * z * b * l + 2 * z * B * c ^ 4
        = 2 * z * (b * l) + 2 * z * (B * c ^ 4) := by ring
      _ ≤ 2 * z * ((n + 1) ^ 4 * b ^ 4 * (B * Y ^ 4)) +
          2 * z * ((n + 1) ^ 4 * b ^ 4 * (B * Y ^ 4)) :=
          Nat.add_le_add (Nat.mul_le_mul le_rfl hR1) (Nat.mul_le_mul le_rfl h2)
      _ = 4 * z * ((n + 1) ^ 4 * b ^ 4) * (B * Y ^ 4) := by ring
  have hlt : 4 * z * ((n + 1) ^ 4 * b ^ 4) * (B * Y ^ 4) < 2 * B * (B * Y ^ 4) :=
    mul_lt_mul_of_pos_right hW hT
  have hsq : 2 * B * (B * Y ^ 4) ≤ Y * Y ^ 4 := by
    calc 2 * B * (B * Y ^ 4) = (2 * B ^ 2) * Y ^ 4 := by ring
      _ ≤ Y * Y ^ 4 := Nat.mul_le_mul hY le_rfl
  calc 2 * z * b * l + 2 * z * B * c ^ 4 ≤ _ := hR
    _ < 2 * B * (B * Y ^ 4) := hlt
    _ ≤ Y * Y ^ 4 := hsq
    _ = Y ^ 5 := by ring

/-- The code terms of (D8) for the intended values (Jones (1982), p. 569): with
`B = 2 b ^ 4 (2z) ^ (B₁ + 1)`, `l = lSum B` and the code `c` of `x < b`, `f_i < b`,
`2zbl + 2zBc ^ 4 < B ^ B₁`. -/
theorem code_terms_lt {B b x : ℕ} (hb : 0 < b)
    (hB : B = 2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1)) (f : Fin d.ν → ℕ) (hx : x < b)
    (hf : ∀ k, f k < b) :
    2 * d.z * b * d.lSum B + 2 * d.z * B * (1 + x * B + d.gSum B f) ^ 4 < B ^ d.B₁ := by
  have hz := d.two_le_z
  have hB₁ := d.twentyfive_le_B₁
  obtain ⟨-, hB4, -⟩ := le_of_D2 hz hb (show 1 ≤ d.B₁ by omega) hB
  have hB2 : 2 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hN : 5 ≤ 5 ^ d.ν := by
    simpa using Nat.pow_le_pow_right (show 0 < 5 by norm_num) d.one_le_ν
  obtain ⟨Y, hY⟩ : ∃ Y, Y = B ^ 5 ^ d.ν := ⟨_, rfl⟩
  have hPY : B ^ d.B₁ = Y ^ 5 := by
    rw [hY, d.B₁_eq, pow_mul']
  have hY2 : 2 * B ^ 2 ≤ Y := by
    have h3 : B ^ 3 ≤ Y := by
      rw [hY]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : B ^ 3 = B ^ 2 * B := by ring
    nlinarith [Nat.mul_le_mul (le_refl (B ^ 2)) hB2]
  have hW : 4 * d.z * ((d.ν + 1) ^ 4 * b ^ 4) < 2 * B := by
    have h0 := d.pow_four_mul_z_lt
    have h5 : 4 * d.z * ((d.ν + 1) ^ 4 * b ^ 4) = 4 * b ^ 4 * ((d.ν + 1) ^ 4 * d.z) := by ring
    have h6 : 4 * b ^ 4 * ((d.ν + 1) ^ 4 * d.z) < 4 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1) :=
      mul_lt_mul_of_pos_left h0 (Nat.mul_pos (by norm_num) (pow_pos hb 4))
    rw [h5, hB]
    calc 4 * b ^ 4 * ((d.ν + 1) ^ 4 * d.z) < 4 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := h6
      _ = 2 * (2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1)) := by ring
  have hl : d.lSum B ≤ d.ν * Y := by
    rw [hY]; exact lSum_le (d := d) hB1
  have hc := one_add_mul_add_gSum_le (d := d) hB1 f hx hf
  rw [← hY] at hc
  rw [hPY]
  exact D8_arith (z := d.z) (n := d.ν) hB2 hY2 hl hc hW

/-- **(D8) holds for the intended values** (Jones (1982), p. 569, "(D8) can be satisfied"): with
`B = 2 b ^ 4 (2z) ^ (B₁ + 1)`, `l = lSum B`, `e = eSum B` and the code `c` of `x < b`,
`f_i < b`, `e + 2zbl + 2zBc ^ 4 < 2z B ^ B₁`. -/
theorem D8_of_code {B b x : ℕ} (hb : 0 < b)
    (hB : B = 2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1)) (f : Fin d.ν → ℕ) (hx : x < b)
    (hf : ∀ k, f k < b) :
    d.eSum B + 2 * d.z * b * d.lSum B + 2 * d.z * B * (1 + x * B + d.gSum B f) ^ 4 <
      2 * d.z * B ^ d.B₁ := by
  have hz := d.two_le_z
  obtain ⟨-, hB4, -⟩ := le_of_D2 hz hb (show 1 ≤ d.B₁ by have := d.twentyfive_le_B₁; omega) hB
  have hE := eSum_lt (d := d) hB4
  have hC := code_terms_lt hb hB f hx hf
  have h2z : (2 * d.z - 1) * B ^ d.B₁ + B ^ d.B₁ = 2 * d.z * B ^ d.B₁ := by
    rw [← add_one_mul, show 2 * d.z - 1 + 1 = 2 * d.z by omega]
  omega

end Setup

end Mrdp.Jones.UniversalPair
