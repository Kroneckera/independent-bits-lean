/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.Code
public import Mrdp.Jones.Pell.EqPow
public import Mrdp.Jones.Pell.StepDown

/-!
# Jones's universal pair: the system (D1)–(D37) of §5

For a `Mrdp.Jones.UniversalPair.Setup` (a representation `P(x, z₁, …, z_ν)` of degree at most
`4`), this file proves Jones (1982), §5, p. 568–570: for every `x`, `P(x, z₁, …, z_ν) = 0` has a
solution in natural numbers if and only if Jones's system (D1)–(D37) (`Setup.Holds`) has one
(`Setup.exists_eval_eq_zero_iff_exists_holds`).

The code part (D1)–(D18) is `Mrdp.Jones.UniversalPair.Setup.exists_eval_eq_zero_iff`. The three
conditions it leaves, `N ^ 2 ∣ C(2R, R)`, `b` a power of `2` and `Q = B ^ B₁`, are expressed by
(D3)–(D5) and (D19)–(D32) through Lemmas 2.25 and 2.26 in the form
`Mrdp.Jones.sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff` (with `q = 4`), and the condition
`C = ψ_A(2R + 1)` that this form uses is expressed by (D31)–(D37) through
`Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq`. The size conditions of the two lemmas follow
from the code part.
-/

@[expose] public section

open Finset

namespace Mrdp.Jones.UniversalPair

namespace Setup

variable {d : Setup} {x : ℕ} {v : Sol}

/-- (D2) makes `B` exceed `3 B₁`. -/
theorem Sizes.three_mul_B₁_le (h : d.Sizes x v) : 3 * d.B₁ ≤ v.B := by
  have hz := d.two_le_z
  have hb : 1 ≤ v.b x := by have := h.1; unfold Sol.b; omega
  have h1 : d.B₁ < 2 ^ d.B₁ := Nat.lt_two_pow_self
  have h2 : 2 ^ d.B₁ ≤ 4 ^ d.B₁ := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 4 ^ (d.B₁ + 1) ≤ (2 * d.z) ^ (d.B₁ + 1) := Nat.pow_le_pow_left (by omega) _
  have h4 : (2 * d.z) ^ (d.B₁ + 1) ≤ v.B := by
    rw [h.2.2.1]
    have : 1 ≤ 2 * v.b x ^ 4 := by have := Nat.one_le_pow 4 _ hb; omega
    calc (2 * d.z) ^ (d.B₁ + 1) = 1 * (2 * d.z) ^ (d.B₁ + 1) := (one_mul _).symm
      _ ≤ 2 * v.b x ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := Nat.mul_le_mul_right _ this
  rw [pow_succ] at h3
  omega

/-- The size conditions of Lemmas 2.25–2.26 follow from the code part (D1)–(D18). -/
theorem CodePart.pell_bounds (h : d.CodePart x v) :
    8 ≤ v.R ∧ 8 ≤ v.N ∧ v.b x ≤ v.R ∧ v.b x ≤ v.N ∧ 0 < v.b x ∧ 3 < 3 * d.B₁ ∧
      3 * d.B₁ ≤ v.B ∧ v.B ≤ v.Q ∧ v.Q ≤ v.N ∧ v.N ≤ v.R := by
  have hs := h.sizes
  have hz := d.two_le_z
  have hQ1 : 1 ≤ v.Q := by unfold Sol.Q; omega
  have hN₂ : 1 ≤ d.N₂ v := by
    unfold Setup.N₂
    exact Nat.mul_pos (Nat.mul_pos two_pos (by omega)) (pow_pos hQ1 2)
  have hN₃ : 8 ≤ v.N₃ := by
    unfold Sol.N₃
    exact Nat.le_mul_of_pos_right _ (pow_pos hQ1 2)
  have hQN : v.Q ≤ v.N := by
    rw [h.N_eq]
    calc v.Q = v.Q * 1 * 1 := by ring
      _ ≤ v.Q * d.N₂ v * v.N₃ := by gcongr; omega
  have h8N : 8 ≤ v.N := by
    rw [h.N_eq]
    calc 8 = 1 * 1 * 8 := by ring
      _ ≤ v.Q * d.N₂ v * v.N₃ := by gcongr
  have hNR : v.N ≤ v.R := by
    have : v.N + 1 ≤ v.N ^ 2 := by nlinarith
    rw [h.R_eq]
    calc v.N ≤ v.N ^ 2 - 1 := by omega
      _ ≤ (v.T + 1) * (v.N ^ 2 - 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  have hb : 0 < v.b x := by have := h.1; unfold Sol.b; omega
  have hbB := hs.le_B.2.2
  have hBQ := hs.Q_facts.2.1
  have h25 := d.twentyfive_le_B₁
  exact ⟨by omega, h8N, by omega, by omega, hb, by omega, hs.three_mul_B₁_le, hBQ, hQN, hNR⟩

/-- **Sufficiency of the Pell part** (Jones (1982), p. 570): (D3)–(D5) and (D19)–(D37) give
`N ^ 2 ∣ C(2R, R)`, `b = 2 ^ r` and `Q = B ^ B₁`. -/
theorem PellPart.sq_dvd (h : d.CodePart x v) (hp : d.PellPart x v) :
    v.N ^ 2 ∣ v.R.centralBinom ∧ (∃ r, v.b x = 2 ^ r) ∧ v.Q = v.B ^ d.B₁ := by
  obtain ⟨h8R, h8N, hbR, hbN, hb0, h3, h3B, hBQ, hQN, hNR⟩ := h.pell_bounds
  obtain ⟨hh, hs, hw, hφ, hΔ, hα, hγ, hi, hj, ho, hD3, hD4, hD5, hD19, hD20, hD21, hD22, hD23,
    hD26, hD27, hD30, hD31, hD32, hD33, hD34, hD35, hD36, hD37⟩ := hp
  have hA : 1 < v.A := by
    have hY : 1 ≤ v.Y := by
      rw [hD27]
      exact Nat.mul_pos (pow_pos (by omega) 2) hs
    have hM : 8 ≤ v.M := by
      rw [hD23]
      calc 8 ≤ v.R * 1 := by omega
        _ ≤ v.R * v.Y := Nat.mul_le_mul_left _ hY
    change 1 < v.M * (v.U + 1)
    calc 1 < v.M * 1 := by omega
      _ ≤ v.M * (v.U + 1) := Nat.mul_le_mul_left _ (by omega)
  have hB14 : Pell.yn hA (2 * v.R + 1) = v.C :=
    (yn_eq_iff_exists_pell_squares_of_sq_eq hA (by omega) (by unfold Sol.C; omega)
      (Or.inr (odd_two_mul_add_one _)) hD32).2
      ⟨v.i, v.j, v.o, v.E, v.F, v.G, v.H, v.I, hi, hj, ho, hD31, hD33, hD34, hD35, hD36, hD37⟩
  exact (sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff (q := 4) h8R h8N hbR hbN hb0 h3 h3B hBQ
    hQN hNR le_rfl (by norm_num)).2
    ⟨v.A, 2 * v.R + 1, v.C, v.C₁, v.D, v.D₁, v.K, v.M, v.P, v.U, 2, v.W x, v.Y, v.h, v.s, v.w,
      v.φ, v.Δ, v.α, v.γ, hh, hs, hw, hφ, hΔ, hα, hγ, hD19, hD20, by exact_mod_cast hD21, hD22,
      hD23, rfl, rfl, rfl, hD26, hD27, rfl, rfl, by exact_mod_cast hD30, hD32, ⟨hA, hB14⟩, hD3,
      hD4, hD5⟩

/-- **Necessity of the Pell part** (Jones (1982), p. 570): a solution of the code part with
`N ^ 2 ∣ C(2R, R)`, `b = 2 ^ r` and `Q = B ^ B₁` extends to a solution of the whole system. -/
theorem CodePart.exists_holds (h : d.CodePart x v)
    (hN : v.N ^ 2 ∣ v.R.centralBinom) (hb : ∃ r, v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) :
    ∃ v' : Sol, d.Holds x v' := by
  obtain ⟨h8R, h8N, hbR, hbN, hb0, h3, h3B, hBQ, hQN, hNR⟩ := h.pell_bounds
  obtain ⟨A, B', C, C₁, D, D₁, K, M, P, U, V, W, Y, h', s, w, φ, Δ, α, γ, H⟩ :=
    (sq_dvd_centralBinom_and_eq_two_pow_and_eq_pow_iff (q := 4) h8R h8N hbR hbN hb0 h3 h3B
      hBQ hQN hNR le_rfl (by norm_num)).1 ⟨hN, hb, hQ⟩
  obtain ⟨hh, hs, hw, hφ, hΔ, hα, hγ, hD19, hD20, hD21, hD22, hD23, hD24, hB7, hD25, hD26, hD27,
    hD28, hD29, hD30, hD32, ⟨hA, hB14⟩, hD3, hD4, hD5⟩ := H
  subst hD24 hB7 hD25 hD28 hD29
  obtain ⟨i, j, o, E, F, G, H, I, hi, hj, ho, hD31, hD33, hD34, hD35, hD36, hD37⟩ :=
    (yn_eq_iff_exists_pell_squares_of_sq_eq (D := D) hA (by omega) (by omega)
      (Or.inr (odd_two_mul_add_one _)) hD32).1 hB14
  refine ⟨Sol.mk v.B C₁ D D₁ E F G H I K M v.N P v.R v.S v.T U Y v.c v.e v.g h' i j v.l v.m o s v.t
    w α Δ γ v.lam φ v.ε, h, hh, hs, hw, hφ, hΔ, hα, hγ, hi, hj, ho, hD3, hD4, hD5, hD19,
    hD20, by exact_mod_cast hD21, hD22, hD23, hD26, hD27, by exact_mod_cast hD30, hD31, hD32,
    hD33, hD34, hD35, hD36, hD37⟩

/-- **Jones's system of §5** (Jones (1982), p. 568–570): `P(x, z₁, …, z_ν) = 0` has a solution in
natural numbers if and only if the system (D1)–(D37) has one. -/
theorem exists_eval_eq_zero_iff_exists_holds (x : ℕ) :
    (∃ f : Fin d.ν → ℕ, MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0) ↔
      ∃ v : Sol, d.Holds x v := by
  rw [d.exists_eval_eq_zero_iff x]
  constructor
  · rintro ⟨v, h, hb, hQ, hN⟩
    exact h.exists_holds hN hb hQ
  · rintro ⟨v, h, hp⟩
    obtain ⟨hN, hb, hQ⟩ := hp.sq_dvd h
    exact ⟨v, h, hb, hQ, hN⟩

end Setup

end Mrdp.Jones.UniversalPair
