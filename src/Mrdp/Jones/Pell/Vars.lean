/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.Pell.CentralBinom
public import Mrdp.Jones.Pell.StepDown
public import Mathlib.RingTheory.Coprime.Basic

/-!
# The Pell part of Jones's equations with few unknowns

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §3
(pp. 562–563), expresses "`N² ∣ C(2R, R)` and `b` is a power of `2`" by Lemmas 2.25 and 2.27,
eliminates every quantity that these lemmas introduce by substitution, and is left with the unknowns
`h, i, j, s, w, φ` and with two squares, one divisibility and one inequality:
* (B2) `(P² − 1) K² + 1 = □`,
* (A1) `D F I = □`,
* (M18) `J F ∣ ((V² − 1) W C − V (W² − 1)) F + J (H − C)`,
* (B3) `4 (C − K Y)² < K²`.

This file defines the eliminated quantities `U, Y, M, P, A, B′, W, C, K, J, D, E, F, G, H, I` as
functions of `R, N, b` and the unknowns (`Mrdp.Jones.PellVars`) and proves that the four conditions
have a solution if and only if `N² ∣ C(2R, R)` and `b` is a power of `2`. Both systems with few
unknowns use it: the nine unknowns of (3.14) (`Mrdp.Jones.NineUnknowns`) and the fourteen unknowns
of the pair `(14, 226572)` (`Mrdp.Jones.FourteenUnknowns`).

The quantities are defined by the same formulas over every commutative semiring with a subtraction.
Over a commutative ring they are compatible with ring homomorphisms (`Mrdp.Jones.PellVars.map_D` and
its neighbours), so the polynomials of the universal pairs are obtained by evaluating them on
variables. Over `ℕ`, where the subtraction is truncated, they are the natural numbers of which
Lemmas 2.25 and 2.27 speak; under the size conditions of these lemmas no subtraction is truncated
(`Mrdp.Jones.PellVars.Admissible.cast_D` and its neighbours).

## Main statements

* `Mrdp.Jones.PellVars.Admissible.sq_dvd`: the four conditions imply `N² ∣ C(2R, R)` and that `b` is
  a power of `2`;
* `Mrdp.Jones.PellVars.exists_admissible`: the converse, with (B3) sharpened to
  `16 (C − K Y)² < K²`;
* `Mrdp.Jones.PellVars.lt_and_lt_of_gap_pos`, `Mrdp.Jones.PellVars.gap_pos`: (B3) and one more
  strict inequality are stacked into the positivity of one number, which needs the sharper form.
-/

@[expose] public section

namespace Mrdp.Jones

/-- The arguments of the Pell part of Jones (1982), §3: `R`, `N`, `b` and the unknowns of
Lemmas 2.25 and 2.27. -/
@[ext]
structure PellVars (L : Type*) where
  /-- `R` of (M16). -/
  R : L
  /-- `N` of (M15). -/
  N : L
  /-- The number `b`, to be a power of `2`. -/
  b : L
  /-- The multiplier `h` of (B4). -/
  h : L
  /-- The unknown `i` of (A3). -/
  i : L
  /-- The unknown `j` of (A6). -/
  j : L
  /-- The unknown `s` of (B10). -/
  s : L
  /-- The unknown `w` of (B9), (B11). -/
  w : L
  /-- The summand `φ` of `C = B′ + W + φ` (B8′). -/
  φ : L

namespace PellVars

variable {L L' : Type*}

/-- Apply a function to every argument. -/
@[simps]
def map (f : L → L') (p : PellVars L) : PellVars L' :=
  ⟨f p.R, f p.N, f p.b, f p.h, f p.i, f p.j, f p.s, f p.w, f p.φ⟩

/-! ### The eliminated quantities -/

section Quantities

variable [CommSemiring L] [Sub L] (p : PellVars L)

/-- `U = N² w` (B9). -/
def U : L := p.N ^ 2 * p.w

/-- `Y = N² s` (B10). -/
def Y : L := p.N ^ 2 * p.s

/-- `M = R Y` (B5). -/
def M : L := p.R * p.Y

/-- `P = 2 M² U` (B1). -/
def P : L := 2 * p.M ^ 2 * p.U

/-- `A = M (U + 1)` (B6). -/
def A : L := p.M * (p.U + 1)

/-- `B′ = 2R + 1` (B7). -/
def B' : L := 2 * p.R + 1

/-- `W = b w` (B11). -/
def W : L := p.b * p.w

/-- `C = B′ + W + φ` (B8′). -/
def C : L := p.B' + p.W + p.φ

/-- `K = R + 1 + h (P − 1)` (B4). -/
def K : L := p.R + 1 + p.h * (p.P - 1)

/-- `J = 2AV − V² − 1` (M17), with `V = 2` (B12). -/
def J : L := 2 * p.A * 2 - 2 ^ 2 - 1

/-- `D = (A² − 1) C² + 1` (A2). -/
def D : L := (p.A ^ 2 - 1) * p.C ^ 2 + 1

/-- `E = i J D C²` (A3). -/
def E : L := p.i * p.J * p.D * p.C ^ 2

/-- `F = (A² − 1) E² + 1` (A4). -/
def F : L := (p.A ^ 2 - 1) * p.E ^ 2 + 1

/-- `G = A + F (C D + 1 − A)` (A5). -/
def G : L := p.A + p.F * (p.C * p.D + 1 - p.A)

/-- `H = B′ + j C` (A6), with `B′` in place of `B`. -/
def H : L := p.B' + p.j * p.C

/-- `I = (G² − 1) H² + 1` (A7). -/
def I : L := (p.G ^ 2 - 1) * p.H ^ 2 + 1

/-- The number `(P² − 1) K² + 1` of (B2), to be a square. -/
def sq₁ : L := (p.P ^ 2 - 1) * p.K ^ 2 + 1

/-- The number `D F I` of (A1), to be a square. -/
def sq₂ : L := p.D * p.F * p.I

/-- The divisor `J F` of (M18). -/
def divisor : L := p.J * p.F

/-- The dividend `((V² − 1) W C − V (W² − 1)) F + J (H − C)` of (M18), with `V = 2`. -/
def dividend : L :=
  ((2 ^ 2 - 1) * p.W * p.C - 2 * (p.W ^ 2 - 1)) * p.F + p.J * (p.H - p.C)

/-- **The stacked inequality** (B3′): for `Z > 0`, `X ≥ 0`, the inequalities `X < Z` and (B3)
`4 (C − K Y)² < K²` are combined into `X / Z + 4 (C / K − Y)² < 1`, that is, the positivity of
`Z K² − X K² − 4 Z (C − K Y)²`. In §3 the inequality `X < Z` is the bound (3.8) on the code, in the
system with fourteen unknowns it is (D8). -/
def gap (Z X : L) : L := Z * p.K ^ 2 - X * p.K ^ 2 - 4 * Z * (p.C - p.K * p.Y) ^ 2

end Quantities

section Map

variable [CommRing L] [CommRing L'] (f : L →+* L') (p : PellVars L)

@[simp] theorem map_U : f p.U = (p.map f).U := by simp [U]
@[simp] theorem map_Y : f p.Y = (p.map f).Y := by simp [Y]
@[simp] theorem map_M : f p.M = (p.map f).M := by simp [M]
@[simp] theorem map_P : f p.P = (p.map f).P := by simp [P, map_ofNat]
@[simp] theorem map_A : f p.A = (p.map f).A := by simp [A]
@[simp] theorem map_B' : f p.B' = (p.map f).B' := by simp [B', map_ofNat]
@[simp] theorem map_W : f p.W = (p.map f).W := by simp [W]
@[simp] theorem map_C : f p.C = (p.map f).C := by simp [C]
@[simp] theorem map_K : f p.K = (p.map f).K := by simp [K]
@[simp] theorem map_J : f p.J = (p.map f).J := by simp [J, map_ofNat]
@[simp] theorem map_D : f p.D = (p.map f).D := by simp [D]
@[simp] theorem map_E : f p.E = (p.map f).E := by simp [E]
@[simp] theorem map_F : f p.F = (p.map f).F := by simp [F]
@[simp] theorem map_G : f p.G = (p.map f).G := by simp [G]
@[simp] theorem map_H : f p.H = (p.map f).H := by simp [H]
@[simp] theorem map_I : f p.I = (p.map f).I := by simp [I]
@[simp] theorem map_sq₁ : f p.sq₁ = (p.map f).sq₁ := by simp [sq₁]
@[simp] theorem map_sq₂ : f p.sq₂ = (p.map f).sq₂ := by simp [sq₂]
@[simp] theorem map_divisor : f p.divisor = (p.map f).divisor := by simp [divisor]
@[simp] theorem map_dividend : f p.dividend = (p.map f).dividend := by
  simp [dividend, map_ofNat]
@[simp] theorem map_gap (Z X : L) : f (p.gap Z X) = (p.map f).gap (f Z) (f X) := by
  simp [gap, map_ofNat]

end Map

/-! ### One divisibility (M18) -/

section Divisibility

variable [CommRing L] (p : PellVars L)

/-- `F ≡ 1` modulo `J`, since `J ∣ E` by (A3) and `F = (A² − 1) E² + 1` by (A4). -/
theorem F_eq_one_add_J_mul :
    p.F = 1 + p.J * ((p.A ^ 2 - 1) * p.E * (p.i * p.D * p.C ^ 2)) := by
  simp only [F, E]
  ring

/-- Jones (p. 559, remark after Lemma 2.27): `J` and `F` are coprime. -/
theorem isCoprime_J_F : IsCoprime p.J p.F :=
  p.F_eq_one_add_J_mul ▸ isCoprime_one_right.add_mul_left_right _

/-- (M18): since `J` and `F` are coprime, `J F ∣ X F + J Y` if and only if `J ∣ X` (that is,
(B13)) and `F ∣ Y` (that is, `F ∣ H − C` of (A1)). -/
theorem divisor_dvd_dividend_iff :
    p.divisor ∣ p.dividend ↔
      p.J ∣ (2 ^ 2 - 1) * p.W * p.C - 2 * (p.W ^ 2 - 1) ∧ p.F ∣ p.H - p.C := by
  have hc := p.isCoprime_J_F
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · have h' := (dvd_mul_right p.J p.F).trans h
    rw [dividend, dvd_add_left (dvd_mul_right _ _)] at h'
    exact hc.dvd_of_dvd_mul_right h'
  · have h' := (dvd_mul_left p.F p.J).trans h
    rw [dividend, dvd_add_right (dvd_mul_left _ _)] at h'
    exact hc.symm.dvd_of_dvd_mul_left h'
  · exact dvd_add (mul_dvd_mul_right h₁ _) (mul_dvd_mul_left _ h₂)

end Divisibility

/-- The divisor `J F` of (M18) never vanishes over `ℤ`: `J = 4A − 5` is odd, and `F = 0` would
force `J = ±1`, that is `A = 1`, and then `F = 1`. -/
theorem divisor_ne_zero (p : PellVars ℤ) : p.divisor ≠ 0 := by
  have hJ : p.J = 4 * p.A - 5 := by
    simp only [J]
    ring
  refine mul_ne_zero (by omega) fun hF => ?_
  have hJ1 : p.J ∣ 1 := by
    have h := p.F_eq_one_add_J_mul
    rw [hF] at h
    exact ⟨-((p.A ^ 2 - 1) * p.E * (p.i * p.D * p.C ^ 2)), by linear_combination -h⟩
  have hA : p.A = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hJ1) with h | h <;> omega
  simp [F, hA] at hF

/-! ### The stacked inequality (B3′) -/

/-- The stacked inequality implies `X < Z` and (B3). -/
theorem lt_and_lt_of_gap_pos {p : PellVars ℤ} {Z X : ℤ} (hZ : 0 < Z) (hX : 0 ≤ X)
    (h : 0 < p.gap Z X) : X < Z ∧ 4 * (p.C - p.K * p.Y) ^ 2 < p.K ^ 2 := by
  rw [gap] at h
  generalize p.C - p.K * p.Y = V at h ⊢
  have hV : 0 ≤ 4 * Z * V ^ 2 := by positivity
  constructor
  · by_contra! hc
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg p.K)]
  · by_contra! hc
    linarith [mul_le_mul_of_nonneg_left hc hZ.le, mul_nonneg hX (sq_nonneg p.K)]

/-- `4 X < 3 Z` and the sharper bound `16 (C − K Y)² < K²` imply the stacked inequality. -/
theorem gap_pos {p : PellVars ℤ} {Z X : ℤ} (hZ : 0 < Z) (hX : 4 * X < 3 * Z)
    (h : 16 * (p.C - p.K * p.Y) ^ 2 < p.K ^ 2) : 0 < p.gap Z X := by
  rw [gap]
  generalize p.C - p.K * p.Y = V at h ⊢
  have hK : 0 < p.K ^ 2 := by linarith [sq_nonneg V]
  linarith [mul_lt_mul_of_pos_left h hZ, mul_lt_mul_of_pos_right hX hK]

/-! ### The quantities over `ℕ` -/

/-- Natural arguments as integers. -/
abbrev cast (p : PellVars ℕ) : PellVars ℤ := p.map ((↑) : ℕ → ℤ)

/-- The size conditions `R, N ≥ 8` and `R, N ≥ b` of Lemma 2.25, and positive unknowns. -/
structure Admissible (p : PellVars ℕ) : Prop where
  /-- `R ≥ 8`. -/
  eight_le_R : 8 ≤ p.R
  /-- `N ≥ 8`. -/
  eight_le_N : 8 ≤ p.N
  /-- `b ≤ R`. -/
  b_le_R : p.b ≤ p.R
  /-- `b ≤ N`. -/
  b_le_N : p.b ≤ p.N
  /-- `h > 0`. -/
  h_pos : 0 < p.h
  /-- `i > 0`. -/
  i_pos : 0 < p.i
  /-- `j > 0`. -/
  j_pos : 0 < p.j
  /-- `s > 0`. -/
  s_pos : 0 < p.s
  /-- `w > 0`. -/
  w_pos : 0 < p.w
  /-- `φ > 0`. -/
  φ_pos : 0 < p.φ

section Nat

variable (p : PellVars ℕ)

/-! `cast_X` says that the quantity `X` of the natural arguments `p`, computed in `ℕ`, is the one
computed in `ℤ`. Without a subtraction this needs no hypothesis. -/

theorem cast_U : p.cast.U = p.U := by simp [U]
theorem cast_Y : p.cast.Y = p.Y := by simp [Y]
theorem cast_M : p.cast.M = p.M := by simp [M, cast_Y]
theorem cast_P : p.cast.P = p.P := by simp [P, cast_M, cast_U]
theorem cast_A : p.cast.A = p.A := by simp [A, cast_M, cast_U]
theorem cast_B' : p.cast.B' = p.B' := by simp [B']
theorem cast_W : p.cast.W = p.W := by simp [W]
theorem cast_C : p.cast.C = p.C := by simp [C, cast_B', cast_W]
theorem cast_H : p.cast.H = p.H := by simp [H, cast_B', cast_C]

namespace Admissible

variable {p} (hp : p.Admissible)
include hp

/-- `A = M (U + 1)` exceeds `U ≥ N` and `B′ + W`. -/
theorem lt_A : p.N ≤ p.U ∧ p.U < p.A ∧ p.B' + p.W < p.A := by
  have hN : 8 ≤ p.N := hp.eight_le_N
  have hY : 1 ≤ p.Y := Nat.mul_pos (pow_pos (by omega) 2) hp.s_pos
  have hM : p.R ≤ p.M := Nat.le_mul_of_pos_right _ hY
  have hR : 8 ≤ p.R := hp.eight_le_R
  have hW : 8 * p.W ≤ p.U := by
    calc 8 * (p.b * p.w) = 8 * p.b * p.w := (mul_assoc _ _ _).symm
      _ ≤ p.N * p.N * p.w := by gcongr; exact hp.b_le_N
      _ = p.U := by rw [U, sq]
  have hU : p.N ≤ p.U :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_right _ hp.w_pos)
  -- `A ≥ R (U + 1)` with `R ≥ 8` and `U ≥ 8`
  have hA : p.R * (p.U + 1) ≤ p.A := Nat.mul_le_mul_right _ hM
  have h1 : p.B' = 2 * p.R + 1 := rfl
  refine ⟨hU, ?_, ?_⟩ <;> nlinarith

/-- `A > 1`, a hypothesis of all lemmas on the Pell equation. -/
theorem one_lt_A : 1 < p.A := by
  have := hp.lt_A.2.2
  have : p.B' = 2 * p.R + 1 := rfl
  have := hp.eight_le_R
  omega

/-- `P ≥ 1`, so that no subtraction in `K` is truncated. -/
theorem one_le_P : 1 ≤ p.P := by
  have hN : 0 < p.N ^ 2 := pow_pos (by linarith [hp.eight_le_N]) 2
  have hM : 0 < p.M :=
    Nat.mul_pos (by linarith [hp.eight_le_R]) (Nat.mul_pos hN hp.s_pos)
  exact Nat.mul_pos (Nat.mul_pos two_pos (pow_pos hM 2)) (Nat.mul_pos hN hp.w_pos)

/-! With a subtraction, `cast_X` needs the size conditions. -/

theorem cast_K : p.cast.K = p.K := by
  simp [K, cast_P, Nat.cast_sub hp.one_le_P]

theorem cast_J : p.cast.J = p.J := by
  have := hp.one_lt_A
  simp only [J, cast_A]
  omega

theorem cast_D : p.cast.D = p.D := by
  simp [D, cast_A, cast_C, Nat.cast_sub (Nat.one_le_pow 2 _ (zero_lt_one.trans hp.one_lt_A))]

theorem cast_E : p.cast.E = p.E := by
  simp [E, hp.cast_J, hp.cast_D, cast_C]

theorem cast_F : p.cast.F = p.F := by
  simp [F, cast_A, hp.cast_E, Nat.cast_sub (Nat.one_le_pow 2 _ (zero_lt_one.trans hp.one_lt_A))]

/-- `C > 0`, since `φ > 0`. -/
theorem C_pos : 0 < p.C := by
  have := hp.φ_pos
  unfold C
  omega

/-- The subtraction in `G` is exact, since `A ≤ A² ≤ D ≤ C D`. -/
theorem A_le_C_mul_D : p.A ≤ p.C * p.D := by
  have hA : 1 ≤ p.A ^ 2 := Nat.one_le_pow 2 _ (zero_lt_one.trans hp.one_lt_A)
  calc p.A ≤ p.A ^ 2 - 1 + 1 := by rw [Nat.sub_add_cancel hA]; exact Nat.le_self_pow two_ne_zero _
    _ ≤ (p.A ^ 2 - 1) * p.C ^ 2 + 1 :=
      Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (pow_pos hp.C_pos 2))
    _ ≤ p.C * p.D := Nat.le_mul_of_pos_left _ hp.C_pos

theorem cast_G : p.cast.G = p.G := by
  have h : p.A ≤ p.C * p.D + 1 := hp.A_le_C_mul_D.trans (Nat.le_succ _)
  rw [G, G, cast_A, hp.cast_F, cast_C, hp.cast_D]
  push_cast [Nat.cast_sub h]
  rfl

theorem cast_I : p.cast.I = p.I := by
  have hG : 1 ≤ p.G ^ 2 := Nat.one_le_pow 2 _
    ((zero_lt_one.trans hp.one_lt_A).trans_le (Nat.le_add_right _ _))
  simp [I, hp.cast_G, cast_H, Nat.cast_sub hG]

/-! ### Lemmas 2.25 and 2.27 for the natural quantities -/

/-- Lemma 2.27, sufficiency: (A1) and `F ∣ H − C` imply (B14) `C = ψ_A(B′)`. -/
theorem yn_eq (hsq : IsSquare p.cast.sq₂) (hdvd : p.cast.F ∣ p.cast.H - p.cast.C) :
    Pell.yn hp.one_lt_A p.B' = p.C := by
  have hB' : p.B' = 2 * p.R + 1 := rfl
  have hR := hp.eight_le_R
  have hJ : 0 < p.J := by
    have := hp.lt_A.2.2
    unfold J
    omega
  refine (yn_eq_iff_exists_isSquare_and_dvd p.J hp.one_lt_A (by omega) (by unfold C; omega)
    (Or.inr ⟨p.R, rfl⟩) hJ).2 ⟨p.i, p.j, p.D, p.E, p.F, p.G, p.H, p.I, hp.i_pos, hp.j_pos, ?_, ?_,
      ?_, rfl, ?_, ?_, rfl, ?_⟩
  · rwa [← hp.cast_D, ← hp.cast_F, ← hp.cast_I]
  · rwa [← hp.cast_F, ← cast_H, ← cast_C]
  · rw [← hp.cast_D, D, cast_A, cast_C]
  · rw [← hp.cast_F, F, cast_A, hp.cast_E]
  · rw [← hp.cast_G, G, cast_A, hp.cast_F, cast_C, hp.cast_D]
  · rw [← hp.cast_I, I, hp.cast_G, cast_H]

/-- (B2), (B3) and (B14) imply that `A` exceeds `U ^ R`; this bound of Lemma 2.25 is needed for
Lemma 2.26. -/
theorem U_pow_lt_A (hsq : IsSquare p.cast.sq₁)
    (hB3 : 4 * (p.cast.C - p.cast.K * p.cast.Y) ^ 2 < p.cast.K ^ 2)
    (hC : Pell.yn hp.one_lt_A p.B' = p.C) : p.U ^ p.R < p.A := by
  rw [cast_C, hp.cast_K, cast_Y] at hB3
  rw [sq₁, cast_P, hp.cast_K] at hsq
  have hK : (p.K : ℤ) = p.R + 1 + p.h * ((p.P : ℤ) - 1) := by
    rw [← hp.cast_K, K, cast_P, map_R, map_h]
  exact (sq_dvd_centralBinom_of_pell_data hp.eight_le_R hp.eight_le_N hp.b_le_N hp.s_pos hp.w_pos
    rfl hsq hB3 hK rfl rfl rfl rfl hp.one_lt_A hC).2.2.1

/-- **Sufficiency** (Lemma 2.25 with `V = 2`): (B2), (B3), (B13) and (B14) imply `N² ∣ C(2R, R)` and
that `b` is a power of `2`. -/
theorem sq_dvd (hsq : IsSquare p.cast.sq₁)
    (hB3 : 4 * (p.cast.C - p.cast.K * p.cast.Y) ^ 2 < p.cast.K ^ 2)
    (hB13 : p.cast.J ∣ (2 ^ 2 - 1) * p.cast.W * p.cast.C - 2 * (p.cast.W ^ 2 - 1))
    (hC : Pell.yn hp.one_lt_A p.B' = p.C) :
    p.N ^ 2 ∣ p.R.centralBinom ∧ ∃ k, p.b = 2 ^ k := by
  rw [cast_C, hp.cast_K, cast_Y] at hB3
  rw [sq₁, cast_P, hp.cast_K] at hsq
  rw [J, cast_A, cast_W, cast_C] at hB13
  have hK : (p.K : ℤ) = p.R + 1 + p.h * ((p.P : ℤ) - 1) := by
    rw [← hp.cast_K, K, cast_P, map_R, map_h]
  exact (sq_dvd_centralBinom_and_eq_two_pow_iff (q := 4) hp.eight_le_R hp.eight_le_N hp.b_le_R
    hp.b_le_N le_rfl (by norm_num)).2
    ⟨p.A, p.B', p.C, p.K, p.M, p.P, p.U, 2, p.W, p.Y, p.h, p.s, p.w, p.φ, hp.h_pos, hp.s_pos,
      hp.w_pos, hp.φ_pos, rfl, hsq, hB3, hK, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB13,
      hp.one_lt_A, hC⟩

end Admissible

end Nat

/-- **Necessity** (Lemmas 2.25 and 2.27): if `R, N ≥ 8`, `b ≤ R, N`, `N² ∣ C(2R, R)` and `b` is a
power of `2`, then some positive `h, i, j, s, w, φ` satisfy (B14), (B2), (A1), (M18), and (B3) in
the sharper form `16 (C − K Y)² < K²`. -/
theorem exists_admissible {R N b : ℕ} (hR : 8 ≤ R) (hN : 8 ≤ N) (hbR : b ≤ R) (hbN : b ≤ N)
    (hdvd : N ^ 2 ∣ R.centralBinom) (hb : ∃ k, b = 2 ^ k) :
    ∃ p : PellVars ℕ, (p.R = R ∧ p.N = N ∧ p.b = b) ∧ ∃ hp : p.Admissible,
      Pell.yn hp.one_lt_A p.B' = p.C ∧ IsSquare p.cast.sq₁ ∧ IsSquare p.cast.sq₂ ∧
      p.cast.divisor ∣ p.cast.dividend ∧
      16 * (p.cast.C - p.cast.K * p.cast.Y) ^ 2 < p.cast.K ^ 2 := by
  obtain ⟨A, B', C, K, M, P, U, V, W, Y, h, s, w, φ, hh, hs, hw, hφ, rfl, hsq₁, hB3, hK, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hB13, hA, hC⟩ :=
    (sq_dvd_centralBinom_and_eq_two_pow_iff (q := 16) hR hN hbR hbN (by norm_num) le_rfl).1
      ⟨hdvd, hb⟩
  obtain ⟨i, j, D, E, F, G, H, I, hi, hj, hsq₂, hFHC, hD, hE, hF, hG, rfl, hI⟩ :=
    (yn_eq_iff_exists_isSquare_and_dvd (2 * (R * (N ^ 2 * s) * (N ^ 2 * w + 1)) * 2 - 2 ^ 2 - 1) hA
      (by omega) (by omega) (Or.inr ⟨R, rfl⟩) (by omega)).1 hC
  let p : PellVars ℕ := ⟨R, N, b, h, i, j, s, w, φ⟩
  have hp : p.Admissible := ⟨hR, hN, hbR, hbN, hh, hi, hj, hs, hw, hφ⟩
  -- the numbers of the two lemmas are the quantities of `p`
  have cK : p.cast.K = K := by rw [PellVars.K, cast_P]; exact hK.symm
  have cD : p.cast.D = D := by rw [PellVars.D, cast_A, cast_C]; exact hD.symm
  have cE : p.cast.E = E := by
    rw [PellVars.E, hp.cast_J, cD, cast_C, hE]
    push_cast
    rfl
  have cF : p.cast.F = F := by rw [PellVars.F, cast_A, cE]; exact hF.symm
  have cG : p.cast.G = G := by rw [PellVars.G, cast_A, cF, cast_C, cD]; exact hG.symm
  have cI : p.cast.I = I := by rw [PellVars.I, cG, cast_H]; exact hI.symm
  refine ⟨p, ⟨rfl, rfl, rfl⟩, hp, hC, ?_, ?_, p.cast.divisor_dvd_dividend_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rwa [sq₁, cast_P, cK]
  · rwa [sq₂, cD, cF, cI]
  · rw [J, cast_A, cast_W, cast_C]
    exact hB13
  · rwa [cF, cast_H, cast_C]
  · rwa [cK, cast_C, cast_Y]

end PellVars

end Mrdp.Jones
