/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.Pell.Vars
public import Mrdp.Jones.UniversalPair.Basic

/-!
# The universal pair with fourteen unknowns: the system

This file sets up a system of conditions in `14` unknowns that represents every recursively
enumerable set (proved in `Mrdp.Jones.FourteenUnknowns.Conditions`). It combines the code of
J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), §5 ((D1)–(D18),
where `Q = 1 + λ (B − 1)`) with the Pell part and the relation combining of §3 ((B1)–(B14),
(A1)–(A7), (M18)), and adds Lemma 2.26 ((D3)–(D5)) for `Q = B^{B₁}`. Jones's Theorem 4
announces a pair with `14` unknowns (p. 552) without the derivation.

The unknowns are `ε, λ, g, t, m` (code), `h, s, w, φ` (Lemma 2.25), `i, j` (Lemma 2.27),
`Δ, α` (Lemma 2.26) and the unknown `n` of the relation combining, which is not part of
`Mrdp.Jones.FourteenUnknowns.Vars`. The Pell part is the one of §3, `Mrdp.Jones.PellVars`, with the
summand `C₁ + φ` for `φ`. The four conditions (`Mrdp.Jones.FourteenUnknowns.Holds`) are
* `sq₁ = sq₀ − E₄² (sq₀² + 1)` is a square, where `sq₀ = (P² − 1) K² + 1` (B2) and `E₄ = 0` is
  the Pell equation (D4): `sq₁` is a square exactly when `sq₀` is and `E₄ = 0`
  (`Int.isSquare_sub_sq_mul_iff`);
* `D F I` is a square (A1);
* `J F ∣ ((V² − 1) W C − V (W² − 1)) F + J (H − C)` (M18), that is, (B13) and `F ∣ H − C`
  (`Mrdp.Jones.PellVars.divisor_dvd_dividend_iff`);
* `2zQK² − X₁ K² − 8zQ (C − KY)² > 0`, which stacks (D8) `X₁ < 2zQ` and (B3)
  `4 (C − KY)² < K²` into one inequality (`Mrdp.Jones.PellVars.lt_and_lt_of_gap_pos`).

As in `Mrdp.Jones.NineUnknowns.Conditions`, all quantities are functions of the unknowns over any
commutative ring, so that the polynomial of the universal pair is obtained by evaluating them on
variables.

## Main definitions

* `Mrdp.Jones.FourteenUnknowns.Vars`: the argument `x` and the unknowns other than `n`;
* `Mrdp.Jones.FourteenUnknowns.Holds`: the four conditions.
-/

@[expose] public section

namespace Mrdp.Jones.FourteenUnknowns

open UniversalPair

/-- The argument `x` and the `13` unknowns of the fourteen-unknown system other than `n`. -/
structure Vars (L : Type*) where
  /-- The argument `x`. -/
  x : L
  /-- `ε` of (D1) `b = ε + x`. -/
  ε : L
  /-- Jones's `λ` of (D7) `Q = 1 + λ (B − 1)`. -/
  lam : L
  /-- The digits `g` of the code (D6). -/
  g : L
  /-- `t` of (D9). -/
  t : L
  /-- `m` of (D10). -/
  m : L
  /-- `h` of (B4). -/
  h : L
  /-- `s` of (B10). -/
  s : L
  /-- `w` of (B9), (B11). -/
  w : L
  /-- `φ` of `C = B′ + W + C₁ + φ`. -/
  φ : L
  /-- `Δ` of (D5). -/
  Δ : L
  /-- `α` of (D3). -/
  α : L
  /-- `i` of (A3). -/
  i : L
  /-- `j` of (A6). -/
  j : L

namespace Vars

variable {L L' : Type*}

/-- Apply a function to every unknown. -/
def map (f : L → L') (v : Vars L) : Vars L' :=
  ⟨f v.x, f v.ε, f v.lam, f v.g, f v.t, f v.m, f v.h, f v.s, f v.w, f v.φ, f v.Δ, f v.α, f v.i,
    f v.j⟩

/-- The unknowns `ε, λ, h, s, w, φ, i, j` are positive. -/
def Pos (v : Vars ℕ) : Prop :=
  0 < v.ε ∧ 0 < v.lam ∧ 0 < v.h ∧ 0 < v.s ∧ 0 < v.w ∧ 0 < v.φ ∧ 0 < v.i ∧ 0 < v.j

section Map

@[simp] theorem map_x (f : L → L') (v : Vars L) : (v.map f).x = f v.x := rfl
@[simp] theorem map_ε (f : L → L') (v : Vars L) : (v.map f).ε = f v.ε := rfl
@[simp] theorem map_lam (f : L → L') (v : Vars L) : (v.map f).lam = f v.lam := rfl
@[simp] theorem map_g (f : L → L') (v : Vars L) : (v.map f).g = f v.g := rfl
@[simp] theorem map_t (f : L → L') (v : Vars L) : (v.map f).t = f v.t := rfl
@[simp] theorem map_m (f : L → L') (v : Vars L) : (v.map f).m = f v.m := rfl
@[simp] theorem map_h (f : L → L') (v : Vars L) : (v.map f).h = f v.h := rfl
@[simp] theorem map_s (f : L → L') (v : Vars L) : (v.map f).s = f v.s := rfl
@[simp] theorem map_w (f : L → L') (v : Vars L) : (v.map f).w = f v.w := rfl
@[simp] theorem map_φ (f : L → L') (v : Vars L) : (v.map f).φ = f v.φ := rfl
@[simp] theorem map_Δ (f : L → L') (v : Vars L) : (v.map f).Δ = f v.Δ := rfl
@[simp] theorem map_α (f : L → L') (v : Vars L) : (v.map f).α = f v.α := rfl
@[simp] theorem map_i (f : L → L') (v : Vars L) : (v.map f).i = f v.i := rfl
@[simp] theorem map_j (f : L → L') (v : Vars L) : (v.map f).j = f v.j := rfl

end Map

section Ring

variable [CommRing L] (d : Setup) (v : Vars L)

/-- `b = ε + x` (D1). -/
def b : L := v.ε + v.x

/-- `B = 2 b⁴ (2z) ^ (B₁ + 1)` (D2). -/
def B : L := 2 * v.b ^ 4 * (2 * (d.z : L)) ^ (d.B₁ + 1)

/-- `Q = 1 + λ (B − 1)` (D7). -/
def Q : L := 1 + v.lam * (v.B d - 1)

/-- The code `c = 1 + x B + g` (D6). -/
def c : L := 1 + v.x * v.B d + v.g

/-- `l = u + t (B − 2z)` (D9). -/
def l : L := (d.u : L) + v.t * (v.B d - 2 * d.z)

/-- `e = y + m (B − 2z)` (D10). -/
def e : L := (d.y : L) + v.m * (v.B d - 2 * d.z)

/-- The mask `M₁ = Q − 1 − (b − 1) l` (D11). -/
def M₁ : L := v.Q d - 1 - (v.b - 1) * v.l d

/-- `D₀ = z (λ + Q) − e` (D12). -/
def D₀ : L := (d.z : L) * (v.lam + v.Q d) - v.e d

/-- `S₂ = l + e Q` (D14). -/
def S₂ : L := v.l d + v.e d * v.Q d

/-- `T₂ = (B − 2z) λ (1 + Q)` (D14). -/
def T₂ : L := (v.B d - 2 * d.z) * v.lam * (1 + v.Q d)

/-- `N₂ = 2 z Q²` (D14). -/
def N₂ : L := 2 * d.z * v.Q d ^ 2

/-- `S₃ = −2 c⁴ D₀ + B λ (1 + Q)` (D15). -/
def S₃ : L := -2 * v.c d ^ 4 * v.D₀ d + v.B d * v.lam * (1 + v.Q d)

/-- `T₃ = (B − 2) Q` (D15). -/
def T₃ : L := (v.B d - 2) * v.Q d

/-- `N₃ = 8 Q²` (D15). -/
def N₃ : L := 8 * v.Q d ^ 2

/-- `S = S₁ + S₂ N₁ + S₃ N₁ N₂` with `S₁ = g`, `N₁ = Q` (D13), (D16). -/
def S : L := v.g + v.S₂ d * v.Q d + v.S₃ d * v.Q d * v.N₂ d

/-- `T = T₁ + T₂ N₁ + T₃ N₁ N₂` with `T₁ = M₁`, `N₁ = Q` (D13), (D16). -/
def T : L := v.M₁ d + v.T₂ d * v.Q d + v.T₃ d * v.Q d * v.N₂ d

/-- `N = N₁ N₂ N₃` (D17). -/
def N : L := v.Q d * v.N₂ d * v.N₃ d

/-- `R = S (N² − N) + (T + 1)(N² − 1)` (D18). -/
def R : L := v.S d * (v.N d ^ 2 - v.N d) + (v.T d + 1) * (v.N d ^ 2 - 1)

/-- The arguments of the Pell part before (D5): the summand of `C` is `φ` alone. The quantities
`U, Y, M, P, A, B′, W, K` do not depend on this summand. -/
def pell₀ : PellVars L := ⟨v.R d, v.N d, v.b, v.h, v.i, v.j, v.s, v.w, v.φ⟩

/-- `A = M (U + 1)` (B6). -/
def A : L := (v.pell₀ d).A

/-- `C₁ = B₁ + Δ (A − 1)` (D5). -/
def C₁ : L := (d.B₁ : L) + v.Δ * (v.A d - 1)

/-- The arguments of the Pell part (`Mrdp.Jones.PellVars`), with `C = B′ + W + C₁ + φ`: this
combines (B8′) of §3 and (D25) of §5. -/
def pell : PellVars L := { v.pell₀ d with φ := v.C₁ d + v.φ }

/-- `D₁ = Q + C₁ (A − B) + α (2AB − B² − 1)` (D3). -/
def D₁ : L := v.Q d + v.C₁ d * (v.A d - v.B d) + v.α * (2 * v.A d * v.B d - v.B d ^ 2 - 1)

/-- The defect `D₁² − ((A² − 1) C₁² + 1)` of the Pell equation (D4). -/
def E₄ : L := v.D₁ d ^ 2 - ((v.A d ^ 2 - 1) * v.C₁ d ^ 2 + 1)

/-- The first square: `sq₀ = (P² − 1) K² + 1` of (B2) with (D4) absorbed,
`sq₀ − E₄² (sq₀² + 1)`. -/
def sq₁ : L := (v.pell d).sq₁ - v.E₄ d ^ 2 * ((v.pell d).sq₁ ^ 2 + 1)

/-- The left side `e + 2zbl + 2zBc⁴` of (D8). -/
def X₁ : L := v.e d + 2 * d.z * v.b * v.l d + 2 * d.z * v.B d * v.c d ^ 4

/-- The stacked inequality (D8) `X₁ < 2zQ` and (B3), to be positive. -/
def gap : L := (v.pell d).gap (2 * d.z * v.Q d) (v.X₁ d)

variable [CommRing L'] (f : L →+* L')

@[simp] theorem map_b : f v.b = (v.map f).b := by simp [b]
@[simp] theorem map_B : f (v.B d) = (v.map f).B d := by
  simp [B, map_ofNat]
@[simp] theorem map_Q : f (v.Q d) = (v.map f).Q d := by
  simp [Q]
@[simp] theorem map_c : f (v.c d) = (v.map f).c d := by
  simp [c]
@[simp] theorem map_l : f (v.l d) = (v.map f).l d := by
  simp [l, map_ofNat]
@[simp] theorem map_e : f (v.e d) = (v.map f).e d := by
  simp [e, map_ofNat]
@[simp] theorem map_M₁ : f (v.M₁ d) = (v.map f).M₁ d := by
  simp [M₁]
@[simp] theorem map_D₀ : f (v.D₀ d) = (v.map f).D₀ d := by
  simp [D₀]
@[simp] theorem map_S₂ : f (v.S₂ d) = (v.map f).S₂ d := by
  simp [S₂]
@[simp] theorem map_T₂ : f (v.T₂ d) = (v.map f).T₂ d := by
  simp [T₂, map_ofNat]
@[simp] theorem map_N₂ : f (v.N₂ d) = (v.map f).N₂ d := by
  simp [N₂, map_ofNat]
@[simp] theorem map_S₃ : f (v.S₃ d) = (v.map f).S₃ d := by
  simp [S₃, map_ofNat]
@[simp] theorem map_T₃ : f (v.T₃ d) = (v.map f).T₃ d := by
  simp [T₃, map_ofNat]
@[simp] theorem map_N₃ : f (v.N₃ d) = (v.map f).N₃ d := by
  simp [N₃, map_ofNat]
@[simp] theorem map_S : f (v.S d) = (v.map f).S d := by
  simp [S]
@[simp] theorem map_T : f (v.T d) = (v.map f).T d := by
  simp [T]
@[simp] theorem map_N : f (v.N d) = (v.map f).N d := by
  simp [N]
@[simp] theorem map_R : f (v.R d) = (v.map f).R d := by
  simp [R]
@[simp] theorem map_pell₀ : (v.pell₀ d).map f = (v.map f).pell₀ d := by
  simp [pell₀, PellVars.map]
@[simp] theorem map_A : f (v.A d) = (v.map f).A d := by
  simp [A]
@[simp] theorem map_C₁ : f (v.C₁ d) = (v.map f).C₁ d := by
  simp [C₁]
@[simp] theorem map_pell : (v.pell d).map f = (v.map f).pell d := by
  simp [pell, pell₀, PellVars.map]
@[simp] theorem map_D₁ : f (v.D₁ d) = (v.map f).D₁ d := by
  simp [D₁, map_ofNat]
@[simp] theorem map_E₄ : f (v.E₄ d) = (v.map f).E₄ d := by
  simp [E₄]
@[simp] theorem map_sq₁ : f (v.sq₁ d) = (v.map f).sq₁ d := by
  simp [sq₁]
@[simp] theorem map_X₁ : f (v.X₁ d) = (v.map f).X₁ d := by
  simp [X₁, map_ofNat]
@[simp] theorem map_gap : f (v.gap d) = (v.map f).gap d := by
  simp [gap, map_ofNat]

end Ring

end Vars

/-! ### Absorbing an equation into a square -/

/-- **Absorption**: for integers `X, E`, the number `X − E² (X² + 1)` is a square if and only if
`E = 0` and `X` is a square (if `E ≠ 0` the number is at most `X − X² − 1 < 0`). -/
theorem _root_.Int.isSquare_sub_sq_mul_iff (X E : ℤ) :
    IsSquare (X - E ^ 2 * (X ^ 2 + 1)) ↔ E = 0 ∧ IsSquare X := by
  constructor
  · intro h
    by_cases hE : E = 0
    · subst hE
      simpa using h
    · exfalso
      obtain ⟨r, hr⟩ := h
      have hE1 : 1 ≤ E ^ 2 := by
        have := pow_pos (abs_pos.2 hE) 2
        rw [sq_abs] at this
        omega
      have hneg : X - E ^ 2 * (X ^ 2 + 1) < 0 := by
        nlinarith [mul_le_mul_of_nonneg_right hE1 (by positivity : (0 : ℤ) ≤ X ^ 2 + 1),
          sq_nonneg (2 * X - 1)]
      nlinarith [mul_self_nonneg r]
  · rintro ⟨rfl, h⟩
    simpa using h

/-- The four conditions of the fourteen-unknown system: the squares `sq₁` ((B2) with (D4)) and
`sq₂` (A1), the divisibility (M18) and the stacked inequality of (D8) and (B3). -/
def Holds (d : Setup) (v : Vars ℤ) : Prop :=
  IsSquare (v.sq₁ d) ∧ IsSquare (v.pell d).sq₂ ∧ (v.pell d).divisor ∣ (v.pell d).dividend ∧
    0 < v.gap d

end Mrdp.Jones.FourteenUnknowns
