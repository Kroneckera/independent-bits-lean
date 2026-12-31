/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mrdp.Jones.Coding

/-!
# Jones's nine unknowns: the quantities (M1)–(M16)

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §3
(pp. 560–562), starts from a representation `x ∈ W ↔ ∃ z₁ … z_ν, P(x, z₁, …, z_ν) = 0` of total
degree at most `δ = 4` with `P(x, 0, …, 0) ≥ 1` (`Mrdp.Jones.NineUnknowns.Setup`). A candidate
solution is coded by the base-`B` number `c = 1 + x B + g` with `g = ∑_{i=1}^{ν} z_i B ^ 5 ^ i`
((3.7), (M2)), where `B = β b ^ 4` (M1), `b` is a power of `2` bounding the digits and `β = 2 ^ t`
is a fixed power of `2`. This file defines the quantities (M1)–(M16) of §3 as functions of `x, b, g`
over an arbitrary commutative ring, so that the polynomial of (3.14) is obtained by evaluating them
on variables (`Mrdp.Jones.NineUnknowns.Setup.map_R`), and bounds them for integer arguments:
* `Mrdp.Jones.NineUnknowns.Setup.S₁_lt_N₁`, `T₁_nonneg_lt`, `M₁_nonneg_lt`: Jones's `0 ≤ Sᵢ < Nᵢ`
  and `0 ≤ Tᵢ < Nᵢ` (p. 562);
* `Mrdp.Jones.NineUnknowns.Setup.eight_le_N`, `le_N`, `N_le_R`: the initial conditions
  `R, N ≥ 8`, `R, N ≥ b` of Lemma 2.25, for every `b ≥ 1` and every `x, g` (Jones does not check
  them).

What the quantities mean is the subject of `Mrdp.Jones.NineUnknowns.Code`.

## Deviations from the paper

* `δ = 4` throughout (the degree-four normal form provides it), so `(δ + 1) ^ i = 5 ^ i`.
* Jones's bound `m* = max |P_α|` is replaced by `m = ∑ |P_α|`, and his condition
  `2 (2 + ν) ^ δ m* < β` by `2 ^ 8 (ν + 2) ^ 4 (m + 1) ≤ β`. The larger `β` also gives the bound
  `S₁ < N₁` for arbitrary `g < 2 b B ^ 5 ^ ν` (Jones's "0 ≤ Sᵢ < Nᵢ", p. 562), which the
  sufficiency direction needs before `g` is known to be a code.
* Equation (M5) is clipped in the scan; it is read as
  `D₀ = ∑* P_α B ^ (5 ^ (ν + 1) - i₀ - 5 i₁ - ⋯ - 5 ^ ν i_ν)` (see
  `Mrdp.Jones.coeff_codePoly_pow_mul_sum`).
* Jones's `E₀` and `(B / 2) B ^ i` are doubled: `S₁ = 2 E₀ = 2 c ^ 4 D₀ + ∑_{i < L} B ^ (i + 1)`.
-/

@[expose] public section

open Finset Polynomial

namespace Mrdp.Jones.NineUnknowns

/-- The data of Jones (1982), §3, for one set: a representation `P(x, z₁, …, z_ν)` of total
degree at most `4` with `P(x, 0, …, 0) ≥ 1` (variable `0` is `x`), Jones's integers `P_α` of
(3.5) in the homogeneous indexing of `MvPolynomial.factorial_mul_eval_eq_sum_piAntidiag`, and the
exponent `t` of `β = 2 ^ t` (M1). -/
structure Setup where
  /-- The number `ν` of unknowns of the representation. -/
  ν : ℕ
  /-- The representing polynomial `P(x, z₁, …, z_ν)`; variable `0` is `x`. -/
  P : MvPolynomial (Fin (ν + 1)) ℤ
  /-- `P(x, 0, …, 0) ≥ 1` for every `x`. -/
  one_le_eval : ∀ x : ℕ, 1 ≤ MvPolynomial.eval (Fin.cons (x : ℤ) fun _ => 0) P
  /-- Jones's integers `P_α` of (3.5). -/
  Pc : (Fin (ν + 2) → ℕ) → ℤ
  /-- Jones's (3.5): `4! P(z) = ∑* c_α P_α z ^ α`. -/
  coding : ∀ z : Fin (ν + 1) → ℤ, ((4 : ℕ).factorial : ℤ) * MvPolynomial.eval z P =
    ∑ α ∈ univ.piAntidiag 4,
      (Nat.multinomial univ α : ℤ) * Pc α * ∏ k : Fin (ν + 1), z k ^ α k.succ
  /-- The exponent of Jones's `β = 2 ^ t` (M1). -/
  t : ℕ
  /-- The choice of `β = 2 ^ t`, larger than Jones's `2 (2 + ν) ^ δ m*` (M1). -/
  le_two_pow : 2 ^ 8 * ((ν : ℤ) + 2) ^ 4 * (∑ α ∈ univ.piAntidiag 4, |Pc α| + 1) ≤ 2 ^ t

namespace Setup

variable (d : Setup)

/-- The bound `m = ∑ |P_α|` on the coefficients of `D₀` (Jones uses `m* = max |P_α|`). -/
def m : ℤ := ∑ α ∈ univ.piAntidiag 4, |d.Pc α|

/-- `x` is represented: `P(x, z₁, …, z_ν) = 0` for some natural numbers `z₁, …, z_ν`. -/
def Rep (x : ℕ) : Prop :=
  ∃ z : Fin d.ν → ℕ, MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (z i : ℤ)) d.P = 0

/-! ### Exponents and places -/

/-- The exponent `e(α) = i₀ + 5 i₁ + ⋯ + 5 ^ ν i_ν` of the multi-index `α` ((3.10)). -/
def expo (α : Fin (d.ν + 2) → ℕ) : ℕ := ∑ k : Fin (d.ν + 1), α k.succ * 5 ^ (k : ℕ)

/-- The place `(δ + 1) ^ (ν + 1) = 5 ^ (ν + 1)` of the digit `δ! P(z)` ((M5), (3.11)). -/
def top : ℕ := 5 ^ (d.ν + 1)

/-- The number `L = (2δ + 1)(δ + 1) ^ ν + 1 = 9 · 5 ^ ν + 1` of base-`B` digits of `E₀` (M6). -/
def len : ℕ := 9 * 5 ^ d.ν + 1

/-- The places `5 ^ i`, `1 ≤ i ≤ ν`, of the digits `z₁, …, z_ν` of `g` ((3.7), (M4)). -/
def maskSet : Finset ℕ :=
  (range d.ν).map ⟨fun i => 5 ^ (i + 1), fun a b h => by
    simpa using Nat.pow_right_injective (by norm_num : 2 ≤ 5) h⟩

/-- The candidate solution `(x, z₁, …, z_ν)` read off the base-`B` digits `f (5 ^ i)` of `g`. -/
def codeOf (x : ℕ) (f : ℕ → ℕ) : Fin (d.ν + 1) → ℕ :=
  Fin.cons x fun i => f (5 ^ ((i : ℕ) + 1))

/-- The polynomial `D₀(X) = ∑* P_α X ^ (5 ^ (ν + 1) - e(α))` of (M5). -/
noncomputable def D₀poly : ℤ[X] :=
  ∑ α ∈ univ.piAntidiag 4,
    C (d.Pc α) * X ^ (d.top - ∑ k : Fin (d.ν + 1), α k.succ * (4 + 1) ^ (k : ℕ))

/-- The base-`2 ^ k` mask (M4) as a natural number, for `b = 2 ^ r` and `B = 2 ^ k`. -/
def maskNat (k r : ℕ) : ℕ :=
  (2 ^ k) ^ (5 ^ d.ν + 1) - 1 - (2 ^ r - 1) * ∑ j ∈ d.maskSet, (2 ^ k) ^ j

/-! ### The quantities (M1)–(M16), over any commutative ring -/

section Ring

variable {L : Type*} [CommRing L]

/-- `B = β b ^ 4` (M1). -/
def B (b : L) : L := 2 ^ d.t * b ^ 4

/-- The code `c = 1 + x B + g` (M2). -/
def code (x b g : L) : L := 1 + x * d.B b + g

/-- The value `D₀ = ∑* P_α B ^ (5 ^ (ν + 1) - e(α))` of (M5). -/
def D₀ (b : L) : L := ∑ α ∈ univ.piAntidiag 4, (d.Pc α : L) * d.B b ^ (d.top - d.expo α)

/-- Jones's bound `2 b B ^ 5 ^ ν` on `g` (3.8), the denominator of (B3′). -/
def cap (b : L) : L := 2 * b * d.B b ^ 5 ^ d.ν

/-- `S₁ = 2 E₀ = 2 c ^ 4 D₀ + B ∑_{i < L} B ^ i` ((M6), (M7)). -/
def S₁ (x b g : L) : L :=
  2 * d.code x b g ^ 4 * d.D₀ b + d.B b * ∑ i ∈ range d.len, d.B b ^ i

/-- `T₁ = (B - 2) B ^ 5 ^ (ν + 1)` (M8). -/
def T₁ (b : L) : L := (d.B b - 2) * d.B b ^ d.top

/-- `N₁ = 2 B ^ L` (M9). -/
def N₁ (b : L) : L := 2 * d.B b ^ d.len

/-- The mask `M₁ = B ^ (5 ^ ν + 1) - 1 - (b - 1) ∑_{i=1}^{ν} B ^ 5 ^ i` ((M4), (M11)). -/
def M₁ (b : L) : L := d.B b ^ (5 ^ d.ν + 1) - 1 - (b - 1) * ∑ j ∈ d.maskSet, d.B b ^ j

/-- `N₂ = B ^ 5 ^ (ν + 1)` (M12). -/
def N₂ (b : L) : L := d.B b ^ d.top

/-- `S = S₁ + S₂ N₁` with `S₂ = g` ((M10), (M13)). -/
def S (x b g : L) : L := d.S₁ x b g + g * d.N₁ b

/-- `T = T₁ + T₂ N₁` with `T₂ = M₁` ((M11), (M14)). -/
def T (b : L) : L := d.T₁ b + d.M₁ b * d.N₁ b

/-- `N = N₁ N₂` (M15). -/
def N (b : L) : L := d.N₁ b * d.N₂ b

/-- `R = S (N ^ 2 - N) + (T + 1)(N ^ 2 - 1)` (M16). -/
def R (x b g : L) : L := d.S x b g * (d.N b ^ 2 - d.N b) + (d.T b + 1) * (d.N b ^ 2 - 1)

variable {L' : Type*} [CommRing L'] (f : L →+* L')

@[simp] theorem map_B (b : L) : f (d.B b) = d.B (f b) := by simp [B, map_ofNat]

@[simp] theorem map_code (x b g : L) : f (d.code x b g) = d.code (f x) (f b) (f g) := by
  simp [code]

@[simp] theorem map_D₀ (b : L) : f (d.D₀ b) = d.D₀ (f b) := by simp [D₀]

@[simp] theorem map_cap (b : L) : f (d.cap b) = d.cap (f b) := by simp [cap, map_ofNat]

@[simp] theorem map_S₁ (x b g : L) : f (d.S₁ x b g) = d.S₁ (f x) (f b) (f g) := by
  simp [S₁, map_ofNat]

@[simp] theorem map_T₁ (b : L) : f (d.T₁ b) = d.T₁ (f b) := by simp [T₁, map_ofNat]

@[simp] theorem map_N₁ (b : L) : f (d.N₁ b) = d.N₁ (f b) := by simp [N₁, map_ofNat]

@[simp] theorem map_M₁ (b : L) : f (d.M₁ b) = d.M₁ (f b) := by simp [M₁]

@[simp] theorem map_N₂ (b : L) : f (d.N₂ b) = d.N₂ (f b) := by simp [N₂]

@[simp] theorem map_S (x b g : L) : f (d.S x b g) = d.S (f x) (f b) (f g) := by simp [S]

@[simp] theorem map_T (b : L) : f (d.T b) = d.T (f b) := by simp [T]

@[simp] theorem map_N (b : L) : f (d.N b) = d.N (f b) := by simp [N]

@[simp] theorem map_R (x b g : L) : f (d.R x b g) = d.R (f x) (f b) (f g) := by simp [R]

/-- For `b = 2 ^ r`, `B = 2 ^ (t + 4 r)`. -/
theorem B_two_pow (r : ℕ) : d.B ((2 : L) ^ r) = 2 ^ (d.t + 4 * r) := by
  rw [B, pow_add, pow_mul, ← pow_mul, mul_comm r 4, pow_mul]

end Ring

/-! ### Basic bounds -/

/-- `m ≥ 0`. -/
theorem m_nonneg : 0 ≤ d.m := sum_nonneg fun _ _ => abs_nonneg _

/-- `2 ^ 12 (m + 1) ≤ β`. -/
theorem le_two_pow_t : 2 ^ 12 * (d.m + 1) ≤ 2 ^ d.t := by
  have h : 2 ^ 8 * ((d.ν : ℤ) + 2) ^ 4 * (d.m + 1) ≤ 2 ^ d.t := d.le_two_pow
  have hm := d.m_nonneg
  have hν : (2 : ℤ) ^ 4 ≤ ((d.ν : ℤ) + 2) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [(Nat.cast_nonneg d.ν : (0 : ℤ) ≤ d.ν)]) 4
  nlinarith [mul_le_mul_of_nonneg_right hν (by linarith : (0 : ℤ) ≤ d.m + 1)]

/-- The places of the digits `z₁, …, z_ν` lie below `5 ^ ν + 1`. -/
theorem maskSet_subset : d.maskSet ⊆ range (5 ^ d.ν + 1) := by
  intro j hj
  simp only [maskSet, mem_map, mem_range] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rw [mem_range]
  change 5 ^ (i + 1) < 5 ^ d.ν + 1
  have := Nat.pow_le_pow_right (by norm_num : 0 < 5) (show i + 1 ≤ d.ν by omega)
  omega

/-- `B ≥ 0`. -/
theorem B_nonneg (b : ℤ) : 0 ≤ d.B b := by
  change (0 : ℤ) ≤ 2 ^ d.t * b ^ 4
  positivity

/-- `2 ^ 12 (m + 1) b ^ 4 ≤ B`, from `2 ^ 12 (m + 1) ≤ 2 ^ t`. -/
theorem B_ge (b : ℤ) : 2 ^ 12 * (d.m + 1) * b ^ 4 ≤ d.B b := by
  change 2 ^ 12 * (d.m + 1) * b ^ 4 ≤ 2 ^ d.t * b ^ 4
  exact mul_le_mul_of_nonneg_right d.le_two_pow_t (by positivity)

/-- `4096 (m + 1) ≤ B` for `b ≥ 1`. -/
theorem B_ge_4096 (b : ℤ) (hb : 1 ≤ b) : 4096 * (d.m + 1) ≤ d.B b := by
  have hb4 : (1 : ℤ) ≤ b ^ 4 := one_le_pow₀ hb
  have hBge := d.B_ge b
  have hm := d.m_nonneg
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ d.m + 1 by linarith) (sub_nonneg.2 hb4)]

/-- `2 ^ 12 ≤ B` for `b ≥ 1`. -/
theorem two_pow_twelve_le_B {b : ℕ} (hb : 1 ≤ b) : 2 ^ 12 ≤ d.B (b : ℤ) := by
  linarith [d.B_ge_4096 b (by exact_mod_cast hb), d.m_nonneg]

/-- `2 b ≤ B` for `b ≥ 1`. -/
theorem two_mul_le_B {b : ℕ} (hb : 1 ≤ b) : 2 * (b : ℤ) ≤ d.B (b : ℤ) := by
  have hb' : (b : ℤ) ≤ (b : ℤ) ^ 4 := le_self_pow₀ (by exact_mod_cast hb) (by norm_num)
  linarith [d.B_ge b, mul_nonneg d.m_nonneg (pow_nonneg (Int.natCast_nonneg b) 4)]

/-- A multi-index of total `4` whose entries after the first all vanish is `Pi.single 0 4`. -/
private theorem eq_single_zero_of_succ_eq_zero {n : ℕ} {α : Fin (n + 2) → ℕ}
    (hα : α ∈ (univ : Finset (Fin (n + 2))).piAntidiag 4) (h : ∀ k : Fin (n + 1), α k.succ = 0) :
    α = Pi.single 0 4 := by
  have hsum := (Finset.mem_piAntidiag.1 hα).1
  rw [Fin.sum_univ_succ] at hsum
  simp only [h, Finset.sum_const_zero, add_zero] at hsum
  funext j
  induction j using Fin.cases with
  | zero => simp [hsum]
  | succ k => simp [h k]

/-- A multi-index of total `4` other than `Pi.single 0 4` has a nonzero entry after the first. -/
private theorem exists_succ_ne_zero {n : ℕ} {α : Fin (n + 2) → ℕ}
    (hα : α ∈ (univ : Finset (Fin (n + 2))).piAntidiag 4) (hne : α ≠ Pi.single 0 4) :
    ∃ k : Fin (n + 1), α k.succ ≠ 0 := by
  by_contra! h
  exact hne (eq_single_zero_of_succ_eq_zero hα h)

/-- The exponent `e(α)` is at least `1` for a multi-index `α ≠ Pi.single 0 4` of total `4`. -/
theorem one_le_expo (α : Fin (d.ν + 2) → ℕ)
    (hα : α ∈ (univ : Finset (Fin (d.ν + 2))).piAntidiag 4) (hne : α ≠ Pi.single 0 4) :
    1 ≤ d.expo α := by
  obtain ⟨k, hk⟩ := exists_succ_ne_zero hα hne
  have h1 : α k.succ * 5 ^ (k : ℕ) ≤ ∑ j : Fin (d.ν + 1), α j.succ * 5 ^ (j : ℕ) :=
    Finset.single_le_sum (f := fun j : Fin (d.ν + 1) => α j.succ * 5 ^ (j : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have h2 : 0 < α k.succ * 5 ^ (k : ℕ) :=
    Nat.pos_of_ne_zero (mul_ne_zero hk (pow_ne_zero _ (by norm_num)))
  unfold expo
  omega

/-- `∑* P_α B ^ (top - e(α))` is positive when `B ≥ 4096 (m + 1)`: the term `α = 0` is
`24 B ^ top` or more, and the others are at most `m B ^ (top - 1)`. -/
private theorem sum_Pc_mul_pow_pos (B : ℤ) (hB : 4096 * (d.m + 1) ≤ B) :
    0 < ∑ α ∈ univ.piAntidiag 4, d.Pc α * B ^ (d.top - d.expo α) := by
  have hm := d.m_nonneg
  have hB1 : (1 : ℤ) ≤ B := by linarith
  have hB0 : (0 : ℤ) ≤ B := by linarith
  set α₀ : Fin (d.ν + 2) → ℕ := Pi.single 0 4 with hα₀def
  have hα₀ : α₀ ∈ (univ : Finset (Fin (d.ν + 2))).piAntidiag 4 := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    simp [hα₀def]
  have hexpo₀ : d.expo α₀ = 0 := by
    unfold expo
    simp [hα₀def]
  have hsum0 : ∑ α ∈ univ.piAntidiag 4,
      (Nat.multinomial univ α : ℤ) * d.Pc α * ∏ k : Fin (d.ν + 1), (0 : ℤ) ^ α k.succ =
      (Nat.multinomial univ α₀ : ℤ) * d.Pc α₀ * ∏ k : Fin (d.ν + 1), (0 : ℤ) ^ α₀ k.succ := by
    apply Finset.sum_eq_single_of_mem α₀ hα₀
    intro α hα hne
    change (Nat.multinomial univ α : ℤ) * d.Pc α * ∏ k : Fin (d.ν + 1), (0 : ℤ) ^ α k.succ = 0
    obtain ⟨k, hk⟩ := exists_succ_ne_zero hα hne
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (zero_pow hk), mul_zero]
  have hprod0 : ∏ k : Fin (d.ν + 1), (0 : ℤ) ^ α₀ k.succ = 1 := by
    simp [hα₀def]
  have hmult : Nat.multinomial univ α₀ = 1 := by
    rw [hα₀def]
    exact Nat.multinomial_single _ _ _
  have hev : (1 : ℤ) ≤ MvPolynomial.eval (0 : Fin (d.ν + 1) → ℤ) d.P := by
    have h := d.one_le_eval 0
    have e : (Fin.cons ((0 : ℕ) : ℤ) fun _ : Fin d.ν => (0 : ℤ) : Fin (d.ν + 1) → ℤ) = 0 := by
      funext i
      induction i using Fin.cases with
      | zero => simp
      | succ j => simp
    rw [e] at h
    exact h
  have hcod := d.coding 0
  simp only [Pi.zero_apply] at hcod
  have hPc0 : (24 : ℤ) ≤ d.Pc α₀ := by
    have hfac : ((Nat.factorial 4 : ℕ) : ℤ) = 24 := by norm_num [Nat.factorial]
    rw [hsum0, hmult, hprod0, hfac] at hcod
    simp only [Nat.cast_one, mul_one, one_mul] at hcod
    linarith
  have hP : 0 < B ^ (d.top - 1) := pow_pos (by linarith) _
  have htop1 : 1 ≤ d.top := Nat.one_le_pow _ _ (by norm_num)
  have htop : B ^ d.top = B * B ^ (d.top - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hrest : ∀ α ∈ (univ.piAntidiag 4).erase α₀,
      |d.Pc α * B ^ (d.top - d.expo α)| ≤ |d.Pc α| * B ^ (d.top - 1) := by
    intro α hα
    have hne := Finset.ne_of_mem_erase hα
    have hmem := Finset.mem_of_mem_erase hα
    have he := d.one_le_expo α hmem hne
    rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 (d.top - d.expo α))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (abs_nonneg _)
  have hrest_abs : |∑ α ∈ (univ.piAntidiag 4).erase α₀, d.Pc α * B ^ (d.top - d.expo α)| ≤
      d.m * B ^ (d.top - 1) := by
    calc |∑ α ∈ (univ.piAntidiag 4).erase α₀, d.Pc α * B ^ (d.top - d.expo α)|
        ≤ ∑ α ∈ (univ.piAntidiag 4).erase α₀, |d.Pc α * B ^ (d.top - d.expo α)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ (univ.piAntidiag 4).erase α₀, |d.Pc α| * B ^ (d.top - 1) :=
          Finset.sum_le_sum hrest
      _ ≤ ∑ α ∈ univ.piAntidiag 4, |d.Pc α| * B ^ (d.top - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun α _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hB0 _))
      _ = d.m * B ^ (d.top - 1) := by
          unfold m
          rw [Finset.sum_mul]
  have hsplit : d.Pc α₀ * B ^ (d.top - d.expo α₀) +
      ∑ α ∈ (univ.piAntidiag 4).erase α₀, d.Pc α * B ^ (d.top - d.expo α) =
      ∑ α ∈ univ.piAntidiag 4, d.Pc α * B ^ (d.top - d.expo α) :=
    Finset.add_sum_erase (univ.piAntidiag 4) (fun α => d.Pc α * B ^ (d.top - d.expo α)) hα₀
  rw [← hsplit, hexpo₀, Nat.sub_zero, htop]
  have h1 := (abs_le.1 hrest_abs).1
  have h2 := mul_le_mul_of_nonneg_right hPc0 (mul_nonneg hB0 hP.le)
  have h3 := mul_pos (show (0 : ℤ) < 24 * B - d.m by linarith) hP
  nlinarith

/-- Jones (p. 562): `D₀ > 0`, since `P_{0,…,0} = 4! P(0, …, 0) ≥ 1` and `B > m`. -/
theorem D₀_pos {b : ℕ} (hb : 1 ≤ b) : 0 < d.D₀ (b : ℤ) := by
  have hdef : d.D₀ (b : ℤ) =
      ∑ α ∈ univ.piAntidiag 4, d.Pc α * d.B (b : ℤ) ^ (d.top - d.expo α) := by
    simp [D₀]
  rw [hdef]
  exact d.sum_Pc_mul_pow_pos _ (d.B_ge_4096 (b : ℤ) (by exact_mod_cast hb))

/-- `D₀ ≤ m B ^ 5 ^ (ν + 1)`. -/
theorem D₀_le {b : ℕ} (hb : 1 ≤ b) : d.D₀ (b : ℤ) ≤ d.m * d.B (b : ℤ) ^ d.top := by
  have hm := d.m_nonneg
  have hB' := d.B_ge_4096 (b : ℤ) (by exact_mod_cast hb)
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by linarith
  have hdef : d.D₀ (b : ℤ) =
      ∑ α ∈ univ.piAntidiag 4, d.Pc α * d.B (b : ℤ) ^ (d.top - d.expo α) := by
    simp [D₀]
  rw [hdef]
  unfold m
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro α _
  have hpow : d.B (b : ℤ) ^ (d.top - d.expo α) ≤ d.B (b : ℤ) ^ d.top :=
    pow_le_pow_right₀ hB1 (Nat.sub_le _ _)
  calc d.Pc α * d.B (b : ℤ) ^ (d.top - d.expo α)
      ≤ |d.Pc α| * d.B (b : ℤ) ^ (d.top - d.expo α) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
    _ ≤ |d.Pc α| * d.B (b : ℤ) ^ d.top := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

/-- `S₁ > 0` for `b ≥ 1` and all `x, g ≥ 0`. -/
theorem S₁_pos (x g : ℕ) {b : ℕ} (hb : 1 ≤ b) : 0 < d.S₁ (x : ℤ) b g := by
  have hB0 := d.B_nonneg (b : ℤ)
  have hD := d.D₀_pos hb
  have hx0 : (0 : ℤ) ≤ x := by positivity
  have hg0 : (0 : ℤ) ≤ g := by positivity
  have hc : 0 < d.code (x : ℤ) (b : ℤ) (g : ℤ) := by
    unfold code
    have := mul_nonneg hx0 hB0
    linarith
  unfold S₁
  have h1 : 0 < 2 * d.code (x : ℤ) (b : ℤ) (g : ℤ) ^ 4 * d.D₀ (b : ℤ) :=
    mul_pos (mul_pos (by norm_num) (pow_pos hc 4)) hD
  have h2 : 0 ≤ d.B (b : ℤ) * ∑ i ∈ range d.len, d.B (b : ℤ) ^ i :=
    mul_nonneg hB0 (Finset.sum_nonneg fun i _ => pow_nonneg hB0 i)
  linarith

/-- Integer estimate behind `S₁ < N₁`: if `B ≥ 2 ^ 12 (m + 1) b ^ 4`, `0 < c ≤ 3 b B ^ p`,
`0 < D ≤ m B ^ T` with `T = 5 p`, and `(B - 1) Q = B ^ L - 1` with `L = 9 p + 1`, then
`2 c ^ 4 D + B Q < 2 B ^ L`. -/
private theorem two_mul_pow_four_mul_add_mul_lt (B b m c D Q : ℤ) (p L T : ℕ) (hm : 0 ≤ m)
    (hb : 1 ≤ b) (hB : 2 ^ 12 * (m + 1) * b ^ 4 ≤ B) (hc : 0 < c) (hcu : c ≤ 3 * b * B ^ p)
    (hD : 0 < D) (hDu : D ≤ m * B ^ T) (hT : T = 5 * p) (hL : L = 9 * p + 1)
    (hQ : (B - 1) * Q = B ^ L - 1) : 2 * c ^ 4 * D + B * Q < 2 * B ^ L := by
  subst hT hL
  have hb4 : (1 : ℤ) ≤ b ^ 4 := one_le_pow₀ hb
  have hb4' : (0 : ℤ) ≤ b ^ 4 := by positivity
  have hB4 : 4096 ≤ B := by
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ m + 1 by linarith) (sub_nonneg.2 hb4)]
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hB1 : (1 : ℤ) ≤ B := by linarith
  have hY0 : 0 ≤ B ^ (9 * p) := pow_nonneg hB0 _
  have hY : (B ^ p) ^ 4 * B ^ (5 * p) = B ^ (9 * p) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hL' : B ^ (9 * p + 1) = B * B ^ (9 * p) := by
    rw [pow_succ]
    ring
  rw [hL'] at hQ
  rw [hL']
  have hc4 : c ^ 4 ≤ (3 * b * B ^ p) ^ 4 := pow_le_pow_left₀ hc.le hcu 4
  have hcD : c ^ 4 * D ≤ 81 * m * b ^ 4 * B ^ (9 * p) := by
    calc c ^ 4 * D ≤ (3 * b * B ^ p) ^ 4 * (m * B ^ (5 * p)) :=
          mul_le_mul hc4 hDu hD.le (by positivity)
      _ = 81 * m * b ^ 4 * B ^ (9 * p) := by
          rw [← hY]
          ring
  have key2 : 2592 * m * b ^ 4 ≤ B := by
    nlinarith [mul_nonneg hm hb4']
  have key3 : 32 * c ^ 4 * D ≤ B * B ^ (9 * p) := by
    have := mul_le_mul_of_nonneg_right key2 hY0
    nlinarith [hcD]
  have key4 : 2 * (B * Q) ≤ 3 * (B * B ^ (9 * p)) := by
    set Y := B ^ (9 * p) with hYdef
    have hQ' : 2 * B * ((B - 1) * Q) = 2 * B * (B * Y - 1) := by rw [hQ]
    have h1 : (2 * (B * Q)) * (B - 1) ≤ (3 * (B * Y)) * (B - 1) := by
      nlinarith [mul_nonneg (mul_nonneg hB0 hY0) (show (0 : ℤ) ≤ B - 3 by linarith)]
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hBY : 0 < B * B ^ (9 * p) := mul_pos (by linarith) (pow_pos (by linarith) _)
  nlinarith [key3, key4, hBY]

/-- Jones (p. 562): `S₁ < N₁` for `x < b` and `g < 2 b B ^ 5 ^ ν`, whether or not `g` is a code. -/
theorem S₁_lt_N₁ {x b g : ℕ} (hx : x < b) (hg : (g : ℤ) < d.cap (b : ℤ)) :
    d.S₁ (x : ℤ) b g < d.N₁ (b : ℤ) := by
  have hb : 1 ≤ b := by omega
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hm := d.m_nonneg
  have hB := d.B_ge (b : ℤ)
  have hB' := d.B_ge_4096 (b : ℤ) hb'
  have hB0 := d.B_nonneg (b : ℤ)
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by linarith
  have hp1 : 1 ≤ 5 ^ d.ν := Nat.one_le_pow _ _ (by norm_num)
  have hBp : d.B (b : ℤ) ≤ d.B (b : ℤ) ^ (5 ^ d.ν) := by
    have := pow_le_pow_right₀ hB1 hp1
    rwa [pow_one] at this
  have hx' : (x : ℤ) + 1 ≤ b := by exact_mod_cast hx
  have hg2 : (g : ℤ) < 2 * (b : ℤ) * d.B (b : ℤ) ^ (5 ^ d.ν) := hg
  have hg' : (g : ℤ) + 1 ≤ 2 * (b : ℤ) * d.B (b : ℤ) ^ (5 ^ d.ν) :=
    Int.lt_iff_add_one_le.mp hg2
  have hcpos : 0 < d.code (x : ℤ) (b : ℤ) (g : ℤ) := by
    unfold code
    have := mul_nonneg (show (0 : ℤ) ≤ x by positivity) hB0
    have : (0 : ℤ) ≤ g := by positivity
    linarith
  have hcu : d.code (x : ℤ) (b : ℤ) (g : ℤ) ≤ 3 * (b : ℤ) * d.B (b : ℤ) ^ (5 ^ d.ν) := by
    unfold code
    nlinarith [mul_le_mul_of_nonneg_right hx' hB0,
      mul_le_mul_of_nonneg_left hBp (show (0 : ℤ) ≤ b by linarith)]
  have hQ : (d.B (b : ℤ) - 1) * ∑ i ∈ range d.len, d.B (b : ℤ) ^ i =
      d.B (b : ℤ) ^ d.len - 1 :=
    (mul_comm _ _).trans (geom_sum_mul _ _)
  have hT : d.top = 5 * 5 ^ d.ν := pow_succ' 5 d.ν
  have hL : d.len = 9 * 5 ^ d.ν + 1 := rfl
  have key := two_mul_pow_four_mul_add_mul_lt (d.B (b : ℤ)) (b : ℤ) d.m
    (d.code (x : ℤ) (b : ℤ) (g : ℤ)) (d.D₀ (b : ℤ)) (∑ i ∈ range d.len, d.B (b : ℤ) ^ i)
    (5 ^ d.ν) d.len d.top d.m_nonneg hb' hB hcpos hcu (d.D₀_pos hb) (d.D₀_le hb) hT hL hQ
  unfold S₁ N₁
  exact key

/-- `0 ≤ T₁ < N₁` for `b ≥ 1`. -/
theorem T₁_nonneg_lt {b : ℕ} (hb : 1 ≤ b) : 0 ≤ d.T₁ (b : ℤ) ∧ d.T₁ (b : ℤ) < d.N₁ (b : ℤ) := by
  have hB2 : (2 : ℤ) ^ 12 ≤ d.B (b : ℤ) := d.two_pow_twelve_le_B hb
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by norm_num at hB2; linarith
  have hB0 : (0 : ℤ) ≤ d.B (b : ℤ) := by linarith
  have hP : 0 < d.B (b : ℤ) ^ d.top := pow_pos (by linarith) _
  have h1 : d.B (b : ℤ) ^ (d.top + 1) ≤ d.B (b : ℤ) ^ d.len :=
    pow_le_pow_right₀ hB1 (by unfold top len; rw [pow_succ]; omega)
  rw [pow_succ] at h1
  have h2 : (d.B (b : ℤ) - 2) * d.B (b : ℤ) ^ d.top <
      d.B (b : ℤ) ^ d.top * d.B (b : ℤ) := by
    nlinarith
  constructor
  · unfold T₁
    exact mul_nonneg (by linarith) hP.le
  · unfold T₁ N₁
    have := pow_nonneg hB0 d.len
    linarith

/-- `0 ≤ M₁ < N₂` for `b ≥ 1`. -/
theorem M₁_nonneg_lt {b : ℕ} (hb : 1 ≤ b) : 0 ≤ d.M₁ (b : ℤ) ∧ d.M₁ (b : ℤ) < d.N₂ (b : ℤ) := by
  have hB2 := d.two_mul_le_B hb
  have hB12 := d.two_pow_twelve_le_B hb
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by norm_num at hB12; linarith
  have hB0 : (0 : ℤ) ≤ d.B (b : ℤ) := by linarith
  have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have hS0 : 0 ≤ ∑ j ∈ d.maskSet, d.B (b : ℤ) ^ j :=
    Finset.sum_nonneg fun j _ => pow_nonneg hB0 j
  have hSG : ∑ j ∈ d.maskSet, d.B (b : ℤ) ^ j ≤
      ∑ j ∈ range (5 ^ d.ν + 1), d.B (b : ℤ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg d.maskSet_subset (fun j _ _ => pow_nonneg hB0 j)
  have hG := geom_sum_mul (d.B (b : ℤ)) (5 ^ d.ν + 1)
  have hbB : (b : ℤ) - 1 ≤ d.B (b : ℤ) - 1 := by linarith
  have hprod : ((b : ℤ) - 1) * ∑ j ∈ d.maskSet, d.B (b : ℤ) ^ j ≤
      (d.B (b : ℤ) - 1) * ∑ j ∈ range (5 ^ d.ν + 1), d.B (b : ℤ) ^ j :=
    le_trans (mul_le_mul_of_nonneg_right hbB hS0) (mul_le_mul_of_nonneg_left hSG (by linarith))
  have htop : 5 ^ d.ν + 1 ≤ d.top := by
    unfold top
    rw [pow_succ]
    have := Nat.one_le_pow d.ν 5 (by norm_num)
    omega
  have hpow : d.B (b : ℤ) ^ (5 ^ d.ν + 1) ≤ d.B (b : ℤ) ^ d.top :=
    pow_le_pow_right₀ hB1 htop
  have hnn : 0 ≤ ((b : ℤ) - 1) * ∑ j ∈ d.maskSet, d.B (b : ℤ) ^ j :=
    mul_nonneg (by linarith) hS0
  unfold M₁ N₂
  constructor
  · linarith
  · linarith

/-- `2 b B ^ 5 ^ ν ≤ B ^ (5 ^ ν + 1) ≤ N₂` for `b ≥ 1`. -/
theorem cap_le_N₂ {b : ℕ} (hb : 1 ≤ b) :
    d.cap (b : ℤ) ≤ d.B (b : ℤ) ^ (5 ^ d.ν + 1) ∧ d.B (b : ℤ) ^ (5 ^ d.ν + 1) ≤ d.N₂ (b : ℤ) := by
  have hB := d.two_mul_le_B hb
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by linarith [d.two_pow_twelve_le_B hb]
  refine ⟨?_, ?_⟩
  · rw [cap, pow_succ]
    have : (0 : ℤ) ≤ d.B (b : ℤ) ^ 5 ^ d.ν := pow_nonneg (by linarith) _
    nlinarith
  · rw [N₂, top]
    refine pow_le_pow_right₀ hB1 ?_
    have := Nat.one_le_pow d.ν 5 (by norm_num)
    rw [pow_succ]
    omega

/-- Initial condition of Lemma 2.25: `N ≥ 8`. -/
theorem eight_le_N {b : ℕ} (hb : 1 ≤ b) : 8 ≤ d.N (b : ℤ) := by
  have hB := d.two_pow_twelve_le_B hb
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by linarith
  have h1 : d.B (b : ℤ) ≤ d.B (b : ℤ) ^ d.len := le_self_pow₀ hB1 (by unfold len; omega)
  have h2 : (1 : ℤ) ≤ d.B (b : ℤ) ^ d.top := one_le_pow₀ hB1
  rw [N, N₁, N₂]
  nlinarith

/-- Initial condition of Lemma 2.25: `N ≥ b`. -/
theorem le_N {b : ℕ} (hb : 1 ≤ b) : (b : ℤ) ≤ d.N (b : ℤ) := by
  have hB := d.two_mul_le_B hb
  have hB1 : (1 : ℤ) ≤ d.B (b : ℤ) := by linarith [d.two_pow_twelve_le_B hb]
  have h1 : d.B (b : ℤ) ≤ d.B (b : ℤ) ^ d.len := le_self_pow₀ hB1 (by unfold len; omega)
  have h2 : (1 : ℤ) ≤ d.B (b : ℤ) ^ d.top := one_le_pow₀ hB1
  have hb0 : (0 : ℤ) ≤ b := by positivity
  rw [N, N₁, N₂]
  nlinarith

/-- `R ≥ N` (so the initial conditions `R ≥ 8`, `R ≥ b` of Lemma 2.25 hold), for `b ≥ 1` and all
`x, g ≥ 0`. -/
theorem N_le_R (x g : ℕ) {b : ℕ} (hb : 1 ≤ b) : d.N (b : ℤ) ≤ d.R (x : ℤ) b g := by
  have hS1 := d.S₁_pos x g hb
  have hN8 := d.eight_le_N hb
  have hT1 := (d.T₁_nonneg_lt hb).1
  have hM1 := (d.M₁_nonneg_lt hb).1
  have hB0 := d.B_nonneg (b : ℤ)
  have hN₁ : 0 ≤ d.N₁ (b : ℤ) := by
    unfold N₁
    exact mul_nonneg (by norm_num) (pow_nonneg hB0 _)
  have hg0 : (0 : ℤ) ≤ g := by positivity
  have hS : 0 ≤ d.S (x : ℤ) (b : ℤ) (g : ℤ) := by
    unfold S
    have := mul_nonneg hg0 hN₁
    linarith
  have hT : 0 ≤ d.T (b : ℤ) := by
    unfold T
    have := mul_nonneg hM1 hN₁
    linarith
  have hN2 : 0 ≤ d.N (b : ℤ) ^ 2 - 1 := by nlinarith
  have hN3 : d.N (b : ℤ) ≤ d.N (b : ℤ) ^ 2 - 1 := by nlinarith
  have h1 : 0 ≤ d.S (x : ℤ) (b : ℤ) (g : ℤ) * (d.N (b : ℤ) ^ 2 - d.N (b : ℤ)) :=
    mul_nonneg hS (by nlinarith)
  have h2 : d.N (b : ℤ) ≤ (d.T (b : ℤ) + 1) * (d.N (b : ℤ) ^ 2 - 1) := by
    nlinarith [mul_nonneg hT hN2]
  unfold R
  linarith

end Setup

end Mrdp.Jones.NineUnknowns
