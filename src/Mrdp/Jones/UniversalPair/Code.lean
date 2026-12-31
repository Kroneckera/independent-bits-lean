/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Data.Nat.Choose.Kummer
public import Mrdp.Jones.UniversalPair.CodeBounds

/-!
# Jones's universal pair: the code part (D1)–(D18) of §5

For a `Mrdp.Jones.UniversalPair.Setup` (a representation `P(x, z₁, …, z_ν)` of degree at most
`4`), this file proves the first half of Jones (1982), §5, p. 568–570: for every `x`,
`P(x, z₁, …, z_ν) = 0` has a solution in natural numbers if and only if the code part
`Setup.CodePart` of the system has a solution in which `b` is a power of `2`, `Q = B ^ B₁` and
`N ^ 2 ∣ C(2R, R)` (`Setup.exists_eval_eq_zero_iff`).

The core is `Setup.CodePart.sq_dvd_iff`: under (D1)–(D18) with `b = 2 ^ r` and `Q = B ^ B₁`, the
condition `N ^ 2 ∣ C(2R, R)` holds if and only if `l` and `e` are the base-`B` readings of `u` and
`y`, `g` is the code of numbers `f_i < b`, and `P(x, f) = 0`. Its proof follows Jones: by
Lemma 2.16 (`Nat.land_eq_zero_iff_sq_dvd_centralBinom`) the divisibility is `τ₂(S, T) = 0`, which
splits by Lemma 2.11 into the three no-carry conditions of (D13)–(D15); Lemma 2.9 decides the
first two, Lemma 2.7 the mask of (D11), and the digit lemma 2.8 the third.
-/

@[expose] public section

open Finset

namespace Mrdp.Jones.UniversalPair

namespace Setup

variable (d : Setup) (x : ℕ) (v : Sol)

/-- The size conditions (D1), (D2), (D6), (D7) and (D8) of Jones's §5 (with `λ > 0`). -/
def Sizes : Prop :=
  0 < v.ε ∧ 0 < v.lam ∧ v.B = 2 * v.b x ^ 4 * (2 * d.z) ^ (d.B₁ + 1) ∧
    v.c = 1 + x * v.B + v.g ∧
    v.e + 2 * d.z * v.b x * v.l + 2 * d.z * v.B * v.c ^ 4 < 2 * d.z * v.Q

/-- The mask `(B - 2z) λ` of (D14); when `λ = ∑_{j < B₁} B ^ j` its base-`B` digits are `B - 2z`. -/
def mask : ℕ := (v.B - 2 * d.z) * v.lam

/-- The completion of a candidate by (D16)–(D18): `S`, `T`, `N` and `R` are computed from the other
unknowns (with `S₃` and `M₁` truncated at `0`). -/
def fill : Sol :=
  let S := v.g + v.S₂ * v.Q + (d.S₃ v).toNat * v.Q * d.N₂ v
  let T := (v.M₁ x).toNat + (d.mask v + d.mask v * v.Q) * v.Q + (v.B - 2) * v.Q * v.Q * d.N₂ v
  let N := v.Q * d.N₂ v * v.N₃
  { v with S := S, T := T, N := N, R := S * (N ^ 2 - N) + (T + 1) * (N ^ 2 - 1) }

/-- The intended solution of (D1)–(D15) for `x`, a bound `b = 2 ^ r` and `f₁, …, f_ν`, before the
completion `fill`; `t` and `m` are the quotients of (D9) and (D10). The unknowns of the Pell part
are `0`. -/
def codeSol₀ (r t m : ℕ) (f : Fin d.ν → ℕ) : Sol :=
  let B := 2 * (2 ^ r) ^ 4 * (2 * d.z) ^ (d.B₁ + 1)
  { B := B, C₁ := 0, D := 0, D₁ := 0, E := 0, F := 0, G := 0, H := 0, I := 0, K := 0, M := 0,
    N := 0, P := 0, R := 0, S := 0, T := 0, U := 0, Y := 0,
    c := 1 + x * B + d.gSum B f, e := d.eSum B, g := d.gSum B f, h := 0, i := 0, j := 0,
    l := d.lSum B, m := m, o := 0, s := 0, t := t, w := 0, α := 0, Δ := 0, γ := 0,
    lam := ∑ j ∈ range d.B₁, B ^ j, φ := 0, ε := 2 ^ r - x }

variable {d x v}

/-- The size conditions are the first five conditions of the code part. -/
theorem CodePart.sizes (h : d.CodePart x v) : d.Sizes x v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The condition (D9) of the code part. -/
theorem CodePart.D9 (h : d.CodePart x v) : (v.l : ℤ) = d.u + v.t * ((v.B : ℤ) - 2 * d.z) :=
  h.2.2.2.2.2.1

/-- The condition (D10) of the code part. -/
theorem CodePart.D10 (h : d.CodePart x v) : (v.e : ℤ) = d.y + v.m * ((v.B : ℤ) - 2 * d.z) :=
  h.2.2.2.2.2.2.1

/-- The condition (D17) of the code part. -/
theorem CodePart.N_eq (h : d.CodePart x v) : v.N = v.Q * d.N₂ v * v.N₃ :=
  h.2.2.2.2.2.2.2.2.2.1

/-- The cast of the natural-number form of (D18). -/
theorem cast_R_eq (S T N : ℕ) (hN : 1 ≤ N) :
    ((S * (N ^ 2 - N) + (T + 1) * (N ^ 2 - 1) : ℕ) : ℤ) =
      S * ((N : ℤ) ^ 2 - N) + (T + 1) * ((N : ℤ) ^ 2 - 1) := by
  push_cast [Nat.cast_sub (Nat.le_self_pow two_ne_zero N), Nat.cast_sub (Nat.one_le_pow _ _ hN)]
  ring

/-! ### Consequences of the size conditions -/

private theorem Sizes.x_lt_b (h : d.Sizes x v) : x < v.b x := by
  have := h.1
  unfold Sol.b
  omega

/-- (D2) makes `B` large: it exceeds `(2z) ^ (B₁ + 1)`, `4z` and `b`. -/
theorem Sizes.le_B (h : d.Sizes x v) :
    (2 * d.z) ^ (d.B₁ + 1) + 2 * d.z ≤ v.B ∧ 4 * d.z ≤ v.B ∧ v.b x ≤ v.B := by
  have hb : 0 < v.b x := by have := h.1; unfold Sol.b; omega
  have hK : 1 ≤ d.B₁ := by have := d.twentyfive_le_B₁; omega
  exact le_of_D2 d.two_le_z hb hK h.2.2.1

/-- (D7): `λ < Q`, `B ≤ Q ≤ B λ < 2Q`. -/
theorem Sizes.Q_facts (h : d.Sizes x v) :
    v.lam < v.Q ∧ v.B ≤ v.Q ∧ v.Q ≤ v.B * v.lam ∧ v.B * v.lam < 2 * v.Q := by
  have hB : 2 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  exact UniversalPair.Q_facts hB h.2.1 rfl

private theorem Sizes.lt_Q (h : d.Sizes x v) :
    v.e < 2 * d.z * v.Q ∧ v.b x * v.l < v.Q ∧ v.B * v.c ^ 4 < v.Q ∧ v.l < v.Q ∧ v.g < v.Q := by
  have hz : 0 < d.z := by have := d.two_le_z; omega
  obtain ⟨he, hbl, hBc⟩ := lt_of_D8 h.2.2.2.2
  have hb : 1 ≤ v.b x := by have := h.1; unfold Sol.b; omega
  have hB : 1 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  refine ⟨he, hbl, hBc, ?_, g_lt_of hB h.2.2.2.1 hBc⟩
  calc v.l ≤ v.b x * v.l := Nat.le_mul_of_pos_left _ hb
    _ < v.Q := hbl

private theorem Sizes.S₃_mem (h : d.Sizes x v) : 0 ≤ d.S₃ v ∧ d.S₃ v < v.N₃ := by
  obtain ⟨he, -, hBc, -, -⟩ := h.lt_Q
  have := S₃_bounds d.two_le_z h.le_B.2.1 h.2.1 rfl he hBc
  simp only [Setup.S₃, Setup.D₀, Sol.N₃]
  push_cast
  exact this

private theorem Sizes.M₁_mem (h : d.Sizes x v) : 0 ≤ v.M₁ x ∧ v.M₁ x < v.Q := by
  have hb : 0 < v.b x := by have := h.1; unfold Sol.b; omega
  exact M₁_bounds hb h.lt_Q.2.1

private theorem mask_lt_Q : d.mask v < v.Q := by
  exact UniversalPair.mask_lt (by have := d.two_le_z; omega) rfl

private theorem Sizes.T₂_eq (h : d.Sizes x v) :
    d.T₂ v = ((d.mask v + d.mask v * v.Q : ℕ) : ℤ) := by
  have hle : 2 * d.z ≤ v.B := by have := h.le_B.2.1; omega
  simp only [Setup.T₂, Setup.mask]
  push_cast [Nat.cast_sub hle]
  ring

/-- The block `T₂` of (D14) is less than `N₂`. -/
theorem Sizes.T₂_lt (h : d.Sizes x v) : d.mask v + d.mask v * v.Q < d.N₂ v := by
  have hB : 2 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  have := UniversalPair.T₂_lt (B := v.B) (lam := v.lam) d.two_le_z rfl
  simp only [Setup.mask, Setup.N₂]
  calc (v.B - 2 * d.z) * v.lam + (v.B - 2 * d.z) * v.lam * v.Q
      = (v.B - 2 * d.z) * v.lam * (1 + v.Q) := by ring
    _ < 2 * d.z * v.Q ^ 2 := this

private theorem Sizes.T₃_eq (h : d.Sizes x v) : v.T₃ = (((v.B - 2) * v.Q : ℕ) : ℤ) := by
  have hB : 2 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  simp only [Sol.T₃]
  push_cast [Nat.cast_sub hB]
  ring

/-- The block `T₃` of (D15) is less than `N₃`. -/
theorem Sizes.T₃_lt (h : d.Sizes x v) : (v.B - 2) * v.Q < v.N₃ := by
  have hB : 2 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  exact UniversalPair.T₃_lt hB h.Q_facts.2.1

/-- The block `S₂` of (D14) is less than `N₂`. -/
theorem Sizes.S₂_lt (h : d.Sizes x v) : v.S₂ < d.N₂ v := by
  obtain ⟨he, -, -, hl, -⟩ := h.lt_Q
  exact UniversalPair.S₂_lt hl he

/-- With `Q = B ^ B₁`, the mask of (D14) is `∑_{j < B₁} (B - 2z) B ^ j`. -/
theorem Sizes.mask_eq (h : d.Sizes x v) (hQ : v.Q = v.B ^ d.B₁) :
    d.mask v = ∑ j ∈ range d.B₁, (v.B - 2 * d.z) * v.B ^ j := by
  have hB : 2 ≤ v.B := by have := h.le_B.2.1; have := d.two_le_z; omega
  rw [Setup.mask, eq_geom_of_one_add_mul hB hQ, Finset.mul_sum]

/-! ### The concatenated numbers `S`, `T` and `R` -/

private theorem CodePart.S_eq (h : d.CodePart x v) :
    v.S = v.g + v.S₂ * v.Q + (d.S₃ v).toNat * v.Q * d.N₂ v := by
  have h0 := h.sizes.S₃_mem.1
  have hS := h.2.2.2.2.2.2.2.1
  have : (v.S : ℤ) = ((v.g + v.S₂ * v.Q + (d.S₃ v).toNat * v.Q * d.N₂ v : ℕ) : ℤ) := by
    rw [hS]
    push_cast [Int.toNat_of_nonneg h0]
    ring
  exact_mod_cast this

private theorem CodePart.T_eq (h : d.CodePart x v) :
    v.T = (v.M₁ x).toNat + (d.mask v + d.mask v * v.Q) * v.Q + (v.B - 2) * v.Q * v.Q * d.N₂ v := by
  have hs := h.sizes
  have hT := h.2.2.2.2.2.2.2.2.1
  have : (v.T : ℤ) = (((v.M₁ x).toNat + (d.mask v + d.mask v * v.Q) * v.Q +
      (v.B - 2) * v.Q * v.Q * d.N₂ v : ℕ) : ℤ) := by
    rw [hT, hs.T₂_eq, hs.T₃_eq]
    push_cast [Int.toNat_of_nonneg hs.M₁_mem.1]
    ring
  exact_mod_cast this

private theorem CodePart.S_lt (h : d.CodePart x v) : v.S < v.N := by
  have hs := h.sizes
  obtain ⟨h0, h1⟩ := hs.S₃_mem
  have h3 : (d.S₃ v).toNat < v.N₃ := by
    have : ((d.S₃ v).toNat : ℤ) < v.N₃ := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  rw [h.S_eq, h.N_eq]
  exact add_mul_add_mul_lt hs.lt_Q.2.2.2.2 hs.S₂_lt h3

private theorem CodePart.T_lt (h : d.CodePart x v) : v.T < v.N := by
  have hs := h.sizes
  obtain ⟨h0, h1⟩ := hs.M₁_mem
  have h3 : (v.M₁ x).toNat < v.Q := by
    have : ((v.M₁ x).toNat : ℤ) < v.Q := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  rw [h.T_eq, h.N_eq]
  exact add_mul_add_mul_lt h3 hs.T₂_lt hs.T₃_lt

/-- The natural-number form of (D18). -/
theorem CodePart.R_eq (h : d.CodePart x v) :
    v.R = v.S * (v.N ^ 2 - v.N) + (v.T + 1) * (v.N ^ 2 - 1) := by
  have hN : 1 ≤ v.N := by have := h.S_lt; omega
  have hR := h.2.2.2.2.2.2.2.2.2.2
  have : (v.R : ℤ) = ((v.S * (v.N ^ 2 - v.N) + (v.T + 1) * (v.N ^ 2 - 1) : ℕ) : ℤ) := by
    rw [hR, cast_R_eq _ _ _ hN]
  exact_mod_cast this

/-! ### The no-carry conditions -/

/-- (D2) with `b = 2 ^ r`: `B` is a power of `2`. -/
theorem two_pow_eq (r : ℕ) :
    2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) = 2 * (2 ^ r) ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := by
  rw [Setup.z, ← pow_succ', ← pow_mul, ← pow_mul, pow_add, pow_add, pow_one, mul_comm 4 r]

private theorem Sizes.B_eq_two_pow (h : d.Sizes x v) {r : ℕ} (hb : v.b x = 2 ^ r) :
    v.B = 2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) := by
  rw [h.2.2.1, hb, d.two_pow_eq]

/-- **Lemmas 2.16 and 2.11 in (D13)–(D18)**: `N ^ 2 ∣ C(2R, R)` splits into the three no-carry
conditions `τ₂(g, M₁) = 0`, `τ₂(S₂, T₂) = 0` and `τ₂(S₃, T₃) = 0`. -/
theorem CodePart.sq_dvd_iff_land (h : d.CodePart x v) {r : ℕ}
    (hb : v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) :
    v.N ^ 2 ∣ v.R.centralBinom ↔
      v.g &&& (v.M₁ x).toNat = 0 ∧ (v.l &&& d.mask v = 0 ∧ v.e &&& d.mask v = 0) ∧
        (d.S₃ v).toNat &&& ((v.B - 2) * v.Q) = 0 := by
  have hs := h.sizes
  obtain ⟨n, hn⟩ : ∃ n, n = (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) * d.B₁ := ⟨_, rfl⟩
  have hQn : v.Q = 2 ^ n := by rw [hQ, hs.B_eq_two_pow hb, ← pow_mul, hn]
  have hN₂ : d.N₂ v = 2 ^ (d.p + 1 + n * 2) := by
    rw [Setup.N₂, hQn, Setup.z, ← pow_mul, ← pow_succ', ← pow_add]
  have hN₃ : v.N₃ = 2 ^ (3 + n * 2) := by
    rw [Sol.N₃, hQn, ← pow_mul, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]
  have hN : v.N = 2 ^ (n + (d.p + 1 + n * 2) + (3 + n * 2)) := by
    rw [h.N_eq, hQn, hN₂, hN₃, ← pow_add, ← pow_add]
  have hS : v.S < 2 ^ (n + (d.p + 1 + n * 2) + (3 + n * 2)) := hN ▸ h.S_lt
  have hT : v.T < 2 ^ (n + (d.p + 1 + n * 2) + (3 + n * 2)) := hN ▸ h.T_lt
  have hM₁ : (v.M₁ x).toNat < 2 ^ n := by
    have : ((v.M₁ x).toNat : ℤ) < v.Q := by
      rw [Int.toNat_of_nonneg hs.M₁_mem.1]; exact hs.M₁_mem.2
    rw [← hQn]; exact_mod_cast this
  have hg : v.g < 2 ^ n := hQn ▸ hs.lt_Q.2.2.2.2
  have hl : v.l < 2 ^ n := hQn ▸ hs.lt_Q.2.2.2.1
  have hm : d.mask v < 2 ^ n := hQn ▸ mask_lt_Q
  have hS₂ : v.S₂ < 2 ^ (d.p + 1 + n * 2) := hN₂ ▸ hs.S₂_lt
  have hT₂ : d.mask v + d.mask v * v.Q < 2 ^ (d.p + 1 + n * 2) := hN₂ ▸ hs.T₂_lt
  rw [h.R_eq, hN, ← Nat.land_eq_zero_iff_sq_dvd_centralBinom hS hT, h.S_eq, h.T_eq, hN₂]
  rw [hQn] at hT₂ ⊢
  rw [land_eq_zero_iff₃ hg hM₁ hS₂ hT₂, Sol.S₂, hQn, land_eq_zero_iff₂ hl hm]

/-- **Lemma 2.9 in (D9), (D10), (D14)**: the no-carry conditions with the mask `(B - 2z) λ` say
that `l` and `e` are the readings of `u` and `y` in base `B`. -/
theorem CodePart.land_mask_iff (h : d.CodePart x v) {r : ℕ}
    (hb : v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) :
    (v.l &&& d.mask v = 0 ∧ v.e &&& d.mask v = 0) ↔ v.l = d.lSum v.B ∧ v.e = d.eSum v.B := by
  have hs := h.sizes
  obtain ⟨hBz, -, -⟩ := hs.le_B
  have hBq := hs.B_eq_two_pow hb
  obtain ⟨he8, -, -, hlQ, -⟩ := hs.lt_Q
  have hz : 1 ≤ 2 * d.z := by have := d.two_le_z; omega
  have hl2 : v.l < 2 * d.z * v.B ^ d.B₁ :=
    hlQ.trans_le (hQ ▸ Nat.le_mul_of_pos_left _ hz)
  have he2 : v.e < 2 * d.z * v.B ^ d.B₁ := hQ ▸ he8
  rw [hs.mask_eq hQ]
  constructor
  · rintro ⟨hl, he⟩
    exact ⟨eq_lSum_of hBq hBz hl2 h.D9 hl,
      eq_eSum_of hBq hBz he2 h.D10 he⟩
  · rintro ⟨hl, he⟩
    rw [hl, he]
    exact ⟨(lSum_spec hBq hBz).2, (eSum_spec hBq hBz).2⟩

/-- **Lemma 2.7 in (D11), (D13)**: once `l` is the reading of `u`, `τ₂(g, M₁) = 0` says that `g` is
the code of numbers `f_i < b`. -/
theorem CodePart.land_M₁_iff (h : d.CodePart x v) {r : ℕ}
    (hb : v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) (hl : v.l = d.lSum v.B) :
    v.g &&& (v.M₁ x).toNat = 0 ↔
      ∃ f : Fin d.ν → ℕ, (∀ k, f k < v.b x) ∧ v.g = d.gSum v.B f := by
  have hs := h.sizes
  have hBq := hs.B_eq_two_pow hb
  have hrq : r ≤ 1 + 4 * r + (d.p + 1) * (d.B₁ + 1) := by omega
  have hb1 : 1 ≤ v.b x := by have := h.1; unfold Sol.b; omega
  have hbl := hs.lt_Q.2.1
  have h1 : (v.b x - 1) * v.l ≤ v.Q - 1 := by
    have : (v.b x - 1) * v.l ≤ v.b x * v.l := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have h2 : 1 ≤ v.Q := by unfold Sol.Q; omega
  have key : (v.M₁ x).toNat = v.Q - 1 - (v.b x - 1) * v.l := by
    have : ((v.Q - 1 - (v.b x - 1) * v.l : ℕ) : ℤ) = v.M₁ x := by
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub hb1, Sol.M₁]
      push_cast
      ring
    rw [← this, Int.toNat_natCast]
  have hg : v.g < v.B ^ d.B₁ := hQ ▸ hs.lt_Q.2.2.2.2
  rw [key, hl, hQ]
  constructor
  · exact exists_eq_gSum_of hBq hb hrq hg
  · rintro ⟨f, hf, hgf⟩
    rw [hgf]
    exact land_gSum_eq_zero hBq hb hrq f hf

/-- **The digit lemma in (D12), (D15)**: once `e` is the reading of `y` and `g` the code of
`f_i < b`, `τ₂(S₃, T₃) = 0` says that `P(x, f) = 0`. -/
theorem CodePart.land_S₃_iff (h : d.CodePart x v) {r : ℕ}
    (hb : v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) (he : v.e = d.eSum v.B) (f : Fin d.ν → ℕ)
    (hf : ∀ k, f k < v.b x) (hg : v.g = d.gSum v.B f) :
    (d.S₃ v).toNat &&& ((v.B - 2) * v.Q) = 0 ↔
      MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0 := by
  have hs := h.sizes
  have hBq := hs.B_eq_two_pow hb
  have hB2 : 2 ≤ v.B := by have := hs.le_B.2.1; have := d.two_le_z; omega
  have hlam : v.lam = ∑ j ∈ range d.B₁, v.B ^ j := eq_geom_of_one_add_mul hB2 hQ
  have hc : v.c =
      1 + ∑ k : Fin (d.ν + 1), (Fin.cons x f : Fin (d.ν + 1) → ℕ) k * v.B ^ 5 ^ (k : ℕ) := by
    rw [h.2.2.2.1, hg, one_add_mul_add_gSum]
  have hzs : ∀ i, (Fin.cons x f : Fin (d.ν + 1) → ℕ) i < v.b x := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hs.x_lt_b
    · simpa using hf k
  have hs₃ : (((d.S₃ v).toNat : ℕ) : ℤ) =
      2 * (d.codeTimesPoly (Fin.cons x f)).eval (2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1))) +
        2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) * ∑ i ∈ range (2 * d.B₁),
          (2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) : ℤ) ^ i := by
    rw [Int.toNat_of_nonneg hs.S₃_mem.1, Setup.S₃, Setup.D₀,
      d.S₃_eq_eval (Fin.cons x f) hc he hlam hQ, hBq]
    push_cast
    rfl
  have hB' : 2 ^ (1 + 4 * r + (d.p + 1) * (d.B₁ + 1)) =
      2 * v.b x ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := by rw [← hBq]; exact hs.2.2.1
  rw [hQ, hBq, d.land_eq_zero_iff_eval_eq_zero hB' _ hzs _ hs₃,
    cast_cons]

/-- **The code part of Jones's §5** (p. 569–570): under (D1)–(D18) with `b = 2 ^ r` and
`Q = B ^ B₁`, `N ^ 2 ∣ C(2R, R)` holds if and only if `l` and `e` are the base-`B` readings of `u`
and `y`, and `g` is the code of a solution `f_i < b` of `P(x, f) = 0`. -/
theorem CodePart.sq_dvd_iff (h : d.CodePart x v) {r : ℕ}
    (hb : v.b x = 2 ^ r) (hQ : v.Q = v.B ^ d.B₁) :
    v.N ^ 2 ∣ v.R.centralBinom ↔ v.l = d.lSum v.B ∧ v.e = d.eSum v.B ∧
      ∃ f : Fin d.ν → ℕ, (∀ k, f k < v.b x) ∧ v.g = d.gSum v.B f ∧
        MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0 := by
  rw [h.sq_dvd_iff_land hb hQ, h.land_mask_iff hb hQ]
  constructor
  · rintro ⟨hg, ⟨hl, he⟩, hS⟩
    obtain ⟨f, hf, hgf⟩ := (h.land_M₁_iff hb hQ hl).1 hg
    exact ⟨hl, he, f, hf, hgf, (h.land_S₃_iff hb hQ he f hf hgf).1 hS⟩
  · rintro ⟨hl, he, f, hf, hgf, hP⟩
    exact ⟨(h.land_M₁_iff hb hQ hl).2 ⟨f, hf, hgf⟩, ⟨hl, he⟩,
      (h.land_S₃_iff hb hQ he f hf hgf).2 hP⟩

/-! ### The intended solution (necessity) -/

/-- The completion `fill` satisfies (D16)–(D18). -/
theorem Sizes.codePart_fill (h : d.Sizes x v) (hl : (v.l : ℤ) = d.u + v.t * ((v.B : ℤ) - 2 * d.z))
    (he : (v.e : ℤ) = d.y + v.m * ((v.B : ℤ) - 2 * d.z)) : d.CodePart x (d.fill x v) := by
  have h0 := h.S₃_mem.1
  have h1 := h.M₁_mem.1
  have hN : 1 ≤ v.Q * d.N₂ v * v.N₃ := by
    have hQ : 0 < v.Q := by unfold Sol.Q; omega
    have hz : 0 < d.z := by have := d.two_le_z; omega
    unfold Setup.N₂ Sol.N₃
    exact Nat.mul_pos (Nat.mul_pos hQ (Nat.mul_pos (Nat.mul_pos two_pos hz) (pow_pos hQ 2)))
      (Nat.mul_pos (by norm_num) (pow_pos hQ 2))
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hl, he, ?_, ?_, rfl, cast_R_eq _ _ _ hN⟩
  · change ((v.g + v.S₂ * v.Q + (d.S₃ v).toNat * v.Q * d.N₂ v : ℕ) : ℤ) =
      v.g + v.S₂ * v.Q + d.S₃ v * v.Q * d.N₂ v
    push_cast [Int.toNat_of_nonneg h0]
    ring
  · change (((v.M₁ x).toNat + (d.mask v + d.mask v * v.Q) * v.Q +
        (v.B - 2) * v.Q * v.Q * d.N₂ v : ℕ) : ℤ) = v.M₁ x + d.T₂ v * v.Q + v.T₃ * v.Q * d.N₂ v
    rw [h.T₂_eq, h.T₃_eq]
    push_cast [Int.toNat_of_nonneg h1]
    ring

private theorem b_codeSol₀ {r t m : ℕ} {f : Fin d.ν → ℕ} (hx : x < 2 ^ r) :
    (d.codeSol₀ x r t m f).b x = 2 ^ r := by
  change 2 ^ r - x + x = 2 ^ r
  omega

private theorem Q_codeSol₀ {r t m : ℕ} {f : Fin d.ν → ℕ} :
    (d.codeSol₀ x r t m f).Q = (d.codeSol₀ x r t m f).B ^ d.B₁ := by
  have hz : 0 < 2 * d.z := by have := d.two_le_z; omega
  exact one_add_geom_mul_sub_one (Nat.one_le_iff_ne_zero.2 (by positivity)) _

/-- **(D1)–(D8) can be satisfied** (Jones (1982), p. 569). -/
theorem sizes_codeSol₀ {r t m : ℕ} {f : Fin d.ν → ℕ}
    (hx : x < 2 ^ r) (hf : ∀ k, f k < 2 ^ r) : d.Sizes x (d.codeSol₀ x r t m f) := by
  have hz : 0 < 2 * d.z := by have := d.two_le_z; omega
  have hB : 0 < 2 * (2 ^ r) ^ 4 * (2 * d.z) ^ (d.B₁ + 1) := by positivity
  have hK : 0 < d.B₁ := by have := d.twentyfive_le_B₁; omega
  refine ⟨by change 0 < 2 ^ r - x; omega, ?_, ?_, rfl, ?_⟩
  · exact Finset.sum_pos (fun j _ => pow_pos hB j) (Finset.nonempty_range_iff.2 hK.ne')
  · rw [b_codeSol₀ hx]
    rfl
  · rw [b_codeSol₀ hx, Q_codeSol₀]
    exact d.D8_of_code (by positivity) rfl f hx hf

/-- The intended solution satisfies (D1)–(D18), with `b = 2 ^ r` and `Q = B ^ B₁`. -/
theorem exists_codePart {r : ℕ} {f : Fin d.ν → ℕ} (hx : x < 2 ^ r)
    (hf : ∀ k, f k < 2 ^ r) :
    ∃ v : Sol, d.CodePart x v ∧ v.b x = 2 ^ r ∧ v.Q = v.B ^ d.B₁ ∧ v.l = d.lSum v.B ∧
      v.e = d.eSum v.B ∧ v.g = d.gSum v.B f := by
  have hBq := (d.two_pow_eq r).symm
  have hBz := (le_of_D2 d.two_le_z (b := 2 ^ r) (K := d.B₁) (by positivity)
    (by have := d.twentyfive_le_B₁; omega) rfl).1
  obtain ⟨⟨t, ht⟩, -⟩ := lSum_spec hBq hBz
  obtain ⟨⟨m, hm⟩, -⟩ := eSum_spec hBq hBz
  have hs := d.sizes_codeSol₀ (t := t) (m := m) hx hf
  exact ⟨d.fill x (d.codeSol₀ x r t m f), hs.codePart_fill ht hm,
    b_codeSol₀ (t := t) (m := m) (f := f) hx,
    Q_codeSol₀ (x := x) (r := r) (t := t) (m := m) (f := f),
    rfl, rfl, rfl⟩

/-- **The code part of Jones's §5** (p. 568–570): `P(x, z₁, …, z_ν) = 0` has a solution in natural
numbers if and only if (D1)–(D18) have a solution with `b` a power of `2`, `Q = B ^ B₁` and
`N ^ 2 ∣ C(2R, R)`. -/
theorem exists_eval_eq_zero_iff (x : ℕ) :
    (∃ f : Fin d.ν → ℕ, MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0) ↔
      ∃ v : Sol, d.CodePart x v ∧ (∃ r, v.b x = 2 ^ r) ∧ v.Q = v.B ^ d.B₁ ∧
        v.N ^ 2 ∣ v.R.centralBinom := by
  constructor
  · rintro ⟨f, hP⟩
    obtain ⟨v, hv, hb, hQ, hl, he, hg⟩ :=
      d.exists_codePart (x := x) (r := x + ∑ k, f k) (f := f)
        ((Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self)
        (fun k => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
          (Nat.le_add_left _ _) |>.trans_lt Nat.lt_two_pow_self)
    refine ⟨v, hv, ⟨_, hb⟩, hQ, (hv.sq_dvd_iff hb hQ).2 ⟨hl, he, f, ?_, hg, hP⟩⟩
    rw [hb]
    exact fun k => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Nat.le_add_left _ _) |>.trans_lt Nat.lt_two_pow_self
  · rintro ⟨v, hv, ⟨r, hb⟩, hQ, hN⟩
    obtain ⟨-, -, f, -, -, hP⟩ := (hv.sq_dvd_iff hb hQ).1 hN
    exact ⟨f, hP⟩

end Setup

end Mrdp.Jones.UniversalPair
