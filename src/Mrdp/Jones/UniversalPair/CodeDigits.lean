/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mrdp.Data.Nat.Digits.BaseChange
public import Mrdp.Jones.UniversalPair.CodePoly

/-!
# Jones's universal pair: the base-`B` numbers `l`, `e` and the code `g`

For a `Mrdp.Jones.UniversalPair.Setup`, this file identifies the numbers `l`, `e` and `g` of
Jones (1982), §4 (4.4)–(4.8) and §5 (D6)–(D14), p. 569:
* `Setup.lSum B = ∑_{i=1}^ν B ^ 5 ^ i` is the reading (4.5) of `u` in base `B`;
* `Setup.eSum B = ∑* (z + P_α) B ^ (B₁ - e(α))` is the reading (4.6) of `y` in base `B`;
* `Setup.gSum B f = ∑_{i=1}^ν f_i B ^ 5 ^ i` is the code of `z₁, …, z_ν`.

By Lemma 2.9 (`Nat.eq_sum_mul_pow_iff`), (D9), (D10) and the no-carry condition with the mask
`(B - 2z) λ` force `l = lSum B` and `e = eSum B`; by Lemma 2.7 (`Nat.land_mask_eq_zero_iff`), the
mask `M₁ = Q - 1 - (b - 1) l` of (D11) forces `g = gSum B f` with every `f_i < b`. The file also
splits the concatenated no-carry condition `τ₂(S, T) = 0` of (D16) (Lemma 2.11) and computes
`S₃` of (D15) as a value of `Setup.codeTimesPoly`.
-/

@[expose] public section

open Finset Polynomial

namespace Mrdp.Jones.UniversalPair

/-! ### Concatenation of no-carry conditions (Lemma 2.11) -/

/-- Lemma 2.11 for three blocks, in the orientation of (D16). -/
theorem land_eq_zero_iff₃ {a b s₁ s₂ s₃ t₁ t₂ t₃ : ℕ}
    (hs₁ : s₁ < 2 ^ a) (ht₁ : t₁ < 2 ^ a) (hs₂ : s₂ < 2 ^ b) (ht₂ : t₂ < 2 ^ b) :
    (s₁ + s₂ * 2 ^ a + s₃ * 2 ^ a * 2 ^ b) &&& (t₁ + t₂ * 2 ^ a + t₃ * 2 ^ a * 2 ^ b) = 0 ↔
      s₁ &&& t₁ = 0 ∧ s₂ &&& t₂ = 0 ∧ s₃ &&& t₃ = 0 := by
  have e₁ : s₁ + s₂ * 2 ^ a + s₃ * 2 ^ a * 2 ^ b = s₁ + 2 ^ a * (s₂ + 2 ^ b * s₃) := by ring
  have e₂ : t₁ + t₂ * 2 ^ a + t₃ * 2 ^ a * 2 ^ b = t₁ + 2 ^ a * (t₂ + 2 ^ b * t₃) := by ring
  rw [e₁, e₂, Nat.land_add_two_pow_mul_eq_zero_iff hs₁ ht₁,
    Nat.land_add_two_pow_mul_eq_zero_iff hs₂ ht₂]

/-- Lemma 2.10 in the orientation of (D14): `τ₂(l + e Q, m + m Q) = 0` splits. -/
theorem land_eq_zero_iff₂ {a l e m : ℕ} (hl : l < 2 ^ a) (hm : m < 2 ^ a) :
    (l + e * 2 ^ a) &&& (m + m * 2 ^ a) = 0 ↔ l &&& m = 0 ∧ e &&& m = 0 := by
  rw [mul_comm e, mul_comm m (2 ^ a), Nat.land_add_two_pow_mul_eq_zero_iff hl hm]

namespace Setup

variable (d : Setup)

/-! ### The numbers `l`, `e`, `g` -/

/-- The reading `l = ∑_{i=1}^ν B ^ 5 ^ i` of `u` in base `B` ((4.5)). -/
def lSum (B : ℕ) : ℕ := ∑ k : Fin d.ν, B ^ 5 ^ ((k : ℕ) + 1)

/-- The reading `e = ∑* (z + P_α) B ^ (B₁ - e(α))` of `y` in base `B` ((4.6)). -/
def eSum (B : ℕ) : ℕ := ∑ α ∈ univ.piAntidiag 4, d.digit α * B ^ (d.B₁ - d.expo α)

/-- The code `g = ∑_{i=1}^ν f_i B ^ 5 ^ i` of `f₁, …, f_ν` ((3.7) without the terms `1 + xB`). -/
def gSum (B : ℕ) (f : Fin d.ν → ℕ) : ℕ := ∑ k : Fin d.ν, f k * B ^ 5 ^ ((k : ℕ) + 1)

variable {d}

private theorem two_mul_z : 2 * d.z = 2 ^ (d.p + 1) := by
  unfold Setup.z
  rw [pow_succ, mul_comm]

private theorem cast_sub_two_pow {a b : ℕ} (hle : 2 ^ a ≤ 2 ^ b) :
    ((2 ^ b - 2 ^ a : ℕ) : ℤ) = (2 : ℤ) ^ b - 2 ^ a := by
  rw [Nat.cast_sub hle]
  norm_cast

private theorem modEq_of_cast {X Y N t : ℕ} (h : (Y : ℤ) = X + t * (N : ℤ)) : Y ≡ X [MOD N] := by
  rw [Nat.modEq_iff_dvd]
  exact ⟨-(t : ℤ), by rw [h]; ring⟩

private theorem exists_cast_of_modEq {X Y N : ℕ} (hXY : X ≤ Y) (h : Y ≡ X [MOD N]) :
    ∃ t : ℕ, (Y : ℤ) = X + t * (N : ℤ) := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hXY).mp h.symm
  refine ⟨t, ?_⟩
  have h' : ((Y - X : ℕ) : ℤ) = ((N * t : ℕ) : ℤ) := by rw [ht]
  rw [Nat.cast_sub hXY] at h'
  push_cast at h'
  linarith

/-- **Lemma 2.9 for `l`** (sufficiency, (D9) and (D14)): `l = ∑_{i=1}^ν B ^ 5 ^ i`. -/
theorem eq_lSum_of {q B l t : ℕ} (hB : B = 2 ^ q)
    (hBz : (2 * d.z) ^ (d.B₁ + 1) + 2 * d.z ≤ B) (hl : l < 2 * d.z * B ^ d.B₁)
    (ht : (l : ℤ) = d.u + t * ((B : ℤ) - 2 * d.z))
    (hland : l &&& ∑ j ∈ range d.B₁, (B - 2 * d.z) * B ^ j = 0) : l = d.lSum B := by
  subst hB
  rw [two_mul_z] at hBz hl hland
  have hle : 2 ^ (d.p + 1) ≤ 2 ^ q := le_trans (Nat.le_add_left _ _) hBz
  have hz2 : (2 : ℤ) * d.z = 2 ^ (d.p + 1) := by exact_mod_cast (two_mul_z (d := d))
  have hsum : ∑ k : Fin d.ν, (2 ^ (d.p + 1)) ^ 5 ^ ((k : ℕ) + 1) = d.u := by
    unfold Setup.u
    rw [two_mul_z]
  have hinj : Set.InjOn (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)) (univ : Finset (Fin d.ν)) := by
    intro a _ b _ h
    have h' := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h
    exact Fin.ext (by omega)
  have h1 : ∀ i ∈ (univ : Finset (Fin d.ν)),
      (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)) i ≤ d.B₁ := by
    intro i _
    have := i.isLt
    change 5 ^ ((i : ℕ) + 1) ≤ 5 ^ (d.ν + 1)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : ∀ i ∈ (univ : Finset (Fin d.ν)), (fun _ : Fin d.ν => 1) i < 2 ^ (d.p + 1) := by
    intro i _
    exact Nat.one_lt_two_pow (by omega)
  have hkey := @Nat.eq_sum_mul_pow_iff (d.p + 1) q d.B₁ d.B₁ _
    (univ : Finset (Fin d.ν))
    (fun k => 5 ^ ((k : ℕ) + 1))
    (fun _ => 1) l hinj h1 h2 (le_refl _) hBz
  simp only [one_mul] at hkey
  rw [hsum] at hkey
  unfold Setup.lSum
  refine hkey.mpr ⟨modEq_of_cast (t := t) ?_, hl, hland⟩
  rw [cast_sub_two_pow hle]
  have h3 := ht
  push_cast at h3
  rw [hz2] at h3
  linarith

/-- **Lemma 2.9 for `l`** (necessity): `lSum B` satisfies (D9) and the no-carry condition. -/
theorem lSum_spec {q B : ℕ} (hB : B = 2 ^ q)
    (hBz : (2 * d.z) ^ (d.B₁ + 1) + 2 * d.z ≤ B) :
    (∃ t : ℕ, (d.lSum B : ℤ) = d.u + t * ((B : ℤ) - 2 * d.z)) ∧
      d.lSum B &&& ∑ j ∈ range d.B₁, (B - 2 * d.z) * B ^ j = 0 := by
  subst hB
  rw [two_mul_z] at hBz
  have hle : 2 ^ (d.p + 1) ≤ 2 ^ q := le_trans (Nat.le_add_left _ _) hBz
  have hz2 : (2 : ℤ) * d.z = 2 ^ (d.p + 1) := by exact_mod_cast (two_mul_z (d := d))
  have hsum : ∑ k : Fin d.ν, (2 ^ (d.p + 1)) ^ 5 ^ ((k : ℕ) + 1) = d.u := by
    unfold Setup.u
    rw [two_mul_z]
  have hinj : Set.InjOn (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)) (univ : Finset (Fin d.ν)) := by
    intro a _ b _ h
    have h' := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h
    exact Fin.ext (by omega)
  have h1 : ∀ i ∈ (univ : Finset (Fin d.ν)),
      (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)) i ≤ d.B₁ := by
    intro i _
    have := i.isLt
    change 5 ^ ((i : ℕ) + 1) ≤ 5 ^ (d.ν + 1)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : ∀ i ∈ (univ : Finset (Fin d.ν)), (fun _ : Fin d.ν => 1) i < 2 ^ (d.p + 1) := by
    intro i _
    exact Nat.one_lt_two_pow (by omega)
  have hkey := @Nat.eq_sum_mul_pow_iff (d.p + 1) q d.B₁ d.B₁ _
    (univ : Finset (Fin d.ν))
    (fun k => 5 ^ ((k : ℕ) + 1))
    (fun _ => 1) (d.lSum (2 ^ q)) hinj h1 h2 (le_refl _) hBz
  simp only [one_mul] at hkey
  rw [hsum] at hkey
  have hY : d.lSum (2 ^ q) = ∑ i : Fin d.ν, (2 ^ q) ^ 5 ^ ((i : ℕ) + 1) := rfl
  obtain ⟨hcong, -, hland⟩ := hkey.mp hY
  have hzB : 2 * d.z ≤ 2 ^ q := by
    rw [two_mul_z]
    exact hle
  have hle_u : d.u ≤ d.lSum (2 ^ q) := by
    unfold Setup.u Setup.lSum
    exact Finset.sum_le_sum fun k _ => Nat.pow_le_pow_left hzB _
  obtain ⟨t, ht⟩ := exists_cast_of_modEq hle_u hcong
  rw [cast_sub_two_pow hle] at ht
  refine ⟨⟨t, ?_⟩, ?_⟩
  · push_cast at ht ⊢
    rw [hz2]
    linarith
  · rw [two_mul_z]
    exact hland

/-- **Lemma 2.9 for `e`** (sufficiency, (D10) and (D14)): `e = ∑* (z + P_α) B ^ (B₁ - e(α))`. -/
theorem eq_eSum_of {q B e m : ℕ}
    (hB : B = 2 ^ q) (hBz : (2 * d.z) ^ (d.B₁ + 1) + 2 * d.z ≤ B) (he : e < 2 * d.z * B ^ d.B₁)
    (hm : (e : ℤ) = d.y + m * ((B : ℤ) - 2 * d.z))
    (hland : e &&& ∑ j ∈ range d.B₁, (B - 2 * d.z) * B ^ j = 0) : e = d.eSum B := by
  subst hB
  rw [two_mul_z] at hBz he hland
  have hle : 2 ^ (d.p + 1) ≤ 2 ^ q := le_trans (Nat.le_add_left _ _) hBz
  have hz2 : (2 : ℤ) * d.z = 2 ^ (d.p + 1) := by exact_mod_cast (two_mul_z (d := d))
  have hsumy : ∑ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      d.digit α * (2 ^ (d.p + 1)) ^ (d.B₁ - d.expo α) = d.y := by
    unfold Setup.y
    rw [two_mul_z]
  have h2 : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      (fun α => d.digit α) α < 2 ^ (d.p + 1) := by
    intro α hα
    have := d.digit_add_two_le hα
    rw [two_mul_z] at this
    change d.digit α < 2 ^ (d.p + 1)
    omega
  have hkey := @Nat.eq_sum_mul_pow_iff (d.p + 1) q d.B₁ d.B₁ _
    (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ))
    (fun α => d.B₁ - d.expo α) (fun α => d.digit α) e (d.injOn_B₁_sub_expo)
    (fun α _ => Nat.sub_le _ _) h2 (le_refl _) hBz
  beta_reduce at hkey
  rw [hsumy] at hkey
  refine hkey.mpr ⟨modEq_of_cast (t := m) ?_, he, hland⟩
  rw [cast_sub_two_pow hle]
  have h3 := hm
  push_cast at h3
  rw [hz2] at h3
  linarith

/-- **Lemma 2.9 for `e`** (necessity): `eSum B` satisfies (D10) and the no-carry condition. -/
theorem eSum_spec {q B : ℕ}
    (hB : B = 2 ^ q) (hBz : (2 * d.z) ^ (d.B₁ + 1) + 2 * d.z ≤ B) :
    (∃ m : ℕ, (d.eSum B : ℤ) = d.y + m * ((B : ℤ) - 2 * d.z)) ∧
      d.eSum B &&& ∑ j ∈ range d.B₁, (B - 2 * d.z) * B ^ j = 0 := by
  subst hB
  rw [two_mul_z] at hBz
  have hle : 2 ^ (d.p + 1) ≤ 2 ^ q := le_trans (Nat.le_add_left _ _) hBz
  have hz2 : (2 : ℤ) * d.z = 2 ^ (d.p + 1) := by exact_mod_cast (two_mul_z (d := d))
  have hsumy : ∑ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      d.digit α * (2 ^ (d.p + 1)) ^ (d.B₁ - d.expo α) = d.y := by
    unfold Setup.y
    rw [two_mul_z]
  have h2 : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      (fun α => d.digit α) α < 2 ^ (d.p + 1) := by
    intro α hα
    have := d.digit_add_two_le hα
    rw [two_mul_z] at this
    change d.digit α < 2 ^ (d.p + 1)
    omega
  have hkey := @Nat.eq_sum_mul_pow_iff (d.p + 1) q d.B₁ d.B₁ _
    (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ))
    (fun α => d.B₁ - d.expo α) (fun α => d.digit α) (d.eSum (2 ^ q)) (d.injOn_B₁_sub_expo)
    (fun α _ => Nat.sub_le _ _) h2 (le_refl _) hBz
  beta_reduce at hkey
  rw [hsumy] at hkey
  obtain ⟨hcong, -, hland⟩ := hkey.mp rfl
  have hzB : 2 * d.z ≤ 2 ^ q := by
    rw [two_mul_z]
    exact hle
  have hle_y : d.y ≤ d.eSum (2 ^ q) := by
    unfold Setup.y Setup.eSum
    exact Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hzB _)
  obtain ⟨m, hm⟩ := exists_cast_of_modEq hle_y hcong
  rw [cast_sub_two_pow hle] at hm
  refine ⟨⟨m, ?_⟩, ?_⟩
  · push_cast at hm ⊢
    rw [hz2]
    linarith
  · rw [two_mul_z]
    exact hland

/-- Injectivity of `k ↦ 5 ^ (k + 1)` on `Fin ν`. -/
private theorem exp_inj {k k' : Fin d.ν} (h : 5 ^ ((k : ℕ) + 1) = 5 ^ ((k' : ℕ) + 1)) : k = k' :=
  Fin.ext (by have := Nat.pow_right_injective (by norm_num : 2 ≤ 5) h; omega)

/-- Summing over the image of `k ↦ 5 ^ (k + 1)` is summing over `Fin ν`. -/
private theorem sum_image_exp (F : ℕ → ℕ) :
    ∑ j ∈ univ.image (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)), F j =
      ∑ k : Fin d.ν, F (5 ^ ((k : ℕ) + 1)) :=
  Finset.sum_image (fun _ _ _ _ h => exp_inj h)

/-- The image of `k ↦ 5 ^ (k + 1)` lies below `B₁`. -/
private theorem exp_image_subset :
    univ.image (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)) ⊆ range d.B₁ := by
  intro j hj
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
  have := k.isLt
  rw [Finset.mem_range]
  change 5 ^ ((k : ℕ) + 1) < 5 ^ (d.ν + 1)
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The code `gSum B f` is less than `B ^ B₁` when every `f_i < B`. -/
theorem gSum_lt {B : ℕ} (f : Fin d.ν → ℕ) (hf : ∀ k, f k < B) : d.gSum B f < B ^ d.B₁ := by
  have h1 : 1 ≤ B := lt_of_le_of_lt (Nat.zero_le _) (hf ⟨0, d.one_le_ν⟩)
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  have hle : d.gSum (B' + 1) f ≤ ∑ j ∈ range d.B₁, B' * (B' + 1) ^ j := by
    calc d.gSum (B' + 1) f = ∑ k : Fin d.ν, f k * (B' + 1) ^ (5 ^ ((k : ℕ) + 1)) := rfl
      _ ≤ ∑ k : Fin d.ν, B' * (B' + 1) ^ (5 ^ ((k : ℕ) + 1)) := by
          apply Finset.sum_le_sum
          intro k _
          apply Nat.mul_le_mul_right
          have := hf k
          omega
      _ = ∑ j ∈ univ.image (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)), B' * (B' + 1) ^ j :=
          (sum_image_exp (fun j => B' * (B' + 1) ^ j)).symm
      _ ≤ ∑ j ∈ range d.B₁, B' * (B' + 1) ^ j :=
          Finset.sum_le_sum_of_subset exp_image_subset
  have : ∑ j ∈ range d.B₁, B' * (B' + 1) ^ j + 1 = (B' + 1) ^ d.B₁ := by
    rw [← Finset.mul_sum, mul_comm, geom_sum_mul_add]
  omega

/-- **The mask `M₁`** (Lemma 2.7, (D11), (D13)): `τ₂(g, M₁) = 0` with `g < B ^ B₁` forces
`g = ∑_{i=1}^ν f_i B ^ 5 ^ i` with every `f_i < b`. -/
theorem exists_eq_gSum_of {q r B b g : ℕ} (hB : B = 2 ^ q) (hb : b = 2 ^ r)
    (hrq : r ≤ q) (hg : g < B ^ d.B₁)
    (hland : g &&& (B ^ d.B₁ - 1 - (b - 1) * d.lSum B) = 0) :
    ∃ f : Fin d.ν → ℕ, (∀ k, f k < b) ∧ g = d.gSum B f := by
  subst hB hb
  have hS : d.lSum (2 ^ q) = ∑ j ∈ univ.image (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)), (2 ^ q) ^ j :=
    (sum_image_exp (fun j => (2 ^ q) ^ j)).symm
  rw [hS] at hland
  obtain ⟨f', hf', hgf⟩ := (Nat.land_mask_eq_zero_iff hrq exp_image_subset hg).mp hland
  refine ⟨fun k => f' (5 ^ ((k : ℕ) + 1)), fun k => hf' _, ?_⟩
  exact hgf.trans (sum_image_exp (fun j => f' j * (2 ^ q) ^ j))

/-- **The mask `M₁`** (necessity): a code `gSum B f` with every `f_i < b` passes the mask. -/
theorem land_gSum_eq_zero {q r B b : ℕ} (hB : B = 2 ^ q) (hb : b = 2 ^ r)
    (hrq : r ≤ q) (f : Fin d.ν → ℕ) (hf : ∀ k, f k < b) :
    d.gSum B f &&& (B ^ d.B₁ - 1 - (b - 1) * d.lSum B) = 0 := by
  subst hB hb
  have hS : d.lSum (2 ^ q) = ∑ j ∈ univ.image (fun k : Fin d.ν => 5 ^ ((k : ℕ) + 1)), (2 ^ q) ^ j :=
    (sum_image_exp (fun j => (2 ^ q) ^ j)).symm
  rw [hS]
  have hfq : ∀ k, f k < 2 ^ q := fun k =>
    lt_of_lt_of_le (hf k) (Nat.pow_le_pow_right (by norm_num) hrq)
  have hFval : ∀ k : Fin d.ν,
      (∑ k' : Fin d.ν, if 5 ^ ((k' : ℕ) + 1) = 5 ^ ((k : ℕ) + 1) then f k' else 0) = f k := by
    intro k
    rw [Finset.sum_eq_single k]
    · exact ite_eq_left rfl
    · intro b _ hb
      exact ite_eq_right (fun h => hb (exp_inj h))
    · intro h
      exact absurd (Finset.mem_univ k) h
  refine (Nat.land_mask_eq_zero_iff hrq exp_image_subset (gSum_lt f hfq)).mpr
    ⟨fun j => ∑ k : Fin d.ν, if 5 ^ ((k : ℕ) + 1) = j then f k else 0, ?_, ?_⟩
  · intro j
    by_cases h : ∃ k0 : Fin d.ν, 5 ^ ((k0 : ℕ) + 1) = j
    · obtain ⟨k0, rfl⟩ := h
      dsimp only
      rw [hFval k0]
      exact hf k0
    · dsimp only
      rw [Finset.sum_eq_zero (fun k _ => ite_eq_right (fun h' => h ⟨k, h'⟩))]
      positivity
  · refine Eq.trans ?_ (sum_image_exp (fun j =>
      (∑ k : Fin d.ν, if 5 ^ ((k : ℕ) + 1) = j then f k else 0) * (2 ^ q) ^ j)).symm
    unfold gSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hFval k]

/-- The full code: `1 + x B + gSum B f = 1 + ∑_{k=0}^ν z_k B ^ 5 ^ k` with `z = (x, f)`. -/
theorem one_add_mul_add_gSum (B x : ℕ) (f : Fin d.ν → ℕ) :
    1 + x * B + d.gSum B f =
      1 + ∑ k : Fin (d.ν + 1), (Fin.cons x f : Fin (d.ν + 1) → ℕ) k * B ^ 5 ^ (k : ℕ) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero, pow_zero, pow_one]
  unfold gSum
  ring

/-- The tuple `(x, f₁, …, f_ν)`, cast to `ℤ`. -/
theorem cast_cons (x : ℕ) (f : Fin d.ν → ℕ) :
    (fun k => ((Fin.cons x f : Fin (d.ν + 1) → ℕ) k : ℤ)) =
      Fin.cons (x : ℤ) fun i => (f i : ℤ) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp

/-- **`S₃` of (D15) as a value of `codeTimesPoly`**: if `c` is the code of `zs`, `e = eSum B`,
`λ = ∑_{j < B₁} B ^ j` and `Q = B ^ B₁`, then
`-2 c ^ 4 (z (λ + Q) - e) + B λ (1 + Q) = 2 (-c ^ 4 D₀)(B) + B ∑_{i < 2 B₁} B ^ i`. -/
theorem S₃_eq_eval {B lam c e Q : ℕ} (zs : Fin (d.ν + 1) → ℕ)
    (hc : c = 1 + ∑ k : Fin (d.ν + 1), zs k * B ^ 5 ^ (k : ℕ)) (he : e = d.eSum B)
    (hlam : lam = ∑ j ∈ range d.B₁, B ^ j) (hQ : Q = B ^ d.B₁) :
    -2 * (c : ℤ) ^ 4 * (d.z * ((lam : ℤ) + Q) - e) + B * lam * (1 + Q) =
      2 * (d.codeTimesPoly zs).eval (B : ℤ) + B * ∑ i ∈ range (2 * d.B₁), (B : ℤ) ^ i := by
  subst hc he hlam hQ
  unfold eSum
  have h2 : ∑ i ∈ range (2 * d.B₁), (B : ℤ) ^ i =
      (∑ j ∈ range d.B₁, (B : ℤ) ^ j) * (1 + (B : ℤ) ^ d.B₁) := by
    rw [two_mul, Finset.sum_range_add, mul_add, mul_one, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => by ring)
  unfold codeTimesPoly
  rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_codePoly, eval_negD₀Poly,
    Finset.sum_range_succ, h2]
  push_cast
  ring

end Setup

end Mrdp.Jones.UniversalPair
