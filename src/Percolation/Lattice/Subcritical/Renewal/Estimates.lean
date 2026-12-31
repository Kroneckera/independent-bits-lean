/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Lattice.Subcritical.Renewal.Constants

/-!
# The scales of the renewal estimate

Outline: `GUIDE.md` §12.12.

Let `β` be a natural number that bounds `1 / p`, `1 / (1 - p)`, `λ` and `1 / λ`. All scales in the
proof of the renewal estimate are powers of `X = scaleBase d β = 100 d β`:

* the radius `X ^ 3` of the arms in the bound for the volume of a cluster;
* the volume `X ^ (4 d + 1)` that a cluster may have per unit of height;
* the thickness `X ^ 4` of a slab and the number `X ^ (4 d + 6)` of the sites that a cluster may
  have in a slab.

This file proves the numerical inequalities between them. Every bound compares a power `X ^ k` with
an exponential, and `X ^ k ≤ exp (k X)` is enough.
-/

@[expose] public section

namespace Percolation.Lattice

/-- The base `X = 100 d β` of all scales. -/
def scaleBase (d β : ℕ) : ℕ := 100 * d * β

/-- The thickness `X ^ 4` of a slab. -/
def slabHeight (d β : ℕ) : ℕ := scaleBase d β ^ 4

/-- The number `X ^ (4 d + 6)` of the sites that a cluster may have in a slab. -/
def slabVolume (d β : ℕ) : ℕ := scaleBase d β ^ (4 * d + 6)

/-- The scale `200 K L` of the exponential decay of the clusters without a cut: `L` is the thickness
of a slab and `K` the cost of a surgery. -/
def decayScale (d β : ℕ) : ℕ :=
  200 * surgeryCost d β (slabHeight d β) (slabVolume d β) * slabHeight d β

/-- A power of `x ≥ 0` is at most an exponential. -/
theorem _root_.Real.pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : x ^ k ≤ Real.exp (k * x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hx ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)) k

section

variable {d β : ℕ}

/-- The base `X` is at least `400`. -/
theorem le_scaleBase (hd : 1 ≤ d) (hβ : 4 ≤ β) : 400 ≤ scaleBase d β := by
  have := Nat.mul_le_mul hd hβ
  rw [scaleBase, mul_assoc]
  omega

/-- The dimension is small against the base. -/
theorem mul_dim_le_scaleBase (hβ : 4 ≤ β) : 400 * d ≤ scaleBase d β := by
  rw [scaleBase]
  nlinarith

/-- The number `β` is small against the base. -/
theorem mul_beta_le_scaleBase (hd : 1 ≤ d) : 100 * β ≤ scaleBase d β := by
  rw [scaleBase]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The box of radius `2 X ^ 3` has at most `X ^ (4 d)` sites. -/
theorem box_volume_le (hd : 1 ≤ d) (hβ : 4 ≤ β) :
    (4 * scaleBase d β ^ 3 + 1) ^ d ≤ scaleBase d β ^ (4 * d) := by
  have hX := le_scaleBase hd hβ
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ d
  have h : 1 ≤ scaleBase d β ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc 4 * scaleBase d β ^ 3 + 1 ≤ 5 * scaleBase d β ^ 3 := by omega
    _ ≤ scaleBase d β * scaleBase d β ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = scaleBase d β ^ 4 := by ring

/-- The real value of the base `X`. -/
private theorem scaleBase_cast (d β : ℕ) : ((scaleBase d β : ℕ) : ℝ) = 100 * d * β := by
  unfold scaleBase
  push_cast
  ring

/-- Twice a power of the base, plus one, is at most the next power. -/
theorem two_mul_scaleBase_pow_add_one_le (hd : 1 ≤ d) (hβ : 4 ≤ β) (k : ℕ) :
    2 * scaleBase d β ^ k + 1 ≤ scaleBase d β ^ (k + 1) := by
  have hX := le_scaleBase hd hβ
  have h1 : 1 ≤ scaleBase d β ^ k := Nat.one_le_pow _ _ (by omega)
  calc 2 * scaleBase d β ^ k + 1 ≤ 3 * scaleBase d β ^ k := by omega
    _ ≤ scaleBase d β * scaleBase d β ^ k := Nat.mul_le_mul_right _ (by omega)
    _ = scaleBase d β ^ (k + 1) := (pow_succ' _ _).symm

/-- The entropy of an arm: the volumes of the boxes in the bound for the size of a cluster. -/
theorem arm_entropy_le (hd : 1 ≤ d) (hβ : 4 ≤ β) :
    (1 + 4 * (4 * scaleBase d β ^ 3 + 1) ^ d) ^ d * (2 * scaleBase d β ^ 3 + 1) ^ d ≤
      scaleBase d β ^ (10 * d ^ 2) := by
  have hX := le_scaleBase hd hβ
  have h1 : 1 + 4 * (4 * scaleBase d β ^ 3 + 1) ^ d ≤ scaleBase d β ^ (4 * d + 1) := by
    have h2 : 1 ≤ scaleBase d β ^ (4 * d) := Nat.one_le_pow _ _ (by omega)
    calc 1 + 4 * (4 * scaleBase d β ^ 3 + 1) ^ d ≤ 5 * scaleBase d β ^ (4 * d) := by
          have := box_volume_le hd hβ
          omega
      _ ≤ scaleBase d β * scaleBase d β ^ (4 * d) := Nat.mul_le_mul_right _ (by omega)
      _ = scaleBase d β ^ (4 * d + 1) := (pow_succ' _ _).symm
  calc (1 + 4 * (4 * scaleBase d β ^ 3 + 1) ^ d) ^ d * (2 * scaleBase d β ^ 3 + 1) ^ d
      ≤ (scaleBase d β ^ (4 * d + 1)) ^ d * (scaleBase d β ^ 4) ^ d :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 d)
          (Nat.pow_le_pow_left (two_mul_scaleBase_pow_add_one_le hd hβ 3) d)
    _ = scaleBase d β ^ ((4 * d + 1) * d + 4 * d) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ scaleBase d β ^ (10 * d ^ 2) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left d hd])

/-- The radius `X ^ 3` satisfies the hypothesis of `Lattice.law_le_encard_cluster_le`. -/
theorem radius_le_exp (hd : 1 ≤ d) (hβ : 4 ≤ β) {lam : ℝ} (hlam : (β : ℝ)⁻¹ ≤ lam) :
    Real.exp 2 * ((1 + 4 * (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d) ^ d *
      (2 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d) ≤ Real.exp (lam * (scaleBase d β ^ 3 : ℕ)) := by
  have hX : (400 : ℝ) ≤ (scaleBase d β : ℕ) := by exact_mod_cast le_scaleBase hd hβ
  have hentropy : ((1 + 4 * (4 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d) ^ d *
      (2 * (scaleBase d β ^ 3 : ℕ) + 1) ^ d : ℝ) ≤ (scaleBase d β : ℕ) ^ (10 * d ^ 2) := by
    exact_mod_cast arm_entropy_le hd hβ
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast (show 0 < β by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbase : ((scaleBase d β : ℕ) : ℝ) = 100 * d * β := by rw [scaleBase]; push_cast; ring
  refine (mul_le_mul_of_nonneg_left (hentropy.trans (Real.pow_le_exp_mul (by linarith) _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)))
  -- `2 + 10 d² X ≤ 100 d X² = X³ / β`
  have hcube : (β : ℝ)⁻¹ * (scaleBase d β ^ 3 : ℕ) = 100 * d * (scaleBase d β : ℕ) ^ 2 := by
    push_cast
    rw [pow_succ', hbase]
    field_simp
  rw [hcube]
  have hdX : (d : ℝ) ≤ (scaleBase d β : ℕ) := by
    exact_mod_cast (show d ≤ scaleBase d β by have := mul_dim_le_scaleBase (d := d) hβ; omega)
  generalize ((scaleBase d β : ℕ) : ℝ) = x at *
  push_cast
  calc 2 + 10 * (d : ℝ) ^ 2 * x ≤ d * x + 10 * d ^ 2 * x := by
        have := mul_le_mul hd1 hX (by norm_num) (by linarith)
        linarith
    _ = (d * x) * (1 + 10 * d) := by ring
    _ ≤ (d * x) * (100 * x) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
        linarith
    _ = 100 * d * x ^ 2 := by ring

/-- The entropy of the two ends of a crossing is small against its energy: the sum over the steps
between marks times the number of the possible highest points is at most `exp (a L / 20)`. -/
theorem entropy_le_exp (hd : 1 ≤ d) (hβ : 4 ≤ β) {a : ℝ} (ha : ((d : ℝ) * β)⁻¹ ≤ a) :
    (1 + 2 / (a / (20 * (scaleBase d β : ℝ) ^ (4 * d + 1)))) ^ d *
      (2 * (slabVolume d β : ℝ) + 1) ^ d ≤ Real.exp (a * slabHeight d β / 20) := by
  have hX : (400 : ℝ) ≤ (scaleBase d β : ℕ) := by exact_mod_cast le_scaleBase hd hβ
  have hvolume : 2 * (slabVolume d β : ℝ) + 1 ≤ (scaleBase d β : ℕ) ^ (4 * d + 7) := by
    exact_mod_cast two_mul_scaleBase_pow_add_one_le hd hβ (4 * d + 6)
  have hstep : 2 * ((scaleBase d β : ℕ) : ℝ) ^ (4 * d + 2) + 1 ≤
      (scaleBase d β : ℕ) ^ (4 * d + 3) := by
    exact_mod_cast two_mul_scaleBase_pow_add_one_le hd hβ (4 * d + 2)
  have hdβ : (0 : ℝ) < d * β := by exact_mod_cast Nat.mul_pos hd (show 0 < β by omega)
  have ha0 : 0 < a := (inv_pos.2 hdβ).trans_le ha
  -- `a X ≥ 100`
  have haX : 100 ≤ a * (scaleBase d β : ℕ) := calc
    (100 : ℝ) = ((d : ℝ) * β)⁻¹ * (scaleBase d β : ℕ) := by
        rw [scaleBase]
        push_cast
        field_simp
    _ ≤ a * (scaleBase d β : ℕ) := by gcongr
  have hdX : 400 * (d : ℝ) ≤ (scaleBase d β : ℕ) := by
    exact_mod_cast mul_dim_le_scaleBase (d := d) hβ
  have hheight : (slabHeight d β : ℝ) = (scaleBase d β : ℕ) ^ 4 := by
    rw [slabHeight]
    push_cast
    rfl
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [hheight]
  generalize ((scaleBase d β : ℕ) : ℝ) = x at *
  have hx0 : 0 < x := by linarith
  have hfirst : 1 + 2 / (a / (20 * x ^ (4 * d + 1))) ≤ x ^ (4 * d + 3) := by
    refine le_trans ?_ hstep
    have h : 2 / (a / (20 * x ^ (4 * d + 1))) ≤ 2 * x ^ (4 * d + 2) := by
      rw [div_div_eq_mul_div, div_le_iff₀ ha0]
      calc 2 * (20 * x ^ (4 * d + 1)) ≤ 2 * (a * x * x ^ (4 * d + 1)) := by
            gcongr
            linarith
        _ = 2 * x ^ (4 * d + 2) * a := by ring
    linarith
  calc (1 + 2 / (a / (20 * x ^ (4 * d + 1)))) ^ d * (2 * (slabVolume d β : ℝ) + 1) ^ d
      ≤ (x ^ (4 * d + 3)) ^ d * (x ^ (4 * d + 7)) ^ d := by gcongr
    _ = x ^ ((8 * d + 10) * d) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring
    _ ≤ Real.exp (((8 * d + 10) * d : ℕ) * x) := Real.pow_le_exp_mul hx0.le _
    _ ≤ Real.exp (a * x ^ 4 / 20) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        calc (8 * (d : ℝ) + 10) * d * x ≤ (x * x) * x := by
              gcongr
              · linarith
              · linarith
          _ ≤ 100 * x ^ 3 / 20 := by linarith [pow_pos hx0 3]
          _ ≤ a * x * x ^ 3 / 20 := by gcongr
          _ = a * x ^ 4 / 20 := by ring

/-- The number of bonds that one surgery changes is at most `X ^ (4 d² + 12 d + 7)`. -/
theorem surgeryBonds_le (hd : 1 ≤ d) (hβ : 4 ≤ β) :
    surgeryBonds d (slabHeight d β) (slabVolume d β) ≤
      scaleBase d β ^ (4 * d ^ 2 + 12 * d + 7) := by
  have hX := le_scaleBase hd hβ
  have hXd := mul_dim_le_scaleBase (d := d) hβ
  unfold surgeryBonds slabHeight slabVolume
  generalize scaleBase d β = X at *
  have hX0 : 0 < X := by omega
  have hQ1 : X ^ 4 ≤ X ^ (4 * d + 6) := Nat.pow_le_pow_right hX0 (by omega)
  have hQpos : 1 ≤ X ^ (4 * d + 6) := Nat.one_le_pow _ _ hX0
  have hL : X ^ 4 + d * X ^ (4 * d + 6) ≤ (1 + d) * X ^ (4 * d + 6) := by nlinarith
  have hXQ : X * X ^ (4 * d + 6) = X ^ (4 * d + 7) := by ring
  have hc : 2 * d + 3 ≤ X := by omega
  have hS : 2 * (X ^ 4 + d * X ^ (4 * d + 6)) + 1 ≤ X ^ (4 * d + 7) := by
    have h1 : 2 * (X ^ 4 + d * X ^ (4 * d + 6)) + 1 ≤ (2 * d + 3) * X ^ (4 * d + 6) := by
      nlinarith
    have h2 : (2 * d + 3) * X ^ (4 * d + 6) ≤ X * X ^ (4 * d + 6) :=
      Nat.mul_le_mul_right _ hc
    linarith
  have hB : 2 * d * X ^ (4 * d + 6) ≤ X ^ (4 * d + 7) := by
    have h2 : 2 * d ≤ X := by omega
    have h3 : 2 * d * X ^ (4 * d + 6) ≤ X * X ^ (4 * d + 6) := Nat.mul_le_mul_right _ h2
    linarith
  have hpow : (2 * (X ^ 4 + d * X ^ (4 * d + 6)) + 1) ^ d ≤ (X ^ (4 * d + 7)) ^ d :=
    Nat.pow_le_pow_left hS d
  calc 2 * d * X ^ (4 * d + 6) * (2 * (X ^ 4 + d * X ^ (4 * d + 6)) + 1) ^ d
      ≤ X ^ (4 * d + 7) * (X ^ (4 * d + 7)) ^ d := Nat.mul_le_mul hB hpow
    _ = X ^ ((4 * d + 7) + (4 * d + 7) * d) := by ring
    _ ≤ X ^ (4 * d ^ 2 + 12 * d + 7) := Nat.pow_le_pow_right hX0 (by nlinarith)

/-- The decay scale is at least `200 X ^ 4`. -/
theorem le_decayScale (hd : 1 ≤ d) (hβ : 4 ≤ β) : 200 * scaleBase d β ^ 4 ≤ decayScale d β := by
  have hX := le_scaleBase hd hβ
  unfold decayScale slabHeight slabVolume
  have hc : 1 ≤ surgeryCost d β (scaleBase d β ^ 4) (scaleBase d β ^ (4 * d + 6)) := by
    unfold surgeryCost
    exact Nat.one_le_pow _ _ (by omega)
  calc 200 * scaleBase d β ^ 4 = 200 * 1 * scaleBase d β ^ 4 := by ring
    _ ≤ 200 * surgeryCost d β (scaleBase d β ^ 4) (scaleBase d β ^ (4 * d + 6)) *
          scaleBase d β ^ 4 := by gcongr

/-- The decay scale is at most `200 X ^ (b + 4)` with `b` the number of bonds of one surgery. -/
private theorem decayScale_le_pow (hd : 1 ≤ d) (hβ : 4 ≤ β) :
    decayScale d β ≤
      200 * scaleBase d β ^ (surgeryBonds d (slabHeight d β) (slabVolume d β) + 4) := by
  have hX := mul_beta_le_scaleBase (β := β) hd
  have h2 : 2 * β ≤ scaleBase d β := by omega
  unfold decayScale
  rw [surgeryCost_def]
  generalize surgeryBonds d (slabHeight d β) (slabVolume d β) = b
  have hH : slabHeight d β = scaleBase d β ^ 4 := rfl
  rw [hH]
  calc 200 * (2 * β) ^ b * scaleBase d β ^ 4
      ≤ 200 * scaleBase d β ^ b * scaleBase d β ^ 4 := by gcongr
    _ = 200 * scaleBase d β ^ (b + 4) := by ring

/-- The total mass of an exponential on the decay scale is at most
`exp (X ^ (4 d² + 12 d + 10))`. -/
theorem six_mul_pow_decayScale_le (hd : 1 ≤ d) (hβ : 4 ≤ β) :
    6 * (1 + 4 * (d : ℝ) * decayScale d β) ^ d ≤
      Real.exp ((scaleBase d β : ℝ) ^ (4 * d ^ 2 + 12 * d + 10)) := by
  have hX := le_scaleBase hd hβ
  have hXd := mul_dim_le_scaleBase (d := d) hβ
  have hb := surgeryBonds_le hd hβ
  have hD := decayScale_le_pow hd hβ
  generalize surgeryBonds d (slabHeight d β) (slabVolume d β) = b at *
  generalize decayScale d β = D at *
  generalize scaleBase d β = X at *
  have hX0 : 0 < X := by omega
  have hX2 : 800 * d + 1 ≤ X ^ 2 := by nlinarith [Nat.mul_le_mul hXd hX]
  have hA : 1 + 4 * d * D ≤ X ^ (b + 6) := by
    have hY : 1 ≤ X ^ (b + 4) := Nat.one_le_pow _ _ hX0
    calc 1 + 4 * d * D ≤ 1 + 4 * d * (200 * X ^ (b + 4)) := by gcongr
      _ ≤ (800 * d + 1) * X ^ (b + 4) := by nlinarith [hY]
      _ ≤ X ^ 2 * X ^ (b + 4) := Nat.mul_le_mul_right _ hX2
      _ = X ^ (b + 6) := by ring
  have hB : d * (b + 6) + 1 ≤ X ^ (4 * d ^ 2 + 12 * d + 9) := by
    have hZ : 1 ≤ X ^ (4 * d ^ 2 + 12 * d + 7) := Nat.one_le_pow _ _ hX0
    have hbZ : b + 6 ≤ 7 * X ^ (4 * d ^ 2 + 12 * d + 7) := by linarith
    have h8 : 8 * d ≤ X ^ 2 := by linarith
    calc d * (b + 6) + 1 ≤ 8 * d * X ^ (4 * d ^ 2 + 12 * d + 7) := by
          nlinarith [Nat.mul_le_mul_left d hbZ, Nat.mul_le_mul hd hZ]
      _ ≤ X ^ 2 * X ^ (4 * d ^ 2 + 12 * d + 7) := Nat.mul_le_mul_right _ h8
      _ = X ^ (4 * d ^ 2 + 12 * d + 9) := by ring
  have hmain : 6 * (1 + 4 * d * D) ^ d ≤ X ^ (d * (b + 6) + 1) := by
    calc 6 * (1 + 4 * d * D) ^ d ≤ X * (X ^ (b + 6)) ^ d :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hA d)
      _ = X ^ (d * (b + 6) + 1) := by ring
  have hR : 6 * (1 + 4 * (d : ℝ) * D) ^ d ≤ (X : ℝ) ^ (d * (b + 6) + 1) := by
    exact_mod_cast hmain
  have hK := Real.pow_le_exp_mul (Nat.cast_nonneg X) (d * (b + 6) + 1)
  have hB' : ((d * (b + 6) + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (4 * d ^ 2 + 12 * d + 9) := by
    exact_mod_cast hB
  have hKX : ((d * (b + 6) + 1 : ℕ) : ℝ) * X ≤ (X : ℝ) ^ (4 * d ^ 2 + 12 * d + 10) := by
    calc ((d * (b + 6) + 1 : ℕ) : ℝ) * X ≤ (X : ℝ) ^ (4 * d ^ 2 + 12 * d + 9) * X :=
          mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg X)
      _ = (X : ℝ) ^ (4 * d ^ 2 + 12 * d + 10) := by ring
  calc 6 * (1 + 4 * (d : ℝ) * D) ^ d ≤ (X : ℝ) ^ (d * (b + 6) + 1) := hR
    _ ≤ Real.exp (((d * (b + 6) + 1 : ℕ) : ℝ) * X) := hK
    _ ≤ Real.exp ((X : ℝ) ^ (4 * d ^ 2 + 12 * d + 10)) := Real.exp_le_exp.mpr hKX

end

/-- The base `X` for `β = ⌈B⌉` is at most `B ^ (d + 9)`. -/
theorem scaleBase_ceil_le {d : ℕ} {B : ℝ} (hB : 2 ≤ B) :
    (scaleBase d ⌈B⌉₊ : ℝ) ≤ B ^ (d + 9) := by
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hc : ((⌈B⌉₊ : ℕ) : ℝ) ≤ 2 * B := by
    have := Nat.ceil_lt_add_one hB0
    linarith
  have h2d : (200 * d : ℝ) ≤ (2 : ℝ) ^ (d + 8) := by
    have h : 200 * d ≤ 2 ^ (d + 8) := by
      rw [pow_add]
      have := Nat.lt_two_pow_self (n := d)
      norm_num
      omega
    exact_mod_cast h
  rw [scaleBase_cast]
  calc (100 : ℝ) * d * ⌈B⌉₊ ≤ 100 * d * (2 * B) := by gcongr
    _ = 200 * d * B := by ring
    _ ≤ 2 ^ (d + 8) * B := mul_le_mul_of_nonneg_right h2d hB0
    _ ≤ B ^ (d + 8) * B := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hB _) hB0
    _ = B ^ (d + 9) := by ring

/-- The final constant is at most `cutLength d p`. -/
theorem exp_scaleBase_pow_le_cutLength {d : ℕ} {p : unitInterval}
    (hB : 2 ≤ subcriticalScale d p) :
    Real.exp ((scaleBase d ⌈subcriticalScale d p⌉₊ : ℝ) ^ (4 * d ^ 2 + 12 * d + 10)) ≤
      cutLength d p := by
  rw [cutLength_def, cutExponent_def, pow_mul]
  gcongr
  exact scaleBase_ceil_le hB

end Percolation.Lattice
