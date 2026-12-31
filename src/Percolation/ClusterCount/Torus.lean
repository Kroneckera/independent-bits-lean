/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Percolation.ClusterCount.FiniteGroup

/-!
# Nearest neighbours maximize the connection probability on the torus

Outline: `GUIDE.md` §12.8.

The steps are the unit vectors `Pi.single j 1` of the finite module `ι → R` over a commutative ring
`R`; the discrete torus is the case `R = ZMod N`. If the coordinate `x i` is a unit, a linear
automorphism carries the unit vector of `i` to `x` and fixes the other unit vectors
(`exists_linearEquiv_single`). So `Network.bernProb_conn_cayley_add_le` applies.

* `Network.bernProb_conn_single_add_le`: the strict gap between the unit vector of `i` and `x`,
  with one bias for every direction.
* `Network.bernProb_conn_torus_add_le`: the torus `(ZMod N)^ι`, for an integer vector `x` whose
  coordinate `x i` is coprime to `N`.
* `Network.bernProb_conn_single_homogeneous_add_le`: for one common bias `p`, the gap is at least
  `p (1 - p) ^ (4 d - 1)` for every unit vector, where `d` is the dimension.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [Fintype ι] in
/-- If the coordinate `x i` is a unit, a linear automorphism of `ι → R` carries the unit vector of
`i` to `x` and fixes the other unit vectors. -/
theorem exists_linearEquiv_single {x : ι → R} {i : ι} (hx : IsUnit (x i)) :
    ∃ φ : (ι → R) ≃ₗ[R] (ι → R), φ (Pi.single i 1) = x ∧
      ∀ j ≠ i, φ (Pi.single j 1) = Pi.single j 1 := by
  have h : IsUnit (1 + (LinearMap.proj i : (ι → R) →ₗ[R] R) (x - Pi.single i 1)) := by
    simpa using hx
  refine ⟨LinearEquiv.dilatransvection h, ?_, fun j hj => ?_⟩
  · simp [LinearEquiv.dilatransvection.apply]
  · simp [LinearEquiv.dilatransvection.apply, hj.symm]

variable [Fintype R] [DecidableEq R]

/-- **The strict gap for unit vectors.** Let the bonds in the direction `j` of `ι → R` be open with
probability `p j`. If the coordinate `x i` is a unit and `x` is not plus or minus the unit vector
`e` of `i`, then `P(0 ↔ e) ≥ P(0 ↔ x) + (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`. -/
theorem bernProb_conn_single_add_le {p : ι → ℝ} (hp : IsBias p) {x : ι → R} {i : ι}
    (hx : IsUnit (x i)) (h₁ : x ≠ Pi.single i 1) (h₂ : x ≠ -Pi.single i 1) :
    bernProb (fun e => p e.2) {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 x} +
        p i / (1 - p i) * ∏ j, (1 - p j) ^ 4 ≤
      bernProb (fun e => p e.2)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 (Pi.single i 1)} := by
  obtain ⟨φ, hφi, hφ⟩ := exists_linearEquiv_single hx
  have h := bernProb_conn_cayley_add_le (s := fun j : ι => (Pi.single j 1 : ι → R)) hp
    φ.toAddEquiv hφ (by simpa [hφi] using h₁) (by simpa [hφi] using h₂)
  simpa [hφi] using h

/-- **The strict gap on the torus** `(ZMod N)^ι`, with the probability `p j` for the bonds in the
direction `j`: for an integer vector `x` whose coordinate `x i` is coprime to `N`, and which is not
plus or minus the unit vector `e` of `i` on the torus,
`P(0 ↔ e) ≥ P(0 ↔ x) + (p i / (1 - p i)) ∏ j, (1 - p j) ^ 4`. -/
theorem bernProb_conn_torus_add_le {N : ℕ} [NeZero N] {p : ι → ℝ} (hp : IsBias p) {x : ι → ℤ}
    {i : ι} (hx : IsCoprime (x i) N) (h₁ : (fun j => (x j : ZMod N)) ≠ Pi.single i 1)
    (h₂ : (fun j => (x j : ZMod N)) ≠ -Pi.single i 1) :
    bernProb (fun e => p e.2)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → ZMod N)).conn ω 0 fun j => (x j : ZMod N)} +
        p i / (1 - p i) * ∏ j, (1 - p j) ^ 4 ≤
      bernProb (fun e => p e.2)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → ZMod N)).conn ω 0 (Pi.single i 1)} :=
  bernProb_conn_single_add_le hp
    (IsUnit.of_mul_eq_one _ (ZMod.intCast_mul_inv_eq_one hx)) h₁ h₂

/-- With one common bias, all unit vectors have the same connection probability. -/
theorem bernProb_conn_single_eq (p : ℝ) (i k : ι) :
    bernProb (fun _ => p)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 (Pi.single i 1)} =
      bernProb (fun _ => p)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 (Pi.single k 1)} := by
  have hφ : ∀ j, (LinearEquiv.funCongrLeft R R (Equiv.swap i k)).toAddEquiv (Pi.single j 1) =
      (Pi.single (Equiv.swap i k j) 1 : ι → R) := fun j => by
    funext l
    simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]
  have h := bernProb_conn_cayley_map (s := fun j : ι => (Pi.single j 1 : ι → R)) (p := fun _ => p)
    _ (Equiv.swap i k) hφ (fun _ => rfl) 0 (Pi.single k 1)
  rwa [map_zero, hφ, Equiv.swap_apply_right] at h

/-- **The strict gap for one common bias.** Let all bonds of `ι → R` be open with probability `p`,
and let `d` be the number of the coordinates. If some coordinate `x i` is a unit, and `x` is not
plus or minus the unit vector of `i`, then `P(0 ↔ e) ≥ P(0 ↔ x) + p (1 - p) ^ (4 d - 1)` for every
unit vector `e`. -/
theorem bernProb_conn_single_homogeneous_add_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {x : ι → R}
    {i : ι} (hx : IsUnit (x i)) (h₁ : x ≠ Pi.single i 1) (h₂ : x ≠ -Pi.single i 1) (k : ι) :
    bernProb (fun _ => p) {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 x} +
        p * (1 - p) ^ (4 * Fintype.card ι - 1) ≤
      bernProb (fun _ => p)
        {ω | (cayley fun j : ι => (Pi.single j 1 : ι → R)).conn ω 0 (Pi.single k 1)} := by
  have h := bernProb_conn_single_add_le (p := fun _ => p) (fun _ => ⟨hp₀, hp₁⟩) hx h₁ h₂
  have hd : 4 * Fintype.card ι = 4 * Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (by have := Fintype.card_pos_iff.2 ⟨i⟩; omega)).symm
  have hgap : p / (1 - p) * ∏ _j : ι, (1 - p) ^ 4 = p * (1 - p) ^ (4 * Fintype.card ι - 1) := by
    rw [prod_const, card_univ, ← pow_mul, hd, Nat.add_sub_cancel, pow_succ]
    rcases eq_or_ne (1 - p) 0 with h | h
    · have h3 : 4 * Fintype.card ι - 1 ≠ 0 := by have := Fintype.card_pos_iff.2 ⟨i⟩; omega
      simp [h, h3]
    · field_simp
  rw [← bernProb_conn_single_eq p i k, ← hgap]
  exact h

end Percolation.Network
