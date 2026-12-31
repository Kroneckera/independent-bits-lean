/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Finset.CastCard
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Percolation.ClusterCount.Amenable
public import Percolation.Lattice.Basic

/-!
# Nearest neighbours strictly maximize the two-point function of `ℤ^d`

Outline: `GUIDE.md` §12.8.

The boxes of `ℤ^d` are almost invariant (`Lattice.exists_box_almost_invariant`), and for `x i ≠ 0`
the endomorphism `v ↦ v + v i • (x - eᵢ)` is injective, fixes `eⱼ` for `j ≠ i` and carries `eᵢ` to
`x` (`Lattice.exists_injective_step`). So the strict gap of `Network.connProb_cayley_add_le` holds.
The results are valid below, at, and above the critical bias.

* `Lattice.connProb_add_le_connProb_step`: with the probability `q j` for the bonds in the direction
  `j`, `τ(eᵢ) ≥ τ(x) + (q i / (1 - q i)) ∏ j, (1 - q j) ^ 4` for `x i ≠ 0`, `x ≠ ± eᵢ`.
* `Lattice.twoPoint_add_le_twoPoint_step`: with one bias `p ∈ [0, 1]`,
  `τ_p(0, e) ≥ τ_p(0, x) + p (1 - p) ^ (4 d - 1)` for every unit vector `e` and every `x` with
  `‖x‖₁ ≥ 2`; for `0 < p < 1` the inequality `τ_p(0, x) < τ_p(0, e)` is strict
  (`Lattice.twoPoint_lt_twoPoint_step`).
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ}

/-- **Boxes are almost invariant**: for a finite set `K` and `ε > 0` there is a box `Λ` such that
`v + K ⊆ Λ` for all but at most `ε |Λ|` points `v` of `Λ`. -/
theorem exists_box_almost_invariant (K : Finset (Site d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (#{v ∈ box d n | ¬∀ z ∈ K, v + z ∈ box d n} : ℝ) ≤ ε * #(box d n) := by
  set m := K.sup supNorm
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * m * d / ε)
  refine ⟨k + m, ?_⟩
  -- the exceptional points lie outside the box of radius `k`
  have hsub : {v ∈ box d (k + m) | ¬∀ z ∈ K, v + z ∈ box d (k + m)} ⊆
      box d (k + m) \ box d k := fun v hv => by
    obtain ⟨hv, hne⟩ := mem_filter.1 hv
    refine mem_sdiff.2 ⟨hv, fun hvk => hne fun z hz => ?_⟩
    exact mem_box.2 ((supNorm_add_le v z).trans (add_le_add (mem_box.1 hvk) (le_sup hz)))
  have hcard : (#(box d (k + m) \ box d k) : ℝ) = (2 * (k + m) + 1) ^ d - (2 * k + 1) ^ d := by
    rw [cast_card_sdiff (box_mono d (Nat.le_add_right k m)), card_box, card_box]
    push_cast
    ring
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  rw [hcard, card_box]
  push_cast
  set L : ℝ := 2 * (k + m) + 1
  have hL : 0 < L := by positivity
  -- Bernoulli's inequality for `(2 k + 1) / L = 1 - 2 m / L`
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hle : 2 * m / L ≤ 1 := (div_le_one hL).2 (by simp only [L]; linarith)
  have hbern := one_add_mul_le_pow (a := -(2 * m / L)) (by linarith) d
  have hratio : 1 + -(2 * m / L) = (2 * k + 1) / L := by
    simp only [L]
    field_simp
    ring
  rw [hratio, div_pow, le_div_iff₀ (pow_pos hL d)] at hbern
  have hsmall : d * (2 * m / L) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hL]
    have h1 : 2 * m * d ≤ k * ε := (div_le_iff₀ hε).1 hk
    have h2 : k * ε ≤ ε * L := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by simp only [L]; linarith) hε.le
    linarith
  have h3 : (1 - ε) * L ^ d ≤ (2 * k + 1) ^ d :=
    (mul_le_mul_of_nonneg_right (by linarith) (pow_pos hL d).le).trans hbern
  linarith

/-- If `x i ≠ 0`, an injective endomorphism of `ℤ^d` carries `eᵢ` to `x` and fixes `eⱼ` for
`j ≠ i`. -/
theorem exists_injective_step {x : Site d} {i : Fin d} (hx : x i ≠ 0) :
    ∃ φ : Site d →+ Site d, Function.Injective φ ∧ φ (step i) = x ∧
      ∀ j ≠ i, φ (step j) = step j := by
  let φ : Site d →ₗ[ℤ] Site d := LinearMap.transvection (LinearMap.proj i) (x - step i)
  have hφ : ∀ v, φ v = v + v i • (x - step i) := fun v => LinearMap.transvection.apply _ _ v
  refine ⟨φ.toAddMonoidHom, fun v w hvw => ?_, ?_, fun j hj => ?_⟩
  · replace hvw : v + v i • (x - step i) = w + w i • (x - step i) := by
      rw [← hφ, ← hφ]
      exact hvw
    have hi : v i * x i = w i * x i := by
      have h := congrFun hvw i
      simp only [step, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
        smul_eq_mul] at h
      linarith
    rw [mul_right_cancel₀ hx hi] at hvw
    exact add_right_cancel hvw
  · exact (hφ _).trans (by simp [step])
  · exact (hφ _).trans (by simp [step, hj.symm])

/-- **Directional comparison.** Let the bonds of `ℤ^d` in the direction `j` be open with probability
`q j < 1`, and let `q i > 0`. For `x i ≠ 0` and `x ≠ ± eᵢ`,

`τ(eᵢ) ≥ τ(x) + (q i / (1 - q i)) ∏ j, (1 - q j) ^ 4`. -/
theorem connProb_add_le_connProb_step {q : Fin d → unitInterval} (hq : ∀ j, q j < 1) {i : Fin d}
    (hi : 0 < q i) {x : Site d} (hx : x i ≠ 0) (h₁ : x ≠ step i) (h₂ : x ≠ -step i) :
    (network d).connProb (fun e => q e.2) 0 x + q i / (1 - q i) * ∏ j, (1 - q j : ℝ) ^ 4 ≤
      (network d).connProb (fun e => q e.2) 0 (step i) := by
  obtain ⟨φ, hinj, rfl, hfix⟩ := exists_injective_step hx
  exact Network.connProb_cayley_add_le step q (fun K ε hε => by
    obtain ⟨n, hn⟩ := exists_box_almost_invariant K hε
    exact ⟨box d n, ⟨0, by simp [mem_box]⟩, hn⟩) hinj hfix h₁ h₂ hq hi

/-- **Nearest neighbours maximize the two-point function**, with an explicit gap: for every bias
`p ∈ [0, 1]`, every unit vector `e`, and every `x` with `‖x‖₁ ≥ 2`,
`τ_p(0, e) ≥ τ_p(0, x) + p (1 - p) ^ (4 d - 1)`. -/
theorem twoPoint_add_le_twoPoint_step (p : unitInterval) {x : Site d} (hx : 2 ≤ oneNorm x)
    (k : Fin d) :
    twoPoint p 0 x + p * (1 - p : ℝ) ^ (4 * d - 1) ≤ twoPoint p 0 (step k) := by
  have hd : 0 < d := k.pos
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  rcases eq_or_ne p 0 with rfl | hp0
  · have h := twoPoint_le_two_mul (0 : unitInterval) hx0.symm
    simp only [Set.Icc.coe_zero, mul_zero, zero_mul, add_zero] at h ⊢
    exact h.trans (twoPoint_nonneg _ _ _)
  rcases eq_or_ne p 1 with rfl | hp1
  · rw [twoPoint_one, twoPoint_one, Set.Icc.coe_one, sub_self, zero_pow (by omega), mul_zero,
      add_zero]
  have hlt : p < 1 := lt_of_le_of_ne unitInterval.le_one' hp1
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx0 (funext h)
  have h := connProb_add_le_connProb_step (q := fun _ => p) (fun _ => hlt)
    (unitInterval.pos_iff_ne_zero.2 hp0) hi (fun h => by simp [h] at hx) fun h => by simp [h] at hx
  have hq : (1 - p : ℝ) ≠ 0 := (sub_pos.2 (show (p : ℝ) < 1 from hlt)).ne'
  have hgap : (p : ℝ) / (1 - p) * ∏ _j : Fin d, (1 - p : ℝ) ^ 4 =
      p * (1 - p : ℝ) ^ (4 * d - 1) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      show 4 * d = 4 * d - 1 + 1 by omega, Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [twoPoint_step_eq p k i, ← hgap]
  exact h

/-- For `0 < p < 1` the two-point function at a unit vector is strictly larger than at every `x`
with `‖x‖₁ ≥ 2`. -/
theorem twoPoint_lt_twoPoint_step {p : unitInterval} (hp₀ : 0 < p) (hp₁ : p < 1) {x : Site d}
    (hx : 2 ≤ oneNorm x) (k : Fin d) : twoPoint p 0 x < twoPoint p 0 (step k) :=
  (lt_add_of_pos_right _ (mul_pos (show (0 : ℝ) < p from hp₀)
    (pow_pos (sub_pos.2 (show (p : ℝ) < 1 from hp₁)) _))).trans_le
      (twoPoint_add_le_twoPoint_step p hx k)

end Percolation.Lattice
