/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.AngularTaylor

/-!
# Cyclic averaging over the ten roles

The rotation identities evaluate the sum of linear and quadratic angular terms.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- Rotating the copy index by `rot10` rotates the row argument by `rot4`. -/
theorem mulMat_rotated_copy {a b : ℝ} {j₀ j : Fin 10} (hj₀ : j₀ ≠ 0) (hrot : rot10 j₀ = j)
    (h : Fin 4 → ℝ) :
    mulMat h (tenCopyMat a b j) = mulMat (fun i => h (rot4 i)) (tenCopyMat a b j₀) := by
  subst hrot
  funext v
  simp only [mulMat]
  rw [← Equiv.sum_comp rot4 (fun u => h u * tenCopyMat a b (rot10 j₀) u v)]
  exact Finset.sum_congr rfl fun u _ => by simp only [tenCopyMat_rot_ne_zero a b hj₀]

/-- Left additivity of `mulMat` in the row argument. -/
private theorem sum3_mulMat_add (h k : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) :
    mulMat (h + k) H = mulMat h H + mulMat k H := by
  funext v
  simp only [mulMat, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `mulMat` of the zero row vector vanishes. -/
private theorem sum3_mulMat_zero (H : Fin 4 → Fin 4 → ℝ) : mulMat 0 H = 0 := by
  funext v
  simp [mulMat]

private theorem sum3_c0 : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
private theorem sum3_c1 : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
private theorem sum3_c2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
/-- The rotation sends coordinate `0` to `1`. -/
theorem sum3_r0 : rot4 (0 : Fin 4) = 1 := rfl
/-- The rotation sends coordinate `1` to `2`. -/
theorem sum3_r1 : rot4 (1 : Fin 4) = 2 := rfl
/-- The rotation sends coordinate `2` to `0`. -/
theorem sum3_r2 : rot4 (2 : Fin 4) = 0 := rfl
/-- The rotation sends coordinate `3` to `3`. -/
theorem sum3_r3 : rot4 (3 : Fin 4) = 3 := rfl

/-- `hInner` is invariant under the rotation `rot4` of both arguments. -/
private theorem sum3_hInner_rot4 (h k : Fin 4 → ℝ) :
    hInner (fun i => h (rot4 i)) (fun i => k (rot4 i)) = hInner h k := by
  simp only [hInner, LForm, mean3, angPart, Fin.sum_univ_three, sum3_c0, sum3_c1, sum3_c2,
    sum3_r0, sum3_r1, sum3_r2, sum3_r3]
  ring

/-- `GForm` is invariant under the rotation `rot4`. -/
private theorem sum3_GForm_rot4 (h : Fin 4 → ℝ) : GForm (fun i => h (rot4 i)) = GForm h :=
  sum3_hInner_rot4 h h

/-- The rotation `rot4` fixes a symmetric vector `s` (`s 0 = s 1 = s 2`). -/
private theorem sum3_s_rot {s : Fin 4 → ℝ} (hs : s 0 = s 1 ∧ s 1 = s 2) :
    (fun i => s (rot4 i)) = s := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · exact hs.1.symm
  · exact hs.2.symm
  · exact hs.1.trans hs.2
  · rfl

/-- For a matrix invariant under simultaneous rotation of its indices, rotating the output of
`mulMat d H` equals `mulMat` of the rotated row vector. -/
private theorem sum3_mulMat_rot4 {H : Fin 4 → Fin 4 → ℝ}
    (hH : ∀ u w, H (rot4 u) (rot4 w) = H u w) (d : Fin 4 → ℝ) :
    (fun i => mulMat d H (rot4 i)) = mulMat (fun i => d (rot4 i)) H := by
  funext v
  simp only [mulMat]
  rw [← Equiv.sum_comp rot4 (fun u => d u * H u (rot4 v))]
  exact Finset.sum_congr rfl fun u _ => by simp only [hH]

/-- The three cyclic rotations of `d` sum to zero when `d 3 = 0` and `d 0 + d 1 + d 2 = 0`. -/
private theorem sum3_vec_zero {d : Fin 4 → ℝ} (hd3 : d 3 = 0) (hdsum : d 0 + d 1 + d 2 = 0) :
    d + (fun i => d (rot4 i)) + (fun i => d (rot4 (rot4 i))) = 0 := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [Pi.add_apply, Pi.zero_apply, sum3_r0, sum3_r1]; linarith
  · simp only [Pi.add_apply, Pi.zero_apply, sum3_r1, sum3_r2]; linarith
  · simp only [Pi.add_apply, Pi.zero_apply, sum3_r0, sum3_r2]; linarith
  · simp only [Pi.add_apply, Pi.zero_apply, sum3_r3]; linarith

private theorem GForm_lin3 (a b c : ℝ) (u₀ u₁ u₂ : Fin 4 → ℝ) :
    GForm (a • u₀ + b • u₁ + c • u₂) =
      a ^ 2 * GForm u₀ + b ^ 2 * GForm u₁ + c ^ 2 * GForm u₂ +
        2 * (a * b * hInner u₀ u₁ + b * c * hInner u₁ u₂ + c * a * hInner u₂ u₀) := by
  simp only [GForm, hInner_add_left, hInner_add_right, hInner_smul_left, hInner_smul_right,
    hInner_symm u₁ u₀, hInner_symm u₂ u₁, hInner_symm u₀ u₂]
  ring

/-- The cyclic orbit identity: the three `GForm`s of `d·H` and its rotations sum to
`3 · dispMat H · ‖d‖²`. -/
private theorem sum3_orbit (H : Fin 4 → Fin 4 → ℝ) {d : Fin 4 → ℝ} (hd3 : d 3 = 0)
    (hdsum : d 0 + d 1 + d 2 = 0) :
    GForm (mulMat d H) + GForm (mulMat (fun i => d (rot4 i)) H) +
        GForm (mulMat (fun i => d (rot4 (rot4 i))) H) =
      3 * dispMat H * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  let mbar : Fin 4 → ℝ := fun v => (H 0 v + H 1 v + H 2 v) / 3
  let R₀ : Fin 4 → ℝ := fun v => H 0 v - mbar v
  let R₁ : Fin 4 → ℝ := fun v => H 1 v - mbar v
  let R₂ : Fin 4 → ℝ := fun v => H 2 v - mbar v
  have hmul : ∀ c : Fin 4 → ℝ, c 3 = 0 → c 0 + c 1 + c 2 = 0 →
      mulMat c H = c 0 • R₀ + c 1 • R₁ + c 2 • R₂ := fun c hc3 hcs => by
    funext v
    simp only [mulMat, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      R₀, R₁, R₂, mbar, hc3]
    linear_combination mbar v * hcs
  have hm0 : mulMat d H = d 0 • R₀ + d 1 • R₁ + d 2 • R₂ := hmul d hd3 hdsum
  have hm1 : mulMat (fun i => d (rot4 i)) H = d 1 • R₀ + d 2 • R₁ + d 0 • R₂ :=
    hmul _ (by simpa [sum3_r3] using hd3)
      (by simp only [sum3_r0, sum3_r1, sum3_r2]; linarith)
  have hm2 : mulMat (fun i => d (rot4 (rot4 i))) H = d 2 • R₀ + d 0 • R₁ + d 1 • R₂ :=
    hmul _ (by simpa [sum3_r3] using hd3)
      (by simp only [sum3_r0, sum3_r1, sum3_r2]; linarith)
  have hRsum : (1 : ℝ) • R₀ + (1 : ℝ) • R₁ + (1 : ℝ) • R₂ = 0 := by
    funext v
    simp only [Pi.add_apply, Pi.zero_apply, one_smul, R₀, R₁, R₂, mbar]
    ring
  have hG0 : GForm ((1 : ℝ) • R₀ + (1 : ℝ) • R₁ + (1 : ℝ) • R₂) = 0 := by
    rw [hRsum]
    simp [GForm, hInner, LForm, mean3, angPart]
  rw [GForm_lin3] at hG0
  have hdisp : dispMat H = (1 / 2 : ℝ) * (GForm R₀ + GForm R₁ + GForm R₂) := by
    simp only [dispMat, Fin.sum_univ_three]
    rfl
  rw [hm0, hm1, hm2, GForm_lin3, GForm_lin3, GForm_lin3, hdisp]
  linear_combination
    (d 0 * d 1 + d 1 * d 2 + d 2 * d 0) * hG0 -
      (1 / 2 : ℝ) * (GForm R₀ + GForm R₁ + GForm R₂) * (d 0 + d 1 + d 2) * hdsum

/-- The `hInner`-sum over the three rotations of `d` against a fixed vector `X` vanishes. -/
private theorem sum3_hInner_orbit (X : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) {d : Fin 4 → ℝ}
    (hd3 : d 3 = 0) (hdsum : d 0 + d 1 + d 2 = 0) :
    hInner X (mulMat d H) + hInner X (mulMat (fun i => d (rot4 i)) H) +
        hInner X (mulMat (fun i => d (rot4 (rot4 i))) H) = 0 := by
  have hv : mulMat d H + mulMat (fun i => d (rot4 i)) H +
      mulMat (fun i => d (rot4 (rot4 i))) H = 0 := by
    rw [← sum3_mulMat_add, ← sum3_mulMat_add, sum3_vec_zero hd3 hdsum, sum3_mulMat_zero]
  rw [← hInner_add_right, ← hInner_add_right, hv]
  simp [hInner, LForm, mean3, angPart]

/-- One rotation orbit of nonzero copies contributes zero to the linear terms. -/
private theorem sum3_block_linear {a b : ℝ} {s d : Fin 4 → ℝ} (hs : s 0 = s 1 ∧ s 1 = s 2)
    (hd3 : d 3 = 0) (hdsum : d 0 + d 1 + d 2 = 0) {j₀ j₁ j₂ : Fin 10} (h₀ : j₀ ≠ 0)
    (h₁ : j₁ ≠ 0) (e₁ : rot10 j₀ = j₁) (e₂ : rot10 j₁ = j₂) :
    GForm (mulMat s (tenCopyMat a b j₀)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j₀)) (mulMat d (tenCopyMat a b j₀)) +
      GForm (mulMat s (tenCopyMat a b j₁)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j₁)) (mulMat d (tenCopyMat a b j₁)) +
      GForm (mulMat s (tenCopyMat a b j₂)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j₂)) (mulMat d (tenCopyMat a b j₂)) = 0 := by
  subst e₁ e₂
  have hsr := sum3_s_rot hs
  have Xa : mulMat s (tenCopyMat a b (rot10 j₀)) = mulMat s (tenCopyMat a b j₀) := by
    rw [mulMat_rotated_copy h₀ rfl s, hsr]
  have Xb : mulMat s (tenCopyMat a b (rot10 (rot10 j₀))) = mulMat s (tenCopyMat a b j₀) := by
    rw [mulMat_rotated_copy h₁ rfl s, hsr, Xa]
  have Ya : mulMat d (tenCopyMat a b (rot10 j₀)) =
      mulMat (fun i => d (rot4 i)) (tenCopyMat a b j₀) := mulMat_rotated_copy h₀ rfl d
  have Yb : mulMat d (tenCopyMat a b (rot10 (rot10 j₀))) =
      mulMat (fun i => d (rot4 (rot4 i))) (tenCopyMat a b j₀) := by
    rw [mulMat_rotated_copy h₁ rfl d, mulMat_rotated_copy h₀ rfl (fun i => d (rot4 i))]
  rw [Xa, Ya, Xb, Yb]
  have o := sum3_hInner_orbit (mulMat s (tenCopyMat a b j₀)) (tenCopyMat a b j₀) hd3 hdsum
  linear_combination (GForm (mulMat s (tenCopyMat a b j₀)) ^ (-(8 / 33 : ℝ))) * o

/-- The linear term on the central copy vanishes, by the rotation invariance of `tenCopyMat 0`. -/
private theorem sum3_zero_linear {a b : ℝ} {s d : Fin 4 → ℝ} (hs : s 0 = s 1 ∧ s 1 = s 2)
    (hd3 : d 3 = 0) (hdsum : d 0 + d 1 + d 2 = 0) :
    hInner (mulMat s (tenCopyMat a b 0)) (mulMat d (tenCopyMat a b 0)) = 0 := by
  have hH : ∀ u w, tenCopyMat a b 0 (rot4 u) (rot4 w) = tenCopyMat a b 0 u w :=
    fun u w => tenCopyMat_rot_zero a b u w
  have hX : (fun i => mulMat s (tenCopyMat a b 0) (rot4 i)) = mulMat s (tenCopyMat a b 0) := by
    rw [sum3_mulMat_rot4 hH s, sum3_s_rot hs]
  have e1 : hInner (mulMat s (tenCopyMat a b 0)) (mulMat d (tenCopyMat a b 0)) =
      hInner (mulMat s (tenCopyMat a b 0)) (mulMat (fun i => d (rot4 i)) (tenCopyMat a b 0)) := by
    have h1 := sum3_hInner_rot4 (mulMat s (tenCopyMat a b 0)) (mulMat d (tenCopyMat a b 0))
    rw [hX, sum3_mulMat_rot4 hH d] at h1
    exact h1.symm
  have e2 : hInner (mulMat s (tenCopyMat a b 0)) (mulMat (fun i => d (rot4 i)) (tenCopyMat a b 0)) =
      hInner (mulMat s (tenCopyMat a b 0))
        (mulMat (fun i => d (rot4 (rot4 i))) (tenCopyMat a b 0)) := by
    have h2 := sum3_hInner_rot4 (mulMat s (tenCopyMat a b 0))
      (mulMat (fun i => d (rot4 i)) (tenCopyMat a b 0))
    rw [hX, sum3_mulMat_rot4 hH (fun i => d (rot4 i))] at h2
    exact h2.symm
  have o := sum3_hInner_orbit (mulMat s (tenCopyMat a b 0)) (tenCopyMat a b 0) hd3 hdsum
  linarith

/-- The role-`0` identity: `GForm (d·H_0) = dispMat H_0 · ‖d‖²`. -/
theorem sum3_role_zero {a b : ℝ} {d : Fin 4 → ℝ} (hd3 : d 3 = 0)
    (hdsum : d 0 + d 1 + d 2 = 0) :
    GForm (mulMat d (tenCopyMat a b 0)) =
      dispMat (tenCopyMat a b 0) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  have hH : ∀ u w, tenCopyMat a b 0 (rot4 u) (rot4 w) = tenCopyMat a b 0 u w :=
    fun u w => tenCopyMat_rot_zero a b u w
  have o := sum3_orbit (tenCopyMat a b 0) hd3 hdsum
  have g1 : GForm (mulMat (fun i => d (rot4 i)) (tenCopyMat a b 0)) =
      GForm (mulMat d (tenCopyMat a b 0)) := by
    rw [← sum3_mulMat_rot4 hH d, sum3_GForm_rot4]
  have hrd : (fun i => mulMat (fun i => d (rot4 i)) (tenCopyMat a b 0) (rot4 i)) =
      mulMat (fun i => d (rot4 (rot4 i))) (tenCopyMat a b 0) :=
    sum3_mulMat_rot4 hH (fun i => d (rot4 i))
  have g2 : GForm (mulMat (fun i => d (rot4 (rot4 i))) (tenCopyMat a b 0)) =
      GForm (mulMat d (tenCopyMat a b 0)) := by
    rw [← hrd, sum3_GForm_rot4, g1]
  linarith

/-- A rotation orbit `{j₀, j₁, j₂}` of nonzero copies: the three `GForm`s sum to
`3 · dispMat H_{j₀} · ‖d‖²`. -/
theorem sum3_role_block {a b : ℝ} {d : Fin 4 → ℝ} (hd3 : d 3 = 0)
    (hdsum : d 0 + d 1 + d 2 = 0) {j₀ j₁ j₂ : Fin 10} (h₀ : j₀ ≠ 0) (h₁ : j₁ ≠ 0)
    (e₁ : rot10 j₀ = j₁) (e₂ : rot10 j₁ = j₂) :
    GForm (mulMat d (tenCopyMat a b j₀)) + GForm (mulMat d (tenCopyMat a b j₁)) +
        GForm (mulMat d (tenCopyMat a b j₂)) =
      3 * dispMat (tenCopyMat a b j₀) * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  subst e₁ e₂
  have Ya : mulMat d (tenCopyMat a b (rot10 j₀)) =
      mulMat (fun i => d (rot4 i)) (tenCopyMat a b j₀) := mulMat_rotated_copy h₀ rfl d
  have Yb : mulMat d (tenCopyMat a b (rot10 (rot10 j₀))) =
      mulMat (fun i => d (rot4 (rot4 i))) (tenCopyMat a b j₀) := by
    rw [mulMat_rotated_copy h₁ rfl d, mulMat_rotated_copy h₀ rfl (fun i => d (rot4 i))]
  rw [Ya, Yb]
  exact sum3_orbit (tenCopyMat a b j₀) hd3 hdsum

/-- Expansion of a sum over `Fin 10`. -/
theorem fin10_sum_expand (f : Fin 10 → ℝ) :
    ∑ j : Fin 10, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]
  ring

/-- The three rotations cancel the linear term and give the stated quadratic contribution. -/
theorem sum_angular_terms_eq {a b : ℝ} {s d : Fin 4 → ℝ}
    (hs : s 0 = s 1 ∧ s 1 = s 2) (hd3 : d 3 = 0) (hdsum : d 0 + d 1 + d 2 = 0) :
    (∑ j : Fin 10, GForm (mulMat s (tenCopyMat a b j)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b j)) (mulMat d (tenCopyMat a b j))) = 0 ∧
    ∀ r : Fin 4,
      (match r with
        | 0 => GForm (mulMat d (tenCopyMat a b 0))
        | 1 => GForm (mulMat d (tenCopyMat a b 1)) + GForm (mulMat d (tenCopyMat a b 2)) +
            GForm (mulMat d (tenCopyMat a b 3))
        | 2 => GForm (mulMat d (tenCopyMat a b 4)) + GForm (mulMat d (tenCopyMat a b 5)) +
            GForm (mulMat d (tenCopyMat a b 6))
        | 3 => GForm (mulMat d (tenCopyMat a b 7)) + GForm (mulMat d (tenCopyMat a b 8)) +
            GForm (mulMat d (tenCopyMat a b 9))) =
        (roleMult r : ℝ) * dispMat (tenCopyMat a b (roleIndex r)) *
          (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  refine ⟨?_, fun r => ?_⟩
  · rw [fin10_sum_expand]
    have h0 : GForm (mulMat s (tenCopyMat a b 0)) ^ (-(8 / 33 : ℝ)) *
        hInner (mulMat s (tenCopyMat a b 0)) (mulMat d (tenCopyMat a b 0)) = 0 := by
      rw [sum3_zero_linear (a := a) (b := b) hs hd3 hdsum, mul_zero]
    have hA := sum3_block_linear (a := a) (b := b) hs hd3 hdsum (j₀ := 1) (j₁ := 2) (j₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
    have hB := sum3_block_linear (a := a) (b := b) hs hd3 hdsum (j₀ := 4) (j₁ := 5) (j₂ := 6)
      (by decide) (by decide) (by decide) (by decide)
    have hC := sum3_block_linear (a := a) (b := b) hs hd3 hdsum (j₀ := 7) (j₁ := 8) (j₂ := 9)
      (by decide) (by decide) (by decide) (by decide)
    linarith
  · fin_cases r
    · change GForm (mulMat d (tenCopyMat a b 0)) =
        ((roleMult 0 : ℕ) : ℝ) * dispMat (tenCopyMat a b (roleIndex 0)) *
          (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
      rw [show roleMult 0 = 1 from rfl, show roleIndex 0 = 0 from rfl, Nat.cast_one, one_mul]
      exact sum3_role_zero (a := a) (b := b) hd3 hdsum
    · exact sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 1) (j₁ := 2) (j₂ := 3)
        (by decide) (by decide) (by decide) (by decide)
    · exact sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 4) (j₁ := 5) (j₂ := 6)
        (by decide) (by decide) (by decide) (by decide)
    · exact sum3_role_block (a := a) (b := b) hd3 hdsum (j₀ := 7) (j₁ := 8) (j₂ := 9)
        (by decide) (by decide) (by decide) (by decide)

end Percolation.Influence.LowerBound
