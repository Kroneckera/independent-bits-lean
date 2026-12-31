/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.Gates

/-!
# The exact scalar environment and its scale

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Closed-form exact scalar targets (split into three shallow blocks) -/

/-- Exact scale parameter `a = ((s x / (2 H)) ^ g) ^ (2 ^ 22)`. -/
noncomputable def exactA (g : ℕ) (H : ℤ) (s x : ℝ) : ℝ :=
  ((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ 22)

/-- Exact scalar values for indices `k < 530`. -/
noncomputable def exactScalarValLo (g : ℕ) (H : ℤ) (s x : ℝ) (k : ℕ) : ℝ :=
  let u0 := s * x / (2 * (H : ℝ))
  let ug := u0 ^ g
  let a := ug ^ (2 ^ 22)
  let t := a ^ 2
  let tg := t ^ g
  if k = 0 then s
  else if k = 1 then x
  else if k = 2 then u0
  else if k = 3 then ug
  else if k < 26 then ug ^ (2 ^ (k - 3))
  else if k = 26 then t
  else if k = 27 then t * s
  else if k = 28 then tg
  else if k < 45 then s ^ (k - 27)
  else if k < 72 then a ^ (2 ^ (k - 43))
  else if k = 72 then tg * a ^ siteMainM
  else if h465 : k < 465 then
    a ^ (aTargetExp ⟨(k - 73) / 28, by omega⟩ % 2 ^ ((k - 73) % 28 + 1))
  else if h473 : k < 473 then
    tg * a ^ (aTargetExp ⟨k - 465 + 5, by omega⟩)
  else if k = 473 then
    (tg * a ^ (aTargetExp ⟨11, by omega⟩)) * a ^ (aTargetExp ⟨3, by omega⟩)
  else if k < 511 then
    tg * a ^ (siteMainM - 216037 + (k - 474))
  else if k < 527 then
    (1 - t) ^ (k - 511 + 1)
  else
    let w := k - 527
    let d := if w = 0 then 22 else if w = 1 then 10 else 8
    (1 - t) * (tg * a ^ (siteMainM - 216037 + d))

/-- Exact scalar values for indices `530 ≤ k < 698`. -/
noncomputable def exactScalarValMid (g : ℕ) (H : ℤ) (s x : ℝ) (k : ℕ) : ℝ :=
  let a := exactA g H s x
  let t := a ^ 2
  let tg := t ^ g
  let r := a ^ 2000
  if k < 566 then (1 - r) ^ (k - 530 + 1)
  else if k < 578 then (1 - r) ^ (2 ^ (k - 565))
  else if h617 : k < 617 then
    (1 - r) ^ (omrTargetExp ⟨(k - 578) / 13, by omega⟩ % 2 ^ ((k - 578) % 13 + 1))
  else if k < 654 then (1 - r) ^ (2934 + (k - 617))
  else if k < 691 then (1 - r) ^ (1944 + (k - 654))
  else if k = 691 then (tg * a ^ (aTargetExp ⟨5, by omega⟩)) * (1 - r) ^ 4950
  else if k = 692 then (tg * a ^ (aTargetExp ⟨6, by omega⟩)) * (1 - r) ^ 4950
  else
    let w := k - 693
    let r1 := (tg * a ^ (aTargetExp ⟨5, by omega⟩)) * (1 - r) ^ 4950
    let r3 := (tg * a ^ (aTargetExp ⟨6, by omega⟩)) * (1 - r) ^ 4950
    if w = 0 then r3 * (1 - t) ^ 16
    else if w = 1 then r1 * (1 - t) ^ 12
    else if w = 2 then r1 * (1 - t) ^ 6
    else if w = 3 then r3 * (1 - t) ^ 6
    else r3 * (1 - t) ^ 6 * t

/-- Exact scalar values for indices `698 ≤ k < 2018`. -/
noncomputable def exactScalarValHi (g : ℕ) (H : ℤ) (s x : ℝ) (k : ℕ) : ℝ :=
  let a := exactA g H s x
  let r := a ^ 2000
  let r2 := a ^ 4000
  if k < 753 then
    let c : ℝ := ((k - 698 + 1 : ℕ) : ℝ)
    c * r2 * (1 - 2 * (c * r2))
  else if k < 808 then
    let c : ℝ := ((k - 753 + 1 : ℕ) : ℝ)
    c * r * (1 - 2 * (c * r2))
  else if k < 863 then
    let c : ℝ := ((k - 808 + 1 : ℕ) : ℝ)
    (c * r * (1 - 2 * (c * r2))) / (1 + c * r2 * (1 - 2 * (c * r2)))
  else if k < 918 then
    ∏ i ∈ range (k - 863 + 1), (1 - ((i + 1 : ℕ) : ℝ) * r2)
  else if h973 : k < 973 then
    let j : Fin siteMainLayers := ⟨k - 918, by unfold siteMainLayers; omega⟩
    ∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * r2)
  else if h2018 : k < 2018 then
    let j : Fin siteMainLayers := ⟨(k - 973) / 19, by unfold siteMainLayers; omega⟩
    let o := (k - 973) % 19
    let c : ℝ := ((j.val + 1 : ℕ) : ℝ)
    (∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * r2)) *
      (1 + c * r2 * (1 - 2 * (c * r2))) ^ o / 2
  else 0

/-- Closed-form exact value for every scalar leaf `k < 2018`. -/
noncomputable def exactScalarVal (g : ℕ) (H : ℤ) (s x : ℝ) (k : ℕ) : ℝ :=
  if k < 530 then exactScalarValLo g H s x k
  else if k < 698 then exactScalarValMid g H s x k
  else exactScalarValHi g H s x k

/-- Exact scalar environment agreeing with `base` outside gate variables `scalarVar (2..2017)`
and setting each gate variable to its closed-form target from `s, x`. -/
noncomputable def exactScalarEnv (g : ℕ) (H : ℤ) (base : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ := fun e =>
  if e.1 = scalarRoot ∧ scalarLeaf 2 ≤ e.2 ∧ e.2 < scalarLeaf siteMainUsedScalars then
    exactScalarVal g H (base (scalarVar idxS)) (base (scalarVar idxX)) (e.2 - (scalarBase + 1))
  else base e

/-- Replacing the gate outputs leaves every other coordinate unchanged. -/
theorem exactScalarEnv_of_ne_gate (g : ℕ) (H : ℤ) (base : ℕ × ℕ → ℝ) (e : ℕ × ℕ)
    (hne : ∀ k : Fin siteMainNumGates, e ≠ scalarVar (k.val + 2)) :
    exactScalarEnv g H base e = base e := by
  unfold exactScalarEnv
  rw [ite_eq_right]
  rintro ⟨h1, h2, h3⟩
  unfold scalarLeaf at h2 h3
  unfold siteMainUsedScalars at h3
  have hk : e.2 - (scalarBase + 1) - 2 < siteMainNumGates := by unfold siteMainNumGates; omega
  refine hne ⟨e.2 - (scalarBase + 1) - 2, hk⟩ (Prod.ext h1 ?_)
  unfold scalarVar scalarLeaf; dsimp only; omega

/-- Every allocated scalar reads its prescribed exact value after replacement. -/
theorem exactScalarEnv_scalarVar (g : ℕ) (H : ℤ) (base : ℕ × ℕ → ℝ) {k : ℕ}
    (hk : k < siteMainUsedScalars) :
    exactScalarEnv g H base (scalarVar k) =
      exactScalarVal g H (base (scalarVar idxS)) (base (scalarVar idxX)) k := by
  unfold exactScalarEnv scalarVar scalarRoot scalarLeaf siteMainUsedScalars at *
  by_cases h2 : 2 ≤ k
  · rw [ite_eq_left ⟨rfl, by omega, by omega⟩]
    have : scalarBase + 1 + k - (scalarBase + 1) = k := by omega
    rw [this]
  · rw [ite_eq_right (by omega)]
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;>
      simp [exactScalarVal, exactScalarValLo, idxS, idxX]

/-! ### Elementary small-scale bounds on `exactA` -/

/-- Nonnegative free inputs give a nonnegative scale. -/
theorem exactA_nonneg {g : ℕ} {H : ℤ} (hH : 1 ≤ H) {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    0 ≤ exactA g H s x := by
  unfold exactA
  have hH' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  positivity

/-- The exact scale satisfies the required smallness inequality. -/
theorem exactA_mul_pow_le_one {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exactA g H s x * (2 : ℝ) ^ (2 ^ 22) ≤ 1 := by
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu0_nn : 0 ≤ s * x / (2 * (H : ℝ)) := by positivity [hs.1, hx.1]
  have hu0_le : s * x / (2 * (H : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) zero_lt_two]
    have : s * x ≤ 1 := (mul_le_mul_of_nonneg_left hx.2 hs.1).trans (by linarith [hs.2])
    linarith
  have hug_le : (s * x / (2 * (H : ℝ))) ^ g ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hu0_nn (hu0_le.trans (by norm_num)) hg).trans (by simpa using hu0_le)
  have ha_le : exactA g H s x ≤ (1 / 2 : ℝ) ^ (2 ^ 22) :=
    pow_le_pow_left₀ (pow_nonneg hu0_nn g) hug_le _
  calc exactA g H s x * (2 : ℝ) ^ (2 ^ 22)
      ≤ (1 / 2 : ℝ) ^ (2 ^ 22) * (2 : ℝ) ^ (2 ^ 22) :=
        mul_le_mul_of_nonneg_right ha_le (by positivity)
    _ = ((1 / 2 : ℝ) * 2) ^ (2 ^ 22) := (mul_pow _ _ _).symm
    _ = 1 := by norm_num

/-- The exact scale satisfies the smallness condition of the ruler tests. -/
theorem exactA_mul_rulerScale_le_one {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exactA g H s x * (2 : ℝ) ^ rulerScaleExp ≤ 1 := by
  have hexp : rulerScaleExp ≤ 2 ^ 22 := by
    unfold rulerScaleExp; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hle : (2 : ℝ) ^ rulerScaleExp ≤ (2 : ℝ) ^ (2 ^ 22) :=
    pow_le_pow_right₀ (by norm_num) hexp
  exact (mul_le_mul_of_nonneg_left hle (exactA_nonneg hH hs.1 hx.1)).trans
    (exactA_mul_pow_le_one hg hH hs hx)

/-- The exact scale is at most one millionth. -/
theorem exactA_le_small {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    exactA g H s x ≤ 1 / 1000000 := by
  have h1 := exactA_mul_pow_le_one hg hH hs hx
  have hexp : 20 ≤ 2 ^ 22 :=
    calc (20 : ℕ) ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (1000000 : ℝ) ≤ (2 : ℝ) ^ (2 ^ 22) := by
    calc (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 ^ 22) := pow_le_pow_right₀ (by norm_num) hexp
  have h3 : exactA g H s x * 1000000 ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (exactA_nonneg hH hs.1 hx.1)).trans h1
  linarith

end Percolation.SiteMain
