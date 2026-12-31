/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.FixedBox
public import Percolation.Influence.LowerBound.RecTree
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The cone of exterior tests and its quadratic form

We decompose normalized tests into six vertices and study their quadratic form.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- The cone (5) of exterior three-outlet test vectors `h = (h₁, h₂, h₃, h₄)`. -/
def InCone (h : Fin 4 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 ≤ h i.castSucc ∧ h i.castSucc ≤ h 3) ∧
    h 3 ≤ h 0 + h 1 + h 2 ∧ h 0 + h 1 + h 2 ≤ 2 * h 3

/-- Average of the three single-pair test coordinates `h̄ = (h₁ + h₂ + h₃) / 3`. -/
noncomputable def mean3 (h : Fin 4 → ℝ) : ℝ :=
  (h 0 + h 1 + h 2) / 3

/-- Angular part `d(h)_i = h_i - h̄` for `i : Fin 3`. -/
noncomputable def angPart (h : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  h i.castSucc - mean3 h

/-- Linear functional `L(h) = h₄ + h̄ / 5`. -/
noncomputable def LForm (h : Fin 4 → ℝ) : ℝ :=
  h 3 + mean3 h / 5

/-- Symmetric positive-semidefinite bilinear form `[h, k] = T h · T k`. -/
noncomputable def hInner (h k : Fin 4 → ℝ) : ℝ :=
  LForm h * LForm k + (∑ i : Fin 3, angPart h i * angPart k i) / 5

/-- Squared seminorm `G(h) = [h, h] = L(h)² + ‖d(h)‖₂² / 5`. -/
noncomputable def GForm (h : Fin 4 → ℝ) : ℝ :=
  hInner h h

/-- Seminorm `|h| = √(G(h))`. -/
noncomputable def hNorm (h : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (GForm h)

/-- The quadratic form of a test is nonnegative. -/
theorem GForm_nonneg (h : Fin 4 → ℝ) : 0 ≤ GForm h :=
  add_nonneg (mul_self_nonneg _)
    (div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num))

/-- The test seminorm is nonnegative. -/
theorem hNorm_nonneg (h : Fin 4 → ℝ) : 0 ≤ hNorm h :=
  Real.sqrt_nonneg _

/-- The square of the seminorm is the quadratic form. -/
theorem hNorm_sq (h : Fin 4 → ℝ) : hNorm h ^ 2 = GForm h :=
  Real.sq_sqrt (GForm_nonneg h)

/-- The linear component is bounded above by the seminorm. -/
theorem LForm_le_hNorm (h : Fin 4 → ℝ) : LForm h ≤ hNorm h := by
  have h1 : LForm h ^ 2 ≤ GForm h := by
    unfold GForm hInner
    have hsum : 0 ≤ (∑ i : Fin 3, angPart h i * angPart h i) / 5 := by
      refine div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
    linarith
  calc LForm h ≤ |LForm h| := le_abs_self _
    _ = Real.sqrt (LForm h ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (GForm h) := Real.sqrt_le_sqrt h1

/-- The linear component preserves addition. -/
theorem LForm_add (h k : Fin 4 → ℝ) : LForm (h + k) = LForm h + LForm k := by
  simp only [LForm, mean3, Pi.add_apply]; ring

/-- The linear component commutes with scalar multiplication. -/
theorem LForm_smul (c : ℝ) (h : Fin 4 → ℝ) : LForm (c • h) = c * LForm h := by
  simp only [LForm, mean3, Pi.smul_apply, smul_eq_mul]; ring

/-- The angular component preserves addition. -/
theorem angPart_add (h k : Fin 4 → ℝ) (i : Fin 3) :
    angPart (h + k) i = angPart h i + angPart k i := by
  simp only [angPart, mean3, Pi.add_apply]; ring

/-- The angular component commutes with scalar multiplication. -/
theorem angPart_smul (c : ℝ) (h : Fin 4 → ℝ) (i : Fin 3) :
    angPart (c • h) i = c * angPart h i := by
  simp only [angPart, mean3, Pi.smul_apply, smul_eq_mul]; ring

/-- The bilinear form is symmetric. -/
theorem hInner_symm (h k : Fin 4 → ℝ) : hInner h k = hInner k h := by
  simp only [hInner, mul_comm]

/-- Additivity in the first argument of the bilinear form. -/
theorem hInner_add_left (h₁ h₂ k : Fin 4 → ℝ) :
    hInner (h₁ + h₂) k = hInner h₁ k + hInner h₂ k := by
  simp only [hInner, LForm_add, angPart_add, add_mul, sum_add_distrib, add_div]
  ring

/-- Homogeneity in the first argument of the bilinear form. -/
theorem hInner_smul_left (c : ℝ) (h k : Fin 4 → ℝ) :
    hInner (c • h) k = c * hInner h k := by
  simp only [hInner, LForm_smul, angPart_smul, mul_assoc, ← mul_sum, mul_div_assoc, mul_add]

/-- Additivity in the second argument of the bilinear form. -/
theorem hInner_add_right (h k₁ k₂ : Fin 4 → ℝ) :
    hInner h (k₁ + k₂) = hInner h k₁ + hInner h k₂ := by
  rw [hInner_symm, hInner_add_left, hInner_symm k₁, hInner_symm k₂]

/-- Homogeneity in the second argument of the bilinear form. -/
theorem hInner_smul_right (c : ℝ) (h k : Fin 4 → ℝ) :
    hInner h (c • k) = c * hInner h k := by
  rw [hInner_symm, hInner_smul_left, hInner_symm]

/-- Cauchy-Schwarz inequality for `hInner` and `hNorm`. -/
theorem abs_hInner_le (h k : Fin 4 → ℝ) : |hInner h k| ≤ hNorm h * hNorm k := by
  have hsq : hInner h k ^ 2 ≤ GForm h * GForm k := by
    have hpoly : ∀ t : ℝ, 0 ≤ GForm (h + t • k) := fun t => GForm_nonneg _
    have hexp : ∀ t : ℝ, GForm (h + t • k) =
        GForm k * t ^ 2 + 2 * hInner h k * t + GForm h := fun t => by
      simp only [GForm, hInner_add_left, hInner_add_right, hInner_smul_left, hInner_smul_right,
        hInner_symm k h]
      ring
    by_cases hk : GForm k = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * hInner h k * t + GForm h := fun t => by
        have := hpoly t; rw [hexp, hk] at this; linarith
      have h0 : hInner h k = 0 := by
        by_contra hne
        have := hlin (-(GForm h + 1) / (2 * hInner h k))
        have hmul : 2 * hInner h k * (-(GForm h + 1) / (2 * hInner h k)) = -(GForm h + 1) := by
          field_simp
        linarith
      simp [h0, hk]
    · have hkpos : 0 < GForm k := lt_of_le_of_ne (GForm_nonneg k) (Ne.symm hk)
      have := hpoly (-hInner h k / GForm k)
      rw [hexp] at this
      have hcalc : GForm k * (-hInner h k / GForm k) ^ 2 +
          2 * hInner h k * (-hInner h k / GForm k) + GForm h =
          (GForm h * GForm k - hInner h k ^ 2) / GForm k := by
        field_simp; ring
      rw [hcalc] at this
      have hnum : 0 ≤ GForm h * GForm k - hInner h k ^ 2 := by
        have := mul_nonneg this hkpos.le
        rwa [div_mul_cancel₀ _ hkpos.ne'] at this
      linarith
  have habs : |hInner h k| = Real.sqrt (hInner h k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [habs, hNorm, hNorm, ← Real.sqrt_mul (GForm_nonneg h)]
  exact Real.sqrt_le_sqrt hsq

/-- Triangle inequality for `hNorm`. -/
theorem hNorm_add_le (h k : Fin 4 → ℝ) : hNorm (h + k) ≤ hNorm h + hNorm k := by
  have h1 : GForm (h + k) ≤ (hNorm h + hNorm k) ^ 2 := by
    have hexp : GForm (h + k) = GForm h + 2 * hInner h k + GForm k := by
      simp only [GForm, hInner_add_left, hInner_add_right, hInner_symm k h]; ring
    rw [hexp]
    have hcs : hInner h k ≤ hNorm h * hNorm k := le_trans (le_abs_self _) (abs_hInner_le h k)
    have hh : GForm h = hNorm h ^ 2 := (hNorm_sq h).symm
    have hk : GForm k = hNorm k ^ 2 := (hNorm_sq k).symm
    nlinarith
  calc hNorm (h + k) = Real.sqrt (GForm (h + k)) := rfl
    _ ≤ Real.sqrt ((hNorm h + hNorm k) ^ 2) := Real.sqrt_le_sqrt h1
    _ = hNorm h + hNorm k := Real.sqrt_sq (add_nonneg (hNorm_nonneg h) (hNorm_nonneg k))

/-- Positive homogeneity of `hNorm`. -/
theorem hNorm_smul (c : ℝ) (h : Fin 4 → ℝ) : hNorm (c • h) = |c| * hNorm h := by
  have hg : GForm (c • h) = c ^ 2 * GForm h := by
    simp only [GForm, hInner_smul_left, hInner_smul_right]; ring
  rw [hNorm, hg, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, hNorm]

/-- Upper bound `|h| ≤ (3 / 2) * M` when `|h_i| ≤ M` for all `i : Fin 4`. -/
theorem hNorm_le_three_halves_of_forall_abs_le {h : Fin 4 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ i : Fin 4, |h i| ≤ M) : hNorm h ≤ (3 / 2 : ℝ) * M := by
  have hL : |LForm h| ≤ (6 / 5 : ℝ) * M := by
    unfold LForm mean3
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    rw [abs_le] at h0 h1 h2 h3 ⊢
    constructor <;> linarith
  have hsum : ∑ i : Fin 3, (angPart h i) ^ 2 ≤ 3 * M ^ 2 := by
    rw [Fin.sum_univ_three]
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
    rw [abs_le] at h0 h1 h2
    have hm : |mean3 h| ≤ M := by
      unfold mean3; rw [abs_le]; constructor <;> linarith
    have hid : (angPart h 0) ^ 2 + (angPart h 1) ^ 2 + (angPart h 2) ^ 2 =
        h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 - 3 * (mean3 h) ^ 2 := by
      have e0 : angPart h 0 = h 0 - mean3 h := rfl
      have e1 : angPart h 1 = h 1 - mean3 h := rfl
      have e2 : angPart h 2 = h 2 - mean3 h := rfl
      rw [e0, e1, e2]
      unfold mean3
      ring
    rw [hid]
    have hsq0 : h 0 ^ 2 ≤ M ^ 2 := by nlinarith
    have hsq1 : h 1 ^ 2 ≤ M ^ 2 := by nlinarith
    have hsq2 : h 2 ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith [sq_nonneg (mean3 h)]
  have hG : GForm h ≤ ((3 / 2 : ℝ) * M) ^ 2 := by
    unfold GForm hInner
    have hLsq : LForm h ^ 2 ≤ ((6 / 5 : ℝ) * M) ^ 2 := by
      rw [← sq_abs (LForm h)]
      exact sq_le_sq' (by linarith [abs_nonneg (LForm h)]) hL
    have hsq_eq : ∑ i : Fin 3, angPart h i * angPart h i =
        ∑ i : Fin 3, (angPart h i) ^ 2 := sum_congr rfl fun i _ => (sq _).symm
    rw [hsq_eq]
    nlinarith
  calc hNorm h = Real.sqrt (GForm h) := rfl
    _ ≤ Real.sqrt (((3 / 2 : ℝ) * M) ^ 2) := Real.sqrt_le_sqrt hG
    _ = (3 / 2 : ℝ) * M := Real.sqrt_sq (by positivity)

/-- For `h ∈ InCone`, `hNorm h ≤ (3 / 2) * h 3`. -/
theorem hNorm_le_three_halves_last {h : Fin 4 → ℝ} (hh : InCone h) :
    hNorm h ≤ (3 / 2 : ℝ) * h 3 := by
  have h0 : 0 ≤ h 0 ∧ h 0 ≤ h 3 := hh.1 0
  have h1 : 0 ≤ h 1 ∧ h 1 ≤ h 3 := hh.1 1
  have h2 : 0 ≤ h 2 ∧ h 2 ≤ h 3 := hh.1 2
  have h3 : 0 ≤ h 3 := le_trans h0.1 h0.2
  refine hNorm_le_three_halves_of_forall_abs_le h3 fun i => ?_
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl
  · rw [abs_of_nonneg h0.1]; exact h0.2
  · rw [abs_of_nonneg h1.1]; exact h1.2
  · rw [abs_of_nonneg h2.1]; exact h2.2
  · rw [abs_of_nonneg h3]

/-- For `h ∈ InCone`, `h 3 ≤ LForm h ≤ (17 / 15) * h 3`. -/
theorem last_le_LForm {h : Fin 4 → ℝ} (hh : InCone h) : h 3 ≤ LForm h := by
  have h0 : 0 ≤ h 0 := (hh.1 0).1
  have h1 : 0 ≤ h 1 := (hh.1 1).1
  have h2 : 0 ≤ h 2 := (hh.1 2).1
  have hm : 0 ≤ mean3 h := by unfold mean3; linarith
  unfold LForm; linarith

/-- Normalized vertices `V` (six generators of `InCone` scaled to `L = 1`) in `ℚ`. -/
def coneVertQ : Fin 6 → Fin 4 → ℚ
  | 0 => ![15 / 16, 0, 0, 15 / 16]
  | 1 => ![0, 15 / 16, 0, 15 / 16]
  | 2 => ![0, 0, 15 / 16, 15 / 16]
  | 3 => ![0, 15 / 17, 15 / 17, 15 / 17]
  | 4 => ![15 / 17, 0, 15 / 17, 15 / 17]
  | 5 => ![15 / 17, 15 / 17, 0, 15 / 17]

/-- Normalized vertices `V` as real vectors. -/
noncomputable def coneVert (k : Fin 6) (i : Fin 4) : ℝ :=
  (coneVertQ k i : ℝ)

/-- Symmetric segment endpoints `s₁, s₂` in `ℚ`. -/
def symEndQ : Fin 2 → Fin 4 → ℚ
  | 0 => ![5 / 16, 5 / 16, 5 / 16, 15 / 16]
  | 1 => ![10 / 17, 10 / 17, 10 / 17, 15 / 17]

/-- Symmetric segment endpoints `s₁, s₂` as real vectors. -/
noncomputable def symEnd (i : Fin 2) (j : Fin 4) : ℝ :=
  (symEndQ i j : ℝ)

/-- Every normalized vector `h ∈ InCone` with `LForm h = 1` is a convex combination of
`coneVert 0, ..., coneVert 5`. -/
theorem exists_convex_coneVert {h : Fin 4 → ℝ} (hh : InCone h) (hL : LForm h = 1) :
    ∃ α : Fin 6 → ℝ, (∀ k, 0 ≤ α k) ∧ ∑ k : Fin 6, α k = 1 ∧
      ∀ i : Fin 4, h i = ∑ k : Fin 6, α k * coneVert k i := by
  have h3pos : 0 < h 3 := by
    by_contra hle
    push Not at hle
    have h0' : 0 ≤ h 0 ∧ h 0 ≤ h 3 := hh.1 0
    have h1' : 0 ≤ h 1 ∧ h 1 ≤ h 3 := hh.1 1
    have h2' : 0 ≤ h 2 ∧ h 2 ≤ h 3 := hh.1 2
    have h3z : h 3 = 0 := le_antisymm hle (le_trans h0'.1 h0'.2)
    have h0z : h 0 = 0 := le_antisymm (h3z ▸ h0'.2) h0'.1
    have h1z : h 1 = 0 := le_antisymm (h3z ▸ h1'.2) h1'.1
    have h2z : h 2 = 0 := le_antisymm (h3z ▸ h2'.2) h2'.1
    simp [LForm, mean3, h0z, h1z, h2z, h3z] at hL
  let a := h 0 / h 3
  let b := h 1 / h 3
  let c := h 2 / h 3
  have ha0 : 0 ≤ a := div_nonneg (hh.1 0).1 h3pos.le
  have hb0 : 0 ≤ b := div_nonneg (hh.1 1).1 h3pos.le
  have hc0 : 0 ≤ c := div_nonneg (hh.1 2).1 h3pos.le
  have ha1 : a ≤ 1 := (div_le_one h3pos).2 (hh.1 0).2
  have hb1 : b ≤ 1 := (div_le_one h3pos).2 (hh.1 1).2
  have hc1 : c ≤ 1 := (div_le_one h3pos).2 (hh.1 2).2
  have hs1 : 1 ≤ a + b + c := by
    have : h 3 / h 3 ≤ (h 0 + h 1 + h 2) / h 3 := div_le_div_of_nonneg_right hh.2.1 h3pos.le
    rw [div_self h3pos.ne'] at this
    simpa [a, b, c, add_div] using this
  have hs2 : a + b + c ≤ 2 := by
    have : (h 0 + h 1 + h 2) / h 3 ≤ (2 * h 3) / h 3 :=
      div_le_div_of_nonneg_right hh.2.2 h3pos.le
    rw [mul_div_cancel_right₀ _ h3pos.ne'] at this
    simpa [a, b, c, add_div] using this
  let q3 := max 0 (a + b - 1)
  let q2 := max 0 (a + c - 1)
  let q1 := (a + b + c - 1) - q2 - q3
  let p1 := a - q2 - q3
  let p2 := b - q1 - q3
  let p3 := c - q1 - q2
  have hq3 : 0 ≤ q3 := le_max_left _ _
  have hq2 : 0 ≤ q2 := le_max_left _ _
  have hq23_le_s : q2 + q3 ≤ a + b + c - 1 := by
    rcases max_cases (0 : ℝ) (a + c - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases (0 : ℝ) (a + b - 1) with ⟨h3', _⟩ | ⟨h3', _⟩ <;>
      dsimp only [q2, q3] <;> rw [h2, h3'] <;> linarith
  have hq23_le_a : q2 + q3 ≤ a := by
    rcases max_cases (0 : ℝ) (a + c - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases max_cases (0 : ℝ) (a + b - 1) with ⟨h3', _⟩ | ⟨h3', _⟩ <;>
      dsimp only [q2, q3] <;> rw [h2, h3'] <;> linarith
  have hq1 : 0 ≤ q1 := by dsimp only [q1]; linarith
  have hp1 : 0 ≤ p1 := by dsimp only [p1]; linarith
  have hp2 : 0 ≤ p2 := by
    have : a + c - 1 ≤ q2 := le_max_right _ _
    dsimp only [p2, q1]; linarith
  have hp3 : 0 ≤ p3 := by
    have : a + b - 1 ≤ q3 := le_max_right _ _
    dsimp only [p3, q1]; linarith
  let α : Fin 6 → ℝ := ![h 3 * (16 / 15) * p1, h 3 * (16 / 15) * p2, h 3 * (16 / 15) * p3,
    h 3 * (17 / 15) * q1, h 3 * (17 / 15) * q2, h 3 * (17 / 15) * q3]
  refine ⟨α, ?_, ?_, ?_⟩
  · intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      positivity
  · rw [Fin.sum_univ_six]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hL' : h 3 + (h 0 + h 1 + h 2) / 15 = 1 := by
      simp only [LForm, mean3] at hL; linarith
    have habc : h 3 * (a + b + c) = h 0 + h 1 + h 2 := by
      dsimp only [a, b, c]; field_simp
    have hsum : h 3 * (16 / 15) * p1 + h 3 * (16 / 15) * p2 + h 3 * (16 / 15) * p3 +
        h 3 * (17 / 15) * q1 + h 3 * (17 / 15) * q2 + h 3 * (17 / 15) * q3 =
        h 3 + h 3 * (a + b + c) / 15 := by
      dsimp only [p1, p2, p3, q1]; ring
    linarith
  · intro i
    rw [Fin.sum_univ_six]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [α, coneVert, coneVertQ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero] <;>
      dsimp only [p1, p2, p3, q1, a, b, c] <;>
      field_simp <;> ring

end Percolation.Influence.LowerBound
