/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Compute

/-!
# Computing the samples of the cap excess

The samples `D(κ q_e(y))` of the cap excess at rational `y ∈ [0, 1]`, for rational `κ ∈ (0, 2]` and
`τ ∈ (0, 1]`, are computable real numbers (`CapExcessData.computableRealOn_capExcess_sampleCap`),
and Lipschitz in `y` with a constant independent of `e`
(`CapExcessData.lipschitzOnWith_capExcess_sampleCap`). Outline: GUIDE.md §11.11.
-/

@[expose] public section

open Set MvPolynomial

namespace PosetLaws.Undecidability

namespace Wildness

variable {m : ℕ}

/-! ### The samples -/

/-- The sample `κ q_e(y) = κ τ (4 + y) 2^(-3e-5)` at rational `κ, τ, y`, as a rational. -/
def sampleCapRat (κ τ : ℚ) (e : ℕ) (y : ℚ) : ℚ :=
  κ * τ * (4 + y) * ((2 : ℚ) ^ (3 * e + 5))⁻¹

/-- The rational sample is the real one. -/
theorem cast_sampleCapRat (κ τ : ℚ) (e : ℕ) (y : ℚ) :
    ((sampleCapRat κ τ e y : ℚ) : ℝ) = κ * sampleCap τ e y := by
  have hz : (2 : ℝ) ^ (-(3 * (e : ℤ) + 5)) = ((2 : ℝ) ^ (3 * e + 5))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg]
    congr 1
  unfold sampleCapRat sampleCap
  rw [hz]
  push_cast
  ring

/-- The rational sample is primitive recursive. -/
theorem primrec_sampleCapRat (κ τ : ℚ) :
    Primrec fun p : ℕ × ℚ => sampleCapRat κ τ p.1 p.2 := by
  have h1 : Primrec fun _ : ℕ × ℚ => κ * τ := Primrec.const (κ * τ)
  have h2 : Primrec fun p : ℕ × ℚ => 4 + p.2 :=
    Primrec.rat_add.comp (Primrec.const (4 : ℚ)) Primrec.snd
  have h3 : Primrec fun p : ℕ × ℚ => ((2 : ℚ) ^ (3 * p.1 + 5))⁻¹ :=
    Primrec.rat_inv_two_pow.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (3 : ℕ)) Primrec.fst)
        (Primrec.const (5 : ℕ)))
  exact (Primrec.rat_mul.comp (Primrec.rat_mul.comp h1 h2) h3).of_eq fun p => rfl

/-- For `0 < τ ≤ 1` and `y ∈ [0, 1]` the sample lies in `(0, 5/32]`. -/
theorem sampleCap_pos_le {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (e : ℕ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    0 < sampleCap τ e y ∧ sampleCap τ e y ≤ 5 / 32 := by
  obtain ⟨hy0, hy1⟩ := hy
  unfold sampleCap
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (e : ℤ) + 5)) := zpow_pos (by norm_num) _
  have h2le : (2 : ℝ) ^ (-(3 * (e : ℤ) + 5)) ≤ 1 / 32 := by
    calc (2 : ℝ) ^ (-(3 * (e : ℤ) + 5)) ≤ (2 : ℝ) ^ (-5 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 32 := by norm_num
  have hτy : τ * (4 + y) ≤ 5 := by
    nlinarith [mul_le_mul_of_nonneg_right hτ1 (by linarith : (0 : ℝ) ≤ 4 + y)]
  have hpos : 0 < τ * (4 + y) := mul_pos hτ (by linarith)
  constructor
  · exact mul_pos hpos h2pos
  · have key := mul_le_mul hτy h2le h2pos.le (by norm_num : (0 : ℝ) ≤ 5)
    linarith

namespace CapExcessData

variable {f : MvPolynomial (Cube m) ℚ} {B : ℚ} (h : CapExcessData f B)
include h

/-- **The samples of the cap excess are computable**: `D(κ q_e(y))` at rational `y ∈ [0, 1]`,
uniformly in `e`, for rational `0 < κ ≤ 2` and `0 < τ ≤ 1`. -/
theorem computableRealOn_capExcess_sampleCap {κ τ : ℚ} (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) :
    ComputableRealOn (fun p : ℕ × ℚ => capExcess f (κ * sampleCap τ p.1 p.2))
      {p | (p.2 : ℝ) ∈ Icc 0 1} := by
  refine (h.computableRealOn_capExcess.comp (primrec_sampleCapRat κ τ).to_comp
    fun p hp => ?_).congr fun p _ => by simp only [cast_sampleCapRat]
  obtain ⟨h0, h1⟩ := sampleCap_pos_le (τ := τ) (by exact_mod_cast hτ) (by exact_mod_cast hτ1)
    p.1 hp
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hκ2' : (κ : ℝ) ≤ 2 := by exact_mod_cast hκ2
  constructor
  · have : (0 : ℝ) < sampleCapRat κ τ p.1 p.2 := by
      rw [cast_sampleCapRat]; positivity
    exact_mod_cast this
  · have : (sampleCapRat κ τ p.1 p.2 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      rw [cast_sampleCapRat]; push_cast; nlinarith
    exact Rat.cast_le.1 this

/-- The cap excess moves by at most `(B/σ + 1)(δ - σ)` between the caps `0 < σ ≤ δ ≤ 1`. -/
theorem abs_capExcess_sub_le {σ δ : ℝ} (hσ : 0 < σ) (hσδ : σ ≤ δ) (hδ : δ ≤ 1) :
    |capExcess f δ - capExcess f σ| ≤ (B / σ + 1) * (δ - σ) := by
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have hδpos : 0 < δ := hσ.trans_le hσδ
  have ht : 0 ≤ δ - σ := sub_nonneg.2 hσδ
  have ha0 : 0 ≤ capMax (fun μ => aeval μ f) δ - capMax (fun μ => aeval μ f) σ :=
    sub_nonneg.2 (h.capMax_mono hσ.le hσδ)
  have ha1 : capMax (fun μ => aeval μ f) δ - capMax (fun μ => aeval μ f) σ
      ≤ B * (δ - σ) / δ := h.capMax_sub_capMax_le hσ.le hσδ hδ hδpos
  have ha2 : (B : ℝ) * (δ - σ) / δ ≤ B * (δ - σ) / σ :=
    div_le_div_of_nonneg_left (mul_nonneg hB ht) hσ hσδ
  have hk : (B : ℝ) * (δ - σ) / σ = (B / σ) * (δ - σ) := by ring
  have hBσ : 0 ≤ (B : ℝ) / σ := div_nonneg hB hσ.le
  have hc : ((B : ℝ) / σ + 1) * (δ - σ) = (B / σ) * (δ - σ) + (δ - σ) := by ring
  have hp : 0 ≤ (B / σ) * (δ - σ) := mul_nonneg hBσ ht
  have heq : capExcess f δ - capExcess f σ
      = (capMax (fun μ => aeval μ f) δ - capMax (fun μ => aeval μ f) σ) - (δ - σ) := by
    unfold capExcess; ring
  rw [heq, abs_sub_le_iff, hc]
  constructor <;> linarith

/-- **The samples of the cap excess are Lipschitz in `y ∈ [0, 1]`**, with a constant
independent of `e`. -/
theorem lipschitzOnWith_capExcess_sampleCap {κ τ : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (e : ℕ) :
    LipschitzOnWith (⌈B / 4⌉₊ + 1 : ℕ) (fun y => capExcess f (κ * sampleCap τ e y)) (Icc 0 1) := by
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have hC : (B : ℝ) / 4 ≤ ((⌈B / 4⌉₊ : ℕ) : ℝ) := by
    have : ((B / 4 : ℚ) : ℝ) ≤ (((⌈B / 4⌉₊ : ℕ) : ℚ) : ℝ) :=
      Rat.cast_le.2 (Nat.le_ceil (B / 4))
    push_cast at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = κ * (τ * (2 : ℝ) ^ (-(3 * (e : ℤ) + 5))) := ⟨_, rfl⟩
  have hsam : ∀ y : ℝ, κ * sampleCap τ e y = s * (4 + y) := fun y => by
    rw [hs]; unfold sampleCap; ring
  have hs0 : 0 < s := by
    rw [hs]
    exact mul_pos hκ (mul_pos hτ (zpow_pos (by norm_num) _))
  have hs1 : s ≤ 1 / 16 := by
    obtain ⟨hp, hle⟩ := sampleCap_pos_le (τ := τ) hτ hτ1 e
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨by norm_num, by norm_num⟩)
    have h1 := hsam 1
    have h2 : κ * sampleCap τ e 1 ≤ 2 * sampleCap τ e 1 :=
      mul_le_mul_of_nonneg_right hκ2 hp.le
    nlinarith
  have hD : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      |capExcess f (κ * sampleCap τ e b) - capExcess f (κ * sampleCap τ e a)|
        ≤ (((⌈B / 4⌉₊ : ℕ) : ℝ) + 1) * (b - a) := by
    intro a b ha hb hab
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    have hσpos : 0 < s * (4 + a) := mul_pos hs0 (by linarith)
    have hσ4 : 4 * s ≤ s * (4 + a) := by nlinarith [mul_nonneg hs0.le ha0]
    have hδ1 : s * (4 + b) ≤ 1 := by nlinarith [mul_nonneg hs0.le (sub_nonneg.2 hb1)]
    have hσδ : s * (4 + a) ≤ s * (4 + b) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0.le
    have hkey := abs_capExcess_sub_le h hσpos hσδ hδ1
    rw [hsam a, hsam b]
    refine hkey.trans ?_
    have hBσ : (B : ℝ) / (s * (4 + a)) ≤ B / (4 * s) :=
      div_le_div_of_nonneg_left hB (by linarith) hσ4
    have hnn : 0 ≤ s * (4 + b) - s * (4 + a) := sub_nonneg.2 hσδ
    have h1 : ((B : ℝ) / (s * (4 + a)) + 1) * (s * (4 + b) - s * (4 + a))
        ≤ ((B : ℝ) / (4 * s) + 1) * (s * (4 + b) - s * (4 + a)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have h2 : ((B : ℝ) / (4 * s) + 1) * (s * (4 + b) - s * (4 + a))
        = ((B : ℝ) / 4 + s) * (b - a) := by
      have hsne : s ≠ 0 := hs0.ne'
      field_simp
      ring
    rw [h2] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    linarith
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro y hy y' hy'
  simp only [Real.dist_eq]
  push_cast
  rcases le_total y y' with hyy | hyy
  · rw [abs_sub_comm (capExcess f (κ * sampleCap τ e y)), abs_sub_comm y,
      abs_of_nonneg (sub_nonneg.2 hyy)]
    exact hD y y' hy hy' hyy
  · rw [abs_of_nonneg (sub_nonneg.2 hyy)]
    exact hD y' y hy' hy hyy

end CapExcessData

end Wildness

end PosetLaws.Undecidability
