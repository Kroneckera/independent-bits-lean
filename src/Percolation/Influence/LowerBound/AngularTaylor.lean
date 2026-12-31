/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.ConeTable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor bounds for powered norms of exterior tests

We give the tangent bound and a second-order lower estimate along a line.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- Tangent line of the convex map `x ↦ x ^ (50 / 33)` at `a > 0`, in the form used by the angular
tangent bound: `a ^ (-16/33) * (q t - (q - 1) a²) ≤ b ^ q` whenever `t ≤ a b` and `b ≥ 0`. -/
private theorem tangent_real_aux {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : t ≤ a * b) :
    (a ^ 2) ^ (-(8 / 33 : ℝ)) * (expQ0 * t - (expQ0 - 1) * a ^ 2) ≤ b ^ expQ0 := by
  have ha0 : a ≠ 0 := ha.ne'
  have hq : expQ0 = 50 / 33 := rfl
  have hq0 : (0 : ℝ) ≤ expQ0 := by rw [hq]; norm_num
  have hK : (a ^ 2) ^ (-(8 / 33 : ℝ)) = a ^ (-(16 / 33 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
  have hKpos : 0 < a ^ (-(16 / 33 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hKa2 : a ^ (-(16 / 33 : ℝ)) * a ^ 2 = a ^ expQ0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha, hq]; norm_num
  have hPpos : 0 < a ^ expQ0 := Real.rpow_pos_of_pos ha _
  have hbern : 1 + expQ0 * (b / a - 1) ≤ (b / a) ^ expQ0 := by
    have hs : (-1 : ℝ) ≤ b / a - 1 := by linarith [div_nonneg hb ha.le]
    have hp : (1 : ℝ) ≤ expQ0 := by rw [hq]; norm_num
    have h := one_add_mul_self_le_rpow_one_add hs hp
    have e : (1 + (b / a - 1)) = b / a := by ring
    rwa [e] at h
  have hdiv : a ^ expQ0 * (b / a) ^ expQ0 = b ^ expQ0 := by
    have e : a * (b / a) = b := by field_simp
    rw [← Real.mul_rpow ha.le (div_nonneg hb ha.le), e]
  have h1 : a ^ (-(16 / 33 : ℝ)) * (expQ0 * t - (expQ0 - 1) * a ^ 2) ≤
      a ^ (-(16 / 33 : ℝ)) * (expQ0 * (a * b) - (expQ0 - 1) * a ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left ht hq0]) hKpos.le
  have h2 : a ^ (-(16 / 33 : ℝ)) * (expQ0 * (a * b) - (expQ0 - 1) * a ^ 2) =
      a ^ expQ0 * (expQ0 * (b / a) - (expQ0 - 1)) := by
    rw [← hKa2]
    field_simp
  have h3 : a ^ expQ0 * (expQ0 * (b / a) - (expQ0 - 1)) ≤ a ^ expQ0 * (b / a) ^ expQ0 :=
    mul_le_mul_of_nonneg_left (by linarith) hPpos.le
  rw [hK]
  calc a ^ (-(16 / 33 : ℝ)) * (expQ0 * t - (expQ0 - 1) * a ^ 2)
      ≤ a ^ (-(16 / 33 : ℝ)) * (expQ0 * (a * b) - (expQ0 - 1) * a ^ 2) := h1
    _ = a ^ expQ0 * (expQ0 * (b / a) - (expQ0 - 1)) := h2
    _ ≤ a ^ expQ0 * (b / a) ^ expQ0 := h3
    _ = b ^ expQ0 := hdiv

/-- Lower tangent estimate for the norm raised to the reference power. -/
theorem tangent_hNorm_rpow_le {w z : Fin 4 → ℝ} (hw : 0 < GForm w) :
    GForm w ^ (-(8 / 33 : ℝ)) * (expQ0 * hInner w z - (expQ0 - 1) * GForm w) ≤
      hNorm z ^ expQ0 := by
  have ha : 0 < hNorm w := by unfold hNorm; exact Real.sqrt_pos.mpr hw
  have hGa : GForm w = hNorm w ^ 2 := (hNorm_sq w).symm
  have hI : hInner w z ≤ hNorm w * hNorm z := le_trans (le_abs_self _) (abs_hInner_le w z)
  rw [hGa]
  exact tangent_real_aux ha (hNorm_nonneg z) hI

/-- The line `t ↦ GForm (z₀ + t v)` in scalar form, with `g0 = GForm z₀`, `h0 = [z₀, v]`,
`GV = GForm v`. -/
private noncomputable def s2G (g0 h0 GV t : ℝ) : ℝ := g0 + 2 * t * h0 + t ^ 2 * GV

/-- Half the derivative of `s2G`: `t ↦ [z₀ + t v, v]` in scalar form. -/
private noncomputable def s2I (h0 GV t : ℝ) : ℝ := h0 + t * GV

/-- First derivative of `s2G ^ (25/33)`: `expQ0 · s2G ^ (-8/33) · s2I`. -/
private noncomputable def s2P1 (g0 h0 GV t : ℝ) : ℝ :=
  expQ0 * s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) * s2I h0 GV t

/-- Second derivative of `s2G ^ (25/33)`. -/
private noncomputable def s2P2 (g0 h0 GV t : ℝ) : ℝ :=
  expQ0 * (s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) * GV -
    16 / 33 * s2G g0 h0 GV t ^ (-(41 / 33 : ℝ)) * s2I h0 GV t ^ 2)

/-- Taylor remainder of `s2G ^ (25/33)` at `t`, minus the cubic `κ₀ t²/2 + κ₁ t³/6`. -/
private noncomputable def s2E (g0 h0 GV κ₀ κ₁ t : ℝ) : ℝ :=
  s2G g0 h0 GV t ^ (25 / 33 : ℝ) - s2G g0 h0 GV 0 ^ (25 / 33 : ℝ) -
    s2P1 g0 h0 GV 0 * t - (κ₀ * t ^ 2 / 2 + κ₁ * t ^ 3 / 6)

/-- Derivative of `s2E` minus its linear part `κ₀ t + κ₁ t²/2`. -/
private noncomputable def s2F (g0 h0 GV κ₀ κ₁ t : ℝ) : ℝ :=
  s2P1 g0 h0 GV t - s2P1 g0 h0 GV 0 - κ₀ * t - κ₁ * t ^ 2 / 2

/-- Derivative of the scalar line `s2G`. -/
private theorem s2_hasDerivAt_G (g0 h0 GV t : ℝ) :
    HasDerivAt (fun x => s2G g0 h0 GV x) (2 * s2I h0 GV t) t := by
  have a : HasDerivAt (fun x : ℝ => 2 * x * h0) (2 * h0) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).mul_const h0
  have b : HasDerivAt (fun x : ℝ => x ^ 2 * GV) (2 * t * GV) t := by
    simpa using (hasDerivAt_pow 2 t).mul_const GV
  refine ((a.const_add g0).add b).congr_deriv ?_
  unfold s2I
  ring

/-- Derivative of the scalar affine map `s2I`. -/
private theorem s2_hasDerivAt_I (h0 GV t : ℝ) :
    HasDerivAt (fun x => s2I h0 GV x) GV t := by
  have a : HasDerivAt (fun x : ℝ => x * GV) GV t := by
    simpa using (hasDerivAt_id' t).mul_const GV
  exact a.const_add h0

/-- Derivative of `s2G ^ (25/33)`. -/
private theorem s2_hasDerivAt_P0 (g0 h0 GV t : ℝ) (hpos : 0 < s2G g0 h0 GV t) :
    HasDerivAt (fun x => s2G g0 h0 GV x ^ (25 / 33 : ℝ)) (s2P1 g0 h0 GV t) t := by
  have h := (s2_hasDerivAt_G g0 h0 GV t).rpow_const (p := 25 / 33) (Or.inl hpos.ne')
  convert h using 1
  unfold s2P1 expQ0
  rw [show (25 / 33 : ℝ) - 1 = -(8 / 33) by norm_num]
  ring

/-- Derivative of `s2P1`. -/
private theorem s2_hasDerivAt_P1 (g0 h0 GV t : ℝ) (hpos : 0 < s2G g0 h0 GV t) :
    HasDerivAt (fun x => s2P1 g0 h0 GV x) (s2P2 g0 h0 GV t) t := by
  have hR := (s2_hasDerivAt_G g0 h0 GV t).rpow_const (p := -(8 / 33)) (Or.inl hpos.ne')
  have h := (hR.const_mul expQ0).mul (s2_hasDerivAt_I h0 GV t)
  refine h.congr_deriv ?_
  unfold s2P2
  rw [show -(8 / 33 : ℝ) - 1 = -(41 / 33) by norm_num]
  ring

/-- Tangent line of `u ↦ u ^ (-(16/33))` at `u₀ > 0`, evaluated at `u > 0`: the power is convex. -/
private theorem s2_tangent {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) :
    u₀ ^ (-(16 / 33 : ℝ)) * (1 + 16 / 33 - 16 / 33 * (u / u₀)) ≤ u ^ (-(16 / 33 : ℝ)) := by
  have hu0' : u₀ ≠ 0 := hu₀.ne'
  have hx : 0 < u / u₀ := div_pos hu hu₀
  have hu_eq : u = u₀ * (u / u₀) := by field_simp
  have hy : 0 < (u / u₀) ^ (16 / 33 : ℝ) := Real.rpow_pos_of_pos hx _
  have hB := rpow_one_add_le_one_add_mul_self (s := u / u₀ - 1) (by linarith) (p := 16 / 33)
    (by norm_num) (by norm_num)
  rw [show (1 + (u / u₀ - 1)) = u / u₀ by ring] at hB
  have key : 1 + 16 / 33 - 16 / 33 * (u / u₀) ≤ ((u / u₀) ^ (16 / 33 : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hy]
    by_cases hN : 0 ≤ 1 + 16 / 33 - 16 / 33 * (u / u₀)
    · nlinarith [mul_le_mul_of_nonneg_left hB hN,
        sq_nonneg (1 + 16 / 33 - 16 / 33 * (u / u₀) - 1)]
    · nlinarith [mul_pos (neg_pos.2 (not_le.1 hN)) hy]
  have hpow : u ^ (-(16 / 33 : ℝ)) = u₀ ^ (-(16 / 33 : ℝ)) * (u / u₀) ^ (-(16 / 33 : ℝ)) := by
    conv_lhs => rw [hu_eq]
    exact Real.mul_rpow hu₀.le hx.le
  rw [hpow, Real.rpow_neg hx.le]
  exact mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hu₀.le _)

/-- Pointwise comparison: the second derivative of `s2G ^ (25/33)` dominates
`c · L ^ (-16/33)` where `L = (1 - t) B + t A` bounds `√(s2G t)` from above. -/
private theorem s2_pointwise {g0 h0 GV A B t : ℝ} (hGV : 0 ≤ GV) (hB0 : 0 < B) (hA0 : 0 < A)
    (hcs : h0 ^ 2 ≤ g0 * GV) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < s2G g0 h0 GV t)
    (hle : s2G g0 h0 GV t ≤ ((1 - t) * B + t * A) ^ 2) :
    expQ0 * (expQ0 - 1) * GV * ((1 - t) * B + t * A) ^ (-(16 / 33 : ℝ)) ≤
      s2P2 g0 h0 GV t := by
  have hL : 0 < (1 - t) * B + t * A := by
    have hm : 0 < min A B := lt_min hA0 hB0
    have h1 : min A B ≤ (1 - t) * B + t * A := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (min_le_right A B)),
        mul_nonneg ht.1 (sub_nonneg.2 (min_le_left A B))]
    linarith
  have hIG : s2I h0 GV t ^ 2 ≤ s2G g0 h0 GV t * GV := by
    unfold s2G s2I
    nlinarith [hcs]
  have hpw : s2G g0 h0 GV t ^ (-(41 / 33 : ℝ)) * s2G g0 h0 GV t =
      s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) := by
    rw [show (-(8 / 33 : ℝ)) = -(41 / 33) + 1 by norm_num, Real.rpow_add_one hpos.ne']
  have hb : s2G g0 h0 GV t ^ (-(41 / 33 : ℝ)) * s2I h0 GV t ^ 2 ≤
      s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) * GV := by
    calc s2G g0 h0 GV t ^ (-(41 / 33 : ℝ)) * s2I h0 GV t ^ 2
        ≤ s2G g0 h0 GV t ^ (-(41 / 33 : ℝ)) * (s2G g0 h0 GV t * GV) :=
          mul_le_mul_of_nonneg_left hIG (Real.rpow_nonneg hpos.le _)
      _ = s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) * GV := by rw [← hpw]; ring
  have hlow : expQ0 * (expQ0 - 1) * GV * s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) ≤
      s2P2 g0 h0 GV t := by
    have hq : expQ0 - 1 = 17 / 33 := by unfold expQ0; norm_num
    have hexp0 : (0 : ℝ) ≤ expQ0 := by unfold expQ0; norm_num
    have hm := mul_le_mul_of_nonneg_left hb hexp0
    unfold s2P2
    rw [hq]
    linarith [hm]
  have hcmp : ((1 - t) * B + t * A) ^ (-(16 / 33 : ℝ)) ≤
      s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(8 / 33 : ℝ)) ≤ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le,
      show ((2 : ℕ) : ℝ) * (-(8 / 33 : ℝ)) = -(16 / 33) by norm_num] at h
    exact h
  have hc0 : 0 ≤ expQ0 * (expQ0 - 1) * GV := by
    have : (0 : ℝ) ≤ expQ0 * (expQ0 - 1) := by unfold expQ0; norm_num
    exact mul_nonneg this hGV
  calc expQ0 * (expQ0 - 1) * GV * ((1 - t) * B + t * A) ^ (-(16 / 33 : ℝ))
      ≤ expQ0 * (expQ0 - 1) * GV * s2G g0 h0 GV t ^ (-(8 / 33 : ℝ)) :=
        mul_le_mul_of_nonneg_left hcmp hc0
    _ ≤ s2P2 g0 h0 GV t := hlow

/-- Second-order lower bound for the scalar model `s2G ^ (25/33)` on `[0, 1]`, with tangent
cubic `κ₀ t²/2 + κ₁ t³/6` and `κ`-coefficients from the tangent of `u ↦ u^(-16/33)` at
`u = (2B + A)/3`. -/
private theorem s2_scalar {g0 h0 GV A B R : ℝ} (hGV : 0 ≤ GV) (hB0 : 0 < B) (hA0 : 0 < A)
    (hR : (2 * B + A) / 3 ≤ R) (hcs : h0 ^ 2 ≤ g0 * GV)
    (hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < s2G g0 h0 GV t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, s2G g0 h0 GV t ≤ ((1 - t) * B + t * A) ^ 2) :
    s2G g0 h0 GV 0 ^ (25 / 33 : ℝ) + expQ0 * s2G g0 h0 GV 0 ^ (-(8 / 33 : ℝ)) * s2I h0 GV 0 +
        (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * R ^ (expQ0 - 2) * GV ≤
      s2G g0 h0 GV 1 ^ (25 / 33 : ℝ) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 * B + A) / 3 := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; linarith
  have hne : 2 * B + A ≠ 0 := (by linarith : (0 : ℝ) < 2 * B + A).ne'
  have huR : u ≤ R := hu ▸ hR
  have hc0 : 0 ≤ expQ0 * (expQ0 - 1) * GV := by
    have : (0 : ℝ) ≤ expQ0 * (expQ0 - 1) := by unfold expQ0; norm_num
    exact mul_nonneg this hGV
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ : ℝ, κ = expQ0 * (expQ0 - 1) * GV * u ^ (-(16 / 33 : ℝ)) *
      (1 + 16 / 33 - 16 / 33 * (B / u)) := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℝ, κ = expQ0 * (expQ0 - 1) * GV * u ^ (-(16 / 33 : ℝ)) *
      (16 / 33 / u) * (B - A) := ⟨_, rfl⟩
  have hT : ∀ t : ℝ, expQ0 * (expQ0 - 1) * GV * u ^ (-(16 / 33 : ℝ)) *
      (1 + 16 / 33 - 16 / 33 * (((1 - t) * B + t * A) / u)) = κ₀ + κ₁ * t := by
    intro t
    rw [hκ₀, hκ₁]
    ring
  have hk : κ₀ / 2 + κ₁ / 6 = expQ0 * (expQ0 - 1) * GV * u ^ (-(16 / 33 : ℝ)) / 2 := by
    rw [hκ₀, hκ₁, hu]
    field_simp
    ring
  -- the second-derivative bound with the tangent cubic
  have hF2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ s2P2 g0 h0 GV t - κ₀ - κ₁ * t := by
    intro t ht
    have hL : 0 < (1 - t) * B + t * A := by
      have hm : 0 < min A B := lt_min hA0 hB0
      have h1 : min A B ≤ (1 - t) * B + t * A := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (min_le_right A B)),
          mul_nonneg ht.1 (sub_nonneg.2 (min_le_left A B))]
      linarith
    have h1 := s2_pointwise hGV hB0 hA0 hcs ht (hpos t ht) (hle t ht)
    have h2 := s2_tangent (u := (1 - t) * B + t * A) (u₀ := u) hL hu0
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have h4 := hT t
    linarith
  -- the remainder function and its derivatives
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (s2F g0 h0 GV κ₀ κ₁) (s2P2 g0 h0 GV t - κ₀ - κ₁ * t) t := by
    intro t ht
    have h1 := s2_hasDerivAt_P1 g0 h0 GV t (hpos t ht)
    have h2 := (h1.sub_const (s2P1 g0 h0 GV 0)).sub ((hasDerivAt_id' t).const_mul κ₀)
    have h3 := h2.sub (((hasDerivAt_pow 2 t).const_mul κ₁).div_const 2)
    refine h3.congr_deriv ?_
    norm_num
    ring
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (s2E g0 h0 GV κ₀ κ₁) (s2F g0 h0 GV κ₀ κ₁ t) t := by
    intro t ht
    have h1 := s2_hasDerivAt_P0 g0 h0 GV t (hpos t ht)
    have h2 := (h1.sub_const (s2G g0 h0 GV 0 ^ (25 / 33 : ℝ))).sub
      ((hasDerivAt_id' t).const_mul (s2P1 g0 h0 GV 0))
    have h3 := h2.sub ((((hasDerivAt_pow 2 t).const_mul κ₀).div_const 2).add
      (((hasDerivAt_pow 3 t).const_mul κ₁).div_const 6))
    refine h3.congr_deriv ?_
    unfold s2F
    norm_num
    ring
  -- monotonicity on [0, 1]
  have hF_mono : MonotoneOn (s2F g0 h0 GV κ₀ κ₁) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t => s2P2 g0 h0 GV t - κ₀ - κ₁ * t)
    · intro t ht
      exact (hF_deriv t ht).continuousAt.continuousWithinAt
    · intro x hx
      exact (hF_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact hF2 x (interior_subset hx)
  have hE_mono : MonotoneOn (s2E g0 h0 GV κ₀ κ₁) (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := s2F g0 h0 GV κ₀ κ₁)
    · intro t ht
      exact (hE_deriv t ht).continuousAt.continuousWithinAt
    · intro x hx
      exact (hE_deriv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
      have hF0 : s2F g0 h0 GV κ₀ κ₁ 0 = 0 := by simp [s2F]
      have hmono := hF_mono (Set.left_mem_Icc.2 zero_le_one) hx01 hx01.1
      linarith
  -- conclude at t = 1
  have hE0 : s2E g0 h0 GV κ₀ κ₁ 0 = 0 := by simp [s2E]
  have hE1 := hE_mono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  have e1 : s2E g0 h0 GV κ₀ κ₁ 1 = s2G g0 h0 GV 1 ^ (25 / 33 : ℝ) -
      s2G g0 h0 GV 0 ^ (25 / 33 : ℝ) - s2P1 g0 h0 GV 0 - (κ₀ / 2 + κ₁ / 6) := by
    unfold s2E
    ring
  have hP : s2P1 g0 h0 GV 0 = expQ0 * s2G g0 h0 GV 0 ^ (-(8 / 33 : ℝ)) * s2I h0 GV 0 := rfl
  have hRu : R ^ (expQ0 - 2) ≤ u ^ (-(16 / 33 : ℝ)) := by
    have he : expQ0 - 2 = -(16 / 33 : ℝ) := by unfold expQ0; norm_num
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos hu0 huR (by norm_num)
  have hfin := mul_le_mul_of_nonneg_left hRu hc0
  linarith [hE0, hE1, e1, hk, hfin, hP]

/-- Square-root form of the exponent: `hNorm h ^ q = GForm h ^ (25/33)` for `q = 50/33`. -/
theorem s2_hNorm_rpow (h : Fin 4 → ℝ) : hNorm h ^ expQ0 = GForm h ^ (25 / 33 : ℝ) := by
  unfold hNorm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (GForm_nonneg h)]
  congr 1
  unfold expQ0
  norm_num

/-- Linearity of `mulMat` in the row argument along a line. -/
private theorem s2_mulMat_line (s d : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) (t : ℝ) :
    mulMat (s + t • d) H = mulMat s H + t • mulMat d H := by
  funext v
  simp only [mulMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- `GForm` along a line in scalar form. -/
private theorem s2_GForm_line (z v : Fin 4 → ℝ) (t : ℝ) :
    GForm (z + t • v) = s2G (GForm z) (hInner z v) (GForm v) t := by
  unfold s2G GForm
  simp only [hInner_add_left, hInner_add_right, hInner_smul_left, hInner_smul_right,
    hInner_symm v z]
  ring

/-- `LForm²` is a lower bound for `GForm`. -/
private theorem s2_GForm_ge (h : Fin 4 → ℝ) : LForm h ^ 2 ≤ GForm h := by
  have hsum : 0 ≤ (∑ i : Fin 3, angPart h i * angPart h i) / 5 :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
  unfold GForm hInner
  rw [sq]
  linarith

/-- Second-order lower bound on the powered norm along a line of tests. -/
theorem hNorm_rpow_second_order_ge {s d : Fin 4 → ℝ} {H : Fin 4 → Fin 4 → ℝ} {A B R : ℝ}
    (hLpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < LForm (mulMat (s + t • d) H))
    (hB : hNorm (mulMat s H) ≤ B) (hA : hNorm (mulMat (s + d) H) ≤ A)
    (hB0 : 0 < B) (hA0 : 0 < A) (hR : (2 * B + A) / 3 ≤ R) :
    hNorm (mulMat s H) ^ expQ0 +
        expQ0 * GForm (mulMat s H) ^ (-(8 / 33 : ℝ)) * hInner (mulMat s H) (mulMat d H) +
        (1 / 2 : ℝ) * expQ0 * (expQ0 - 1) * R ^ (expQ0 - 2) * GForm (mulMat d H) ≤
      hNorm (mulMat (s + d) H) ^ expQ0 := by
  have hG : ∀ t : ℝ, GForm (mulMat (s + t • d) H) =
      s2G (GForm (mulMat s H)) (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) t := by
    intro t
    rw [s2_mulMat_line s d H t]
    exact s2_GForm_line _ _ t
  have hseg : ∀ t : ℝ, mulMat (s + t • d) H =
      (1 - t) • mulMat s H + t • mulMat (s + d) H := by
    intro t
    have h1 : mulMat (s + d) H = mulMat s H + mulMat d H := by
      have := s2_mulMat_line s d H 1
      simpa using this
    rw [h1, s2_mulMat_line s d H t]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcs : hInner (mulMat s H) (mulMat d H) ^ 2 ≤
      GForm (mulMat s H) * GForm (mulMat d H) := by
    have h1 := abs_hInner_le (mulMat s H) (mulMat d H)
    have h2 : hInner (mulMat s H) (mulMat d H) ^ 2 ≤
        (hNorm (mulMat s H) * hNorm (mulMat d H)) ^ 2 := by
      rw [← sq_abs (hInner (mulMat s H) (mulMat d H))]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [mul_pow, hNorm_sq, hNorm_sq] at h2
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < s2G (GForm (mulMat s H)) (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) t := by
    intro t ht
    rw [← hG t]
    have h1 := pow_pos (hLpos t ht) 2
    have h2 := s2_GForm_ge (mulMat (s + t • d) H)
    linarith
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      s2G (GForm (mulMat s H)) (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) t ≤
        ((1 - t) * B + t * A) ^ 2 := by
    intro t ht
    rw [← hG t, ← hNorm_sq]
    apply pow_le_pow_left₀ (hNorm_nonneg _)
    rw [hseg t]
    refine le_trans (hNorm_add_le _ _) ?_
    rw [hNorm_smul, hNorm_smul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]),
      abs_of_nonneg ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 1 - t by linarith [ht.2]),
      mul_le_mul_of_nonneg_left hA ht.1]
  have key := s2_scalar (GForm_nonneg _) hB0 hA0 hR hcs hpos hle
  have e0 : s2G (GForm (mulMat s H)) (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) 0 =
      GForm (mulMat s H) := by
    simp [s2G]
  have eI : s2I (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) 0 =
      hInner (mulMat s H) (mulMat d H) := by
    simp [s2I]
  have e1 : s2G (GForm (mulMat s H)) (hInner (mulMat s H) (mulMat d H)) (GForm (mulMat d H)) 1 =
      GForm (mulMat (s + d) H) := by
    have h := hG 1
    simp only [one_smul] at h
    exact h.symm
  rw [e0, eI, e1] at key
  rw [s2_hNorm_rpow, s2_hNorm_rpow]
  exact key

end Percolation.Influence.LowerBound
