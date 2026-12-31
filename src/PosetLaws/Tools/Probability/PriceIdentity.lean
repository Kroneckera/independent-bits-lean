/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.WeakOrders
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Compare

/-!
# The price identity

A type `X` is compared with two opponents. The signs are the values `<`, `=`, `>` of `Ordering`.
Random variables `D b`, `U c`, `V d ≥ 0` with `∑ D = ∑ U = ∑ V = 1` stand for the sign `b` between
the opponents, for the chance that `X` shows the sign `c` against the first one, and for the chance
that a second draw of `X` shows the sign `d` against the second one. Some reports `(b; c, d)` are
impossible for one draw. The sum of `E[D b * U c * V d]` over the five impossible reports for the
side `<` and the five for the side `>` is the *price* (`price`).

Suppose that the chances are those of `1 / s` equally likely names. Then the price is the price of
these names, `doubleWeight s = (1 - s) (1 + 3 s) (1 - 2 s) / 6` (`Tools/Combinatorics/WeakOrders`),
plus the variance `E[D₌ (U₌ - s)²]` of a tie (`price_eq`). So it is never lower than
`doubleWeight s`, and if it is equal to it, then the chance of a tie is `s` wherever the opponents
tie. If the hypotheses hold up to errors `δ`, then the identity holds up to `7 δ`
(`abs_price_sub_le`).
-/

@[expose] public section

open MeasureTheory

namespace PosetLaws.Tools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {D U V : Ordering → Ω → ℝ} {s δ : ℝ}

/-- The price of contradictory reports: the sum over the strict signs `a`, with the opposite sign
`ā`, of the means of `D b * U c * V d` for the reports `(a; a, =)`, `(a; a, ā)`, `(ā; =, a)`,
`(ā; ā, a)` and `(=; a, ā)`. -/
noncomputable def price (μ : Measure Ω) (D U V : Ordering → Ω → ℝ) : ℝ :=
  ∑ a ∈ {Ordering.lt, Ordering.gt},
    (∫ ω, D a ω * U a ω * V .eq ω ∂μ + ∫ ω, D a ω * U a ω * V a.swap ω ∂μ +
      ∫ ω, D a.swap ω * U .eq ω * V a ω ∂μ + ∫ ω, D a.swap ω * U a.swap ω * V a ω ∂μ +
        ∫ ω, D .eq ω * U a ω * V a.swap ω ∂μ)

/-- **The price identity, with errors.** Let `D`, `U`, `V` be the signs and chances of a comparison
of two opponents and of two draws with them, and let the following hold up to errors `δ`: the
opponents tie with probability `s`; a tie of the opponents and of the first draw has probability
`s²`; where the opponents tie, both draws tie with the same chance; one draw is below both opponents
with probability `nameBelow s`, and also above both; two draws are below their opponents with
probability `((1 - s) / 2)²`, and also above. Then the price is
`doubleWeight s + E[D₌ (U₌ - s)²]` up to `7 δ`. -/
theorem abs_price_sub_le [IsProbabilityMeasure μ] (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hDm : ∀ b, Measurable (D b)) (hUm : ∀ c, Measurable (U c)) (hVm : ∀ d, Measurable (V d))
    (hD0 : ∀ b ω, 0 ≤ D b ω) (hU0 : ∀ c ω, 0 ≤ U c ω) (hV0 : ∀ d ω, 0 ≤ V d ω)
    (hD1 : ∀ ω, D .lt ω + D .eq ω + D .gt ω = 1) (hU1 : ∀ ω, U .lt ω + U .eq ω + U .gt ω = 1)
    (hV1 : ∀ ω, V .lt ω + V .eq ω + V .gt ω = 1)
    (hD : |∫ ω, D .eq ω ∂μ - s| ≤ δ) (hDU : |∫ ω, D .eq ω * U .eq ω ∂μ - s ^ 2| ≤ δ)
    (hUV : ∫ ω, D .eq ω * |U .eq ω - V .eq ω| ∂μ ≤ δ)
    (h1 : ∀ a ∈ ({.lt, .gt} : Finset Ordering),
      |∫ ω, ((D a ω + D .eq ω) * U a ω + D a.swap ω * V a ω) ∂μ - nameBelow s| ≤ δ)
    (h2 : ∀ a ∈ ({.lt, .gt} : Finset Ordering),
      |∫ ω, U a ω * V a ω ∂μ - ((1 - s) / 2) ^ 2| ≤ δ) :
    |price μ D U V - (doubleWeight s + ∫ ω, D .eq ω * (U .eq ω - s) ^ 2 ∂μ)| ≤ 7 * δ := by
  have hle {W : Ordering → Ω → ℝ} (h0 : ∀ b ω, 0 ≤ W b ω)
      (h1 : ∀ ω, W .lt ω + W .eq ω + W .gt ω = 1) (b : Ordering) (ω : Ω) : W b ω ≤ 1 := by
    have := h0 .lt ω; have := h0 .eq ω; have := h0 .gt ω; have := h1 ω
    cases b <;> linarith
  have hDle := hle hD0 hD1
  have hUle := hle hU0 hU1
  have hVle := hle hV0 hV1
  -- all functions below are measurable and bounded, hence integrable
  have hbdd {f : Ω → ℝ} (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
      Integrable f μ :=
    .of_bound hf.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h0 ω)]; exact h1 ω)
  have hDi (b) : Integrable (D b) μ := hbdd (hDm b) (hD0 b) (hDle b)
  have hprod {f : Ω → ℝ} (hf : Integrable f μ) {W : Ordering → Ω → ℝ} (hWm : ∀ b, Measurable (W b))
      (h0 : ∀ b ω, 0 ≤ W b ω) (h1 : ∀ b ω, W b ω ≤ 1) (b : Ordering) :
      Integrable (fun ω => f ω * W b ω) μ :=
    hf.mul_bdd (c := 1) (hWm b).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (h0 b ω)]; exact h1 b ω)
  have hDUi (b c) : Integrable (fun ω => D b ω * U c ω) μ := hprod (hDi b) hUm hU0 hUle c
  have hDVi (b d) : Integrable (fun ω => D b ω * V d ω) μ := hprod (hDi b) hVm hV0 hVle d
  have hDUVi (b c d) : Integrable (fun ω => D b ω * U c ω * V d ω) μ :=
    hprod (hDUi b c) hVm hV0 hVle d
  have hUVi (c d) : Integrable (fun ω => U c ω * V d ω) μ :=
    hprod (hbdd (hUm c) (hU0 c) (hUle c)) hVm hV0 hVle d
  have hAi (a : Ordering) :
      Integrable (fun ω => (D a ω + D .eq ω) * U a ω + D a.swap ω * V a ω) μ := by
    simp only [add_mul]
    exact ((hDUi _ _).add (hDUi _ _)).add (hDVi _ _)
  have hq : Integrable (fun ω => D .eq ω * (U .eq ω - s) ^ 2) μ := by
    refine (((hprod (hDUi .eq .eq) hUm hU0 hUle .eq).sub ((hDUi .eq .eq).const_mul (2 * s))).add
      ((hDi .eq).const_mul (s ^ 2))).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hr : Integrable (fun ω => D .eq ω * (1 - U .eq ω) * (U .eq ω - V .eq ω)) μ := by
    refine ((((hDUi .eq .eq).sub (hDVi .eq .eq)).sub (hprod (hDUi .eq .eq) hUm hU0 hUle .eq)).add
      (hDUVi .eq .eq .eq)).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  -- one draw minus two draws, for one side
  have hside (a : Ordering) (ha : a ∈ ({.lt, .gt} : Finset Ordering)) :
      ∫ ω, D a ω * U a ω * V .eq ω ∂μ + ∫ ω, D a ω * U a ω * V a.swap ω ∂μ +
        ∫ ω, D a.swap ω * U .eq ω * V a ω ∂μ + ∫ ω, D a.swap ω * U a.swap ω * V a ω ∂μ +
          ∫ ω, D .eq ω * U a ω * V a.swap ω ∂μ =
      ∫ ω, ((D a ω + D .eq ω) * U a ω + D a.swap ω * V a ω) ∂μ - ∫ ω, U a ω * V a ω ∂μ -
        ∫ ω, D .eq ω * U a ω * V .eq ω ∂μ := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← integral_add (hDUVi _ _ _) (hDUVi _ _ _),
      ← integral_add ((hDUVi _ _ _).fun_add (hDUVi _ _ _)) (hDUVi _ _ _),
      ← integral_add (((hDUVi _ _ _).fun_add (hDUVi _ _ _)).fun_add (hDUVi _ _ _)) (hDUVi _ _ _),
      ← integral_add ((((hDUVi _ _ _).fun_add (hDUVi _ _ _)).fun_add (hDUVi _ _ _)).fun_add
        (hDUVi _ _ _)) (hDUVi _ _ _),
      ← integral_add (((((hDUVi _ _ _).fun_add (hDUVi _ _ _)).fun_add (hDUVi _ _ _)).fun_add
        (hDUVi _ _ _)).fun_add (hDUVi _ _ _)) (hDUVi _ _ _),
      ← integral_add ((((((hDUVi _ _ _).fun_add (hDUVi _ _ _)).fun_add (hDUVi _ _ _)).fun_add
        (hDUVi _ _ _)).fun_add (hDUVi _ _ _)).fun_add (hDUVi _ _ _)) (hUVi _ _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hthree {W : Ordering → Ω → ℝ} (h : ∀ ω, W .lt ω + W .eq ω + W .gt ω = 1) :
        W .eq ω = 1 - W a ω - W a.swap ω := by
      rcases Finset.mem_insert.1 ha with rfl | ha
      · simp only [Ordering.swap_lt]; linarith [h ω]
      · rw [Finset.mem_singleton.1 ha]; simp only [Ordering.swap_gt]; linarith [h ω]
    simp only [hthree hD1, hthree hU1, hthree hV1]
    ring
  -- the extra term is a variance
  have hextra : ∫ ω, D .eq ω * U .lt ω * V .eq ω ∂μ + ∫ ω, D .eq ω * U .gt ω * V .eq ω ∂μ +
      ∫ ω, D .eq ω * (U .eq ω - s) ^ 2 ∂μ +
        ∫ ω, D .eq ω * (1 - U .eq ω) * (U .eq ω - V .eq ω) ∂μ =
      (1 - 2 * s) * ∫ ω, D .eq ω * U .eq ω ∂μ + s ^ 2 * ∫ ω, D .eq ω ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hDUVi _ _ _) (hDUVi _ _ _),
      ← integral_add ((hDUVi _ _ _).fun_add (hDUVi _ _ _)) hq,
      ← integral_add (((hDUVi _ _ _).fun_add (hDUVi _ _ _)).fun_add hq) hr,
      ← integral_add ((hDUi _ _).const_mul _) ((hDi _).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have h₂ : U .gt ω = 1 - U .lt ω - U .eq ω := by linarith [hU1 ω]
    simp only [h₂]
    ring
  have hr_le : |∫ ω, D .eq ω * (1 - U .eq ω) * (U .eq ω - V .eq ω) ∂μ| ≤ δ := by
    refine (abs_integral_le_integral_abs).trans (le_trans (integral_mono hr.abs ?_ fun ω => ?_) hUV)
    · refine ((hDUi .eq .eq).sub (hDVi .eq .eq)).abs.congr (ae_of_all _ fun ω => ?_)
      simp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hD0 _ ω)]
    · simp only
      rw [abs_mul, abs_mul, abs_of_nonneg (hD0 _ ω), abs_of_nonneg (sub_nonneg.2 (hUle _ ω))]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hD0 _ ω)
        (sub_le_self _ (hU0 _ ω))) (abs_nonneg _)
  have hm : |(1 - 2 * s) * (∫ ω, D .eq ω * U .eq ω ∂μ - s ^ 2)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)).trans hDU
  have hd : |s ^ 2 * (∫ ω, D .eq ω ∂μ - s)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg (sq_nonneg s)]; exact pow_le_one₀ hs.1 hs.2)).trans hD
  rw [price, Finset.sum_congr rfl hside, Finset.sum_pair (by decide)]
  have h1l := h1 .lt (by simp)
  have h1g := h1 .gt (by simp)
  have h2l := h2 .lt (by simp)
  have h2g := h2 .gt (by simp)
  have hpoly : 2 * nameBelow s - 2 * ((1 - s) / 2) ^ 2 = doubleWeight s + s ^ 2 * (1 - s) := by
    rw [nameBelow, doubleWeight]
    ring
  rw [abs_le] at hr_le hm hd h1l h1g h2l h2g ⊢
  constructor <;> linarith [hr_le.1, hr_le.2, hm.1, hm.2, hd.1, hd.2, h1l.1, h1l.2, h1g.1, h1g.2,
    h2l.1, h2l.2, h2g.1, h2g.2]

/-- **The price identity.** Let `D`, `U`, `V` be the signs and chances of a comparison of two
opponents and of two draws with them, and suppose that the opponents tie with probability `s`, that
a tie of the opponents and of the first draw has probability `s²`, that both draws tie with the same
chance where the opponents tie, that one draw is below both opponents with probability `nameBelow s`
and also above both, and that two draws are below their opponents with probability `((1 - s) / 2)²`
and also above. Then the price is `doubleWeight s + E[D₌ (U₌ - s)²]`. -/
theorem price_eq [IsProbabilityMeasure μ] (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hDm : ∀ b, Measurable (D b)) (hUm : ∀ c, Measurable (U c)) (hVm : ∀ d, Measurable (V d))
    (hD0 : ∀ b ω, 0 ≤ D b ω) (hU0 : ∀ c ω, 0 ≤ U c ω) (hV0 : ∀ d ω, 0 ≤ V d ω)
    (hD1 : ∀ ω, D .lt ω + D .eq ω + D .gt ω = 1) (hU1 : ∀ ω, U .lt ω + U .eq ω + U .gt ω = 1)
    (hV1 : ∀ ω, V .lt ω + V .eq ω + V .gt ω = 1)
    (hD : ∫ ω, D .eq ω ∂μ = s) (hDU : ∫ ω, D .eq ω * U .eq ω ∂μ = s ^ 2)
    (hUV : ∀ ω, 0 < D .eq ω → U .eq ω = V .eq ω)
    (h1 : ∀ a ∈ ({.lt, .gt} : Finset Ordering),
      ∫ ω, ((D a ω + D .eq ω) * U a ω + D a.swap ω * V a ω) ∂μ = nameBelow s)
    (h2 : ∀ a ∈ ({.lt, .gt} : Finset Ordering), ∫ ω, U a ω * V a ω ∂μ = ((1 - s) / 2) ^ 2) :
    price μ D U V = doubleWeight s + ∫ ω, D .eq ω * (U .eq ω - s) ^ 2 ∂μ := by
  have h := abs_price_sub_le (μ := μ) (δ := 0) hs hDm hUm hVm hD0 hU0 hV0 hD1 hU1 hV1 (by simp [hD])
    (by simp [hDU]) (le_of_eq ?_) (fun a ha => by simp [h1 a ha]) fun a ha => by simp [h2 a ha]
  · rw [mul_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  · refine integral_eq_zero_of_ae (ae_of_all _ fun ω => ?_)
    rcases (hD0 .eq ω).eq_or_lt with h | h
    · simp [← h]
    · simp [hUV ω h]

end PosetLaws.Tools
