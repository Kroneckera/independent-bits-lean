/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ArmBounds

/-!
# Products of rates under a permission

See `GUIDE.md` §10. The arm count estimates approximate the normalized bilinear coefficient
by a permitted increment times two products of cumulative rates. The error is linear in
the two covariance sums.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Left cumulative rate for a permission on the right. -/
noncomputable def permX (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (T : Finset (Fin 2)) (i : Fin 4) : ℝ := allowedX C h s true T i

/-- Right cumulative rate for a permission on the left. -/
noncomputable def permY (C : SerialChain (Fin 6)) (h : ℝ) (t : Fin C.len)
    (T : Finset (Fin 2)) (k : Fin 4) : ℝ := allowedY C h t false T k

/-- With no permissions the left product uses the neutral left rate. -/
theorem permX_empty (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len) (i : Fin 4) :
    permX C h s ∅ i = cumX C h i s := by
  rw [permX, allowedX, permRate_empty]; rfl

/-- With no permissions the right product uses the neutral right rate. -/
theorem permY_empty (C : SerialChain (Fin 6)) (h : ℝ) (t : Fin C.len) (k : Fin 4) :
    permY C h t ∅ k = cumY C h k t := by
  rw [permY, allowedY, permRate_empty]; rfl

/-- Covariance cost of the left arm, including its optional right hit. -/
noncomputable def covErrL (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (B : Finset (Fin 4)) (s : Fin C.len) : ℝ :=
  (∑ a ∈ B, ∑ b ∈ B, if a < b then |localOrientCov C h s a b false false| else 0) +
  ∑ a ∈ B, |localOrientCov C h s a j false true|

/-- Covariance cost of the right arm, including its optional left hit. -/
noncomputable def covErrR (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (K : Finset (Fin 4)) (t : Fin C.len) : ℝ :=
  (∑ a ∈ K, ∑ b ∈ K, if a < b then |localOrientCov C h t a b true true| else 0) +
  ∑ b ∈ K, |localOrientCov C h t j b false true|

/-- The empty left exterior has zero covariance cost. -/
theorem covErrL_empty (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (s : Fin C.len) :
    covErrL C h j ∅ s = 0 := by simp [covErrL]

/-- The empty right exterior has zero covariance cost. -/
theorem covErrR_empty (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (t : Fin C.len) :
    covErrR C h j ∅ t = 0 := by simp [covErrR]

/-- The left covariance cost is nonnegative. -/
theorem covErrL_nonneg (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (B : Finset (Fin 4)) (s : Fin C.len) : 0 ≤ covErrL C h j B s :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact abs_nonneg _; exact le_rfl])
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The right covariance cost is nonnegative. -/
theorem covErrR_nonneg (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (K : Finset (Fin 4)) (t : Fin C.len) : 0 ≤ covErrR C h j K t :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact abs_nonneg _; exact le_rfl])
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem screenBilin_model_bound {h q lam X Y u v εq : ℝ}
    (hh0 : 0 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1q : 1 - q ≤ 3 * h) (hlam : |(1 - q) / h - lam| ≤ εq)
    (hX0 : 0 ≤ X) (hX2 : X ≤ 2) (hY0 : 0 ≤ Y) (hY2 : Y ≤ 2)
    (hu0 : 0 ≤ u) (hu16 : u ≤ 16) (hv0 : 0 ≤ v) (hv16 : v ≤ 16) :
    |screenBilin h q u (u * Y) v (X * v) - (lam - Y - X) * u * v| ≤
      256 * (εq + 16 * h) := by
  have hsp : screenBilin h q u (u * Y) v (X * v) - (lam - Y - X) * u * v =
      (((1 - q) / h - lam) + (1 - q) * (Y + X) - q * h * (Y * X)) * (u * v) := by
    unfold screenBilin; ring
  rw [hsp, abs_mul, abs_of_nonneg (mul_nonneg hu0 hv0)]
  have hcoef : |((1 - q) / h - lam) + (1 - q) * (Y + X) - q * h * (Y * X)| ≤ εq + 16 * h := by
    have h1 : |(1 - q) * (Y + X)| ≤ 12 * h := by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (add_nonneg hY0 hX0))]
      calc (1 - q) * (Y + X) ≤ (3 * h) * (2 + 2) :=
            mul_le_mul h1q (add_le_add hY2 hX2) (add_nonneg hY0 hX0) (by positivity)
        _ = 12 * h := by ring
    have h2 : |q * h * (Y * X)| ≤ 4 * h := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hq0 hh0) (mul_nonneg hY0 hX0))]
      calc q * h * (Y * X) ≤ (1 * h) * (2 * 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hq1 hh0)
              (mul_le_mul hY2 hX2 hX0 (by norm_num)) (mul_nonneg hY0 hX0) (by positivity)
        _ = 4 * h := by ring
    calc _ ≤ |((1 - q) / h - lam) + (1 - q) * (Y + X)| + |q * h * (Y * X)| := abs_sub _ _
      _ ≤ |(1 - q) / h - lam| + |(1 - q) * (Y + X)| + |q * h * (Y * X)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ εq + 12 * h + 4 * h := add_le_add (add_le_add hlam h1) h2
      _ = εq + 16 * h := by ring
  have huv : u * v ≤ 256 := by
    calc u * v ≤ 16 * 16 := mul_le_mul hu16 hv16 hv0 (by norm_num)
      _ = 256 := by norm_num
  have hε0 : 0 ≤ εq + 16 * h := add_nonneg ((abs_nonneg _).trans hlam) (by positivity)
  calc _ ≤ (εq + 16 * h) * 256 := mul_le_mul hcoef huv (mul_nonneg hu0 hv0) hε0
    _ = 256 * (εq + 16 * h) := by ring

private theorem screenBilin_approx_pointwise {h q lam X Y u v α α' β β' M εq δ₁ δ₂ : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqh : (1 - q) / h ≤ 3)
    (h1q : 1 - q ≤ 3 * h) (hlam : |(1 - q) / h - lam| ≤ εq)
    (hX0 : 0 ≤ X) (hX2 : X ≤ 2) (hY0 : 0 ≤ Y) (hY2 : Y ≤ 2)
    (hu0 : 0 ≤ u) (hu16 : u ≤ 16) (hv0 : 0 ≤ v) (hv16 : v ≤ 16)
    (hM : 32 ≤ M)
    (hβ0 : 0 ≤ β) (hβM : β ≤ M) (hβ'0 : 0 ≤ β') (hβ'M : β' ≤ M)
    (hδ₁ : |α - u| ≤ δ₁) (hδ₁' : |α' - u * Y| ≤ δ₁)
    (hδ₂ : |β - v| ≤ δ₂) (hδ₂' : |β' - X * v| ≤ δ₂) :
    |screenBilin h q α α' β β' - (lam - Y - X) * u * v| ≤
      6 * M * (δ₁ + δ₂) + 256 * (εq + 16 * h) := by
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hδ₁0 : 0 ≤ δ₁ := (abs_nonneg _).trans hδ₁
  have hδ₂0 : 0 ≤ δ₂ := (abs_nonneg _).trans hδ₂
  have hprod : ∀ a b a₀ b₀ : ℝ, 0 ≤ a₀ → a₀ ≤ M → 0 ≤ b → b ≤ M →
      |a - a₀| ≤ δ₁ → |b - b₀| ≤ δ₂ →
      |a * b - a₀ * b₀| ≤ M * (δ₁ + δ₂) := by
    intro a b a₀ b₀ ha0 haM hb0 hbM hda hdb
    have hsp : a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) := by ring
    rw [hsp]
    calc |(a - a₀) * b + a₀ * (b - b₀)|
        ≤ |(a - a₀) * b| + |a₀ * (b - b₀)| := abs_add_le _ _
      _ = |a - a₀| * |b| + |a₀| * |b - b₀| := by rw [abs_mul, abs_mul]
      _ ≤ δ₁ * M + M * δ₂ := by
          rw [abs_of_nonneg hb0, abs_of_nonneg ha0]
          exact add_le_add (mul_le_mul hda hbM hb0 hδ₁0) (mul_le_mul haM hdb (abs_nonneg _) hM0)
      _ = M * (δ₁ + δ₂) := by ring
  have huM : u ≤ M := by linarith only [hu16, hM]
  have hvM : v ≤ M := by linarith only [hv16, hM]
  have huY0 : 0 ≤ u * Y := mul_nonneg hu0 hY0
  have huYM : u * Y ≤ M := by
    calc u * Y ≤ 16 * 2 := mul_le_mul hu16 hY2 hY0 (by norm_num)
      _ ≤ M := by linarith only [hM]
  have hXv0 : 0 ≤ X * v := mul_nonneg hX0 hv0
  have hXvM : X * v ≤ M := by
    calc X * v ≤ 2 * 16 := mul_le_mul hX2 hv16 hv0 (by norm_num)
      _ ≤ M := by linarith only [hM]
  have h1 := hprod α β u v hu0 huM hβ0 hβM hδ₁ hδ₂
  have h2 := hprod α' β (u * Y) v huY0 huYM hβ0 hβM hδ₁' hδ₂
  have h3 := hprod α β' u (X * v) hu0 huM hβ'0 hβ'M hδ₁ hδ₂'
  have h4 := hprod α' β' (u * Y) (X * v) huY0 huYM hβ'0 hβ'M hδ₁' hδ₂'
  have hpert : |screenBilin h q α α' β β' - screenBilin h q u (u * Y) v (X * v)| ≤
      6 * M * (δ₁ + δ₂) := by
    have hsp : screenBilin h q α α' β β' - screenBilin h q u (u * Y) v (X * v) =
        ((1 - q) / h) * (α * β - u * v) - q * (α' * β - u * Y * v) -
        q * (α * β' - u * (X * v)) - q * h * (α' * β' - u * Y * (X * v)) := by
      unfold screenBilin; ring
    rw [hsp]
    have hqh0 : 0 ≤ (1 - q) / h := div_nonneg (sub_nonneg.mpr hq1) hh0
    have ha : |((1 - q) / h) * (α * β - u * v)| ≤ 3 * (M * (δ₁ + δ₂)) := by
      rw [abs_mul, abs_of_nonneg hqh0]
      exact mul_le_mul hqh h1 (abs_nonneg _) (by norm_num)
    have hb : |q * (α' * β - u * Y * v)| ≤ 1 * (M * (δ₁ + δ₂)) := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul hq1 h2 (abs_nonneg _) zero_le_one
    have hc : |q * (α * β' - u * (X * v))| ≤ 1 * (M * (δ₁ + δ₂)) := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul hq1 h3 (abs_nonneg _) zero_le_one
    have hd : |q * h * (α' * β' - u * Y * (X * v))| ≤ 1 * (M * (δ₁ + δ₂)) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq0 hh0)]
      have hqh1 : q * h ≤ 1 := by
        calc q * h ≤ 1 * 1 := mul_le_mul hq1 hh1 hh0 zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_mul hqh1 h4 (abs_nonneg _) zero_le_one
    have htri : ∀ x₁ x₂ x₃ x₄ : ℝ,
        |x₁ - x₂ - x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
      intro x₁ x₂ x₃ x₄
      calc |x₁ - x₂ - x₃ - x₄| ≤ |x₁ - x₂ - x₃| + |x₄| := abs_sub _ _
        _ ≤ |x₁ - x₂| + |x₃| + |x₄| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |x₁| + |x₂| + |x₃| + |x₄| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    calc _ ≤ _ := htri _ _ _ _
      _ ≤ 3 * (M * (δ₁ + δ₂)) + 1 * (M * (δ₁ + δ₂)) + 1 * (M * (δ₁ + δ₂)) +
            1 * (M * (δ₁ + δ₂)) := add_le_add (add_le_add (add_le_add ha hb) hc) hd
      _ = 6 * M * (δ₁ + δ₂) := by ring
  have hmodel :=
    screenBilin_model_bound hh0 hq0 hq1 h1q hlam hX0 hX2 hY0 hY2 hu0 hu16 hv0 hv16
  have htri2 : screenBilin h q α α' β β' - (lam - Y - X) * u * v =
      (screenBilin h q α α' β β' - screenBilin h q u (u * Y) v (X * v)) +
      (screenBilin h q u (u * Y) v (X * v) - (lam - Y - X) * u * v) := by ring
  rw [htri2]
  exact (abs_add_le _ _).trans (add_le_add hpert hmodel)

namespace ScreenCtx

private theorem armL_approx_perm (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (j : Fin 4) {B : Finset (Fin 4)}
    (hjB : j ∉ B) (T : Finset (Fin 2)) :
    |armLComp ctx.C (scaleH ctx.μ) s B T none / screenMultR ctx.C s T -
      ∏ i ∈ B, permX ctx.C (scaleH ctx.μ) s T i| ≤
      ctx.Ccnt * (scaleH ctx.μ + covErrL ctx.C (scaleH ctx.μ) j B s) ∧
    |armLComp ctx.C (scaleH ctx.μ) s B T (some j) / screenMultR ctx.C s T -
      (∏ i ∈ B, permX ctx.C (scaleH ctx.μ) s T i) *
        cumYScreenR ctx.C (scaleH ctx.μ) j s T| ≤
      ctx.Ccnt * (scaleH ctx.μ + covErrL ctx.C (scaleH ctx.μ) j B s) := by
  rw [ctx.armLComp_div_eq hs, ctx.armLComp_div_eq hs]
  constructor
  · have hr := ctx.count_approx hs true T (disjoint_empty_right B)
    simp only [prod_empty, mul_one, countCov, sum_empty, sum_const_zero, add_zero] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ctx.bounds.hCcnt.le)
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg _)
  · have hr := ctx.count_approx hs true T (disjoint_singleton_right.mpr hjB)
    simp only [prod_singleton, countCov, sum_singleton, lt_irrefl, ↓reduceIte, add_zero] at hr
    exact hr

private theorem armR_approx_perm (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb) (j : Fin 4) {K : Finset (Fin 4)}
    (hjK : j ∉ K) (T : Finset (Fin 2)) :
    |armRComp ctx.C (scaleH ctx.μ) t K T none / screenMultL ctx.C t T -
      ∏ k ∈ K, permY ctx.C (scaleH ctx.μ) t T k| ≤
      ctx.Ccnt * (scaleH ctx.μ + covErrR ctx.C (scaleH ctx.μ) j K t) ∧
    |armRComp ctx.C (scaleH ctx.μ) t K T (some j) / screenMultL ctx.C t T -
      cumXScreenL ctx.C (scaleH ctx.μ) j t T * ∏ k ∈ K, permY ctx.C (scaleH ctx.μ) t T k| ≤
      ctx.Ccnt * (scaleH ctx.μ + covErrR ctx.C (scaleH ctx.μ) j K t) := by
  rw [ctx.armRComp_div_eq ht, ctx.armRComp_div_eq ht]
  constructor
  · have hr := ctx.count_approx ht false T (disjoint_empty_left K)
    simp only [prod_empty, one_mul, countCov, sum_empty, zero_add, add_zero] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ctx.bounds.hCcnt.le)
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => abs_nonneg _)
  · have hr := ctx.count_approx ht false T (disjoint_singleton_left.mpr hjK)
    simp only [prod_singleton, countCov, sum_singleton, lt_irrefl, ↓reduceIte, zero_add] at hr
    exact hr

/-- Each factor in the left exterior product lies between zero and two. -/
theorem permX_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (T : Finset (Fin 2)) (i : Fin 4) :
    0 ≤ permX ctx.C (scaleH ctx.μ) s T i ∧ permX ctx.C (scaleH ctx.μ) s T i ≤ 2 :=
  ctx.X_perm_bounds hs true T i

/-- Each factor in the right exterior product lies between zero and two. -/
theorem permY_bounds (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb) (T : Finset (Fin 2)) (k : Fin 4) :
    0 ≤ permY ctx.C (scaleH ctx.μ) t T k ∧ permY ctx.C (scaleH ctx.μ) t T k ≤ 2 :=
  ctx.Y_perm_bounds ht false T k

/-- The rate of a permitted right hit lies between zero and two. -/
theorem cumYScreenR_bounds (ctx : ScreenCtx) {s : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (j : Fin 4) (T : Finset (Fin 2)) :
    0 ≤ cumYScreenR ctx.C (scaleH ctx.μ) j s T ∧
      cumYScreenR ctx.C (scaleH ctx.μ) j s T ≤ 2 := by
  exact ctx.Y_perm_bounds hs true T j

private theorem cumXScreenL_bounds (ctx : ScreenCtx) {t : Fin ctx.C.len}
    (ht : 0 < (ctx.C.stages t).breakNoHitsProb) (j : Fin 4) (T : Finset (Fin 2)) :
    0 ≤ cumXScreenL ctx.C (scaleH ctx.μ) j t T ∧
      cumXScreenL ctx.C (scaleH ctx.μ) j t T ≤ 2 := by
  exact ctx.X_perm_bounds ht false T j

private theorem one_sub_qHat_div_h_sub_lambda_le (ctx : ScreenCtx) (j : Fin 4) :
    |(1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ - chainLambda ctx.C (scaleH ctx.μ) j| ≤
      2 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by
  have h1 := ctx.qHat_weak_div_diff_le j
  have h2 := ctx.bounds.hlam_approx j
  have heq : (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ - chainLambda ctx.C (scaleH ctx.μ) j =
      -((1 - probeMissProb ctx.μ (weakProbe j)) / scaleH ctx.μ -
        (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ) -
      (chainLambda ctx.C (scaleH ctx.μ) j -
        probeHitProb ctx.μ (weakProbe j) / scaleH ctx.μ) := by
    unfold probeMissProb; ring
  rw [heq]
  calc _ ≤ |-((1 - probeMissProb ctx.μ (weakProbe j)) / scaleH ctx.μ -
            (1 - ctx.C.qHat (weakProbe j)) / scaleH ctx.μ)| +
          |chainLambda ctx.C (scaleH ctx.μ) j -
            probeHitProb ctx.μ (weakProbe j) / scaleH ctx.μ| :=
        abs_sub _ _
    _ = _ := by rw [abs_neg]
    _ ≤ ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) +
          ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) :=
        add_le_add h1 h2
    _ = 2 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) := by ring

/-- A common bound for normalized arms and products of permitted rates. -/
noncomputable def bilinM (ctx : ScreenCtx) : ℝ := max 32 ctx.armBound

/-- Approximate the normalized term by the increment times the two exterior products. -/
theorem screenCompP_term_approx (ctx : ScreenCtx) {s t : Fin ctx.C.len}
    (hs : 0 < (ctx.C.stages s).breakNoHitsProb) (ht : 0 < (ctx.C.stages t).breakNoHitsProb)
    {j : Fin 4} {B K : Finset (Fin 4)} (hjB : j ∉ B) (hjK : j ∉ K) (T : Finset (Fin 2)) :
    let h := scaleH ctx.μ
    |screenBilin h (ctx.C.qHat (weakProbe j))
        (armLComp ctx.C h s B T none / screenMultR ctx.C s T)
        (armLComp ctx.C h s B T (some j) / screenMultR ctx.C s T)
        (armRComp ctx.C h t K T none / screenMultL ctx.C t T)
        (armRComp ctx.C h t K T (some j) / screenMultL ctx.C t T) -
      screenIncD ctx.C h j T s t * (∏ i ∈ B, permX ctx.C h s T i) *
        (∏ k ∈ K, permY ctx.C h t T k)| ≤
      6 * ctx.bilinM * ctx.Ccnt *
          (2 * h + covErrL ctx.C h j B s + covErrR ctx.C h j K t) +
        512 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) + 4096 * h := by
  intro h
  have hqb := ctx.one_sub_qHat_div_h_bounds j
  have h1q : 1 - ctx.C.qHat (weakProbe j) ≤ 3 * h := (div_le_iff₀ ctx.h_pos).1 hqb.2
  have hu0 : 0 ≤ ∏ i ∈ B, permX ctx.C h s T i :=
    Finset.prod_nonneg fun i _ => (ctx.permX_bounds hs T i).1
  have hu16 : (∏ i ∈ B, permX ctx.C h s T i) ≤ 16 := by
    calc (∏ i ∈ B, permX ctx.C h s T i)
        ≤ ∏ _i ∈ B, (2 : ℝ) := Finset.prod_le_prod₀
          (fun i _ => (ctx.permX_bounds hs T i).1) (fun i _ => (ctx.permX_bounds hs T i).2)
      _ = (2 : ℝ) ^ B.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
          ((Finset.card_le_univ B).trans_eq (Fintype.card_fin 4))
      _ = 16 := by norm_num
  have hv0 : 0 ≤ ∏ k ∈ K, permY ctx.C h t T k :=
    Finset.prod_nonneg fun k _ => (ctx.permY_bounds ht T k).1
  have hv16 : (∏ k ∈ K, permY ctx.C h t T k) ≤ 16 := by
    calc (∏ k ∈ K, permY ctx.C h t T k)
        ≤ ∏ _k ∈ K, (2 : ℝ) := Finset.prod_le_prod₀
          (fun k _ => (ctx.permY_bounds ht T k).1) (fun k _ => (ctx.permY_bounds ht T k).2)
      _ = (2 : ℝ) ^ K.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num)
          ((Finset.card_le_univ K).trans_eq (Fintype.card_fin 4))
      _ = 16 := by norm_num
  have hM32 : 32 ≤ ctx.bilinM := le_max_left _ _
  have hMa : ctx.armBound ≤ ctx.bilinM := le_max_right _ _
  have hb := ctx.armRComp_div_bounds ht K T none (fun _ h => by cases h)
  have hb' := ctx.armRComp_div_bounds ht K T (some j) (fun _ h => by cases h; exact hjK)
  have hL := ctx.armL_approx_perm hs j hjB T
  have hR := ctx.armR_approx_perm ht j hjK T
  have hpt := screenBilin_approx_pointwise ctx.h_pos.le ctx.h_le_one
    (ctx.C.qHat_pos (weakProbe j)).le (qHat_le_one ctx.C (weakProbe j))
    hqb.2 h1q (ctx.one_sub_qHat_div_h_sub_lambda_le j)
    (ctx.cumXScreenL_bounds ht j T).1 (ctx.cumXScreenL_bounds ht j T).2
    (ctx.cumYScreenR_bounds hs j T).1 (ctx.cumYScreenR_bounds hs j T).2
    hu0 hu16 hv0 hv16 hM32
    hb.1 (hb.2.trans hMa) hb'.1 (hb'.2.trans hMa)
    hL.1 hL.2 hR.1 hR.2
  rw [screenIncD]
  calc _ ≤ _ := hpt
    _ = 6 * ctx.bilinM * ctx.Ccnt *
          (2 * h + covErrL ctx.C h j B s + covErrR ctx.C h j K t) +
        512 * ctx.C₁ * (ratioRho ctx.μ) ^ (7 / 4 : ℝ) + 4096 * h := by ring

/-- Pull the two multipliers outside the bilinear combination. -/
theorem screenCompP_factor_multV (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4)
    (B K : Finset (Fin 4)) {s t : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb) :
    screenCompP C h j B K s t =
      ∑ T : Finset (Fin 2), (-1 : ℝ) ^ T.card * screenMultV C T s t *
        screenBilin h (C.qHat (weakProbe j))
          (armLComp C h s B T none / screenMultR C s T)
          (armLComp C h s B T (some j) / screenMultR C s T)
          (armRComp C h t K T none / screenMultL C t T)
          (armRComp C h t K T (some j) / screenMultL C t T) := by
  unfold screenCompP
  refine Finset.sum_congr rfl fun T _ => ?_
  have hCR : screenMultR C s T ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_screenMultR C hs T)).ne'
  have hCL : screenMultL C t T ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_screenMultL C ht T)).ne'
  unfold screenMultV screenBilin
  field_simp [hCR, hCL]

end ScreenCtx

end Percolation.BondChain.Screens
