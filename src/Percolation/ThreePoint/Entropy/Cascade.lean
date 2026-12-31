/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Entropy.CascadeAsymptotics
public import Percolation.ThreePoint.Laws.PathLaw
public import Percolation.ThreePoint.ReverseHarris.CriticalTree

/-!
# The binary cascade: the coefficient two in the entropy bound

Outline: `GUIDE.md` §7.6. Source: the tree cascades of the necessary conditions on the coefficients
of entropy bounds for the root covariance (recursion and ratio).

Take the terminals `0`, `1`, `2`, an edge `{2, 0}` of probability `p₁` and an edge `{2, 1}` of
probability `p₂` (`cascadeSeed`), and apply one level of the critical tree at the root `2`
(`treeStep 2 (1 / 2)`) `L` times (`cascadeLaw`). Let `o`, `a`, `b` be the masses of `⊥`, `alone 1`,
`alone 0`, let `ε = o + a + b = P(0 ≁ 1)`, `α = a / ε`, `β = b / ε`, and `γ = 1 - P(2 isolated)`.

* The masses follow the step of `ThreePoint/ReverseHarris/CriticalTree`, and `(α, β, γ)` satisfies
  the recursion `α' = α (1 - α/4 - β/2) / Z`, `β' = β (1 - β/4 - α/2) / Z`, `Z = 1 - αβ/2`,
  `γ' = γ (1 - γ/4)` (`isCascade_cascadeLaw`).
* With `v` the root covariance at `0` and `δ = P(1 ∼ 2, 0 alone) = b`: `v / δ = Γ - ε` with
  `Γ = (γ - α) / β`, and `(1 - P(0 ∼ 1)) P(1 ∼ 2) / δ ≤ γ / β`.
* `IsCascade.tendsto_sub_log`: for `1 ≤ κ < 2`, `Γ - κ log (γ / β) → ∞`. The proof compares the
  partial sums of `α` with `log (1 / γ)`: `α < γ` and `γ / 4 ≤ log (γ / γ')`. The ratio `β / α`
  decays like a power of `γ`, so the errors are summable.

Hence for every `c < 2` the bound `v ≤ δ (C + c log ((1 - p) r / δ))` fails
(`exists_mem_bondLaws_rootCov_gt`), which refutes the Harris–entropy bound (HE)
`v ≤ δ (p + log ((1 - p) t / δ))`, since `t ≤ r`.
The 4-ary trees of depth `31` and `522` of the source are not used.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

/-! ### The laws of the cascade -/

section Laws

/-- The seed of the cascade: the root `2` joined to `0` with probability `p₁` and to `1` with
probability `p₂`. -/
noncomputable def cascadeSeed (p₁ p₂ : ℝ) : Setoid (Fin 3) → ℝ :=
  pathLaw 2 0 1 p₁ p₂

/-- The binary cascade of depth `L`. -/
noncomputable def cascadeLaw (p₁ p₂ : ℝ) (L : ℕ) : Setoid (Fin 3) → ℝ :=
  (treeStep 2 (1 / 2))^[L] (cascadeSeed p₁ p₂)

variable {p₁ p₂ : ℝ}

/-- The cascade of depth zero is the seed. -/
@[simp]
theorem cascadeLaw_zero : cascadeLaw p₁ p₂ 0 = cascadeSeed p₁ p₂ :=
  rfl

/-- One more level. -/
theorem cascadeLaw_succ (L : ℕ) :
    cascadeLaw p₁ p₂ (L + 1) = treeStep 2 (1 / 2) (cascadeLaw p₁ p₂ L) :=
  Function.iterate_succ_apply' _ _ _

/-- The cascades are bond networks. -/
theorem cascadeLaw_mem_bondLaws (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (L : ℕ) :
    cascadeLaw p₁ p₂ L ∈ bondLaws (Fin 3) := by
  induction L with
  | zero => exact pathLaw_mem_bondLaws 2 0 1 hp₁ hp₂
  | succ L ih =>
    rw [cascadeLaw_succ]
    exact treeStep_mem_bondLaws _ ⟨by norm_num, by norm_num⟩ ih

/-- The cascades are probability vectors. -/
theorem sum_cascadeLaw (L : ℕ) : ∑ π, cascadeLaw p₁ p₂ L π = 1 := by
  induction L with
  | zero => exact sum_pathLaw 2 0 1 p₁ p₂
  | succ L ih => rw [cascadeLaw_succ, sum_treeStep, ih, one_pow]

/-- The masses of the seed. -/
theorem cascadeSeed_values :
    cascadeSeed p₁ p₂ ⊥ = (1 - p₁) * (1 - p₂) ∧
      cascadeSeed p₁ p₂ (alone 1) = p₁ * (1 - p₂) ∧
      cascadeSeed p₁ p₂ (alone 0) = (1 - p₁) * p₂ ∧
      isolProb (cascadeSeed p₁ p₂) 2 = (1 - p₁) * (1 - p₂) := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  exact ⟨pathLaw_bot h20 h21 p₁ p₂, pathLaw_alone_right h20 h21 h01 p₁ p₂,
    pathLaw_alone_left h20 h21 h01 p₁ p₂, by
      rw [isolProb_fin_three, cascadeSeed, pathLaw_bot h20 h21, pathLaw_alone_self h20 h21,
        add_zero]⟩

/-- The far terminals of the root `2`. -/
private theorem sum_erase_two (f : Fin 3 → ℝ) : ∑ j ∈ univ.erase 2, f j = f 0 + f 1 := by
  rw [show univ.erase (2 : Fin 3) = {0, 1} by decide, sum_pair (show (0 : Fin 3) ≠ 1 by decide)]

/-- The recursion of the cascade: the finest partition. -/
theorem cascadeLaw_succ_bot (L : ℕ) :
    cascadeLaw p₁ p₂ (L + 1) ⊥ = (cascadeLaw p₁ p₂ L ⊥ +
      (cascadeLaw p₁ p₂ L (alone 1) + cascadeLaw p₁ p₂ L (alone 0)) / 2) ^ 2 := by
  rw [cascadeLaw_succ, treeStep_apply_bot, sum_erase_two,
    block_pair_fin_three (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
    block_pair_fin_three (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide)]
  ring

/-- The recursion of the cascade: the root joined to one of the terminals `0`, `1` only; the other
one is `j`. -/
theorem cascadeLaw_succ_alone (L : ℕ) {j : Fin 3} (hj : j ≠ 2) :
    cascadeLaw p₁ p₂ (L + 1) (alone j) =
      (cascadeLaw p₁ p₂ L ⊥ + (cascadeLaw p₁ p₂ L (alone 1) + cascadeLaw p₁ p₂ L (alone 0)) / 2 +
          cascadeLaw p₁ p₂ L (alone j) / 2) ^ 2 -
        (cascadeLaw p₁ p₂ L ⊥ +
          (cascadeLaw p₁ p₂ L (alone 1) + cascadeLaw p₁ p₂ L (alone 0)) / 2) ^ 2 := by
  have e : alone (1 : Fin 3) = Setoid.block {2, 0} :=
    (block_pair_fin_three (by decide) (by decide) (by decide)).symm
  have e' : alone (0 : Fin 3) = Setoid.block {2, 1} :=
    (block_pair_fin_three (by decide) (by decide) (by decide)).symm
  obtain ⟨k, hk, hjk⟩ : ∃ k, 2 ≠ k ∧ alone j = Setoid.block {2, k} := by
    fin_cases j
    exacts [⟨1, by decide, e'⟩, ⟨0, by decide, e⟩, absurd rfl hj]
  rw [hjk, e, e', cascadeLaw_succ, treeStep_apply_block hk, sum_erase_two]
  ring

/-- The recursion of the cascade: isolation of the root. -/
theorem isolProb_cascadeLaw_succ (L : ℕ) :
    isolProb (cascadeLaw p₁ p₂ (L + 1)) 2 = (isolProb (cascadeLaw p₁ p₂ L) 2 / 2 + 1 / 2) ^ 2 := by
  rw [cascadeLaw_succ, isolProb_treeStep, sum_cascadeLaw]
  ring

/-- The probability that `0` and `1` are not joined. -/
noncomputable def cascadeEps (p₁ p₂ : ℝ) (L : ℕ) : ℝ :=
  cascadeLaw p₁ p₂ L ⊥ + cascadeLaw p₁ p₂ L (alone 1) + cascadeLaw p₁ p₂ L (alone 0)

/-- `α`: the root joined to `0` only, given `0 ≁ 1`. -/
noncomputable def cascadeAlpha (p₁ p₂ : ℝ) (L : ℕ) : ℝ :=
  cascadeLaw p₁ p₂ L (alone 1) / cascadeEps p₁ p₂ L

/-- `β`: the root joined to `1` only, given `0 ≁ 1`. -/
noncomputable def cascadeBeta (p₁ p₂ : ℝ) (L : ℕ) : ℝ :=
  cascadeLaw p₁ p₂ L (alone 0) / cascadeEps p₁ p₂ L

/-- `γ`: the root joined to `0` or to `1`. -/
noncomputable def cascadeGamma (p₁ p₂ : ℝ) (L : ℕ) : ℝ :=
  1 - isolProb (cascadeLaw p₁ p₂ L) 2

/-- The masses `o`, `a`, `b` stay positive. -/
theorem cascadeLaw_masses_pos (hp₁ : p₁ ∈ Set.Ioo 0 1) (hp₂ : p₂ ∈ Set.Ioo 0 1) (L : ℕ) :
    0 < cascadeLaw p₁ p₂ L ⊥ ∧ 0 < cascadeLaw p₁ p₂ L (alone 1) ∧
      0 < cascadeLaw p₁ p₂ L (alone 0) := by
  obtain ⟨h1, h1'⟩ := hp₁
  obtain ⟨h2, h2'⟩ := hp₂
  induction L with
  | zero =>
    obtain ⟨e0, e1, e2, -⟩ := (cascadeSeed_values (p₁ := p₁) (p₂ := p₂))
    rw [cascadeLaw_zero, e0, e1, e2]
    refine ⟨mul_pos ?_ ?_, mul_pos ?_ ?_, mul_pos ?_ ?_⟩ <;> linarith
  | succ L ih =>
    obtain ⟨ho, ha, hb⟩ := ih
    rw [cascadeLaw_succ_bot, cascadeLaw_succ_alone _ (by decide : (1 : Fin 3) ≠ 2),
      cascadeLaw_succ_alone _ (by decide : (0 : Fin 3) ≠ 2)]
    refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith [mul_pos ho ha, mul_pos ho hb, mul_pos ha hb,
      mul_pos ha ha, mul_pos hb hb]

/-- The masses of a cascade are nonnegative and add up to one. -/
theorem cascadeLaw_nonneg (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (L : ℕ)
    (π : Setoid (Fin 3)) : 0 ≤ cascadeLaw p₁ p₂ L π :=
  nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ (cascadeLaw_mem_bondLaws hp₁ hp₂ L)) π

/-- The total mass, written with the five partitions of three terminals. -/
theorem cascadeLaw_total (L : ℕ) :
    cascadeLaw p₁ p₂ L ⊥ + cascadeLaw p₁ p₂ L ⊤ + cascadeLaw p₁ p₂ L (alone 0) +
      cascadeLaw p₁ p₂ L (alone 1) + cascadeLaw p₁ p₂ L (alone 2) = 1 := by
  have h := sum_cascadeLaw (p₁ := p₁) (p₂ := p₂) L
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at h
  linarith

/-- One level of the cascade on the conditional masses `α`. -/
private theorem cascade_alpha_step {o a b : ℝ} (ho : 0 < o) (ha : 0 < a) (hb : 0 < b) :
    a * (o + a + b - a / 4 - b / 2) / ((o + a + b) ^ 2 - a * b / 2) =
      a / (o + a + b) * (1 - a / (o + a + b) / 4 - b / (o + a + b) / 2) /
        (1 - a / (o + a + b) * (b / (o + a + b)) / 2) := by
  have hε : 0 < o + a + b := by positivity
  have hZ : 0 < (o + a + b) ^ 2 - a * b / 2 := by nlinarith [mul_pos ha hb, sq_nonneg (a - b)]
  field_simp

/-- **The cascade satisfies the recursion** `IsCascade`, for `0 < p₂ < p₁ < 1`. -/
theorem isCascade_cascadeLaw (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < 1) :
    IsCascade (cascadeAlpha p₁ p₂) (cascadeBeta p₁ p₂) (cascadeGamma p₁ p₂) := by
  have hp₁0 : 0 < p₁ := hp₂.trans h21
  obtain ⟨e0, e1, e2, e3⟩ := cascadeSeed_values (p₁ := p₁) (p₂ := p₂)
  have hpos := cascadeLaw_masses_pos ⟨hp₁0, hp₁⟩ ⟨hp₂, h21.trans hp₁⟩
  have hε : ∀ L, 0 < cascadeEps p₁ p₂ L := fun L => by
    obtain ⟨ho, ha, hb⟩ := hpos L
    unfold cascadeEps
    positivity
  have hε0 : 0 < (1 - p₁) * (1 - p₂) + p₁ * (1 - p₂) + (1 - p₁) * p₂ := by
    nlinarith [mul_pos hp₂ (sub_pos.2 hp₁)]
  have hsucc : ∀ L, cascadeEps p₁ p₂ (L + 1) = cascadeEps p₁ p₂ L ^ 2 -
      cascadeLaw p₁ p₂ L (alone 1) * cascadeLaw p₁ p₂ L (alone 0) / 2 := fun L => by
    unfold cascadeEps
    rw [cascadeLaw_succ_bot, cascadeLaw_succ_alone _ (by decide : (1 : Fin 3) ≠ 2),
      cascadeLaw_succ_alone _ (by decide : (0 : Fin 3) ≠ 2)]
    ring
  refine ⟨div_pos (hpos 0).2.1 (hε 0), div_pos (hpos 0).2.2 (hε 0), ?_, ?_, ?_, ?_,
    fun L => ?_, fun L => ?_, fun L => ?_⟩
  · rw [cascadeBeta, cascadeAlpha, div_lt_div_iff_of_pos_right (hε 0), cascadeLaw_zero, e1, e2]
    nlinarith
  · rw [cascadeBeta, cascadeAlpha, ← add_div, div_le_one (hε 0), cascadeEps]
    linarith [(hpos 0).1]
  · rw [cascadeAlpha, cascadeGamma, cascadeEps, cascadeLaw_zero, e0, e1, e2, e3,
      div_lt_iff₀ hε0]
    nlinarith [mul_pos (mul_pos hp₂ (sub_pos.2 hp₁)) (by nlinarith : (0 : ℝ) < 1 + p₁ - p₁ * p₂)]
  · rw [cascadeGamma, cascadeLaw_zero, e3]
    nlinarith [mul_pos (sub_pos.2 hp₁) (by linarith : (0 : ℝ) < 1 - p₂)]
  · obtain ⟨ho, ha, hb⟩ := hpos L
    rw [cascadeAlpha, hsucc, cascadeAlpha, cascadeBeta,
      cascadeLaw_succ_alone _ (by decide : (1 : Fin 3) ≠ 2), cascadeEps]
    convert cascade_alpha_step ho ha hb using 2
    ring
  · obtain ⟨ho, ha, hb⟩ := hpos L
    rw [cascadeBeta, hsucc, cascadeAlpha, cascadeBeta,
      cascadeLaw_succ_alone _ (by decide : (0 : Fin 3) ≠ 2), cascadeEps]
    have := cascade_alpha_step ho hb ha
    convert this using 2 <;> ring
  · rw [cascadeGamma, cascadeGamma, isolProb_cascadeLaw_succ]
    ring

/-- **The root covariance over the defect**: `v / δ = (γ - α) / β - ε`. -/
theorem rootCov_div_cascadeLaw (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < 1) (L : ℕ) :
    rootCov (cascadeLaw p₁ p₂ L) 0 1 2 / cascadeLaw p₁ p₂ L (alone 0) =
      (cascadeGamma p₁ p₂ L - cascadeAlpha p₁ p₂ L) / cascadeBeta p₁ p₂ L - cascadeEps p₁ p₂ L := by
  obtain ⟨ho, ha, hb⟩ := cascadeLaw_masses_pos ⟨hp₂.trans h21, hp₁⟩ ⟨hp₂, h21.trans hp₁⟩ L
  have htot := cascadeLaw_total (p₁ := p₁) (p₂ := p₂) L
  rw [cascadeGamma, cascadeAlpha, cascadeBeta, cascadeEps, rootCov_def,
    connProb_fin_three _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    connProb_fin_three _ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
    isolProb_fin_three, show cascadeLaw p₁ p₂ L ⊤ = 1 - cascadeLaw p₁ p₂ L ⊥ -
      cascadeLaw p₁ p₂ L (alone 0) - cascadeLaw p₁ p₂ L (alone 1) - cascadeLaw p₁ p₂ L (alone 2)
      by linarith]
  have hε : 0 < cascadeLaw p₁ p₂ L ⊥ + cascadeLaw p₁ p₂ L (alone 1) +
      cascadeLaw p₁ p₂ L (alone 0) := by positivity
  field_simp
  ring

/-- **The argument of the logarithm**: `(1 - P(0 ∼ 1)) P(1 ∼ 2) / δ ≤ γ / β`, and it is positive. -/
theorem cascadeLaw_log_arg (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < 1) (L : ℕ) :
    0 < (1 - connProb (cascadeLaw p₁ p₂ L) 0 1) * connProb (cascadeLaw p₁ p₂ L) 1 2 /
        cascadeLaw p₁ p₂ L (alone 0) ∧
      (1 - connProb (cascadeLaw p₁ p₂ L) 0 1) * connProb (cascadeLaw p₁ p₂ L) 1 2 /
          cascadeLaw p₁ p₂ L (alone 0) ≤ cascadeGamma p₁ p₂ L / cascadeBeta p₁ p₂ L ∧
      (cascadeBeta p₁ p₂ L ≤ cascadeGamma p₁ p₂ L - cascadeAlpha p₁ p₂ L →
        1 ≤ (1 - connProb (cascadeLaw p₁ p₂ L) 0 1) * connProb (cascadeLaw p₁ p₂ L) 1 2 /
          cascadeLaw p₁ p₂ L (alone 0)) := by
  obtain ⟨ho, ha, hb⟩ := cascadeLaw_masses_pos ⟨hp₂.trans h21, hp₁⟩ ⟨hp₂, h21.trans hp₁⟩ L
  have hnn := cascadeLaw_nonneg ⟨(hp₂.trans h21).le, hp₁.le⟩ ⟨hp₂.le, (h21.trans hp₁).le⟩ L
  have htot := cascadeLaw_total (p₁ := p₁) (p₂ := p₂) L
  have hs := hnn ⊤
  have hc := hnn (alone 2)
  rw [cascadeGamma, cascadeAlpha, cascadeBeta, cascadeEps,
    connProb_fin_three _ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    connProb_fin_three _ (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    isolProb_fin_three]
  set o := cascadeLaw p₁ p₂ L ⊥
  set a := cascadeLaw p₁ p₂ L (alone 1)
  set b := cascadeLaw p₁ p₂ L (alone 0)
  set c := cascadeLaw p₁ p₂ L (alone 2)
  set t := cascadeLaw p₁ p₂ L ⊤
  have hε : 0 < o + a + b := by positivity
  have h1 : 1 - (t + c) = o + a + b := by linarith
  rw [h1]
  refine ⟨by positivity, ?_, fun hle => ?_⟩
  · rw [div_div_eq_mul_div, div_le_div_iff₀ hb hb]
    have : t + b ≤ 1 - (o + c) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_pos hε hb).le]
  · rw [le_div_iff₀ hb, one_mul]
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hε] at hle
    have hεle : o + a + b ≤ 1 := by linarith
    nlinarith [mul_nonneg ha.le (by linarith : (0 : ℝ) ≤ 1 - (o + a + b))]

/-- **The binary cascade reaches the coefficient two**: for `0 < p₂ < p₁ < 1` and `c < 2`,
`v / δ - c log ((1 - p) r / δ)` tends to infinity with the depth, where `p = P(0 ∼ 1)`,
`r = P(1 ∼ 2)`, and `δ = P(1 ∼ 2, 0 alone)`. -/
theorem tendsto_cascadeLaw (hp₂ : 0 < p₂) (h21 : p₂ < p₁) (hp₁ : p₁ < 1) {c : ℝ} (hc : c < 2) :
    Tendsto (fun L => rootCov (cascadeLaw p₁ p₂ L) 0 1 2 / cascadeLaw p₁ p₂ L (alone 0) -
      c * Real.log ((1 - connProb (cascadeLaw p₁ p₂ L) 0 1) * connProb (cascadeLaw p₁ p₂ L) 1 2 /
        cascadeLaw p₁ p₂ L (alone 0))) atTop atTop := by
  have h := isCascade_cascadeLaw hp₂ h21 hp₁
  set κ := max c 1 with hκ
  have hκ1 : 1 ≤ κ := le_max_right _ _
  have hκ2 : κ < 2 := max_lt hc (by norm_num)
  have hcκ : c ≤ κ := le_max_left _ _
  -- eventually `Γ ≥ 1`
  have hev : ∀ᶠ L in atTop, cascadeBeta p₁ p₂ L ≤ cascadeGamma p₁ p₂ L - cascadeAlpha p₁ p₂ L := by
    filter_upwards [(h.tendsto_sub_log le_rfl (by norm_num)).eventually_ge_atTop 1] with L hL
    obtain ⟨ha, hb, hba, -, hag, -⟩ := h.bounds L
    have hlog : 0 ≤ Real.log (cascadeGamma p₁ p₂ L / cascadeBeta p₁ p₂ L) :=
      Real.log_nonneg ((one_le_div hb).2 (by linarith))
    have : 1 ≤ (cascadeGamma p₁ p₂ L - cascadeAlpha p₁ p₂ L) / cascadeBeta p₁ p₂ L := by
      linarith
    rwa [one_le_div hb] at this
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right _ (-1) (h.tendsto_sub_log hκ1 hκ2))
  filter_upwards [hev] with L hL
  obtain ⟨hX, hXle, hX1⟩ := cascadeLaw_log_arg hp₂ h21 hp₁ L
  have hX1 := hX1 hL
  obtain ⟨ho, ha, hb⟩ := cascadeLaw_masses_pos ⟨hp₂.trans h21, hp₁⟩ ⟨hp₂, h21.trans hp₁⟩ L
  have hnn := cascadeLaw_nonneg ⟨(hp₂.trans h21).le, hp₁.le⟩ ⟨hp₂.le, (h21.trans hp₁).le⟩ L
  have hεle : cascadeEps p₁ p₂ L ≤ 1 := by
    have := cascadeLaw_total (p₁ := p₁) (p₂ := p₂) L
    rw [cascadeEps]
    linarith [hnn ⊤, hnn (alone 2)]
  rw [rootCov_div_cascadeLaw hp₂ h21 hp₁ L]
  have hlogX : 0 ≤ Real.log ((1 - connProb (cascadeLaw p₁ p₂ L) 0 1) *
      connProb (cascadeLaw p₁ p₂ L) 1 2 / cascadeLaw p₁ p₂ L (alone 0)) := Real.log_nonneg hX1
  have h1 := mul_le_mul_of_nonneg_right hcκ hlogX
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hX hXle) (by linarith : (0 : ℝ) ≤ κ)
  linarith

end Laws

/-- **The coefficient one fails in the entropy bound with `1 - p`**: for every `C` and every
`c < 2` a binary cascade has `v > δ (C + c log ((1 - p) r / δ))`, where `v` is the root covariance
at `0`, `δ = P(1 ∼ 2, 0 alone)`, `p = P(0 ∼ 1)` and `r = P(1 ∼ 2)`. Since the probability `t`
that `1` and `2` are joined after the edges at `0` are deleted is at most `r`, this refutes the
Harris–entropy bound (HE) `v ≤ δ (p + log ((1 - p) t / δ))`, and every bound of this shape with a
coefficient `c < 2`. It says nothing about the constant `Λ` of the entropy envelope. -/
theorem exists_mem_bondLaws_rootCov_gt {c : ℝ} (hc : c < 2) (C : ℝ) :
    ∃ μ ∈ bondLaws (Fin 3), 0 < μ (alone 0) ∧
      μ (alone 0) * (C + c * Real.log ((1 - connProb μ 0 1) * connProb μ 1 2 / μ (alone 0))) <
        rootCov μ 0 1 2 := by
  obtain ⟨L, hL⟩ := ((tendsto_cascadeLaw (p₁ := 1 / 2) (p₂ := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) hc).eventually_gt_atTop C).exists
  have hb := (cascadeLaw_masses_pos (p₁ := 1 / 2) (p₂ := 1 / 4) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ L).2.2
  refine ⟨cascadeLaw (1 / 2) (1 / 4) L,
    cascadeLaw_mem_bondLaws ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ L, hb, ?_⟩
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hb] at hL
  linarith

end Percolation
