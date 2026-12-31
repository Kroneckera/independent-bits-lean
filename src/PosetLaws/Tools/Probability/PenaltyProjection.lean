/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Increments
public import PosetLaws.Tools.Probability.IsotonicProjection

/-!
# Projections with a penalty: resetting and averaging one coordinate function

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.5, projections with a penalty. Used by
Percolation for the site register.

For an increasing function `G` with mean `g` and a penalty `Λ ≥ 0`, the *penalized projection*
`penaltyProj p G Λ u` of `u` is the isotonic projection of `u - Λ (G - g)`. For increasing `u` it
keeps the mean, loses at most `Λ cov(G, V)` against an increasing `V`
(`bernExp_sub_penaltyProj_mul_mem`), and does not raise covariances
(`bernCov_penaltyProj_le`); its own covariance with `G` is of order `1 / Λ`, because the residual is
orthogonal to the functions of the projection (`bernExp_sub_penaltyProj_mul_comp`). Two
normalizations are used.

* **Reset** (`guardReset`): for `f` with values in `[0, 1]`, `R f = (S - g) / (1 - g)` with `S` the
  penalized projection of `f (1 - G) + G`. It is increasing with values in `[0, 1]`, agrees with `f`
  where `G` vanishes (`abs_guardReset_mul_sub_le`), has covariance at most `1 / (4 Λ (1 - g))` with
  `G` (`bernCov_guardReset_self_le`), and is close to `f` in mean square if `f` has a small
  covariance with `G` already (`bernExp_guardReset_sub_sq_le`).
* **Average** (`guardAverage`): for increasing `0 ≤ B ≤ G`, `U = S / g` with `S` the penalized
  projection of `B`. It is increasing with values in `[0, 1]`, has covariance at most `1 / (4 Λ)`
  with `G`, and `g E[U V] = E[B V]` up to `Λ cov(G, V)` for increasing `V`
  (`bernExp_guardAverage_mul_mem`). Its mean is `E B / E G` (`bernExp_guardAverage`); for the
  indicators of two events `A ⊆ G` this is the conditional probability of `A` given `G`. There is a
  one-sided version for the tests `(1_{D₂} - 1_{D₁}) φ` with increasing events `D₁ ⊆ D₂` and an
  increasing `φ` with values in `[0, 1]` (`mul_bernExp_sub_mul_guardAverage_le`).
-/

@[expose] public section

namespace PosetLaws.Tools

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {G f B u V : (ι → Bool) → ℝ} {Λ : ℝ}

/-! ### The penalized projection -/

/-- The isotonic projection of `u - Λ (G - E G)`. -/
noncomputable def penaltyProj (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) (u : (ι → Bool) → ℝ) :
    (ι → Bool) → ℝ :=
  isoProj p fun ω => u ω - Λ * (G ω - bernExp p G)

/-- The penalty is increasing. -/
theorem monotone_penalty (hG : Monotone G) (hΛ : 0 ≤ Λ) :
    Monotone fun ω => Λ * (G ω - bernExp p G) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (sub_le_sub_right (hG h) _) hΛ

/-- The penalty has mean zero. -/
theorem bernExp_penalty (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) :
    bernExp p (fun ω => Λ * (G ω - bernExp p G)) = 0 := by
  rw [bernExp_const_mul, bernExp_sub, bernExp_const, sub_self, mul_zero]

/-- The penalized projection is increasing. -/
theorem monotone_penaltyProj (hp : FullSupport p) (G : (ι → Bool) → ℝ) (Λ : ℝ)
    (u : (ι → Bool) → ℝ) : Monotone (penaltyProj p G Λ u) :=
  monotone_isoProj hp _

/-- The penalized projection is monotone in the data. -/
theorem penaltyProj_mono (hp : FullSupport p) {u u' : (ι → Bool) → ℝ} (h : ∀ ω, u ω ≤ u' ω)
    (ω : ι → Bool) : penaltyProj p G Λ u ω ≤ penaltyProj p G Λ u' ω :=
  isoProj_mono hp (fun ω => sub_le_sub_right (h ω) _) ω

/-- The penalized projection keeps the mean. -/
theorem bernExp_penaltyProj (hp : FullSupport p) (G : (ι → Bool) → ℝ) (Λ : ℝ)
    (u : (ι → Bool) → ℝ) : bernExp p (penaltyProj p G Λ u) = bernExp p u := by
  rw [penaltyProj, bernExp_isoProj hp, bernExp_sub, bernExp_penalty, sub_zero]

/-- Against an increasing function the penalized projection loses at most `Λ cov(G, V)`. -/
theorem bernExp_sub_penaltyProj_mul_mem (hp : FullSupport p) (hG : Monotone G) (hΛ : 0 ≤ Λ)
    (hu : Monotone u) (hV : Monotone V) :
    bernExp p (fun ω => (u ω - penaltyProj p G Λ u ω) * V ω) ∈ Set.Icc 0 (Λ * bernCov p G V) := by
  obtain ⟨-, h₁, h₂⟩ := contraction hp hu (monotone_penalty (p := p) hG hΛ) hV
  rw [bernExp_penalty, zero_mul, sub_zero] at h₁ h₂
  rw [bernCov_const_mul_left, bernCov_sub_left, bernCov_const_left, sub_zero] at h₂
  exact ⟨h₁, h₂⟩

/-- The penalized projection does not raise covariances with increasing functions. -/
theorem bernCov_penaltyProj_le (hp : FullSupport p) (hG : Monotone G) (hΛ : 0 ≤ Λ)
    (hu : Monotone u) (hV : Monotone V) : bernCov p (penaltyProj p G Λ u) V ≤ bernCov p u V :=
  bernCov_isoProj_sub_le hp hu (monotone_penalty hG hΛ) hV

/-- **Orthogonality**: the residual of the data against a function of the projection is the
penalty. -/
theorem bernExp_sub_penaltyProj_mul_comp (hp : FullSupport p) (G : (ι → Bool) → ℝ) (Λ : ℝ)
    (u : (ι → Bool) → ℝ) (ψ : ℝ → ℝ) :
    bernExp p (fun ω => (u ω - penaltyProj p G Λ u ω) * ψ (penaltyProj p G Λ u ω)) =
      Λ * bernCov p G fun ω => ψ (penaltyProj p G Λ u ω) := by
  have h := bernExp_sub_isoProj_mul_comp hp (fun ω => u ω - Λ * (G ω - bernExp p G)) ψ
  rw [bernCov_eq_bernExp_sub_mul, ← bernExp_const_mul, ← sub_eq_zero, ← bernExp_sub, ← h]
  exact bernExp_congr p fun ω => by simp only [penaltyProj]; ring

/-- Data above `c G`, `c ≤ Λ`, have a penalized projection above `c E G`. -/
theorem le_penaltyProj (hp : FullSupport p) (hG : Monotone G) {c : ℝ} (hc : c ≤ Λ)
    (h : ∀ ω, c * G ω ≤ u ω) (ω : ι → Bool) : c * bernExp p G ≤ penaltyProj p G Λ u ω := by
  have hz : Antitone fun ω => c * G ω - Λ * (G ω - bernExp p G) := fun ω ω' hω => by
    linarith [mul_le_mul_of_nonneg_left (hG hω) (sub_nonneg.2 hc)]
  have h' := isoProj_mono hp (fun ω => sub_le_sub_right (h ω) (Λ * (G ω - bernExp p G))) ω
  rwa [isoProj_of_antitone hp hz, bernExp_sub, bernExp_penalty, bernExp_const_mul,
    sub_zero] at h'

/-- Data below `b + c G`, `c ≤ Λ`, have a penalized projection below `b + c E G`. -/
theorem penaltyProj_le (hp : FullSupport p) (hG : Monotone G) {b c : ℝ} (hc : c ≤ Λ)
    (h : ∀ ω, u ω ≤ b + c * G ω) (ω : ι → Bool) :
    penaltyProj p G Λ u ω ≤ b + c * bernExp p G := by
  have hz : Antitone fun ω => b + c * G ω - Λ * (G ω - bernExp p G) := fun ω ω' hω => by
    linarith [mul_le_mul_of_nonneg_left (hG hω) (sub_nonneg.2 hc)]
  have h' := isoProj_mono hp (fun ω => sub_le_sub_right (h ω) (Λ * (G ω - bernExp p G))) ω
  rwa [isoProj_of_antitone hp hz, bernExp_sub, bernExp_penalty, bernExp_add, bernExp_const,
    bernExp_const_mul, sub_zero] at h'

/-! ### The reset -/

/-- The data of the reset of `f` at `G`: `f` where `G = 0` and `1` where `G = 1`. -/
def guardFill (G f : (ι → Bool) → ℝ) (ω : ι → Bool) : ℝ :=
  f ω * (1 - G ω) + G ω

/-- The **reset** of `f` at `G` with the penalty `Λ`. -/
noncomputable def guardReset (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) (f : (ι → Bool) → ℝ)
    (ω : ι → Bool) : ℝ :=
  (penaltyProj p G Λ (guardFill G f) ω - bernExp p G) / (1 - bernExp p G)

omit [Fintype ι] [DecidableEq ι] in
/-- The data of the reset are increasing. -/
theorem monotone_guardFill (hG : Monotone G) (hG1 : ∀ ω, G ω ≤ 1) (hf : Monotone f)
    (hf1 : ∀ ω, f ω ≤ 1) : Monotone (guardFill G f) := fun ω ω' h => by
  have := mul_le_mul (sub_le_sub_left (hf h) 1) (sub_le_sub_left (hG h) 1)
    (sub_nonneg.2 (hG1 ω')) (sub_nonneg.2 (hf1 ω))
  simp only [guardFill]
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The data of the reset lie between `G` and `1`. -/
theorem guardFill_mem_Icc (hG1 : ∀ ω, G ω ≤ 1) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (ω : ι → Bool) :
    guardFill G f ω ∈ Set.Icc (G ω) 1 := by
  have h := sub_nonneg.2 (hG1 ω)
  simp only [guardFill, Set.mem_Icc]
  constructor <;> linarith [mul_nonneg (hf ω).1 h, mul_le_mul_of_nonneg_right (hf ω).2 h]

/-- The penalized projection in terms of the reset. -/
theorem penaltyProj_guardFill (hg : bernExp p G < 1) (ω : ι → Bool) :
    penaltyProj p G Λ (guardFill G f) ω =
      bernExp p G + (1 - bernExp p G) * guardReset p G Λ f ω := by
  rw [guardReset, mul_div_cancel₀ _ (sub_pos.2 hg).ne', add_sub_cancel]

/-- The reset is increasing. -/
theorem monotone_guardReset (hp : FullSupport p) (hg : bernExp p G < 1) (Λ : ℝ)
    (f : (ι → Bool) → ℝ) : Monotone (guardReset p G Λ f) := fun _ _ h =>
  div_le_div_of_nonneg_right (sub_le_sub_right (monotone_penaltyProj hp _ _ _ h) _)
    (sub_pos.2 hg).le

/-- The reset is monotone in the function. -/
theorem guardReset_mono (hp : FullSupport p) (hG1 : ∀ ω, G ω ≤ 1) (hg : bernExp p G < 1)
    {f f' : (ι → Bool) → ℝ} (h : ∀ ω, f ω ≤ f' ω) (ω : ι → Bool) :
    guardReset p G Λ f ω ≤ guardReset p G Λ f' ω :=
  div_le_div_of_nonneg_right (sub_le_sub_right (penaltyProj_mono hp (fun ω =>
    add_le_add_left (mul_le_mul_of_nonneg_right (h ω) (sub_nonneg.2 (hG1 ω))) _) ω) _)
    (sub_pos.2 hg).le

/-- The reset has values in `[0, 1]`. -/
theorem guardReset_mem_Icc (hp : FullSupport p) (hG : Monotone G) (hG1 : ∀ ω, G ω ≤ 1)
    (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (ω : ι → Bool) :
    guardReset p G Λ f ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := le_penaltyProj hp hG hΛ (u := guardFill G f)
    (fun ω => by simpa using (guardFill_mem_Icc hG1 hf ω).1) ω
  have h₁ := penaltyProj_le hp hG (b := 1) (c := 0) (zero_le_one.trans hΛ) (u := guardFill G f)
    (fun ω => by simpa using (guardFill_mem_Icc hG1 hf ω).2) ω
  exact ⟨div_nonneg (by linarith) (sub_pos.2 hg).le,
    (div_le_one (sub_pos.2 hg)).2 (by linarith)⟩

/-- Covariances of the reset and of the penalized projection. -/
theorem bernCov_guardReset (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) (f V : (ι → Bool) → ℝ) :
    bernCov p (guardReset p G Λ f) V =
      bernCov p (penaltyProj p G Λ (guardFill G f)) V / (1 - bernExp p G) := by
  rw [show guardReset p G Λ f = fun ω => (1 - bernExp p G)⁻¹ *
    (penaltyProj p G Λ (guardFill G f) ω - bernExp p G) from funext fun ω => div_eq_inv_mul _ _,
    bernCov_const_mul_left, bernCov_sub_left, bernCov_const_left, sub_zero, div_eq_inv_mul]

/-- The reset agrees with `f` where `G` vanishes, tested by an increasing function. -/
private theorem abs_guardReset_mul_sub_le_of_monotone (hp : FullSupport p) (hG : Monotone G)
    (hG1 : ∀ ω, G ω ≤ 1) (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : Monotone f)
    (hf1 : ∀ ω, f ω ≤ 1) (hV : Monotone V) :
    |(1 - bernExp p G) * bernExp p (fun ω => guardReset p G Λ f ω * V ω) -
      bernExp p (fun ω => f ω * (1 - G ω) * V ω)| ≤ Λ * bernCov p G V := by
  obtain ⟨h₀, h₁⟩ := bernExp_sub_penaltyProj_mul_mem hp hG (zero_le_one.trans hΛ)
    (monotone_guardFill hG hG1 hf hf1) hV
  have hc := bernCov_nonneg hp.isBias hG hV
  have e : (1 - bernExp p G) * bernExp p (fun ω => guardReset p G Λ f ω * V ω) -
      bernExp p (fun ω => f ω * (1 - G ω) * V ω) = bernCov p G V -
        bernExp p fun ω => (guardFill G f ω - penaltyProj p G Λ (guardFill G f) ω) * V ω := by
    simp only [penaltyProj_guardFill hg, bernCov, ← bernExp_const_mul, ← bernExp_sub]
    exact bernExp_congr p fun ω => by simp only [guardFill]; ring
  rw [e, abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.2 hΛ) hc]

/-- **The reset agrees with `f` where `G` vanishes**, up to `Λ cov(G, a)` for a test function `V`
whose increments are bounded by `a`. -/
theorem abs_guardReset_mul_sub_le (hp : FullSupport p) (hG : Monotone G) (hG1 : ∀ ω, G ω ≤ 1)
    (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : Monotone f) (hf1 : ∀ ω, f ω ≤ 1)
    {a : (ι → Bool) → ℝ} (hV : IncrementLE V a) :
    |(1 - bernExp p G) * bernExp p (fun ω => guardReset p G Λ f ω * V ω) -
      bernExp p (fun ω => f ω * (1 - G ω) * V ω)| ≤ Λ * bernCov p G a := by
  have h₁ := abs_guardReset_mul_sub_le_of_monotone hp hG hG1 hg hΛ hf hf1 hV.monotone_add
  have h₂ := abs_guardReset_mul_sub_le_of_monotone hp hG hG1 hg hΛ hf hf1 hV.monotone_sub
  simp only [mul_add (guardReset p G Λ f _), mul_add (f _ * _), mul_sub (guardReset p G Λ f _),
    mul_sub (f _ * _), bernExp_add, bernExp_sub, bernCov_add_right, bernCov_sub_right] at h₁ h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **The reset hardly feels `G`.** -/
theorem bernCov_guardReset_self_le (hp : FullSupport p) (hG : Monotone G)
    (hG01 : ∀ ω, G ω ∈ Set.Icc (0 : ℝ) 1)
    (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    bernCov p (guardReset p G Λ f) G ≤ 1 / (4 * Λ * (1 - bernExp p G)) := by
  have hm := guardFill_mem_Icc (fun ω => (hG01 ω).2) hf
  have hP : ∀ ω, 0 ≤ penaltyProj p G Λ (guardFill G f) ω := fun ω => by
    simpa using le_penaltyProj hp hG (zero_le_one.trans hΛ) (u := guardFill G f)
      (fun ω => by simpa using (hG01 ω).1.trans (hm ω).1) ω
  have h := bernExp_sub_penaltyProj_mul_comp hp G Λ (guardFill G f) id
  have hle : Λ * bernCov p G (penaltyProj p G Λ (guardFill G f)) ≤ 1 / 4 := by
    rw [← bernExp_const p (1 / 4)]
    refine h.symm.trans_le (bernExp_mono hp.isBias fun ω => ?_)
    dsimp only [id]
    linarith [mul_le_mul_of_nonneg_right (hm ω).2 (hP ω),
      sq_nonneg (penaltyProj p G Λ (guardFill G f) ω - 1 / 2)]
  rw [bernCov_guardReset, ← div_div, bernCov_comm]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hg).le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The reset raises the covariance with an increasing function by at most that of `G`. -/
theorem bernCov_guardReset_le (hp : FullSupport p) (hG : Monotone G)
    (hG01 : ∀ ω, G ω ∈ Set.Icc (0 : ℝ) 1) (hg : bernExp p G < 1) (hΛ : 0 ≤ Λ) (hf : Monotone f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) (hV : Monotone V) :
    bernCov p (guardReset p G Λ f) V ≤ (bernCov p f V + bernCov p G V) / (1 - bernExp p G) := by
  have h := (bernCov_penaltyProj_le hp hG hΛ
    (monotone_guardFill hG (fun ω => (hG01 ω).2) hf fun ω => (hf01 ω).2) hV).trans
      (bernCov_le_bernCov_of_monotone_sub hp.isBias (C := fun ω => f ω + G ω) ?_ hV)
  · rw [bernCov_add_left] at h
    rw [bernCov_guardReset]
    exact div_le_div_of_nonneg_right h (sub_pos.2 hg).le
  · have e : (fun ω => f ω + G ω - guardFill G f ω) = fun ω => f ω * G ω :=
      funext fun ω => by simp only [guardFill]; ring
    rw [e]
    exact hf.mul hG (fun ω => (hf01 ω).1) fun ω => (hG01 ω).1

/-- The mean square of the reset is at most its inner product with the function. -/
theorem bernExp_guardReset_sq_le (hp : FullSupport p) (hG : Monotone G) (hG1 : ∀ ω, G ω ≤ 1)
    (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : Monotone f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    bernExp p (fun ω => guardReset p G Λ f ω ^ 2) ≤
      bernExp p fun ω => f ω * guardReset p G Λ f ω := by
  have hr := monotone_guardReset hp hg Λ f
  have h₁ := mul_nonneg (sub_nonneg.2 hΛ) (bernCov_nonneg hp.isBias hG hr)
  have h₂ : 0 ≤ bernCov p G fun ω => f ω * guardReset p G Λ f ω :=
    bernCov_nonneg hp.isBias hG (hf.mul hr (fun ω => (hf01 ω).1)
      fun ω => (guardReset_mem_Icc hp hG hG1 hg hΛ hf01 ω).1)
  -- orthogonality of the residual to the reset
  have h : bernExp p (fun ω => (guardFill G f ω - penaltyProj p G Λ (guardFill G f) ω) *
      guardReset p G Λ f ω) = Λ * bernCov p G (guardReset p G Λ f) :=
    bernExp_sub_penaltyProj_mul_comp hp G Λ (guardFill G f)
      fun x => (x - bernExp p G) / (1 - bernExp p G)
  have e : bernExp p (fun ω => (guardFill G f ω - penaltyProj p G Λ (guardFill G f) ω) *
      guardReset p G Λ f ω) = bernCov p G (guardReset p G Λ f) -
        bernCov p G (fun ω => f ω * guardReset p G Λ f ω) + (1 - bernExp p G) *
          (bernExp p (fun ω => f ω * guardReset p G Λ f ω) -
            bernExp p fun ω => guardReset p G Λ f ω ^ 2) := by
    simp only [penaltyProj_guardFill hg, bernCov, ← bernExp_const_mul, ← bernExp_sub, ← bernExp_add]
    exact bernExp_congr p fun ω => by simp only [guardFill]; ring
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 hg)
  linarith

/-- **A function that hardly feels `G` is close to its reset** in mean square. -/
theorem bernExp_guardReset_sub_sq_le (hp : FullSupport p) (hG : Monotone G)
    (hG1 : ∀ ω, G ω ≤ 1) (hg : bernExp p G < 1) (hΛ : 1 ≤ Λ) (hf : Monotone f)
    (hf01 : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    bernExp p (fun ω => (guardReset p G Λ f ω - f ω) ^ 2) ≤
      (Λ + 2) * bernCov p f G / (1 - bernExp p G) := by
  have h₁ := bernExp_guardReset_sq_le hp hG hG1 hg hΛ hf hf01
  have h₂ := (abs_le.1 (abs_guardReset_mul_sub_le hp hG hG1 hg hΛ hf (fun ω => (hf01 ω).2)
    hf.incrementLE)).1
  have h₃ := bernCov_mul_le hp.isBias hf hf hG hf01 hf01
  have e₁ : bernExp p (fun ω => (guardReset p G Λ f ω - f ω) ^ 2) =
      bernExp p (fun ω => guardReset p G Λ f ω ^ 2) -
        2 * bernExp p (fun ω => f ω * guardReset p G Λ f ω) + bernExp p fun ω => f ω * f ω := by
    simp only [← bernExp_const_mul, ← bernExp_sub, ← bernExp_add]
    exact bernExp_congr p fun ω => by ring
  have e₂ : bernExp p (fun ω => f ω * (1 - G ω) * f ω) =
      (1 - bernExp p G) * bernExp p (fun ω => f ω * f ω) - bernCov p (fun ω => f ω * f ω) G := by
    rw [bernCov_comm]
    simp only [bernCov, ← bernExp_const_mul, ← bernExp_sub]
    exact bernExp_congr p fun ω => by ring
  simp only [mul_comm (guardReset p G Λ f _), bernCov_comm p G, e₂] at h₂
  rw [le_div_iff₀ (sub_pos.2 hg), e₁]
  linarith [mul_le_mul_of_nonneg_right h₁ (sub_pos.2 hg).le]

/-! ### The average -/

/-- The **average** of `B ≤ G` over `G` with the penalty `Λ`. -/
noncomputable def guardAverage (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) (B : (ι → Bool) → ℝ)
    (ω : ι → Bool) : ℝ :=
  penaltyProj p G Λ B ω / bernExp p G

/-- The average is increasing. -/
theorem monotone_guardAverage (hp : FullSupport p) (hg : 0 < bernExp p G) (Λ : ℝ)
    (B : (ι → Bool) → ℝ) : Monotone (guardAverage p G Λ B) := fun _ _ h =>
  div_le_div_of_nonneg_right (monotone_penaltyProj hp _ _ _ h) hg.le

/-- The average is monotone in the function. -/
theorem guardAverage_mono (hp : FullSupport p) (hg : 0 < bernExp p G) {B B' : (ι → Bool) → ℝ}
    (h : ∀ ω, B ω ≤ B' ω) (ω : ι → Bool) : guardAverage p G Λ B ω ≤ guardAverage p G Λ B' ω :=
  div_le_div_of_nonneg_right (penaltyProj_mono hp h ω) hg.le

/-- The penalized projection of `B` has values in `[0, E G]`. -/
private theorem penaltyProj_mem_Icc (hp : FullSupport p) (hG : Monotone G) (hΛ : 1 ≤ Λ)
    (hB0 : ∀ ω, 0 ≤ B ω) (hBG : ∀ ω, B ω ≤ G ω) (ω : ι → Bool) :
    penaltyProj p G Λ B ω ∈ Set.Icc 0 (bernExp p G) :=
  ⟨by simpa using le_penaltyProj hp hG (c := 0) (zero_le_one.trans hΛ) (by simpa using hB0) ω,
    by simpa using penaltyProj_le hp hG (b := 0) hΛ (by simpa using hBG) ω⟩

/-- The average has values in `[0, 1]`. -/
theorem guardAverage_mem_Icc (hp : FullSupport p) (hG : Monotone G) (hg : 0 < bernExp p G)
    (hΛ : 1 ≤ Λ) (hB0 : ∀ ω, 0 ≤ B ω) (hBG : ∀ ω, B ω ≤ G ω) (ω : ι → Bool) :
    guardAverage p G Λ B ω ∈ Set.Icc (0 : ℝ) 1 :=
  have h := penaltyProj_mem_Icc hp hG hΛ hB0 hBG ω
  ⟨div_nonneg h.1 hg.le, (div_le_one hg).2 h.2⟩

/-- **The average replaces `B`** against every increasing function, up to its covariance with
`G`. -/
theorem bernExp_guardAverage_mul_mem (hp : FullSupport p) (hG : Monotone G) (hg : 0 < bernExp p G)
    (hΛ : 0 ≤ Λ) (hB : Monotone B) (hV : Monotone V) :
    bernExp p (fun ω => B ω * V ω) -
      bernExp p G * bernExp p (fun ω => guardAverage p G Λ B ω * V ω) ∈
        Set.Icc 0 (Λ * bernCov p G V) := by
  rw [← bernExp_const_mul, ← bernExp_sub, bernExp_congr p fun ω => show _ =
    (B ω - penaltyProj p G Λ B ω) * V ω by rw [guardAverage]; field_simp]
  exact bernExp_sub_penaltyProj_mul_mem hp hG hΛ hB hV

/-- Covariances of the average and of the penalized projection. -/
theorem bernCov_guardAverage (p : ι → ℝ) (G : (ι → Bool) → ℝ) (Λ : ℝ) (B V : (ι → Bool) → ℝ) :
    bernCov p (guardAverage p G Λ B) V = bernCov p (penaltyProj p G Λ B) V / bernExp p G := by
  rw [show guardAverage p G Λ B = fun ω => (bernExp p G)⁻¹ * penaltyProj p G Λ B ω from
    funext fun ω => div_eq_inv_mul _ _, bernCov_const_mul_left, div_eq_inv_mul]

/-- The average hardly feels `G`. -/
theorem bernCov_guardAverage_self_le (hp : FullSupport p) (hg : 0 < bernExp p G) (hΛ : 0 < Λ)
    (hG1 : ∀ ω, G ω ≤ 1) (hB0 : ∀ ω, 0 ≤ B ω) (hBG : ∀ ω, B ω ≤ G ω) :
    bernCov p (guardAverage p G Λ B) G ≤ 1 / (4 * Λ) := by
  have h := bernExp_sub_penaltyProj_mul_comp hp G Λ B id
  have hle : Λ * bernCov p G (penaltyProj p G Λ B) ≤ bernExp p G / 4 := by
    rw [← bernExp_div_const]
    refine h.symm.trans_le (bernExp_mono hp.isBias fun ω => ?_)
    dsimp only [id]
    linarith [sq_nonneg (B ω / 2 - penaltyProj p G Λ B ω), hBG ω,
      mul_nonneg (hB0 ω) (sub_nonneg.2 ((hBG ω).trans (hG1 ω)))]
  rw [bernCov_guardAverage, bernCov_comm, div_le_iff₀ hg, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by linarith)]
  linarith

/-- The average raises covariances with increasing functions at most by the factor `1 / E G`. -/
theorem bernCov_guardAverage_le (hp : FullSupport p) (hG : Monotone G) (hg : 0 < bernExp p G)
    (hΛ : 0 ≤ Λ) (hB : Monotone B) (hV : Monotone V) :
    bernCov p (guardAverage p G Λ B) V ≤ bernCov p B V / bernExp p G := by
  rw [bernCov_guardAverage]
  exact div_le_div_of_nonneg_right (bernCov_penaltyProj_le hp hG hΛ hB hV) hg.le

/-- **The mean of the average** of `B` over `G` is `E B / E G`. -/
theorem bernExp_guardAverage (hp : FullSupport p) (G : (ι → Bool) → ℝ) (Λ : ℝ)
    (B : (ι → Bool) → ℝ) : bernExp p (guardAverage p G Λ B) = bernExp p B / bernExp p G := by
  rw [← bernExp_penaltyProj hp G Λ B, ← bernExp_div_const]
  rfl

/-- **Signed tests.** Let `D₁ ⊆ D₂` be increasing events, and let `φ` be increasing with values in
`[0, 1]`. Then, for the test `(1_{D₂} - 1_{D₁}) φ`, the average times `E G` exceeds `B` by at most
`Λ cov(G, 1_{D₁})`. -/
theorem mul_bernExp_sub_mul_guardAverage_le (hp : FullSupport p) (hG : Monotone G)
    (hg : 0 < bernExp p G) (hΛ : 0 ≤ Λ) (hB : Monotone B) {D₁ D₂ : Set (ι → Bool)}
    (hD₁ : IsUpperSet D₁) (hD₂ : IsUpperSet D₂) (hD : D₁ ⊆ D₂) {φ : (ι → Bool) → ℝ}
    (hφ : Monotone φ) (hφ01 : ∀ ω, φ ω ∈ Set.Icc (0 : ℝ) 1) :
    bernExp p G * bernExp p (fun ω =>
        (D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω * guardAverage p G Λ B ω) ≤
      bernExp p (fun ω => (D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω * B ω) +
        Λ * bernCov p G (D₁.indicator 1) := by
  -- the function `(1_{D₂} - 1_{D₁}) φ + 1_{D₁}` is increasing
  have hV : Monotone fun ω => (D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω + D₁.indicator 1 ω := by
    intro ω ω' h
    by_cases h₁ : ω ∈ D₁
    · simp [h₁, hD h₁, hD₁ h h₁, hD (hD₁ h h₁)]
    by_cases h₂ : ω ∈ D₂
    · by_cases h₁' : ω' ∈ D₁
      · simpa [h₁, h₂, h₁', hD h₁'] using (hφ01 ω).2
      · simpa [h₁, h₂, h₁', hD₂ h h₂] using hφ h
    · by_cases h₁' : ω' ∈ D₁
      · simp [h₁, h₂, h₁', hD h₁']
      · by_cases h₂' : ω' ∈ D₂
        · simpa [h₁, h₂, h₁', h₂'] using (hφ01 ω').1
        · simp [h₁, h₂, h₁', h₂']
  have ha := (bernExp_guardAverage_mul_mem hp hG hg hΛ hB hV).1
  have hb := (bernExp_guardAverage_mul_mem hp hG hg hΛ hB hD₁.monotone_indicator_one).2
  have hsplit (U : (ι → Bool) → ℝ) : bernExp p (fun ω => U ω *
      ((D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω + D₁.indicator 1 ω)) =
      bernExp p (fun ω => (D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω * U ω) +
        bernExp p (fun ω => U ω * D₁.indicator 1 ω) := by
    rw [← bernExp_add]
    exact bernExp_congr p fun ω => by ring
  rw [hsplit, hsplit] at ha
  linarith [mul_add (bernExp p G) (bernExp p fun ω =>
    (D₂.indicator 1 ω - D₁.indicator 1 ω) * φ ω * guardAverage p G Λ B ω)
    (bernExp p fun ω => guardAverage p G Λ B ω * D₁.indicator 1 ω)]

end PosetLaws.Tools
