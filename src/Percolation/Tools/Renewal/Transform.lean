/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Percolation.Tools.Renewal.Equation

/-!
# Transforms of kernels with a height and a transverse displacement in `ℤ ^ ι`

Outline: `GUIDE.md` §1.15.

For a kernel `g` on `ℕ × (ι → ℤ)` with moments, this file studies the sums
`∑ g (n, y) a n e ^ (i θ · y)` for a height profile `a : ℕ → ℂ`. The profile `a n = z ^ n` gives the
joint generating function, the profile `a n = ∑_{j < n} z ^ j ρ ^ (n - 1 - j)` its divided
difference in the height variable.

* `Percolation.Renewal.phase`: the phase `θ · y`.
* `Percolation.Renewal.momentWeight`: the weight `r ^ n (1 + |y| ^ 2) ^ 2`.
* `Percolation.Renewal.pair`: the sum above; `Percolation.Renewal.norm_pair_le` bounds it, and
  `Percolation.Renewal.norm_pair_sub_pair_zero_le` compares it, for an even kernel, with the value
  at `θ = 0`, with an error quadratic in `θ`.
* `Percolation.Renewal.pair_pow_sub_pair_pow`: the divided difference.
-/

@[expose] public section

open DiscreteConvolution Finset

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- The phase `θ · y` of a frequency `θ` and a lattice vector `y`. -/
def phase (θ : ι → ℝ) (y : ι → ℤ) : ℝ := ∑ i, θ i * y i

@[simp]
theorem phase_zero_left (y : ι → ℤ) : phase 0 y = 0 := by simp [phase]

@[simp]
theorem phase_zero_right (θ : ι → ℝ) : phase θ 0 = 0 := by simp [phase]

theorem phase_neg_right (θ : ι → ℝ) (y : ι → ℤ) : phase θ (-y) = -phase θ y := by
  simp [phase]

theorem phase_add_right (θ : ι → ℝ) (y z : ι → ℤ) : phase θ (y + z) = phase θ y + phase θ z := by
  simp [phase, mul_add, sum_add_distrib]

@[fun_prop]
theorem continuous_phase (y : ι → ℤ) : Continuous fun θ : ι → ℝ => phase θ y := by
  unfold phase
  fun_prop

/-- Cauchy–Schwarz for the phase. -/
theorem sq_phase_le (θ : ι → ℝ) (y : ι → ℤ) :
    phase θ y ^ 2 ≤ (∑ i, θ i ^ 2) * ∑ i, (y i : ℝ) ^ 2 :=
  sum_mul_sq_le_sq_mul_sq _ _ _

/-- The weight `r ^ n (1 + |y| ^ 2) ^ 2` of the point `(n, y)`. -/
def momentWeight (r : ℝ) (v : ℕ × (ι → ℤ)) : ℝ :=
  r ^ v.1 * (1 + ∑ i, (v.2 i : ℝ) ^ 2) ^ 2

theorem momentWeight_nonneg {r : ℝ} (hr : 0 ≤ r) (v : ℕ × (ι → ℤ)) : 0 ≤ momentWeight r v :=
  mul_nonneg (pow_nonneg hr _) (sq_nonneg _)

/-- The moment of a kernel is nonnegative. -/
theorem tsum_momentWeight_mul_norm_nonneg {r : ℝ} (hr : 0 ≤ r) (g : ℕ × (ι → ℤ) → ℝ) :
    0 ≤ ∑' v, momentWeight r v * ‖g v‖ :=
  tsum_nonneg fun v => mul_nonneg (momentWeight_nonneg hr v) (norm_nonneg _)

theorem one_le_transverse (y : ι → ℤ) : (1 : ℝ) ≤ (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 :=
  one_le_pow₀ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

theorem pow_le_momentWeight {r : ℝ} (hr : 0 ≤ r) (v : ℕ × (ι → ℤ)) : r ^ v.1 ≤ momentWeight r v :=
  le_mul_of_one_le_right (pow_nonneg hr _) (one_le_transverse _)

/-- A kernel with moments is absolutely summable against `x ^ n` for `0 ≤ x ≤ r`. -/
theorem summable_pow_mul_norm_of_moment {x r : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r)
    {g : ℕ × (ι → ℤ) → ℝ} (hg : Summable fun v => momentWeight r v * ‖g v‖) :
    Summable fun v => x ^ v.1 * ‖g v‖ :=
  hg.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hx _) (norm_nonneg _)) fun v =>
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hx hxr _).trans
      (pow_le_momentWeight (hx.trans hxr) v)) (norm_nonneg _)

theorem sq_norm_le_transverse (y : ι → ℤ) :
    ∑ i, (y i : ℝ) ^ 2 ≤ (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 := by
  linarith [sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (y i : ℝ),
    sq_nonneg (∑ i, (y i : ℝ) ^ 2)]

/-- The moment weights are submultiplicative up to the factor `4`. -/
theorem momentWeight_add_le {r : ℝ} (hr : 0 ≤ r) (a b : ℕ × (ι → ℤ)) :
    momentWeight r (a + b) ≤ 4 * (momentWeight r a * momentWeight r b) := by
  have h : ∑ i, ((a.2 i + b.2 i : ℤ) : ℝ) ^ 2 ≤
      2 * ∑ i, (a.2 i : ℝ) ^ 2 + 2 * ∑ i, (b.2 i : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    push_cast
    linarith [sq_nonneg ((a.2 i : ℝ) - b.2 i)]
  have hA : 0 ≤ ∑ i, (a.2 i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, (b.2 i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hAB : 0 ≤ ∑ i, ((a.2 i + b.2 i : ℤ) : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [momentWeight, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add]
  set A := ∑ i, (a.2 i : ℝ) ^ 2
  set B := ∑ i, (b.2 i : ℝ) ^ 2
  calc r ^ a.1 * r ^ b.1 * (1 + ∑ i, ((a.2 i + b.2 i : ℤ) : ℝ) ^ 2) ^ 2
      ≤ r ^ a.1 * r ^ b.1 * (2 * ((1 + A) * (1 + B))) ^ 2 := by
        gcongr
        linarith [mul_nonneg hA hB]
    _ = 4 * (r ^ a.1 * (1 + A) ^ 2 * (r ^ b.1 * (1 + B) ^ 2)) := by ring

/-- The sum of `g (n, y) a n e ^ (i θ · y)` for a kernel `g` and a height profile `a`. -/
noncomputable def pair (g : ℕ × (ι → ℤ) → ℝ) (a : ℕ → ℂ) (θ : ι → ℝ) : ℂ :=
  ∑' v, (g v : ℂ) * (a v.1 * Complex.exp (phase θ v.2 * Complex.I))

section Bounds

variable {g : ℕ × (ι → ℤ) → ℝ} {r : ℝ}

private theorem norm_mul_le_mul_momentWeight {a : ℕ × (ι → ℤ) → ℂ} {K : ℝ}
    (ha : ∀ v, ‖a v‖ ≤ K * momentWeight r v) (v : ℕ × (ι → ℤ)) :
    ‖(g v : ℂ) * a v‖ ≤ K * (momentWeight r v * ‖g v‖) := by
  rw [norm_mul, Complex.norm_real, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha v) (norm_nonneg _)

/-- The basic domination: a kernel with moments is summable against every function bounded by the
moment weight. -/
theorem summable_mul_of_le_momentWeight (hg : Summable fun v => momentWeight r v * ‖g v‖)
    {a : ℕ × (ι → ℤ) → ℂ} {K : ℝ} (ha : ∀ v, ‖a v‖ ≤ K * momentWeight r v) :
    Summable fun v => ‖(g v : ℂ) * a v‖ :=
  (hg.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_le_mul_momentWeight ha)

theorem norm_tsum_mul_le_of_le_momentWeight (hg : Summable fun v => momentWeight r v * ‖g v‖)
    {a : ℕ × (ι → ℤ) → ℂ} {K : ℝ} (ha : ∀ v, ‖a v‖ ≤ K * momentWeight r v) :
    ‖∑' v, (g v : ℂ) * a v‖ ≤ K * ∑' v, momentWeight r v * ‖g v‖ := by
  rw [← tsum_mul_left]
  exact tsum_of_norm_bounded (hg.mul_left K).hasSum (norm_mul_le_mul_momentWeight ha)

theorem norm_mul_exp_phase (c : ℂ) (θ : ι → ℝ) (y : ι → ℤ) :
    ‖c * Complex.exp (phase θ y * Complex.I)‖ = ‖c‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- A profile bounded by `B r ^ n` is dominated by the moment weight. -/
theorem norm_profile_le {a : ℕ → ℂ} {B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * r ^ n) (θ : ι → ℝ) (v : ℕ × (ι → ℤ)) :
    ‖a v.1 * Complex.exp (phase θ v.2 * Complex.I)‖ ≤ B * momentWeight r v := by
  rw [norm_mul_exp_phase]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (pow_le_momentWeight hr v) hB)

theorem norm_pair_le (hr : 0 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖)
    {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ n, ‖a n‖ ≤ B * r ^ n) (θ : ι → ℝ) :
    ‖pair g a θ‖ ≤ B * ∑' v, momentWeight r v * ‖g v‖ :=
  norm_tsum_mul_le_of_le_momentWeight hg (norm_profile_le hr hB ha θ)

private theorem norm_pow_le_one_mul_pow {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) : ‖z ^ n‖ ≤ 1 * r ^ n := by
  rw [norm_pow, one_mul]
  exact pow_le_pow_left₀ (norm_nonneg z) hz n

/-- The profile `z ^ n` is dominated by the moment weight for `‖z‖ ≤ r`. -/
theorem norm_pow_mul_exp_phase_le (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) (θ : ι → ℝ)
    (v : ℕ × (ι → ℤ)) :
    ‖z ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)‖ ≤ momentWeight r v := by
  simpa using norm_profile_le hr zero_le_one (norm_pow_le_one_mul_pow hz) θ v

/-- The generating function is bounded by the moment of the kernel on the disc of radius `r`. -/
theorem norm_pair_pow_le (hr : 0 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖) {z : ℂ}
    (hz : ‖z‖ ≤ r) (θ : ι → ℝ) :
    ‖pair g (fun n => z ^ n) θ‖ ≤ ∑' v, momentWeight r v * ‖g v‖ := by
  simpa using norm_pair_le hr hg zero_le_one (norm_pow_le_one_mul_pow hz) θ

/-- For an even kernel the exponential may be replaced by the cosine. -/
theorem pair_eq_tsum_cos (hr : 0 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖)
    (heven : ∀ n y, g (n, -y) = g (n, y)) {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n, ‖a n‖ ≤ B * r ^ n) (θ : ι → ℝ) :
    pair g a θ = ∑' v, (g v : ℂ) * (a v.1 * (Real.cos (phase θ v.2) : ℂ)) := by
  have hs := (summable_mul_of_le_momentWeight hg (norm_profile_le hr hB ha θ)).of_norm
  let e : ℕ × (ι → ℤ) ≃ ℕ × (ι → ℤ) := (Equiv.refl ℕ).prodCongr (Equiv.neg _)
  have hs' : Summable fun v : ℕ × (ι → ℤ) =>
      (g v : ℂ) * (a v.1 * Complex.exp (-(phase θ v.2 * Complex.I))) := by
    refine (e.summable_iff.2 hs).congr fun ⟨n, y⟩ => ?_
    simp [e, heven, phase_neg_right]
  have he : pair g a θ = ∑' v, (g v : ℂ) * (a v.1 * Complex.exp (-(phase θ v.2 * Complex.I))) := by
    rw [pair, ← e.tsum_eq]
    refine tsum_congr fun ⟨n, y⟩ => ?_
    simp [e, heven, phase_neg_right]
  have h2 : 2 * pair g a θ = 2 * ∑' v, (g v : ℂ) * (a v.1 * (Real.cos (phase θ v.2) : ℂ)) := by
    rw [two_mul]
    nth_rewrite 2 [he]
    rw [pair, ← hs.tsum_add hs', ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  exact mul_left_cancel₀ two_ne_zero h2

/-- The generating function of an even kernel as a sum of cosines. -/
theorem pair_pow_eq_tsum_cos (hr : 0 ≤ r) (hg : Summable fun v => momentWeight r v * ‖g v‖)
    (heven : ∀ n y, g (n, -y) = g (n, y)) {z : ℂ} (hz : ‖z‖ ≤ r) (θ : ι → ℝ) :
    pair g (fun n => z ^ n) θ =
      ∑' v, (g v : ℂ) * (z ^ v.1 * (Real.cos (phase θ v.2) : ℂ)) :=
  pair_eq_tsum_cos hr hg heven zero_le_one (norm_pow_le_one_mul_pow hz) θ

/-- `1 - cos` is at most half the square. -/
theorem abs_cos_phase_sub_one_le (θ : ι → ℝ) (y : ι → ℤ) :
    |Real.cos (phase θ y) - 1| ≤ (∑ i, θ i ^ 2) * (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := phase θ y)
  have h2 := Real.cos_le_one (phase θ y)
  have h3 := sq_phase_le θ y
  have hq : 0 ≤ ∑ i, θ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_left (sq_norm_le_transverse y) hq
  rw [abs_of_nonpos (by linarith)]
  linarith [sq_nonneg (phase θ y)]

/-- **Comparison with frequency zero.** For an even kernel, changing the profile `a` into `b` and
the frequency `θ` into `0` costs at most the change of the profile and a term quadratic in `θ`. -/
theorem norm_pair_sub_pair_zero_le (hr : 0 ≤ r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (heven : ∀ n y, g (n, -y) = g (n, y))
    {a b : ℕ → ℂ} {B B' B'' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hB'' : 0 ≤ B'')
    (ha : ∀ n, ‖a n‖ ≤ B * r ^ n) (hb : ∀ n, ‖b n‖ ≤ B'' * r ^ n)
    (hab : ∀ n, ‖a n - b n‖ ≤ B' * r ^ n) (θ : ι → ℝ) :
    ‖pair g a θ - pair g b 0‖ ≤
      (B * (∑ i, θ i ^ 2) + B') * ∑' v, momentWeight r v * ‖g v‖ := by
  have hcos : ∀ (c : ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ n, ‖c n‖ ≤ B * r ^ n) → ∀ (θ : ι → ℝ)
      (v : ℕ × (ι → ℤ)), ‖c v.1 * (Real.cos (phase θ v.2) : ℂ)‖ ≤ B * momentWeight r v := by
    intro c B hB hc θ v
    rw [norm_mul, Complex.norm_real]
    calc ‖c v.1‖ * ‖Real.cos (phase θ v.2)‖ ≤ ‖c v.1‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
      _ ≤ B * momentWeight r v := by
          rw [mul_one]
          exact (hc _).trans (mul_le_mul_of_nonneg_left (pow_le_momentWeight hr v) hB)
  rw [pair_eq_tsum_cos hr hg heven hB ha, pair_eq_tsum_cos hr hg heven hB'' hb,
    ← (summable_mul_of_le_momentWeight hg (hcos a B hB ha θ)).of_norm.tsum_sub
      (summable_mul_of_le_momentWeight hg (hcos b B'' hB'' hb 0)).of_norm]
  simp_rw [← mul_sub]
  refine norm_tsum_mul_le_of_le_momentWeight hg fun v => ?_
  rw [phase_zero_left, Real.cos_zero, Complex.ofReal_one, mul_one]
  have hsplit : a v.1 * (Real.cos (phase θ v.2) : ℂ) - b v.1 =
      a v.1 * ((Real.cos (phase θ v.2) - 1 : ℝ) : ℂ) + (a v.1 - b v.1) := by
    push_cast
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, add_mul]
  refine add_le_add ?_ ((hab _).trans (mul_le_mul_of_nonneg_left (pow_le_momentWeight hr v) hB'))
  calc ‖a v.1‖ * ‖Real.cos (phase θ v.2) - 1‖
      ≤ (B * r ^ v.1) * ((∑ i, θ i ^ 2) * (1 + ∑ i, (v.2 i : ℝ) ^ 2) ^ 2) :=
        mul_le_mul (ha _) (abs_cos_phase_sub_one_le θ v.2) (norm_nonneg _) (by positivity)
    _ = B * (∑ i, θ i ^ 2) * momentWeight r v := by
        rw [momentWeight]
        ring

end Bounds

section DividedDifference

/-- Quadratic factors are absorbed by a larger geometric rate. -/
theorem exists_sq_mul_pow_le {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) :
    ∃ K, 0 < K ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n := by
  have hr : 0 < r := hs.trans_lt hsr
  have hlt : ‖s / r‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hr]
    exact hsr
  obtain ⟨K, hK⟩ :=
    (summable_pow_mul_geometric_of_norm_lt_one 2 hlt).tendsto_atTop_zero.bddAbove_range
  refine ⟨max K 1, by positivity, fun n => ?_⟩
  have h := (hK ⟨n, rfl⟩).trans (le_max_left K 1)
  simp only [div_pow] at h
  rwa [← mul_div_assoc, div_le_iff₀ (pow_pos hr n)] at h

/-- The height profile of the divided difference of `z ^ n`. -/
noncomputable def divProfile (ρ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, z ^ j * (ρ : ℂ) ^ (n - 1 - j)

theorem norm_divProfile_le {ρ s : ℝ} {z : ℂ} (hs : 1 ≤ s) (hρ : 0 ≤ ρ) (hρs : ρ ≤ s)
    (hz : ‖z‖ ≤ s) (n : ℕ) : ‖divProfile ρ z n‖ ≤ (n : ℝ) ^ 2 * s ^ n := by
  have hterm : ∀ j ∈ range n, ‖z ^ j * (ρ : ℂ) ^ (n - 1 - j)‖ ≤ s ^ n := fun j hj => by
    have hj := mem_range.1 hj
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ]
    calc ‖z‖ ^ j * ρ ^ (n - 1 - j) ≤ s ^ j * s ^ (n - 1 - j) := by gcongr
      _ = s ^ (n - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ s ^ n := pow_le_pow_right₀ hs (Nat.sub_le n 1)
  refine (norm_sum_le_of_le _ hterm).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.le_self_pow two_ne_zero n

/-- `ρ ^ n - 1 ≤ n (ρ - 1) s ^ n` for `1 ≤ ρ ≤ s`. -/
theorem pow_sub_one_le {ρ s : ℝ} (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) (n : ℕ) :
    ρ ^ n - 1 ≤ n * (ρ - 1) * s ^ n := by
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have ht : 0 ≤ ρ - 1 := sub_nonneg.2 hρ
  -- Bernoulli's inequality at `1 = ρ + (1 - ρ)`
  have h := pow_add_mul_le_add_pow hρ0 (b := 1 - ρ) (by linarith) n
  rw [add_sub_cancel, one_pow] at h
  have hle : ρ ^ (n - 1) ≤ s ^ n :=
    (pow_le_pow_right₀ hρ (Nat.sub_le n 1)).trans (pow_le_pow_left₀ hρ0 hρs n)
  calc ρ ^ n - 1 ≤ n * (ρ - 1) * ρ ^ (n - 1) := by linarith
    _ ≤ n * (ρ - 1) * s ^ n := by gcongr

/-- `ρ ^ n - 1 ≤ K r ^ n (ρ - 1)` for `1 ≤ ρ ≤ s`, if `K r ^ n` dominates `n ^ 2 s ^ n`. -/
theorem pow_sub_one_le_of_sq_mul_pow_le {ρ s r K : ℝ}
    (hle : ∀ n : ℕ, (n : ℝ) ^ 2 * s ^ n ≤ K * r ^ n) (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) (n : ℕ) :
    ρ ^ n - 1 ≤ K * r ^ n * (ρ - 1) := by
  have ht : 0 ≤ ρ - 1 := sub_nonneg.2 hρ
  have hs : 0 ≤ s := by linarith
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  calc ρ ^ n - 1 ≤ n * (ρ - 1) * s ^ n := pow_sub_one_le hρ hρs n
    _ ≤ (n : ℝ) ^ 2 * (ρ - 1) * s ^ n := by gcongr
    _ = (n : ℝ) ^ 2 * s ^ n * (ρ - 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hle n) ht

/-- `‖ρ ^ n - 1‖ = ρ ^ n - 1` in `ℂ` for real `ρ ≥ 1`. -/
theorem norm_ofReal_pow_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) (n : ℕ) : ‖(ρ : ℂ) ^ n - 1‖ = ρ ^ n - 1 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.2 (one_le_pow₀ hρ))]

theorem norm_divProfile_sub_le {ρ s : ℝ} {z : ℂ} (hρ : 1 ≤ ρ) (hρs : ρ ≤ s) (hz : ‖z‖ ≤ s)
    (n : ℕ) : ‖divProfile ρ z n - divProfile 1 z n‖ ≤ (n : ℝ) ^ 2 * s ^ n * (ρ - 1) := by
  have hs : 1 ≤ s := hρ.trans hρs
  have ht : 0 ≤ ρ - 1 := sub_nonneg.2 hρ
  rw [divProfile, divProfile, ← sum_sub_distrib]
  have hterm : ∀ j ∈ range n, ‖z ^ j * (ρ : ℂ) ^ (n - 1 - j) - z ^ j * ((1 : ℝ) : ℂ) ^ (n - 1 - j)‖
      ≤ n * s ^ n * (ρ - 1) := fun j hj => by
    have hj := mem_range.1 hj
    rw [Complex.ofReal_one, one_pow, ← mul_sub, norm_mul, norm_pow, norm_ofReal_pow_sub_one hρ]
    calc ‖z‖ ^ j * (ρ ^ (n - 1 - j) - 1)
        ≤ s ^ j * ((n - 1 - j : ℕ) * (ρ - 1) * s ^ (n - 1 - j)) := by
          gcongr
          · exact sub_nonneg.2 (one_le_pow₀ hρ)
          · exact pow_sub_one_le hρ hρs _
      _ = (n - 1 - j : ℕ) * s ^ (j + (n - 1 - j)) * (ρ - 1) := by rw [pow_add]; ring
      _ ≤ n * s ^ n * (ρ - 1) := by
          gcongr <;> omega
  refine (norm_sum_le_of_le _ hterm).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-- The divided difference of the generating function of a kernel in the height variable. -/
theorem pair_pow_sub_pair_pow {g : ℕ × (ι → ℤ) → ℝ} {r s ρ : ℝ} (hs : 1 ≤ s) (hsr : s < r)
    (hg : Summable fun v => momentWeight r v * ‖g v‖) (hρ : 0 ≤ ρ) (hρs : ρ ≤ s) {z : ℂ}
    (hz : ‖z‖ ≤ s) (θ : ι → ℝ) :
    pair g (fun n => (ρ : ℂ) ^ n) θ - pair g (fun n => z ^ n) θ =
      (ρ - z) * pair g (divProfile ρ z) θ := by
  have hr : 0 ≤ r := by linarith
  have hsum : ∀ w : ℂ, ‖w‖ ≤ s → Summable fun v : ℕ × (ι → ℤ) =>
      (g v : ℂ) * (w ^ v.1 * Complex.exp (phase θ v.2 * Complex.I)) := fun w hw =>
    (summable_mul_of_le_momentWeight hg (norm_profile_le hr zero_le_one
      (norm_pow_le_one_mul_pow (hw.trans hsr.le)) θ)).of_norm
  rw [pair, pair, ← (hsum ρ (by rwa [Complex.norm_of_nonneg hρ])).tsum_sub (hsum z hz), pair,
    ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have h : divProfile ρ z v.1 * (z - ρ) = z ^ v.1 - (ρ : ℂ) ^ v.1 := geom_sum₂_mul z (ρ : ℂ) v.1
  linear_combination (g v : ℂ) * Complex.exp (phase θ v.2 * Complex.I) * h

end DividedDifference

end Percolation.Renewal
