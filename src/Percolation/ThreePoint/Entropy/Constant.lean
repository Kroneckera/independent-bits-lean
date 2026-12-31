/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.ClosureGap.EdgePair
public import Percolation.ThreePoint.Entropy.Basic
public import Percolation.ThreePoint.Entropy.Comb

/-!
# The entropy constant

Outline: `GUIDE.md` §7.6.

For a law `μ` on three terminals with the root `0` write `δ = μ (alone 0)`, `v = rootCov μ 0 1 2`
and `K = v / δ`. The entropy constant `entropySlope` is the supremum of `(K - 1) / log (1 / δ)` over
the laws of finite bond networks with `0 < δ < 1`.

* `rootCov_le_entropySlope`: `v ≤ δ (1 + Λ log (1 / δ))` on the closed law space.
* `quarter_le_entropySlope`, `entropySlope_le_four`: `1 / 4 ≤ Λ ≤ 4`. The lower bound comes from
  the combs of `ThreePoint/Entropy/Comb`, the upper bound from `rootCov_le_four_negMulLog`. Better
  bounds are in `ThreePoint/Layers/Slope` and `ThreePoint/Budget/EntropyTwo`: `1 ≤ Λ ≤ 2`.
* `tendsto_entropyEnvelope`: the largest root covariance at the defect `δ` is
  `(Λ + o(1)) δ log (1 / δ)` as `δ → 0`. For the lower bound, `n` copies of a law with a slope close
  to `Λ` are composed in series, and the terminal `1` is moved to the end of an edge whose
  probability adjusts the defect to `δ` without changing `K` (`lawThin`, `rootCov_lawThin_one`).
  All laws used are laws of finite networks, so no operation on the closed law space is needed.

The source is the entropy constant of three-terminal laws, §§1–2; the supremum replaces the limit of
a superadditive function.
-/

@[expose] public section

open BernoulliCube Filter Finset Real Set Topology
open scoped Percolation.Partitions

namespace Percolation

/-- The slopes `(v / δ - 1) / log (1 / δ)` of the laws of finite bond networks with `0 < δ < 1`. -/
def entropySlopes : Set ℝ :=
  {x | ∃ μ ∈ bondLaws (Fin 3), 0 < μ (alone 0) ∧ μ (alone 0) < 1 ∧
    x = (rootCov μ 0 1 2 / μ (alone 0) - 1) / log (1 / μ (alone 0))}

/-- **The entropy constant** `Λ`: the supremum of the slopes `(v / δ - 1) / log (1 / δ)` of the laws
of finite bond networks with `0 < δ < 1`. -/
noncomputable def entropySlope : ℝ :=
  sSup entropySlopes

/-- Unfolding of `entropySlope`. -/
theorem entropySlope_def : entropySlope = sSup entropySlopes :=
  rfl

/-! ### Thinning the terminal `1` -/

section Thin

variable (s : ℝ) (μ : Setoid (Fin 3) → ℝ)

/-- Moving the terminal `1` to the end of an edge of probability `s` multiplies the defect by
`s`. -/
theorem lawThin_one_alone_zero : lawThin 1 s μ (alone 0) = s * μ (alone 0) :=
  lawThin_fin_three_alone (i := 1) (j := 0) (by decide) s μ

end Thin

/-! ### The upper bound -/

/-- Every slope is less than `4`, by the entropy bound. -/
theorem lt_four_of_mem_entropySlopes {x : ℝ} (hx : x ∈ entropySlopes) : x < 4 := by
  obtain ⟨μ, hμ, h0, h1, rfl⟩ := hx
  have hbc := bondLaws_subset_bondClosure _ hμ
  have hv : rootCov μ 0 1 2 ≤ 4 * negMulLog (μ (alone 0)) :=
    rootCov_le_four_negMulLog hbc (by decide) (by decide) (by decide)
  have hL : 0 < Real.log (1 / μ (alone 0)) := Real.log_pos (one_lt_one_div h0 h1)
  have hn : negMulLog (μ (alone 0)) = μ (alone 0) * Real.log (1 / μ (alone 0)) := by
    rw [one_div, Real.log_inv, negMulLog]
    ring
  rw [hn] at hv
  have hdiv : rootCov μ 0 1 2 / μ (alone 0) ≤ 4 * Real.log (1 / μ (alone 0)) := by
    rw [div_le_iff₀ h0]
    linarith
  rw [div_lt_iff₀ hL]
  linarith

/-- The law of two edges with the probabilities `1 / 2` has a slope. -/
theorem entropySlopes_nonempty : entropySlopes.Nonempty := by
  have hmem : twoEdgeLaw (1 / 2) (1 / 2) ∈ bondLaws (Fin 3) :=
    twoEdgeLaw_mem_bondLaws ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨_, twoEdgeLaw (1 / 2) (1 / 2), hmem, ?_, ?_, rfl⟩
  · rw [twoEdgeLaw_alone_zero]
    norm_num
  · rw [twoEdgeLaw_alone_zero]
    norm_num

/-- The slopes are bounded above. -/
theorem bddAbove_entropySlopes : BddAbove entropySlopes :=
  ⟨4, fun _ hx => (lt_four_of_mem_entropySlopes hx).le⟩

/-- **`Λ ≤ 4`.** -/
theorem entropySlope_le_four : entropySlope ≤ 4 :=
  csSup_le entropySlopes_nonempty fun _ hx => (lt_four_of_mem_entropySlopes hx).le

/-- `v ≤ δ (1 + Λ log (1 / δ))` for the laws of finite bond networks. -/
theorem rootCov_le_entropySlope_of_mem_bondLaws {μ : Setoid (Fin 3) → ℝ}
    (hμ : μ ∈ bondLaws (Fin 3)) :
    rootCov μ 0 1 2 ≤ μ (alone 0) * (1 + entropySlope * log (1 / μ (alone 0))) := by
  have hbc := bondLaws_subset_bondClosure _ hμ
  have hv : rootCov μ 0 1 2 ≤ 4 * negMulLog (μ (alone 0)) :=
    rootCov_le_four_negMulLog hbc (by decide) (by decide) (by decide)
  have hδ0 : 0 ≤ μ (alone 0) := nonneg_of_mem_bondClosure hbc _
  have hδ1 : μ (alone 0) ≤ 1 := by
    have hle : μ (alone 0) ≤ ∑ σ, μ σ :=
      Finset.single_le_sum (fun σ _ => nonneg_of_mem_bondClosure hbc σ) (Finset.mem_univ _)
    rw [sum_eq_one_of_mem_bondClosure hbc] at hle
    exact hle
  rcases hδ0.eq_or_lt with h0 | hpos
  · rw [← h0] at hv ⊢
    rw [negMulLog_zero, mul_zero] at hv
    rw [zero_mul]
    linarith
  rcases hδ1.eq_or_lt with h1 | hlt
  · rw [h1] at hv ⊢
    rw [negMulLog_one, mul_zero] at hv
    rw [one_div, inv_one, Real.log_one, mul_zero, add_zero, one_mul]
    linarith
  have hL : 0 < Real.log (1 / μ (alone 0)) := Real.log_pos (one_lt_one_div hpos hlt)
  have hx : (rootCov μ 0 1 2 / μ (alone 0) - 1) / Real.log (1 / μ (alone 0)) ≤ entropySlope :=
    le_csSup bddAbove_entropySlopes ⟨μ, hμ, hpos, hlt, rfl⟩
  rw [div_le_iff₀ hL] at hx
  calc rootCov μ 0 1 2 = μ (alone 0) * (rootCov μ 0 1 2 / μ (alone 0)) := by
        field_simp
    _ ≤ μ (alone 0) * (1 + entropySlope * Real.log (1 / μ (alone 0))) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ0

/-- **The entropy constant bounds the root covariance** on the closed law space:
`v ≤ δ (1 + Λ log (1 / δ))`. For `δ = 0` both sides vanish. -/
theorem rootCov_le_entropySlope {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    rootCov μ 0 1 2 ≤ μ (alone 0) * (1 + entropySlope * log (1 / μ (alone 0))) := by
  have key : ∀ ν : Setoid (Fin 3) → ℝ, ν (alone 0) * (1 + entropySlope * log (1 / ν (alone 0))) =
      ν (alone 0) + entropySlope * negMulLog (ν (alone 0)) := fun ν => by
    rw [one_div, log_inv, negMulLog]
    ring
  rw [key]
  refine bondClosure_subset_of_forall_termLaw_mem
    (S := {ν | rootCov ν 0 1 2 ≤ ν (alone 0) + entropySlope * negMulLog (ν (alone 0))})
    (isClosed_le (continuous_rootCov 0 1 2) ((continuous_apply _).add
      (continuous_const.mul (continuous_negMulLog.comp (continuous_apply _)))))
    (fun n m G p hG hp => ?_) hμ
  rw [Set.mem_ofPred_eq, ← key]
  exact rootCov_le_entropySlope_of_mem_bondLaws ⟨n, m, G, p, hG, hp, rfl⟩

/-! ### The lower bound -/

/-- **`Λ ≥ 1 / 4`**, from the combs with rails of probability `1 - τ` and teeth of probability `τ`:
their slopes tend to `combLimit (1 - τ) τ` as the number of rails tends to infinity, and this limit
tends to `1 / 4` as `τ → 0`. -/
theorem quarter_le_entropySlope : 1 / 4 ≤ entropySlope := by
  refine le_of_tendsto tendsto_combLimit ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  have hβ : 1 - τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hτ.2, sub_lt_self 1 hτ.1⟩
  set δ : ℕ → ℝ := fun m => combLaw (1 - τ) τ m (alone 0) with hδ
  have hθ0 : 0 < (1 - τ) * (1 - τ) := mul_pos hβ.1 hβ.1
  have hθ1 : (1 - τ) * (1 - τ) < 1 := (mul_lt_of_lt_one_right hβ.1 hβ.2).trans hβ.2
  -- the defect is positive and tends to `0`
  have hδ0 : ∀ m, 0 < δ m := fun m => by
    simp only [hδ, combLaw_alone_zero]
    exact mul_pos hβ.1 (pow_pos hθ0 _)
  have hlim : Tendsto (fun m => log (1 / δ m)) atTop atTop := by
    have h : Tendsto δ atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hδ0⟩
      simp only [hδ, combLaw_alone_zero]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).comp
        (tendsto_add_atTop_nat 1)).const_mul (1 - τ)
    simpa only [one_div] using! tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)
  -- `v / (δ log (1 / δ)) ≤ 1 / log (1 / δ) + Λ`
  have hup : Tendsto (fun m => (log (1 / δ m))⁻¹ + entropySlope) atTop (𝓝 (0 + entropySlope)) :=
    hlim.inv_tendsto_atTop.add_const _
  rw [zero_add] at hup
  refine le_of_tendsto_of_tendsto (tendsto_rootCov_combLaw_div hβ hτ) hup ?_
  filter_upwards [hlim.eventually_gt_atTop 0] with m hm
  have h := rootCov_le_entropySlope_of_mem_bondLaws
    (combLaw_mem_bondLaws (Set.Ioo_subset_Icc_self hβ) (Set.Ioo_subset_Icc_self hτ) m)
  rw [div_le_iff₀ (mul_pos (hδ0 m) hm)]
  refine h.trans_eq (?_ : δ m * (1 + entropySlope * log (1 / δ m)) = _)
  field_simp

/-- **Composition in series and thinning.** Let `μ₀` be the law of a bond network with
`0 < δ₀ < 1`, let `n ≥ 1`, and let `δ₀ ^ (n + 1) < δ ≤ δ₀ ^ n`. Then a law of a bond network has the
defect `δ` and `v ≥ δ (n (K₀ - 1) + 1)`, where `K₀ = v₀ / δ₀`. -/
theorem exists_rootCov_ge_of_mem_bondLaws {μ₀ : Setoid (Fin 3) → ℝ} (hμ₀ : μ₀ ∈ bondLaws (Fin 3))
    (hδ₀ : 0 < μ₀ (alone 0)) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : μ₀ (alone 0) ^ (n + 1) < δ)
    (hδ' : δ ≤ μ₀ (alone 0) ^ n) :
    ∃ μ ∈ bondLaws (Fin 3), μ (alone 0) = δ ∧
      δ * (n * (rootCov μ₀ 0 1 2 / μ₀ (alone 0) - 1) + 1) ≤ rootCov μ 0 1 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hne : μ₀ (alone 0) ≠ 0 := hδ₀.ne'
  have hpos : 0 < μ₀ (alone 0) ^ (m + 1) := pow_pos hδ₀ _
  have hδpos : 0 < δ := lt_trans (pow_pos hδ₀ _) hδ
  have hs0 : 0 ≤ δ / μ₀ (alone 0) ^ (m + 1) := div_nonneg hδpos.le hpos.le
  have hs1 : δ / μ₀ (alone 0) ^ (m + 1) ≤ 1 := (div_le_one hpos).2 hδ'
  refine ⟨lawThin 1 (δ / μ₀ (alone 0) ^ (m + 1)) (seriesPow μ₀ m),
    lawThin_mem_bondLaws 1 ⟨hs0, hs1⟩ (seriesPow_mem_bondLaws hμ₀ m), ?_, ?_⟩
  · rw [lawThin_one_alone_zero, seriesPow_alone_zero, div_mul_cancel₀ δ hpos.ne']
  · rw [rootCov_lawThin_one]
    have hv := rootCov_seriesPow_ge hμ₀ m
    have key : δ * (((m + 1 : ℕ) : ℝ) * (rootCov μ₀ 0 1 2 / μ₀ (alone 0) - 1) + 1) =
        δ / μ₀ (alone 0) ^ (m + 1) * (((m : ℝ) + 1) * rootCov μ₀ 0 1 2 * μ₀ (alone 0) ^ m -
          (m : ℝ) * μ₀ (alone 0) ^ (m + 1)) := by
      field_simp
      push_cast
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hv hs0

/-- Positive slopes: for `0 < a < Λ`, every small `δ > 0` is the defect of a law of a bond network
with `v ≥ a δ log (1 / δ)`. -/
private theorem eventually_exists_rootCov_ge_of_pos {a : ℝ} (ha0 : 0 < a) (ha : a < entropySlope) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ μ ∈ bondLaws (Fin 3), μ (alone 0) = δ ∧
      a * (δ * log (1 / δ)) ≤ rootCov μ 0 1 2 := by
  rw [entropySlope_def] at ha
  obtain ⟨x, ⟨μ₀, hμ₀, hδ₀pos, hδ₀lt, hx⟩, hax⟩ :=
    exists_lt_of_lt_csSup entropySlopes_nonempty ha
  have hxa : 0 < x - a := sub_pos.2 hax
  have hL₀ : 0 < log (1 / μ₀ (alone 0)) := log_pos (one_lt_one_div hδ₀pos hδ₀lt)
  have hK : rootCov μ₀ 0 1 2 / μ₀ (alone 0) - 1 = x * log (1 / μ₀ (alone 0)) := by
    rw [hx, div_mul_cancel₀ _ hL₀.ne']
  obtain ⟨N, hN⟩ := exists_nat_gt (a / (x - a))
  have hNa : a < N * (x - a) := (div_lt_iff₀ hxa).1 hN
  have hN0 : 0 < N := Nat.cast_pos.1 (lt_of_le_of_lt (div_nonneg ha0.le hxa.le) hN)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hδ₀pos N)] with δ hδ
  obtain ⟨hδpos, hδN⟩ := hδ
  have hlogδ : log (1 / δ) = -log δ := by rw [one_div, log_inv]
  have hlogδ₀ : log (1 / μ₀ (alone 0)) = -log (μ₀ (alone 0)) := by rw [one_div, log_inv]
  have hlogN : log δ < N * log (μ₀ (alone 0)) := by
    rw [← log_pow]
    exact log_lt_log hδpos hδN
  have hℓN : N * log (1 / μ₀ (alone 0)) < log (1 / δ) := by
    rw [hlogδ, hlogδ₀]
    linarith
  have hq : (N : ℝ) < log (1 / δ) / log (1 / μ₀ (alone 0)) := (lt_div_iff₀ hL₀).2 hℓN
  have hfl := Nat.floor_le (le_trans (Nat.cast_nonneg N) hq.le)
  have hfl2 := Nat.lt_floor_add_one (log (1 / δ) / log (1 / μ₀ (alone 0)))
  have hNn := Nat.le_floor hq.le
  generalize ⌊log (1 / δ) / log (1 / μ₀ (alone 0))⌋₊ = n at hfl hfl2 hNn
  have hnL₁ : (n : ℝ) * log (1 / μ₀ (alone 0)) ≤ log (1 / δ) := (le_div_iff₀ hL₀).1 hfl
  have hnL₂ : log (1 / δ) < ((n : ℝ) + 1) * log (1 / μ₀ (alone 0)) := (div_lt_iff₀ hL₀).1 hfl2
  have hup : δ ≤ μ₀ (alone 0) ^ n := by
    rw [← log_le_log_iff hδpos (pow_pos hδ₀pos n), log_pow]
    rw [hlogδ, hlogδ₀] at hnL₁
    linarith
  have hlow : μ₀ (alone 0) ^ (n + 1) < δ := by
    rw [← log_lt_log_iff (pow_pos hδ₀pos _) hδpos, log_pow]
    rw [hlogδ, hlogδ₀] at hnL₂
    push_cast
    linarith
  have hn1 : 1 ≤ n := by
    have hNn' : N ≤ n := hNn
    omega
  obtain ⟨μ, hμ, hμδ, hv⟩ := exists_rootCov_ge_of_mem_bondLaws hμ₀ hδ₀pos hn1 hlow hup
  refine ⟨μ, hμ, hμδ, ?_⟩
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have h1 : (N : ℝ) * (x - a) ≤ n * (x - a) := mul_le_mul_of_nonneg_right hNn' hxa.le
  have h2 : a * ((n : ℝ) + 1) ≤ n * x := by linarith
  have h3 : a * (((n : ℝ) + 1) * log (1 / μ₀ (alone 0))) ≤
      (n : ℝ) * x * log (1 / μ₀ (alone 0)) := by
    calc a * (((n : ℝ) + 1) * log (1 / μ₀ (alone 0)))
        = (a * ((n : ℝ) + 1)) * log (1 / μ₀ (alone 0)) := by ring
      _ ≤ ((n : ℝ) * x) * log (1 / μ₀ (alone 0)) := mul_le_mul_of_nonneg_right h2 hL₀.le
      _ = (n : ℝ) * x * log (1 / μ₀ (alone 0)) := rfl
  calc a * (δ * log (1 / δ)) = δ * (a * log (1 / δ)) := by ring
    _ ≤ δ * (a * (((n : ℝ) + 1) * log (1 / μ₀ (alone 0)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnL₂.le ha0.le) hδpos.le
    _ ≤ δ * ((n : ℝ) * x * log (1 / μ₀ (alone 0))) :=
        mul_le_mul_of_nonneg_left h3 hδpos.le
    _ ≤ δ * (n * (rootCov μ₀ 0 1 2 / μ₀ (alone 0) - 1) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hδpos.le
        rw [hK, mul_assoc]
        linarith
    _ ≤ rootCov μ 0 1 2 := hv

/-- **Laws with a slope close to `Λ` at every small defect.** For `a < Λ`, every small `δ > 0` is
the defect of a law of a bond network with `v ≥ a δ log (1 / δ)`. -/
theorem eventually_exists_rootCov_ge {a : ℝ} (ha : a < entropySlope) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ μ ∈ bondLaws (Fin 3), μ (alone 0) = δ ∧
      a * (δ * log (1 / δ)) ≤ rootCov μ 0 1 2 := by
  have h8 : (1 / 8 : ℝ) < entropySlope := lt_of_lt_of_le (by norm_num) quarter_le_entropySlope
  have hpos : (0 : ℝ) < max a (1 / 8) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  filter_upwards [eventually_exists_rootCov_ge_of_pos hpos (max_lt ha h8),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ hI
  obtain ⟨μ, hμ, hμδ, hv⟩ := hδ
  refine ⟨μ, hμ, hμδ, le_trans ?_ hv⟩
  have hℓ : 0 ≤ log (1 / δ) := log_nonneg (one_le_one_div hI.1 hI.2.le)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hI.1.le hℓ)

/-! ### The envelope -/

/-- The envelope is at most `δ (1 + Λ log (1 / δ))`. -/
theorem entropyEnvelope_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    entropyEnvelope δ ≤ δ * (1 + entropySlope * log (1 / δ)) := by
  have hbound : 0 ≤ δ * (1 + entropySlope * Real.log (1 / δ)) := by
    rcases hδ0.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hpos hδ1)
      have hΛ : 0 ≤ entropySlope :=
        le_trans (by norm_num : (0 : ℝ) ≤ 1 / 4) quarter_le_entropySlope
      have := mul_nonneg hΛ hL
      exact mul_nonneg hδ0 (by linarith)
  rw [entropyEnvelope_def]
  refine Real.sSup_le ?_ hbound
  rintro _ ⟨μ, ⟨hμ, hδμ⟩, rfl⟩
  have h := rootCov_le_entropySlope hμ
  rw [hδμ] at h
  exact h

/-- The envelope is at least the root covariance of every law in the closed law space with the
defect `δ`. -/
theorem rootCov_le_entropyEnvelope {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) :
    rootCov μ 0 1 2 ≤ entropyEnvelope (μ (alone 0)) := by
  rw [entropyEnvelope_def]
  refine le_csSup ⟨4 * negMulLog (μ (alone 0)), ?_⟩ ⟨μ, ⟨hμ, rfl⟩, rfl⟩
  rintro _ ⟨ν, ⟨hν, hδν⟩, rfl⟩
  have h := rootCov_le_four_negMulLog hν (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (by decide)
  rw [hδν] at h
  exact h

/-- **The entropy envelope** is `(Λ + o(1)) δ log (1 / δ)` as `δ → 0`. -/
theorem tendsto_entropyEnvelope :
    Tendsto (fun δ => entropyEnvelope δ / (δ * log (1 / δ))) (𝓝[>] 0) (𝓝 entropySlope) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hmid : a < (a + entropySlope) / 2 := by linarith
    have hmid' : (a + entropySlope) / 2 < entropySlope := by linarith
    filter_upwards [eventually_exists_rootCov_ge hmid',
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ hI
    obtain ⟨μ, hμ, hμδ, hv⟩ := hδ
    have hD : 0 < δ * log (1 / δ) := mul_pos hI.1 (log_pos (one_lt_one_div hI.1 hI.2))
    have hE : rootCov μ 0 1 2 ≤ entropyEnvelope δ := by
      have := rootCov_le_entropyEnvelope (subset_closure hμ)
      rwa [hμδ] at this
    rw [lt_div_iff₀ hD]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hmid hD) (hv.trans hE)
  · have hbΛ : 0 < b - entropySlope := sub_pos.2 hb
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1),
      Ioo_mem_nhdsGT (Real.exp_pos (-(1 / (b - entropySlope))))] with δ hA hB
    have hδpos : 0 < δ := hB.1
    have hlogδ : log (1 / δ) = -log δ := by rw [one_div, log_inv]
    have hlt : log δ < -(1 / (b - entropySlope)) := (log_lt_iff_lt_exp hδpos).2 hB.2
    have hc : 1 / (b - entropySlope) < log (1 / δ) := by
      rw [hlogδ]
      linarith
    have hL : 0 < log (1 / δ) := lt_trans (one_div_pos.2 hbΛ) hc
    have hbL : 1 < (b - entropySlope) * log (1 / δ) := by
      have := (div_lt_iff₀ hbΛ).1 hc
      linarith
    have hD : 0 < δ * log (1 / δ) := mul_pos hδpos hL
    have hE := entropyEnvelope_le hδpos.le hA.2.le
    rw [div_lt_iff₀ hD]
    calc entropyEnvelope δ ≤ δ * (1 + entropySlope * log (1 / δ)) := hE
      _ < δ * (b * log (1 / δ)) := mul_lt_mul_of_pos_left (by linarith) hδpos
      _ = b * (δ * log (1 / δ)) := by ring

end Percolation
