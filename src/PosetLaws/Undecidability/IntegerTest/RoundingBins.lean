/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.IntegerTest.RoundingTie
public import PosetLaws.Undecidability.IntegerTest.RoundingRanks

/-!
# The bin comparisons

Outline: GUIDE.md §6.7.

Statements in words, for a setup with small `t`, distinct types `i, j, k`, the ranks
`u = Uₖᵢ<`, `v = Uₖⱼ<` and one soft bin `ψ` of width `w = s/3` with ramps of width
`δ ≥ t^(1/8)/2`:
* the joint bin chance factors: `|E_H[ψ(u) ψ(v)] - E_H ψ(u) · E_H ψ(v)| = O(t^(1/4))`, by the
  conditional factorization (9) (`ψ` is `2/δ`-Lipschitz);
* the tie and the bin: `|E_H[1_{i=j} ψ(v)] - s E_H ψ(v)| = O(t^(1/16)/s)`, by the test
  estimate (8) against the two ramps of `ψ(v)`, which omit `i`, and the pair-tie bound;
* the mismatch: `E_H[1_{i=j} ψ(v)]` and `E_H[ψ(u) ψ(v)]` differ by `O(t^(1/8)/s³)` plus the
  fuzziness at `v`: a split tie costs `2/δ · E_H[1_{i=j} |u - v|]` plus the fuzziness, an
  untied pair sharing the bin costs the pair-tie bounds of `Uₖᵢ⁼`, `Uₖⱼ⁼` (Markov), the rank
  order bounds and the non-singleton reports;
* a shift on the grid of `N` shifts has total fuzziness at `u` and `v` at most `2/N`.
-/

@[expose] public section

namespace PosetLaws.Undecidability.IntegerTest.Round

open Finset BernoulliCube PosetLaws.Tools PosetLaws.Tools.SoftBins Filter

/-- The joint bin chance factors, by (9). -/
theorem abs_EH_bump_mul_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j → i ≠ k →
    j ≠ k → ∀ (w δ θ : ℝ) (m : ℕ), σ.t ^ ((1 : ℝ) / 8) / 2 ≤ δ → δ ≤ 1 →
      |σ.EH (fun x => bump w δ θ m (σ.U k i 0 x) * bump w δ θ m (σ.U k j 0 x)) -
          σ.EH (fun x => bump w δ θ m (σ.U k i 0 x)) *
            σ.EH (fun x => bump w δ θ m (σ.U k j 0 x))| ≤ 2 ^ 36 * σ.t ^ ((1 : ℝ) / 4) := by
  filter_upwards [abs_EH_mul_sub_le] with σ h i j k hij hik hjk w δ θ m hδ hδ1
  have ht := σ.t_pos
  have hτ : 0 < σ.t ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos ht _
  have hδ0 : 0 < δ := by linarith
  have hL : ∀ z ∈ Set.Icc (0 : ℝ) 3, ∀ z' ∈ Set.Icc (0 : ℝ) 3,
      |bump w δ θ m z - bump w δ θ m z'| ≤ 2 / δ * |z - z'| := fun z _ z' _ =>
    (abs_bump_sub_le hδ0 w θ m z z').trans_eq (by ring)
  have hh := h k i j hik.symm hjk.symm hij {0} {0} (bump w δ θ m) (bump w δ θ m) (2 / δ)
    ((le_div_iff₀ hδ0).2 (by linarith)) (fun z _ => abs_bump_le w δ θ m z)
    (fun z _ => abs_bump_le w δ θ m z) hL hL
  simp only [sum_singleton] at hh
  refine hh.trans ?_
  -- `(2/δ)² √t ≤ 16 t^(1/4)`, as `√t = (t^(1/8))² t^(1/4)` and `t^(1/8) ≤ 2δ`
  have e : σ.t ^ ((1 : ℝ) / 2) = (σ.t ^ ((1 : ℝ) / 8)) ^ 2 * σ.t ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul σ.t_pos.le, ← Real.rpow_add σ.t_pos]
    norm_num
  have key : (2 / δ) ^ 2 * σ.t ^ ((1 : ℝ) / 2) ≤ 16 * σ.t ^ ((1 : ℝ) / 4) := by
    rw [e, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le
      (show σ.t ^ ((1 : ℝ) / 8) ≤ 2 * δ by linarith) 2) (Real.rpow_nonneg σ.t_pos.le ((1 : ℝ) / 4))]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left key (by norm_num)).trans_eq (by ring)

/-- The tie and the bin, by (8) against the two ramps of the bin and the pair-tie bound. -/
theorem abs_EH_tie_mul_bump_sub_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3, i ≠ j →
    i ≠ k → j ≠ k → ∀ (w δ θ : ℝ) (m : ℕ), σ.t ^ ((1 : ℝ) / 8) / 2 ≤ δ →
      |σ.EH (fun x => σ.B i j 1 x * bump w δ θ m (σ.U k j 0 x)) -
          σ.s * σ.EH (fun x => bump w δ θ m (σ.U k j 0 x))| ≤
        2 ^ 41 * σ.t ^ ((1 : ℝ) / 16) / σ.s := by
  filter_upwards [abs_EH_B_sub_U_mul_test_le, EH_abs_U_tie_sub_le, isTest_ramp_U,
    eventually_E_H_pos, eventually_t_le_one] with σ h h₆ hR hH ht1 i j k hij hik hjk w δ θ m hδ
  have hs := σ.s_pos
  have A1 := abs_le.1 (h i j 1 hij _ (hR i j k hij hik hjk 0 δ (wall w θ m) hδ))
  have A2 := abs_le.1 (h i j 1 hij _ (hR i j k hij hik hjk 0 δ (wall w θ (m + 1)) hδ))
  have A3 := abs_le.1 (((σ.abs_EH_le _).trans (σ.EH_mono fun x => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_bump_le w δ θ m (σ.U k j 0 x)))).trans
    ((h₆ i j hij).trans_eq (mul_div_assoc _ _ _)))
  -- `B ψ(v) - s ψ(v) = (B - U) ρ_m(v) - (B - U) ρ_{m+1}(v) + (U - s) ψ(v)`
  have key : σ.EH (fun x => σ.B i j 1 x * bump w δ θ m (σ.U k j 0 x)) -
      σ.s * σ.EH (fun x => bump w δ θ m (σ.U k j 0 x)) =
      σ.EH (fun x => (σ.B i j 1 x - σ.U i j 1 x) * ramp δ (wall w θ m) (σ.U k j 0 x)) -
        σ.EH (fun x => (σ.B i j 1 x - σ.U i j 1 x) * ramp δ (wall w θ (m + 1)) (σ.U k j 0 x)) +
        σ.EH (fun x => (σ.U i j 1 x - σ.s) * bump w δ θ m (σ.U k j 0 x)) := by
    rw [← σ.EH_const_mul, ← σ.EH_sub, ← σ.EH_sub, ← σ.EH_add]
    exact σ.EH_congr fun x => by unfold bump; ring
  -- `√t ≤ t^(1/16)/s`
  have ht2 : σ.t ^ ((1 : ℝ) / 2) ≤ σ.t ^ ((1 : ℝ) / 16) / σ.s :=
    (Real.rpow_le_rpow_of_exponent_ge σ.t_pos ht1 (by norm_num)).trans
      (le_div_self (Real.rpow_nonneg σ.t_pos.le _) hs (by linarith [σ.s_lt]))
  have ht3 : 0 ≤ σ.t ^ ((1 : ℝ) / 16) / σ.s := div_nonneg (Real.rpow_nonneg σ.t_pos.le _) hs.le
  rw [key, mul_div_assoc]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The pointwise mismatch between the tie `T` times the bin of `v` and the joint bin of `u, v`:
a split tie costs the Lipschitz distance and the fuzziness at `v`; an untied pair (strict flags
`L`, `L'`, non-singleton report `ns`) sharing the bin costs `bump_mul_bump_le` both ways. -/
theorem abs_tie_mul_bump_sub_le {s w δ θ : ℝ} (hs : 0 < s) (hw : 3 * w = s) (hδ : 0 < δ)
    (hδw : δ ≤ w) {M m : ℕ} (hm : m < M) {T L L' ns u v e e' : ℝ} (hT : 0 ≤ T ∧ T ≤ 1)
    (hL : 0 ≤ L ∧ L ≤ 1) (hL' : 0 ≤ L' ∧ L' ≤ 1) (hns : 0 ≤ ns) (hTL : 1 - T ≤ L + L' + ns) :
    |T * bump w δ θ m v - bump w δ θ m u * bump w δ θ m v| ≤
      2 / δ * (T * |u - v|) + fuzz w δ θ M v +
        (36 / s ^ 2 * (e - s) ^ 2 + 6 / s * (L * max 0 (u + e - v))) +
        (36 / s ^ 2 * (e' - s) ^ 2 + 6 / s * (L' * max 0 (v + e' - u))) + ns := by
  have hw0 : 0 ≤ w := hδ.le.trans hδw
  have hu0 := bump_nonneg hδ hw0 θ m u
  have hv0 := bump_nonneg hδ hw0 θ m v
  have hu1 := bump_le_one w δ θ m u
  have hp0 := mul_nonneg hu0 hv0
  have hp1 := (mul_le_of_le_one_left hv0 hu1).trans (bump_le_one w δ θ m v)
  have hA : 0 ≤ 36 / s ^ 2 * (e - s) ^ 2 := by positivity
  have hA' : 0 ≤ 36 / s ^ 2 * (e' - s) ^ 2 := by positivity
  have hB : 0 ≤ 6 / s * (L * max 0 (u + e - v)) :=
    mul_nonneg (by positivity) (mul_nonneg hL.1 (le_max_left _ _))
  have hB' : 0 ≤ 6 / s * (L' * max 0 (v + e' - u)) :=
    mul_nonneg (by positivity) (mul_nonneg hL'.1 (le_max_left _ _))
  have hC : 0 ≤ 2 / δ * (T * |u - v|) := mul_nonneg (by positivity) (mul_nonneg hT.1 (abs_nonneg _))
  have hf := fuzz_nonneg w δ θ M v
  have b1 := mul_le_mul_of_nonneg_left ((bump_mul_bump_le (θ := θ) hs hw hδ hδw m u v e).trans_eq
    (by ring : _ = 36 / s ^ 2 * (e - s) ^ 2 + 6 / s * max 0 (u + e - v))) hL.1
  have b2 := mul_le_mul_of_nonneg_left ((bump_mul_bump_le (θ := θ) hs hw hδ hδw m v u e').trans_eq
    (by ring : _ = 36 / s ^ 2 * (e' - s) ^ 2 + 6 / s * max 0 (v + e' - u))) hL'.1
  have c1 := mul_le_mul_of_nonneg_left ((bump_mul_one_sub_bump_le hδ hδw θ hm u v).trans_eq
    (by ring : _ = 2 / δ * |u - v| + fuzz w δ θ M v)) hT.1
  refine abs_le.2 ⟨?_, ?_⟩
  · -- an untied pair in one bin: `ψu ψv - T ψv ≤ (1 - T) ψu ψv ≤ (L + L' + ns) ψu ψv`
    linarith [mul_nonneg hT.1 (mul_nonneg hv0 (sub_nonneg.2 hu1)),
      mul_le_mul_of_nonneg_right hTL hp0, mul_le_of_le_one_left hA hL.2,
      mul_le_of_le_one_left hA' hL'.2, mul_le_of_le_one_right hns hp1]
  · -- a split tie: `T ψv - ψu ψv ≤ T ψv (1 - ψu)`
    linarith [mul_nonneg (sub_nonneg.2 hT.2) hp0, mul_le_of_le_one_left hf hT.2]

/-- The mismatch between the tie and the joint bin chance. -/
theorem abs_EH_tie_mul_bump_sub_EH_bump_mul_le : ∀ᶠ σ in smallT, ∀ i j k : Fin 3,
    i ≠ j → i ≠ k → j ≠ k → ∀ (w δ θ : ℝ) (M m : ℕ), σ.t ^ ((1 : ℝ) / 8) / 2 ≤ δ → δ ≤ w →
      3 * w = σ.s → m < M →
      |σ.EH (fun x => σ.B i j 1 x * bump w δ θ m (σ.U k j 0 x)) -
          σ.EH (fun x => bump w δ θ m (σ.U k i 0 x) * bump w δ θ m (σ.U k j 0 x))| ≤
        2 ^ 46 * σ.t ^ ((1 : ℝ) / 8) / σ.s ^ 3 +
          σ.EH (fun x => fuzz w δ θ M (σ.U k j 0 x)) := by
  filter_upwards [EH_flag_tie_mul_abs_le, EH_U_tie_sub_sq_le, EH_flag_lt_mul_pos_le,
    EH_notSingle_le, eventually_E_H_pos, eventually_t_le_one]
    with σ hQ h₁₁ hR hP hH ht1 i j k hij hik hjk w δ θ M m hδ hδw hw hm
  have hs := σ.s_pos
  have hs1 : σ.s ≤ 1 := by linarith [σ.s_lt]
  have ht := σ.t_pos
  set τ := σ.t ^ ((1 : ℝ) / 8) with hτ_def
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have hδ0 : 0 < δ := by linarith
  have hq4 : σ.t ^ ((1 : ℝ) / 4) = τ ^ 2 := by
    rw [hτ_def, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have hτs : τ ≤ τ / σ.s ^ 3 := le_div_self hτ0.le (by positivity) (pow_le_one₀ hs.le hs1)
  have hs3 : σ.s ^ 3 ≤ σ.s := pow_le_of_le_one hs.le hs1 (by norm_num)
  -- the pointwise bound, under `E_H`
  rw [← σ.EH_sub]
  refine ((σ.abs_EH_le _).trans (σ.EH_mono fun x =>
    abs_tie_mul_bump_sub_le (θ := θ) (u := σ.U k i 0 x) (v := σ.U k j 0 x) (e := σ.U k i 1 x)
      (e' := σ.U k j 1 x) hs hw hδ0 hδw hm (σ.B_mem_Icc i j 1 x) (σ.B_mem_Icc i j 0 x)
      (σ.B_mem_Icc j i 0 x) (notSingle_mem_Icc (σ.f x)).1 (one_sub_flag_tie_le hij (σ.f x)))).trans
    ?_
  simp only [Setup.EH_add, Setup.EH_const_mul]
  -- each term is `O(t^(1/8)/s³)`
  have nQ : 2 / δ * σ.EH (fun x => σ.B i j 1 x * |σ.U k i 0 x - σ.U k j 0 x|) ≤
      4 * 32257 * (τ / σ.s ^ 3) :=
    calc 2 / δ * σ.EH (fun x => σ.B i j 1 x * |σ.U k i 0 x - σ.U k j 0 x|)
        ≤ 2 / δ * (32257 * τ ^ 2) := mul_le_mul_of_nonneg_left ((hQ i j k hij hik hjk).trans_eq
          (by rw [hq4])) (by positivity)
      _ = 2 * 32257 * τ * (τ / δ) := by ring
      _ ≤ 2 * 32257 * τ * 2 :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ0).2 (by linarith)) (by positivity)
      _ = 4 * 32257 * τ := by ring
      _ ≤ 4 * 32257 * (τ / σ.s ^ 3) := mul_le_mul_of_nonneg_left hτs (by positivity)
  have n₁₁ : ∀ a b : Fin 3, a ≠ b → 36 / σ.s ^ 2 * σ.EH (fun x => (σ.U a b 1 x - σ.s) ^ 2) ≤
      36 * 2 ^ 39 * (τ / σ.s ^ 3) := fun a b hab =>
    calc 36 / σ.s ^ 2 * σ.EH (fun x => (σ.U a b 1 x - σ.s) ^ 2)
        ≤ 36 / σ.s ^ 2 * (2 ^ 39 * τ / σ.s) :=
          mul_le_mul_of_nonneg_left (h₁₁ a b hab) (by positivity)
      _ = 36 * 2 ^ 39 * (τ / σ.s ^ 3) := by ring
  have nR : ∀ a b : Fin 3, a ≠ b → a ≠ k → b ≠ k →
      6 / σ.s * σ.EH (fun x => σ.B a b 0 x * max 0 (σ.U k a 0 x + σ.U k a 1 x - σ.U k b 0 x)) ≤
        6 * 76273 * (τ / σ.s ^ 3) := fun a b hab hak hbk =>
    calc 6 / σ.s * σ.EH (fun x => σ.B a b 0 x * max 0 (σ.U k a 0 x + σ.U k a 1 x - σ.U k b 0 x))
        ≤ 6 / σ.s * (76273 * τ) := mul_le_mul_of_nonneg_left ((hR a b k hab hak hbk).trans
          (by rw [hq4]; exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hτ0.le hτ1
            (by norm_num)) (by norm_num))) (by positivity)
      _ = 6 * 76273 * (τ / σ.s) := by ring
      _ ≤ 6 * 76273 * (τ / σ.s ^ 3) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hτ0.le (by positivity) hs3) (by positivity)
  have nP : σ.EH (fun x => notSingle (σ.f x)) ≤ 2112 * (τ / σ.s ^ 3) :=
    hP.trans (mul_le_mul_of_nonneg_left ((Real.self_le_rpow_of_le_one ht.le ht1
      (by norm_num)).trans hτs) (by norm_num))
  have hE0 : 0 ≤ τ / σ.s ^ 3 := by positivity
  rw [mul_div_assoc]
  linarith [n₁₁ k i hik.symm, n₁₁ k j hjk.symm, nR i j hij hik hjk, nR j i hij.symm hjk hik]

/-- A shift on the grid with small fuzziness. -/
theorem exists_shift (σ : Setup) (hH : 0 < bernExp σ.p σ.H) (u v : (Fin σ.n → Bool) → ℝ)
    {w δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) (hwN : w = N * δ) (M : ℕ) :
    ∃ q < N, σ.EH (fun x => fuzz w δ (q * δ) M (u x)) +
      σ.EH (fun x => fuzz w δ (q * δ) M (v x)) ≤ 2 / N := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle : ∑ q ∈ range N, (σ.EH (fun x => fuzz w δ (q * δ) M (u x)) +
      σ.EH (fun x => fuzz w δ (q * δ) M (v x))) ≤ ∑ _q ∈ range N, (2 / (N : ℝ)) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN0]
    calc _ = σ.EH (fun x => ∑ q ∈ range N,
            (fuzz w δ (q * δ) M (u x) + fuzz w δ (q * δ) M (v x))) := by
          simp only [σ.EH_finset_sum, σ.EH_add]
      _ ≤ σ.EH (fun _ => 2) := σ.EH_mono fun x => by
          rw [sum_add_distrib]
          linarith [sum_fuzz_le hδ hwN M (u x), sum_fuzz_le hδ hwN M (v x)]
      _ = 2 := σ.EH_const hH 2
  obtain ⟨q, hq, hqle⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr (by omega)⟩ hle
  exact ⟨q, mem_range.mp hq, hqle⟩

end PosetLaws.Undecidability.IntegerTest.Round
