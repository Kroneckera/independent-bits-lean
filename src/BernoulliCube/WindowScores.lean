/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LevelScores
public import BernoulliCube.LowerBias
public import BernoulliCube.Variance

/-!
# Influences at lower levels against the variance at the top level

By Cauchy–Schwarz, the pairing of a function `F` of the top level of a coupling with the score sums
of several windows is at most `sd F` times the norm of the score sums. See `GUIDE.md`, section 20.

* `sum_mul_sum_bernExp_coordDeriv_le`: for a coupling of the levels `ℓ 0 = 0 ≤ … ≤ ℓ L < 1` and
  windows `a ∈ A`, with markers `g a i` that do not read `i`, a bound for
  `∑_a (1 - ℓ L) / (1 - ℓ (a + 1)) ∑ᵢ E[g_{a,i} Dᵢ F]`.
* `mul_sum_bernExp_mul_coordDeriv_le_sqrt`: the form for disjoint windows `[u k, v k]` below a level
  `q`, nonnegative markers and an increasing `F` with values in `[0, 1]`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The pairing with the scores of several windows, bounded.** In the coupling of the levels
`ℓ 0 = 0 ≤ … ≤ ℓ L < 1`, let `A` be a set of windows `a < L` with `ℓ a < ℓ (a + 1)` and `g a i`
markers that do not read `i`. For a function `F` of the top level `ℓ L`,
`∑_a (1 - ℓ L) / (1 - ℓ (a + 1)) ∑ᵢ E[g_{a,i} (level a) Dᵢ F (level L)]` is at most
`√(Var_{ℓ L} F) √(∑_a (1 / (ℓ (a + 1) - ℓ a) + 1 / (1 - ℓ (a + 1))) ∑ᵢ E_{ℓ a} g_{a,i} ^ 2)`. -/
theorem sum_mul_sum_bernExp_coordDeriv_le {ℓ : ℕ → ℝ} {L : ℕ} (h0 : ℓ 0 = 0)
    (hmono : Monotone ℓ) (h1 : ∀ k, ℓ k < 1) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < L ∧ ℓ a < ℓ (a + 1)) (g : ℕ → ι → (ι → Bool) → ℝ)
    (hg : ∀ a ∈ A, ∀ i, DependsOn (g a i) ({i}ᶜ : Set ι)) (F : (ι → Bool) → ℝ) :
    ∑ a ∈ A, (1 - ℓ L) / (1 - ℓ (a + 1)) * ∑ i, bernExp (levelBias ℓ L) (fun ξ =>
        g a i (levelConfig a ξ) * coordDeriv F i (levelConfig L ξ)) ≤
      √(bernExp (fun _ => ℓ L) fun x => (F x - bernExp (fun _ => ℓ L) F) ^ 2) *
        √(∑ a ∈ A, ((ℓ (a + 1) - ℓ a)⁻¹ + (1 - ℓ (a + 1))⁻¹) *
          ∑ i, bernExp (fun _ => ℓ a) fun x => g a i x ^ 2) := by
  have h1' : ∀ j, ℓ j ≠ 1 := fun j => (h1 j).ne
  set F₀ : (ι → Bool) → ℝ := fun x => F x - bernExp (fun _ => ℓ L) F with hF₀
  have hD : ∀ i x, coordDeriv F₀ i x = coordDeriv F i x := fun i x => by simp [hF₀, coordDeriv]
  -- the left side is the pairing of the centered function with the sum of the score sums
  have hpair : ∑ a ∈ A, (1 - ℓ L) / (1 - ℓ (a + 1)) * ∑ i, bernExp (levelBias ℓ L) (fun ξ =>
        g a i (levelConfig a ξ) * coordDeriv F i (levelConfig L ξ)) =
      bernExp (levelBias ℓ L) fun ξ => F₀ (levelConfig L ξ) * ∑ a ∈ A, scoreSum ℓ a (g a) ξ := by
    simp only [mul_sum A, bernExp_finset_sum, ← hD]
    exact sum_congr rfl fun a ha =>
      (bernExp_mul_scoreSum h0 h1' (hA a ha).1 le_rfl (hA a ha).2.ne (g a) (hg a ha) F₀).symm
  rw [hpair, ← bernExp_levelConfig h0 h1' le_rfl fun x => F₀ x ^ 2,
    ← bernExp_sum_scoreSum_sq h0 h1' A (fun a ha => ⟨(hA a ha).1, (hA a ha).2.ne⟩) g hg]
  exact bernExp_mul_le_sqrt_mul_sqrt (isBias_levelBias hmono h1) _ _

/-- **Scores of disjoint windows**: for windows `u k < v k ≤ u (k + 1)`, `0 ≤ u 0`,
below a level `q < 1`, nonnegative markers `g k i` that do not read `i`, an increasing `F` with
values in `[0, 1]`, and `r ≤ (1 - q) / (1 - v k)` for every `k`,
`r ∑_k ∑ᵢ E[g_{k,i}(x) Dᵢ F(x ⊔ y)]` is at most half of
`√(∑_k (1 / (v k - u k) + 1 / (1 - v k)) ∑ᵢ E g_{k,i} ^ 2)`, with `x` of bias `u k` and `y` of bias
`(q - u k) / (1 - u k)`. -/
theorem mul_sum_bernExp_mul_coordDeriv_le_sqrt {n : ℕ} {u v : ℕ → ℝ} {q r : ℝ}
    (hu0 : 0 ≤ u 0) (huv : ∀ k < n, u k < v k) (hvu : ∀ k, k + 1 < n → v k ≤ u (k + 1))
    (hvq : ∀ k < n, v k ≤ q) (hq : q < 1) (hr : ∀ k < n, r * (1 - v k) ≤ 1 - q)
    (g : ℕ → ι → (ι → Bool) → ℝ) (hg : ∀ k i, DependsOn (g k i) ({i}ᶜ : Set ι))
    (hg0 : ∀ k i x, 0 ≤ g k i x) {F : (ι → Bool) → ℝ} (hF : Monotone F) (hF0 : ∀ x, 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) :
    r * ∑ k ∈ range n, ∑ i, bernExp (fun _ => u k) (fun x =>
        bernExp (fun _ => (q - u k) / (1 - u k)) fun y => g k i x * coordDeriv F i (x ⊔ y)) ≤
      √(∑ k ∈ range n, ((v k - u k)⁻¹ + (1 - v k)⁻¹) *
        ∑ i, bernExp (fun _ => u k) fun x => g k i x ^ 2) / 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hq0 : 0 ≤ q := hu0.trans ((huv 0 hn).le.trans (hvq 0 hn))
  have hmono := monotone_windowLevels hu0 (fun k hk => (huv k hk).le) hvu hvq hq0
  set ℓ := windowLevels u v n q with hℓ
  have h0 : ℓ 0 = 0 := windowLevels_zero u v n q
  have h1 : ∀ j, ℓ j < 1 := fun j => (windowLevels_le hmono j).trans_lt hq
  have hbot : ∀ k < n, ℓ (2 * k + 1) = u k := fun k hk => windowLevels_bot u v hk q
  have htop : ∀ k < n, ℓ (2 * k + 1 + 1) = v k := fun k hk => windowLevels_top u v hk q
  have hL : ℓ (2 * n + 1) = q := windowLevels_of_le u v le_rfl q
  have hp : IsBias (levelBias (ι := ι) ℓ (2 * n + 1)) := isBias_levelBias hmono h1
  have h := sum_mul_sum_bernExp_coordDeriv_le (L := 2 * n + 1) h0 hmono h1 (windowIndices n)
    (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := mem_windowIndices.1 ha
      exact ⟨by omega, by rw [hbot k hk, htop k hk]; exact huv k hk⟩)
    (fun a => g (a / 2)) (fun a _ i => hg _ i) F
  have hidx : ∀ k, (2 * k + 1) / 2 = k := fun k => by omega
  simp only [sum_windowIndices, hidx, hL] at h
  -- the top level has variance at most `1 / 4`, since `F` takes values in `[0, 1]`
  have hq' : IsBias (fun _ : ι => q) := fun _ => ⟨hq0, hq.le⟩
  have hsd : √(bernExp (fun _ : ι => q) fun x => (F x - bernExp (fun _ : ι => q) F) ^ 2) ≤
      1 / 2 := by
    have hv := bernCov_self_le_bernExp_sub_sq (fun _ : ι => q) F (1 / 2)
    rw [bernCov_self_eq_bernExp_sub_sq] at hv
    refine Real.sqrt_le_iff.2 ⟨by norm_num, hv.trans ((bernExp_mono hq' fun x => ?_).trans_eq
      (bernExp_const _ _))⟩
    exact sq_le_sq' (by linarith [hF0 x]) (by linarith [hF1 x])
  refine le_trans ?_ (h.trans ((mul_le_mul_of_nonneg_right hsd (Real.sqrt_nonneg _)).trans_eq ?_))
  · rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.1 hk
    have hv1 : 0 < 1 - v k := sub_pos.2 ((hvq k hk).trans_lt hq)
    -- the law of the levels `u k ≤ q`
    have hlaw : ∀ i, bernExp (levelBias ℓ (2 * n + 1)) (fun ξ => g k i (levelConfig (2 * k + 1) ξ) *
        coordDeriv F i (levelConfig (2 * n + 1) ξ)) = bernExp (fun _ => u k) fun x =>
          bernExp (fun _ => (q - u k) / (1 - u k)) fun y => g k i x * coordDeriv F i (x ⊔ y) :=
      fun i => by
        rw [bernExp_levelConfig_two h0 (fun j => (h1 j).ne) (by omega) le_rfl
          fun x z => g k i x * coordDeriv F i z, hbot k hk, hL]
    simp only [htop k hk, ← hlaw]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => bernExp_nonneg hp fun ξ =>
      mul_nonneg (hg0 k i _) (coordDeriv_nonneg hF i _))
    exact (le_div_iff₀ hv1).2 (hr k hk)
  · rw [one_div_mul_eq_div]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    rw [hbot k (mem_range.1 hk), htop k (mem_range.1 hk)]

end BernoulliCube
