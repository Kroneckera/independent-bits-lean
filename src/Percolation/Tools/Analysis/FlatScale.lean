/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The choice of a flat scale

Mathlib-only tool. Outline: `GUIDE.md` §12.15.

Let `π` be a nonincreasing sequence with values in `[0, 1]`, and let `θ > 1`. If `π (4 ^ L)` is not
too small, there is a scale `m` between `L` and `2 L` at which `π (2 ^ i) ^ 2` exceeds
`π (2 ^ m) ^ 2` at most by the factor `θ ^ (m - i)` for every `i ≤ m`
(`Percolation.exists_flat_scale`). At such a scale a second moment is close to the square of the
first moment (`Percolation.sum_sum_le_of_flat`).
-/

@[expose] public section

namespace Percolation

variable {π : ℕ → ℝ} {θ : ℝ}

/-- The dyadic scale `2 ^ (log₂ d - 2)` is at most `(d - 1) / 2` for `d ≥ 3`. -/
private theorem two_pow_log_sub_two_le {d : ℕ} (hd : 3 ≤ d) :
    2 ^ (Nat.log 2 d - 2) ≤ (d - 1) / 2 := by
  have h := Nat.pow_log_le_self 2 (show d ≠ 0 by omega)
  rcases Nat.lt_or_ge (Nat.log 2 d) 2 with h2 | h2
  · rw [Nat.sub_eq_zero_of_le h2.le, pow_zero]
    omega
  · rw [← Nat.sub_add_cancel h2, pow_add] at h
    have := Nat.one_le_two_pow (n := Nat.log 2 d - 2)
    omega

/-- **A flat scale.** Let `π` be nonincreasing with values in `[0, 1]` and
`1 ≤ π (4 ^ L) ^ 2 * θ ^ L`. Then some `m` between `L` and `2 L` satisfies
`π (2 ^ i) ^ 2 ≤ θ ^ (m - i) π (2 ^ m) ^ 2` for all `i ≤ m`. It is a maximum point of
`π (2 ^ i) ^ 2 θ ^ i` on `[0, 2 L]`. -/
theorem exists_flat_scale (hπ : Antitone π) (h0 : ∀ n, 0 ≤ π n) (h1 : ∀ n, π n ≤ 1) (hθ : 1 < θ)
    {L : ℕ} (hL : 1 ≤ π (4 ^ L) ^ 2 * θ ^ L) :
    ∃ m, L ≤ m ∧ m ≤ 2 * L ∧ (∀ i ≤ m, π (2 ^ i) ^ 2 ≤ θ ^ (m - i) * π (2 ^ m) ^ 2) ∧
      1 ≤ π (2 ^ m) ^ 2 * θ ^ L := by
  have hθ0 : 0 < θ := one_pos.trans hθ
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.range (2 * L + 1))
    (fun i => π (2 ^ i) ^ 2 * θ ^ i) ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm hmax
  have h4 : (2 : ℕ) ^ (2 * L) = 4 ^ L := pow_mul 2 2 L
  refine ⟨m, ?_, hm, fun i hi => ?_, hL.trans ?_⟩
  · -- `θ ^ L ≤ π (4 ^ L) ^ 2 θ ^ (2 L) ≤ π (2 ^ m) ^ 2 θ ^ m ≤ θ ^ m`
    refine (pow_le_pow_iff_right₀ hθ).1 ?_
    calc θ ^ L ≤ π (4 ^ L) ^ 2 * θ ^ L * θ ^ L := le_mul_of_one_le_left (by positivity) hL
      _ = π (2 ^ (2 * L)) ^ 2 * θ ^ (2 * L) := by rw [h4, mul_assoc, ← pow_add, two_mul]
      _ ≤ π (2 ^ m) ^ 2 * θ ^ m := hmax _ le_rfl
      _ ≤ θ ^ m := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (h0 _) (h1 _))
  · refine le_of_mul_le_mul_right ((hmax i (hi.trans hm)).trans_eq ?_) (pow_pos hθ0 i)
    rw [mul_right_comm, pow_sub_mul_pow θ hi, mul_comm]
  · have := h0 (4 ^ L)
    gcongr
    exact hπ ((Nat.pow_le_pow_right two_pos hm).trans_eq h4)

/-- Geometric bound for the dyadic weights: `∑_{u < 2 ^ k} θ ^ (k - log₂ u) ≤ 2 ^ k θ / (2 - θ)`,
in the multiplied form. -/
private theorem flat_geom_sum {θ : ℝ} (hθ : 1 ≤ θ) (k : ℕ) :
    (∑ u ∈ Finset.range (2 ^ k), θ ^ (k - Nat.log 2 u)) * (2 - θ) ≤ 2 ^ k * θ := by
  have hθ0 : 0 ≤ θ := by linarith
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have hsplit : ∑ u ∈ Finset.range (2 ^ (k + 1)), θ ^ (k + 1 - Nat.log 2 u) =
        θ * ∑ u ∈ Finset.range (2 ^ k), θ ^ (k - Nat.log 2 u) + 2 ^ k * θ := by
      rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : Nat.log 2 u ≤ k := by
          have h := Nat.log_mono_right (b := 2) (Finset.mem_range.1 hu).le
          rwa [Nat.log_pow (by norm_num)] at h
        rw [← pow_succ']
        congr 1
        omega
      · have hB : ∀ x ∈ Finset.range (2 ^ k),
            θ ^ (k + 1 - Nat.log 2 (2 ^ k + x)) = θ := by
          intro x hx
          have hx' := Finset.mem_range.1 hx
          have hl : Nat.log 2 (2 ^ k + x) = k :=
            Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
          rw [hl, show k + 1 - k = 1 by omega, pow_one]
        rw [Finset.sum_congr rfl hB]
        simp
    rw [hsplit, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih hθ0]

/-- The weight of a far pair: for `y + 3 ≤ x < 2 ^ (m - s)` one has
`π ((x - y - 1) / 2) ^ 2 ≤ θ ^ (s + 2 + (m - s - log₂ (x - y))) P ^ 2`. -/
private theorem flat_far_pair_le {π : ℕ → ℝ} {θ P : ℝ} (hπ : Antitone π) (h0 : ∀ n, 0 ≤ π n)
    (hθ : 1 ≤ θ) {m s : ℕ} (hsm : s ≤ m)
    (hm : ∀ i ≤ m, π (2 ^ i) ^ 2 ≤ θ ^ (m - i) * π (2 ^ m) ^ 2)
    (hP : π (2 ^ m) ≤ P) {x y : ℕ} (hx : x < 2 ^ (m - s)) (hxy : y + 3 ≤ x) :
    π ((x - y - 1) / 2) ^ 2 ≤ θ ^ (s + 2 + (m - s - Nat.log 2 (x - y))) * P ^ 2 := by
  have hd0 : x - y ≠ 0 := by omega
  have ha3 : Nat.log 2 (x - y) < m - s := Nat.log_lt_of_lt_pow hd0 (by omega)
  have hb : 2 ^ (Nat.log 2 (x - y) - 2) ≤ (x - y - 1) / 2 := two_pow_log_sub_two_le (by omega)
  have hsq : π ((x - y - 1) / 2) ^ 2 ≤ π (2 ^ (Nat.log 2 (x - y) - 2)) ^ 2 :=
    pow_le_pow_left₀ (h0 _) (hπ hb) 2
  have hbm : Nat.log 2 (x - y) - 2 ≤ m := by omega
  have hPsq : π (2 ^ m) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (h0 _) hP 2
  have hθpow : θ ^ (m - (Nat.log 2 (x - y) - 2)) ≤
      θ ^ (s + 2 + (m - s - Nat.log 2 (x - y))) :=
    pow_le_pow_right₀ hθ (by omega)
  calc π ((x - y - 1) / 2) ^ 2 ≤ π (2 ^ (Nat.log 2 (x - y) - 2)) ^ 2 := hsq
    _ ≤ θ ^ (m - (Nat.log 2 (x - y) - 2)) * π (2 ^ m) ^ 2 := hm _ hbm
    _ ≤ θ ^ (m - (Nat.log 2 (x - y) - 2)) * P ^ 2 :=
        mul_le_mul_of_nonneg_left hPsq (pow_nonneg (by linarith) _)
    _ ≤ θ ^ (s + 2 + (m - s - Nat.log 2 (x - y))) * P ^ 2 :=
        mul_le_mul_of_nonneg_right hθpow (sq_nonneg P)

/-- Each index `i` sees at most two indices `j` at a given distance, so a nonnegative weight
summed along the distances `i - j + (j - i)` is at most twice its sum over `range N`. -/
private theorem flat_dist_sum_le {G : ℕ → ℝ} (hG : ∀ u, 0 ≤ G u) {N i : ℕ} (hi : i < N) :
    ∑ j ∈ Finset.range N, G (i - j + (j - i)) ≤ 2 * ∑ u ∈ Finset.range N, G u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
  have hmono : ∀ n ≤ i + k + 1, ∑ u ∈ Finset.range n, G u ≤ ∑ u ∈ Finset.range (i + k + 1), G u :=
    fun n hn => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun u _ _ => hG u
  conv_lhs => rw [add_assoc, Finset.sum_range_add, ← Finset.sum_range_reflect]
  rw [two_mul]
  refine add_le_add ?_ ?_
  · calc _ = ∑ u ∈ Finset.range i, G (u + 1) := Finset.sum_congr rfl fun u hu => by
          have := Finset.mem_range.1 hu
          congr 1
          omega
      _ ≤ ∑ u ∈ Finset.range (i + 1), G u := by
          rw [Finset.sum_range_succ']
          exact le_add_of_nonneg_right (hG 0)
      _ ≤ _ := hmono _ (by omega)
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun u _ => ?_) (hmono (k + 1) (by omega))
    congr 1
    omega

/-- The number of indices `j < N` at distance at most two from `i` is at most five. -/
private theorem flat_close_sum_le {P : ℝ} (hP : 0 ≤ P) (N i : ℕ) :
    ∑ j ∈ Finset.range N, (if i - j + (j - i) ≤ 2 then P else 0) ≤ 5 * P := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.range N).filter (fun j => i - j + (j - i) ≤ 2) ⊆
      Finset.Icc (i - 2) (i + 2) := by
    intro j hj
    have h2 := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_Icc]
    omega
  have hcard : ((Finset.range N).filter (fun j => i - j + (j - i) ≤ 2)).card ≤ 5 := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    omega
  have hcardR : (((Finset.range N).filter (fun j => i - j + (j - i) ≤ 2)).card : ℝ) ≤ 5 := by
    exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcardR hP

/-- **The second moment at a flat scale.** Let `m` be a flat scale of `π`, let `P ≥ π (2 ^ m)`, and
let `f i j`, for `i, j < 2 ^ (m - s)`, be symmetric numbers with `f i j ≤ P` and
`f i j ≤ π (⌊(i - j - 1) / 2⌋) ^ 2` for `i ≥ j + 3`. If `θ` is close to `1` and there are enough
indices, the sum of the numbers `f i j` is at most `(1 + v) (2 ^ (m - s) P) ^ 2`. -/
theorem sum_sum_le_of_flat (hπ : Antitone π) (h0 : ∀ n, 0 ≤ π n) (hθ : 1 < θ) (hθ₂ : θ < 2)
    {m s : ℕ} (hsm : s ≤ m) (hm : ∀ i ≤ m, π (2 ^ i) ^ 2 ≤ θ ^ (m - i) * π (2 ^ m) ^ 2) {P v : ℝ}
    (hP : π (2 ^ m) ≤ P) (hθv : θ ^ (s + 3) / (2 - θ) ≤ 1 + v / 4)
    (hPv : 10 ≤ v * (2 ^ (m - s) * P)) {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f i j = f j i)
    (hfP : ∀ i < 2 ^ (m - s), ∀ j < 2 ^ (m - s), f i j ≤ P)
    (hfπ : ∀ i < 2 ^ (m - s), ∀ j, j + 3 ≤ i → f i j ≤ π ((i - j - 1) / 2) ^ 2) :
    ∑ i ∈ Finset.range (2 ^ (m - s)), ∑ j ∈ Finset.range (2 ^ (m - s)), f i j ≤
      (1 + v) * (2 ^ (m - s) * P) ^ 2 := by
  set N := 2 ^ (m - s) with hN
  have hP0 : 0 ≤ P := (h0 _).trans hP
  have hc : (2 : ℝ) ^ (m - s) = N := by rw [hN]; push_cast; rfl
  rw [hc] at hPv ⊢
  -- the weight `F u` of the pairs at the distance `u`
  let F : ℕ → ℝ := fun u => θ ^ (s + 2 + (m - s - Nat.log 2 u))
  have hF : ∀ u, 1 ≤ F u := fun u => one_le_pow₀ hθ.le
  have hFsum : ∑ u ∈ Finset.range N, F u ≤ N * (1 + v / 4) := by
    have h := flat_geom_sum hθ.le (m - s)
    rw [← le_div_iff₀ (sub_pos.2 hθ₂), hc] at h
    calc ∑ u ∈ Finset.range N, F u
        = θ ^ (s + 2) * ∑ u ∈ Finset.range N, θ ^ (m - s - Nat.log 2 u) := by
          simp only [F, pow_add θ (s + 2), Finset.mul_sum]
      _ ≤ θ ^ (s + 2) * (N * θ / (2 - θ)) := by gcongr
      _ = N * (θ ^ (s + 3) / (2 - θ)) := by ring
      _ ≤ N * (1 + v / 4) := by gcongr
  have hpair : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, f i j ≤
      (if i - j + (j - i) ≤ 2 then P else 0) + F (i - j + (j - i)) * P ^ 2 := fun i hi j hj => by
    rw [Finset.mem_range] at hi hj
    have hF0 : 0 ≤ F (i - j + (j - i)) * P ^ 2 := by positivity
    split_ifs with hij
    · exact (hfP i hi j hj).trans (le_add_of_nonneg_right hF0)
    rw [zero_add]
    rcases le_total j i with hji | hji
    · rw [Nat.sub_eq_zero_of_le hji, add_zero] at hij ⊢
      exact (hfπ i hi j (by omega)).trans (flat_far_pair_le hπ h0 hθ.le hsm hm hP hi (by omega))
    · rw [Nat.sub_eq_zero_of_le hji, zero_add] at hij ⊢
      rw [hf]
      exact (hfπ j hj i (by omega)).trans (flat_far_pair_le hπ h0 hθ.le hsm hm hP hj (by omega))
  have hrow : ∀ i ∈ Finset.range N,
      ∑ j ∈ Finset.range N, f i j ≤ 5 * P + N * (1 + v / 2) * P ^ 2 := fun i hi => by
    have hdist := flat_dist_sum_le (fun u => sub_nonneg.2 (hF u)) (Finset.mem_range.1 hi)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hdist
    calc ∑ j ∈ Finset.range N, f i j
        ≤ ∑ j ∈ Finset.range N, (if i - j + (j - i) ≤ 2 then P else 0) +
            (∑ j ∈ Finset.range N, F (i - j + (j - i))) * P ^ 2 := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (hpair i hi)
      _ ≤ 5 * P + N * (1 + v / 2) * P ^ 2 := by
          gcongr
          · exact flat_close_sum_le hP0 N i
          · linarith
  calc ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f i j
      ≤ ∑ _i ∈ Finset.range N, (5 * P + N * (1 + v / 2) * P ^ 2) := Finset.sum_le_sum hrow
    _ = 10 * (N * P) / 2 + (1 + v / 2) * (N * P) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ v * (N * P) * (N * P) / 2 + (1 + v / 2) * (N * P) ^ 2 := by gcongr
    _ = (1 + v) * (N * P) ^ 2 := by ring

end Percolation
