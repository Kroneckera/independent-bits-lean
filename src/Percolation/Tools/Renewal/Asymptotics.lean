/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Renewal.LocalLimit

/-!
# Logarithmic and ratio asymptotics of renewal sequences

Outline: `GUIDE.md` §1.15.

Consequences of the local limit theorem for a renewal equation `F = w + f ⋆ᵣ₊ F` with `∑ w > 0`.
Notation: `m = |ι|`, `V = κ / μ`, `A = amplitude f w κ`.

* `Percolation.Renewal.IsRenewalKernel.exists_abs_log_sub_le`: in every parabolic window
  `|y| ^ 2 ≤ B n`, `log F (n, y) = log A - (m / 2) log n - |y| ^ 2 / (2 V n) + O(1 / n)`.
* `Percolation.Renewal.IsRenewalKernel.exists_abs_log_zero_sub_le`: the case `y = 0`.
* `Percolation.Renewal.IsRenewalKernel.exists_abs_one_sub_div_zero_sub_le`: uniformly in `y`,
  `F (n, y) / F (n, 0) = 1 - |y| ^ 2 / (2 V n) + O((1 + |y| ^ 2) ^ 2 / n ^ 2)`.
* `Percolation.Renewal.IsRenewalKernel.exists_abs_div_sub_le`: for fixed `y`, `z`,
  `F (n, z) / F (n, y) = 1 + (|y| ^ 2 - |z| ^ 2) / (2 V n) + O(1 / n ^ 2)`.
* `Percolation.Renewal.IsRenewalKernel.exists_abs_div_sub_single_le`: for fixed `y`,
  `F (n, y - e_i) / F (n, y) = 1 + (y_i - 1 / 2) / (V n) + O(1 / n ^ 2)`.
-/

@[expose] public section

open DiscreteConvolution Finset

namespace Percolation.Renewal

variable {ι : Type*} [Fintype ι]

/-- The logarithm is Lipschitz away from zero. -/
private theorem abs_log_sub_log_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have hy0 : 0 < y := ha.trans_le hy
  have hx0 : 0 < x := ha.trans_le hx
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 hxy)), abs_of_nonneg (by linarith),
    ← Real.log_div hx0.ne' hy0.ne']
  calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    _ = (x - y) / y := by rw [sub_div, div_self hy0.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) ha hy

private theorem div_natCast_le_half {C a : ℝ} (ha : 0 < a) {n : ℕ} (hn : ⌈2 * C / a⌉₊ + 1 ≤ n) :
    C / n ≤ a / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos _).trans_le hn
  have h : 2 * C / a ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  rw [div_le_iff₀ ha] at h
  rw [div_le_iff₀ hn0]
  linarith

/-- Expansion of a quotient of two quantities close to one. -/
private theorem abs_div_sub_le {u v s t K e : ℝ} (hu : |1 - u - s| ≤ e) (hv : |1 - v - t| ≤ e)
    (hu' : |1 - u| ≤ K) (hv' : |1 - v| ≤ K) (hK : K ≤ 1 / 2) :
    |v / u - (1 + (s - t))| ≤ 2 * e + 4 * K ^ 2 := by
  have hu1 : 1 / 2 ≤ u := by linarith [(abs_le.1 hu').2]
  have hu0 : 0 < u := by linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hu'
  have heq : v / u - (1 + (s - t)) =
      ((1 - u - s) - (1 - v - t)) + (((1 - u) - (1 - v)) * (1 - u)) / u := by
    field_simp
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith)) ?_)
  rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0, abs_mul]
  have h1 : |(1 - u) - (1 - v)| ≤ 2 * K := (abs_sub _ _).trans (by linarith)
  calc |(1 - u) - (1 - v)| * |1 - u| ≤ 2 * K * K :=
        mul_le_mul h1 hu' (abs_nonneg _) (by positivity)
    _ = 4 * K ^ 2 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu1 (by positivity)

namespace IsRenewalKernel

variable {f w F : ℕ × (ι → ℤ) → ℝ} {r κ : ℝ}

/-- **Logarithmic asymptotics in a parabolic window**: if `∑ w > 0`, then uniformly for
`|y| ^ 2 ≤ B n`, `log F (n, y) = log A - (m / 2) log n - |y| ^ 2 / (2 V n) + O(1 / n)`. -/
theorem exists_abs_log_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hW : 0 < ∑' v, w v) (hF : F = w + f ⋆ᵣ₊ F) (B : ℝ) :
    ∃ C, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ y : ι → ℤ, ∑ i, (y i : ℝ) ^ 2 ≤ B * n →
      0 < F (n, y) ∧
      |Real.log (F (n, y)) - (Real.log (amplitude f w κ) - Fintype.card ι / 2 * Real.log n -
        (∑ i, (y i : ℝ) ^ 2) / (2 * (κ / meanHeight f) * n))| ≤ C / n := by
  obtain ⟨C, hC, hmain⟩ := hf.exists_abs_rpow_mul_sub_le hw hweven hF
  have hA := hf.amplitude_pos (w := w) hW
  have hV := hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f
  set A := amplitude f w κ
  set g₀ := A * Real.exp (-(B / (2 * V))) with hg₀
  have hg₀0 : 0 < g₀ := by positivity
  refine ⟨C / (g₀ / 2), by positivity, ⌈2 * C / g₀⌉₊ + 1, Nat.succ_pos _, fun n hn y hy => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hCn : C / n ≤ g₀ / 2 := div_natCast_le_half hg₀0 hn
  set Y := ∑ i, (y i : ℝ) ^ 2
  set g := A * Real.exp (-Y / (2 * V * n)) with hg
  have hgg : g₀ ≤ g := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Y * (2 * V) ≤ B * n * (2 * V) := by gcongr
      _ = _ := by ring
  have h := hmain n hn0 y
  set x := (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * F (n, y) with hx
  have hxg : g₀ / 2 ≤ x := by linarith [(abs_le.1 h).1]
  have hpow : 0 < (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos hn' _
  have hFpos : 0 < F (n, y) := by
    have : 0 < x := by linarith
    exact (mul_pos_iff_of_pos_left hpow).1 this
  refine ⟨hFpos, ?_⟩
  have hlogx : Real.log x = Fintype.card ι / 2 * Real.log n + Real.log (F (n, y)) := by
    rw [hx, Real.log_mul hpow.ne' hFpos.ne', Real.log_rpow hn']
  have hlogg : Real.log g = Real.log A - Y / (2 * V * n) := by
    rw [hg, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  calc _ = |Real.log x - Real.log g| := by
        rw [hlogx, hlogg]
        congr 1
        ring
    _ ≤ |x - g| / (g₀ / 2) := abs_log_sub_log_le (by positivity) hxg (by linarith)
    _ ≤ C / n / (g₀ / 2) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by rw [div_right_comm]

/-- **Logarithmic asymptotics on the axis**: `log F (n, 0) = log A - (m / 2) log n + O(1 / n)`. -/
theorem exists_abs_log_zero_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hW : 0 < ∑' v, w v) (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < F (n, 0) ∧
      |Real.log (F (n, 0)) - (Real.log (amplitude f w κ) - Fintype.card ι / 2 * Real.log n)| ≤
        C / n := by
  obtain ⟨C, hC, N, hN, h⟩ := hf.exists_abs_log_sub_le hw hweven hW hF 0
  refine ⟨C, hC, N, hN, fun n hn => ?_⟩
  simpa using h n hn 0 (by simp)

/-- **Comparison with the axis**, uniformly in the displacement:
`F (n, y) / F (n, 0) = 1 - |y| ^ 2 / (2 V n) + O((1 + |y| ^ 2) ^ 2 / n ^ 2)`. -/
theorem exists_abs_one_sub_div_zero_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hW : 0 < ∑' v, w v) (hF : F = w + f ⋆ᵣ₊ F) :
    ∃ C, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < F (n, 0) ∧ ∀ y : ι → ℤ,
      |1 - F (n, y) / F (n, 0) - (∑ i, (y i : ℝ) ^ 2) / (2 * (κ / meanHeight f) * n)| ≤
        C * (1 + ∑ i, (y i : ℝ) ^ 2) ^ 2 / n ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf.exists_abs_rpow_mul_sub_le hw hweven hF
  obtain ⟨C₂, hC₂, h₂⟩ := hf.exists_abs_rpow_mul_sub_sub_le hw hweven hF
  have hA := hf.amplitude_pos (w := w) hW
  have hV := hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f
  set A := amplitude f w κ
  refine ⟨(C₂ + C₁ / (2 * V)) / (A / 2), by positivity, ⌈2 * C₁ / A⌉₊ + 1, Nat.succ_pos _,
    fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpow : 0 < (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := Real.rpow_pos_of_pos hn' _
  have ha := h₁ n hn0 0
  simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at ha
  have hCn : C₁ / n ≤ A / 2 := div_natCast_le_half hA hn
  have haA : A / 2 ≤ (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * F (n, 0) := by
    linarith [(abs_le.1 ha).1]
  have ha0 := (half_pos hA).trans_le haA
  have hF0 : 0 < F (n, 0) := (mul_pos_iff_of_pos_left hpow).1 ha0
  refine ⟨hF0, fun y => ?_⟩
  have hb := h₂ n hn0 y
  rw [Real.rpow_add_one hn'.ne'] at hb
  set P := (n : ℝ) ^ ((Fintype.card ι : ℝ) / 2)
  set X := ∑ i, (y i : ℝ) ^ 2 with hX
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have heq : 1 - F (n, y) / F (n, 0) - X / (2 * V * n) =
      ((P * n * (F (n, 0) - F (n, y)) - A * (X / (2 * V))) -
        (P * F (n, 0) - A) * (X / (2 * V))) / (n * (P * F (n, 0))) := by
    field_simp
    ring
  have hnum : |(P * n * (F (n, 0) - F (n, y)) - A * (X / (2 * V))) -
      (P * F (n, 0) - A) * (X / (2 * V))| ≤ (C₂ + C₁ / (2 * V)) * (1 + X) ^ 2 / n := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ X / (2 * V)), add_mul, add_div]
    refine add_le_add hb ?_
    calc |P * F (n, 0) - A| * (X / (2 * V)) ≤ C₁ / n * ((1 + X) ^ 2 / (2 * V)) := by
          gcongr
          exact sq_norm_le_transverse y
      _ = _ := by ring
  rw [heq, abs_div, abs_of_pos (mul_pos hn' ha0)]
  calc _ ≤ (C₂ + C₁ / (2 * V)) * (1 + X) ^ 2 / n / (n * (A / 2)) := by gcongr
    _ = _ := by field_simp

/-- **Ratio asymptotics** at fixed displacements:
`F (n, z) / F (n, y) = 1 + (|y| ^ 2 - |z| ^ 2) / (2 V n) + O(1 / n ^ 2)`. -/
theorem exists_abs_div_sub_le [Nonempty ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hW : 0 < ∑' v, w v) (hF : F = w + f ⋆ᵣ₊ F) (y z : ι → ℤ) :
    ∃ C, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < F (n, y) ∧
      |F (n, z) / F (n, y) - (1 + (∑ i, (y i : ℝ) ^ 2 - ∑ i, (z i : ℝ) ^ 2) /
        (2 * (κ / meanHeight f) * n))| ≤ C / n ^ 2 := by
  obtain ⟨C, hC, N, hN, h⟩ := hf.exists_abs_one_sub_div_zero_sub_le hw hweven hW hF
  have hV := hf.variance_div_meanHeight_pos
  set V := κ / meanHeight f
  set Y := ∑ i, (y i : ℝ) ^ 2
  set Z := ∑ i, (z i : ℝ) ^ 2
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  set K := C * (1 + (Y + Z)) ^ 2
  set L := K + (Y + Z) / (2 * V)
  have hL : 0 < L := by positivity
  refine ⟨2 * K + 4 * L ^ 2, by positivity, max N (⌈2 * L / 1⌉₊ + 1), by omega, fun n hn => ?_⟩
  obtain ⟨hF0, hn1⟩ := h n (le_of_max_le_left hn)
  have hLn : L / n ≤ 1 / 2 := div_natCast_le_half one_pos (le_of_max_le_right hn)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  -- each of the two displacements against the axis
  have hone : ∀ x : ι → ℤ, ∑ i, (x i : ℝ) ^ 2 ≤ Y + Z →
      |1 - F (n, x) / F (n, 0) - (∑ i, (x i : ℝ) ^ 2) / (2 * V * n)| ≤ K / n ^ 2 ∧
        |1 - F (n, x) / F (n, 0)| ≤ L / n := fun x hx => by
    have hx0 : 0 ≤ ∑ i, (x i : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : |1 - F (n, x) / F (n, 0) - (∑ i, (x i : ℝ) ^ 2) / (2 * V * n)| ≤ K / n ^ 2 := by
      refine (hn1 x).trans ?_
      simp only [K]
      gcongr
    refine ⟨h1, ?_⟩
    calc |1 - F (n, x) / F (n, 0)|
        ≤ K / n ^ 2 + (∑ i, (x i : ℝ) ^ 2) / (2 * V * n) := by
          have h2 := (abs_le.1 h1)
          have h3 : 0 ≤ (∑ i, (x i : ℝ) ^ 2) / (2 * V * n) := by positivity
          rw [abs_le]
          constructor <;> linarith [h2.1, h2.2, (abs_nonneg _).trans h1]
      _ ≤ K / n + (Y + Z) / (2 * V * n) := by
          gcongr
          exact le_self_pow₀ hn' two_ne_zero
      _ = L / n := by simp only [L]; field_simp
  obtain ⟨hy1, hy2⟩ := hone y (le_add_of_nonneg_right hZ)
  obtain ⟨hz1, hz2⟩ := hone z (le_add_of_nonneg_left hY)
  have hFy : 0 < F (n, y) :=
    (div_pos_iff_of_pos_right hF0).1 (by linarith [(abs_le.1 hy2).2])
  refine ⟨hFy, ?_⟩
  have hdiv := abs_div_sub_le hy1 hz1 hy2 hz2 hLn
  rw [div_div_div_cancel_right₀ hF0.ne', ← sub_div] at hdiv
  refine hdiv.trans_eq ?_
  field_simp

/-- **Ratio asymptotics for a unit step**: for fixed `y`,
`F (n, y - e_i) / F (n, y) = 1 + (y_i - 1 / 2) / (V n) + O(1 / n ^ 2)`. -/
theorem exists_abs_div_sub_single_le [DecidableEq ι] (hf : IsRenewalKernel f r κ)
    (hw : Summable fun v => momentWeight r v * ‖w v‖) (hweven : ∀ n y, w (n, -y) = w (n, y))
    (hW : 0 < ∑' v, w v) (hF : F = w + f ⋆ᵣ₊ F) (y : ι → ℤ) (i : ι) :
    ∃ C, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, 0 < F (n, y) ∧
      |F (n, y - Pi.single i 1) / F (n, y) -
        (1 + ((y i : ℝ) - 1 / 2) / (κ / meanHeight f * n))| ≤ C / n ^ 2 := by
  have : Nonempty ι := ⟨i⟩
  have hsum : ∑ j, (y j : ℝ) ^ 2 - ∑ j, (((y - (Pi.single i 1 : ι → ℤ)) j : ℤ) : ℝ) ^ 2 =
      2 * y i - 1 := by
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      push_cast
      ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  obtain ⟨C, hC, N, hN, h⟩ := hf.exists_abs_div_sub_le hw hweven hW hF y (y - Pi.single i 1)
  refine ⟨C, hC, N, hN, fun n hn => ⟨(h n hn).1, ?_⟩⟩
  have h1 := (h n hn).2
  rw [hsum] at h1
  have h2 : (2 * (y i : ℝ) - 1) / (2 * (κ / meanHeight f) * n) =
      ((y i : ℝ) - 1 / 2) / (κ / meanHeight f * n) := by
    rw [mul_assoc, ← mul_div_mul_left ((y i : ℝ) - 1 / 2) _ (two_ne_zero' ℝ)]
    congr 1
    ring
  rwa [h2] at h1

end IsRenewalKernel

end Percolation.Renewal
