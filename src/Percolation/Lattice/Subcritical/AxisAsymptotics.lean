/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.CorrelationLength
public import Percolation.Lattice.Subcritical.Renewal.Axis
public import Percolation.Tools.Renewal.Asymptotics
public import Percolation.Tools.Renewal.Criteria

/-!
# Asymptotics of the two-point function near an axis

Outline: `GUIDE.md` §12.14.

Let `d ≥ 2` and `0 < p < p_c(ℤ^d)`, and let `λ = invCorrLength d p`. Along the coordinate axes, and
in parabolic neighbourhoods of them, the two-point function has the Ornstein–Zernike form
`τ(0, n eᵢ + y) ≈ A n ^ (-(d - 1) / 2) exp (-λ n - |y| ^ 2 / (2 V n))`, where `y` is transverse to
the axis and `|y|` is the Euclidean norm. The constants `A, V > 0` depend on `p` and `d`.

* `exists_abs_twoPoint_sub_le`: the asymptotics with an error `O(1 / n)`, uniformly in `y`, together
  with the second-order statement for the differences `τ(0, n eᵢ) - τ(0, n eᵢ + y)`.
* `exists_abs_log_twoPoint_sub_le`: the same for `-ln τ`, uniformly for `|y| ^ 2 ≤ R n`;
  `exists_tendsto_neg_log_twoPoint_sub`: the limit form.
* `exists_isBigO_twoPoint_div_sub`: the quotient of the values at two fixed displacements of the
  same height, up to `O(1 / n ^ 2)`.
* `exists_abs_exp_mul_tsum_layer_sub_le`: the sum of the two-point function over the layer of level
  `n`, multiplied by `e ^ (λ n)`, tends to a positive number exponentially fast. The factor
  `n ^ (-(d - 1) / 2)` of the two-point function itself is the price for one particular site.

The proof is a renewal argument. On the first axis the function `e ^ (λ n) τ(0, (n, y))` solves a
renewal equation whose kernel is a probability distribution with exponential moments
(`exists_isRenewalKernel_axisProfile`); its mass is one by the definition of `λ` as a rate. The
local limit theorem for renewal equations applies, and the symmetries of the lattice carry the
result to the other axes. The general theory of Campanino and Ioffe, which treats all directions, is
not needed.
-/

@[expose] public section

open DiscreteConvolution Filter Percolation.Renewal
open scoped Asymptotics Topology

namespace Percolation.Lattice

/-! ### The renewal equation on the first axis -/

section Profile

variable {m : ℕ} {p : unitInterval}

/-- **One renewal equation with a probability kernel** for the two-point function near the first
axis. -/
theorem exists_isRenewalKernel_axisProfile (hm : 0 < m) (hp : 0 < p)
    (hpc : p < criticalBias (m + 1)) :
    ∃ (r κ : ℝ) (f w : ℕ × (Fin m → ℤ) → ℝ), IsRenewalKernel f r κ ∧
      (Summable fun v => momentWeight r v * ‖w v‖) ∧ (∀ n y, w (n, -y) = w (n, y)) ∧
      0 < ∑' v, w v ∧ axisProfile p = w + f ⋆ᵣ₊ axisProfile p := by
  obtain ⟨r, D, E, P, H, f, hr, hE0, hP0, hf0, hsum, hD, hE, hP, hf, hf1, hDe, hEe, hPe, hneg,
    hswap, hE1, hP1, h1, h2, hF, hH⟩ := exists_axis_renewal hp hpc
  have hfs := (summable_norm_of_moment hr.le hf).of_norm
  have hker := IsRenewalKernel.of_symmetric (⟨0, hm⟩ : Fin m) hf0 hf1 (hsum ▸ hfs.hasSum) hr hf
    hneg hswap h1 h2
  obtain ⟨w, hw, hwe, hwsum, hw'⟩ := hker.exists_eq_add_conv hD hE hP hDe hEe hPe hH hF
  refine ⟨r, _, f, w, hker, hw, hwe, ?_, hw'⟩
  rw [hwsum]
  exact mul_pos ((summable_norm_of_moment hr.le hE).of_norm.tsum_pos hE0 _ hE1)
    ((summable_norm_of_moment hr.le hP).of_norm.tsum_pos hP0 _ hP1)

/-- The transverse coordinates of a site with respect to the axis `i`, as the coordinates
`1, …, m` after the exchange of the axes `0` and `i`. -/
private def transverse (i : Fin (m + 1)) (y : Site (m + 1)) : Fin m → ℤ :=
  Fin.tail (y ∘ Equiv.swap 0 i)

private theorem sum_sq_transverse_add (i : Fin (m + 1)) (y : Site (m + 1)) :
    ∑ k, (transverse i y k : ℝ) ^ 2 + (y i : ℝ) ^ 2 = ∑ j, (y j : ℝ) ^ 2 := by
  rw [← Equiv.sum_comp (Equiv.swap 0 i) fun j => (y j : ℝ) ^ 2, Fin.sum_univ_succ, add_comm]
  simp [transverse, Fin.tail]

private theorem sum_sq_transverse {i : Fin (m + 1)} {y : Site (m + 1)} (hy : y i = 0) :
    ∑ k, (transverse i y k : ℝ) ^ 2 = ∑ j, (y j : ℝ) ^ 2 := by
  simpa [hy] using sum_sq_transverse_add i y

/-- The profile gives the two-point function near every axis. -/
private theorem axisProfile_transverse {i : Fin (m + 1)} {n : ℕ} {c : ℤ}
    (hc : 0 < n + c) {y : Site (m + 1)} (hy : y i = c) :
    axisProfile p ((n + c).toNat, transverse i y) =
      Real.exp (invCorrLength (m + 1) p * (n + c)) * twoPoint p 0 (n • step i + y) := by
  have h1 : (((n + c).toNat : ℕ) : ℤ) = n + c := Int.toNat_of_nonneg hc.le
  have h2 : (((n + c).toNat : ℕ) : ℝ) = n + c := by exact_mod_cast h1
  rw [axisProfile_of_pos (by omega), h1, h2, ← twoPoint_perm p (Equiv.swap 0 i) 0 (n • step i + y)]
  congr 2
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [hy]
  · have h : Equiv.swap 0 i j.succ ≠ i := fun h => by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
      exact Fin.succ_ne_zero j h
    simp [transverse, Fin.tail, step_of_ne h]

end Profile

/-! ### Asymptotics near every axis -/

variable {d : ℕ} {p : unitInterval}

/-- **Ornstein–Zernike decay near an axis.** For `d ≥ 2` and `0 < p < p_c` there are `A, V > 0` such
that, for all axes `i` and uniformly for `y` transverse to `eᵢ`,
`n ^ ((d - 1) / 2) e ^ (λ n) τ(0, n eᵢ + y) = A e ^ (-|y| ^ 2 / (2 V n)) + O(1 / n)` and
`n ^ ((d + 1) / 2) e ^ (λ n) (τ(0, n eᵢ) - τ(0, n eᵢ + y)) = A |y| ^ 2 / (2 V) +
O((1 + |y| ^ 2) ^ 2 / n)`. -/
theorem exists_abs_twoPoint_sub_le (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ A V C : ℝ, 0 < A ∧ 0 < V ∧ ∀ (i : Fin d) (n : ℕ), 0 < n → ∀ y : Site d, y i = 0 →
      |(n : ℝ) ^ (((d : ℝ) - 1) / 2) *
          (Real.exp (invCorrLength d p * n) * twoPoint p 0 (n • step i + y)) -
        A * Real.exp (-(∑ j, (y j : ℝ) ^ 2) / (2 * V * n))| ≤ C / n ∧
      |(n : ℝ) ^ (((d : ℝ) + 1) / 2) * (Real.exp (invCorrLength d p * n) *
          (twoPoint p 0 (n • step i) - twoPoint p 0 (n • step i + y))) -
        A * ((∑ j, (y j : ℝ) ^ 2) / (2 * V))| ≤ C * (1 + ∑ j, (y j : ℝ) ^ 2) ^ 2 / n := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, κ, f, w, hf, hw, hwe, hW, hF⟩ := exists_isRenewalKernel_axisProfile hm hp hpc
  obtain ⟨C₁, hC₁, h₁⟩ := hf.exists_abs_rpow_mul_sub_le hw hwe hF
  obtain ⟨C₂, hC₂, h₂⟩ := hf.exists_abs_rpow_mul_sub_sub_le hw hwe hF
  have hprof : ∀ (i : Fin (m + 1)) (n : ℕ), 0 < n → ∀ y : Site (m + 1), y i = 0 →
      axisProfile p (n, transverse i y) =
        Real.exp (invCorrLength (m + 1) p * n) * twoPoint p 0 (n • step i + y) :=
    fun i n hn y hy => by
      simpa using axisProfile_transverse (p := p) (c := 0) (by simpa using hn) hy
  refine ⟨amplitude f w κ, κ / meanHeight f, max C₁ C₂, hf.amplitude_pos hW,
    div_pos hf.variance_pos (zero_lt_one.trans_le hf.one_le_meanHeight), fun i n hn y hy => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ : (((m + 1 : ℕ) : ℝ) - 1) / 2 = (Fintype.card (Fin m) : ℝ) / 2 := by simp
  have e₂ : (((m + 1 : ℕ) : ℝ) + 1) / 2 = (Fintype.card (Fin m) : ℝ) / 2 + 1 := by
    rw [Fintype.card_fin]
    push_cast
    ring
  have h0 : axisProfile p (n, (0 : Fin m → ℤ)) =
      Real.exp (invCorrLength (m + 1) p * n) * twoPoint p 0 (n • step i) := by
    simpa [transverse, Fin.tail, funext_iff] using! hprof i n hn 0 rfl
  constructor
  · have h := h₁ n hn (transverse i y)
    rw [hprof i n hn y hy, sum_sq_transverse hy] at h
    rw [e₁]
    exact h.trans (by gcongr; exact le_max_left _ _)
  · have h := h₂ n hn (transverse i y)
    rw [hprof i n hn y hy, sum_sq_transverse hy, h0, ← mul_sub] at h
    rw [e₂]
    exact h.trans (by gcongr; exact le_max_right _ _)

/-- **Logarithmic asymptotics near an axis**: uniformly in the parabolic windows `|y| ^ 2 ≤ R n`,
`-ln τ(0, n eᵢ + y) = λ n + (d - 1) / 2 ln n - ln A + |y| ^ 2 / (2 V n) + O(1 / n)`. -/
theorem exists_abs_log_twoPoint_sub_le (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ A V : ℝ, 0 < A ∧ 0 < V ∧ ∀ R : ℝ, ∃ (C : ℝ) (N : ℕ), 0 < N ∧ ∀ (i : Fin d), ∀ n ≥ N,
      ∀ y : Site d, y i = 0 → ∑ j, (y j : ℝ) ^ 2 ≤ R * n →
        |-Real.log (twoPoint p 0 (n • step i + y)) -
          (invCorrLength d p * n + ((d : ℝ) - 1) / 2 * Real.log n - Real.log A +
            (∑ j, (y j : ℝ) ^ 2) / (2 * V * n))| ≤ C / n := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, κ, f, w, hf, hw, hwe, hW, hF⟩ := exists_isRenewalKernel_axisProfile hm hp hpc
  refine ⟨amplitude f w κ, κ / meanHeight f, hf.amplitude_pos hW,
    div_pos hf.variance_pos (zero_lt_one.trans_le hf.one_le_meanHeight), fun R => ?_⟩
  obtain ⟨C, -, N, hN, h⟩ := hf.exists_abs_log_sub_le hw hwe hW hF R
  refine ⟨C, N, hN, fun i n hn y hy hR => ?_⟩
  have hn0 : 0 < n := hN.trans_le hn
  have hprof := axisProfile_transverse (p := p) (c := 0) (by simpa using hn0) hy
  simp only [add_zero, Int.toNat_natCast, Int.cast_zero] at hprof
  have h' := (h n hn (transverse i y) (by rwa [sum_sq_transverse hy])).2
  rw [hprof, sum_sq_transverse hy, Real.log_mul (Real.exp_pos _).ne' (twoPoint_pos hp _ _).ne',
    Real.log_exp, Fintype.card_fin, abs_sub_comm] at h'
  convert h' using 2
  push_cast
  ring

/-- **The limit form of the logarithmic asymptotics**: if `nₖ → ∞` and the transverse displacements
`yₖ` satisfy `|yₖ| ^ 2 / nₖ → 0`, then `-ln τ(0, nₖ eᵢ + yₖ) - λ nₖ - (d - 1) / 2 ln nₖ` tends to a
constant that does not depend on the sequences or the axis. -/
theorem exists_tendsto_neg_log_twoPoint_sub (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ c : ℝ, ∀ (i : Fin d) (n : ℕ → ℕ) (y : ℕ → Site d), Tendsto n atTop atTop →
      (∀ k, y k i = 0) → Tendsto (fun k => (∑ j, (y k j : ℝ) ^ 2) / n k) atTop (𝓝 0) →
      Tendsto (fun k => -Real.log (twoPoint p 0 (n k • step i + y k)) - invCorrLength d p * n k -
        ((d : ℝ) - 1) / 2 * Real.log (n k)) atTop (𝓝 c) := by
  obtain ⟨A, V, -, -, h⟩ := exists_abs_log_twoPoint_sub_le hd hp hpc
  obtain ⟨C, N, hN, hC⟩ := h 1
  refine ⟨-Real.log A, fun i n y hn hy hlim => ?_⟩
  have hn' : Tendsto (fun k => (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : Tendsto (fun k => -Real.log A + (∑ j, (y k j : ℝ) ^ 2) / n k / (2 * V)) atTop
      (𝓝 (-Real.log A)) := by
    simpa using (hlim.div_const (2 * V)).const_add (-Real.log A)
  have h2 : Tendsto (fun k => C / (n k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn'
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun k => dist_nonneg) ?_ h2)
  filter_upwards [hn.eventually_ge_atTop N, hlim.eventually_lt_const one_pos] with k hk hk1
  have hk0 : (0 : ℝ) < n k := by exact_mod_cast hN.trans_le hk
  refine le_of_eq_of_le ?_ (hC i (n k) hk (y k) (hy k) ((div_le_iff₀ hk0).1 hk1.le))
  rw [dist_comm, Real.dist_eq]
  congr 1
  rw [div_div, mul_comm (n k : ℝ)]
  ring

/-- **Quotients at fixed displacements**: there is `V > 0` such that, for fixed sites `x`, `y` with
the same height `xᵢ = yᵢ`,
`τ(0, n eᵢ + y) / τ(0, n eᵢ + x) = 1 + (|x| ^ 2 - |y| ^ 2) / (2 V n) + O(1 / n ^ 2)`. -/
theorem exists_isBigO_twoPoint_div_sub (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) :
    ∃ V : ℝ, 0 < V ∧ ∀ (i : Fin d) (x y : Site d), x i = y i →
      (fun n : ℕ => twoPoint p 0 (n • step i + y) / twoPoint p 0 (n • step i + x) -
        (1 + (∑ j, (x j : ℝ) ^ 2 - ∑ j, (y j : ℝ) ^ 2) / (2 * V * n))) =O[atTop]
          fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨r, κ, f, w, hf, hw, hwe, hW, hF⟩ := exists_isRenewalKernel_axisProfile hm hp hpc
  have hV : 0 < κ / meanHeight f :=
    div_pos hf.variance_pos (zero_lt_one.trans_le hf.one_le_meanHeight)
  refine ⟨κ / meanHeight f, hV, fun i x y hxy => ?_⟩
  obtain ⟨C, hC, N, -, h⟩ :=
    hf.exists_abs_div_sub_le hw hwe hW hF (transverse i x) (transverse i y)
  set V := κ / meanHeight f
  set c := x i with hc
  set Δ := ∑ j, (x j : ℝ) ^ 2 - ∑ j, (y j : ℝ) ^ 2 with hΔ
  have hΔ' : ∑ k, (transverse i x k : ℝ) ^ 2 - ∑ k, (transverse i y k : ℝ) ^ 2 = Δ := by
    rw [hΔ, ← sum_sq_transverse_add i x, ← sum_sq_transverse_add i y, ← hxy, ← hc]
    ring
  refine .of_bound (4 * C + |Δ * c| / V) ?_
  filter_upwards [eventually_ge_atTop (2 * c.natAbs + 2 * N + 1)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < (n : ℤ) + c := by omega
  have hcast : (((n + c).toNat : ℕ) : ℝ) = n + c := by exact_mod_cast Int.toNat_of_nonneg hpos.le
  have hhalf : (n : ℝ) / 2 ≤ n + c := by
    rw [div_le_iff₀ two_pos]
    exact_mod_cast (by omega : (n : ℤ) ≤ (n + c) * 2)
  have h' := (h (n + c).toNat (by omega)).2
  rw [axisProfile_transverse hpos rfl, axisProfile_transverse hpos hxy.symm, hΔ', hcast,
    mul_div_mul_left _ _ (Real.exp_pos _).ne'] at h'
  have hnc : (0 : ℝ) < n + c := by linarith
  have hshift : |Δ / (2 * V * (n + c)) - Δ / (2 * V * n)| ≤ |Δ * c| / V * ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : Δ / (2 * V * (n + c)) - Δ / (2 * V * n) = -(Δ * c) / (2 * V * n * (n + c)) := by
      field_simp
      ring
    rw [h1, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * V * n * (n + c)),
      ← div_eq_mul_inv, div_div]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
    calc V * (n : ℝ) ^ 2 = 2 * V * n * (n / 2) := by ring
      _ ≤ _ := by gcongr
  have hsq : C / (n + c) ^ 2 ≤ 4 * C * ((n : ℝ) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    calc C / (n + c) ^ 2 ≤ C / (n / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), add_mul]
  calc _ = |(twoPoint p 0 (n • step i + y) / twoPoint p 0 (n • step i + x) -
          (1 + Δ / (2 * V * (n + c)))) + (Δ / (2 * V * (n + c)) - Δ / (2 * V * n))| := by
        congr 1
        ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h'.trans hsq) hshift)

/-! ### The sum over a layer -/

/-- **The connected sites of a layer**: there are `a > 0`, `C ≥ 0` and `R > 1` such that
`|e ^ (λ n) ∑_{x ∈ layer n} τ_p(0, x) - a| ≤ C R ^ (-n)` for all `n ≥ 1`. The layers are taken in
the first coordinate; all coordinates are equivalent. -/
theorem exists_abs_exp_mul_tsum_layer_sub_le {p : unitInterval} {m : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hpc : p < criticalBias (m + 1)) :
    ∃ a C R : ℝ, 0 < a ∧ 0 ≤ C ∧ 1 < R ∧ ∀ n : ℕ, 0 < n →
      |Real.exp (invCorrLength (m + 1) p * n) *
        ∑' y : Fin m → ℤ, twoPoint p 0 (Fin.cons (n : ℤ) y : Site (m + 1)) - a| ≤ C * R⁻¹ ^ n := by
  obtain ⟨r, κ, f, w, hf, hw, hwe, hW, hF⟩ := exists_isRenewalKernel_axisProfile hm hp hpc
  obtain ⟨δ, C, R, hδ, hC, hR, h⟩ := hf.exists_norm_layer_sub_exp_le hw hwe hF
  obtain ⟨a, l, ha, hl, h⟩ := h 0 (by simpa using hδ.le)
  have ha' : a = ((∑' v, w v) / meanHeight f : ℝ) := by
    simpa [sub_eq_zero] using ha
  have hl' : l = 0 := by simpa using hl
  refine ⟨(∑' v, w v) / meanHeight f, C, R,
    div_pos hW hf.meanHeight_pos, hC, hR, fun n hn => ?_⟩
  have h1 := h n
  have h2 : layer (axisProfile p) n (0 : Fin m → ℝ) =
      ((Real.exp (invCorrLength (m + 1) p * n) *
        ∑' y : Fin m → ℤ, twoPoint p 0 (Fin.cons (n : ℤ) y : Site (m + 1)) : ℝ) : ℂ) := by
    rw [layer, ← tsum_mul_left, Complex.ofReal_tsum]
    exact tsum_congr fun y => by simp [axisProfile_of_pos hn]
  rw [h2, ha', hl', mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real] at h1
  exact h1

end Percolation.Lattice
