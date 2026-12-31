/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Percolation.FourPoint.Statements
public import Percolation.FourPoint.Transfer
public import Percolation.Tools.Analysis.SeriesTail

/-!
# The four-point inequality with a power rate

Outline: `GUIDE.md` §9.7. Source: the rates of the four-point inequality (`rates`, item 2, and §6
of its proof).

For `M(m) = C m ^ γ` the tail `(1 / 4) ∑_{m > N} M(m) ^ 2 / m ^ 2` is at most a multiple of
`N ^ (-(1 - 2 γ))` (by the tail of a `p`-series, `tsum_ite_rpow_le`), and the choice
`N = ⌊ε ^ (-1 / (3 - 2 γ))⌋` balances it against `2 (N + 2) ^ 2 ε`. Harris' inequality `0 ≤ v` on
`bondClosure (Fin 4)` is `fourCov_nonneg_of_mem_bondClosure`.

* `fourCov_le_rpow_of_fairInfluenceBound`: if the influences of fair bond networks with at most
  `m` random edges sum to at most `C m ^ γ`, `0 ≤ γ < 1 / 2`, then
  `v ≤ (18 + C ^ 2 / (2 (1 - 2 γ))) ε ^ ((1 - 2 γ) / (3 - 2 γ))` on `bondClosure (Fin 4)`.
* `fairInfluenceBound_of_sum_min_mul_influence_le`: a bound `C m ^ γ` for the influences weighted by
  `min (pᵢ, 1 - pᵢ)` in all networks gives the bound `2 C m ^ γ` for fair bond networks.
-/

@[expose] public section

open BernoulliCube Finset Filter

namespace Percolation

/-! ### The tail for `M(m) = C m ^ γ` -/

section Tail

/-- `(C m ^ γ) ^ 2 / m ^ 2 = C ^ 2 m ^ (2 γ - 2)` for every natural `m`, when `γ ≠ 1`. -/
private theorem mul_rpow_sq_div_sq (C : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (m : ℕ) :
    (C * (m : ℝ) ^ γ) ^ 2 / (m : ℝ) ^ 2 = C ^ 2 * (m : ℝ) ^ (2 * γ - 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h2 : 2 * γ - 2 ≠ 0 := fun h => hγ (by linarith)
    simp [h2]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 : ((m : ℝ) ^ γ) ^ 2 = (m : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_mul_natCast hm'.le]
      ring_nf
    rw [mul_pow, e1, Real.rpow_sub hm', Real.rpow_two]
    ring

/-- For `γ < 1 / 2` the series `∑ (C m ^ γ) ^ 2 / m ^ 2` converges. -/
private theorem summable_mul_rpow_sq_div_sq (C : ℝ) {γ : ℝ} (hγ : γ < 1 / 2) :
    Summable fun m : ℕ => (C * (m : ℝ) ^ γ) ^ 2 / (m : ℝ) ^ 2 := by
  have hγ1 : γ ≠ 1 := (by linarith : γ < 1).ne
  rw [funext (mul_rpow_sq_div_sq C hγ1)]
  exact (Real.summable_nat_rpow.2 (by linarith)).mul_left (C ^ 2)

/-- The tail for `M(m) = C m ^ γ`:
`(1 / 4) ∑_{m > N} (C m ^ γ) ^ 2 / m ^ 2 ≤ C ^ 2 / (4 (1 - 2 γ)) N ^ (-(1 - 2 γ))` for `N ≥ 1`. -/
private theorem tsum_ite_mul_rpow_sq_le (C : ℝ) {γ : ℝ} (hγ : γ < 1 / 2) {N : ℕ} (hN : 1 ≤ N) :
    (∑' m : ℕ, if N < m then (C * (m : ℝ) ^ γ) ^ 2 / (m : ℝ) ^ 2 else 0) / 4 ≤
      C ^ 2 / (4 * (1 - 2 * γ)) * (N : ℝ) ^ (-(1 - 2 * γ)) := by
  have hγ1 : γ ≠ 1 := (by linarith : γ < 1).ne
  have hs : (0 : ℝ) < 1 - 2 * γ := by linarith
  have hterm : ∀ m : ℕ, (if N < m then (C * (m : ℝ) ^ γ) ^ 2 / (m : ℝ) ^ 2 else 0)
      = C ^ 2 * (if N < m then (m : ℝ) ^ (-(1 - 2 * γ) - 1) else 0) := by
    intro m
    split_ifs
    · rw [mul_rpow_sq_div_sq C hγ1 m, show (2 : ℝ) * γ - 2 = -(1 - 2 * γ) - 1 by ring]
    · ring
  have hT := tsum_ite_rpow_le hs hN
  have hs' : 1 - 2 * γ ≠ 0 := hs.ne'
  simp only [hterm, tsum_mul_left]
  calc C ^ 2 * (∑' m : ℕ, if N < m then (m : ℝ) ^ (-(1 - 2 * γ) - 1) else 0) / 4
      ≤ C ^ 2 * ((N : ℝ) ^ (-(1 - 2 * γ)) / (1 - 2 * γ)) / 4 := by gcongr
    _ = C ^ 2 / (4 * (1 - 2 * γ)) * (N : ℝ) ^ (-(1 - 2 * γ)) := by field_simp

end Tail

/-! ### The choice of `N` -/

section Choice

/-- If `v ≤ A N ^ (-s)` for every `N ≥ 1`, with `s > 0`, then `v ≤ 0`. -/
private theorem nonpos_of_forall_nat_le_rpow {A s v : ℝ} (hs : 0 < s)
    (h : ∀ N : ℕ, 1 ≤ N → v ≤ A * (N : ℝ) ^ (-s)) : v ≤ 0 := by
  have ht : Tendsto (fun N : ℕ => A * (N : ℝ) ^ (-s)) atTop (nhds (A * 0)) :=
    ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨1, h⟩)

/-- For `0 < ε ≤ 1` and `0 ≤ γ < 1 / 2`, the choice `N = ⌊ε ^ (-1 / (3 - 2 γ))⌋` gives
`2 (N + 2) ^ 2 ε + A N ^ (-(1 - 2 γ)) ≤ (18 + 2 A) ε ^ ((1 - 2 γ) / (3 - 2 γ))`. -/
private theorem exists_nat_add_rpow_le {γ A ε : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hA : 0 ≤ A)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * ((N : ℝ) + 2) ^ 2 * ε + A * (N : ℝ) ^ (-(1 - 2 * γ)) ≤
      (18 + 2 * A) * ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ε ^ (-1 / (3 - 2 * γ)) := ⟨_, rfl⟩
  have he : (0 : ℝ) < 3 - 2 * γ := by linarith
  have he' : (3 : ℝ) - 2 * γ ≠ 0 := he.ne'
  have hs2 : 1 - 2 * γ ≤ 1 := by linarith
  have hx1 : 1 ≤ x := by
    rw [hx]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le)
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  -- `x ^ 2 ε` and `x ^ (-(1 - 2 γ))` both equal `ε ^ ((1 - 2 γ) / (3 - 2 γ))`
  have hkey : x ^ 2 * ε = ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hε0.le, ← Real.rpow_add_one hε0.ne']
    congr 1
    field_simp
    ring
  have hxs : x ^ (-(1 - 2 * γ)) = ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
    rw [hx, ← Real.rpow_mul hε0.le]
    congr 1
    ring
  -- `N = ⌊x⌋₊` satisfies `1 ≤ N`, `x / 2 ≤ N ≤ x < N + 1`
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  refine ⟨⌊x⌋₊, hN1, ?_⟩
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN : x < ((⌊x⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one x
  generalize ⌊x⌋₊ = N at hN1 hNx hxN ⊢
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_le : (N : ℝ) ^ (-(1 - 2 * γ)) ≤ 2 * ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
    rw [← hxs]
    have h2s : (2 : ℝ) ^ (1 - 2 * γ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs2
    calc (N : ℝ) ^ (-(1 - 2 * γ)) ≤ (x / 2) ^ (-(1 - 2 * γ)) :=
          Real.rpow_le_rpow_of_nonpos (half_pos hx0) (by linarith) (by linarith)
      _ = x ^ (-(1 - 2 * γ)) * 2 ^ (1 - 2 * γ) := by
          rw [Real.div_rpow hx0.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
      _ ≤ x ^ (-(1 - 2 * γ)) * 2 :=
          mul_le_mul_of_nonneg_left h2s (Real.rpow_nonneg hx0.le _)
      _ = 2 * x ^ (-(1 - 2 * γ)) := mul_comm _ _
  have hT1 : 2 * ((N : ℝ) + 2) ^ 2 * ε ≤ 18 * ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
    rw [← hkey]
    calc 2 * ((N : ℝ) + 2) ^ 2 * ε ≤ 2 * (3 * x) ^ 2 * ε := by gcongr; linarith
      _ = 18 * (x ^ 2 * ε) := by ring
  have hT2 : A * (N : ℝ) ^ (-(1 - 2 * γ)) ≤ A * (2 * ε ^ ((1 - 2 * γ) / (3 - 2 * γ))) :=
    mul_le_mul_of_nonneg_left hN_le hA
  linarith

/-- **The choice of `N`**: if `v ≤ 2 (N + 2) ^ 2 ε + A N ^ (-(1 - 2 γ))` for every `N ≥ 1`, with
`0 ≤ γ < 1 / 2`, `A ≥ 0` and `0 ≤ ε ≤ 1`, then `v ≤ (18 + 2 A) ε ^ ((1 - 2 γ) / (3 - 2 γ))`. -/
private theorem le_mul_rpow_of_forall_nat {γ A v ε : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hA : 0 ≤ A)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h : ∀ N : ℕ, 1 ≤ N → v ≤ 2 * ((N : ℝ) + 2) ^ 2 * ε + A * (N : ℝ) ^ (-(1 - 2 * γ))) :
    v ≤ (18 + 2 * A) * ε ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
  rcases hε0.eq_or_lt with rfl | hε
  · have hα : (1 - 2 * γ) / (3 - 2 * γ) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    rw [Real.zero_rpow hα, mul_zero]
    exact nonpos_of_forall_nat_le_rpow (s := 1 - 2 * γ) (by linarith) fun N hN => by
      simpa using h N hN
  obtain ⟨N, hN, hle⟩ := exists_nat_add_rpow_le hγ0 hγ hA hε hε1
  exact (h N hN).trans hle

end Choice


/-! ### Power rates -/

section Rate

/-- **Power rate from a power bound on influences**: if the influences of the random edges of fair
bond networks with at most `m` random edges sum to at most `C m ^ γ`, with `0 ≤ γ < 1 / 2`, then
every law of `bondClosure (Fin 4)` has
`v ≤ (18 + C ^ 2 / (2 (1 - 2 γ))) ε ^ ((1 - 2 γ) / (3 - 2 γ))`. -/
theorem fourCov_le_rpow_of_fairInfluenceBound {C γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ)
    {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondClosure (Fin 4)) :
    fourCov μ ≤ (18 + C ^ 2 / (2 * (1 - 2 * γ))) * crossProb μ ^ ((1 - 2 * γ) / (3 - 2 * γ)) := by
  have hA : 0 ≤ C ^ 2 / (4 * (1 - 2 * γ)) := div_nonneg (sq_nonneg C) (by linarith)
  have h := le_mul_rpow_of_forall_nat hγ0 hγ hA (crossProb_nonneg_of_mem_bondClosure hμ)
    (crossProb_le_one_of_mem_bondClosure hμ) fun N hN =>
      (fourCov_le_add_tsum hM (summable_mul_rpow_sq_div_sq C hγ) N hμ).trans
        (add_le_add le_rfl (tsum_ite_mul_rpow_sq_le C hγ hN))
  have hC : 2 * (C ^ 2 / (4 * (1 - 2 * γ))) = C ^ 2 / (2 * (1 - 2 * γ)) := by
    rw [mul_div_assoc', show (4 : ℝ) * (1 - 2 * γ) = 2 * (2 * (1 - 2 * γ)) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rwa [hC] at h

/-- **Fair networks under a power saving**: if `∑ᵢ min (pᵢ, 1 - pᵢ) Iᵢ ≤ C m ^ γ`, `C, γ ≥ 0`, for
the connections in all finite hyperedge networks with `m` random hyperedges, then the influences of
fair bond networks with at most `m` random edges sum to at most `2 C m ^ γ`. -/
theorem fairInfluenceBound_of_sum_min_mul_influence_le {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (h : ∀ {V E : Type} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E) {p : E → ℝ},
      IsBias p → ∀ x y : V,
        ∑ i, min (p i) (1 - p i) * influence p ({ω | G.conn ω x y}.indicator 1) i ≤
          C * (#(randomEdges p) : ℝ) ^ γ) :
    FairInfluenceBound fun m => 2 * C * (m : ℝ) ^ γ := by
  intro k j G p _ hp x y m _ hcard
  have hpB : IsBias p := fun e => by
    rcases hp e with h' | h' | h' <;> rw [h'] <;> norm_num
  have hmin : ∀ e, min (p e) (1 - p e) = if e ∈ randomEdges p then 1 / 2 else 0 := by
    intro e
    rcases hp e with h' | h' | h' <;> norm_num [h', mem_randomEdges, min_def]
  have hsum := h G hpB x y
  simp only [hmin, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum] at hsum
  have hpow : (#(randomEdges p) : ℝ) ^ γ ≤ (m : ℝ) ^ γ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hcard) hγ
  linarith [mul_le_mul_of_nonneg_left hpow hC]

end Rate

end Percolation
