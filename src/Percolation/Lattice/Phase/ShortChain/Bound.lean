/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.ShortChain.Contradictions
public import Percolation.Lattice.Subcritical.Expansion.Scales

/-!
# The correlation length from a short chain

Outline: `GUIDE.md` §12.15a.

Let `U 0, …, U m` be sites of `ℤ^d`, `d ≥ 2`, with `m = 8 d (d - 1) + 2`, whose links
`τ_p(U i, U (i + 1))` are at least `t`. If `τ_p(U 0, U m) < c t ^ (m - ε)`, then the correlation
length is at most of the order `t ^ (-5)`: otherwise the two bounds of
`Percolation.Lattice.Phase.ShortChain.Contradictions` are violated.

* `Lattice.one_lt_invCorrLength_mul`: the bound for the correlation length.
* `Lattice.fullSubcriticalScale_le_of_chain`: the bound for `2 + 1 / p + 1 / (1 - p) + 1 / λ(p)`.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {t : ℝ}

variable {U : ℕ → Site d}

/-- The constant `c` of the short chain test is a positive real number below `1 / 2`. -/
private theorem shortChainConst_real_bounds (hd : 2 ≤ d) :
    0 < (shortChainConst d : ℝ) ∧ (shortChainConst d : ℝ) < 1 / 2 := by
  obtain ⟨h1, h2⟩ := shortChainConst_bounds hd
  refine ⟨Rat.cast_pos.2 h1, ?_⟩
  have h : ((shortChainConst d : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.2 h2
  push_cast at h
  exact h

/-- The exponent `ε` of the short chain test is a positive real number at most `1 / 4`. -/
private theorem shortChainEps_real_bounds (hd : 2 ≤ d) :
    0 < (shortChainEps d : ℝ) ∧ (shortChainEps d : ℝ) ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := shortChainEps_bounds hd
  refine ⟨Rat.cast_pos.2 h1, ?_⟩
  have h : ((shortChainEps d : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 h2
  push_cast at h
  exact h

/-- The exponent `ε` is at most `1 / N`, where `N = shortGainExp d`. -/
private theorem shortChainEps_le_inv_gain (hd : 2 ≤ d) :
    (shortChainEps d : ℝ) ≤ 1 / (shortGainExp d : ℝ) := by
  have hN : (0 : ℝ) < shortGainExp d := by exact_mod_cast shortGainExp_pos hd
  have e : (shortChainEps d : ℝ) = 1 / (4 * (shortGainExp d : ℝ)) := by
    rw [shortChainEps_def]; push_cast; rfl
  rw [e]
  exact one_div_le_one_div_of_le hN (by linarith)

/-- The two-point function between the ends of a chain is that of the sum of its links. -/
private theorem twoPoint_chain_eq :
    twoPoint p (U 0) (U (shortChainLen d)) =
      twoPoint p 0 (∑ i ∈ range (shortChainLen d), (U (i + 1) - U i)) := by
  rw [Finset.sum_range_sub, twoPoint_eq_zero_sub]

/-- A chain whose links are all at least `t` has `t` to the power of the number of links in any
set of indices, bounded by the two-point function of the sum of those links. -/
private theorem pow_card_le_twoPoint_sum (ht : 0 ≤ t) (s : Finset ℕ)
    (hmin : ∀ i ∈ s, t ≤ twoPoint p (U i) (U (i + 1))) :
    t ^ s.card ≤ twoPoint p 0 (∑ i ∈ s, (U (i + 1) - U i)) :=
  calc t ^ s.card = ∏ _i ∈ s, t := (Finset.prod_const t).symm
    _ ≤ ∏ i ∈ s, twoPoint p (U i) (U (i + 1)) := Finset.prod_le_prod₀ (fun _ _ => ht) hmin
    _ ≤ twoPoint p 0 (∑ i ∈ s, (U (i + 1) - U i)) :=
        prod_twoPoint_le p s U (fun i => U (i + 1))

/-- A chain with all links at least `t` has `t ≤ 1`. -/
private theorem le_one_of_chain (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1))) :
    t ≤ 1 :=
  (hmin 0 (shortChainLen_pos d)).trans (twoPoint_le_one _ _ _)

/-- The links of a chain, viewed as two-point functions from the origin. -/
private theorem le_twoPoint_zero_sub_of_chain
    (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1))) :
    ∀ i < shortChainLen d, t ≤ twoPoint p 0 (U (i + 1) - U i) :=
  fun i hi => by rw [← twoPoint_eq_zero_sub]; exact hmin i hi

/-- If the chain passes the test, its smallest link is smaller than the constant `c`. -/
theorem lt_shortChainConst (hd : 2 ≤ d) (ht : 0 < t)
    (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    t < shortChainConst d := by
  have ht1 := le_one_of_chain hmin
  have hpow : t ^ shortChainLen d ≤ twoPoint p (U 0) (U (shortChainLen d)) := by
    rw [twoPoint_chain_eq]
    have := pow_card_le_twoPoint_sum ht.le (range (shortChainLen d))
      (fun i hi => hmin i (mem_range.1 hi))
    rwa [card_range] at this
  have hsplit : t ^ shortChainLen d =
      t ^ (shortChainEps d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d) := by
    rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_natCast]
  have hP : 0 < t ^ ((shortChainLen d : ℝ) - shortChainEps d) := Real.rpow_pos_of_pos ht _
  have h1 : t ^ (shortChainEps d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d) := by
    rw [← hsplit]; exact hpow.trans_lt hlt
  have h2 : t ^ (shortChainEps d : ℝ) < shortChainConst d := lt_of_mul_lt_mul_right h1 hP.le
  have h3 : t ^ (1 : ℝ) ≤ t ^ (shortChainEps d : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith [(shortChainEps_real_bounds hd).2])
  rw [Real.rpow_one] at h3
  refine lt_of_not_ge fun hc => ?_
  linarith

/-- If the chain passes the test, the bias is not smaller than its smallest link, up to a
constant. -/
theorem le_two_mul_bias_of_chain (hd : 2 ≤ d) (ht : 0 < t)
    (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    t ≤ 2 * d * p := by
  have ht1 := le_one_of_chain hmin
  obtain ⟨hc0, hc2⟩ := shortChainConst_real_bounds hd
  have hm1 : (1 : ℝ) ≤ shortChainLen d := Nat.one_le_cast.2 (shortChainLen_pos d)
  have hε := shortChainEps_real_bounds hd
  obtain ⟨i, hi, hne⟩ : ∃ i < shortChainLen d, U i ≠ U (i + 1) := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ range (shortChainLen d), (U (i + 1) - U i) = 0 :=
      Finset.sum_eq_zero fun i hi => sub_eq_zero.2 (hall i (mem_range.1 hi)).symm
    rw [twoPoint_chain_eq, h0, twoPoint_self] at hlt
    have hP : t ^ ((shortChainLen d : ℝ) - shortChainEps d) ≤ 1 :=
      Real.rpow_le_one ht.le ht1 (by linarith)
    have := mul_le_of_le_one_right hc0.le hP
    linarith
  exact (hmin i hi).trans (twoPoint_le_two_mul p hne)

/-- If the chain passes the test, then two of its links are not long, as long as the radius of the
long links is below the correlation length. -/
theorem not_two_long_links (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (hpc : p < criticalBias d)
    (ht : 0 < t) (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d))
    (hlam : invCorrLength d p * longRadius d t ≤ 1) {i j : ℕ} (hi : i < shortChainLen d)
    (hj : j < shortChainLen d) (hij : i ≠ j) (hli : longRadius d t < supNorm (U (i + 1) - U i)) :
    supNorm (U (j + 1) - U j) ≤ longRadius d t := by
  by_contra hlj
  push Not at hlj
  have hm2 : 2 ≤ shortChainLen d := by rw [shortChainLen_eq]; omega
  have hi_r : i ∈ range (shortChainLen d) := mem_range.2 hi
  have hj_e : j ∈ (range (shortChainLen d)).erase i := mem_erase.2 ⟨hij.symm, mem_range.2 hj⟩
  have hcard : (((range (shortChainLen d)).erase i).erase j).card = shortChainLen d - 2 := by
    rw [card_erase_of_mem hj_e, card_erase_of_mem hi_r, card_range]; omega
  have hsplit : (U (i + 1) - U i) + (U (j + 1) - U j) +
      ∑ k ∈ ((range (shortChainLen d)).erase i).erase j, (U (k + 1) - U k) =
        ∑ k ∈ range (shortChainLen d), (U (k + 1) - U k) := by
    have h1 : (U (j + 1) - U j) + ∑ k ∈ ((range (shortChainLen d)).erase i).erase j,
        (U (k + 1) - U k) = ∑ k ∈ (range (shortChainLen d)).erase i, (U (k + 1) - U k) :=
      Finset.add_sum_erase _ (fun k => U (k + 1) - U k) hj_e
    have h2 : (U (i + 1) - U i) + ∑ k ∈ (range (shortChainLen d)).erase i,
        (U (k + 1) - U k) = ∑ k ∈ range (shortChainLen d), (U (k + 1) - U k) :=
      Finset.add_sum_erase _ (fun k => U (k + 1) - U k) hi_r
    rw [← h2, ← h1]; ring
  have hmin' : ∀ k ∈ ((range (shortChainLen d)).erase i).erase j,
      t ≤ twoPoint p (U k) (U (k + 1)) :=
    fun k hk => hmin k (mem_range.1 (mem_of_mem_erase (mem_of_mem_erase hk)))
  have hS := pow_card_le_twoPoint_sum ht.le _ hmin'
  rw [hcard] at hS
  have hpair : twoPoint p 0 ((U (i + 1) - U i) + (U (j + 1) - U j)) * t ^ (shortChainLen d - 2) ≤
      twoPoint p (U 0) (U (shortChainLen d)) := by
    rw [twoPoint_chain_eq, ← hsplit]
    calc _ ≤ twoPoint p 0 ((U (i + 1) - U i) + (U (j + 1) - U j)) *
          twoPoint p 0 (∑ k ∈ ((range (shortChainLen d)).erase i).erase j, (U (k + 1) - U k)) :=
          mul_le_mul_of_nonneg_left hS (twoPoint_nonneg _ _ _)
      _ ≤ _ := twoPoint_mul_le p _ _
  have hsplit2 : t ^ ((shortChainLen d : ℝ) - shortChainEps d) =
      t ^ (2 - (shortChainEps d : ℝ)) * t ^ (shortChainLen d - 2) := by
    rw [← Real.rpow_natCast t (shortChainLen d - 2), ← Real.rpow_add ht]
    congr 1
    rw [Nat.cast_sub hm2]
    push_cast
    ring
  have hlt2 : twoPoint p 0 ((U (i + 1) - U i) + (U (j + 1) - U j)) <
      (shortChainConst d : ℝ) * t ^ (2 - (shortChainEps d : ℝ)) := by
    have h1 : twoPoint p 0 ((U (i + 1) - U i) + (U (j + 1) - U j)) * t ^ (shortChainLen d - 2) <
        ((shortChainConst d : ℝ) * t ^ (2 - (shortChainEps d : ℝ))) *
          t ^ (shortChainLen d - 2) := by
      rw [mul_assoc, ← hsplit2]
      exact hpair.trans_lt hlt
    exact lt_of_mul_lt_mul_right h1 (pow_nonneg ht.le _)
  have ht1 := le_one_of_chain hmin
  have ht' : t ≤ 1 / 80 := (lt_shortChainConst hd ht hmin hlt).le.trans (shortChainConst_le d).1
  have ht'' : t ≤ (shortGainRatio d : ℝ) ^ shortGainExp d :=
    (lt_shortChainConst hd ht hmin hlt).le.trans (shortChainConst_le d).2.1
  have hlow := le_twoPoint_add_of_long hd hp hpc ht ht' ht'' hlam hli hlj
    (le_twoPoint_zero_sub_of_chain hmin i hi) (le_twoPoint_zero_sub_of_chain hmin j hj)
  have hb : (0 : ℝ) ≤ (shortJunctionBase d : ℝ) / 2 := by
    have : (0 : ℝ) < (shortJunctionBase d : ℝ) := Rat.cast_pos.2 (shortJunctionBase_pos d)
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge ht ht1
    (show (2 - 1 / (shortGainExp d : ℝ)) ≤ 2 - (shortChainEps d : ℝ) by
      linarith [shortChainEps_le_inv_gain hd])
  have hcmp : (shortChainConst d : ℝ) * t ^ (2 - (shortChainEps d : ℝ)) ≤
      (shortJunctionBase d : ℝ) / 2 * t ^ (2 - 1 / (shortGainExp d : ℝ)) :=
    calc (shortChainConst d : ℝ) * t ^ (2 - (shortChainEps d : ℝ))
        ≤ (shortJunctionBase d : ℝ) / 2 * t ^ (2 - (shortChainEps d : ℝ)) :=
          mul_le_mul_of_nonneg_right (shortChainConst_le d).2.2.1 (Real.rpow_nonneg ht.le _)
      _ ≤ (shortJunctionBase d : ℝ) / 2 * t ^ (2 - 1 / (shortGainExp d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hb
  linarith

/-- If the chain passes the test, the correlation length is at most `m` times the radius of the
long links. -/
theorem one_lt_invCorrLength_mul (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (hpc : p < criticalBias d)
    (ht : 0 < t) (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    1 < invCorrLength d p * (shortChainLen d * longRadius d t : ℕ) := by
  by_contra hle
  push Not at hle
  have ht1 := le_one_of_chain hmin
  have ht' : t ≤ 1 / 80 := (lt_shortChainConst hd ht hmin hlt).le.trans (shortChainConst_le d).1
  have hlamR : invCorrLength d p * (longRadius d t : ℝ) ≤ 1 := by
    have h1 : (longRadius d t : ℝ) ≤ ((shortChainLen d * longRadius d t : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left _ (shortChainLen_pos d)
    exact (mul_le_mul_of_nonneg_left h1 (invCorrLength_nonneg d p)).trans hle
  have hshort : ∃ k < shortChainLen d, ∀ i < shortChainLen d, i ≠ k →
      supNorm (U (i + 1) - U i) ≤ longRadius d t := by
    by_cases h : ∃ k < shortChainLen d, longRadius d t < supNorm (U (k + 1) - U k)
    · obtain ⟨k, hk, hlk⟩ := h
      exact ⟨k, hk, fun i hi hik =>
        not_two_long_links hd hp hpc ht hmin hlt hlamR hk hi hik.symm hlk⟩
    · push Not at h
      exact ⟨0, shortChainLen_pos d, fun i hi _ => h i hi⟩
  obtain ⟨k, hk, hk'⟩ := hshort
  have hLB := le_twoPoint_sum_of_short hd hp ht ht' hle (v := fun i => U (i + 1) - U i)
    (le_twoPoint_zero_sub_of_chain hmin) hk hk'
  have hbound : (shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 5 / 4) ≤
      twoPoint p (U 0) (U (shortChainLen d)) := by
    rw [twoPoint_chain_eq]; exact hLB
  have hexp : 4 * (shortChainExp d : ℝ) + 5 / 4 ≤ (shortChainLen d : ℝ) - shortChainEps d := by
    have h' : (shortChainLen d : ℝ) = 4 * (shortChainExp d : ℝ) + 2 := by
      exact_mod_cast shortChainLen_eq d
    linarith [(shortChainEps_real_bounds hd).2]
  have hpow : t ^ ((shortChainLen d : ℝ) - shortChainEps d) ≤
      t ^ (4 * (shortChainExp d : ℝ) + 5 / 4) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht1 hexp
  have hc0 := (shortChainConst_real_bounds hd).1
  have h1 : (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d) ≤
      (shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 5 / 4) :=
    calc (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)
        ≤ (shortChainConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 5 / 4) :=
          mul_le_mul_of_nonneg_left hpow hc0.le
      _ ≤ (shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 5 / 4) :=
          mul_le_mul_of_nonneg_right (shortChainConst_le d).2.2.2.1 (Real.rpow_nonneg ht.le _)
  linarith

/-- The bound for the correlation length if the chain passes the test. -/
theorem one_div_invCorrLength_le (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d) (ht : 0 < t)
    (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    1 / invCorrLength d p ≤ 2 * shortChainLen d / t ^ 5 := by
  have ht1 := le_one_of_chain hmin
  have ht' : t ≤ 1 / 80 := (lt_shortChainConst hd ht hmin hlt).le.trans (shortChainConst_le d).1
  have hT : 0 < t ^ 5 := pow_pos ht 5
  have hlam0 : 0 < invCorrLength d p := invCorrLength_pos (by omega) hp hpc
  by_cases hsmall : invCorrLength d p ≤ 1 / 2
  · have hp4 : 1 / (4 * d : ℝ) ≤ p := one_div_four_mul_le_of_invCorrLength_le (by omega) hp hsmall
    have hgt := one_lt_invCorrLength_mul hd hp4 hpc ht hmin hlt
    push_cast at hgt
    have h1 : 1 / invCorrLength d p < (shortChainLen d : ℝ) * longRadius d t := by
      rw [div_lt_iff₀ hlam0]
      calc (1 : ℝ) < invCorrLength d p * ((shortChainLen d : ℝ) * longRadius d t) := hgt
        _ = (shortChainLen d : ℝ) * longRadius d t * invCorrLength d p := by ring
    have hexp5 : -(5 : ℝ) ≤ -(4 + 1 / (4 * shortChainExp d) : ℝ) := by
      have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
      have : (1 : ℝ) / (4 * shortChainExp d) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith
    have h5' : t ^ (5 : ℝ) = t ^ 5 := by exact_mod_cast Real.rpow_natCast t 5
    have h5 : t ^ (-(5 : ℝ)) = 1 / t ^ 5 := by
      rw [Real.rpow_neg ht.le, h5', one_div]
    have hts : t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ)) ≤ 1 / t ^ 5 := by
      rw [← h5]; exact Real.rpow_le_rpow_of_exponent_ge ht ht1 hexp5
    have hRle : (longRadius d t : ℝ) ≤ 2 * (1 / t ^ 5) :=
      (radius_bounds hd ht ht').1.2.trans (by linarith)
    have hM : (shortChainLen d : ℝ) * longRadius d t ≤ 2 * shortChainLen d / t ^ 5 :=
      calc (shortChainLen d : ℝ) * longRadius d t ≤ shortChainLen d * (2 * (1 / t ^ 5)) :=
            mul_le_mul_of_nonneg_left hRle (Nat.cast_nonneg _)
        _ = 2 * shortChainLen d / t ^ 5 := by ring
    linarith
  · push Not at hsmall
    have hm1 : (1 : ℝ) ≤ shortChainLen d := Nat.one_le_cast.2 (shortChainLen_pos d)
    have h1 : 1 / invCorrLength d p ≤ 2 := by
      rw [div_le_iff₀ hlam0]; linarith
    have h5le : t ^ 5 ≤ 1 := pow_le_one₀ ht.le ht1
    have h2 : (2 : ℝ) ≤ 2 * shortChainLen d / t ^ 5 := by
      rw [le_div_iff₀ hT]; linarith
    linarith

/-- **The scale of the subcritical phase from a short chain.** Let `t > 0` be a lower bound for the
links `τ_p(U i, U (i + 1))`, `i < m`. If `τ_p(U 0, U m) < c t ^ (m - ε)`, then
`2 + 1 / p + 1 / (1 - p) + 1 / λ(p) ≤ 1 / (c t ^ 5)`. -/
theorem fullSubcriticalScale_le_of_chain (hd : 2 ≤ d) (hp : 0 < p) (hpc : p < criticalBias d)
    (ht : 0 < t) (hmin : ∀ i < shortChainLen d, t ≤ twoPoint p (U i) (U (i + 1)))
    (hlt : twoPoint p (U 0) (U (shortChainLen d)) <
      (shortChainConst d : ℝ) * t ^ ((shortChainLen d : ℝ) - shortChainEps d)) :
    fullSubcriticalScale d p ≤ 1 / ((shortChainConst d : ℝ) * t ^ 5) := by
  have ht1 := le_one_of_chain hmin
  have hc0 := (shortChainConst_real_bounds hd).1
  have hK : (0 : ℝ) < 42 + 2 * (d : ℝ) + 2 * (shortChainLen d : ℝ) := by positivity
  have hT : 0 < t ^ 5 := pow_pos ht 5
  have hT_le_t : t ^ 5 ≤ t := calc
    t ^ 5 = t * t ^ 4 := by ring
    _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le ht1) ht.le
    _ = t := mul_one t
  have hbias := le_two_mul_bias_of_chain hd ht hmin hlt
  have hp0 : (0 : ℝ) < p := hp
  have h2 : (2 : ℝ) ≤ 2 / t ^ 5 := by
    rw [le_div_iff₀ hT]; linarith [pow_le_one₀ (n := 5) ht.le ht1]
  have hp' : 1 / (p : ℝ) ≤ 2 * d / t ^ 5 := by
    rw [div_le_div_iff₀ hp0 hT]; linarith
  have h1p : 1 / (1 - (p : ℝ)) ≤ 40 / t ^ 5 := by
    have h40 : (40 : ℝ) ≤ 40 / t ^ 5 := by
      rw [le_div_iff₀ hT]; linarith [pow_le_one₀ (n := 5) ht.le ht1]
    linarith [one_div_one_sub_le_forty hd hpc]
  have hinv := one_div_invCorrLength_le hd hp hpc ht hmin hlt
  have hsum : 2 + 1 / (p : ℝ) + 1 / (1 - (p : ℝ)) + 1 / invCorrLength d p ≤
      (42 + 2 * (d : ℝ) + 2 * (shortChainLen d : ℝ)) / t ^ 5 := by
    have e : (42 + 2 * (d : ℝ) + 2 * (shortChainLen d : ℝ)) / t ^ 5 =
        2 / t ^ 5 + 2 * (d : ℝ) / t ^ 5 + 40 / t ^ 5 + 2 * (shortChainLen d : ℝ) / t ^ 5 := by
      ring
    rw [e]
    linarith
  have hcK := (shortChainConst_le d).2.2.2.2
  have hKc : 42 + 2 * (d : ℝ) + 2 * (shortChainLen d : ℝ) ≤ 1 / (shortChainConst d : ℝ) := by
    rw [le_div_iff₀ hc0]
    linarith [(le_div_iff₀ hK).1 hcK]
  have hfin : (42 + 2 * (d : ℝ) + 2 * (shortChainLen d : ℝ)) / t ^ 5 ≤
      1 / ((shortChainConst d : ℝ) * t ^ 5) := by
    rw [← div_div]
    gcongr
  rw [fullSubcriticalScale_def]
  exact hsum.trans hfin

end Percolation.Lattice
