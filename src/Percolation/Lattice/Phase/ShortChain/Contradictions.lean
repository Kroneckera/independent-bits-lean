/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.ShortChain.Junction

/-!
# Chains with two long links, and chains with one

Outline: `GUIDE.md` §12.15a.

Two lower bounds for the two-point function of a sum of links `v` with `τ_p(0, v) ≥ t`. A link is
long if its norm exceeds the radius `Lattice.longRadius d t`, a negative power of `t`.

* `Lattice.le_twoPoint_add_of_long`: the sum of two long links has `τ_p ≥ c t ^ (2 - 1 / N)`, more
  than the trivial bound `t ^ 2`.
* `Lattice.le_twoPoint_sum_of_short`: if at most one of `m` links is long and `m` times the radius
  is below the correlation length, then the sum of all links has `τ_p ≥ c t ^ (m - 3 / 4)`.
-/

@[expose] public section

open Finset

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {x y : Site d} {t : ℝ}

/-- The radius `⌈t ^ (-(4 + 1 / (4 b)))⌉` above which a link of the chain is long. -/
noncomputable def longRadius (d : ℕ) (t : ℝ) : ℕ := ⌈t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))⌉₊

/-- The radius `⌈t ^ (-1 / (16 b (b + 3 d)))⌉` of the junction between two long links. -/
noncomputable def junctionRadius (d : ℕ) (t : ℝ) : ℕ :=
  ⌈t ^ (-(1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) : ℝ))⌉₊

/-- The ceiling of a real `x ≥ 1` lies between `x` and `2 x`. -/
private theorem le_ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    x ≤ ⌈x⌉₊ ∧ (⌈x⌉₊ : ℝ) ≤ 2 * x :=
  ⟨Nat.le_ceil x, by linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)]⟩

/-- The ceiling of a real `x > 1` is at least `2`. -/
private theorem two_le_ceil_of_one_lt {x : ℝ} (hx : 1 < x) : 2 ≤ ⌈x⌉₊ := by
  have h : 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hx)
  omega

/-- For `0 < t ≤ 1 / 80` and `e > 0`, the power `t ^ (-e)` exceeds `1`. -/
private theorem one_lt_rpow_neg_of_le {t e : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 80) (he : 0 < e) :
    1 < t ^ (-e) :=
  Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht (by linarith) (by linarith)

/-- For `0 < t ≤ 1 / 80` with `f - e ≥ 1`, the power `t ^ (-f)` is at least `80 t ^ (-e)`. -/
private theorem eighty_mul_rpow_neg_le {t e f : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 80)
    (hef : 1 ≤ f - e) : 80 * t ^ (-e) ≤ t ^ (-f) := by
  have h1 : t ^ (-f) = t ^ (-e) * t ^ (-(f - e)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have h2 : t ^ (-1 : ℝ) ≤ t ^ (-(f - e)) :=
    Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h2
  have h3 : (80 : ℝ) ≤ t⁻¹ := by
    rw [← one_div, le_div_iff₀ ht]; linarith
  have hpos : 0 < t ^ (-e) := Real.rpow_pos_of_pos ht _
  rw [h1]
  calc 80 * t ^ (-e) = t ^ (-e) * 80 := mul_comm _ _
    _ ≤ t ^ (-e) * t⁻¹ := mul_le_mul_of_nonneg_left h3 hpos.le
    _ ≤ t ^ (-e) * t ^ (-(f - e)) := mul_le_mul_of_nonneg_left h2 hpos.le

/-- The exponents `s = 4 + 1 / (4 b)` and `a = 1 / (16 b (b + 3 D))` differ by at least one. -/
private theorem one_le_longExp_sub {b D : ℝ} (hb : 4 ≤ b) (hD : 0 ≤ D) :
    1 ≤ (4 + 1 / (4 * b)) - 1 / (16 * b * (b + 3 * D)) := by
  have hb0 : 0 < b := by linarith
  have hbd : 4 ≤ b + 3 * D := by linarith
  have h1 : 0 ≤ 1 / (4 * b) := div_nonneg zero_le_one (by linarith)
  have h2 : 1 / (16 * b * (b + 3 * D)) ≤ 1 :=
    (div_le_one (mul_pos (mul_pos (by norm_num) hb0) (by linarith))).2 (by nlinarith)
  linarith

/-- The size of the two radii. -/
theorem radius_bounds (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1 / 80) :
    (t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ)) ≤ longRadius d t ∧
      longRadius d t ≤ 2 * t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))) ∧
    (t ^ (-(1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) : ℝ)) ≤ junctionRadius d t ∧
      junctionRadius d t ≤
        2 * t ^ (-(1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) : ℝ))) ∧
    2 ≤ junctionRadius d t ∧ 20 * junctionRadius d t ≤ longRadius d t := by
  have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsa := one_le_longExp_sub hb hD
  have hb0 : (0 : ℝ) < shortChainExp d := by linarith
  have hbd : (0 : ℝ) < shortChainExp d + 3 * d := by linarith
  have he : (0 : ℝ) < 1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) :=
    div_pos one_pos (mul_pos (mul_pos (by norm_num) hb0) hbd)
  have hf : (0 : ℝ) < 4 + 1 / (4 * shortChainExp d) := by
    have : (0 : ℝ) ≤ 1 / (4 * shortChainExp d) := div_nonneg zero_le_one (by linarith)
    linarith
  have hE := eighty_mul_rpow_neg_le ht ht' hsa
  have hAgt := one_lt_rpow_neg_of_le ht ht' he
  have hSgt := one_lt_rpow_neg_of_le ht ht' hf
  obtain ⟨hr1, hr2⟩ := le_ceil_le_two_mul hAgt.le
  obtain ⟨hR1, hR2⟩ := le_ceil_le_two_mul hSgt.le
  unfold longRadius junctionRadius
  refine ⟨⟨hR1, hR2⟩, ⟨hr1, hr2⟩, two_le_ceil_of_one_lt hAgt, ?_⟩
  have : (20 * (⌈t ^ (-(1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) : ℝ))⌉₊ : ℝ)) ≤
      (⌈t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))⌉₊ : ℝ) := by
    linarith
  exact_mod_cast this

/-- The constant `shortJunctionErr d * 2 ^ (b + 3 d) * shortGainRatio d` is at most half of
`shortJunctionBase d`. -/
private theorem err_mul_gainRatio_le (hd : 0 < d) :
    shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d) * shortGainRatio d ≤
      shortJunctionBase d / 2 := by
  have hE : 0 < shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d) :=
    mul_pos (shortJunctionErr_pos hd) (by positivity)
  have hE0 : shortJunctionErr d ≠ 0 := (shortJunctionErr_pos hd).ne'
  rw [shortGainRatio_def]
  calc shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d) *
        min (shortJunctionBase d / (2 * (shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d))))
          (1 / 2)
      ≤ shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d) *
        (shortJunctionBase d / (2 * (shortJunctionErr d * 2 ^ (shortChainExp d + 3 * d)))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hE.le
    _ = shortJunctionBase d / 2 := by field_simp

/-- The volume factor of the error term at a junction. -/
private theorem junctionRadius_pow_le (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1 / 80) :
    (junctionRadius d t : ℝ) ^ (shortChainExp d + 3 * d) ≤
      2 ^ (shortChainExp d + 3 * d) * t ^ (-(1 / (16 * (shortChainExp d : ℝ)))) := by
  have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb_ne : (shortChainExp d : ℝ) ≠ 0 := by linarith
  have hbd_ne : (shortChainExp d : ℝ) + 3 * d ≠ 0 := by linarith
  obtain ⟨-, ⟨-, hr⟩, -, -⟩ := radius_bounds hd ht ht'
  calc (junctionRadius d t : ℝ) ^ (shortChainExp d + 3 * d)
      ≤ (2 * t ^ (-(1 / (16 * shortChainExp d * (shortChainExp d + 3 * d)) : ℝ))) ^
          (shortChainExp d + 3 * d) := pow_le_pow_left₀ (Nat.cast_nonneg _) hr _
    _ = 2 ^ (shortChainExp d + 3 * d) * (t ^ (-(1 / (16 * shortChainExp d *
          (shortChainExp d + 3 * d)) : ℝ))) ^ (shortChainExp d + 3 * d) := mul_pow ..
    _ = 2 ^ (shortChainExp d + 3 * d) * t ^ (-(1 / (16 * (shortChainExp d : ℝ)))) := by
        rw [← Real.rpow_mul_natCast ht.le]
        congr 2
        push_cast
        field_simp

/-- The decay factor of the error term at a junction. -/
private theorem longRadius_rpow_le (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1 / 80) :
    (longRadius d t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ t ^ (2 + 1 / (8 * (shortChainExp d : ℝ))) := by
  have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
  have hb_ne : (shortChainExp d : ℝ) ≠ 0 := by linarith
  obtain ⟨⟨hR, -⟩, -, -, -⟩ := radius_bounds hd ht ht'
  calc (longRadius d t : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _) hR (by norm_num)
    _ = t ^ (2 + 1 / (8 * (shortChainExp d : ℝ))) := by
        rw [← Real.rpow_mul ht.le]
        congr 1
        field_simp
        ring

/-- The error term at a junction is at most half of the main term. -/
theorem junction_error_le_half (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1 / 80)
    (ht'' : t ≤ (shortGainRatio d : ℝ) ^ shortGainExp d) :
    (shortJunctionErr d : ℝ) * (junctionRadius d t : ℝ) ^ (shortChainExp d + 3 * d) *
        (longRadius d t : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      shortJunctionBase d / 2 * t ^ (2 - 1 / (shortGainExp d : ℝ)) := by
  have hd0 : 0 < d := by omega
  have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
  have hb0 : (0 : ℝ) < shortChainExp d := by linarith
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht1 : t ≤ 1 := by linarith
  have hE : (0 : ℝ) < shortJunctionErr d := Rat.cast_pos.2 (shortJunctionErr_pos hd0)
  have hG0 : (0 : ℝ) ≤ shortGainRatio d := Rat.cast_nonneg.2 (shortGainRatio_pos hd0).le
  have hEG : (shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d) * shortGainRatio d ≤
      (shortJunctionBase d : ℝ) / 2 := by
    have h := err_mul_gainRatio_le hd0
    exact_mod_cast h
  -- the bound `t ^ (1 / N) ≤ G`
  have hv : t ^ (1 / (shortGainExp d : ℝ)) ≤ shortGainRatio d := by
    have h := Real.rpow_le_rpow ht.le ht'' (by positivity : (0 : ℝ) ≤ 1 / (shortGainExp d : ℝ))
    rw [one_div] at h ⊢
    rwa [Real.pow_rpow_inv_natCast hG0 (shortGainExp_pos hd).ne'] at h
  have hu : t ^ (1 / (16 * (shortChainExp d : ℝ))) ≤ 1 :=
    Real.rpow_le_one ht.le ht1 (by positivity)
  have hr_pow := junctionRadius_pow_le hd ht ht'
  have hR_pow := longRadius_rpow_le hd ht ht'
  have hexp : t ^ (-(1 / (16 * (shortChainExp d : ℝ)))) *
      t ^ (2 + 1 / (8 * (shortChainExp d : ℝ))) =
      t ^ (2 - 1 / (shortGainExp d : ℝ)) * t ^ (1 / (16 * (shortChainExp d : ℝ))) *
        t ^ (1 / (shortGainExp d : ℝ)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hX : 0 ≤ t ^ (2 - 1 / (shortGainExp d : ℝ)) := Real.rpow_nonneg ht.le _
  have hEk : 0 ≤ (shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d) :=
    mul_nonneg hE.le (by positivity)
  have hXuv : t ^ (2 - 1 / (shortGainExp d : ℝ)) * t ^ (1 / (16 * (shortChainExp d : ℝ))) *
      t ^ (1 / (shortGainExp d : ℝ)) ≤ t ^ (2 - 1 / (shortGainExp d : ℝ)) * shortGainRatio d :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hX hu) (Real.rpow_nonneg ht.le _)).trans
      (mul_le_mul_of_nonneg_left hv hX)
  calc (shortJunctionErr d : ℝ) * (junctionRadius d t : ℝ) ^ (shortChainExp d + 3 * d) *
        (longRadius d t : ℝ) ^ (-(1 / 2 : ℝ))
      ≤ (shortJunctionErr d : ℝ) * (2 ^ (shortChainExp d + 3 * d) *
          t ^ (-(1 / (16 * (shortChainExp d : ℝ))))) * t ^ (2 + 1 / (8 * (shortChainExp d : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_pow hE.le) hR_pow
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg hE.le (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _)))
    _ = ((shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d)) *
          (t ^ (-(1 / (16 * (shortChainExp d : ℝ)))) * t ^ (2 + 1 / (8 * (shortChainExp d : ℝ)))) :=
        by ring
    _ = ((shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d)) *
          (t ^ (2 - 1 / (shortGainExp d : ℝ)) * t ^ (1 / (16 * (shortChainExp d : ℝ))) *
            t ^ (1 / (shortGainExp d : ℝ))) := by rw [hexp]
    _ ≤ ((shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d)) *
          (t ^ (2 - 1 / (shortGainExp d : ℝ)) * shortGainRatio d) :=
        mul_le_mul_of_nonneg_left hXuv hEk
    _ = ((shortJunctionErr d : ℝ) * 2 ^ (shortChainExp d + 3 * d) * shortGainRatio d) *
          t ^ (2 - 1 / (shortGainExp d : ℝ)) := by ring
    _ ≤ (shortJunctionBase d : ℝ) / 2 * t ^ (2 - 1 / (shortGainExp d : ℝ)) :=
        mul_le_mul_of_nonneg_right hEG hX

/-- The power `t ^ (2 - 1 / N)` is at most `t ^ 2 * r ^ (2 / A)` when `t ^ (-a) ≤ r` and
`2 a / A = 1 / N`. -/
private theorem rpow_two_sub_le_mul {t a A N r : ℝ} (ht : 0 < t) (hA : 0 < A)
    (hN : 2 * a / A = 1 / N) (hr : t ^ (-a) ≤ r) :
    t ^ (2 - 1 / N) ≤ t ^ (2 : ℕ) * r ^ (2 / A) := by
  have h1 : t ^ (-(1 / N)) = (t ^ (-a)) ^ (2 / A) := by
    rw [← Real.rpow_mul ht.le, ← hN]
    congr 1
    ring
  calc t ^ (2 - 1 / N) = t ^ (2 : ℕ) * t ^ (-(1 / N)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_ofNat, sub_eq_add_neg]
    _ = t ^ (2 : ℕ) * (t ^ (-a)) ^ (2 / A) := by rw [h1]
    _ ≤ t ^ (2 : ℕ) * r ^ (2 / A) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) hr (div_nonneg zero_le_two hA.le))
          (by positivity)

/-- **Two long links** gain a power of `t`. -/
theorem le_twoPoint_add_of_long (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (hpc : p < criticalBias d)
    (ht : 0 < t) (ht' : t ≤ 1 / 80) (ht'' : t ≤ (shortGainRatio d : ℝ) ^ shortGainExp d)
    (hlam : invCorrLength d p * longRadius d t ≤ 1) (hx : longRadius d t < supNorm x)
    (hy : longRadius d t < supNorm y) (htx : t ≤ twoPoint p 0 x) (hty : t ≤ twoPoint p 0 y) :
    shortJunctionBase d / 2 * t ^ (2 - 1 / (shortGainExp d : ℝ)) ≤ twoPoint p 0 (x + y) := by
  obtain ⟨-, ⟨hr1, -⟩, hr2, hRr⟩ := radius_bounds hd ht ht'
  have hgain := junction_gain hd hp hpc ht hr2 hRr hlam hx hy htx hty
  have herr := junction_error_le_half hd ht ht' ht''
  have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
  have hD : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb0 : (0 : ℝ) < shortChainExp d := by linarith
  have hbd : (0 : ℝ) < shortChainExp d + 3 * d := by linarith
  have hb_ne : (shortChainExp d : ℝ) ≠ 0 := hb0.ne'
  have hbd_ne : (shortChainExp d : ℝ) + 3 * d ≠ 0 := hbd.ne'
  have hA : (0 : ℝ) < armExp d := by exact_mod_cast armExp_pos d
  have hN : 2 * (1 / (16 * (shortChainExp d : ℝ) * (shortChainExp d + 3 * d))) / (armExp d : ℝ) =
      1 / (shortGainExp d : ℝ) := by
    rw [shortGainExp_def]
    push_cast
    field_simp
    ring
  have hmain := rpow_two_sub_le_mul ht hA hN hr1
  have hJ : (0 : ℝ) ≤ shortJunctionBase d := Rat.cast_nonneg.2 (shortJunctionBase_pos d).le
  have hmul := mul_le_mul_of_nonneg_left hmain hJ
  linarith

/-- The sup norm of a finite sum is at most the sum of the sup norms. -/
theorem supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Site d) :
    supNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, supNorm_zero, le_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- A site of sup norm at most `n`, with `1 + n ≤ 3 m t ^ (-s)`, is joined to `0` with probability
at least `shortLinkConst d * t ^ (4 b + 1 / 4)`. -/
private theorem shortLinkConst_mul_le_twoPoint (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (ht : 0 < t)
    {y : Site d} {n : ℕ} (hy : supNorm y ≤ n) (hlam : invCorrLength d p * n ≤ 1)
    (hn : 1 + (n : ℝ) ≤ 3 * shortChainLen d * t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))) :
    (shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) ≤ twoPoint p 0 y := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hmR : (0 : ℝ) < shortChainLen d := by exact_mod_cast shortChainLen_pos d
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (div_pos one_pos (by linarith)) hp
  have hbox := (connProbIn_box_two_mul_ge hd0 (unitInterval.coe_pos.1 hp0) hy hlam).trans
    ((network d).connProbIn_le_connProb (fun _ => p) (box d (2 * n)) 0 y)
  have hL : (shortLinkConst d : ℝ) = (shortBoxConst d : ℝ) /
      ((4 * (d : ℝ)) ^ d * (3 * (shortChainLen d : ℝ)) ^ shortChainExp d) := by
    rw [shortLinkConst_def]
    push_cast
    ring
  have hQpos : 0 < t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) := Real.rpow_pos_of_pos ht _
  have hb_ne : (shortChainExp d : ℝ) ≠ 0 := by
    have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
    exact (by linarith : (0 : ℝ) < shortChainExp d).ne'
  have hT : (t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))) ^ shortChainExp d =
      (t ^ (4 * (shortChainExp d : ℝ) + 1 / 4))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
    congr 1
    field_simp
  have hpow : (1 + (n : ℝ)) ^ shortChainExp d ≤
      (3 * (shortChainLen d : ℝ)) ^ shortChainExp d *
        (t ^ (4 * (shortChainExp d : ℝ) + 1 / 4))⁻¹ := by
    rw [← hT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn _
  have hX : (1 + (n : ℝ)) ^ shortChainExp d * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) ≤
      (3 * (shortChainLen d : ℝ)) ^ shortChainExp d := by
    calc (1 + (n : ℝ)) ^ shortChainExp d * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4)
        ≤ (3 * (shortChainLen d : ℝ)) ^ shortChainExp d *
            (t ^ (4 * (shortChainExp d : ℝ) + 1 / 4))⁻¹ *
              t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) :=
          mul_le_mul_of_nonneg_right hpow hQpos.le
      _ = (3 * (shortChainLen d : ℝ)) ^ shortChainExp d :=
          inv_mul_cancel_right₀ hQpos.ne' _
  have hK : 1 ≤ (p : ℝ) ^ d * (4 * (d : ℝ)) ^ d := by
    have h1 : (1 / (4 * (d : ℝ))) ^ d ≤ (p : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hp d
    have h2 : (1 / (4 * (d : ℝ))) ^ d * (4 * (d : ℝ)) ^ d = 1 := by
      rw [← mul_pow, one_div_mul_cancel (by linarith : (0 : ℝ) < 4 * d).ne', one_pow]
    calc (1 : ℝ) = (1 / (4 * (d : ℝ))) ^ d * (4 * (d : ℝ)) ^ d := h2.symm
      _ ≤ (p : ℝ) ^ d * (4 * (d : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hLQ : (shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) ≤
      (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (1 + (n : ℝ)) ^ shortChainExp d := by
    rw [hL, div_mul_eq_mul_div, div_le_div_iff₀
      (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _))
      (pow_pos (by positivity) _)]
    have hc : (0 : ℝ) ≤ shortBoxConst d := Rat.cast_nonneg.2 (shortBoxConst_pos hd0).le
    calc (shortBoxConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) *
          (1 + (n : ℝ)) ^ shortChainExp d
        = (shortBoxConst d : ℝ) * ((1 + (n : ℝ)) ^ shortChainExp d *
            t ^ (4 * (shortChainExp d : ℝ) + 1 / 4)) := by ring
      _ ≤ (shortBoxConst d : ℝ) * (3 * (shortChainLen d : ℝ)) ^ shortChainExp d :=
          mul_le_mul_of_nonneg_left hX hc
      _ = (shortBoxConst d : ℝ) * (3 * (shortChainLen d : ℝ)) ^ shortChainExp d * 1 := by ring
      _ ≤ (shortBoxConst d : ℝ) * (3 * (shortChainLen d : ℝ)) ^ shortChainExp d *
            ((p : ℝ) ^ d * (4 * (d : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left hK (mul_nonneg hc (by positivity))
      _ = (shortBoxConst d : ℝ) * (p : ℝ) ^ d *
            ((4 * (d : ℝ)) ^ d * (3 * (shortChainLen d : ℝ)) ^ shortChainExp d) := by ring
  exact hLQ.trans hbox

/-- **At most one long link**: the sum of the short links lies below the correlation length. -/
theorem le_twoPoint_sum_of_short (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (ht : 0 < t)
    (ht' : t ≤ 1 / 80) (hlam : invCorrLength d p * (shortChainLen d * longRadius d t : ℕ) ≤ 1)
    {v : ℕ → Site d} (hv : ∀ i < shortChainLen d, t ≤ twoPoint p 0 (v i)) {k : ℕ}
    (hk : k < shortChainLen d)
    (hshort : ∀ i < shortChainLen d, i ≠ k → supNorm (v i) ≤ longRadius d t) :
    (shortLinkConst d : ℝ) * t ^ (4 * shortChainExp d + 5 / 4 : ℝ) ≤
      twoPoint p 0 (∑ i ∈ range (shortChainLen d), v i) := by
  obtain ⟨⟨hR1, hR2⟩, -, -, -⟩ := radius_bounds hd ht ht'
  have hk' : k ∈ range (shortChainLen d) := mem_range.2 hk
  set y : Site d := ∑ i ∈ (range (shortChainLen d)).erase k, v i with hy_def
  have hy : supNorm y ≤ shortChainLen d * longRadius d t := by
    calc supNorm y ≤ ∑ i ∈ (range (shortChainLen d)).erase k, supNorm (v i) :=
          supNorm_sum_le _ _
      _ ≤ ∑ _i ∈ (range (shortChainLen d)).erase k, longRadius d t :=
          Finset.sum_le_sum fun i hi =>
            hshort i (mem_range.1 (mem_of_mem_erase hi)) (ne_of_mem_erase hi)
      _ = ((range (shortChainLen d)).erase k).card * longRadius d t := by
          rw [sum_const, smul_eq_mul]
      _ ≤ shortChainLen d * longRadius d t := Nat.mul_le_mul_right _ (by
          rw [card_erase_of_mem hk', card_range]
          omega)
  have hm1 : (1 : ℝ) ≤ shortChainLen d := by exact_mod_cast shortChainLen_pos d
  have hf : (0 : ℝ) < 4 + 1 / (4 * shortChainExp d) := by
    have hb : (4 : ℝ) ≤ shortChainExp d := by exact_mod_cast four_le_shortChainExp hd
    have : (0 : ℝ) ≤ 1 / (4 * shortChainExp d) := div_nonneg zero_le_one (by linarith)
    linarith
  have hT1 : 1 ≤ t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ)) :=
    (one_lt_rpow_neg_of_le ht ht' hf).le
  have hn : 1 + ((shortChainLen d * longRadius d t : ℕ) : ℝ) ≤
      3 * shortChainLen d * t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ)) := by
    have h1 : (shortChainLen d : ℝ) * longRadius d t ≤
        shortChainLen d * (2 * t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ))) :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    have h2 : 1 ≤ (shortChainLen d : ℝ) * t ^ (-(4 + 1 / (4 * shortChainExp d) : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hm1 hT1
    push_cast
    linarith
  have hlow := shortLinkConst_mul_le_twoPoint hd hp ht hy hlam hn
  have hsplit : ∑ i ∈ range (shortChainLen d), v i = v k + y :=
    (add_sum_erase _ v hk').symm
  rw [hsplit]
  have hexp : t ^ (4 * shortChainExp d + 5 / 4 : ℝ) =
      t * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4) := by
    rw [show (4 * (shortChainExp d : ℝ) + 5 / 4) = 1 + (4 * (shortChainExp d : ℝ) + 1 / 4) by ring,
      Real.rpow_add ht, Real.rpow_one]
  have hLnn : (0 : ℝ) ≤ shortLinkConst d := Rat.cast_nonneg.2 (shortLinkConst_pos (by omega)).le
  calc (shortLinkConst d : ℝ) * t ^ (4 * shortChainExp d + 5 / 4 : ℝ)
      = t * ((shortLinkConst d : ℝ) * t ^ (4 * (shortChainExp d : ℝ) + 1 / 4)) := by
        rw [hexp]; ring
    _ ≤ twoPoint p 0 (v k) * twoPoint p 0 y :=
        mul_le_mul (hv k hk) hlow (mul_nonneg hLnn (Real.rpow_nonneg ht.le _))
          (twoPoint_nonneg _ _ _)
    _ ≤ twoPoint p 0 (v k + y) := twoPoint_mul_le p _ _

end Percolation.Lattice
