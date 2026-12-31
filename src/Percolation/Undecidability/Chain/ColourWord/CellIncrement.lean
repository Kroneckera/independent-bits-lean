/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.ColourWord.CellCovariance
public import PosetLaws.Tools.Algebra.ProductEstimates

/-!
# Almost constant channels in a cell

See `GUIDE.md` §10. The global two-channel moment bounds the sum of the nonnegative
conditional covariances. At most one channel per cell can have a large increment. To
estimate a mixed product, remove small channels one at a time and use the mean of the last.
-/

@[expose] public section

namespace Percolation.BondChain.ColourWord

open Finset

variable {k n : ℕ}

/-- Uniform errors pass to an equal-weight average. -/
theorem mean_error (hk : 0 < k) {f g : Fin k → ℝ} {e : ℝ}
    (h : ∀ l, |f l - g l| ≤ e) :
    |(∑ l, f l) / (k : ℝ) - (∑ l, g l) / (k : ℝ)| ≤ e := by
  have hk' := (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hk', div_le_iff₀ hk']
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ e fun l _ => h l).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The total covariance controls the product of the increments in any one cell. -/
theorem inc_product_le {a : Fin k → Cell n} (hk : 0 < k) {m E : ℝ}
    (hmean : ∀ l i, |(a l).mean i - center l| ≤ m)
    {i j : Fin 4}
    (hp : |(∑ l, lawExp (a l).wt (fun p => (a l).v i p * (a l).v j p)) / (k : ℝ) -
        midpointMoment 2 (1 / k)| ≤ E) (l : Fin k) :
    (a l).inc i * (a l).inc j ≤ (k : ℝ) * (E + 2 * m) := by
  let f (r : Fin k) := lawExp (a r).wt (fun p => (a r).v i p * (a r).v j p)
  let g (r : Fin k) := (a r).mean i * (a r).mean j
  have h (r) : |g r - center r ^ 2| ≤ 2 * m := by
    rw [sq, two_mul]
    exact (abs_mul_sub_mul_le_of_abs_le_one
      ((abs_of_nonneg ((a r).mean_mem j).1).le.trans ((a r).mean_mem j).2)
      ((abs_of_nonneg (center_mem r).1).le.trans (center_mem r).2)).trans
        (add_le_add (hmean r i) (hmean r j))
  have hm := mean_error hk h
  unfold center at hm
  rw [mean_midpoint_pow hk (by decide : 2 ≤ 5)] at hm
  have he : ((∑ r, f r) - ∑ r, g r) / (k : ℝ) ≤ E + 2 * m := by
    rw [sub_div]
    unfold f
    linarith only [(abs_le.mp hp).2, (abs_le.mp hm).1]
  have hnn (r) : 0 ≤ f r - g r :=
    (mul_nonneg ((a r).inc_mem i).1 ((a r).inc_mem j).1).trans ((a r).inc_mul_le_cov i j)
  refine ((a l).inc_mul_le_cov i j).trans ((single_le_sum (f := fun r => f r - g r)
    (fun r _ => hnn r) (mem_univ l)).trans ?_)
  rw [sum_sub_distrib, mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp he

namespace Cell

variable {a : Cell n} {z e : ℝ}

/-- Local approximation conditions: all means are close and at most one channel varies. -/
structure Near (a : Cell n) (z e : ℝ) : Prop where
  /-- The reference value is in the unit interval. -/
  unit : z ∈ Set.Icc (0 : ℝ) 1
  /-- The tolerance is nonnegative. -/
  nn : 0 ≤ e
  /-- Every channel mean is close to the reference value. -/
  means : ∀ i, |a.mean i - z| ≤ e
  /-- Among two different channels at least one has small increment. -/
  pair : ∀ i j, i ≠ j → a.inc i ≤ e ∨ a.inc j ≤ e

/-- Small increment gives small absolute deviation from the reference value. -/
theorem Near.deviation (h : a.Near z e) {i} (hi : a.inc i ≤ e) :
    lawExp a.wt (fun p => |a.v i p - z|) ≤ 3 * e := by
  refine (lawExp_mono a.nn (fun p => abs_sub_le (a.v i p) (a.mean i) z)).trans ?_
  rw [avg_add, avg_const]
  linarith only [h.means i, a.mad_le i, hi]

/-- A product of channels with small increments is nearly constant in mean absolute value. -/
theorem Near.product_deviation (h : a.Near z e) {B : Finset (Fin 4)}
    (hb : ∀ i ∈ B, a.inc i ≤ e) :
    lawExp a.wt (fun p => |a.mixed B p - z ^ B.card|) ≤ 12 * e := by
  have pt (p) : |a.mixed B p - z ^ B.card| ≤ ∑ i ∈ B, |a.v i p - z| := by
    simpa only [mixed, prod_const] using B.abs_prod_sub_prod_le_of_mem_Icc
      (f := fun i => a.v i p) (g := fun _ => z) (fun i _ => a.mem i p) (fun _ _ => h.unit)
  refine (lawExp_mono a.nn pt).trans ?_
  rw [lawExp_apply]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (3 * e) (fun i hi => h.deviation (hb i hi))).trans ?_
  rw [nsmul_eq_mul]
  have hc : (B.card : ℝ) ≤ 4 := by exact_mod_cast (card_le_univ B).trans (Fintype.card_fin 4).le
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) h.nn)).trans_eq (by ring)

/-- No independence is needed to estimate a square-free mixed moment. -/
theorem Near.mixed_mean (h : a.Near z e) (B : Finset (Fin 4)) :
    |lawExp a.wt (a.mixed B) - z ^ B.card| ≤ 13 * e := by
  by_cases hs : ∀ i ∈ B, a.inc i ≤ e
  · have hd := abs_lawExp_le a.nn (fun p => a.mixed B p - z ^ B.card)
    rw [avg_sub, avg_const] at hd
    exact hd.trans ((h.product_deviation hs).trans (by linarith only [h.nn]))
  push Not at hs
  obtain ⟨i, hi, hbig⟩ := hs
  let D := B.erase i
  have hd := h.product_deviation (B := D) (fun j hj =>
    (h.pair j i (mem_erase.mp hj).1).resolve_right hbig.not_ge)
  have pt (p) : |a.mixed B p - a.v i p * z ^ D.card| ≤ |a.mixed D p - z ^ D.card| := by
    rw [show a.mixed B p = a.v i p * a.mixed D p from (mul_prod_erase B _ hi).symm,
      ← mul_sub, abs_mul, abs_of_nonneg (a.mem i p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (a.mem i p).2
  have hp := (abs_lawExp_le a.nn _).trans ((lawExp_mono a.nn pt).trans hd)
  rw [avg_sub, avg_mul_const] at hp
  have he : B.card = D.card + 1 := (card_erase_add_one hi).symm
  rw [he, pow_succ', ← sub_add_sub_cancel _ (a.mean i * z ^ D.card)]
  refine (abs_add_le ..).trans ((add_le_add hp ?_).trans_eq (show 12 * e + e = 13 * e by ring))
  rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg h.unit.1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h.unit.1 h.unit.2)).trans (h.means i)

/-- A weighted increment in one cell can be read with its weight frozen at the midpoint. -/
theorem Near.weighted (h : a.Near z e) (j : Fin 4) {B : Finset (Fin 4)} (hj : j ∉ B) :
    |lawExp a.wt (fun p => lawExp a.wt fun q => a.rise j p q * a.mixed B q) -
      a.inc j * z ^ B.card| ≤ 12 * e := by
  let F (p q) := a.rise j p q * (a.mixed B q - z ^ B.card)
  have hF : |lawExp a.wt (fun p => lawExp a.wt (F p))| ≤ 12 * e := by
    refine (abs_lawExp_le a.nn _).trans ?_
    by_cases hi : a.inc j ≤ e
    · have hp (p q) : |F p q| ≤ a.rise j p q := by
        unfold F; rw [abs_mul, abs_of_nonneg (a.rise_mem j p q).1]
        exact mul_le_of_le_one_right (a.rise_mem j p q).1 (abs_sub_le_iff.mpr
          ⟨(sub_le_self _ (pow_nonneg h.unit.1 _)).trans (a.mixed_mem B q).2,
            (sub_le_self _ (a.mixed_mem B q).1).trans (pow_le_one₀ h.unit.1 h.unit.2)⟩)
      exact (lawExp_mono a.nn fun p => (abs_lawExp_le a.nn _).trans
        (lawExp_mono a.nn (hp p))).trans (hi.trans (by linarith only [h.nn]))
    · have hs := h.product_deviation (B := B) fun i hiB =>
        (h.pair j i (fun he => hj (he ▸ hiB))).resolve_left hi
      refine a.avg_le fun p => (abs_lawExp_le a.nn _).trans ((lawExp_mono a.nn ?_).trans hs)
      intro q
      dsimp only [F]
      rw [abs_mul, abs_of_nonneg (a.rise_mem j p q).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (a.rise_mem j p q).2
  simpa only [F, mul_sub, avg_sub, avg_mul_const, inc] using hF

end Cell

end Percolation.BondChain.ColourWord
