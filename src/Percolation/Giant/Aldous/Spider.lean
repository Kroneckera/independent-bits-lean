/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.PathClocks

/-!
# Spiders: trees whose giant arrives at a random time

Outline: `GUIDE.md` §8.7. Source: *Monotone Functions of Independent Bits*, the chapter on Aldous'
conjecture.

The *spider* `spider n ν` is a tree with clocks. It has a hub, `n²` short legs of `n²` vertices, and
one long leg of `n³` vertices. The edges of `ν` short legs are fast (rate `4 log n`), those of the
other short legs are slow (rate `log n / 4`). The first edge of the long leg has the rate `1`, and
its other edges are fast. There are `N = n⁴ + n³ + 1` vertices.

* `spider_fraction_two_le`: the second largest cluster has at most the fraction `1 / n` of the
  vertices at all times, surely.
* `eventually_spider_meanFraction_le`, `eventually_le_spider_meanFraction`: as `n → ∞`, the mean
  fraction of the largest cluster tends to `0` at every time `t < 1 / 2` and to `1` at every time
  `t > 8`, uniformly in `ν`.
* `eventually_exists_le_variance_spider`: for every level `s ∈ (0, 1)` and every large `n` there is
  `ν ≤ n²` such that the time at which the largest cluster reaches the level `s` has a variance of
  at least `1 / 9`. Between the times `1` and `2` the clock of a single edge decides, and it rings
  before `1` with probability `1 - 1 / e` and after `2` with probability `1 / e²`.
-/

@[expose] public section

open Finset BernoulliCube MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

namespace Spider

/-- The rates of the edges of the spider: `4 log n` on the `ν` fast legs, `log n / 4` on the slow
legs, `1` on the first edge of the long leg and `4 log n` on its other edges. -/
noncomputable def rate (n ν : ℕ) (i : Fin ((n ^ 2) ^ 2 + n ^ 3)) : ℝ :=
  if PathTree.leg (n ^ 2) i < ν then 4 * Real.log n
  else if PathTree.leg (n ^ 2) i < n ^ 2 then Real.log n / 4
  else if (i : ℕ) = (n ^ 2) ^ 2 then 1 else 4 * Real.log n

section Rates

variable {n ν : ℕ} {i : Fin ((n ^ 2) ^ 2 + n ^ 3)}

/-- The rates are positive for `n ≥ 2`. -/
theorem rate_pos (hn : 1 < n) (ν : ℕ) (i : Fin ((n ^ 2) ^ 2 + n ^ 3)) : 0 < rate n ν i := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold rate
  split_ifs <;> positivity

private theorem leg_of_sq_le (h : (n ^ 2) ^ 2 ≤ (i : ℕ)) : PathTree.leg (n ^ 2) i = n ^ 2 := by
  have := PathTree.mem_legs.1 (PathTree.mem_legs_self_iff.2 h)
  omega

/-- The first edge of the long leg has the rate `1`. -/
theorem rate_of_eq_sq (hν : ν ≤ n ^ 2) (h : (i : ℕ) = (n ^ 2) ^ 2) : rate n ν i = 1 := by
  have := leg_of_sq_le h.ge
  have h₁ : ¬PathTree.leg (n ^ 2) i < ν := by omega
  have h₂ : ¬PathTree.leg (n ^ 2) i < n ^ 2 := by omega
  simp only [rate, h₁, h₂, ↓reduceIte]
  simp only [h, ↓reduceIte]

/-- The other edges of the long leg are fast. -/
theorem rate_of_sq_lt (hν : ν ≤ n ^ 2) (h : (n ^ 2) ^ 2 < (i : ℕ)) :
    rate n ν i = 4 * Real.log n := by
  have := leg_of_sq_le h.le
  have h₁ : ¬PathTree.leg (n ^ 2) i < ν := by omega
  have h₂ : ¬PathTree.leg (n ^ 2) i < n ^ 2 := by omega
  simp only [rate, h₁, h₂, h.ne', ↓reduceIte]

/-- The edges of the short legs have rates between `log n / 4` and `4 log n`. -/
theorem rate_mem_Icc (h : (i : ℕ) < (n ^ 2) ^ 2) :
    rate n ν i ∈ Set.Icc (Real.log n / 4) (4 * Real.log n) := by
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hleg : PathTree.leg (n ^ 2) i < n ^ 2 := (PathTree.leg_lt_iff le_rfl).2 (by rwa [← sq])
  unfold rate
  split_ifs
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩

end Rates

/-- A power of `n` as an exponential. -/
private theorem exp_log_mul {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Real.exp (Real.log n * c) = (n : ℝ) ^ c :=
  (Real.rpow_def_of_pos (Nat.cast_pos.2 hn) c).symm

private theorem tendsto_rpow_nat {c : ℝ} (hc : c < 0) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp tendsto_natCast_atTop_atTop
  rwa [neg_neg] at h

end Spider

/-- **The spider**: a hub with `n²` short legs of `n²` vertices, `ν` of them with fast edges and the
others with slow edges, and a long leg of `n³` vertices. The rates are those of `Spider.rate`. -/
noncomputable def spider (n ν : ℕ) (hn : 1 < n) : ClockGraph :=
  pathClocks (n ^ 2) (n ^ 3) (Spider.rate n ν) (Spider.rate_pos hn ν)

section Spider

variable {n ν : ℕ} {hn : 1 < n}

/-- The spider has `n⁴ + n³ + 1` vertices. -/
theorem numVertices_spider : (spider n ν hn).numVertices = n ^ 4 + n ^ 3 + 1 := by
  change (n ^ 2) ^ 2 + n ^ 3 + 1 = _
  ring

/-- The spider is a tree. -/
theorem cycleRank_spider (v : Fin (spider n ν hn).numVertices) :
    (spider n ν hn).graph.cycleRank v = 0 :=
  PathTree.cycleRank_eq_zero v

/-- **(a)** The second largest cluster of a spider has at most the fraction `1 / n` of the vertices,
at all times and whatever the clocks do. -/
theorem spider_fraction_two_le (t : ℝ) (ξ : Fin (spider n ν hn).numEdges → ℝ) :
    (spider n ν hn).fraction 2 t ξ ≤ 1 / n := by
  have hn₀ : (0 : ℝ) < n := by positivity
  refine (pathClocks_fraction_two_le (Nat.pow_le_pow_right (by omega) (by omega)) t ξ).trans ?_
  push_cast
  rw [div_le_div_iff₀ (by positivity) hn₀]
  nlinarith [pow_pos hn₀ 3]

/-- The mean curve of a spider at early times. -/
theorem spider_meanFraction_le {t : ℝ} (ht : 0 ≤ t) :
    (spider n ν hn).meanFraction t ≤ 3 / n + (n : ℝ) ^ (4 * t - 2) := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn.le
  have hpow : (n : ℝ) ^ (4 * t - 2) * (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * t) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    push_cast
    ring
  refine (pathClocks_meanFraction_le (Nat.pow_le_pow_right (by omega) (by omega))
    (fun j hj => (Spider.rate_mem_Icc hj).2) ht).trans ?_
  push_cast
  rw [show 4 * Real.log n * t = Real.log n * (4 * t) by ring,
    Spider.exp_log_mul (by omega) (4 * t)]
  have hP : 0 ≤ (n : ℝ) ^ (4 * t - 2) := by positivity
  calc (1 + (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * t) + 2 * n ^ 3) / ((n ^ 2) ^ 2 + n ^ 3 + 1)
      ≤ (1 + (n : ℝ) ^ 2 * (n : ℝ) ^ (4 * t) + 2 * n ^ 3) / n ^ 4 := by
        gcongr
        nlinarith [pow_pos hn₀ 3]
    _ ≤ (3 * n ^ 3 + (n : ℝ) ^ (4 * t - 2) * n ^ 4) / n ^ 4 := by
        rw [hpow]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [one_le_pow₀ hn₁ (n := 3)]
    _ = 3 / n + (n : ℝ) ^ (4 * t - 2) := by
        field_simp

/-- The mean curve of a spider at late times. -/
theorem one_sub_spider_meanFraction_le {t : ℝ} (ht : 0 ≤ t) :
    1 - (spider n ν hn).meanFraction t ≤ 1 / n + (n : ℝ) ^ (2 - t / 4) := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ) ^ (2 - t / 4) * (n : ℝ) ^ 4 = (n : ℝ) ^ 6 * (n : ℝ) ^ (-(t / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hn₀, ← Real.rpow_add hn₀]
    congr 1
    push_cast
    ring
  refine (one_sub_pathClocks_meanFraction_le (fun j hj => (Spider.rate_mem_Icc hj).1) ht).trans ?_
  push_cast
  rw [show -(Real.log n / 4 * t) = Real.log n * (-(t / 4)) by ring,
    Spider.exp_log_mul (by omega) (-(t / 4))]
  calc (((n : ℝ) ^ 2) ^ 3 * (n : ℝ) ^ (-(t / 4)) + n ^ 3) / ((n ^ 2) ^ 2 + n ^ 3 + 1)
      ≤ (((n : ℝ) ^ 2) ^ 3 * (n : ℝ) ^ (-(t / 4)) + n ^ 3) / n ^ 4 := by
        gcongr
        nlinarith [pow_pos hn₀ 3]
    _ = (n ^ 3 + (n : ℝ) ^ (2 - t / 4) * n ^ 4) / n ^ 4 := by
        rw [hpow]
        ring
    _ = 1 / n + (n : ℝ) ^ (2 - t / 4) := by
        field_simp

/-- **(b), early times.** At a time `t < 1 / 2` the mean fraction of the largest cluster of a spider
tends to `0`, uniformly in the number of fast legs. -/
theorem eventually_spider_meanFraction_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1 / 2) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 < n) (ν : ℕ),
      (spider n ν hn).meanFraction t ≤ ε := by
  have h : Tendsto (fun n : ℕ => 3 / (n : ℝ) + (n : ℝ) ^ (4 * t - 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat 3).add
      (Spider.tendsto_rpow_nat (c := 4 * t - 2) (by linarith))
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n h1 hn ν
  exact (spider_meanFraction_le ht₀).trans h1.le

/-- **(b), late times.** At a time `t > 8` the mean fraction of the largest cluster of a spider
tends to `1`, uniformly in the number of fast legs. -/
theorem eventually_le_spider_meanFraction {t : ℝ} (ht : 8 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 < n) (ν : ℕ), 1 - ε ≤ (spider n ν hn).meanFraction t := by
  have h : Tendsto (fun n : ℕ => 1 / (n : ℝ) + (n : ℝ) ^ (2 - t / 4)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat 1).add
      (Spider.tendsto_rpow_nat (c := 2 - t / 4) (by linarith))
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n h1 hn ν
  linarith [one_sub_spider_meanFraction_le (n := n) (ν := ν) (hn := hn) (t := t) (by linarith)]

end Spider

namespace Spider

/-! ### The probabilities of the good events -/

variable {n ν : ℕ}

/-- At the time `1` the fast legs are almost complete and the long leg is open, with probability at
least `1 - 1 / e - 9 / n`. -/
theorem le_bernProb_goodLow (hn : 1 < n) (hν : ν ≤ n ^ 2) :
    1 - Real.exp (-1) - 9 / n ≤ bernProb (fun i => 1 - Real.exp (-(rate n ν i * 1)))
      (PathTree.goodLow (n ^ 2) (n ^ 3) ν) := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hp : IsBias fun i => 1 - Real.exp (-(rate n ν i * 1)) :=
    isBias_rateBias fun i => mul_nonneg (rate_pos hn ν i).le zero_le_one
  have hq : Real.exp (-(4 * Real.log n)) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [Real.exp_neg, show 4 * Real.log n = Real.log ((n : ℝ) ^ 4) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  refine le_trans ?_ (PathTree.bernProb_goodLow_ge hp hν (by positivity)
    (q := Real.exp (-(4 * Real.log n))) (Real.exp_pos _).le fun j hj => by
      rw [sub_sub_cancel, rate, ite_eq_left hj, mul_one])
  have hsum : ∑ j ∈ PathTree.legs (n ^ 2) (n ^ 3) (n ^ 2) (n ^ 2 + 1),
      (1 - (1 - Real.exp (-(rate n ν j * 1)))) ≤ Real.exp (-1) + 1 / n := by
    set j₀ : Fin ((n ^ 2) ^ 2 + n ^ 3) := ⟨(n ^ 2) ^ 2, Nat.lt_add_of_pos_right (by positivity)⟩
    have hj₀ : j₀ ∈ PathTree.legs (n ^ 2) (n ^ 3) (n ^ 2) (n ^ 2 + 1) :=
      PathTree.mem_legs_self_iff.2 le_rfl
    rw [← add_sum_erase _ _ hj₀]
    gcongr
    · rw [sub_sub_cancel, rate_of_eq_sq hν rfl, one_mul]
    · calc _ ≤ ∑ _j ∈ (PathTree.legs (n ^ 2) (n ^ 3) (n ^ 2) (n ^ 2 + 1)).erase j₀,
              ((n : ℝ) ^ 4)⁻¹ := sum_le_sum fun j hj => by
              have h₁ := PathTree.mem_legs_self_iff.1 (mem_of_mem_erase hj)
              have h₂ : (j : ℕ) ≠ (n ^ 2) ^ 2 := fun h => ne_of_mem_erase hj (Fin.ext h)
              rw [sub_sub_cancel, rate_of_sq_lt hν (lt_of_le_of_ne h₁ h₂.symm), mul_one, hq]
        _ ≤ ∑ _j ∈ PathTree.legs (n ^ 2) (n ^ 3) (n ^ 2) (n ^ 2 + 1), ((n : ℝ) ^ 4)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = (n ^ 3 : ℕ) * ((n : ℝ) ^ 4)⁻¹ := by
            rw [sum_const, nsmul_eq_mul]
            congr 2
            rw [show PathTree.legs (n ^ 2) (n ^ 3) (n ^ 2) (n ^ 2 + 1) =
                ({j | (n ^ 2) ^ 2 ≤ (j : ℕ)} : Finset (Fin ((n ^ 2) ^ 2 + n ^ 3))) by
              ext j
              simp only [PathTree.mem_legs_self_iff, mem_filter, mem_univ, true_and],
              PathTree.card_filter_sq_le]
        _ = 1 / n := by
            push_cast
            field_simp
  have h8 : 8 * (((n ^ 2 : ℕ) : ℝ)) ^ 3 * Real.exp (-(4 * Real.log n)) / ((n ^ 3 : ℕ) : ℝ) =
      8 / n := by
    rw [hq]
    push_cast
    field_simp
  rw [h8, show (9 : ℝ) / n = 1 / n + 8 / n by ring]
  linarith

/-- At the time `2` the slow legs are almost empty and the first edge of the long leg is closed,
with probability at least `1 / e² - 8 / √n`. -/
theorem le_bernProb_goodHigh (hn : 1 < n) (hν : ν ≤ n ^ 2) :
    Real.exp (-2) - 8 * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤
      bernProb (fun i => 1 - Real.exp (-(rate n ν i * 2)))
        (PathTree.goodHigh (n ^ 2) (n ^ 3) ν) := by
  have hn₀ : (0 : ℝ) < n := by positivity
  have hp : IsBias fun i => 1 - Real.exp (-(rate n ν i * 2)) :=
    isBias_rateBias fun i => mul_nonneg (rate_pos hn ν i).le two_pos.le
  have h := PathTree.bernProb_goodHigh_ge hp (A := ν) (by positivity : 0 < n ^ 3)
    (p₀ := 1 - Real.exp (-(Real.log n / 4 * 2)))
    (by linarith [Real.exp_pos (-(Real.log n / 4 * 2))])
    (fun j h₁ h₂ => by rw [rate, ite_eq_right h₁.not_gt, ite_eq_left h₂])
    ⟨(n ^ 2) ^ 2, Nat.lt_add_of_pos_right (by positivity)⟩ rfl
  refine le_trans (le_of_eq ?_) h
  rw [sub_sub_cancel, sub_sub_cancel, rate_of_eq_sq hν rfl, one_mul,
    show -(Real.log n / 4 * 2) = Real.log n * (-(1 / 2)) by ring, exp_log_mul (by omega)]
  congr 1
  have h1 : (n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_add hn₀, ← Real.rpow_neg_one]
    norm_num
  have h2 : 0 < (n : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  push_cast
  rw [eq_div_iff (by positivity)]
  calc 8 * (n : ℝ) ^ (-(1 / 2) : ℝ) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ 3)
      = 8 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ)) * (n : ℝ) ^ 3 := by ring
    _ = 8 * (n : ℝ) ^ 2 := by
        rw [h1]
        field_simp

/-- **Tuning.** For every level `s ∈ (0, 1)` and all large `n` there is a number `ν` of fast legs
such that `s N - (1 + ν n²)` lies between `n³ / 2` and `3 n³ / 4`; moreover `n³ < s N`. -/
theorem eventually_exists_tuned {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 < s * ((n : ℝ) ^ 4 + n ^ 3 + 1) ∧ ∃ ν ≤ n ^ 2,
      (n : ℝ) ^ 3 / 2 ≤ s * ((n : ℝ) ^ 4 + n ^ 3 + 1) - (1 + ν * n ^ 2) ∧
        s * ((n : ℝ) ^ 4 + n ^ 3 + 1) - (1 + ν * n ^ 2) ≤ 3 * n ^ 3 / 4 := by
  obtain ⟨hs₀, hs₁⟩ := hs
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / s),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (1 - s)), eventually_ge_atTop 4]
    with n h1 h2 h4
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast h4
  have hn₀ : (0 : ℝ) < n := by linarith
  have h1' : 2 ≤ s * n := by rwa [div_le_iff₀' hs₀] at h1
  have h2' : 1 ≤ (1 - s) * n := by rwa [div_le_iff₀' (sub_pos.2 hs₁)] at h2
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn₀ 3
  have e4 : (n : ℝ) ^ 4 = n * n ^ 3 := by ring
  have e3 : (n : ℝ) ^ 3 = n * n ^ 2 := by ring
  have hs4 : 2 * (n : ℝ) ^ 3 ≤ s * (n : ℝ) ^ 4 := by
    rw [e4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1' hn3.le
  have hs4' : (n : ℝ) ^ 3 ≤ (1 - s) * (n : ℝ) ^ 4 := by
    rw [e4, ← mul_assoc]
    exact le_mul_of_one_le_left hn3.le h2'
  have hn31 : (4 : ℝ) ≤ (n : ℝ) ^ 3 := hn4.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hsn3 : 0 ≤ s * (n : ℝ) ^ 3 := by positivity
  have hsn3' : s * (n : ℝ) ^ 3 ≤ 1 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hs₁.le hn3.le
  obtain ⟨x, hx⟩ : ∃ x, x = s * ((n : ℝ) ^ 4 + n ^ 3 + 1) - 1 - n ^ 3 / 2 := ⟨_, rfl⟩
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : x ≤ (n : ℝ) ^ 4 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hF₁ : (⌊x / n ^ 2⌋₊ : ℝ) * n ^ 2 ≤ x :=
    (le_div_iff₀ hn2).1 (Nat.floor_le (div_nonneg hx₀ hn2.le))
  have hF₂ : x < (⌊x / n ^ 2⌋₊ + 1) * (n : ℝ) ^ 2 :=
    (div_lt_iff₀ hn2).1 (Nat.lt_floor_add_one _)
  have hn23 : (n : ℝ) ^ 2 ≤ n ^ 3 / 4 := by
    rw [e3]
    linarith [mul_le_mul_of_nonneg_right hn4 hn2.le]
  refine ⟨by linarith, ⌊x / n ^ 2⌋₊, ?_, by linarith, by linarith⟩
  have : (⌊x / n ^ 2⌋₊ : ℝ) * n ^ 2 ≤ n ^ 2 * n ^ 2 := hF₁.trans (hx₁.trans_eq (by ring))
  exact_mod_cast le_of_mul_le_mul_right this hn2

/-- `(1 - 1 / e) / e² > (1 / 9) (1 - 1 / e + 1 / e²)`: the bound of two tails for a clock that rings
before the time `1` or after the time `2`. -/
theorem one_div_nine_lt : 1 / 9 < (1 - Real.exp (-1)) * Real.exp (-2) /
    (1 - Real.exp (-1) + Real.exp (-2)) := by
  have hx : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hx' : 0.36787944116 < Real.exp (-1) := Real.exp_neg_one_gt_d9
  have he : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [he, lt_div_iff₀ (by nlinarith)]
  nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 hx')]

end Spider

open Spider in
/-- **(c)** For every level `s ∈ (0, 1)` and every large `n` there is a spider whose largest cluster
reaches the level `s` at an unpredictable time: with a suitable number `ν ≤ n²` of fast legs the
variance of the hitting time is at least `1 / 9`. -/
theorem eventually_exists_le_variance_spider {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 1 < n, ∃ ν ≤ n ^ 2,
      1 / 9 ≤ Var[(spider n ν hn).hittingTime s; (spider n ν hn).law] := by
  have hc₁ : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hc₂ : 0 < Real.exp (-2) := Real.exp_pos _
  let q₁ : ℕ → ℝ := fun n => 1 - Real.exp (-1) - 9 / n
  let q₂ : ℕ → ℝ := fun n => Real.exp (-2) - 8 * (n : ℝ) ^ (-(1 / 2) : ℝ)
  have hq₁ : Tendsto q₁ atTop (𝓝 (1 - Real.exp (-1))) := by
    simpa using (tendsto_const_nhds (x := 1 - Real.exp (-1))).sub
      (tendsto_const_div_atTop_nhds_zero_nat 9)
  have hq₂ : Tendsto q₂ atTop (𝓝 (Real.exp (-2))) := by
    have h := (tendsto_const_nhds (x := Real.exp (-2))).sub
      ((tendsto_rpow_nat (c := -(1 / 2)) (by norm_num)).const_mul 8)
    rwa [mul_zero, sub_zero] at h
  have hlim : Tendsto (fun n => q₁ n * q₂ n / (q₁ n + q₂ n)) atTop
      (𝓝 ((1 - Real.exp (-1)) * Real.exp (-2) / (1 - Real.exp (-1) + Real.exp (-2)))) :=
    (hq₁.mul hq₂).div (hq₁.add hq₂) (by positivity)
  filter_upwards [eventually_exists_tuned hs, hlim.eventually (lt_mem_nhds one_div_nine_lt),
    hq₁.eventually (lt_mem_nhds hc₁), hq₂.eventually (lt_mem_nhds hc₂)]
    with n ⟨hk, ν, hν, hlo, hhi⟩ hv h₁ h₂ hn
  refine ⟨ν, hν, ?_⟩
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hN : (((n ^ 2 : ℕ) : ℝ)) ^ 2 + ((n ^ 3 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 4 + n ^ 3 + 1 := by
    push_cast
    ring
  have key := sq_sub_mul_mul_le_variance_pathClocks (hr := rate_pos hn ν) (s := s)
    (Nat.pow_le_pow_right (by omega) (by omega)) hν hs.2.le (by rw [hN]; push_cast; linarith)
    (by rw [hN]; push_cast; linarith) (by rw [hN]; push_cast; linarith) zero_le_one one_le_two
    h₁.le h₂.le (le_bernProb_goodLow hn hν) (le_bernProb_goodHigh hn hν)
  refine hv.le.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have e : ((2 : ℝ) - 1) ^ 2 * (q₁ n * q₂ n) = q₁ n * q₂ n := by ring
  exact (e.symm.le.trans key).trans_eq (mul_comm _ _)

end Percolation
