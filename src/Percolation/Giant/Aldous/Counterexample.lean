/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.Parameters
public import Percolation.Giant.Aldous.PathClocks
public import Percolation.Tools.Probability.VarianceTwoTails

/-!
# Counterexamples to Aldous's Conjecture 3.2

Outline: `GUIDE.md` §8.7; mathematical source: catalog Theorem 5.6
(`docs/05-giant-component-concentration-and-aldous.md`), the flat-level counterexample.

The tree `aldousTree ℓ A` (`G_{ℓ,A}`) is the path tree `pathTree ℓ k` with `k = ℓ (⌊√ℓ⌋ + 1)`
(`AldousTree.specialLength`) and the rates `2 log ℓ` on `A` core legs, `log ℓ / 6` on the other
legs of length `ℓ`, `1` on the first edge of the special leg and `ℓ` on its other edges. It has
`N = ℓ² + k + 1` vertices.

* `AldousTree.fraction_two_le`: the second largest cluster has at most `k` vertices at all times,
  surely, and `k / N → 0`.
* `AldousTree.meanFraction_le`, `AldousTree.one_sub_meanFraction_le`: the mean curve tends to `0`
  before the time `1 / 2` and to `1` after the time `6`. Hence every sequence `G_{ℓ_n, A_n}` with
  `ℓ_n → ∞` satisfies the hypotheses of the conjecture (`AldousTree.isAldousSequence`).
* `AldousTree.variance_ge`: if the level `s` is tuned (`AldousTree.IsTuned`), the first edge of
  the special leg decides whether `T(s) ≤ 1` or `T(s) > 3 / 2`, so
  `Var T(s) ≥ (1/4) q₁ q₂ / (q₁ + q₂)` with `q₁ → 1 - e⁻¹` and `q₂ → e^{-3/2}`; the limit
  `c₀ ≈ 0.0412` exceeds `1 / 25` (`Percolation.Giant.Aldous.Parameters`). Every level
  `s ∈ (0, 1)` is tuned for large `ℓ` (`AldousTree.eventually_isTuned`).
* `exists_aldous_counterexample`: for every level a sequence of trees on which the variance of the
  hitting time stays at least `1 / 25`; `exists_aldous_counterexample_all_levels`: one sequence,
  running through all pairs `A ≤ ℓ`, that fails at all levels at once.

The estimates for the path tree with arbitrary clocks are in `Percolation.Giant.Aldous.PathClocks`.
-/

@[expose] public section

open Finset BernoulliCube MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

namespace AldousTree

/-- The rates of the edges of `G_{ℓ,A}`: `2 log ℓ` on the `A` core legs, `log ℓ / 6` on the other
legs of length `ℓ`, `1` on the first edge of the special leg and `ℓ` on its other edges. -/
noncomputable def rate (ℓ A : ℕ) (i : Fin (ℓ ^ 2 + specialLength ℓ)) : ℝ :=
  if PathTree.leg ℓ i < A then 2 * Real.log ℓ
  else if PathTree.leg ℓ i < ℓ then Real.log ℓ / 6
  else if (i : ℕ) = ℓ ^ 2 then 1 else ℓ

/-- The rates are positive for `ℓ ≥ 2`. -/
theorem rate_pos {ℓ : ℕ} (hℓ : 1 < ℓ) (A : ℕ) (i : Fin (ℓ ^ 2 + specialLength ℓ)) :
    0 < rate ℓ A i := by
  have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast hℓ)
  unfold rate
  split_ifs
  · positivity
  · positivity
  · exact one_pos
  · positivity

section Rates

variable {ℓ A : ℕ} {i : Fin (ℓ ^ 2 + specialLength ℓ)}

/-- The edges of the core legs have the rate `2 log ℓ`. -/
theorem rate_of_leg_lt (h : PathTree.leg ℓ i < A) : rate ℓ A i = 2 * Real.log ℓ := by
  simp only [rate, h, ↓reduceIte]

/-- The edges of the dust legs have the rate `log ℓ / 6`. -/
theorem rate_of_mem_legs (h : i ∈ PathTree.legs ℓ (specialLength ℓ) A ℓ) :
    rate ℓ A i = Real.log ℓ / 6 := by
  rw [PathTree.mem_legs] at h
  simp only [rate, not_lt.2 h.1, h.2, ↓reduceIte]

private theorem leg_of_sq_le (h : ℓ ^ 2 ≤ (i : ℕ)) : PathTree.leg ℓ i = ℓ := by
  have := PathTree.mem_legs.1 (PathTree.mem_legs_self_iff.2 h)
  omega

/-- The first edge of the special leg has the rate `1`. -/
theorem rate_of_eq_sq (hA : A ≤ ℓ) (h : (i : ℕ) = ℓ ^ 2) : rate ℓ A i = 1 := by
  have := leg_of_sq_le h.ge
  have h₁ : ¬PathTree.leg ℓ i < A := by omega
  have h₂ : ¬PathTree.leg ℓ i < ℓ := by omega
  simp only [rate, h₁, h₂, ↓reduceIte]
  simp only [h, ↓reduceIte]

/-- The other edges of the special leg have the rate `ℓ`. -/
theorem rate_of_sq_lt (hA : A ≤ ℓ) (h : ℓ ^ 2 < (i : ℕ)) : rate ℓ A i = ℓ := by
  have := leg_of_sq_le h.le
  have h₁ : ¬PathTree.leg ℓ i < A := by omega
  have h₂ : ¬PathTree.leg ℓ i < ℓ := by omega
  simp only [rate, h₁, h₂, h.ne', ↓reduceIte]

/-- The edges of the legs of length `ℓ` have rates between `log ℓ / 6` and `2 log ℓ`. -/
theorem rate_mem_Icc (h : (i : ℕ) < ℓ ^ 2) :
    rate ℓ A i ∈ Set.Icc (Real.log ℓ / 6) (2 * Real.log ℓ) := by
  have hlog : 0 ≤ Real.log ℓ := Real.log_natCast_nonneg ℓ
  have hleg : PathTree.leg ℓ i < ℓ := (PathTree.leg_lt_iff le_rfl).2 (by rwa [← sq])
  unfold rate
  split_ifs
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩

end Rates

end AldousTree

open AldousTree in
/-- **The tree `G_{ℓ,A}`**: the path tree with `ℓ` legs of length `ℓ` and a special leg of length
`k = specialLength ℓ`, with the rates `AldousTree.rate ℓ A`. -/
noncomputable def aldousTree (ℓ A : ℕ) (hℓ : 1 < ℓ) : ClockGraph :=
  pathClocks ℓ (specialLength ℓ) (rate ℓ A) (rate_pos hℓ A)

namespace AldousTree

variable {ℓ A : ℕ} {hℓ : 1 < ℓ} {s : ℝ}

/-- At a tuned level the hub, `A` full legs and `7 / 8` of the special leg reach the level. -/
theorem IsTuned.le_add (hs : IsTuned s ℓ A) :
    s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) ≤ 1 + A * ℓ + 7 * specialLength ℓ / 8 := by
  linarith [hs.gap_le, (Nat.cast_nonneg (specialLength ℓ) : (0 : ℝ) ≤ specialLength ℓ)]

/-- At a tuned level the hub, `A` full legs and `1 / 8` of the special leg stay below the level. -/
theorem IsTuned.add_lt (hs : IsTuned s ℓ A) (hℓ : 0 < ℓ) :
    1 + A * ℓ + specialLength ℓ / 8 < s * ((ℓ : ℝ) ^ 2 + specialLength ℓ + 1) := by
  have hk : (0 : ℝ) < specialLength ℓ := by exact_mod_cast Nat.mul_pos hℓ (Nat.succ_pos _)
  linarith [hs.le_gap]

/-- **The second largest cluster is small, surely.** -/
theorem fraction_two_le (t : ℝ) (ξ : Fin (ℓ ^ 2 + specialLength ℓ) → ℝ) :
    (aldousTree ℓ A hℓ).fraction 2 t ξ ≤ secondBound ℓ :=
  pathClocks_fraction_two_le (le_specialLength ℓ) t ξ

/-- **The mean curve at early times.** -/
theorem meanFraction_le {t : ℝ} (ht : 0 ≤ t) :
    (aldousTree ℓ A hℓ).meanFraction t ≤ earlyBound t ℓ :=
  pathClocks_meanFraction_le (le_specialLength ℓ) (fun _ hj => (rate_mem_Icc hj).2) ht

/-- **The mean curve at late times.** -/
theorem one_sub_meanFraction_le {t : ℝ} (ht : 0 ≤ t) :
    1 - (aldousTree ℓ A hℓ).meanFraction t ≤ lateBound t ℓ :=
  one_sub_pathClocks_meanFraction_le (fun _ hj => (rate_mem_Icc hj).1) ht

/-- The early good event at time `1` has probability at least `probLow ℓ`. -/
theorem probLow_le_bernProb (hℓ : 1 < ℓ) (hA : A ≤ ℓ) :
    probLow ℓ ≤ bernProb (fun i => 1 - Real.exp (-(rate ℓ A i * 1)))
      (PathTree.goodLow ℓ (specialLength ℓ) A) := by
  have hℓ₀ : (0 : ℝ) < ℓ := by positivity
  have hk : 0 < specialLength ℓ := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hk' : (0 : ℝ) < specialLength ℓ := Nat.cast_pos.2 hk
  have hp : IsBias fun i => 1 - Real.exp (-(rate ℓ A i * 1)) :=
    isBias_rateBias fun i => mul_nonneg (rate_pos hℓ A i).le zero_le_one
  refine le_trans ?_ (PathTree.bernProb_goodLow_ge hp hA hk (Real.exp_pos _).le fun j hj => by
    rw [sub_sub_cancel, rate_of_leg_lt hj])
  have hq : (ℓ : ℝ) ^ 3 * Real.exp (-(2 * Real.log ℓ * 1)) = ℓ := by
    rw [mul_one, Real.exp_neg, show 2 * Real.log ℓ = Real.log ((ℓ : ℝ) ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    field_simp
  have hsum : ∑ j ∈ PathTree.legs ℓ (specialLength ℓ) ℓ (ℓ + 1),
      (1 - (1 - Real.exp (-(rate ℓ A j * 1)))) ≤
        Real.exp (-1) + specialLength ℓ * Real.exp (-ℓ) := by
    set j₀ : Fin (ℓ ^ 2 + specialLength ℓ) := ⟨ℓ ^ 2, by omega⟩
    have hj₀ : j₀ ∈ PathTree.legs ℓ (specialLength ℓ) ℓ (ℓ + 1) :=
      PathTree.mem_legs_self_iff.2 le_rfl
    rw [← add_sum_erase _ _ hj₀]
    gcongr
    · rw [sub_sub_cancel, rate_of_eq_sq hA rfl, one_mul]
    · calc _ ≤ ∑ _j ∈ (PathTree.legs ℓ (specialLength ℓ) ℓ (ℓ + 1)).erase j₀, Real.exp (-ℓ) :=
            sum_le_sum fun j hj => by
              have h₁ := PathTree.mem_legs_self_iff.1 (mem_of_mem_erase hj)
              have h₂ : (j : ℕ) ≠ ℓ ^ 2 := fun h => ne_of_mem_erase hj (Fin.ext h)
              rw [sub_sub_cancel, rate_of_sq_lt hA (lt_of_le_of_ne h₁ h₂.symm), mul_one]
        _ ≤ ∑ _j ∈ PathTree.legs ℓ (specialLength ℓ) ℓ (ℓ + 1), Real.exp (-ℓ) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => (Real.exp_pos _).le
        _ = specialLength ℓ * Real.exp (-ℓ) := by
            rw [sum_const, nsmul_eq_mul]
            congr 2
            rw [show PathTree.legs ℓ (specialLength ℓ) ℓ (ℓ + 1) =
                ({j | ℓ ^ 2 ≤ (j : ℕ)} : Finset (Fin (ℓ ^ 2 + specialLength ℓ))) by
              ext j
              simp only [PathTree.mem_legs_self_iff, mem_filter, mem_univ, true_and],
              PathTree.card_filter_sq_le]
  rw [probLow, mul_assoc, hq]
  linarith

/-- The late good event at time `3 / 2` has probability at least `probHigh ℓ`. -/
theorem probHigh_le_bernProb (hℓ : 1 < ℓ) (hA : A ≤ ℓ) :
    probHigh ℓ ≤ bernProb (fun i => 1 - Real.exp (-(rate ℓ A i * (3 / 2))))
      (PathTree.goodHigh ℓ (specialLength ℓ) A) := by
  have hk : 0 < specialLength ℓ := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hp : IsBias fun i => 1 - Real.exp (-(rate ℓ A i * (3 / 2))) := isBias_rateBias fun i =>
    mul_nonneg (rate_pos hℓ A i).le (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have h := PathTree.bernProb_goodHigh_ge hp hk
    (p₀ := 1 - Real.exp (-(Real.log ℓ / 6 * (3 / 2))))
    (by linarith [Real.exp_pos (-(Real.log ℓ / 6 * (3 / 2)))])
    (fun j h₁ h₂ => by rw [rate_of_mem_legs (PathTree.mem_legs.2 ⟨h₁, h₂⟩)])
    ⟨ℓ ^ 2, by omega⟩ rfl
  have he : 8 * (ℓ : ℝ) / (Real.exp (-(Real.log ℓ / 4)) * specialLength ℓ) =
      8 * ℓ * Real.exp (Real.log ℓ / 4) / specialLength ℓ := by
    rw [Real.exp_neg]
    field_simp
  refine le_trans (le_of_eq ?_) h
  rw [probHigh, sub_sub_cancel, sub_sub_cancel, rate_of_eq_sq hA rfl, one_mul,
    show Real.log ℓ / 6 * (3 / 2) = Real.log ℓ / 4 by ring, he]

/-- At a tuned level, `T(s) ≤ 1` with probability at least `probLow ℓ`. -/
theorem probLow_le_measureReal (hs : IsTuned s ℓ A) :
    probLow ℓ ≤ (aldousTree ℓ A hℓ).law.real {ξ | (aldousTree ℓ A hℓ).hittingTime s ξ ≤ 1} :=
  (probLow_le_bernProb hℓ hs.le).trans
    (bernProb_goodLow_le_measureReal hs.le hs.le_add zero_le_one)

/-- At a tuned level `s ≤ 1`, `T(s) > 3 / 2` with probability at least `probHigh ℓ`. -/
theorem probHigh_le_measureReal (hs : IsTuned s ℓ A) (hs₁ : s ≤ 1) :
    probHigh ℓ ≤
      (aldousTree ℓ A hℓ).law.real {ξ | 3 / 2 < (aldousTree ℓ A hℓ).hittingTime s ξ} :=
  (probHigh_le_bernProb hℓ hs.le).trans <| bernProb_goodHigh_le_measureReal (le_specialLength ℓ)
    hs.le hs₁ hs.lt (hs.add_lt (Nat.zero_lt_of_lt hℓ)) (by norm_num)

/-- **The variance at a tuned level**, without division. -/
theorem variance_ge (hs : IsTuned s ℓ A) (hs₁ : s ≤ 1) (h₁ : 0 ≤ probLow ℓ)
    (h₂ : 0 ≤ probHigh ℓ) :
    probLow ℓ * probHigh ℓ / 4 ≤ (probLow ℓ + probHigh ℓ) *
      Var[(aldousTree ℓ A hℓ).hittingTime s; (aldousTree ℓ A hℓ).law] := by
  calc probLow ℓ * probHigh ℓ / 4 = (3 / 2 - 1) ^ 2 * (probLow ℓ * probHigh ℓ) := by ring
    _ ≤ _ := sq_sub_mul_mul_le_variance_pathClocks (le_specialLength ℓ) hs.le hs₁ hs.lt
        (hs.add_lt (Nat.zero_lt_of_lt hℓ)) hs.le_add zero_le_one (by norm_num) h₁ h₂
        (probLow_le_bernProb hℓ hs.le) (probHigh_le_bernProb hℓ hs.le)

/-- **Non-concentration at a tuned level**: for every `s ∈ (0, 1)` and all large `ℓ`, the
variance of the hitting time of `s` in `G_{ℓ, tunedCount s ℓ}` is at least `1 / 25`. -/
theorem eventually_variance_ge (hs : s ∈ Set.Ioo 0 1) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ hℓ : 1 < ℓ, 1 / 25 ≤
      Var[(aldousTree ℓ (tunedCount s ℓ) hℓ).hittingTime s;
        (aldousTree ℓ (tunedCount s ℓ) hℓ).law] := by
  have hc₁ : 0 < 1 - Real.exp (-1) := sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))
  have hc₂ : 0 < Real.exp (-(3 / 2)) := Real.exp_pos _
  have hlim : Tendsto (fun ℓ => probLow ℓ * probHigh ℓ / 4 / (probLow ℓ + probHigh ℓ)) atTop
      (𝓝 ((1 - Real.exp (-1)) * Real.exp (-(3 / 2)) / 4 /
        ((1 - Real.exp (-1)) + Real.exp (-(3 / 2))))) :=
    ((tendsto_probLow.mul tendsto_probHigh).div_const 4).div
      (tendsto_probLow.add tendsto_probHigh) (by positivity)
  filter_upwards [eventually_isTuned hs, hlim.eventually (lt_mem_nhds one_div_twentyFive_lt),
    tendsto_probLow.eventually (lt_mem_nhds hc₁), tendsto_probHigh.eventually (lt_mem_nhds hc₂)]
    with ℓ htu hv h₁ h₂ hℓ
  have := variance_ge (hℓ := hℓ) htu hs.2.le h₁.le h₂.le
  calc (1 : ℝ) / 25 ≤ probLow ℓ * probHigh ℓ / 4 / (probLow ℓ + probHigh ℓ) := hv.le
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith

/-! ### Sequences -/

/-- **Every sequence of trees `G_{ℓ,A}` with `ℓ → ∞` satisfies the hypotheses of Aldous's
conjecture.** -/
theorem isAldousSequence {ℓ A : ℕ → ℕ} (hℓ : ∀ n, 1 < ℓ n) (h : Tendsto ℓ atTop atTop) :
    IsAldousSequence fun n => aldousTree (ℓ n) (A n) (hℓ n) where
  tendsto_numVertices := tendsto_atTop_mono (fun n => by
      change ℓ n ≤ ℓ n ^ 2 + specialLength (ℓ n) + 1
      nlinarith) h
  tendsto_limsup := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    refine (Tendsto.limsup_eq ?_).symm
    exact squeeze_zero (fun n => (aldousTree (ℓ n) (A n) (hℓ n)).meanFraction_nonneg t)
      (fun n => meanFraction_le ht.1.le) ((tendsto_earlyBound ht.2).comp h)
  tendsto_liminf := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 6] with t ht
    refine (Tendsto.liminf_eq ?_).symm
    have hlate := (tendsto_lateBound ht).comp h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => 1 - lateBound t (ℓ n))
      (h := fun _ => 1) ?_ tendsto_const_nhds (fun n => ?_)
      (fun n => (aldousTree (ℓ n) (A n) (hℓ n)).meanFraction_le_one t)
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlate
    · have := one_sub_meanFraction_le (A := A n) (hℓ := hℓ n) (by linarith : (0 : ℝ) ≤ t)
      linarith
  tendsto_second ε hε := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_secondBound.comp h).eventually (gt_mem_nhds hε)] with n hn
    have : {ξ | ∃ t, 0 ≤ t ∧ ε ≤ (aldousTree (ℓ n) (A n) (hℓ n)).fraction 2 t ξ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ξ ⟨t, _, ht⟩ =>
        (ht.trans (fraction_two_le t ξ)).not_gt hn
    rw [this, measureReal_empty]

end AldousTree

open AldousTree in
/-- **Aldous's Conjecture 3.2 fails at every level**: for every `s ∈ (0, 1)` there is a sequence
of trees that satisfies all hypotheses of the conjecture, with second largest clusters that are
small with certainty, while the variance of the hitting time of `s` stays at least `1 / 25`. -/
theorem exists_aldous_counterexample {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
    ∃ A : ℕ → ClockGraph, IsAldousSequence A ∧ (∀ n v, (A n).graph.cycleRank v = 0) ∧
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n t ξ, (A n).fraction 2 t ξ ≤ η n) ∧
        ∀ᶠ n in atTop, 1 / 25 ≤ Var[(A n).hittingTime s; (A n).law] := by
  have hℓ : ∀ n : ℕ, 1 < n + 2 := fun n => by omega
  refine ⟨fun n => aldousTree (n + 2) (tunedCount s (n + 2)) (hℓ n),
    isAldousSequence hℓ (tendsto_add_atTop_nat 2), fun _ v => PathTree.cycleRank_eq_zero v,
    ⟨fun n => secondBound (n + 2), tendsto_secondBound.comp (tendsto_add_atTop_nat 2),
      fun _ t ξ => fraction_two_le t ξ⟩, ?_⟩
  exact ((tendsto_add_atTop_nat 2).eventually (eventually_variance_ge hs)).mono fun n h => h _

/-- Trees with equal parameters are equal. -/
theorem aldousTree_congr {ℓ ℓ' A A' : ℕ} (h : 1 < ℓ) (h' : 1 < ℓ') (hℓ : ℓ = ℓ') (hA : A = A') :
    aldousTree ℓ A h = aldousTree ℓ' A' h' := by
  subst hℓ hA
  rfl

open AldousTree in
/-- **One sequence of trees violates Aldous's Conjecture 3.2 at all levels at once**: the trees
`G_{ℓ,A}` with `ℓ = 16 + ⌊√n⌋` and `A = min (n - ⌊√n⌋²) ℓ` run through all pairs `A ≤ ℓ`, `ℓ ≥ 32`,
and the variance of the hitting time of every level `s ∈ (0, 1)` is at least `1 / 25` infinitely
often. -/
theorem exists_aldous_counterexample_all_levels :
    ∃ A : ℕ → ClockGraph, IsAldousSequence A ∧ (∀ n v, (A n).graph.cycleRank v = 0) ∧
      (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n t ξ, (A n).fraction 2 t ξ ≤ η n) ∧
        ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ n in atTop, 1 / 25 ≤ Var[(A n).hittingTime s; (A n).law] := by
  have hsqrt : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b ^ 2, fun n hn => by
      simpa [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hn⟩
  have hℓ : ∀ n : ℕ, 1 < Nat.sqrt n + 16 := fun n => by omega
  refine ⟨fun n => aldousTree (Nat.sqrt n + 16) (min (n - Nat.sqrt n ^ 2) (Nat.sqrt n + 16))
    (hℓ n), isAldousSequence hℓ ((tendsto_add_atTop_nat 16).comp hsqrt),
    fun _ v => PathTree.cycleRank_eq_zero v, ⟨fun n => secondBound (Nat.sqrt n + 16),
      tendsto_secondBound.comp ((tendsto_add_atTop_nat 16).comp hsqrt),
      fun _ t ξ => fraction_two_le t ξ⟩, fun s hs => ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 (eventually_variance_ge hs)
  refine frequently_atTop.2 fun N => ?_
  set m := max L N + 16 with hm
  have hA : tunedCount s (m + 16) ≤ m + 16 := min_le_right _ _
  have hsq : Nat.sqrt (m ^ 2 + tunedCount s (m + 16)) = m := by
    rw [sq]
    exact Nat.sqrt_add_eq m (by omega)
  refine ⟨m ^ 2 + tunedCount s (m + 16), by nlinarith [le_max_right L N], ?_⟩
  beta_reduce
  rw [aldousTree_congr _ (show 1 < m + 16 by omega) (by rw [hsq])
    (by rw [hsq, Nat.add_sub_cancel_left, min_eq_left hA])]
  exact hL (m + 16) (by omega) _

end Percolation

