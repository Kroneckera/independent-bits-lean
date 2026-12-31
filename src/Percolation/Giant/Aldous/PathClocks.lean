/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Aldous.PathTreeBernoulli
public import Percolation.Giant.Clocks
public import Percolation.Tools.Probability.VarianceTwoTails

/-!
# The path tree with clocks

Outline: `GUIDE.md` §8.7.

`pathClocks ℓ k rate` is the path tree `pathTree ℓ k` (`ℓ` legs of length `ℓ` and one leg of length
`k`, all attached to a hub) with clocks of arbitrary positive rates on the edges. It has
`N = ℓ² + k + 1` vertices. The estimates of `Giant/Aldous/PathTreeBernoulli` at a fixed time become
statements about the growing clusters:

* `pathClocks_fraction_two_le`: if `ℓ ≤ k`, the second largest cluster has at most `k` vertices at
  all times, surely;
* `pathClocks_meanFraction_le`, `one_sub_pathClocks_meanFraction_le`: bounds for the mean fraction
  of the largest cluster, from an upper and from a lower bound for the rates of the legs of length
  `ℓ`;
* `bernProb_goodLow_le_measureReal`, `bernProb_goodHigh_le_measureReal`: at a level `s` between the
  hub cluster without and with the long leg, the good events `PathTree.goodLow` at a time `t` and
  `PathTree.goodHigh` at a time `t` force `T(s) ≤ t` and `t < T(s)`;
* `sq_sub_mul_mul_le_variance_pathClocks`: so the variance of `T(s)` is at least
  `(t₂ - t₁)² q₁ q₂ / (q₁ + q₂)`, where `q₁`, `q₂` are the probabilities of the good events at two
  times `t₁ ≤ t₂`.
-/

@[expose] public section

open Finset BernoulliCube MeasureTheory ProbabilityTheory

namespace Percolation

variable {ℓ k : ℕ} {rate : Fin (ℓ ^ 2 + k) → ℝ}

/-- The path tree with `ℓ` legs of length `ℓ`, one leg of length `k`, and clocks with the rates
`rate`. -/
noncomputable def pathClocks (ℓ k : ℕ) (rate : Fin (ℓ ^ 2 + k) → ℝ) (hr : ∀ i, 0 < rate i) :
    ClockGraph where
  numVertices := ℓ ^ 2 + k + 1
  numEdges := ℓ ^ 2 + k
  graph := pathTree ℓ k
  isBond := PathTree.isBond
  conn_true := PathTree.conn_true
  rate := rate
  rate_pos := hr

variable {hr : ∀ i, 0 < rate i}

/-- The law of the clocks is a probability measure. -/
instance : IsProbabilityMeasure (pathClocks ℓ k rate hr).law :=
  isProbabilityMeasure_clockLaw hr

/-- The number of vertices as a real number. -/
theorem cast_numVertices_pathClocks :
    ((pathClocks ℓ k rate hr).numVertices : ℝ) = (ℓ : ℝ) ^ 2 + k + 1 := by
  simp [pathClocks]

/-- The fractions of the clusters are the masses of the path tree for the weight `1 / N`. -/
theorem pathClocks_fraction_eq (j : ℕ) (t : ℝ) (ξ : Fin (ℓ ^ 2 + k) → ℝ) :
    (pathClocks ℓ k rate hr).fraction j t ξ = ((pathTree ℓ k).conn (openBy ξ t)).nthMass
      (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) j := by
  change ((pathClocks ℓ k rate hr).graph.conn (openBy ξ t)).nthMass
    (fun _ => ((pathClocks ℓ k rate hr).numVertices : ℝ)⁻¹) j = _
  rw [cast_numVertices_pathClocks]
  rfl

/-- **The second largest cluster is small, surely**: it has at most `k` vertices. -/
theorem pathClocks_fraction_two_le (hℓk : ℓ ≤ k) (t : ℝ) (ξ : Fin (ℓ ^ 2 + k) → ℝ) :
    (pathClocks ℓ k rate hr).fraction 2 t ξ ≤ k / ((ℓ : ℝ) ^ 2 + k + 1) := by
  rw [pathClocks_fraction_eq, div_eq_mul_inv]
  exact PathTree.nthMass_two_le hℓk (by positivity) _

/-- The mean fraction of the largest cluster is a Bernoulli expectation. -/
theorem pathClocks_meanFraction_eq {t : ℝ} (ht : 0 ≤ t) :
    (pathClocks ℓ k rate hr).meanFraction t =
      bernExp (fun i => 1 - Real.exp (-(rate i * t))) fun ω =>
        ((pathTree ℓ k).conn ω).topMass (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1 := by
  refine Eq.trans ?_ (integral_comp_openBy (pathClocks ℓ k rate hr).rate_pos ht fun ω =>
    ((pathTree ℓ k).conn ω).topMass (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1)
  exact integral_congr_ae (.of_forall fun ξ =>
    (pathClocks_fraction_eq 1 t ξ).trans (Setoid.nthMass_one _ _))

/-- **The mean curve at early times**, if the legs of length `ℓ` have rates at most `R`. -/
theorem pathClocks_meanFraction_le (hℓk : ℓ ≤ k) {R : ℝ}
    (hR : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) < ℓ ^ 2 → rate j ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    (pathClocks ℓ k rate hr).meanFraction t ≤
      (1 + ℓ * Real.exp (R * t) + 2 * k) / ((ℓ : ℝ) ^ 2 + k + 1) := by
  rw [pathClocks_meanFraction_eq ht]
  have hp : IsBias fun i => 1 - Real.exp (-(rate i * t)) :=
    isBias_rateBias fun i => mul_nonneg (hr i).le ht
  refine (PathTree.bernExp_topMass_le hp hℓk (by positivity) (p₀ := 1 - Real.exp (-(R * t)))
    (by linarith [Real.exp_pos (-(R * t))]) fun j hj => ?_).trans_eq ?_
  · gcongr
    exact hR j hj
  · rw [sub_sub_cancel, div_eq_mul_inv ((ℓ : ℝ)), ← Real.exp_neg, neg_neg, inv_mul_eq_div]

/-- **The mean curve at late times**, if the legs of length `ℓ` have rates at least `R`. -/
theorem one_sub_pathClocks_meanFraction_le {R : ℝ}
    (hR : ∀ j : Fin (ℓ ^ 2 + k), (j : ℕ) < ℓ ^ 2 → R ≤ rate j) {t : ℝ} (ht : 0 ≤ t) :
    1 - (pathClocks ℓ k rate hr).meanFraction t ≤
      (ℓ ^ 3 * Real.exp (-(R * t)) + k) / ((ℓ : ℝ) ^ 2 + k + 1) := by
  rw [pathClocks_meanFraction_eq ht]
  have hp : IsBias fun i => 1 - Real.exp (-(rate i * t)) :=
    isBias_rateBias fun i => mul_nonneg (hr i).le ht
  refine PathTree.one_sub_bernExp_topMass_le hp (Real.exp_pos _).le fun j hj => ?_
  rw [sub_sub_cancel]
  gcongr
  exact hR j hj

variable {A : ℕ} {s : ℝ}

/-- **Early arrival.** Let the hub, `A` full legs, and `7 / 8` of the long leg reach the level `s`.
If the good event `PathTree.goodLow` holds at the time `t`, then `T(s) ≤ t`. -/
theorem bernProb_goodLow_le_measureReal (hA : A ≤ ℓ)
    (hs : s * ((ℓ : ℝ) ^ 2 + k + 1) ≤ 1 + A * ℓ + 7 * k / 8) {t : ℝ} (ht : 0 ≤ t) :
    bernProb (fun i => 1 - Real.exp (-(rate i * t))) (PathTree.goodLow ℓ k A) ≤
      (pathClocks ℓ k rate hr).law.real {ξ | (pathClocks ℓ k rate hr).hittingTime s ξ ≤ t} := by
  have hN : (0 : ℝ) < (ℓ : ℝ) ^ 2 + k + 1 := by positivity
  have hmass : ∀ ω ∈ PathTree.goodLow ℓ k A,
      s ≤ ((pathTree ℓ k).conn ω).topMass (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1 := fun ω hω => by
    refine le_trans ?_ ((PathTree.le_mass_zero_of_mem_goodLow hA hω (by positivity)).trans
      (Setoid.mass_le_topMass (by simp)))
    rwa [inv_mul_eq_div, le_div_iff₀ hN]
  calc _ = (pathClocks ℓ k rate hr).law.real {ξ | openBy ξ t ∈ PathTree.goodLow ℓ k A} :=
      (measureReal_openBy (pathClocks ℓ k rate hr).rate_pos ht _).symm
    _ ≤ _ := measureReal_mono fun ξ hξ => (pathClocks ℓ k rate hr).hittingTime_le ht <|
        (hmass _ hξ).trans_eq <| by
          rw [← Setoid.nthMass_one]
          exact (pathClocks_fraction_eq 1 t ξ).symm

/-- **Late arrival.** Let the level `s ≤ 1` be higher than the long leg, and higher than the hub
with `A` full legs and `1 / 8` of the long leg. If the good event `PathTree.goodHigh` holds at the
time `t`, then `t < T(s)`. -/
theorem bernProb_goodHigh_le_measureReal (hℓk : ℓ ≤ k) (hA : A ≤ ℓ) (hs₁ : s ≤ 1)
    (hk : (k : ℝ) < s * ((ℓ : ℝ) ^ 2 + k + 1))
    (hs : 1 + A * ℓ + k / 8 < s * ((ℓ : ℝ) ^ 2 + k + 1)) {t : ℝ} (ht : 0 ≤ t) :
    bernProb (fun i => 1 - Real.exp (-(rate i * t))) (PathTree.goodHigh ℓ k A) ≤
      (pathClocks ℓ k rate hr).law.real {ξ | t < (pathClocks ℓ k rate hr).hittingTime s ξ} := by
  have hN : (0 : ℝ) < (ℓ : ℝ) ^ 2 + k + 1 := by positivity
  have hfull' : s ≤ ((pathTree ℓ k).conn fun _ => true).topMass
      (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1 := by
    refine hs₁.trans ((le_of_eq ?_).trans (Setoid.mass_le_topMass (U := {0}) (by simp)))
    rw [PathTree.mass_zero_true, mul_inv_cancel₀ hN.ne']
  have hfull : s ≤ ((pathClocks ℓ k rate hr).graph.conn fun _ => true).topMass
      (fun _ => ((pathClocks ℓ k rate hr).numVertices : ℝ)⁻¹) 1 := by
    rw [cast_numVertices_pathClocks]
    exact hfull'
  have hmass : ∀ ω ∈ PathTree.goodHigh ℓ k A,
      ((pathTree ℓ k).conn ω).topMass (fun _ => ((ℓ : ℝ) ^ 2 + k + 1)⁻¹) 1 < s := fun ω hω => by
    refine (PathTree.topMass_one_le hℓk (by positivity) ω).trans_lt (max_lt ?_ ?_)
    · refine (PathTree.mass_zero_le_of_mem_goodHigh hA hω (by positivity)).trans_lt ?_
      rwa [inv_mul_eq_div, div_lt_iff₀ hN]
    · rwa [← div_eq_mul_inv, div_lt_iff₀ hN]
  calc _ = (pathClocks ℓ k rate hr).law.real {ξ | openBy ξ t ∈ PathTree.goodHigh ℓ k A} :=
      (measureReal_openBy (pathClocks ℓ k rate hr).rate_pos ht _).symm
    _ ≤ _ := measureReal_mono fun ξ hξ => by
        simp only [Set.mem_ofPred_eq, ClockGraph.hittingTime_eq]
        by_contra hcon
        have h := ((pathClocks ℓ k rate hr).graph.hittingTime_le_iff (fun _ => by positivity) hfull
          ht).1 (not_lt.1 hcon)
        rw [cast_numVertices_pathClocks] at h
        exact (h.trans_lt (hmass _ hξ)).false

/-- **The variance of the hitting time.** Let the level `s ≤ 1` lie between the hub cluster without
and with the long leg. If the good event `PathTree.goodLow` has at the time `t₁` a probability of at
least `q₁`, and `PathTree.goodHigh` at the time `t₂ ≥ t₁` a probability of at least `q₂`, then
`Var T(s) ≥ (t₂ - t₁)² q₁ q₂ / (q₁ + q₂)`; stated without division. -/
theorem sq_sub_mul_mul_le_variance_pathClocks (hℓk : ℓ ≤ k) (hA : A ≤ ℓ) (hs₁ : s ≤ 1)
    (hk : (k : ℝ) < s * ((ℓ : ℝ) ^ 2 + k + 1))
    (hlo : 1 + A * ℓ + k / 8 < s * ((ℓ : ℝ) ^ 2 + k + 1))
    (hhi : s * ((ℓ : ℝ) ^ 2 + k + 1) ≤ 1 + A * ℓ + 7 * k / 8) {t₁ t₂ q₁ q₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht : t₁ ≤ t₂) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h₁ : q₁ ≤ bernProb (fun i => 1 - Real.exp (-(rate i * t₁))) (PathTree.goodLow ℓ k A))
    (h₂ : q₂ ≤ bernProb (fun i => 1 - Real.exp (-(rate i * t₂))) (PathTree.goodHigh ℓ k A)) :
    (t₂ - t₁) ^ 2 * (q₁ * q₂) ≤ (q₁ + q₂) *
      Var[(pathClocks ℓ k rate hr).hittingTime s; (pathClocks ℓ k rate hr).law] := by
  have hX : MemLp ((pathClocks ℓ k rate hr).hittingTime s) 2 (pathClocks ℓ k rate hr).law := by
    have := (pathClocks ℓ k rate hr).graph.memLp_hittingTime (pathClocks ℓ k rate hr).rate_pos
      (fun _ => ((pathClocks ℓ k rate hr).numVertices : ℝ)⁻¹) s 2
    rw [funext ((pathClocks ℓ k rate hr).hittingTime_eq s)]
    exact_mod_cast this
  exact sq_sub_mul_mul_le_add_mul_variance hX ht hq₁ hq₂
    (h₁.trans (bernProb_goodLow_le_measureReal hA hhi ht₁))
    ((h₂.trans (bernProb_goodHigh_le_measureReal hℓk hA hs₁ hk hlo (ht₁.trans ht))).trans
      (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ξ hξ => le_of_lt hξ)))

end Percolation
