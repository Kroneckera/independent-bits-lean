/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Percolation.ThreePoint.Entropy.FanSharp

/-!
# A continuous path between successive fair fans

A series step with complementary edge biases interpolates between leaving the fan unchanged
and adding one vertex. The two end spokes give uniform lower bounds for the connections to
the root, and the added step preserves the lower bound on covariance per unit defect.
See `GUIDE.md` §7, three-terminal entropy estimates.
-/

@[expose] public section

open BernoulliCube Set
open scoped Percolation.Partitions

namespace Percolation

/-- A fair fan with one extra path edge of bias `1 - u / 2` and one spoke of bias `u / 2`. -/
noncomputable def interpFan (L : ℕ) (u : ℝ) : Setoid (Fin 3) → ℝ :=
  lawSeries ((Network.fan L).termLaw Sum.inl fun _ => 1 / 2) (twoEdgeLaw (1 - u / 2) (u / 2))

/-- Series representation of the interpolated fan. -/
theorem interpFan_def (L : ℕ) (u : ℝ) :
    interpFan L u = lawSeries ((Network.fan L).termLaw Sum.inl fun _ => 1 / 2)
      (twoEdgeLaw (1 - u / 2) (u / 2)) := rfl

/-- A path edge of bias one and a closed spoke give the identity series step. -/
theorem lawSeries_twoEdgeLaw_one_zero {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) :
    lawSeries μ (twoEdgeLaw 1 0) = μ := by
  obtain ⟨-, h₀, h₁, -, ht⟩ := twoEdgeLaw_masses 1 0
  have htop : lawSeries μ (twoEdgeLaw 1 0) ⊤ = μ ⊤ := by
    rw [lawSeries_top, h₀, h₁, ht]
    ring
  refine eq_of_connProb ?_ htop ?_ ?_ ?_
  · rw [sum_lawSeries, sum_twoEdgeLaw, mul_one]
  · rw [connProb_lawSeries_zero_one (sum_twoEdgeLaw _ _), connProb_twoEdgeLaw_zero_one]
    ring
  · rw [connProb_lawSeries_zero_two hμ, connProb_twoEdgeLaw_zero_two, h₀]
    ring
  · rw [connProb_fin_three _ (k := 0) (by decide) (by decide) (by decide),
      connProb_fin_three μ (k := 0) (by decide) (by decide) (by decide), htop,
      lawSeries_alone_zero, h₀]
    ring

/-- At zero the extra path edge just identifies the old and new endpoints. -/
@[simp] theorem interpFan_zero (L : ℕ) :
    interpFan L 0 = (Network.fan L).termLaw Sum.inl (fun _ => 1 / 2) := by
  rw [interpFan_def, zero_div, sub_zero,
    lawSeries_twoEdgeLaw_one_zero ((Network.fan L).sum_termLaw_eq_one _ _)]

/-- At one both new edges are fair. -/
@[simp] theorem interpFan_one (L : ℕ) :
    interpFan L 1 = (Network.fan (L + 1)).termLaw Sum.inl (fun _ => 1 / 2) := by
  have h := Network.termLaw_fan_succ L (1 / 2) (1 / 2)
  rw [interpFan_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  simpa only [Sum.elim_lam_const_lam_const] using h.symm

/-- Successive paths meet at the intervening fair fan. -/
theorem interpFan_one_eq_next_zero (L : ℕ) : interpFan L 1 = interpFan (L + 1) 0 := by
  rw [interpFan_one, interpFan_zero]

/-- The total mass is one even for the polynomial continuation outside the unit interval. -/
@[simp] theorem sum_interpFan (L : ℕ) (u : ℝ) : ∑ π, interpFan L u π = 1 := by
  rw [interpFan_def, sum_lawSeries, Network.sum_termLaw_eq_one, sum_twoEdgeLaw, one_mul]

private theorem continuous_series_right (μ : Setoid (Fin 3) → ℝ) : Continuous (lawSeries μ) := by
  have left : Continuous fun _ : Setoid (Fin 3) → ℝ => lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ :=
    continuous_const
  have right := continuous_lawMap (![0, 2, 3] : Fin 3 → Fin 4)
  have join := continuous_lawJoin.comp (left.prodMk right)
  exact (continuous_lawComap (![0, 1, 3] : Fin 3 → Fin 4)).comp join

private theorem continuous_extra_step : Continuous fun u : ℝ => twoEdgeLaw (1 - u / 2) (u / 2) := by
  have edge (s : Finset (Fin 3)) : Continuous (hyperedgeLaw s) := by
    refine continuous_pi fun π => ?_
    simp only [hyperedgeLaw_apply]
    fun_prop
  have b : Continuous fun u : ℝ => u / 2 := continuous_id.div_const 2
  have a : Continuous fun u : ℝ => 1 - u / 2 := continuous_const.sub b
  have h := continuous_lawJoin.comp (((edge {1, 2}).comp a).prodMk ((edge {0, 2}).comp b))
  exact h

/-- The interpolated law varies continuously with the bias parameter. -/
theorem continuous_interpFan (L : ℕ) : Continuous (interpFan L) :=
  (continuous_series_right ((Network.fan L).termLaw Sum.inl fun _ => 1 / 2)).comp
    continuous_extra_step

private theorem fairFan_mem (L : ℕ) :
    (Network.fan L).termLaw Sum.inl (fun _ => 1 / 2) ∈ bondLaws (Fin 3) :=
  (Network.fan L).termLaw_mem_bondLaws (Network.isBond_fan L) Sum.inl fun _ => by norm_num

private theorem half_bias {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    u / 2 ∈ Icc (0 : ℝ) (1 / 2) ∧ 1 - u / 2 ∈ Icc (1 / 2 : ℝ) 1 := by
  have h := div_le_div_of_nonneg_right hu.2 (by norm_num : (0 : ℝ) ≤ 2)
  have h₀ := div_nonneg hu.1 (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨⟨h₀, h⟩, by linarith only [h], sub_le_self _ h₀⟩

/-- Throughout the interpolation the law is realized by a finite bond network. -/
theorem interpFan_mem_bondLaws (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    interpFan L u ∈ bondLaws (Fin 3) := by
  obtain ⟨hb, ha⟩ := half_bias hu
  exact lawSeries_mem_bondLaws (fairFan_mem L) (twoEdgeLaw_mem_bondLaws
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1, ha.2⟩ ⟨hb.1, hb.2.trans (by norm_num)⟩)

private theorem spoke_le_connProb (L : ℕ) (i : Fin (L + 2)) (v : Fin 3)
    (hi : Network.fanVertex L i = .inl v) :
    1 / 2 ≤ connProb ((Network.fan L).termLaw Sum.inl (fun _ => 1 / 2)) 0 v := by
  let p := fun _ : Fin (L + 2) ⊕ Fin (L + 1) => (1 / 2 : ℝ)
  have hp : IsBias p := fun _ => by norm_num [p]
  rw [connProb_termLaw]
  refine (bernProb_eq_true p (.inl i)).symm.le.trans (bernProb_mono hp ?_)
  exact fun ω h => Relation.EqvGen.rel _ _ ⟨.inl i, h, by simp, by simp [hi]⟩

/-- The extra step multiplies the defect by the square of its path bias. -/
theorem interpFan_alone_zero (L : ℕ) (u : ℝ) :
    interpFan L u (alone 0) = 2 / 4 ^ (L + 2) * (1 - u / 2) ^ 2 := by
  rw [interpFan_def, lawSeries_alone_zero, Network.termLaw_fan_alone_zero,
    twoEdgeLaw_alone_zero, sq]

private theorem interpFan_hit (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ connProb (interpFan L u) 0 1 ∧ 1 / 2 ≤ connProb (interpFan L u) 0 2 := by
  obtain ⟨hb, ha⟩ := half_bias hu
  have ha₀ : 0 ≤ 1 - u / 2 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  rw [interpFan_def, connProb_lawSeries_zero_one (sum_twoEdgeLaw _ _),
    connProb_lawSeries_zero_two (Network.sum_termLaw_eq_one _ _ _), connProb_twoEdgeLaw_zero_one,
    connProb_twoEdgeLaw_zero_two, twoEdgeLaw_alone_zero, Network.termLaw_fan_alone_zero]
  constructor
  · exact (spoke_le_connProb L 0 1 rfl).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg ha₀ hb.1)))
  · have h := spoke_le_connProb L (Fin.last (L + 1)) 2 (Network.fanVertex_last L)
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h (mul_nonneg ha₀ ha₀)) _)
    linarith only [sq_nonneg u]

private theorem interpFan_cov (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (2 * (L : ℝ) + 7) / 8 * interpFan L u (alone 0) ≤ rootCov (interpFan L u) 0 1 2 := by
  let μ := (Network.fan L).termLaw Sum.inl (fun _ => 1 / 2)
  have hμ := bondLaws_subset_bondClosure _ (fairFan_mem L)
  have hd : 0 ≤ μ (alone 0) := nonneg_of_mem_bondClosure hμ _
  have hq : connProb μ 0 2 ≤ 1 := (connProb_mem_Icc_of_mem_bondClosure hμ 0 2).2
  have hc : (2 * (L : ℝ) + 7) / 8 * μ (alone 0) ≤ rootCov μ 0 1 2 := by
    have h := (Network.termLaw_fan_defect_and_rootCov_ge (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) L).2
    rw [Sum.elim_lam_const_lam_const] at h
    convert h using 2
    ring
  obtain ⟨hb, ha⟩ := half_bias hu
  have ha₀ : 0 ≤ 1 - u / 2 := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  have hgain := sub_nonneg.mpr ((mul_le_of_le_one_right ha₀ hq).trans ha.2)
  rw [interpFan_def, lawSeries_alone_zero, rootCov_lawSeries (sum_eq_one_of_mem_bondClosure hμ)
    (sum_twoEdgeLaw _ _), twoEdgeLaw_alone_zero, rootCov_twoEdgeLaw, connProb_twoEdgeLaw_zero_one]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc (mul_nonneg ha₀ ha₀)).trans ?_
  rw [add_sub_assoc]
  apply le_add_of_nonneg_right
  convert mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha₀ hb.1) ha₀) hd) hgain using 1
  ring

/-- Along the whole path the defect stays between the two endpoint defects, the ratio of
covariance to defect is at least `(2 L + 7) / 8`, and both root connections are at least half. -/
theorem interpFan_bounds (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let ν := interpFan L u
    (1 / 2) / 4 ^ (L + 2) ≤ ν (alone 0) ∧ ν (alone 0) ≤ 2 / 4 ^ (L + 2) ∧
      ((2 * (L : ℝ) + 7) / 8) * ν (alone 0) ≤ rootCov ν 0 1 2 ∧
      1 / 2 ≤ connProb ν 0 1 ∧ 1 / 2 ≤ connProb ν 0 2 := by
  refine ⟨?_, ?_, interpFan_cov L hu, interpFan_hit L hu⟩
  · rw [interpFan_alone_zero]
    calc (1 / 2 : ℝ) / 4 ^ (L + 2) = 2 / 4 ^ (L + 2) * (1 / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (half_bias hu).2.1 2) (by positivity)
  · rw [interpFan_alone_zero]
    obtain ⟨h₁, h₂⟩ := (half_bias hu).2
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans h₁) h₂)

end Percolation
