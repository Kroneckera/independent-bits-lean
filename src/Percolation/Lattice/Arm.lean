/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Percolation.Lattice.PathCounting
public import Percolation.Network.Inside

/-!
# One arm, the percolation probability and the critical bias

Outline: `GUIDE.md` §12.3.

* A connection from `x` to `y` meets every sphere around `x` of radius `n ≤ ‖y - x‖`, inside the
  ball of radius `n` (`Lattice.exists_conn_inside_of_le_supNorm`,
  `Lattice.exists_mem_sphere_of_conn`).
* The one-arm probability `π(n) = armProb d p n`: it does not increase with `n` (`armProb_antitone`)
  and increases with `p` (`armProb_mono`), where it is continuous (`continuous_armProb`);
  `τ(0, x) ≤ π(‖x‖)` (`twoPoint_le_armProb`) and `π(n) ≤ ∑_{‖x‖ = n} τ(0, x)`
  (`armProb_le_sum_twoPoint`).
* The percolation probability `θ(p) = percProb d p`: it is the limit of `π(n)`
  (`tendsto_armProb`), it increases with `p` (`percProb_mono`), it is the probability that the
  cluster of any given site is infinite (`measureReal_cluster_infinite`), and it vanishes for
  `(2 d - 1) p < 1` (`percProb_eq_zero_of_mul_lt_one`).
* The critical bias `p_c = criticalBias d`: `θ = 0` below it and `θ > 0` above it
  (`percProb_eq_zero_of_lt`, `percProb_pos_of_lt`); `p_c ≥ 1 / (2 d - 1)`
  (`one_div_le_criticalBias`), and `p_c = 1` on `ℤ` (`criticalBias_one`).
-/

@[expose] public section

open BernoulliCube Filter MeasureTheory Topology

namespace Percolation.Lattice

variable {d : ℕ} {p q : unitInterval} {n : ℕ} {ω : Bond d → Bool} {x y : Site d}

/-! ### Crossing a sphere -/

/-- **A path meets the spheres around its starting point**: if `x` is connected to `y`, it is
connected to a site at every distance `n ≤ ‖y - x‖`, inside the ball of radius `n` around `x`. -/
theorem exists_conn_inside_of_le_supNorm (h : (network d).conn ω x y) (hn : n ≤ supNorm (y - x)) :
    ∃ z, supNorm (z - x) = n ∧
      (network d).conn ((network d).inside {v | supNorm (v - x) ≤ n} ω) x z := by
  refine Network.exists_conn_inside_of_le (N := fun v => supNorm (v - x))
    (fun e u hu v hv => ?_) h (by simp) hn
  have h1 := supNorm_add_le (u - x) (v - u)
  rw [sub_add_sub_cancel'] at h1
  exact h1.trans (Nat.add_le_add_left (supNorm_sub_le_one_of_mem hu hv) _)

/-- If `0` is connected to `x`, it is connected to the sphere of every radius `n ≤ ‖x‖`, inside the
box of radius `n`. -/
theorem exists_mem_sphere_conn_inside (h : (network d).conn ω 0 x) (hn : n ≤ supNorm x) :
    ∃ y ∈ sphere d n, (network d).conn ((network d).inside (box d n) ω) 0 y := by
  obtain ⟨z, hz, h⟩ := exists_conn_inside_of_le_supNorm (n := n) h (by rwa [sub_zero])
  rw [show {v : Site d | supNorm (v - 0) ≤ n} = (box d n : Finset (Site d)) from
    Set.ext fun v => by simp] at h
  exact ⟨z, by rwa [mem_sphere, ← sub_zero z], h⟩

/-- If `0` is connected to `x`, it is connected to the sphere of every radius `n ≤ ‖x‖`. -/
theorem exists_mem_sphere_of_conn (h : (network d).conn ω 0 x) (hn : n ≤ supNorm x) :
    ∃ y ∈ sphere d n, (network d).conn ω 0 y :=
  let ⟨y, hy, h⟩ := exists_mem_sphere_conn_inside h hn
  ⟨y, hy, Network.conn_of_conn_inside _ h⟩

/-! ### The one-arm probability -/

/-- An arm of length `n` stays in the box of radius `n` until it reaches the sphere. -/
theorem exists_mem_sphere_conn_iff_inside : (∃ x ∈ sphere d n, (network d).conn ω 0 x) ↔
    ∃ x ∈ sphere d n, (network d).conn ((network d).inside (box d n) ω) 0 x :=
  ⟨fun ⟨_, hx, h⟩ => exists_mem_sphere_conn_inside h (mem_sphere.1 hx).ge,
    fun ⟨x, hx, h⟩ => ⟨x, hx, Network.conn_of_conn_inside _ h⟩⟩

/-- The one-arm event is measurable. -/
theorem measurableSet_setOf_arm (d n : ℕ) :
    MeasurableSet {ω : Bond d → Bool | ∃ x ∈ sphere d n, (network d).conn ω 0 x} := by
  have h : {ω : Bond d → Bool | ∃ x ∈ sphere d n, (network d).conn ω 0 x} =
      ⋃ x ∈ sphere d n, {ω | (network d).conn ω 0 x} := by
    ext ω
    simp
  rw [h]
  exact (sphere d n).measurableSet_biUnion fun x _ => (network d).measurableSet_setOf_conn 0 x

/-- The one-arm event is increasing. -/
theorem isUpperSet_setOf_arm (d n : ℕ) :
    IsUpperSet {ω : Bond d → Bool | ∃ x ∈ sphere d n, (network d).conn ω 0 x} :=
  fun _ _ h ⟨x, hx, hω⟩ => ⟨x, hx, (network d).conn_mono h hω⟩

/-- The one-arm event of radius `n` depends only on the bonds inside the box of radius `n`. -/
theorem dependsOn_arm (d n : ℕ) :
    DependsOn (· ∈ {ω : Bond d → Bool | ∃ x ∈ sphere d n, (network d).conn ω 0 x})
      {e | ((network d).members e : Set (Site d)) ⊆ box d n} := fun ω ω' h => by
  simp only [Set.mem_ofPred_eq, exists_mem_sphere_conn_iff_inside (ω := ω),
    exists_mem_sphere_conn_iff_inside (ω := ω')]
  exact congrArg (fun ω : Bond d → Bool => ∃ x ∈ sphere d n, (network d).conn ω 0 x)
    ((network d).dependsOn_inside _ h)

/-- One-arm probabilities are nonnegative. -/
theorem armProb_nonneg (d : ℕ) (p : unitInterval) (n : ℕ) : 0 ≤ armProb d p n :=
  measureReal_nonneg

/-- One-arm probabilities are at most `1`. -/
theorem armProb_le_one (d : ℕ) (p : unitInterval) (n : ℕ) : armProb d p n ≤ 1 :=
  measureReal_le_one

/-- The arm of length `0`. -/
@[simp]
theorem armProb_zero (d : ℕ) (p : unitInterval) : armProb d p 0 = 1 := by
  have h : {ω : Bond d → Bool | ∃ x ∈ sphere d 0, (network d).conn ω 0 x} = Set.univ :=
    Set.eq_univ_of_forall fun ω => ⟨0, by simp, ((network d).conn ω).refl' 0⟩
  rw [armProb, h, probReal_univ]

/-- One-arm probabilities do not increase with the length of the arm. -/
theorem armProb_antitone (d : ℕ) (p : unitInterval) : Antitone (armProb d p) := fun _ _ hmn =>
  measureReal_mono fun _ ⟨_, hx, h⟩ => exists_mem_sphere_of_conn h (hmn.trans (mem_sphere.1 hx).ge)

/-- One-arm probabilities increase with the bias. -/
theorem armProb_mono (hpq : p ≤ q) (n : ℕ) : armProb d p n ≤ armProb d q n :=
  bernMeasure_mono_bias (fun _ => hpq) (isUpperSet_setOf_arm d n) (measurableSet_setOf_arm d n)

/-- One-arm probabilities are continuous functions of the bias. -/
theorem continuous_armProb (d n : ℕ) : Continuous fun p : unitInterval => armProb d p n := by
  have h := (dependsOn_arm d n).mono (t := ((box d n ×ˢ Finset.univ : Finset (Bond d)) : Set _))
    fun e he => by
      simpa using mem_box.1 (Finset.mem_coe.1 (he (by simp [members_network] : e.1 ∈ _)))
  exact (continuous_bernMeasure_of_dependsOn h).comp (continuous_pi fun _ => continuous_id)

/-- The site `0` is connected to `x` with at most the one-arm probability of the length `‖x‖`. -/
theorem twoPoint_le_armProb (p : unitInterval) (x : Site d) :
    twoPoint p 0 x ≤ armProb d p (supNorm x) :=
  measureReal_mono fun _ h => ⟨x, mem_sphere.2 rfl, h⟩

/-- The one-arm probability is at most the sum of the two-point function over the sphere. -/
theorem armProb_le_sum_twoPoint (d : ℕ) (p : unitInterval) (n : ℕ) :
    armProb d p n ≤ ∑ x ∈ sphere d n, twoPoint p 0 x := by
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (sphere d n) fun x => {ω | (network d).conn ω 0 x})
  simpa using h

/-- If the two-point function decays exponentially in the sup norm, so does the one-arm probability,
up to the number of sites of the sphere. -/
theorem armProb_le_of_twoPoint_le {κ : ℝ}
    (hκ : ∀ y : Site d, twoPoint p 0 y ≤ Real.exp (-(κ * supNorm y))) (n : ℕ) :
    armProb d p n ≤ (2 * n + 1) ^ d * Real.exp (-(κ * n)) := by
  refine (armProb_le_sum_twoPoint d p n).trans ((Finset.sum_le_card_nsmul _ _
    (Real.exp (-(κ * n))) fun x hx => mem_sphere.1 hx ▸ hκ x).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mod_cast card_sphere_le d n) (Real.exp_pos _).le

/-! ### The percolation probability -/

/-- The cluster of `0` is infinite exactly when it meets all spheres around `0`. -/
theorem cluster_infinite_iff : (cluster ω 0).Infinite ↔
    ∀ n, ∃ x ∈ sphere d n, (network d).conn ω 0 x := by
  refine ⟨fun h n => ?_, fun h hfin => ?_⟩
  · obtain ⟨x, hx, hxn⟩ := h.exists_notMem_finset (box d n)
    exact exists_mem_sphere_of_conn hx (not_le.1 (mt mem_box.2 hxn)).le
  · obtain ⟨x, hx, h⟩ := h (hfin.toFinset.sup supNorm + 1)
    have := Finset.le_sup (f := supNorm) (hfin.mem_toFinset.2 h)
    rw [mem_sphere.1 hx] at this
    omega

/-- The event that the cluster of `x` is infinite is measurable. -/
theorem measurableSet_setOf_cluster_infinite (x : Site d) :
    MeasurableSet {ω : Bond d → Bool | (cluster ω x).Infinite} :=
  (network d).measurableSet_setOf_cluster_infinite x

/-- The event that the cluster of `x` is infinite is increasing. -/
theorem isUpperSet_setOf_cluster_infinite (x : Site d) :
    IsUpperSet {ω : Bond d → Bool | (cluster ω x).Infinite} := fun _ _ h hω =>
  Set.Infinite.mono (fun _ hy => (network d).conn_mono h hy) hω

/-- The percolation probability is nonnegative. -/
theorem percProb_nonneg (d : ℕ) (p : unitInterval) : 0 ≤ percProb d p :=
  measureReal_nonneg

/-- The percolation probability is at most `1`. -/
theorem percProb_le_one (d : ℕ) (p : unitInterval) : percProb d p ≤ 1 :=
  measureReal_le_one

/-- The percolation probability increases with the bias. -/
theorem percProb_mono (hpq : p ≤ q) : percProb d p ≤ percProb d q :=
  bernMeasure_mono_bias (fun _ => hpq) (isUpperSet_setOf_cluster_infinite 0)
    (measurableSet_setOf_cluster_infinite 0)

/-- The cluster of every site is infinite with the same probability `θ(p)`. -/
theorem measureReal_cluster_infinite (p : unitInterval) (x : Site d) :
    (law d p).real {ω | (cluster ω x).Infinite} = percProb d p := by
  rw [percProb, ← (measurePreserving_add_left p x).measureReal_preimage
    (measurableSet_setOf_cluster_infinite 0).nullMeasurableSet]
  refine congrArg _ (Set.ext fun ω => ?_)
  have h : cluster ω x = (x + ·) '' cluster (fun e : Bond d => ω (x + e.1, e.2)) 0 := by
    ext y
    rw [Set.image_add_left, Set.mem_preimage, cluster, cluster, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, ← conn_add_left, add_zero, add_neg_cancel_left]
  rw [Set.mem_ofPred_eq, h, Set.infinite_image_iff (add_right_injective x).injOn]
  rfl

/-- The percolation probability is at most every one-arm probability. -/
theorem percProb_le_armProb (d : ℕ) (p : unitInterval) (n : ℕ) : percProb d p ≤ armProb d p n :=
  measureReal_mono fun _ h => cluster_infinite_iff.1 h n

/-- **The percolation probability is the limit of the one-arm probabilities.** -/
theorem tendsto_armProb (d : ℕ) (p : unitInterval) :
    Tendsto (armProb d p) atTop (𝓝 (percProb d p)) := by
  have h : {ω : Bond d → Bool | (cluster ω 0).Infinite} =
      ⋂ n, {ω | ∃ x ∈ sphere d n, (network d).conn ω 0 x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, cluster_infinite_iff, Set.mem_iInter]
  rw [percProb, h]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurableSet_setOf_arm d n).nullMeasurableSet) (fun m n hmn ω => ?_)
      ⟨0, measure_ne_top _ _⟩)
  exact fun ⟨_, hx, h⟩ => exists_mem_sphere_of_conn h (hmn.trans (mem_sphere.1 hx).ge)

/-- In a positive dimension the cluster of `0` is infinite at the bias `1`. -/
theorem percProb_one (hd : 0 < d) : percProb d 1 = 1 := by
  refine le_antisymm (percProb_le_one d 1) (ge_of_tendsto' (tendsto_armProb d 1) fun n => ?_)
  have h := twoPoint_le_armProb 1 (n • step (⟨0, hd⟩ : Fin d))
  rwa [twoPoint_one, supNorm_nsmul, supNorm_step, mul_one] at h

/-- **No percolation at small biases**: `θ(p) = 0` for `(2 d - 1) p < 1`, by counting paths. -/
theorem percProb_eq_zero_of_mul_lt_one (h : (2 * d - 1) * (p : ℝ) < 1) : percProb d p = 0 := by
  refine le_antisymm (ge_of_tendsto' 
    (f := fun n : ℕ => (2 * d * p * ((2 * d - 1) * p) ^ n : ℝ)) (x := atTop) ?_ fun n =>
      (percProb_le_armProb d p (n + 1)).trans (armProb_succ_le_mul_pow d p n)) (percProb_nonneg d p)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (by linarith) p.property.1) h).const_mul (2 * d * p : ℝ)

/-! ### The critical bias -/

/-- There is no infinite cluster below the critical bias. -/
theorem percProb_eq_zero_of_lt (h : p < criticalBias d) : percProb d p = 0 :=
  ((percProb_nonneg d p).eq_or_lt.resolve_right fun hp => not_lt.2 (sInf_le hp) h).symm

/-- Above the critical bias the cluster of `0` is infinite with positive probability. -/
theorem percProb_pos_of_lt (h : criticalBias d < p) : 0 < percProb d p :=
  let ⟨_, hq, hqp⟩ := sInf_lt_iff.1 h
  lt_of_lt_of_le hq (percProb_mono hqp.le)

/-- **Lower bound for the critical bias**: `p_c ≥ 1 / (2 d - 1)`, by counting paths. -/
theorem one_div_le_criticalBias (d : ℕ) : 1 / (2 * d - 1 : ℝ) ≤ criticalBias d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact le_trans (by norm_num) (criticalBias 0).property.1
  have hd' : (0 : ℝ) < 2 * d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : 1 / (2 * d - 1 : ℝ) ≤ 1 := by
    rw [div_le_one hd']
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine Subtype.coe_le_coe.2 (le_sInf (a := (⟨_, by positivity, h1⟩ : unitInterval))
    fun p hp => ?_)
  by_contra hlt
  refine (ne_of_gt hp) (percProb_eq_zero_of_mul_lt_one ?_)
  rw [mul_comm]
  exact (lt_div_iff₀ hd').1 (not_le.1 hlt)

/-- The critical bias is at least `1 / (2 d)`. -/
theorem one_div_two_mul_le_criticalBias (d : ℕ) : 1 / (2 * d : ℝ) ≤ criticalBias d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using (criticalBias 0).property.1
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans (one_div_le_criticalBias d)

/-- In dimension zero there are no bonds, and the critical bias is `1`. -/
@[simp]
theorem criticalBias_dim_zero : criticalBias 0 = 1 := by
  refine sInf_eq_top.2 fun p hp => absurd hp ?_
  rw [Set.mem_ofPred_eq, percProb_eq_zero_of_mul_lt_one (by
    have := p.property.1
    push_cast
    linarith)]
  exact lt_irrefl 0

/-- The critical bias is positive. -/
theorem criticalBias_pos (d : ℕ) : 0 < criticalBias d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact criticalBias_dim_zero ▸ zero_lt_one
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    exact Subtype.coe_lt_coe.1 ((by positivity : (0 : ℝ) < 1 / (2 * d)).trans_le
      (one_div_two_mul_le_criticalBias d))

/-- **There is no percolation on `ℤ`**: the critical bias in dimension one is `1`. -/
@[simp]
theorem criticalBias_one : criticalBias 1 = 1 :=
  le_antisymm unitInterval.le_one' (Subtype.coe_le_coe.1 (by
    simpa [show (2 - 1 : ℝ) = 1 by norm_num] using one_div_le_criticalBias 1))

end Percolation.Lattice
