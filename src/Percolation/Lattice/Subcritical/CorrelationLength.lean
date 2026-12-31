/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Lattice.DecayRate
public import Percolation.Lattice.Subcritical.Sharpness

/-!
# The correlation length and the two-point function

Outline: `GUIDE.md` §12.5.

Let `λ = Lattice.invCorrLength d p` be the inverse correlation length of bond percolation on `ℤ^d`,
and let `g_n(p) = Lattice.sphereMean d p n` be the mean number of the sites of the sphere of radius
`n` that are connected to `0` inside the box of radius `n`.

* `Lattice.armProb_add_le`: `π(m + n) ≤ g_n π(m)`.
* `Lattice.exp_neg_le_sphereMean`, `Lattice.sphereMean_le`: `exp (-λ n) ≤ g_n ≤ |S_n| exp (-λ n)`,
  where `S_n` is the sphere of radius `n`.
* `Lattice.invCorrLength_pos_iff`: `λ > 0` exactly when `0 < p < p_c`, for `d ≥ 1`;
  `Lattice.neg_log_exitMean_div_le_invCorrLength` is an explicit lower bound.
* `Lattice.twoPoint_le_exp_neg_mul_supNorm`, `Lattice.mul_exp_neg_div_le_twoPoint`: for `p > 0`,
  `p ^ d exp (-λ ‖x‖₁) / (1 + ‖x‖) ^ (2 d²) ≤ τ(0, x) ≤ exp (-λ ‖x‖)`;
  `Lattice.div_le_twoPoint_of_mul_le_one`: if `λ ‖x‖ ≤ 1`, then
  `τ(0, x) ≥ 3⁻ᵈ p ^ d (1 + ‖x‖) ^ (-2 d²)`.
-/

@[expose] public section

open BernoulliCube Filter MeasureTheory Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {n : ℕ}

/-! ### The mean number of the points of a sphere reached inside a box -/

/-- The mean number `g_n(p)` of the sites of the sphere of radius `n` that are connected to `0`
inside the box of radius `n`. -/
noncomputable def sphereMean (d : ℕ) (p : unitInterval) (n : ℕ) : ℝ :=
  ∑ x ∈ sphere d n, (network d).connProbIn (fun _ => p) (box d n) 0 x

/-- Unfolding of `Lattice.sphereMean`. -/
theorem sphereMean_def (d : ℕ) (p : unitInterval) (n : ℕ) : sphereMean d p n =
    ∑ x ∈ sphere d n, (network d).connProbIn (fun _ => p) (box d n) 0 x :=
  rfl

/-- The mean number of the points of a sphere reached inside a box is nonnegative. -/
theorem sphereMean_nonneg (d : ℕ) (p : unitInterval) (n : ℕ) : 0 ≤ sphereMean d p n :=
  Finset.sum_nonneg fun _ _ => Network.connProbIn_nonneg ..

/-- The one-arm probability is at most the mean number of the points of the sphere reached inside
the box. -/
theorem armProb_le_sphereMean (d : ℕ) (p : unitInterval) (n : ℕ) :
    armProb d p n ≤ sphereMean d p n := by
  refine (measureReal_mono (fun ω h => ?_) (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le (sphere d n) fun x =>
      {ω | (network d).conn ((network d).inside (box d n) ω) 0 x})
  simpa using exists_mem_sphere_conn_iff_inside.1 h

/-- The mean number of the points of a sphere reached inside a box is at most the sum of the
two-point function over the sphere. -/
theorem sphereMean_le_sum_twoPoint (d : ℕ) (p : unitInterval) (n : ℕ) :
    sphereMean d p n ≤ ∑ x ∈ sphere d n, twoPoint p 0 x :=
  Finset.sum_le_sum fun x _ => (network d).connProbIn_le_connProb _ _ 0 x

/-- **Submultiplicativity of the one-arm probability**, with the mean number of the points of the
sphere as a factor: `π(m + n) ≤ g_n π(m)`. -/
theorem armProb_add_le (d : ℕ) (p : unitInterval) (m n : ℕ) :
    armProb d p (m + n) ≤ sphereMean d p n * armProb d p m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using armProb_le_sphereMean d p n
  have h0 : (0 : Site d) ∈ box d n := by simp
  refine ((Network.isBond_cayley step).measureReal_hitEvent_le_sum (fun _ => p) (S := box d n)
    (T := sphere d (m + n)) (fun y hy hyn => ?_) h0).trans ?_
  · have h1 := mem_sphere.1 (Finset.mem_coe.1 hy)
    have h2 := mem_box.1 hyn
    omega
  rw [sphereMean_def, Finset.sum_mul,
    ← Finset.sum_subset (sphere_subset_box d n) fun x hx hxn => ?_]
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_
      (Network.connProbIn_nonneg ..)
    refine (Network.measureReal_stepEvent_le _ _ _ _ _ x).trans ?_
    rw [Network.measureReal_hitEvent_cayley]
    refine measureReal_mono ?_
    rintro ω ⟨y, hy, h⟩
    refine exists_mem_sphere_of_conn h ?_
    have h1 : supNorm (x + y) = m + n := mem_sphere.1 (Finset.mem_coe.1 hy)
    have h2 := supNorm_add_le x y
    rw [mem_sphere.1 hx] at h2
    omega
  · -- no bond leads out of the box from a point that is not on the sphere
    have h : (network d).stepEvent (box d n) (sphere d (m + n)) {x} x = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨e, _, hxe, z, hz, hze, _⟩ => hz ?_
      have h1 := supNorm_le_add_one_of_mem hxe hze
      have h2 := mem_box.1 hx
      have h3 : supNorm x ≠ n := fun h => hxn (mem_sphere.2 h)
      exact Finset.mem_coe.2 (mem_box.2 (by omega))
    exact mul_eq_zero_of_right _ ((congrArg _ h).trans measureReal_empty)

/-- The powers of `g_n` bound the one-arm probabilities: `π(k n) ≤ g_n ^ k`. -/
theorem armProb_mul_le_pow (d : ℕ) (p : unitInterval) (n k : ℕ) :
    armProb d p (k * n) ≤ sphereMean d p n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, pow_succ']
    exact (armProb_add_le d p (k * n) n).trans
      (mul_le_mul_of_nonneg_left ih (sphereMean_nonneg d p n))

/-- The mean number of exits from a box is at most `2 d p` times the mean number of the points of
the sphere reached inside the box. -/
theorem exitMean_box_le (d : ℕ) (p : unitInterval) (n : ℕ) :
    exitMean p (box d n) ≤ 2 * d * p * sphereMean d p n := by
  rw [exitMean, Network.exitMean_def, mul_comm (2 * d : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ p.property.1
  rw [sphereMean_def, Finset.mul_sum,
    ← Finset.sum_subset (sphere_subset_box d n) fun x hx hxn => ?_]
  · refine Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right ?_ (Network.connProbIn_nonneg ..)
    exact_mod_cast (Network.exitDegree_le step (box d n) x).trans_eq (by simp)
  · have h1 := mem_box.1 hx
    have h3 : supNorm x ≠ n := fun h => hxn (mem_sphere.2 h)
    have h : Network.exitDegree step (box d n) x = 0 := by
      rw [Network.exitDegree_def, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
      refine ⟨fun i _ => not_not.2 (mem_box.2 ?_), fun i _ => not_not.2 (mem_box.2 ?_)⟩
      · have := supNorm_add_le x (step i)
        rw [supNorm_step] at this
        omega
      · have := supNorm_sub_le x (step i)
        rw [supNorm_step] at this
        omega
    rw [h, Nat.cast_zero, zero_mul]

/-! ### Lower bounds for the inverse correlation length -/

/-- A geometric bound for the two-point function at the multiples of `n eᵢ` bounds the inverse
correlation length from below. -/
theorem neg_log_div_le_invCorrLength (hd : 0 < d) (hp : 0 < p) (hn : n ≠ 0) {r : ℝ}
    (h : ∀ m : ℕ, ∀ i : Fin d, twoPoint p 0 ((m * n) • step i) ≤ r ^ m) :
    -Real.log r / n ≤ invCorrLength d p := by
  have i : Fin d := ⟨0, hd⟩
  rw [← decayRate_step p i]
  have : Nonempty ℕ+ := ⟨1⟩
  refine le_ciInf fun m => ?_
  have hm : (0 : ℝ) < (m : ℕ) := by exact_mod_cast m.pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : twoPoint p 0 ((m : ℕ) • step i) ^ n ≤ r ^ (m : ℕ) := by
    refine (twoPoint_pow_le_nsmul p _ n).trans ?_
    rw [← mul_nsmul]
    exact h m i
  have h2 := Real.log_le_log (pow_pos (twoPoint_pos hp 0 _) n) h1
  rw [Real.log_pow, Real.log_pow] at h2
  rw [div_le_div_iff₀ hn' hm]
  linarith

/-- **The rate of decay from a finite criterion.** If the finite set `S ∋ 0` lies in the box of
radius `L`, then `λ ≥ -ln φ_p(S) / (L + 1)`. -/
theorem neg_log_exitMean_div_le_invCorrLength (hd : 0 < d) (hp : 0 < p) {S : Finset (Site d)}
    (h0 : 0 ∈ S) {L : ℕ} (hS : S ⊆ box d L) :
    -Real.log (exitMean p S) / (L + 1) ≤ invCorrLength d p := by
  have h := neg_log_div_le_invCorrLength hd hp L.succ_ne_zero (r := exitMean p S) fun m i => by
    have h := twoPoint_le_exitMean_pow p h0 hS ((m * (L + 1)) • step i)
    rwa [supNorm_nsmul_step, Nat.mul_div_cancel _ L.succ_pos] at h
  exact_mod_cast h

/-- **The box bound**: `g_n(p) ≥ exp (-λ n)` for all `n` and `p > 0`. -/
theorem exp_neg_le_sphereMean (hd : 0 < d) (hp : 0 < p) (n : ℕ) :
    Real.exp (-(invCorrLength d p * n)) ≤ sphereMean d p n := by
  have i : Fin d := ⟨0, hd⟩
  have hg : 0 < sphereMean d p n := by
    refine (twoPoint_pos hp 0 (n • step i)).trans_le ((twoPoint_le_armProb p _).trans ?_)
    rw [supNorm_nsmul_step]
    exact armProb_le_sphereMean d p n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using armProb_le_sphereMean d p 0
  have h := neg_log_div_le_invCorrLength hd hp hn (r := sphereMean d p n) fun m i => by
    refine (twoPoint_le_armProb p _).trans ?_
    rw [supNorm_nsmul_step]
    exact armProb_mul_le_pow d p n m
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h
  rw [← Real.le_log_iff_exp_le hg]
  linarith

/-! ### The phase transition of the inverse correlation length -/

/-- The mean number `g_n` is at most `|S_n| exp (-λ n)`, where `S_n` is the sphere of radius `n`. -/
theorem sphereMean_le (d : ℕ) (p : unitInterval) (n : ℕ) :
    sphereMean d p n ≤ (sphere d n).card * Real.exp (-(invCorrLength d p * n)) := by
  refine (sphereMean_le_sum_twoPoint d p n).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  exact (twoPoint_le_exp_neg_mul_supNorm p x).trans_eq (by rw [mem_sphere.1 hx])

/-- Below the critical bias the inverse correlation length is positive. -/
theorem invCorrLength_pos (hd : 0 < d) (hp : 0 < p) (h : p < criticalBias d) :
    0 < invCorrLength d p := by
  obtain ⟨S, h0, h1⟩ := exists_exitMean_lt_one h
  obtain ⟨L, hL⟩ := exists_subset_box S
  have hφ : 0 < exitMean p S := by
    have i : Fin d := ⟨0, hd⟩
    have h2 := (twoPoint_pos hp 0 ((L + 1) • step i)).trans_le (twoPoint_le_exitMean_pow p h0 hL _)
    rwa [supNorm_nsmul_step, Nat.div_self L.succ_pos, pow_one] at h2
  exact (div_pos (neg_pos.2 (Real.log_neg hφ h1)) (by positivity)).trans_le
    (neg_log_exitMean_div_le_invCorrLength hd hp h0 hL)

/-- From the critical bias on the inverse correlation length is `0`. -/
theorem invCorrLength_eq_zero (h : criticalBias d ≤ p) : invCorrLength d p = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [invCorrLength, Real.iInf_of_isEmpty]
  refine ((invCorrLength_nonneg d p).eq_or_lt.resolve_right fun hpos => ?_).symm
  have h1 : ∀ n : ℕ, 1 ≤ 2 * d * (3 ^ d * ((n : ℝ) ^ d * Real.exp (-invCorrLength d p) ^ n)) +
      if n = 0 then 1 else 0 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (0 : ℝ) ≤ 2 * d * (3 ^ d * (((0 : ℕ) : ℝ) ^ d *
        Real.exp (-invCorrLength d p) ^ 0)) := by positivity
      simpa using this
    · have h2 := (one_le_exitMean hd h (S := box d n) (by simp)).trans (exitMean_box_le d p n)
      have h3 : ((sphere d n).card : ℝ) ≤ 3 ^ d * (n : ℝ) ^ d := by
        rw [← mul_pow]
        calc ((sphere d n).card : ℝ) ≤ ((2 * n + 1) ^ d : ℕ) := by exact_mod_cast card_sphere_le d n
          _ ≤ (3 * n : ℝ) ^ d := by
            push_cast
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
      rw [ite_eq_right hn.ne', add_zero]
      calc (1 : ℝ) ≤ 2 * d * p * sphereMean d p n := h2
        _ ≤ 2 * d * 1 * (3 ^ d * (n : ℝ) ^ d * Real.exp (-(invCorrLength d p * n))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left p.property.2 (by positivity)) ?_
            (sphereMean_nonneg d p n) (by positivity)
          exact (sphereMean_le d p n).trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
        _ = _ := by
          rw [← Real.exp_natCast_mul]
          ring_nf
  have h2 : Tendsto (fun n : ℕ => 2 * d * (3 ^ d * ((n : ℝ) ^ d *
      Real.exp (-invCorrLength d p) ^ n)) + if n = 0 then (1 : ℝ) else 0) atTop
        (𝓝 (2 * d * (3 ^ d * 0) + 0)) := by
    refine .add (.const_mul _ (.const_mul _
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one d ?_))) (tendsto_const_nhds.congr' ?_)
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 hpos)
    · filter_upwards [eventually_ne_atTop 0] with n hn
      rw [ite_eq_right hn]
  have h3 := ge_of_tendsto' h2 h1
  norm_num at h3

/-- **The phase transition of the correlation length**: for `d ≥ 1` the inverse correlation length
is positive exactly for the biases `0 < p < p_c`. -/
theorem invCorrLength_pos_iff (hd : 0 < d) :
    0 < invCorrLength d p ↔ 0 < p ∧ p < criticalBias d := by
  refine ⟨fun h => ⟨pos_of_invCorrLength_pos h, ?_⟩, fun h => invCorrLength_pos hd h.1 h.2⟩
  by_contra h1
  exact h.ne' (invCorrLength_eq_zero (not_lt.1 h1))

/-- For `p ≥ p_c` the mean number of the points of every sphere that are connected to `0` inside the
box is at least one. -/
theorem one_le_sphereMean (hd : 0 < d) (h : criticalBias d ≤ p) (n : ℕ) :
    1 ≤ sphereMean d p n := by
  simpa [invCorrLength_eq_zero h] using
    exp_neg_le_sphereMean hd ((criticalBias_pos d).trans_le h) n

/-! ### Lower bounds for the two-point function -/

/-- Reflection in all coordinates but a maximal one: `τ(0, x) ^ 2 ≤ τ(0, 2 ‖x‖ eᵢ)`. -/
theorem twoPoint_sq_le (p : unitInterval) (x : Site d) (i : Fin d) :
    twoPoint p 0 x ^ 2 ≤ twoPoint p 0 ((2 * supNorm x) • step i) := by
  obtain ⟨j, hj⟩ := exists_natAbs_eq_supNorm (Fin.pos i) x
  set ε : Fin d → ℤˣ := fun k => if k = j then 1 else -1
  have hsum : x + signedPerm (.refl _) ε x = (2 * x j) • step j := by
    ext k
    rcases eq_or_ne k j with rfl | hk
    · simp [ε, two_mul]
    · simp [ε, hk, step_of_ne hk]
  have habs : |(2 * x j) • step j| = (2 * supNorm x) • step j := by
    ext k
    rcases eq_or_ne k j with rfl | hk
    · simp [← hj, abs_mul]
    · simp [step_of_ne hk]
  have h := twoPoint_mul_le p x (signedPerm (.refl _) ε x)
  have h' := twoPoint_signedPerm p (.refl _) ε 0 x
  rw [map_zero] at h'
  rwa [h', hsum, ← twoPoint_zero_abs p ((2 * x j) • step j), habs, ← sq,
    twoPoint_nsmul_step_eq p _ j i] at h

/-- The two-point function at an even multiple of a step:
`τ(0, 2 n eᵢ) ≥ (exp (-λ n) / (2 n + 1) ^ d) ^ 2`. -/
theorem sq_exp_neg_div_le_twoPoint (hp : 0 < p) (i : Fin d) (n : ℕ) :
    (Real.exp (-(invCorrLength d p * n)) / (2 * n + 1) ^ d) ^ 2 ≤
      twoPoint p 0 ((2 * n) • step i) := by
  have hne : (sphere d n).Nonempty := ⟨n • step i, mem_sphere.2 (supNorm_nsmul_step n i)⟩
  -- a point of the sphere with the largest value of the two-point function
  obtain ⟨x, hx, hmax⟩ := (sphere d n).exists_max_image (twoPoint p 0) hne
  have h1 : Real.exp (-(invCorrLength d p * n)) ≤ (2 * n + 1) ^ d * twoPoint p 0 x :=
    calc Real.exp (-(invCorrLength d p * n)) ≤ sphereMean d p n :=
          exp_neg_le_sphereMean (Fin.pos i) hp n
      _ ≤ (sphere d n).card * twoPoint p 0 x := by
          rw [← nsmul_eq_mul]
          exact (sphereMean_le_sum_twoPoint d p n).trans (Finset.sum_le_card_nsmul _ _ _ hmax)
      _ ≤ (2 * n + 1) ^ d * twoPoint p 0 x := by
          refine mul_le_mul_of_nonneg_right ?_ (twoPoint_nonneg p 0 x)
          exact_mod_cast card_sphere_le d n
  rw [← mem_sphere.1 hx] at h1 ⊢
  refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans (twoPoint_sq_le p x i)
  rwa [div_le_iff₀' (by positivity)]

/-- The two-point function at a multiple of a step:
`τ(0, k eᵢ) ≥ p exp (-λ k) / (1 + k) ^ (2 d)`. -/
theorem mul_exp_neg_div_le_twoPoint_nsmul_step (hp : 0 < p) (i : Fin d) (k : ℕ) :
    p * Real.exp (-(invCorrLength d p * k)) / (1 + k) ^ (2 * d) ≤ twoPoint p 0 (k • step i) := by
  have hl := invCorrLength_nonneg d p
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have key : ∀ n : ℕ, Real.exp (-(invCorrLength d p * (2 * n : ℕ))) / (1 + (2 * n : ℕ)) ^ (2 * d) ≤
      twoPoint p 0 ((2 * n) • step i) := fun n => by
    refine (sq_exp_neg_div_le_twoPoint hp i n).trans' (le_of_eq ?_)
    rw [div_pow, ← Real.exp_natCast_mul, ← pow_mul, mul_comm d 2]
    push_cast
    ring_nf
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · refine (key n).trans' ?_
    gcongr
    exact mul_le_of_le_one_left (Real.exp_pos _).le p.property.2
  · rw [succ_nsmul]
    refine (twoPoint_mul_le p _ _).trans' ?_
    refine (mul_le_mul (key n) (le_twoPoint_step p i) hp0 (twoPoint_nonneg ..)).trans' ?_
    rw [mul_comm (p : ℝ), mul_div_right_comm]
    gcongr <;> omega

/-- **The lower bound for the two-point function** with the inverse correlation length `λ` in the
exponent: `τ(0, x) ≥ p ^ d exp (-λ ‖x‖₁) / (1 + ‖x‖) ^ (2 d²)`. -/
theorem mul_exp_neg_div_le_twoPoint (hp : 0 < p) (x : Site d) :
    p ^ d * Real.exp (-(invCorrLength d p * oneNorm x)) / (1 + supNorm x) ^ (2 * d ^ 2) ≤
      twoPoint p 0 x := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  refine (prod_twoPoint_nsmul_step_le p x).trans' ?_
  calc (p : ℝ) ^ d * Real.exp (-(invCorrLength d p * oneNorm x)) / (1 + supNorm x) ^ (2 * d ^ 2)
      = ∏ i, (p * Real.exp (-(invCorrLength d p * (x i).natAbs)) /
          (1 + supNorm x : ℝ) ^ (2 * d)) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_neg_distrib,
          ← Finset.mul_sum, oneNorm, Nat.cast_sum, ← pow_mul]
        congr 2
        ring
    _ ≤ ∏ i, twoPoint p 0 ((x i).natAbs • step i) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
          (mul_exp_neg_div_le_twoPoint_nsmul_step hp i (x i).natAbs).trans' ?_
        gcongr
        exact natAbs_le_supNorm x i

/-- **The two-point function within the correlation length**: if `λ ‖x‖ ≤ 1`, then
`τ(0, x) ≥ 3⁻ᵈ p ^ d (1 + ‖x‖) ^ (-2 d²)`. -/
theorem div_le_twoPoint_of_mul_le_one (hp : 0 < p) {x : Site d}
    (h : invCorrLength d p * supNorm x ≤ 1) :
    (p : ℝ) ^ d / (3 ^ d * (1 + supNorm x) ^ (2 * d ^ 2)) ≤ twoPoint p 0 x := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  refine (mul_exp_neg_div_le_twoPoint hp x).trans' ?_
  rw [← div_div, div_eq_mul_inv ((p : ℝ) ^ d)]
  gcongr
  have h1 : invCorrLength d p * oneNorm x ≤ d := by
    calc invCorrLength d p * oneNorm x ≤ invCorrLength d p * (d * supNorm x : ℕ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast oneNorm_le_mul_supNorm x)
            (invCorrLength_nonneg d p)
      _ = d * (invCorrLength d p * supNorm x) := by push_cast; ring
      _ ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg d) h
  rw [Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 h1).trans ?_)
  rw [← mul_one (d : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le d

end Percolation.Lattice
