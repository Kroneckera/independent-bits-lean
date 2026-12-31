/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Arm
public import Percolation.Sharpness.Cayley

/-!
# Sharpness of the phase transition on `ℤ^d`

Outline: `GUIDE.md` §12.4.

The theorem of Menshikov and of Aizenman and Barsky for bond percolation on `ℤ^d`, with the proof of
Duminil-Copin and Tassion. For a finite set `S ∋ 0` of sites let `φ_p(S)` be the mean number of the
open bonds through which the cluster of `0` inside `S` leaves `S` (`Lattice.exitMean p S`).

* `Lattice.armProb_le_exitMean_pow`, `Lattice.twoPoint_le_exitMean_pow`: if `S` lies in the box of
  radius `L`, then `π_p(n) ≤ φ_p(S) ^ ⌊n / (L + 1)⌋`, and `τ_p(0, x)` has the same bound with
  `n = ‖x‖`. `Lattice.armProb_le_exp` is an exponential form with an explicit rate.
* `Lattice.lt_criticalBias_iff_exists_exitMean_lt_one`: for `d ≥ 1`, `p < p_c` exactly when
  `φ_p(S) < 1` for some finite set `S ∋ 0`.
* `Lattice.exists_armProb_le_exp`: **sharpness**, exponential decay of the one-arm probability at
  every `p < p_c`.
* `Lattice.div_le_percProb`: the **mean-field lower bound** `θ(p) ≥ (p - p_c) / (p (1 - p_c))` for
  `p ≥ p_c`.

Source: H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for
Bernoulli percolation on `ℤ^d`*, 2016.
-/

@[expose] public section

open BernoulliCube Filter MeasureTheory Topology

namespace Percolation.Lattice

variable {d : ℕ} {p q : unitInterval} {S : Finset (Site d)} {L : ℕ}

/-! ### The mean number of exits from a finite set -/

/-- The mean number `φ_p(S)` of the open bonds through which the cluster of `0` inside `S` leaves
`S`: `φ_p(S) = p ∑_{x ∈ S} (number of the bonds from x to sites outside S) P_p(0 ↔ x inside S)`. -/
noncomputable abbrev exitMean (p : unitInterval) (S : Finset (Site d)) : ℝ :=
  Network.exitMean step p S

/-- The sites one step away from a subset of a box lie in the next box. -/
theorem supNorm_le_of_mem_outerBoundary (hS : S ⊆ box d L) {z : Site d}
    (hz : z ∈ Network.outerBoundary step S) : supNorm z ≤ L + 1 := by
  obtain ⟨-, x, hx, i, rfl | rfl⟩ := Network.mem_outerBoundary.1 hz
  · simpa using (supNorm_add_le x (step i)).trans
      (Nat.add_le_add_right (mem_box.1 (hS hx)) _)
  · simpa using (supNorm_sub_le x (step i)).trans
      (Nat.add_le_add_right (mem_box.1 (hS hx)) _)

/-! ### Exponential decay -/

/-- **Exponential decay of the one-arm probability.** If the finite set `S ∋ 0` lies in the box of
radius `L`, then `π_p(n) ≤ φ_p(S) ^ ⌊n / (L + 1)⌋`. -/
theorem armProb_le_exitMean_pow (p : unitInterval) (h0 : 0 ∈ S) (hS : S ⊆ box d L) (n : ℕ) :
    armProb d p n ≤ exitMean p S ^ (n / (L + 1)) := by
  let T : ℕ → Set (Site d) := fun k => {y | k * (L + 1) ≤ supNorm y}
  have h := Network.measureReal_hitEvent_le_exitMean_pow step p h0 (T := T) (fun k y hy hyS => ?_)
    (fun k y hy z hz => ?_) (n / (L + 1))
  · refine (measureReal_mono ?_).trans h
    rintro ω ⟨x, hx, hω⟩
    refine ⟨x, ?_, hω⟩
    have hxn : supNorm x = n := mem_sphere.1 hx
    exact (Nat.div_mul_le_self n (L + 1)).trans_eq hxn.symm
  · have h1 : (k + 1) * (L + 1) ≤ supNorm y := hy
    have h2 := mem_box.1 (hS hyS)
    rw [add_mul, one_mul] at h1
    omega
  · have h1 : (k + 1) * (L + 1) ≤ supNorm y := hy
    have h2 := supNorm_le_of_mem_outerBoundary hS hz
    have h3 := supNorm_add_le z (-z + y)
    rw [add_neg_cancel_left] at h3
    rw [add_mul, one_mul] at h1
    exact show k * (L + 1) ≤ supNorm (-z + y) by omega

/-- **Exponential decay of the two-point function.** If the finite set `S ∋ 0` lies in the box of
radius `L`, then `τ_p(0, x) ≤ φ_p(S) ^ ⌊‖x‖ / (L + 1)⌋`. -/
theorem twoPoint_le_exitMean_pow (p : unitInterval) (h0 : 0 ∈ S) (hS : S ⊆ box d L) (x : Site d) :
    twoPoint p 0 x ≤ exitMean p S ^ (supNorm x / (L + 1)) :=
  (twoPoint_le_armProb p x).trans (armProb_le_exitMean_pow p h0 hS (supNorm x))

/-- A site has no open bond with probability `(1 - p) ^ (2 d)`, so `π_p(n) ≤ 1 - (1 - p) ^ (2 d)`
for `n ≥ 1`. -/
theorem armProb_le_one_sub_pow (p : unitInterval) {n : ℕ} (hn : n ≠ 0) :
    armProb d p n ≤ 1 - (1 - p : ℝ) ^ (2 * d) := by
  have h : (1 - p : ℝ) ^ (2 * d) ≤
      (law d p).real {ω | ∃ x ∈ sphere d n, (network d).conn ω 0 x}ᶜ := by
    rw [← card_incidentBonds (0 : Site d), ← Finset.prod_const,
      ← bernMeasure_forall_mem_false (fun _ : Bond d => p)]
    refine measureReal_mono fun ω hω ⟨x, hx, h⟩ => ?_
    have hx0 : (0 : Site d) ≠ x := by
      rintro rfl
      exact hn (by simpa using (mem_sphere.1 hx).symm)
    obtain ⟨e, he, h0, -⟩ := Network.exists_mem_members_of_conn h hx0
    exact absurd he (by simp [hω e (mem_incidentBonds.2 h0)])
  rw [probReal_compl_eq_one_sub (measurableSet_setOf_arm d n)] at h
  exact le_sub_comm.1 h

/-- **Exponential decay with an explicit rate and no prefactor.** Let the finite set `S ∋ 0` lie in
the box of radius `L`, and let `0 < r ≤ 1` be at least `φ_p(S)` and `1 - (1 - p) ^ (2 d)`. Then
`π_p(n) ≤ exp (-c n)` with `c = -ln r / (2 (L + 1))`. -/
theorem armProb_le_exp {r : ℝ} (h0 : 0 ∈ S) (hS : S ⊆ box d L) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : exitMean p S ≤ r) (hr' : 1 - (1 - p : ℝ) ^ (2 * d) ≤ r) (n : ℕ) :
    armProb d p n ≤ Real.exp (-(-Real.log r / (2 * (L + 1)) * n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h1 : armProb d p n ≤ r ^ max 1 (n / (L + 1)) := by
    rcases Nat.eq_zero_or_pos (n / (L + 1)) with h | h
    · simpa [h] using (armProb_le_one_sub_pow p hn).trans hr'
    · rw [max_eq_right h]
      exact (armProb_le_exitMean_pow p h0 hS n).trans
        (pow_le_pow_left₀ (Network.exitMean_nonneg step p S) hr _)
  have h2 : (n : ℝ) / (2 * (L + 1)) ≤ (max 1 (n / (L + 1)) : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    have h := Nat.lt_mul_div_succ n L.succ_pos
    have h' : n ≤ max 1 (n / (L + 1)) * (2 * (L + 1)) := by
      have h3 : n / (L + 1) + 1 ≤ max 1 (n / (L + 1)) * 2 := by omega
      calc n ≤ (L + 1) * (n / (L + 1) + 1) := h.le
        _ ≤ (L + 1) * (max 1 (n / (L + 1)) * 2) := Nat.mul_le_mul_left _ h3
        _ = max 1 (n / (L + 1)) * (2 * (L + 1)) := by ring
    exact_mod_cast h'
  refine h1.trans ?_
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0]
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonpos_left h2 (Real.log_nonpos hr0.le hr1)).trans_eq ?_)
  ring

/-! ### The critical bias -/

/-- If `φ_p(S) < 1` for a finite set `S ∋ 0`, then there is no percolation at `p`. -/
theorem percProb_eq_zero_of_exitMean_lt_one (h0 : 0 ∈ S) (h1 : exitMean p S < 1) :
    percProb d p = 0 :=
  Network.measureReal_infinite_eq_zero step p h0 h1

/-- Below the critical bias some finite set `S ∋ 0` has `φ_p(S) < 1`. -/
theorem exists_exitMean_lt_one (h : p < criticalBias d) :
    ∃ S : Finset (Site d), 0 ∈ S ∧ exitMean p S < 1 := by
  by_contra! hS
  obtain ⟨q, hpq, hq⟩ := exists_between h
  have hpq' : (p : ℝ) < q := hpq
  have hq' : (q : ℝ) ≤ 1 := q.property.2
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have h1 : (q - p : ℝ) / (q * (1 - p)) ≤ percProb d q :=
    Network.div_le_measureReal_infinite step hpq.le hS
  have h2 : (0 : ℝ) < (q - p) / (q * (1 - p)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  exact (h2.trans_le h1).ne' (percProb_eq_zero_of_lt hq)

/-- If the critical bias is smaller than one, then `φ(S) ≥ 1` at the critical bias for every finite
set `S ∋ 0`. -/
theorem one_le_exitMean_criticalBias (h : criticalBias d < 1) (h0 : 0 ∈ S) :
    1 ≤ exitMean (criticalBias d) S := by
  by_contra! hlt
  have hev : ∀ᶠ q in 𝓝 (criticalBias d), exitMean q S < 1 :=
    (Network.continuous_exitMean step S).continuousAt.eventually_lt continuousAt_const hlt
  have : (𝓝[>] criticalBias d).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h⟩
  obtain ⟨q, hq, hcq⟩ : ∃ q, exitMean q S < 1 ∧ criticalBias d < q :=
    ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (criticalBias d) ∈ 𝓝[>] criticalBias d)).exists
  exact (percProb_pos_of_lt hcq).ne' (percProb_eq_zero_of_exitMean_lt_one h0 hq)

/-- **The mean-field lower bound**: `θ(p) ≥ (p - p_c) / (p (1 - p_c))` for `p ≥ p_c`. -/
theorem div_le_percProb (h : criticalBias d ≤ p) :
    (p - criticalBias d : ℝ) / (p * (1 - criticalBias d)) ≤ percProb d p := by
  rcases h.eq_or_lt with h | h
  · rw [h, sub_self, zero_div]
    exact percProb_nonneg d p
  · exact Network.div_le_measureReal_infinite step h.le fun S h0 =>
      one_le_exitMean_criticalBias (h.trans_le p.property.2) h0

/-- For `d ≥ 1` and `p ≥ p_c` every finite set `S ∋ 0` has `φ_p(S) ≥ 1`. -/
theorem one_le_exitMean (hd : 0 < d) (h : criticalBias d ≤ p) (h0 : 0 ∈ S) :
    1 ≤ exitMean p S := by
  rcases (show criticalBias d ≤ 1 from (criticalBias d).property.2).eq_or_lt with h1 | h1
  · obtain rfl : p = 1 := le_antisymm p.property.2 (h1 ▸ h)
    by_contra! hlt
    simpa [percProb_one hd] using percProb_eq_zero_of_exitMean_lt_one h0 hlt
  · exact (one_le_exitMean_criticalBias h1 h0).trans (Network.exitMean_mono step h S)

/-- **The finite criterion for the subcritical phase**: for `d ≥ 1` the bias `p` lies below the
critical bias exactly when `φ_p(S) < 1` for some finite set `S ∋ 0`. -/
theorem lt_criticalBias_iff_exists_exitMean_lt_one (hd : 0 < d) :
    p < criticalBias d ↔ ∃ S : Finset (Site d), 0 ∈ S ∧ exitMean p S < 1 :=
  ⟨exists_exitMean_lt_one, fun ⟨_, h0, h1⟩ => lt_of_not_ge fun h =>
    h1.not_ge (one_le_exitMean hd h h0)⟩

/-- **Sharpness of the phase transition** (Menshikov; Aizenman and Barsky). Below the critical bias
the one-arm probability decays exponentially: for every `p < p_c` there is `c > 0` such that
`π_p(n) ≤ exp (-c n)` for all `n`. -/
theorem exists_armProb_le_exp (h : p < criticalBias d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, armProb d p n ≤ Real.exp (-(c * n)) := by
  obtain ⟨S, h0, h1⟩ := exists_exitMean_lt_one h
  obtain ⟨L, hL⟩ := exists_subset_box S
  have hp1 : (p : ℝ) < 1 := show p < 1 from h.trans_le unitInterval.le_one'
  have h2 : 1 - (1 - p : ℝ) ^ (2 * d) < 1 := sub_lt_self 1 (pow_pos (sub_pos.2 hp1) _)
  let r : ℝ := max (1 / 2) (max (exitMean p S) (1 - (1 - p : ℝ) ^ (2 * d)))
  have hr0 : 0 < r := one_half_pos.trans_le (le_max_left _ _)
  have hr1 : r < 1 := max_lt one_half_lt_one (max_lt h1 h2)
  exact ⟨-Real.log r / (2 * (L + 1)),
    div_pos (neg_pos.2 (Real.log_neg hr0 hr1)) (by positivity),
    armProb_le_exp h0 hL hr0 hr1.le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Percolation.Lattice
