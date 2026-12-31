/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Alternative

/-!
# The phase transition is continuous

Outline: `GUIDE.md` §12.15.

Let `d ≥ 2`, let `θ(p)` be the percolation probability of bond percolation on `ℤ^d`, and let
`π_p(n)` be the one-arm probability. The supercritical phase has a finite certificate: `p > p_c`
holds exactly when `n π_p(n) ^ A > C` for some `n`. For a fixed `n` this is a strict inequality for
a continuous function of `p`, so it fails at `p_c`, and there is no infinite cluster at `p_c`.

* `Lattice.mul_armProb_pow_le_or_armProb_pow_le`: the **alternative at one scale**. For all `p` and
  `n`, either `n π_p(n) ^ A ≤ C`, or `π_p(n) ^ (a + b) ≤ (2 d) ^ a C θ(p)`.
  `Lattice.exists_mul_armProb_pow_le_or_armProb_pow_le` has the form `n π_p(n) ^ A' ≤ C'` or
  `π_p(n) ^ (d A') ≤ C' θ(p)`, with two larger constants.
* `Lattice.percProb_pos_of_armConst_lt`, `Lattice.criticalBias_lt_iff_exists_armConst_lt`: the
  certificate gives an infinite cluster, and it exists at some scale exactly when `p > p_c`.
* `Lattice.mul_armProb_criticalBias_pow_le`: at `p_c` the one-arm probability decays at least like a
  power of the distance, `n π(n) ^ A ≤ C`.
* `Lattice.percProb_criticalBias_eq_zero`, `Lattice.continuousAt_percProb_criticalBias`:
  `θ(p_c) = 0`, and `θ` is continuous at `p_c`.

The constants `A = armExp d`, `a = biasExp d`, `b = valueExp d` and `C = armConst d` are those of
the finite-scale alternative for the two-point function
(`Percolation/Lattice/Phase/Alternative.lean`), from which everything here follows. Polynomial decay
at `p_c` in dimensions `d ≥ 3` is due to Y. Feng, *Polynomial decay of the one-arm probability for
critical percolation in dimensions three and higher* (arXiv:2612.24674), and independently to Demin.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {n : ℕ}

/-! ### The alternative at one scale -/

/-- A lower bound for the two-point function that holds at all distances is a lower bound for the
percolation probability. -/
theorem le_percProb_of_forall_le_twoPoint (hd : 0 < d) {c : ℝ}
    (h : ∀ y : Site d, c ≤ twoPoint p 0 y) : c ≤ percProb d p :=
  ge_of_tendsto' (tendsto_armProb d p) fun n =>
    (h (n • step ⟨0, hd⟩)).trans ((twoPoint_le_armProb p _).trans_eq (by rw [supNorm_nsmul_step]))

/-- An arm of positive length needs an open bond at `0`: `π_p(n) ≤ 2 d p` for `n ≥ 1`. -/
theorem armProb_le_two_mul (d : ℕ) (p : unitInterval) (hn : 0 < n) :
    armProb d p n ≤ 2 * d * p :=
  (armProb_antitone d p hn).trans (by simpa using armProb_succ_le_mul_pow d p 0)

/-- **The alternative at one scale.** Let `d ≥ 2`. At every bias `p ∈ [0, 1]` and for every `n`
the one-arm probability `π(n)` satisfies `n π(n) ^ A ≤ C` or `π(n) ^ (a + b) ≤ (2 d) ^ a C θ(p)`.
The constants `A = armExp d`, `a = biasExp d`, `b = valueExp d` and `C = armConst d` depend only on
the dimension. -/
theorem mul_armProb_pow_le_or_armProb_pow_le (hd : 2 ≤ d) (p : unitInterval) (n : ℕ) :
    n * armProb d p n ^ armExp d ≤ armConst d ∨
      armProb d p n ^ (biasExp d + valueExp d) ≤
        (2 * d) ^ biasExp d * armConst d * percProb d p := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact .inl (by simp)
  have hle := armProb_le_two_mul d p hn
  rcases (armProb_nonneg d p n).eq_or_lt with h0 | ht
  · exact .inl (by simp [← h0, (armExp_pos d).ne'])
  have hp : 0 < p := unitInterval.pos_iff_ne_zero.2 fun h =>
    (ht.trans_le hle).ne' (by simp [h])
  refine (mul_pow_le_or_forall_le_twoPoint hd hp ht (armProb_le_one d p n) le_rfl).imp_right
    fun ⟨_, h⟩ => ?_
  have hC : (0 : ℝ) < armConst d := by exact_mod_cast one_le_armConst d
  have h1 : (p : ℝ) ^ biasExp d * armProb d p n ^ valueExp d ≤ armConst d * percProb d p :=
    (div_le_iff₀' hC).1 <| le_percProb_of_forall_le_twoPoint (by omega) fun y =>
      (div_le_iff₀' hC).2 (h y)
  calc armProb d p n ^ (biasExp d + valueExp d)
      ≤ (2 * d * p) ^ biasExp d * armProb d p n ^ valueExp d := by rw [pow_add]; gcongr
    _ = (2 * d) ^ biasExp d * (p ^ biasExp d * armProb d p n ^ valueExp d) := by
        rw [mul_pow, mul_assoc]
    _ ≤ (2 * d) ^ biasExp d * (armConst d * percProb d p) := by gcongr
    _ = (2 * d) ^ biasExp d * armConst d * percProb d p := (mul_assoc ..).symm

/-- **The alternative at one scale, with two constants.** For every dimension `d ≥ 2` there are
natural numbers `A` and `C` such that `n π(n) ^ A ≤ C` or `π(n) ^ (d A) ≤ C θ(p)`, at every bias
`p ∈ [0, 1]` and for every `n`. In the proof `A = d + 2 d (d + 1) armExp d` and
`C = (2 d) ^ (d ^ 2) armConst d`, so the bounds with `armExp d` and `armConst d` give those with `A`
and `C`. -/
theorem exists_mul_armProb_pow_le_or_armProb_pow_le (hd : 2 ≤ d) :
    ∃ A C : ℕ, armExp d ≤ A ∧ armConst d ≤ C ∧ ∀ (p : unitInterval) (n : ℕ),
      n * armProb d p n ^ A ≤ C ∨ armProb d p n ^ (d * A) ≤ C * percProb d p := by
  have hA : armExp d ≤ d + armExp d * (2 * d * (d + 1)) :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_left _ _)
  have hC : armConst d ≤ (2 * d) ^ biasExp d * armConst d :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨_, _, hA, hC, fun p n => (mul_armProb_pow_le_or_armProb_pow_le hd p n).imp
    (fun h => ?_) fun h => ?_⟩
  · refine (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg).trans (h.trans (Nat.cast_le.2 hC))
    exact pow_le_pow_of_le_one (armProb_nonneg d p n) (armProb_le_one d p n) hA
  · rw [show d * (d + armExp d * (2 * d * (d + 1))) = biasExp d + valueExp d by
      unfold biasExp valueExp; ring]
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-! ### The certificate of the supercritical phase -/

/-- **A finite certificate of percolation**: if `n π_p(n) ^ A > C` at one scale `n`, there is an
infinite cluster. -/
theorem percProb_pos_of_armConst_lt (hd : 2 ≤ d) (h : armConst d < n * armProb d p n ^ armExp d) :
    0 < percProb d p := by
  have h0 : 0 < n * armProb d p n ^ armExp d := (Nat.cast_nonneg _).trans_lt h
  have ht : 0 < armProb d p n := (armProb_nonneg d p n).lt_of_ne' fun ht => by
    simp [ht, (armExp_pos d).ne'] at h0
  exact pos_of_mul_pos_right ((pow_pos ht _).trans_le
    ((mul_armProb_pow_le_or_armProb_pow_le hd p n).resolve_left h.not_ge)) (by positivity)

/-- If the cluster of `0` is infinite with positive probability, then `n π_p(n) ^ A` is not bounded
in `n`, for every exponent `A`. -/
theorem exists_lt_mul_armProb_pow (h : 0 < percProb d p) (C : ℝ) (A : ℕ) :
    ∃ n : ℕ, C < n * armProb d p n ^ A := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / percProb d p ^ A)
  refine ⟨n, ((div_lt_iff₀ (pow_pos h A)).1 hn).trans_le ?_⟩
  gcongr
  exact percProb_le_armProb d p n

/-- The certificate at one scale gives `p > p_c`, with strict inequality: it is an open condition on
the bias. -/
theorem criticalBias_lt_of_armConst_lt (hd : 2 ≤ d)
    (h : armConst d < n * armProb d p n ^ armExp d) : criticalBias d < p := by
  have hle {q : unitInterval} (hq : armConst d < n * armProb d q n ^ armExp d) :
      criticalBias d ≤ q :=
    not_lt.1 fun hlt => (percProb_pos_of_armConst_lt hd hq).ne' (percProb_eq_zero_of_lt hlt)
  refine (hle h).lt_of_ne ?_
  rintro rfl
  have hcont : Continuous fun q => (n : ℝ) * armProb d q n ^ armExp d :=
    continuous_const.mul ((continuous_armProb d n).pow _)
  have := nhdsLT_neBot_of_exists_lt ⟨0, criticalBias_pos d⟩
  obtain ⟨q, hq, hlt⟩ := (((hcont.tendsto _).eventually_const_lt h).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Iio (criticalBias d)))).exists
  exact (hle hq).not_gt hlt

/-- **The supercritical phase is recognized at a finite scale**: `p > p_c` holds exactly when
`n π_p(n) ^ A > C` for some `n`. -/
theorem criticalBias_lt_iff_exists_armConst_lt (hd : 2 ≤ d) :
    criticalBias d < p ↔ ∃ n : ℕ, armConst d < n * armProb d p n ^ armExp d :=
  ⟨fun h => exists_lt_mul_armProb_pow (percProb_pos_of_lt h) _ _,
    fun ⟨_, h⟩ => criticalBias_lt_of_armConst_lt hd h⟩

/-! ### The critical point -/

/-- **Polynomial decay at the critical bias**: `n π(n) ^ A ≤ C` at `p_c`, for all `n`. -/
theorem mul_armProb_criticalBias_pow_le (hd : 2 ≤ d) (n : ℕ) :
    n * armProb d (criticalBias d) n ^ armExp d ≤ armConst d :=
  not_lt.1 fun h => (criticalBias_lt_of_armConst_lt hd h).false

/-- **No infinite cluster at the critical bias**: `θ(p_c) = 0` in every dimension `d ≥ 2`. -/
theorem percProb_criticalBias_eq_zero (hd : 2 ≤ d) : percProb d (criticalBias d) = 0 :=
  ((percProb_nonneg d _).eq_or_lt.resolve_right fun h =>
    let ⟨n, hn⟩ := exists_lt_mul_armProb_pow h (armConst d) (armExp d)
    hn.not_ge (mul_armProb_criticalBias_pow_le hd n)).symm

/-- The percolation probability is continuous wherever it vanishes: it is a limit from above of the
one-arm probabilities, which are continuous. -/
theorem continuousAt_percProb_of_eq_zero (h : percProb d p = 0) : ContinuousAt (percProb d) p := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun q => (ha.trans_eq h).trans_le
    (percProb_nonneg d q), fun a ha => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_armProb d p).eventually_lt_const ha).exists
  exact (((continuous_armProb d n).tendsto p).eventually_lt_const hn).mono fun q hq =>
    (percProb_le_armProb d q n).trans_lt hq

/-- **The phase transition is continuous**: the percolation probability is continuous at the
critical bias, in every dimension `d ≥ 2`. -/
theorem continuousAt_percProb_criticalBias (hd : 2 ≤ d) :
    ContinuousAt (percProb d) (criticalBias d) :=
  continuousAt_percProb_of_eq_zero (percProb_criticalBias_eq_zero hd)

end Percolation.Lattice
