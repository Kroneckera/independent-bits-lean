/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Lattice
public import Percolation.Lattice.Peierls.Main
public import Percolation.Lattice.Phase.Continuity
public import Percolation.Lattice.Phase.Test
public import Percolation.Lattice.Statements
public import Percolation.Lattice.Subcritical.AxisAsymptotics
public import Percolation.Lattice.Subcritical.Expansion.Main
public import Percolation.Lattice.Subcritical.Halving
public import Percolation.Lattice.Subcritical.Renewal.Smoothness
public import Percolation.Lattice.Subcritical.Sharpness

/-!
# Proofs of the main statements on `ℤ^d`

Outline: `GUIDE.md` §12.16.

Assembles the proofs of the propositions in `Percolation.Lattice.Statements`, with names and types
matching `PercolationChallenge.lean` and `comparator.json`.
-/

@[expose] public section

namespace Percolation

open Percolation.Lattice

/-- The phase transition is sharp, and `1 / (2 d - 1) ≤ p_c ≤ 39 / 40` for `d ≥ 2`. -/
theorem sharpPhaseTransition : SharpPhaseTransition :=
  fun d _ => ⟨fun _ hp => exists_armProb_le_exp hp, fun _ hp => div_le_percProb hp,
    fun h2 => ⟨one_div_le_criticalBias d, criticalBias_le h2⟩⟩

/-- The phase transition is continuous. -/
theorem continuousPhaseTransition : ContinuousPhaseTransition := fun d hd => by
  obtain ⟨A, C, hA, hC, h⟩ := exists_mul_armProb_pow_le_or_armProb_pow_le hd
  have hA₀ := (armExp_pos d).trans_le hA
  have hlt {p : unitInterval} {n : ℕ} (h : C < n * armProb d p n ^ A) : criticalBias d < p :=
    criticalBias_lt_of_armConst_lt hd <| (Nat.cast_le.2 hC).trans_lt <| h.trans_le <|
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (armProb_nonneg d p n) (armProb_le_one d p n) hA) n.cast_nonneg
  refine ⟨A, C, hA₀, h, fun p => ⟨fun hp => exists_lt_mul_armProb_pow (percProb_pos_of_lt hp) _ _,
    fun ⟨_, h⟩ => hlt h⟩, fun n hn => ?_, percProb_criticalBias_eq_zero hd,
    continuousAt_percProb_criticalBias hd⟩
  rw [one_div, Real.le_rpow_inv_iff_of_pos (armProb_nonneg ..) (by positivity)
    (Nat.cast_pos.2 hA₀), Real.rpow_natCast, le_div_iff₀' (Nat.cast_pos.2 hn)]
  exact not_lt.1 fun h => (hlt h).false

/-- Nearest neighbours maximize the connection probability, for biases in `(0, 1)`. -/
theorem nearestNeighbourMaximum : NearestNeighbourMaximum :=
  fun _ _ hq _ hi _ hx h₁ h₂ => connProb_add_le_connProb_step hq hi hx h₁ h₂

/-- The logarithmic correction to the decay rate and the smoothness of the tilted two-point
function, uniformly in the subcritical phase. -/
theorem uniformSubcriticalEstimates : UniformSubcriticalEstimates := fun d p hd hp hpc => by
  have hl := invCorrLength_pos hd hp hpc
  refine ⟨fun x => ⟨sub_nonneg.2 (decayRate_le_neg_log p x), ?_⟩, fun x t hx ht k i hn y hy =>
    abs_fwdDiff_iter_tilted_twoPoint_le hl hx ht k i hn hy⟩
  simpa [correctionExponent] using neg_log_twoPoint_sub_decayRate_le hl x

/-- Ornstein–Zernike decay near an axis. -/
theorem ornsteinZernikeAxis : OrnsteinZernikeAxis := fun d p hd hp hpc => by
  obtain ⟨A, V, C, hA, hV, h⟩ := exists_abs_twoPoint_sub_le hd hp hpc
  exact ⟨A, V, C, hA, hV, fun i n hn y hy => (h i n hn y hy).1⟩

/-- Inequalities between pair probabilities recognize the phase. -/
theorem phaseByPairInequalities : PhaseByPairInequalities :=
  fun _ p hd => forall_exists_chainBound_le_iff hd p

/-- Ornstein–Zernike decay in all directions, with the strict convexity of the Wulff ball. -/
theorem ornsteinZernikeAllDirections : OrnsteinZernikeAllDirections := by
  intro d hd
  obtain ⟨C, h⟩ := ornsteinZernike_allDirections d hd
  exact ⟨C, fun p hp hpc => ⟨strictConvex_wulffDecayNorm hd hp hpc, h p hp hpc⟩⟩

end Percolation
