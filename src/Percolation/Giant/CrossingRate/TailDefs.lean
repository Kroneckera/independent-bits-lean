/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms

/-!
# Tail moments, candidate edges and their rate fractions

A candidate fraction is in the unit interval and decreases with the threshold. Its product
with the full rate recovers the rate contributed by candidates, even on a pair of rate zero.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Tail moments and candidate edges -/

open Finset BernoulliCube ProbabilityTheory

namespace Percolation.CrossingRate

universe u v

variable {V : Type u} {E : Type v} [Fintype E]

/-- The normalized tail at logarithmic level `n`; level zero denotes the entire moment. -/
noncomputable def normTailMoment [Finite V] [DecidableEq E] (G : Network V E) (r : E → ℝ)
    (n : ℝ) : ℝ :=
  if ∑ e, r e = 0 then 0
  else if n ≤ 0 then
    (∑ e, r e)⁻¹ * bernExp (rateBias r) fun ω =>
      ∑ P ∈ (G.conn ω).classPairs, G.crossingRate r (G.conn ω) P ^ 2
  else
    (∑ e, r e)⁻¹ * bernExp (rateBias r) fun ω =>
      ∑ P ∈ (G.conn ω).classPairs,
        if Real.exp n ≤ G.crossingRate r (G.conn ω) P then G.crossingRate r (G.conn ω) P ^ 2 else 0

/-- A common upper bound at all levels, over networks of bounded total rate in two fixed
universes. Both universes are preserved by taking subtypes and quotienting the vertices. -/
def IsTailBound (M B : ℝ) : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)
    (r : E → ℝ), G.IsBond → (∀ e, #(G.members e) = 2) → (∀ e, 0 < r e) → ∑ e, r e ≤ M →
      ∀ m : ℝ, 0 ≤ m → crossingTailPsi m * normTailMoment G r m ≤ B

/-- Polynomial weight for averaging the logarithmic scale in the thinning argument. -/
noncomputable def scaleWeight (D L : ℝ) : ℝ := (1 - (L + 10) / (2 * D)) ^ 6

/-- The scale weight is nonnegative, including outside the averaging interval. -/
theorem scaleWeight_nonneg (D L : ℝ) : 0 ≤ scaleWeight D L := by
  unfold scaleWeight
  positivity

variable [Fintype V] [DecidableEq V]

open Classical in
/-- Weight of an edge whose crossing rate and both full cluster sizes pass their tests. -/
noncomputable def desigWeight (G : Network V E) (r : E → ℝ) (n : ℝ) (e : E) (k : E → ℕ) : ℝ :=
  if Real.exp n ≤ G.edgeCrossingRate r (G.conn (openOfCount k)) e ∧
      ∀ v ∈ G.members e, Real.exp n / 4 ≤ (clusterAtoms G k ⟦v⟧ : ℝ) then
    G.edgeCrossingRate r (G.conn (openOfCount k)) e
  else 0

/-- Designation gives a nonnegative weight. -/
theorem desigWeight_nonneg (G : Network V E) (r : E → ℝ) (n : ℝ) (e : E) (k : E → ℕ) :
    0 ≤ desigWeight G r n e k := by
  unfold desigWeight
  split_ifs with h
  · exact (Real.exp_pos _).le.trans h.1
  · exact le_rfl

/-- An edge joining two distinct retained clusters with at least `s` atoms in each. -/
def IsCandidate (G : Network V E) (s : ℝ) (e : E) (k : E → ℕ) : Prop :=
  (∃ u ∈ G.members e, ∃ v ∈ G.members e, ¬G.conn (openOfCount k) u v) ∧
    ∀ v ∈ G.members e, s ≤ (clusterAtoms G k ⟦v⟧ : ℝ)

/-- Lowering the threshold preserves candidacy. -/
theorem IsCandidate.mono {G : Network V E} {s t : ℝ} {e : E} {k : E → ℕ}
    (h : IsCandidate G t e k) (hst : s ≤ t) : IsCandidate G s e k :=
  ⟨h.1, fun v hv => hst.trans (h.2 v hv)⟩

open Classical in
/-- Fraction of a full pair's crossing rate contributed by candidate bonds. -/
noncomputable def candFrac (G : Network V E) (r : E → ℝ) (s : ℝ) (k₁ k : E → ℕ)
    (P : Sym2 (Quotient (G.conn (openOfCount k)))) : ℝ :=
  (∑ e with G.Crosses (G.conn (openOfCount k)) e P ∧ IsCandidate G s e k₁, r e) /
    G.crossingRate r (G.conn (openOfCount k)) P

end Percolation.CrossingRate

/-! ### The candidate fraction of a crossing rate -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {r : E → ℝ}

open Classical in
/-- Candidate edges contribute no more than the full crossing rate of their pair. -/
theorem candidate_sum_le_crossingRate (hr : ∀ e, 0 ≤ r e) (G : Network V E) (s : ℝ)
    (k₁ k : E → ℕ) (P : Sym2 (Quotient (G.conn (openOfCount k)))) :
    (∑ e with G.Crosses (G.conn (openOfCount k)) e P ∧ IsCandidate G s e k₁, r e) ≤
      G.crossingRate r (G.conn (openOfCount k)) P :=
  sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun _ _ h => h.1) fun e _ _ => hr e

open Classical in
/-- Undo normalization, including when the denominator vanishes. -/
theorem candFrac_mul_rate (hr : ∀ e, 0 ≤ r e) (G : Network V E) (s : ℝ) (k₁ k : E → ℕ)
    (P : Sym2 (Quotient (G.conn (openOfCount k)))) :
    candFrac G r s k₁ k P * G.crossingRate r (G.conn (openOfCount k)) P =
      ∑ e with G.Crosses (G.conn (openOfCount k)) e P ∧ IsCandidate G s e k₁, r e := by
  unfold candFrac
  by_cases h : G.crossingRate r (G.conn (openOfCount k)) P = 0
  · rw [h, mul_zero]
    exact le_antisymm (sum_nonneg fun e _ => hr e)
      ((candidate_sum_le_crossingRate hr G s k₁ k P).trans_eq h)
  · exact div_mul_cancel₀ _ h

/-- A candidate fraction cannot be negative. -/
theorem candFrac_nonneg (hr : ∀ e, 0 ≤ r e) (G : Network V E) (s : ℝ) (k₁ k : E → ℕ)
    (P : Sym2 (Quotient (G.conn (openOfCount k)))) : 0 ≤ candFrac G r s k₁ k P :=
  div_nonneg (sum_nonneg fun e _ => hr e) (G.crossingRate_nonneg hr _ _)

/-- The fraction of rate contributed by candidates is at most one. -/
theorem candFrac_le_one (hr : ∀ e, 0 ≤ r e) (G : Network V E) (s : ℝ) (k₁ k : E → ℕ)
    (P : Sym2 (Quotient (G.conn (openOfCount k)))) : candFrac G r s k₁ k P ≤ 1 :=
  div_le_one_of_le₀ (candidate_sum_le_crossingRate hr G s k₁ k P) (G.crossingRate_nonneg hr _ _)

/-- Raising the cluster-size threshold removes candidates. -/
theorem candFrac_anti (hr : ∀ e, 0 ≤ r e) (G : Network V E) {s t : ℝ} (hst : s ≤ t)
    (k₁ k : E → ℕ) (P : Sym2 (Quotient (G.conn (openOfCount k)))) :
    candFrac G r t k₁ k P ≤ candFrac G r s k₁ k P := by
  classical
  refine div_le_div_of_nonneg_right ?_ (G.crossingRate_nonneg hr _ _)
  exact sum_le_sum_of_subset_of_nonneg
    (monotone_filter_right _ fun _ _ h => ⟨h.1, h.2.mono hst⟩) fun e _ _ => hr e

end Percolation.CrossingRate
