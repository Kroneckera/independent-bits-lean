/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.TailDefs
public import Percolation.Giant.CrossingRate.TruncationLoss

/-!
# Designation and the candidate rate of a pair

Group the designated bonds by their full pair of clusters. The candidate bonds in that pair
contribute a fraction `p` of its rate `R`. Applying the tangent to the square before summing
charges the loss from discarding small `p` only to designated bonds. See `GUIDE.md` §8.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} {G : Network V E}

private theorem forall_members_iff_of_crosses (hG : G.IsBond) {π : Setoid V} {e : E}
    {P : Sym2 (Quotient π)} (hP : ¬P.IsDiag) (he : G.Crosses π e P)
    (p : Quotient π → Prop) :
    (∀ x ∈ G.members e, p ⟦x⟧) ↔ ∀ C ∈ P, p C := by
  obtain ⟨x, hx, y, hy, rfl⟩ := he
  have hxy : x ≠ y := fun h => hP (by simp [h])
  constructor
  · intro h C hC
    rcases Sym2.mem_iff.mp hC with rfl | rfl
    · exact h x hx
    · exact h y hy
  · intro h z hz
    rcases hG.eq_or_eq_of_mem hx hy hxy hz with rfl | rfl
    · exact h _ (Sym2.mem_mk_left _ _)
    · exact h _ (Sym2.mem_mk_right _ _)

variable [Fintype V] [Fintype E] [DecidableEq V] {r : E → ℝ}

open Classical in
/-- Sum of squared candidate rates on full pairs clearing both the rate and fraction cutoffs.
The candidate test uses `k₁`, but the pair and its crossing rate are read from `k`. -/
noncomputable def pairMoment (G : Network V E) (r : E → ℝ) (n s : ℝ) (k₁ k : E → ℕ) : ℝ :=
  ∑ P ∈ (G.conn (openOfCount k)).classPairs,
    if Real.exp n ≤ G.crossingRate r (G.conn (openOfCount k)) P ∧
        Real.exp (-10) ≤ candFrac G r s k₁ k P then
      (candFrac G r s k₁ k P * G.crossingRate r (G.conn (openOfCount k)) P) ^ 2
    else 0

/-- Increasing the candidate threshold can only decrease the truncated second moment. -/
theorem pairMoment_antitone (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n : ℝ) (k₁ k : E → ℕ) :
    Antitone fun s => pairMoment G r n s k₁ k := by
  intro s t hst
  unfold pairMoment
  refine sum_le_sum fun P _ => ?_
  have hp := candFrac_anti hr G hst k₁ k P
  have hR := G.crossingRate_nonneg hr (G.conn (openOfCount k)) P
  split_ifs with ht hs
  · exact pow_le_pow_left₀ (mul_nonneg (candFrac_nonneg hr G t k₁ k P) hR)
      (mul_le_mul_of_nonneg_right hp hR) 2
  · exact (hs ⟨ht.1, ht.2.trans hp⟩).elim
  · exact sq_nonneg _
  · exact le_rfl

/-- On a bond network the squared total rate bounds every truncated pair moment. -/
theorem pairMoment_mem (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (n s : ℝ) (k₁ k : E → ℕ) :
    pairMoment G r n s k₁ k ∈ Set.Icc 0 ((∑ e, r e) ^ 2) := by
  let π := G.conn (openOfCount k)
  constructor
  · refine sum_nonneg fun P _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl
  calc
    pairMoment G r n s k₁ k ≤ ∑ P ∈ π.classPairs, G.crossingRate r π P ^ 2 := by
      refine sum_le_sum fun P _ => ?_
      split
      · rw [candFrac_mul_rate hr]
        exact pow_le_pow_left₀ (sum_nonneg fun e _ => hr e)
          (candidate_sum_le_crossingRate hr G s k₁ k P) 2
      · exact sq_nonneg _
    _ ≤ (∑ e, r e) ^ 2 := by
      rw [hG.sum_crossingRate_sq_eq, sq, sum_mul]
      exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (edgeCrossingRate_le_sum G hr π e)
        (hr e)

open Classical in
private theorem sum_mul_desigWeight (hG : G.IsBond) (ρ r : E → ℝ) (n : ℝ) (k : E → ℕ) :
    ∑ e, ρ e * desigWeight G r n e k =
      ∑ P ∈ (G.conn (openOfCount k)).classPairs, G.crossingRate ρ (G.conn (openOfCount k)) P *
        if Real.exp n ≤ G.crossingRate r (G.conn (openOfCount k)) P ∧
            ∀ C ∈ P, Real.exp n / 4 ≤ (clusterAtoms G k C : ℝ) then
          G.crossingRate r (G.conn (openOfCount k)) P else 0 := by
  rw [hG.sum_crossingRate_mul]
  refine sum_congr rfl fun e _ => congrArg (ρ e * ·) ?_
  by_cases h : ∃ P ∈ (G.conn (openOfCount k)).classPairs, G.Crosses (G.conn (openOfCount k)) e P
  · have hiff := forall_members_iff_of_crosses hG (Setoid.mem_classPairs.mp h.choose_spec.1)
      h.choose_spec.2 (fun C => Real.exp n / 4 ≤ (clusterAtoms G k C : ℝ))
    simp only [desigWeight, Network.edgeCrossingRate, dite_eq_left h, hiff]
  · simp [desigWeight, Network.edgeCrossingRate, h]

private theorem truncated_sq_tangent (n c R p : ℝ) (hp : 0 ≤ p) (B : Prop) [Decidable B] :
    let W := if Real.exp n ≤ R ∧ B then R else 0
    2 * c * (p * R * W) ≤ (if Real.exp n ≤ R ∧ Real.exp (-10) ≤ p then (p * R) ^ 2 else 0) +
      (c ^ 2 + Real.exp (-20)) * (R * W) := by
  intro W
  by_cases h : Real.exp n ≤ R ∧ B
  · rw [show W = R from ite_eq_left h, mul_assoc p, ← sq, ← mul_assoc (2 * c)]
    by_cases ht : Real.exp (-10) ≤ p
    · rw [ite_eq_left ⟨h.1, ht⟩, mul_pow, ← add_mul, add_comm (p ^ 2), add_right_comm]
      exact mul_le_mul_of_nonneg_right
        ((two_mul_le_add_sq c p).trans (le_add_of_nonneg_right (Real.exp_pos _).le)) (sq_nonneg _)
    · have hp' : p ^ 2 ≤ Real.exp (-20) := by
        calc
          p ^ 2 ≤ Real.exp (-10) ^ 2 := pow_le_pow_left₀ hp (le_of_not_ge ht) _
          _ = _ := by rw [sq, ← Real.exp_add]; norm_num
      rw [ite_eq_right (fun h' => ht h'.2), zero_add]
      exact mul_le_mul_of_nonneg_right
        ((two_mul_le_add_sq c p).trans (add_le_add le_rfl hp')) (sq_nonneg _)
  · rw [show W = 0 from ite_eq_right h, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
    split
    · exact sq_nonneg _
    · exact le_rfl

open Classical in
/-- A single tangent estimate for the candidate-weighted and unrestricted designated sums.
Pairs with candidate fraction below `exp (-10)` cost at most `exp (-20)` times the latter. -/
theorem candidate_sum_le_pairMoment_add (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (n s c : ℝ)
    (k₁ k : E → ℕ) :
    2 * c * (∑ e, r e * if IsCandidate G s e k₁ then desigWeight G r n e k else 0) ≤
      pairMoment G r n s k₁ k + (c ^ 2 + Real.exp (-20)) * ∑ e, r e * desigWeight G r n e k := by
  have hrestrict : (∑ e, r e * if IsCandidate G s e k₁ then desigWeight G r n e k else 0) =
      ∑ e, (if IsCandidate G s e k₁ then r e else 0) * desigWeight G r n e k := by
    simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [hrestrict, sum_mul_desigWeight hG, sum_mul_desigWeight hG, pairMoment, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  have heq : G.crossingRate (fun e => if IsCandidate G s e k₁ then r e else 0)
      (G.conn (openOfCount k)) P =
      candFrac G r s k₁ k P * G.crossingRate r (G.conn (openOfCount k)) P := by
    rw [Network.crossingRate_def, ← sum_filter, filter_filter, candFrac_mul_rate hr]
  rw [heq]
  exact truncated_sq_tangent n c _ _ (candFrac_nonneg hr G s k₁ k P) _

end Percolation.CrossingRate
