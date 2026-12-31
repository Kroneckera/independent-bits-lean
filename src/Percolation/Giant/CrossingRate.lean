/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Giant.CrossingRate.Tail

/-!
# The second moment of crossing rates

For a bond network, the expected sum of squared rates between distinct open clusters is
at most 32 times the total edge rate. The tail estimate covers every nonnegative threshold,
including zero. Only positive-rate edges with two distinct endpoints are needed in the
normalized estimate. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

open CrossingRate

namespace Network.IsBond

variable {V E : Type*}

-- On the support of the product law, a discarded edge cannot join distinct vertices.
private theorem conn_restrict_pos_bonds {G : Network V E} (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {C : Finset E}
    (hC : ∀ e, #(G.members e) = 2 → 0 < r e → e ∈ C) {ω : E → Bool}
    (hω : ∀ e, rateBias r e = 0 → ω e = false) :
    G.conn ω = (G.comp (Subtype.val : C → E)).conn (fun e => ω e) := by
  refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
  · rintro x y ⟨e, he, hx, hy⟩
    rcases eq_or_ne x y with rfl | hxy
    · exact Relation.EqvGen.refl _
    have hcard := le_antisymm (hG e) (one_lt_card.2 ⟨x, hx, y, hy, hxy⟩)
    have hp : 0 < r e := (hr e).lt_of_ne' fun h =>
      Bool.false_ne_true ((hω e (rateBias_eq_zero h)).symm.trans he)
    let i : C := ⟨e, hC e hcard hp⟩
    exact conn_of_mem_members (e := i) he hx hy
  · rintro x y ⟨e, he, hx, hy⟩
    exact conn_of_mem_members (e := e.val) he hx hy

variable [Finite V] [Fintype E] [DecidableEq E] {G : Network V E}

-- Up to one, level zero pays for every pair; above one the thresholds coincide.
private theorem bernExp_sum_sq_le_mul_normTailMoment (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 < r e) {s : ℝ} (hs : 0 ≤ s) :
    bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs with
        s ≤ G.crossingRate r (G.conn ω) P, G.crossingRate r (G.conn ω) P ^ 2) ≤
      (∑ e, r e) * normTailMoment G r (Real.posLog s) := by
  rcases isEmpty_or_nonempty E with hE | hE
  · simp only [crossingRate_def, sum_of_isEmpty, sq, zero_mul, sum_const_zero, bernExp_const,
      le_refl]
  have hsum : 0 < ∑ e, r e := sum_pos (fun e _ => hr e) univ_nonempty
  rw [normTailMoment, ite_eq_right hsum.ne']
  rcases le_or_gt s 1 with h | h
  · rw [(Real.posLog_eq_zero_iff s).2 ((abs_of_nonneg hs).trans_le h), ite_eq_left le_rfl,
      mul_inv_cancel_left₀ hsum.ne']
    refine bernExp_mono (isBias_rateBias (fun e => (hr e).le)) fun ω => ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  · rw [Real.posLog_eq_log (h.le.trans (le_abs_self s)), ite_eq_right (Real.log_pos h).not_ge,
      mul_inv_cancel_left₀ hsum.ne']
    simp only [sum_filter, Real.exp_log (zero_lt_one.trans h), le_refl]

/-- Sum the squares of the crossing rates that are at least `s`. The expectation has a
stretched exponential bound in the positive part of `log s`, valid also at `s = 0`. -/
theorem bernExp_sum_sq_crossingRate_le (hG : G.IsBond) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {s : ℝ} (hs : 0 ≤ s) :
    bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs with
        s ≤ G.crossingRate r (G.conn ω) P, G.crossingRate r (G.conn ω) P ^ 2) ≤
      32 * (∑ e, r e) * Real.exp (-(5 * max ((Real.posLog s / 9800) ^ (3 / 5 : ℝ) - 1) 0)) := by
  classical
  let C := univ.filter fun e => #(G.members e) = 2 ∧ 0 < r e
  let H := G.comp (Subtype.val : C → E)
  let ρ : C → ℝ := fun e => r e
  have hcard : ∀ e, #(H.members e) = 2 := fun e => (mem_filter.1 e.property).2.1
  have hρ : ∀ e, 0 < ρ e := fun e => (mem_filter.1 e.property).2.2
  have htotal : ∑ e, ρ e ≤ ∑ e, r e :=
    (sum_coe_sort C r).trans_le (sum_le_univ_sum_of_nonneg hr)
  have hcross (π : Setoid V) (P : Sym2 (Quotient π)) (hP : P ∈ π.classPairs) :
      H.crossingRate ρ π P = G.crossingRate r π P := by
    rw [G.crossingRate_subtype r C, crossingRate_def, filter_comm]
    exact sum_filter_of_ne fun e he hne =>
      ⟨hG.card_eq_two_of_crosses (Setoid.mem_classPairs.1 hP) (mem_filter.1 he).2,
        (hr e).lt_of_ne' hne⟩
  let F := fun ω => ∑ P ∈ (H.conn ω).classPairs with
    s ≤ H.crossingRate ρ (H.conn ω) P, H.crossingRate ρ (H.conn ω) P ^ 2
  have htail := crossingTailPsi_mul_normTailMoment_le (isBond_comp hG _) hcard hρ
    (Real.posLog_nonneg (x := s))
  calc
    _ = bernExp (rateBias ρ) F := by
      refine Eq.trans ?_ (bernExp_comp_embedding (Function.Embedding.subtype (· ∈ C))
        (rateBias r) F)
      refine bernExp_congr_of_pinned fun ω hω _ => ?_
      have hC : ∀ e, #(G.members e) = 2 → 0 < r e → e ∈ C :=
        fun e he hp => mem_filter.2 ⟨mem_univ e, he, hp⟩
      change _ = F (fun e => ω e)
      dsimp only [F]
      rw [hG.conn_restrict_pos_bonds hr hC hω, sum_filter, sum_filter]
      refine sum_congr rfl fun P hP => ?_
      rw [hcross _ P hP]
    _ ≤ (∑ e, ρ e) * normTailMoment H ρ (Real.posLog s) :=
      bernExp_sum_sq_le_mul_normTailMoment H hρ hs
    _ ≤ (∑ e, ρ e) * (32 / crossingTailPsi (Real.posLog s)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀' (crossingTailPsi_pos _)).2 htail)
        (sum_nonneg fun e _ => (hρ e).le)
    _ ≤ (∑ e, r e) * (32 / crossingTailPsi (Real.posLog s)) :=
      mul_le_mul_of_nonneg_right htotal (div_nonneg (by norm_num) (crossingTailPsi_pos _).le)
    _ = _ := by rw [← mul_div_assoc, mul_comm _ (32 : ℝ), div_eq_mul_inv, crossingTailPsi,
      Real.exp_neg]

/-- The full second moment of the crossing rates is at most 32 times the total rate. -/
theorem bernExp_sum_sq_crossingRate_le_mul_sum (hG : G.IsBond) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs,
      G.crossingRate r (G.conn ω) P ^ 2) ≤ 32 * ∑ e, r e := by
  have h := hG.bernExp_sum_sq_crossingRate_le hr (s := 0) le_rfl
  rw [Real.posLog_zero, Real.exp_neg, ← crossingTailPsi, crossingTailPsi_zero, inv_one,
    mul_one] at h
  simpa only [sum_filter, ite_eq_left (G.crossingRate_nonneg hr _ _)] using h

end Network.IsBond

end Percolation
