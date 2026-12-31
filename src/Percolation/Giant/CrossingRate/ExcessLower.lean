/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterMerge
public import Percolation.Giant.CrossingRate.ScanBracket

/-!
# A lower bound for the derivative of the excess

An insertion never lowers the excess. A bond joining two clusters above the threshold
increases it by the threshold plus one. The Poisson insertion formula then bounds the
candidate rate in terms of the intensity derivative. See `GUIDE.md` §8.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

/-- Combining the old counts and adding one atom cannot lower the excess. When both
old counts reach the threshold, exactly one threshold and the new atom are gained. -/
private theorem excess_merge_gain {s : ℝ} (hs : 0 ≤ s) (a b : ℕ) :
    let g : ℕ → ℝ := fun n => max ((n : ℝ) - s) 0
    let d := g (a + b + 1) - g a - g b
    0 ≤ d ∧ (s ≤ (a : ℝ) → s ≤ (b : ℝ) → d = s + 1) := by
  dsimp only
  push_cast
  constructor
  · rw [sub_nonneg, le_sub_iff_add_le]
    rcases le_total s (a : ℝ) with ha | ha
    · rw [max_eq_left (sub_nonneg.2 ha)]
      have hb : max ((b : ℝ) - s) 0 ≤ b := max_le (sub_le_self _ hs) (Nat.cast_nonneg _)
      exact le_max_of_le_left (by linarith only [hb])
    · rw [max_eq_right (sub_nonpos.2 ha), add_zero]
      exact max_le_max (sub_le_sub_right ((le_add_of_nonneg_left (Nat.cast_nonneg a)).trans
        (le_add_of_nonneg_right zero_le_one)) s) le_rfl
  · intro ha hb
    have h : s ≤ (a : ℝ) + b + 1 := ha.trans
      ((le_add_of_nonneg_right (Nat.cast_nonneg b)).trans (le_add_of_nonneg_right zero_le_one))
    rw [max_eq_left (sub_nonneg.2 ha), max_eq_left (sub_nonneg.2 hb),
      max_eq_left (sub_nonneg.2 h)]
    ring

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Network V E} {s : ℝ}

open Classical in
/-- Compare a single insertion with the threshold test on the endpoint clusters. -/
private theorem excess_insertion_gain (hs : 0 ≤ s) (k : E → ℕ) {e : E} {x y : V}
    (he : G.members e = {x, y}) :
    let f := fun m => ∑ q : Quotient (G.conn (openOfCount m)), max ((clusterAtoms G m q : ℝ) - s) 0
    let d := f (Function.update k e (k e + 1)) - f k
    0 ≤ d ∧ (¬G.conn (openOfCount k) x y →
      s ≤ (clusterAtoms G k ⟦x⟧ : ℝ) → s ≤ (clusterAtoms G k ⟦y⟧ : ℝ) → d = s + 1) := by
  dsimp only
  rw [sum_clusterAtoms_update_succ (fun n => max ((n : ℝ) - s) 0) k he]
  split_ifs with h
  · refine ⟨sub_nonneg.2 (max_le_max ?_ le_rfl), fun h' => (h' h).elim⟩
    exact sub_le_sub_right (Nat.cast_le.2 (Nat.le_succ _)) _
  · have hg := excess_merge_gain hs (clusterAtoms G k ⟦x⟧) (clusterAtoms G k ⟦y⟧)
    exact ⟨hg.1, fun _ => hg.2⟩

open Classical in
/-- In a fixed configuration the rate-weighted excess gain pays for all qualifying pairs. -/
private theorem candidate_cost_le_gain (hG : G.IsBond) (hG2 : ∀ e, (G.members e).card = 2)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hs : 0 ≤ s) (k : E → ℕ)
    (Q : Sym2 (Quotient (G.conn (openOfCount k))) → Prop)
    (hQ : ∀ A B, Q s(A, B) → s ≤ (clusterAtoms G k A : ℝ) ∧ s ≤ (clusterAtoms G k B : ℝ)) :
    let f := fun m => ∑ q : Quotient (G.conn (openOfCount m)), max ((clusterAtoms G m q : ℝ) - s) 0
    s * (∑ P ∈ (G.conn (openOfCount k)).classPairs,
      if Q P then G.crossingRate r (G.conn (openOfCount k)) P else 0) ≤
        ∑ e, r e * (f (Function.update k e (k e + 1)) - f k) := by
  intro f
  let cost (e : E) := f (Function.update k e (k e + 1)) - f k
  have hcost (e : E) : 0 ≤ cost e := by
    obtain ⟨x, y, -, he⟩ := card_eq_two.1 (hG2 e)
    exact (excess_insertion_gain hs k he).1
  rw [mul_sum]
  refine le_trans (le_of_eq ?_)
    (hG.sum_crossingRate_mul_le hr (fun P => if Q P then s else 0) hcost ?_)
  · refine sum_congr rfl fun P _ => ?_
    rw [mul_comm, ite_mul, mul_ite, zero_mul, mul_zero]
  · intro P hP e he
    split_ifs with h
    · induction P using Sym2.ind with
      | _ A B =>
        have hne := Setoid.mk_mem_classPairs.1 hP
        obtain ⟨x, y, hxy, rfl, rfl⟩ := hG.exists_pair_of_crosses hne he
        obtain ⟨hx, hy⟩ := hQ _ _ h
        exact (le_add_of_nonneg_right zero_le_one).trans_eq
          ((excess_insertion_gain hs k hxy).2 (mt Quotient.sound hne) hx hy).symm
    · exact hcost e

/-- The derivative of the normalized excess is the mean rate-weighted insertion gain,
normalized by the total rate. It dominates the threshold times the candidate rate
with the same normalization. -/
theorem hasDerivAt_excessAtoms_lower (G : Network V E) (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (hM : 0 < ∑ e, r e)
    {s v : ℝ} (hs : 1 ≤ s) (hv0 : 0 < v) :
    open Classical in
    let f : (E → ℕ) → ℝ := fun k =>
      ∑ q : Quotient (G.conn (openOfCount k)), max ((clusterAtoms G k q : ℝ) - s) 0
    let d : ℝ := (∑ e, r e)⁻¹ * ∑ e, r e *
      poissonExp v r fun k => f (Function.update k e (k e + 1)) - f k
    HasDerivAt (fun u => excessAtoms G r u s) d v ∧
      s * candidateRate G r v s / (∑ e, r e) ≤ d := by
  classical
  intro f d
  have hr0 (e : E) := (hr e).le
  have hs0 := zero_le_one.trans hs
  have hf : PolyGrowth f := polyGrowth_sum_max_sub G hs0
  refine ⟨(hasDerivAt_poissonExp hr0 hf hv0).const_mul _, ?_⟩
  let gain (e : E) (k : E → ℕ) := r e * (f (Function.update k e (k e + 1)) - f k)
  have hg (e : E) : PolyGrowth (gain e) := by
    simpa only [gain, neg_one_mul, sub_eq_add_neg] using
      ((polyGrowth_update_succ e hf).add (hf.const_mul (-1))).const_mul (r e)
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hM.le)
  rw [candidateRate, ← poissonExp_const_mul]
  refine le_trans (b := poissonExp v r fun k => ∑ e, gain e k) ?_ (le_of_eq ?_)
  · refine poissonExp_mono hv0.le hr0 (PolyGrowth.const_mul ?_ s)
      (PolyGrowth.finset_sum univ fun e _ => hg e) fun k => ?_
    · refine polyGrowth_of_bdd hM.le fun k => ?_
      rw [abs_of_nonneg (sum_nonneg fun P _ => by
        split
        · exact G.crossingRate_nonneg hr0 _ _
        · exact le_rfl)]
      refine le_trans ?_ (hG.sum_crossingRate_le hr0 (G.conn (openOfCount k)))
      refine sum_le_sum fun P _ => ?_
      split
      · exact le_rfl
      · exact G.crossingRate_nonneg hr0 _ _
    · exact candidate_cost_le_gain hG hG2 hr0 hs0 k (fun P => P.lift
        ⟨fun A B => s ≤ (clusterAtoms G k A : ℝ) ∧ s ≤ (clusterAtoms G k B : ℝ),
          fun _ _ => propext and_comm⟩) fun _ _ h => h
  · rw [poissonExp_finset_sum univ hv0.le hr0 (f := gain) fun e _ => hg e]
    exact sum_congr rfl fun e _ => poissonExp_const_mul v r (r e) _

end Percolation.CrossingRate
