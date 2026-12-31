/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Rates
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Percolation.Network.CrossingRate
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Unordered pairs and rates seen from a bond

A bond spans at most one pair of distinct classes. Consequently a sum weighted by the
crossing rates can be computed by choosing a bond instead of a pair. The partition need
not be a connectivity partition. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Class pairs under contraction -/

open Finset Function

namespace Setoid

variable {V W : Type*} (π : Setoid W) (q : V → W)

/-- A surjection induces a bijection on unordered pairs of distinct classes of a partition
and its pullback, so a sum over such pairs can be evaluated on either vertex set. -/
theorem sum_classPairs_comap [Finite V] [Finite W] {M : Type*} [AddCommMonoid M]
    (hq : Surjective q) (f : Sym2 (Quotient π) → M) :
    ∑ P ∈ (π.comap q).classPairs, f (P.map (Quotient.map' q fun _ _ h => h)) =
      ∑ P ∈ π.classPairs, f P := by
  let j : Quotient (π.comap q) → Quotient π := Quotient.map' q fun _ _ h => h
  have hinj : Injective j :=
    (lift_injective_iff_ker_eq_of_le (comap_eq (r := π) (f := q)).le).2 comap_eq.symm
  have hsurj : Surjective j :=
    Quotient.map_surjective (sa := π.comap q) (sb := π) (f := q) (fun _ _ h => h) hq
  have hpairs : Surjective (Sym2.map j) := by
    apply Quot.map_surjective
    exact hsurj.prodMap hsurj
  refine sum_bijective (Sym2.map j) ⟨Sym2.map.injective hinj, hpairs⟩ ?_ fun _ _ => rfl
  intro P
  rw [mem_classPairs, mem_classPairs, Sym2.isDiag_map hinj]

end Setoid

/-! ### Crossing rates viewed from a bond -/

open Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E} {π : Setoid V}

/-- An open hyperedge cannot cross a pair of distinct open clusters. -/
theorem not_crosses_of_open {ω : E → Bool} {e : E} (he : ω e = true)
    {P : Sym2 (Quotient (G.conn ω))} (hP : ¬P.IsDiag) : ¬G.Crosses (G.conn ω) e P := by
  rintro ⟨x, hx, y, hy, rfl⟩
  exact hP (Sym2.mk_isDiag_iff.2 (Quotient.sound (conn_of_mem_members he hx hy)))

/-- A bond can meet at most one unordered pair of distinct classes. -/
theorem IsBond.crosses_unique (hG : G.IsBond) {e : E} {P Q : Sym2 (Quotient π)}
    (hP : ¬P.IsDiag) (hQ : ¬Q.IsDiag) (hp : G.Crosses π e P) (hq : G.Crosses π e Q) : P = Q := by
  obtain ⟨x, hx, y, hy, rfl⟩ := hp
  obtain ⟨u, hu, v, hv, rfl⟩ := hq
  have hxy : x ≠ y := fun h => hP (by simp [h])
  have huv : u ≠ v := fun h => hQ (by simp [h])
  rcases hG.eq_or_eq_of_mem hx hy hxy hu with rfl | rfl <;>
    rcases hG.eq_or_eq_of_mem hx hy hxy hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

/-- A bond spanning two distinct classes has exactly two members. -/
theorem IsBond.card_eq_two_of_crosses (hG : G.IsBond) {e : E} {P : Sym2 (Quotient π)}
    (hP : ¬P.IsDiag) (he : G.Crosses π e P) : #(G.members e) = 2 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := he
  exact le_antisymm (hG e) (Finset.one_lt_card.2 ⟨x, hx, y, hy, fun h => hP (by simp [h])⟩)

variable [Finite V]

/-- A hyperedge crosses a distinct pair precisely when its members are not all equivalent. -/
theorem exists_crosses_iff (G : Network V E) (π : Setoid V) (e : E) :
    (∃ P ∈ π.classPairs, G.Crosses π e P) ↔ ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬π x y := by
  constructor
  · rintro ⟨_, hP, x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, fun h => Setoid.mk_mem_classPairs.1 hP (Quotient.sound h)⟩
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨s(⟦x⟧, ⟦y⟧), Setoid.mk_mem_classPairs.2 (mt Quotient.exact h), x, hx, y, hy, rfl⟩

variable [Fintype E] {r : E → ℝ}

omit [Finite V] in
/-- A crossing rate is bounded by the total rate. -/
theorem crossingRate_le_sum (G : Network V E) (hr : ∀ e, 0 ≤ r e) (π : Setoid V)
    (P : Sym2 (Quotient π)) : G.crossingRate r π P ≤ ∑ e, r e := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => hr e

open Classical in
/-- Rate of the pair spanned by a bond, zero if the bond is internal to a class.
For a hyperedge spanning several pairs this selects one of them. -/
noncomputable def edgeCrossingRate (G : Network V E) (r : E → ℝ) (π : Setoid V) (e : E) : ℝ :=
  if h : ∃ P ∈ π.classPairs, G.Crosses π e P then G.crossingRate r π h.choose else 0

/-- Read the crossing rate from any bond joining the pair. -/
theorem IsBond.edgeCrossingRate_eq (hG : G.IsBond) (r : E → ℝ) {e : E}
    {P : Sym2 (Quotient π)} (hP : P ∈ π.classPairs) (he : G.Crosses π e P) :
    G.edgeCrossingRate r π e = G.crossingRate r π P := by
  have h : ∃ Q ∈ π.classPairs, G.Crosses π e Q := ⟨P, hP, he⟩
  rw [edgeCrossingRate, dite_eq_left h, hG.crosses_unique (Setoid.mem_classPairs.1 h.choose_spec.1)
    (Setoid.mem_classPairs.1 hP) h.choose_spec.2 he]

/-- Internal edges have zero crossing rate. -/
theorem edgeCrossingRate_eq_zero (r : E → ℝ) {e : E}
    (h : ¬∃ P ∈ π.classPairs, G.Crosses π e P) : G.edgeCrossingRate r π e = 0 := by
  rw [edgeCrossingRate, dite_eq_right h]

/-- The rate viewed from an edge is nonnegative. -/
theorem edgeCrossingRate_nonneg (G : Network V E) (hr : ∀ e, 0 ≤ r e) (π : Setoid V) (e : E) :
    0 ≤ G.edgeCrossingRate r π e := by
  unfold edgeCrossingRate
  split
  · exact G.crossingRate_nonneg hr _ _
  · exact le_rfl

open Classical in
/-- Switch from a rate-weighted sum over pairs to a rate-weighted sum over bonds. -/
theorem IsBond.sum_crossingRate_mul (hG : G.IsBond) (r : E → ℝ) (π : Setoid V)
    (g : Sym2 (Quotient π) → ℝ) :
    ∑ P ∈ π.classPairs, G.crossingRate r π P * g P =
      ∑ e, r e * (if h : ∃ P ∈ π.classPairs, G.Crosses π e P then g h.choose else 0) := by
  classical
  simp_rw [crossingRate_def, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem h.choose h.choose_spec.1]
    · rw [ite_eq_left h.choose_spec.2]
    · intro P hP hne
      exact ite_eq_right fun hp => hne (hG.crosses_unique (Setoid.mem_classPairs.1 hP)
        (Setoid.mem_classPairs.1 h.choose_spec.1) hp h.choose_spec.2)
  · rw [mul_zero]
    exact sum_eq_zero fun P hP => ite_eq_right fun he => h ⟨P, hP, he⟩

/-- The sum over unordered pairs counts each non-internal bond once. -/
theorem IsBond.sum_crossingRate_le (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (π : Setoid V) :
    ∑ P ∈ π.classPairs, G.crossingRate r π P ≤ ∑ e, r e := by
  have h := hG.sum_crossingRate_mul r π (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  refine sum_le_sum fun e _ => ?_
  split
  · rw [mul_one]
  · rw [mul_zero]; exact hr e

/-- The second moment over pairs is the first moment seen from a random bond. -/
theorem IsBond.sum_crossingRate_sq_eq (hG : G.IsBond) (r : E → ℝ) (π : Setoid V) :
    ∑ P ∈ π.classPairs, G.crossingRate r π P ^ 2 = ∑ e, r e * G.edgeCrossingRate r π e := by
  simpa only [sq, edgeCrossingRate] using hG.sum_crossingRate_mul r π (G.crossingRate r π)

end Percolation.Network

namespace Percolation.CrossingRate

/-- Reciprocal tail factor at the logarithmic threshold `v`. -/
noncomputable def crossingTailPsi (v : ℝ) : ℝ :=
  Real.exp (5 * max ((v / 9800) ^ (3 / 5 : ℝ) - 1) 0)

/-- The reciprocal tail factor is positive. -/
theorem crossingTailPsi_pos (v : ℝ) : 0 < crossingTailPsi v := Real.exp_pos _

/-- The reciprocal tail factor is at least one. -/
theorem one_le_crossingTailPsi (v : ℝ) : 1 ≤ crossingTailPsi v :=
  Real.one_le_exp (mul_nonneg (by norm_num) (le_max_right _ _))

/-- There is no loss below the logarithmic cutoff. -/
theorem crossingTailPsi_eq_one_of_le {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 9800) :
    crossingTailPsi v = 1 := by
  have h := Real.rpow_le_one (div_nonneg hv (by norm_num : (0 : ℝ) ≤ 9800))
    (div_le_one_of_le₀ hv' (by norm_num)) (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [crossingTailPsi, max_eq_right (sub_nonpos.2 h), mul_zero, Real.exp_zero]

/-- At zero the reciprocal factor is one. -/
@[simp]
theorem crossingTailPsi_zero : crossingTailPsi 0 = 1 :=
  crossingTailPsi_eq_one_of_le le_rfl (by norm_num)

/-- Increasing the cutoff can only increase the reciprocal tail factor. -/
theorem crossingTailPsi_mono : MonotoneOn crossingTailPsi (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  unfold crossingTailPsi
  gcongr

/-- A linear majorant for the logarithm of the reciprocal tail factor. -/
theorem log_crossingTailPsi_le {v : ℝ} (hv : 0 ≤ v) :
    Real.log (crossingTailPsi v) ≤ 5 * v / 9800 := by
  rcases le_or_gt v 9800 with h | h
  · rw [crossingTailPsi_eq_one_of_le hv h, Real.log_one]
    positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le ((one_le_div (by norm_num)).2 h.le)
    (by norm_num : (3 / 5 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hpow
  rw [crossingTailPsi, Real.log_exp, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (max_le ((sub_le_self _ zero_le_one).trans hpow)
    (by positivity)) (by norm_num)

end Percolation.CrossingRate
