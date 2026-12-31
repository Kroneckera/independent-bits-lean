/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Bounded
public import PosetLaws.Undecidability.Moments.Scaling

/-!
# The testing domains

For polynomials of positive incidence degree, validity is the same on all the usual testing
domains (GUIDE.md §10.4).

Statement in words (`validity_domains`): if every index lies in exactly `r ≥ 1` factors of every
monomial, validity on `M_n` is equivalent to validity on `C_n`, on increasing indicators, on
functions of mean one, and on the closures of the first three moment sets. Separate positive
rescalings multiply every monomial by the same positive product
(`eval_scale_of_hasIncidenceDegree`), so it suffices to test bounded functions, or functions of
mean one when all means are positive; a zero mean annihilates every monomial
(`eq_zero_of_mean_eq_zero`); `C_n` is the set of indicator moment vectors
(`boundedMomentSet_eq_indicatorMomentSet`); validity passes to closures by continuity
(`PolyList.valid_closure_iff`). Partition polynomials (`r = 1`) and polynomials of incidence
degree two are the two cases of the main statements.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

variable {n : ℕ}

/-- Validity on `M_n` is validity on `C_n`, for a polynomial of any incidence degree. -/
theorem valid_momentSet_iff_valid_boundedMomentSet {r : ℕ} {P : MomentPoly n}
    (hP : P.HasIncidenceDegree r) :
    P.Valid (momentSet n) ↔ P.Valid (boundedMomentSet n) := by
  refine ⟨fun h => h.mono boundedMomentSet_subset_momentSet, fun h k hk => ?_⟩
  obtain ⟨L, -, k', hk', rfl⟩ := exists_bounded_scale_of_mem_momentSet hk
  have e := eval_scale_of_hasIncidenceDegree hP (fun _ => (L : ℝ)) k'
  rw [e]
  exact mul_nonneg (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg L) r) (h k' hk')

/-- Validity on `M_n` is validity on the mean-one functions, for a polynomial of positive
incidence degree. -/
theorem valid_momentSet_iff_valid_meanOneMomentSet {r : ℕ} (hr : 1 ≤ r) {P : MomentPoly n}
    (hP : P.HasIncidenceDegree r) :
    P.Valid (momentSet n) ↔ P.Valid (meanOneMomentSet n) := by
  refine ⟨fun h => h.mono fun k hk => hk.1, fun h k hk => ?_⟩
  by_cases hpos : ∀ i, 0 < k (Cube.single i)
  · obtain ⟨k', hk', hkk⟩ := exists_meanOne_scale hk hpos
    have e := eval_scale_of_hasIncidenceDegree hP (fun i => k (Cube.single i)) k'
    rw [← hkk] at e
    rw [e]
    exact mul_nonneg (prod_nonneg fun i _ => pow_nonneg (hpos i).le r) (h k' hk')
  simp only [not_forall, not_lt] at hpos
  obtain ⟨i, hi⟩ := hpos
  have h0 : k (Cube.single i) = 0 := le_antisymm hi (nonneg_of_mem_momentSet hk _)
  refine le_of_eq (List.sum_eq_zero fun x hx => ?_).symm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨S, hS, hSi⟩ :=
    List.countP_pos_iff.1 (zero_lt_one.trans_le (hr.trans_eq (hP t ht i).symm))
  rw [List.prod_eq_zero (List.mem_map.2 ⟨S, hS, eq_zero_of_mean_eq_zero hk h0 hSi⟩), mul_zero]

/-- **The testing domains** for a polynomial of positive incidence degree. -/
theorem validity_domains {r : ℕ} (hr : 1 ≤ r) {P : MomentPoly n}
    (hP : P.HasIncidenceDegree r) :
    (P.Valid (momentSet n) ↔ P.Valid (boundedMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (indicatorMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (meanOneMomentSet n)) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (momentSet n))) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (boundedMomentSet n))) ∧
    (P.Valid (momentSet n) ↔ P.Valid (closure (indicatorMomentSet n))) := by
  have hC := valid_momentSet_iff_valid_boundedMomentSet hP
  have hI : P.Valid (momentSet n) ↔ P.Valid (indicatorMomentSet n) := by
    rw [← boundedMomentSet_eq_indicatorMomentSet]
    exact hC
  refine ⟨hC, hI, valid_momentSet_iff_valid_meanOneMomentSet hr hP, ?_, ?_, ?_⟩
  · rw [PolyList.valid_closure_iff]
  · rw [PolyList.valid_closure_iff]
    exact hC
  · rw [PolyList.valid_closure_iff]
    exact hI

/-- For partition polynomials validity is the same on the six moment domains. -/
theorem partitionValidityDomains : PartitionValidityDomains := fun _ _ hP =>
  validity_domains le_rfl (PolyList.HasIncidence.hasIncidenceDegree hP)

/-- **The testing domains for incidence degree two.** Validity is the same on the six moment
domains. -/
theorem incidenceTwoValidityDomains : IncidenceTwoValidityDomains := fun _ _ hP =>
  validity_domains one_le_two hP

end PosetLaws.Undecidability
