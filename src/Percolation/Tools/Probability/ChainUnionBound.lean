/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The union bound over chains of bad sites

Mathlib-only tool. Outline: `GUIDE.md` §12.9.

Let every finite set `T` of sites be bad with probability at most `δ ^ #T`. The sites may be bad
independently, or this may be a bound for dependent events.

* `List.exists_finset_isChain`: if every site has at most `D` successors, there are at most `D ^ j`
  chains of `j` steps from a given site.
* `MeasureTheory.measureReal_exists_chain_le`: some chain of `j` steps from a given site, without
  repetitions, consists of bad sites with probability at most `D ^ j δ ^ (j + 1)`.

The condition holds with `δ = m q` when a site is bad if one of its `m` independent bits is `false`,
every bit is `false` with probability at most `q`, and different sites have different bits
(`BernoulliCube.bernMeasure_biInter_exists_false_le`).
-/

@[expose] public section

open Finset MeasureTheory

/-- The chains of `j` steps from `u`, each step to one of at most `D` successors, are at most
`D ^ j` in number. -/
theorem List.exists_finset_isChain {I : Type*} {nbrs : I → Finset I} {D : ℕ}
    (hD : ∀ u, #(nbrs u) ≤ D) (j : ℕ) (u : I) : ∃ L : Finset (List I), #L ≤ D ^ j ∧
      ∀ l, (u :: l).IsChain (fun v w => w ∈ nbrs v) → l.length = j → u :: l ∈ L := by
  classical
  induction j generalizing u with
  | zero => exact ⟨{[u]}, by simp, fun l _ hl => by simp [List.length_eq_zero_iff.1 hl]⟩
  | succ j ih =>
    choose L hL hmem using ih
    refine ⟨(nbrs u).biUnion fun v => (L v).image (u :: ·), ?_, fun l hl hj => ?_⟩
    · refine (card_biUnion_le_card_mul _ _ (D ^ j) fun v _ => card_image_le.trans (hL v)).trans ?_
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (hD u)
    · obtain ⟨v, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hj
      obtain ⟨huv, hl⟩ := List.isChain_cons_cons.1 hl
      exact mem_biUnion.2 ⟨v, huv, mem_image_of_mem _ (hmem v l hl (Nat.succ_injective hj))⟩

/-- **The union bound over chains.** Let every set `T ⊆ B` of sites be bad with probability at most
`δ ^ #T`, and let every site have at most `D` successors. The probability of a chain of bad sites in
`B` without repetitions, with `j` steps from `u`, is at most `D ^ j δ ^ (j + 1)`. -/
theorem MeasureTheory.measureReal_exists_chain_le {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℝ} {nbrs : I → Finset I} {D : ℕ}
    (hD : ∀ u, #(nbrs u) ≤ D) (hδ : 0 ≤ δ) {Z : I → Set Ω} {B : Finset I}
    (h : ∀ T ⊆ B, μ.real (⋂ v ∈ T, Z v) ≤ δ ^ #T) (j : ℕ) (u : I) :
    μ.real {ω | ∃ l, (u :: l).Nodup ∧ (u :: l).IsChain (fun v w => w ∈ nbrs v) ∧ l.length = j ∧
      ∀ v ∈ u :: l, v ∈ B ∧ ω ∈ Z v} ≤ D ^ j * δ ^ (j + 1) := by
  classical
  obtain ⟨L, hL, hmem⟩ := List.exists_finset_isChain hD j u
  let L' := L.filter fun l => l.Nodup ∧ l.length = j + 1 ∧ l.toFinset ⊆ B
  calc _ ≤ μ.real (⋃ l ∈ L', ⋂ v ∈ l.toFinset, Z v) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨l, hn, hc, hj, hl⟩
        refine Set.mem_iUnion₂.2 ⟨u :: l, mem_filter.2 ⟨hmem l hc hj, hn, by simp [hj],
          fun v hv => (hl v (List.mem_toFinset.1 hv)).1⟩, Set.mem_iInter₂.2 fun v hv =>
          (hl v (List.mem_toFinset.1 hv)).2⟩
    _ ≤ ∑ l ∈ L', μ.real (⋂ v ∈ l.toFinset, Z v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ L', δ ^ (j + 1) := sum_le_sum fun l hl => by
        obtain ⟨-, hn, hj, hB⟩ := mem_filter.1 hl
        rw [← hj, ← List.toFinset_card_of_nodup hn]
        exact h _ hB
    _ ≤ D ^ j * δ ^ (j + 1) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (mod_cast (card_filter_le _ _).trans hL) (pow_nonneg hδ _)
