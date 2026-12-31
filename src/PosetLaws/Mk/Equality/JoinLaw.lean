/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.Balance
public import PosetLaws.Mk.Equality.DisjointJoin

/-!
# The law of a disjoint join

Let `f` be a disjoint join with the events `A i`, and let `c i` be the probability that `A i` does
not occur. The events are independent, so `o = ∏ᵢ c i` and `o + νᵢ = ∏_{j ≠ i} c j`, and hence
`o ∏ᵢ (o + νᵢ) = o ^ k`. For at most three colors this is the equality `e₃ = o H`
(`IsDisjointJoin.e_three_eq`), for all real biases. By duality a disjoint meet of at most three
colors satisfies `e₃ = w H` (`IsDisjointMeet.e_three_eq`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- The probability that the map is at most the color `i`. -/
theorem readingLaw_bot_add_atom (p : ι → ℝ) (f : (ι → Bool) → Mk k) (i : Fin k) :
    readingLaw p f .bot + readingLaw p f (.atom i) =
      bernExp p fun x => if f x ≤ .atom i then 1 else 0 := by
  rw [readingLaw, readingLaw, ← bernExp_add]
  refine bernExp_congr p fun x => ?_
  cases hx : f x <;> simp [Mk.le_def]

/-- **The law of a disjoint join of at most three colors**: `e₃ = o H`, for all real biases. -/
theorem IsDisjointJoin.e_three_eq (hf : IsDisjointJoin f) (h3 : #(presentColors f) ≤ 3)
    (p : ι → ℝ) :
    Mk.e 3 (readingLaw p f) = readingLaw p f .bot * Mk.H (readingLaw p f) := by
  classical
  obtain ⟨B, A, hB, hA, hfA⟩ := hf
  let c (i : Fin k) : ℝ := bernExp p ((A i)ᶜ.indicator 1)
  -- the probability that no event of a set of colors occurs
  have hprod (s : Finset (Fin k)) :
      bernExp p (fun x => if ∀ j ∈ s, x ∉ A j then 1 else 0) = ∏ j ∈ s, c j := by
    rw [← bernExp_prod_of_dependsOn p (D := fun j => (B j : Set ι)) s
      (fun i _ j _ hij => disjoint_coe.2 (hB hij))
      fun j _ => dependsOn_indicator_one fun x y hxy => congrArg Not ((hA j).2 hxy)]
    refine bernExp_congr p fun x => ?_
    simp only [Set.indicator_apply, Set.mem_compl_iff, Pi.one_apply, prod_ite_zero, prod_const_one]
  have hbot : readingLaw p f .bot = ∏ i, c i := by
    rw [← hprod, readingLaw]
    exact bernExp_congr p fun x => if_congr (by simp [(hfA x).1]) rfl rfl
  have hatom (i : Fin k) :
      readingLaw p f .bot + readingLaw p f (.atom i) = ∏ j ∈ univ.erase i, c j := by
    rw [← hprod, readingLaw_bot_add_atom]
    refine bernExp_congr p fun x => if_congr ?_ rfl rfl
    rw [le_atom_iff, (hfA x).1, (hfA x).2 i]
    simp only [mem_erase, mem_univ, and_true]
    refine ⟨fun h j hj => h.elim (· j) (·.2 j hj), fun h => ?_⟩
    by_cases hx : x ∈ A i
    · exact .inr ⟨hx, h⟩
    · exact .inl fun j => if hj : j = i then hj ▸ hx else h j hj
  by_cases ho : readingLaw p f .bot = 0
  · -- some event is certain, so the other colors have mass zero
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 (hbot ▸ ho)
    have hsub : ({j | readingLaw p f (.atom j) ≠ 0} : Finset (Fin k)) ⊆ {i} := fun j hj => by
      by_contra hji
      have h := hatom j
      rw [ho, zero_add, prod_eq_zero (mem_erase.2 ⟨fun h => hji (mem_singleton.2 h.symm),
        mem_univ i⟩) hi] at h
      exact (mem_filter.1 hj).2 h
    rw [ho, zero_mul]
    exact e_eq_zero_of_card_support_lt ((card_le_card hsub).trans_lt (by simp))
  · refine ((bot_mul_H_eq_e_three_iff (sum_readingLaw_eq_one p f)
      ((card_le_card (support_readingLaw_subset_presentColors p f)).trans h3) ho).2 ?_).symm
    rw [prod_congr rfl fun i _ => hatom i, hbot, ← prod_mul_distrib,
      prod_congr rfl fun i _ => mul_prod_erase univ c (mem_univ i), prod_const, card_univ,
      Fintype.card_fin]

/-! ### Duality -/

/-- The law of the dual map, with the biases `1 - p`: the masses of the poles are exchanged. -/
theorem readingLaw_dualCubeMap (p : ι → ℝ) (f : (ι → Bool) → Mk k) :
    readingLaw (fun i => 1 - p i) (dualCubeMap f) =
      fun v => readingLaw p f (OrderDual.ofDual (dualIso k v)) :=
  readingLaw_one_sub_orderIso_dual (dualIso k) p f

/-- The exchange of the poles keeps the elementary symmetric functions. -/
theorem e_comp_dualIso (ν : Mk k → ℝ) (j : ℕ) :
    Mk.e j (fun v => ν (OrderDual.ofDual (dualIso k v))) = Mk.e j ν := rfl

/-- The exchange of the poles keeps `H`. -/
theorem H_comp_dualIso (ν : Mk k → ℝ) :
    Mk.H (fun v => ν (OrderDual.ofDual (dualIso k v))) = Mk.H ν := by
  simp [Mk.H, e_comp_dualIso, mul_comm]

/-- **The law of a disjoint meet of at most three colors**: `e₃ = w H`, for all real biases. -/
theorem IsDisjointMeet.e_three_eq (hf : IsDisjointMeet f) (h3 : #(presentColors f) ≤ 3)
    (p : ι → ℝ) :
    Mk.e 3 (readingLaw p f) = readingLaw p f .top * Mk.H (readingLaw p f) := by
  have h := IsDisjointJoin.e_three_eq hf (by simpa using h3) fun i => 1 - p i
  rwa [readingLaw_dualCubeMap, e_comp_dualIso, H_comp_dualIso] at h

end PosetLaws.Mk
