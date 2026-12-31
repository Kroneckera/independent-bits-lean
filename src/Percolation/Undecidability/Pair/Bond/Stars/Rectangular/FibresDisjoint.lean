/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Probability
public import Percolation.Undecidability.Pair.Bond.Stars.Rectangular.FibresMeet

/-!
# Free blocks in a rectangular sample

See `GUIDE.md` §10. The marginal relates the lower sums over the possible insertions.
For a proper partition the resulting weighted sum is zero. This cancels the complete
block sums in the test on a trace, leaving just one pointed column per free insertion.
The one-block partition contributes a single extra column for insertion as a singleton.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {B : Type*}

private theorem le_insertPoint_iff (ρ : Setoid (Option B)) (σ : Setoid B)
    (q : Option (Quotient σ)) :
    ρ ≤ σ.insertPoint q ↔ ρ.comap some ≤ σ ∧
      ∀ b, ρ none (some b) → q = some (Quotient.mk σ b) := by
  constructor
  · exact fun h => ⟨fun x y hxy => (σ.insertPoint_some_some q x y).mp (h hxy),
      fun b hb => (σ.insertPoint_none_some q b).mp (h hb)⟩
  · rintro ⟨hle, hq⟩ (_ | x) (_ | y) h
    · exact (σ.insertPoint q).refl' _
    · exact (σ.insertPoint_none_some q y).mpr (hq y h)
    · exact (σ.insertPoint q).symm' ((σ.insertPoint_none_some q x).mpr (hq x (ρ.symm' h)))
    · exact (σ.insertPoint_some_some q x y).mpr (hle h)

variable [Fintype B] [DecidableEq B]

private theorem indicator_insertPoint [Nonempty B] (σ : Setoid B) [Fintype (Quotient σ)]
    (μ : Setoid (Option B) → ℝ) (ρ : Setoid (Option B)) :
    (∑ q : Quotient σ, (Set.Iic (σ.insertPoint (some q))).indicator μ ρ) -
      (((blockSet σ).card - 1 : ℕ) : ℝ) * (Set.Iic (σ.insertPoint none)).indicator μ ρ =
    {π : Setoid (Option B) | π.comap some ∈ Set.Iic σ}.indicator μ ρ := by
  classical
  by_cases hle : ρ.comap some ≤ σ
  · rw [Set.indicator_of_mem (show ρ ∈ {π : Setoid (Option B) | π.comap some ∈ Set.Iic σ}
        from hle)]
    by_cases h : ∃ b, ρ none (some b)
    · obtain ⟨b, hb⟩ := h
      have hn : ρ ∉ Set.Iic (σ.insertPoint none) := fun hn =>
        (Option.some_ne_none _) (((le_insertPoint_iff _ _ _).mp hn).2 b hb).symm
      have he : ρ ∈ Set.Iic (σ.insertPoint (some (Quotient.mk σ b))) :=
        (le_insertPoint_iff _ _ _).mpr ⟨hle, fun x hx =>
          congrArg some (Quotient.sound (hle (ρ.trans' (ρ.symm' hb) hx)))⟩
      rw [Set.indicator_of_notMem hn, mul_zero, sub_zero,
        sum_eq_single_of_mem (Quotient.mk σ b) (mem_univ _)]
      · exact Set.indicator_of_mem he _
      · intro q _ hq
        exact Set.indicator_of_notMem (fun hq' => hq (Option.some.inj
          (((le_insertPoint_iff _ _ _).mp hq').2 b hb))) _
    · have hall (q : Option (Quotient σ)) : ρ ∈ Set.Iic (σ.insertPoint q) :=
        (le_insertPoint_iff _ _ _).mpr ⟨hle, fun x hx => (h ⟨x, hx⟩).elim⟩
      have hcard : (blockSet σ).card = Fintype.card (Quotient σ) := by
        rw [card_blockSet_eq_card_quotient, Nat.card_eq_fintype_card]
      have hp : 1 ≤ (blockSet σ).card := by
        obtain ⟨L, ⟨hL, _⟩, _⟩ := existsUnique_mem_blockSet σ (Classical.arbitrary B)
        exact card_pos.mpr ⟨L, hL⟩
      simp only [Set.indicator_of_mem (hall _), sum_const, card_univ, nsmul_eq_mul,
        Nat.cast_sub hp, Nat.cast_one, ← hcard, sub_mul, one_mul, sub_sub_cancel]
  · have hn (q : Option (Quotient σ)) : ρ ∉ Set.Iic (σ.insertPoint q) :=
      fun h => hle ((le_insertPoint_iff _ _ _).mp h).1
    rw [Set.indicator_of_notMem (show ρ ∉ {π : Setoid (Option B) | π.comap some ∈ Set.Iic σ}
        from hle)]
    simp only [Set.indicator_of_notMem (hn _), sum_const_zero, mul_zero, sub_zero]

/-- The lower sum of the old marginal counts singleton insertions just once. -/
theorem sum_lowerSum_insertPoint [Nonempty B] (σ : Setoid B) [Fintype (Quotient σ)]
    (μ : Setoid (Option B) → ℝ) :
    (∑ q : Quotient σ, lowerSum (σ.insertPoint (some q)) μ) -
      (((blockSet σ).card - 1 : ℕ) : ℝ) * lowerSum (σ.insertPoint none) μ =
    lowerSum σ (lawComap some μ) := by
  simp only [lowerSum_apply, lawProb_lawComap]
  simp only [lawProb_def, mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun ρ _ => indicator_insertPoint σ μ ρ

namespace Rectangular

/-- Insertion creates a new block exactly in the singleton case. -/
theorem card_blockSet_insertPoint (σ : Setoid B) (q : Option (Quotient σ)) :
    (blockSet (σ.insertPoint q)).card = (blockSet σ).card + if q = none then 1 else 0 := by
  classical
  have hf : σ.freeCount id = 0 := by
    rw [Setoid.freeCount, show (Set.range fun b => Quotient.mk σ (id b)) = Set.univ from
      Set.range_eq_univ.mpr Quotient.mk_surjective, Set.compl_univ, Set.ncard_empty]
  rw [card_blockSet_eq_card_quotient, card_blockSet_eq_card_quotient,
    Setoid.card_quotient_eq_add_freeCount (some ∘ id), Setoid.freeCount_insertPoint, hf,
    zero_add, Function.comp_id, Setoid.comap_some_insertPoint]

variable [Nonempty B] {μ : Setoid (Option B) → ℝ}

/-- The separation weights cancel on all insertions into a proper partition. -/
theorem sum_weight_insertPoint (hB : lawComap some μ = 0) (σ : Setoid B)
    [Fintype (Quotient σ)] (hσ : σ ≠ ⊤) :
    weight μ (σ.insertPoint none) + ∑ q : Quotient σ, weight μ (σ.insertPoint (some q)) = 0 := by
  have hm := sum_lowerSum_insertPoint σ μ
  rw [hB, map_zero, sub_eq_zero] at hm
  simp only [weight, card_blockSet_insertPoint, reduceCtorEq, ↓reduceIte, add_zero,
    sepCoeff_succ ((two_le_card_blockSet_iff σ).mpr hσ)]
  rw [← mul_sum, hm, neg_mul, neg_mul, mul_assoc, mul_left_comm, neg_add_cancel]

variable {I J : Type*} {C : Finset B} {t : I → B → ℝ} {s : J → Option C → ℝ}

private theorem proper_contribution (hB : lawComap some μ = 0) (σ : Setoid B)
    [Fintype (Quotient σ)] (hσ : σ ≠ ⊤) (t : I → B → ℝ) (φ : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∑ q : Option (Quotient σ), weight μ (σ.insertPoint q) * φ (fun i => away σ q (t i)) =
      -∑ q : Quotient σ, weight μ (σ.insertPoint (some q)) *
        φ (fun i => starPointedVal σ (classBlock σ q) (t i)) := by
  let A := fun i => ∑ L ∈ blockSet σ, starPointedVal σ L (t i)
  have hn : (fun i => away σ none (t i)) = A := by
    funext i; exact sub_zero _
  have hs (q : Quotient σ) : (fun i => away σ (some q) (t i)) =
      A - (fun i => starPointedVal σ (classBlock σ q) (t i)) := by
    funext i; rw [Pi.sub_apply, away, Option.elim_some]
  rw [Fintype.sum_option, hn]
  simp only [hs, map_sub, mul_sub, sum_sub_distrib]
  rw [← sum_mul, ← add_sub_assoc, ← add_mul, sum_weight_insertPoint hB σ hσ, zero_mul, zero_sub]

private theorem top_contribution (h0 : lowerSum ⊤ μ = 0)
    [Fintype (Quotient (⊤ : Setoid B))] (t : I → B → ℝ) (φ : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∑ q : Option (Quotient (⊤ : Setoid B)), weight μ ((⊤ : Setoid B).insertPoint q) *
        φ (fun i => away ⊤ q (t i)) =
      weight μ ((⊤ : Setoid B).insertPoint none) * φ (fun i => starPointedVal ⊤ univ (t i)) := by
  have he (i : I) : away ⊤ none (t i) = starPointedVal ⊤ univ (t i) := by
    rw [away, blockSet_top, sum_singleton]; exact sub_zero _
  rw [Fintype.sum_option]
  simp only [top_insertPoint_some, (weight_eq_zero _).mpr h0, zero_mul, sum_const_zero,
    add_zero, he]

private theorem free_entry (ht : SeparatesFibres C t) (hs : SeparatesPoints s)
    (h0 : lowerSum ⊤ μ = 0) (hr : ∀ i j, pairedResponse (extB (t i)) (extT C (s j)) μ = 0)
    (σ : Setoid B) (H : Finset B) :
    ∃ φ : (I → ℝ) →ₗ[ℝ] ℝ, ∀ τ : Setoid B, τ.comap (Subtype.val : C → B) = σ.comap Subtype.val →
      (τ = ⊤ → φ (fun i => starPointedVal τ univ (t i)) =
        if τ = σ ∧ univ = H then 1 else 0) ∧
      ∀ q : Quotient τ, weight μ (τ.insertPoint (some q)) *
          φ (fun i => starPointedVal τ (classBlock τ q) (t i)) =
        weight μ (τ.insertPoint (some q)) * (if τ = σ ∧ classBlock τ q = H then 1 else 0) := by
  let α := σ.comap (Subtype.val : C → B)
  obtain ⟨φ, hφ⟩ := exists_form (ht.free α) fun p =>
    if p.val.1 = σ ∧ p.val.2 = H then 1 else 0
  refine ⟨φ, fun τ hτ => ⟨fun h => ?_, fun q => ?_⟩⟩
  · have hu : univ ∈ blockSet τ := by rw [h, blockSet_top]; exact mem_singleton_self _
    exact hφ ⟨(τ, univ), hτ, hu, Or.inr h⟩
  · by_cases hd : Disjoint (classBlock τ q) C
    · exact congrArg (_ * ·) (hφ ⟨(τ, classBlock τ q), hτ, classBlock_mem _ _, Or.inl hd⟩)
    obtain ⟨b, hb, hc⟩ := not_disjoint_iff.mp hd
    have hz := lowerSum_meet ht hs h0 hr τ ⟨b, hc⟩
    rw [← (mem_classBlock _ _ _).mp hb, (weight_eq_zero _).mpr hz, zero_mul, zero_mul]

open scoped Classical in
private theorem free_test (ht : SeparatesFibres C t) (hs : SeparatesPoints s)
    (hB : lawComap some μ = 0) (h0 : lowerSum ⊤ μ = 0)
    (hr : ∀ i j, pairedResponse (extB (t i)) (extT C (s j)) μ = 0)
    (σ : Setoid B) (H : Finset B) :
    (if σ = ⊤ then weight μ (σ.insertPoint none) * (if univ = H then 1 else 0)
      else -∑ q : Quotient σ, weight μ (σ.insertPoint (some q)) *
        (if classBlock σ q = H then 1 else 0)) = 0 := by
  obtain ⟨φ, hφ⟩ := free_entry ht hs h0 hr σ H
  let α := σ.comap (Subtype.val : C → B)
  have h := fibre_test hs h0 hr α (fun _ => 1) φ
  simp only [one_mul] at h
  rw [sum_eq_single σ] at h
  · obtain ⟨htop, hfree⟩ := hφ σ rfl
    by_cases hσ : σ = ⊤
    · rw [ite_eq_left hσ]
      subst σ
      rw [top_contribution h0, htop rfl] at h
      simpa only [true_and] using h
    · rw [ite_eq_right hσ]
      rw [proper_contribution hB σ hσ] at h
      simpa only [hfree, true_and] using h
  · intro τ hτ hne
    obtain ⟨htop, hfree⟩ := hφ τ (mem_filter.mp hτ).2
    by_cases ht : τ = ⊤
    · subst τ
      rw [top_contribution h0, htop rfl, ite_eq_right (fun h => hne h.1), mul_zero]
    · rw [proper_contribution hB τ ht]
      simp only [hfree, hne, false_and, ↓reduceIte, mul_zero, sum_const_zero, neg_zero]
  · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim

/-- The marginal and all paired readings separate signed laws on the enlarged label set. -/
theorem eq_zero_of_samples (ht : SeparatesFibres C t) (hs : SeparatesPoints s)
    (hB : lawComap some μ = 0)
    (hr : ∀ i j, pairedResponse (extB (t i)) (extT C (s j)) μ = 0) : μ = 0 := by
  classical
  have h0 : lowerSum ⊤ μ = 0 := by
    rw [lowerSum_top, ← sum_lawComap some μ, hB, ← lowerSum_top, map_zero]
  refine eq_zero_of_forall_lowerSum_eq_zero fun π => ?_
  obtain ⟨⟨σ, q⟩, rfl⟩ := Setoid.insertPoint_bijective.surjective π
  change lowerSum (σ.insertPoint q) μ = 0
  by_cases hσ : σ = ⊤
  · subst σ
    cases q with
    | none =>
      have h := free_test ht hs hB h0 hr ⊤ univ
      simpa only [↓reduceIte, mul_one, weight_eq_zero] using h
    | some q => rw [top_insertPoint_some, h0]
  have hall (r : Quotient σ) : weight μ (σ.insertPoint (some r)) = 0 := by
    have h := free_test ht hs hB h0 hr σ (classBlock σ r)
    simpa only [ite_eq_right hσ, (classBlock_injective σ).eq_iff, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, neg_eq_zero] using h
  apply (weight_eq_zero _).mp
  cases q with
  | some q => exact hall q
  | none =>
    have h := sum_weight_insertPoint hB σ hσ
    rwa [sum_eq_zero (fun q _ => hall q), add_zero] at h

end Rectangular

end Percolation.BondPair
