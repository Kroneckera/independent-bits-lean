/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Representation
public import PosetLaws.Undecidability.Wildness.SamplerDefs

/-!
# The pair count of the charged representation

The charged representation `E.charge` (`Wildness.SamplerDefs`) adds four unknowns and four forms
to `E`; it has at most `k + 9` pairs more than `E` (`Representation.pairCount_charge_le`). With the
register compiler of `FourPortPrice.Representation` (`Representation.ofPolySystem`), this is the
pair count used by the fifty-five-bit reader (`Wildness.FiftyFive`).

Outline: GUIDE.md §11.14.
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice.Representation

open MvPolynomial Finset

/-- A product of two variables has at most one monomial. -/
private theorem card_support_X_mul_X_le_one {σ : Type*} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).support.card ≤ 1 := by
  simp only [X, monomial_mul_monomial]
  exact (card_le_card support_monomial_subset).trans (by simp)

/-- A product `X i * (C c * X j)` has at most one monomial. -/
private theorem card_support_X_mul_C_mul_X_le_one {σ : Type*} (i j : σ) (c : ℤ) :
    (X i * (C c * X j) : MvPolynomial σ ℤ).support.card ≤ 1 := by
  simp only [X, C_mul_monomial, monomial_mul_monomial]
  exact (card_le_card support_monomial_subset).trans (by simp)

/-- The square `X i ^ 2` has at most one monomial. -/
private theorem card_support_X_pow_two_le_one {σ : Type*} (i : σ) :
    (X i ^ 2 : MvPolynomial σ ℤ).support.card ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact (card_le_card support_monomial_subset).trans (by simp)

/-- The support of a difference has at most the sum of the cardinalities. -/
private theorem card_support_sub_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  classical
  exact (card_le_card (support_sub _ p q)).trans (card_union_le _ _)

/-- The support of a sum has at most the sum of the cardinalities. -/
private theorem card_support_add_le {σ : Type*} (p q : MvPolynomial σ ℤ) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  classical
  exact (card_le_card support_add).trans (card_union_le _ _)

/-- The support of a sum over a finset has at most as many monomials as the finset has terms. -/
private theorem card_support_sum_le_card {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, (f i).support.card ≤ 1) :
    (∑ i ∈ s, f i).support.card ≤ s.card := by
  classical
  refine (card_le_card support_sum).trans (card_biUnion_le.trans ?_)
  calc ∑ i ∈ s, (f i).support.card ≤ ∑ _i ∈ s, 1 := sum_le_sum h
    _ = s.card := by simp

/-- A union of five finsets has at most the sum of their cardinalities. -/
private theorem card_union_five_le {α : Type*} [DecidableEq α] (A B C D G : Finset α) :
    (A ∪ B ∪ C ∪ D ∪ G).card ≤ A.card + B.card + C.card + D.card + G.card := by
  have h1 := card_union_le (A ∪ B ∪ C ∪ D) G
  have h2 := card_union_le (A ∪ B ∪ C) D
  have h3 := card_union_le (A ∪ B) C
  have h4 := card_union_le A B
  omega

/-- The charged representation has at most `k + 9` pairs more than `E`. -/
theorem pairCount_charge_le (E : Representation) : E.charge.pairCount ≤ E.pairCount + E.k + 9 := by
  have hinj : Function.Injective E.chargeOld := fun a b h => Fin.castLE_injective _ h
  have hsub : (E.charge.pairs : Finset (Fin (E.k + 4 + 1) →₀ ℕ)) ⊆
      E.pairs.image (Finsupp.mapDomain E.chargeOld :
        (Fin (E.k + 1) →₀ ℕ) → (Fin (E.k + 4 + 1) →₀ ℕ)) ∪
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 0) - X 0 ^ 2 -
        ∑ a : Fin E.k, X 0 * X (E.chargeOld a.succ)).support ∪
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 1) -
        X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0) + X 0)).support ∪
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 2) -
        X (E.chargeNew 1) ^ 2).support ∪
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 3) -
        X (E.chargeNew 2) ^ 2).support := by
    intro m hm
    obtain ⟨F, hF, hmF⟩ := mem_pairs.1 hm
    rcases List.mem_append.1 hF with hG | hF'
    · obtain ⟨G, hGE, rfl⟩ := List.mem_map.1 hG
      have hsupp := support_rename_of_injective (p := G) hinj
      have hmF' : m ∈ Finset.image (Finsupp.mapDomain E.chargeOld) G.support :=
        (congrArg (fun s : Finset (Fin (E.k + 4 + 1) →₀ ℕ) => m ∈ s) hsupp).mp hmF
      obtain ⟨m', hm', hm'eq⟩ := Finset.mem_image.1 hmF'
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (Finset.mem_image.2 ⟨m', mem_pairs.2 ⟨G, hGE, hm'⟩, hm'eq⟩))))
    · rcases List.mem_cons.1 hF' with rfl | h2
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hmF)))
      rcases List.mem_cons.1 h2 with rfl | h3
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hmF))
      rcases List.mem_cons.1 h3 with rfl | h4
      · exact mem_union_left _ (mem_union_right _ hmF)
      obtain rfl := List.mem_singleton.1 h4
      exact mem_union_right _ hmF
  have hP : (E.pairs.image (Finsupp.mapDomain E.chargeOld :
      (Fin (E.k + 1) →₀ ℕ) → (Fin (E.k + 4 + 1) →₀ ℕ))).card ≤ E.pairs.card :=
    card_image_le
  have hF1 : ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 0) - X 0 ^ 2 -
      ∑ a : Fin E.k, X 0 * X (E.chargeOld a.succ)).support.card ≤ E.k + 2 := by
    have hsum := card_support_sum_le_card (Finset.univ : Finset (Fin E.k))
      (fun a => X 0 * X (E.chargeOld a.succ)) (fun a _ => card_support_X_mul_X_le_one _ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h1 := card_support_sub_le
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 0) - X 0 ^ 2)
      (∑ a : Fin E.k, X 0 * X (E.chargeOld a.succ))
    have h2 := card_support_sub_le
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 0))
      (X 0 ^ 2 : MvPolynomial _ ℤ)
    have h3 := card_support_X_mul_X_le_one (0 : Fin (E.k + 4 + 1)) (E.chargeNew 0)
    have h4 := card_support_X_pow_two_le_one (0 : Fin (E.k + 4 + 1))
    omega
  have hF2 : ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 1) -
      X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0) + X 0)).support.card ≤ 3 := by
    have e : (X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 1) -
        X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0) + X 0) =
        (X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 1) -
          (X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0)) +
            X (E.chargeOld (E.port 1)) * X 0) := by ring
    rw [e]
    have h1 := card_support_sub_le
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 1))
      (X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0)) +
        X (E.chargeOld (E.port 1)) * X 0)
    have h2 := card_support_add_le (X (E.chargeOld (E.port 1)) * (C 2 * X (E.chargeNew 0)))
      (X (E.chargeOld (E.port 1)) * X 0)
    have h3 := card_support_X_mul_C_mul_X_le_one (E.chargeOld (E.port 1)) (E.chargeNew 0) 2
    have h4 := card_support_X_mul_X_le_one (E.chargeOld (E.port 1)) (0 : Fin (E.k + 4 + 1))
    have h5 := card_support_X_mul_X_le_one (0 : Fin (E.k + 4 + 1)) (E.chargeNew 1)
    omega
  have hF3 : ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 2) -
      X (E.chargeNew 1) ^ 2).support.card ≤ 2 := by
    have h1 := card_support_sub_le
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 2))
      (X (E.chargeNew 1) ^ 2)
    have h2 := card_support_X_mul_X_le_one (0 : Fin (E.k + 4 + 1)) (E.chargeNew 2)
    have h3 := card_support_X_pow_two_le_one (E.chargeNew 1)
    omega
  have hF4 : ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 3) -
      X (E.chargeNew 2) ^ 2).support.card ≤ 2 := by
    have h1 := card_support_sub_le
      ((X 0 : MvPolynomial (Fin (E.k + 4 + 1)) ℤ) * X (E.chargeNew 3))
      (X (E.chargeNew 2) ^ 2)
    have h2 := card_support_X_mul_X_le_one (0 : Fin (E.k + 4 + 1)) (E.chargeNew 3)
    have h3 := card_support_X_pow_two_le_one (E.chargeNew 2)
    omega
  unfold pairCount
  refine (card_le_card hsub).trans ((card_union_five_le _ _ _ _ _).trans ?_)
  refine (add_le_add (add_le_add (add_le_add (add_le_add hP hF1) hF2) hF3) hF4).trans ?_
  omega

end PosetLaws.Undecidability.FourPortPrice.Representation
