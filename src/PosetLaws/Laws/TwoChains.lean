/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.CommonVariable
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Order.Sum.Order
public import Mathlib.Tactic.TFAE

/-!
# Two chains between a bottom and a top

Let `P` consist of a least point, a greatest point and two chains `a₁ < ⋯ < a_r` and
`b₁ < ⋯ < b_q` between them, such that no `aᵢ` is comparable with any `bⱼ`: the poset
`WithBot (WithTop (Fin r ⊕ Fin q))`. For a law `ν` on `P` let `o`, `w` be the masses of the bottom
and of the top, and `α`, `β` the masses of the two chains. Then `ν` is the law of an increasing map
of independent bits if and only if it is a limit of such laws, and if and only if `α β ≤ o w`; and
`r + q + 1` bits are enough (`tfae_twoChains`).

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset

variable {r q : ℕ}

/-- The poset of two chains with `r` and `q` points between a bottom and a top. -/
abbrev TwoChains (r q : ℕ) : Type := WithBot (WithTop (Fin r ⊕ Fin q))

namespace TwoChains

/-- A point of one of the two chains. -/
def mid (x : Fin r ⊕ Fin q) : TwoChains r q := ((x : WithTop (Fin r ⊕ Fin q)) : TwoChains r q)

/-- A point is the bottom, the top or a point of one of the chains. -/
theorem cases (v : TwoChains r q) : v = ⊥ ∨ v = ⊤ ∨ (∃ i, v = mid (.inl i)) ∨
    ∃ j, v = mid (.inr j) := by
  induction v using WithBot.recBotCoe with
  | bot => exact Or.inl rfl
  | coe v =>
    induction v using WithTop.recTopCoe with
    | top => exact Or.inr (Or.inl rfl)
    | coe x =>
      rcases x with i | j
      exacts [Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))]

/-- The order of the points of the chains. -/
theorem mid_le_mid {x y : Fin r ⊕ Fin q} : (mid x : TwoChains r q) ≤ mid y ↔ x ≤ y := by
  rw [mid, mid, WithBot.coe_le_coe, WithTop.coe_le_coe]

/-- The points of the chains are different from each other. -/
theorem mid_inj {x y : Fin r ⊕ Fin q} : (mid x : TwoChains r q) = mid y ↔ x = y := by
  rw [mid, mid, WithBot.coe_inj, WithTop.coe_inj]

/-- The points of the chains are not the bottom. -/
theorem mid_ne_bot (x : Fin r ⊕ Fin q) : (mid x : TwoChains r q) ≠ ⊥ := WithBot.coe_ne_bot

/-- The points of the chains are not the top. -/
theorem mid_ne_top (x : Fin r ⊕ Fin q) : (mid x : TwoChains r q) ≠ ⊤ := fun h =>
  WithTop.coe_ne_top (WithBot.coe_injective h)

/-- The poset of two chains has two rows: the bottom with the first chain, and the second chain
with the top. -/
theorem hasTwoRows (r q : ℕ) : HasTwoRows (TwoChains r q) := by
  refine ⟨{v | v = ⊤ ∨ ∃ j, v = mid (.inr j)}, fun v w hvw hv => ?_, fun v hv w hw _ => ?_,
    fun v hv w hw _ => ?_⟩
  · rcases hv with rfl | ⟨j, rfl⟩
    · exact Or.inl (top_le_iff.1 hvw)
    · rcases cases w with rfl | rfl | ⟨i, rfl⟩ | ⟨j', rfl⟩
      · exact absurd (le_bot_iff.1 hvw) (mid_ne_bot _)
      · exact Or.inl rfl
      · exact absurd (mid_le_mid.1 hvw) (by simp)
      · exact Or.inr ⟨j', rfl⟩
  · rcases hv with rfl | ⟨j, rfl⟩
    · exact Or.inr le_top
    · rcases hw with rfl | ⟨j', rfl⟩
      · exact Or.inl le_top
      · exact (le_total j j').imp (fun h => mid_le_mid.2 (Sum.inr_le_inr_iff.2 h))
          fun h => mid_le_mid.2 (Sum.inr_le_inr_iff.2 h)
  · have hrow : ∀ v : TwoChains r q, v ∉ {v | v = ⊤ ∨ ∃ j, v = mid (.inr j)} →
        v = ⊥ ∨ ∃ i, v = mid (.inl i) := fun v hv => by
      rcases cases v with h | h | h | h
      exacts [Or.inl h, absurd (Or.inl h) hv, Or.inr h, absurd (Or.inr h) hv]
    rcases hrow v hv with rfl | ⟨i, rfl⟩
    · exact Or.inl bot_le
    · rcases hrow w hw with rfl | ⟨i', rfl⟩
      · exact Or.inr bot_le
      · exact (le_total i i').imp (fun h => mid_le_mid.2 (Sum.inl_le_inl_iff.2 h))
          fun h => mid_le_mid.2 (Sum.inl_le_inl_iff.2 h)

/-- A law on two chains with `α β ≤ o w` is associated. -/
theorem isAssociated_of_mul_le {ν : TwoChains r q → ℝ} (hν : ν ∈ simplex (TwoChains r q))
    (h : (∑ i, ν (mid (.inl i))) * ∑ j, ν (mid (.inr j)) ≤ ν ⊥ * ν ⊤) : IsAssociated ν := by
  have hnn := hν.1
  -- the masses of the chains as sums over sets
  have hα : ∑ v ∈ univ.image (fun i : Fin r => (mid (.inl i) : TwoChains r q)), ν v =
      ∑ i, ν (mid (.inl i)) := sum_image fun i _ j _ hij => by simpa using mid_inj.1 hij
  have hβ : ∑ v ∈ univ.image (fun j : Fin q => (mid (.inr j) : TwoChains r q)), ν v =
      ∑ j, ν (mid (.inr j)) := sum_image fun i _ j _ hij => by simpa using mid_inj.1 hij
  -- the main case: a point of the first chain only in `U`, a point of the second only in `V`
  have key : ∀ {U V : Finset (TwoChains r q)}, IsUpperSet (U : Set (TwoChains r q)) →
      IsUpperSet (V : Set (TwoChains r q)) → ∀ i j, mid (.inl i) ∈ U → mid (.inl i) ∉ V →
      mid (.inr j) ∈ V → mid (.inr j) ∉ U → 0 ≤ setCov ν U V := by
    intro U V hU hV i j hiU hiV hjV hjU
    have htop : ⊤ ∈ U ∩ V := mem_inter.2 ⟨hU le_top hiU, hV le_top hjV⟩
    have hbot : ⊥ ∈ (U ∪ V)ᶜ := by
      rw [mem_compl, mem_union, not_or]
      exact ⟨fun h => hjU (hU bot_le h), fun h => hiV (hV bot_le h)⟩
    have h1 : U \ V ⊆ univ.image fun i : Fin r => (mid (.inl i) : TwoChains r q) := fun v hv => by
      obtain ⟨hvU, hvV⟩ := mem_sdiff.1 hv
      rcases cases v with rfl | rfl | ⟨i', rfl⟩ | ⟨j', rfl⟩
      · exact absurd (hU bot_le hvU) hjU
      · exact absurd (mem_inter.1 htop).2 hvV
      · exact mem_image_of_mem _ (mem_univ i')
      · rcases le_total j j' with hjj | hjj
        · exact absurd (hV (mid_le_mid.2 (Sum.inr_le_inr_iff.2 hjj)) hjV) hvV
        · exact absurd (hU (mid_le_mid.2 (Sum.inr_le_inr_iff.2 hjj)) hvU) hjU
    have h2 : V \ U ⊆ univ.image fun j : Fin q => (mid (.inr j) : TwoChains r q) := fun v hv => by
      obtain ⟨hvV, hvU⟩ := mem_sdiff.1 hv
      rcases cases v with rfl | rfl | ⟨i', rfl⟩ | ⟨j', rfl⟩
      · exact absurd (hV bot_le hvV) hiV
      · exact absurd (mem_inter.1 htop).1 hvU
      · rcases le_total i i' with hii | hii
        · exact absurd (hU (mid_le_mid.2 (Sum.inl_le_inl_iff.2 hii)) hiU) hvU
        · exact absurd (hV (mid_le_mid.2 (Sum.inl_le_inl_iff.2 hii)) hvV) hiV
      · exact mem_image_of_mem _ (mem_univ j')
    rw [setCov_eq_mul_sub_mul hν.2, sub_nonneg]
    calc (∑ v ∈ U \ V, ν v) * ∑ v ∈ V \ U, ν v
        ≤ (∑ i, ν (mid (.inl i))) * ∑ j, ν (mid (.inr j)) := by
          rw [← hα, ← hβ]
          exact mul_le_mul (sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => hnn v)
            (sum_le_sum_of_subset_of_nonneg h2 fun v _ _ => hnn v)
            (sum_nonneg fun v _ => hnn v) (sum_nonneg fun v _ => hnn v)
      _ ≤ ν ⊤ * ν ⊥ := h.trans_eq (mul_comm _ _)
      _ ≤ (∑ v ∈ U ∩ V, ν v) * ∑ v ∈ (U ∪ V)ᶜ, ν v :=
          mul_le_mul (single_le_sum (fun v _ => hnn v) htop) (single_le_sum (fun v _ => hnn v) hbot)
            (hnn _) (sum_nonneg fun v _ => hnn v)
  intro U V hU hV
  by_cases hUV : U ⊆ V
  · exact setCov_nonneg_of_subset hν hUV
  by_cases hVU : V ⊆ U
  · rw [setCov_comm]
    exact setCov_nonneg_of_subset hν hVU
  obtain ⟨x, hxU, hxV⟩ := not_subset.1 hUV
  obtain ⟨y, hyV, hyU⟩ := not_subset.1 hVU
  have hxy : ¬x ≤ y := fun h => hyU (hU h hxU)
  have hyx : ¬y ≤ x := fun h => hxV (hV h hyV)
  rcases cases x with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact absurd bot_le hxy
  · exact absurd le_top hyx
  · rcases cases y with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd bot_le hyx
    · exact absurd le_top hxy
    · exact ((le_total i j).elim (fun h => hxy (mid_le_mid.2 (Sum.inl_le_inl_iff.2 h)))
        fun h => hyx (mid_le_mid.2 (Sum.inl_le_inl_iff.2 h))).elim
    · exact key hU hV i j hxU hxV hyV hyU
  · rcases cases y with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd bot_le hyx
    · exact absurd le_top hxy
    · rw [setCov_comm]
      exact key hV hU j i hyV hyU hxU hxV
    · exact ((le_total i j).elim (fun h => hxy (mid_le_mid.2 (Sum.inr_le_inr_iff.2 h)))
        fun h => hyx (mid_le_mid.2 (Sum.inr_le_inr_iff.2 h))).elim

end TwoChains

open TwoChains in
/-- **Two chains.** For a law `ν` on the poset of two chains with `r` and `q` points between a
bottom and a top the following are equivalent: it is the law of an increasing map of `r + q + 1`
independent bits; of some number of independent bits; it is a limit of such laws; the product of
the masses of the two chains is at most the product of the masses of the bottom and the top. -/
theorem tfae_twoChains [MeasurableSpace (TwoChains r q)] {ν : TwoChains r q → ℝ}
    (hν : ν ∈ simplex (TwoChains r q)) : List.TFAE [
      ν ∈ finiteImageLawsDim (TwoChains r q) (r + q + 1),
      ν ∈ finiteImageLaws (TwoChains r q),
      ν ∈ closure (finiteImageLaws (TwoChains r q)),
      (∑ i, ν (mid (.inl i))) * ∑ j, ν (mid (.inr j)) ≤ ν ⊥ * ν ⊤] := by
  tfae_have 1 → 2 := fun h => by
    rw [finiteImageLaws_eq_iUnion]
    exact Set.mem_iUnion.2 ⟨_, h⟩
  tfae_have 2 → 3 := fun h => subset_closure h
  tfae_have 3 → 4 := fun h => by
    -- the up-sets of the top with one of the chains
    let U : Finset (TwoChains r q) := insert ⊤ (univ.image fun i : Fin r => mid (.inl i))
    let V : Finset (TwoChains r q) := insert ⊤ (univ.image fun j : Fin q => mid (.inr j))
    have hU : IsUpperSet (U : Set (TwoChains r q)) := fun v w hvw hv => by
      simp only [U, coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
        Set.mem_range] at hv ⊢
      rcases hv with rfl | ⟨i, rfl⟩
      · exact Or.inl (top_le_iff.1 hvw)
      · rcases TwoChains.cases w with rfl | rfl | ⟨i', rfl⟩ | ⟨j', rfl⟩
        · exact absurd (le_bot_iff.1 hvw) (mid_ne_bot _)
        · exact Or.inl rfl
        · exact Or.inr ⟨i', rfl⟩
        · exact absurd (mid_le_mid.1 hvw) (by simp)
    have hV : IsUpperSet (V : Set (TwoChains r q)) := fun v w hvw hv => by
      simp only [V, coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
        Set.mem_range] at hv ⊢
      rcases hv with rfl | ⟨j, rfl⟩
      · exact Or.inl (top_le_iff.1 hvw)
      · rcases TwoChains.cases w with rfl | rfl | ⟨i', rfl⟩ | ⟨j', rfl⟩
        · exact absurd (le_bot_iff.1 hvw) (mid_ne_bot _)
        · exact Or.inl rfl
        · exact absurd (mid_le_mid.1 hvw) (by simp)
        · exact Or.inr ⟨j', rfl⟩
    have hc := isAssociated_of_mem_closure h hU hV
    have hUs : ∑ v ∈ U, ν v = ν ⊤ + ∑ i, ν (mid (.inl i)) := by
      rw [sum_insert (by simp [mid_ne_top]), sum_image fun i _ j _ hij => by
        simpa using mid_inj.1 hij]
    have hVs : ∑ v ∈ V, ν v = ν ⊤ + ∑ j, ν (mid (.inr j)) := by
      rw [sum_insert (by simp [mid_ne_top]), sum_image fun i _ j _ hij => by
        simpa using mid_inj.1 hij]
    have hUV : U ∩ V = {⊤} := by
      ext v
      rcases TwoChains.cases v with rfl | rfl | ⟨i', rfl⟩ | ⟨j', rfl⟩ <;>
        simp [U, V, mid_ne_top, mid_inj, mid_ne_bot]
    have htot : ν ⊥ + (ν ⊤ + (∑ i, ν (mid (.inl i)) + ∑ j, ν (mid (.inr j)))) = 1 := by
      rw [← hν.2]
      refine Eq.symm ((Fintype.sum_option _).trans (congrArg (ν ⊥ + ·)
        ((Fintype.sum_option _).trans (congrArg (ν ⊤ + ·) (Fintype.sum_sum_type _)))))
    rw [setCov, hUs, hVs, hUV, sum_singleton] at hc
    have hb : ν ⊥ = 1 - (ν ⊤ + (∑ i, ν (mid (.inl i)) + ∑ j, ν (mid (.inr j)))) := by linarith
    rw [hb]
    linarith
  tfae_have 4 → 1 := fun h => by
    have hcard : Fintype.card (TwoChains r q) - 1 = r + q + 1 := by
      have h1 : Fintype.card (TwoChains r q) = r + q + 1 + 1 :=
        Fintype.card_option.trans (congrArg (· + 1) (Fintype.card_option.trans
          (congrArg (· + 1) (by simp))))
      rw [h1, Nat.add_sub_cancel]
    rw [← hcard]
    exact mem_finiteImageLawsDim_of_hasTwoRows (hasTwoRows r q) hν (isAssociated_of_mul_le hν h)
  tfae_finish

end PosetLaws.Laws
