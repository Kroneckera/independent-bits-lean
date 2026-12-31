/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.Response
public import Percolation.Law.JoinTrace
public import Percolation.Law.SeparatedTerminals
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Separation of two fresh centres

When both stars have open arms, choose one arm of each. The centres are separated exactly
when these two labels are separated in the trace. Apply the two-colour identity on that trace
before averaging over the arms. See `GUIDE.md` §§3.8 and 10.
-/

@[expose] public section

open Finset Sum
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {A : Type*} [Fintype A] [DecidableEq A]

private abbrev place (i : Fin 2) : Option A → Fin 2 ⊕ A := Option.elim' (inl i) inr

omit [Fintype A] [DecidableEq A] in
private theorem trace_pair (τ υ : Setoid (Option A)) :
    (τ.map (place 0) ⊔ υ.map (place 1)).comap inr = τ.comap some ⊔ υ.comap some := by
  have he (i : Fin 2) (σ : Setoid (Option A)) : (σ.map (place i)).comap inr = σ.comap some := by
    have hi : Function.Injective (place i : Option A → _) := by
      rintro (_ | x) (_ | y) <;> simp [place, Option.elim']
    exact Setoid.ext fun x y => σ.map_rel_map_iff hi (a := some x) (b := some y)
  rw [Setoid.comap_sup_of_inter_subset_range (τ.map_le_block_range _) (υ.map_le_block_range _),
    he, he]
  rintro _ ⟨⟨_ | x, rfl⟩, ⟨_ | y, h⟩⟩ <;> simp [place, Option.elim'] at h ⊢

/-- Forgetting both fresh centres adds the two marginal star laws to the original law. -/
theorem lawComap_inr_twoStars (μ : Setoid A → ℝ) (t s : A → ℝ) :
    lawComap inr (lawJoin (lawMap inr μ)
      (lawJoin (lawMap (Option.elim' (inl (0 : Fin 2)) inr) (starCenterLaw t))
        (lawMap (Option.elim' (inl (1 : Fin 2)) inr) (starCenterLaw s)))) =
      lawJoin (lawJoin μ (starLaw t)) (starLaw s) := by
  rw [lawComap_lawJoin_lawMap inr_injective, lawJoin_assoc, ← lawComap_some_starCenterLaw,
    ← lawComap_some_starCenterLaw s]
  congr 1
  apply lowerSum_injective
  funext π
  simp only [lowerSum_apply, lawProb_eq_sum_mul, sum_lawComap_mul, sum_lawJoin_mul, mul_assoc,
    ← mul_sum, sum_lawMap_mul, trace_pair]

open scoped Classical in
private theorem sep_sum (α : Setoid A) (x y : A) :
    (∑ π : Setoid A, if α ≤ π ∧ ¬π x y then sepCoeff (blockSet π).card else 0) =
      if α x y then 0 else 1 := by
  let f : Fin 2 → A := ![x, y]
  have he (π : Setoid A) : π.comap f = ⊥ ↔ ¬π x y := by
    rcases Setoid.eq_bot_or_eq_top_of_card_le_two (by rw [Nat.card_fin]) (π.comap f) with h | h
    · exact iff_of_true h fun hxy => (show (0 : Fin 2) ≠ 1 from zero_ne_one)
        (show (⊥ : Setoid (Fin 2)) 0 1 from h ▸ (show π.comap f 0 1 from hxy))
    · have hxy : π.comap f 0 1 := by rw [h]; trivial
      exact iff_of_false (by rw [h]; exact top_ne_bot) (not_not.mpr hxy)
  have hc : Nat.card (Quotient (⊥ : Setoid (Fin 2))) = 2 := by
    rw [← Nat.card_eq_of_bijective (Quotient.mk ⊥)
      ⟨fun _ _ h => Quotient.exact h, Quotient.mk_surjective⟩, Nat.card_fin]
  rw [← sum_filter]
  split_ifs with hxy
  · exact sum_eq_zero fun π h => absurd ((mem_filter.mp h).2.1 hxy) (mem_filter.mp h).2.2
  have hw := Setoid.sum_colourWeight_freeCount_of_le f ((he α).mpr hxy).le
  rw [hc] at hw
  rw [← Int.cast_one, ← hw, Int.cast_sum]
  simp only [he]
  refine sum_congr rfl fun π hπ => ?_
  rw [sepCoeff_eq_colourWeight, card_blockSet_eq_card_quotient,
    Setoid.card_quotient_eq_add_freeCount f, (he π).mpr (mem_filter.mp hπ).2.2, hc,
    Nat.add_sub_cancel_left]

private abbrev Config (A : Type*) := Setoid A × Finset A × Finset A

private noncomputable def markedPair (π : Setoid A) (L K : Finset A) (w : Config A) : ℝ :=
  (Set.Iic π).indicator 1 w.1 * (marks L w.2.1 * marks K w.2.2)

open scoped Classical in
private theorem markedPair_sum (π σ : Setoid A) {S T : Finset A} {x y : A}
    (hx : x ∈ S) (hy : y ∈ T) :
    ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L, markedPair π L K (σ, S, T) =
      if σ ⊔ (Setoid.block ↑S ⊔ Setoid.block ↑T) ≤ π ∧ ¬π x y then 1 else 0 := by
  obtain ⟨L, ⟨hL, hxL⟩, -⟩ := existsUnique_mem_blockSet π x
  obtain ⟨K, ⟨hK, hyK⟩, -⟩ := existsUnique_mem_blockSet π y
  have hrel : π x y ↔ K = L := by
    obtain ⟨a, ha⟩ := (mem_blockSet_iff _ _).mp hL
    exact ⟨fun h => eq_of_mem_blockSet_of_mem hK hL hyK ((ha y).mpr
      (π.trans' ((ha x).mp hxL) h)), fun h => π.trans' (π.symm' ((ha x).mp hxL))
        ((ha y).mp (h ▸ hyK))⟩
  rw [sum_eq_single_of_mem L hL, ← filter_ne', sum_filter, sum_eq_single_of_mem K hK, hrel]
  · simp only [markedPair, Set.indicator_apply, Set.mem_Iic, Pi.one_apply, marks_eq hx hL,
      marks_eq hy hK, hxL, hyK, and_true, sup_le_iff]
    simp only [ite_mul, one_mul, zero_mul, ← ite_and, and_comm (a := K ≠ L)]
  · intro J hJ hj
    have hn : y ∉ J := fun h => hj (eq_of_mem_blockSet_of_mem hJ hK h hyK)
    simp [markedPair, marks_eq hy hJ, hn]
  · intro J hJ hj
    have hn : x ∉ J := fun h => hj (eq_of_mem_blockSet_of_mem hJ hL h hxL)
    simp [markedPair, marks_eq hx hJ, hn]


private def armBlock (S : Finset A) : Setoid (Option A) :=
  Setoid.block (insert none (S.image some : Set (Option A)))

private def joined (w : Config A) : Setoid (Fin 2 ⊕ A) :=
  w.1.map inr ⊔ ((armBlock w.2.1).map (place 0) ⊔ (armBlock w.2.2).map (place 1))

omit [Fintype A] in
private theorem hits {i : Fin 2} {S : Finset A} {x : A} (hx : x ∈ S) :
    (armBlock S).map (place i) (inl i) (inr x) := by
  rw [armBlock, Setoid.map_block]
  exact Setoid.block_rel.mpr (.inr ⟨⟨none, Set.mem_insert _ _, rfl⟩,
    ⟨some x, Set.mem_insert_of_mem _ (mem_image_of_mem _ hx), rfl⟩⟩)

omit [Fintype A] in
private theorem contact_iff (σ : Setoid A) {S T : Finset A} {x y : A} (hx : x ∈ S) (hy : y ∈ T) :
    joined (σ, S, T) (inl 0) (inl 1) ↔ (σ ⊔ (Setoid.block ↑S ⊔ Setoid.block ↑T)) x y := by
  let r := joined (σ, S, T)
  have hi : r (inl 0) (inr x) := (show (armBlock S).map (place 0) ≤ r from
    le_sup_left.trans le_sup_right) (hits hx)
  have hj : r (inl 1) (inr y) := (show (armBlock T).map (place 1) ≤ r from
    le_sup_right.trans le_sup_right) (hits hy)
  have he (U : Finset A) : (armBlock U).comap some = Setoid.block ↑U := by
    unfold armBlock
    ext a b
    simp [Setoid.comap_rel, Setoid.block_rel]
  have hr : r.comap inr = σ ⊔ (Setoid.block ↑S ⊔ Setoid.block ↑T) := by
    unfold r joined
    rw [comap_map_sup_eq_sup_comap inr_injective, trace_pair, he, he]
  rw [← hr]
  exact ⟨fun h => r.trans' (r.symm' hi) (r.trans' h hj),
    fun h => r.trans' hi (r.trans' h (r.symm' hj))⟩

omit [Fintype A] in
private theorem isolated (σ : Setoid A) (U : Finset A) {i j : Fin 2} (hne : i ≠ j) :
    ¬(σ.map inr ⊔ (armBlock U).map (place j)) (inl i) (inl j) := by
  have h : σ.map inr ⊔ (armBlock U).map (place j) ≤ Setoid.block (Set.range (place j)) :=
    sup_le ((σ.map_le_block_range inr).trans
      (Setoid.block_mono (by rintro _ ⟨x, rfl⟩; exact ⟨some x, rfl⟩)))
      (Setoid.map_le_block_range _ _)
  intro hij
  obtain ⟨_ | x, he⟩ := ((Setoid.block_rel.mp (h hij)).resolve_left
    (fun e => hne (inl.inj e))).1
  · exact hne (inl.inj he.symm)
  · contradiction

open scoped Classical in
private noncomputable def contact (w : Config A) : ℝ :=
  if joined w (inl 0) (inl 1) then 1 else 0

private theorem contact_eq [Nonempty A] :
    contact (A := A) = markedPair ⊤ univ univ -
      ∑ π ∈ univ.erase (⊤ : Setoid A), sepCoeff (blockSet π).card •
        ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L, markedPair π L K := by
  classical
  rw [sum_erase_eq_sub (mem_univ ⊤), blockSet_top]
  simp only [sum_singleton, erase_singleton, sum_empty, smul_zero, sub_zero]
  funext ⟨σ, S, T⟩
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, contact]
  have hempty : armBlock (∅ : Finset A) = ⊥ := by simp [armBlock, Setoid.block_singleton]
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · have e : joined (σ, ∅, T) = σ.map inr ⊔ (armBlock T).map (place 1) := by
      simp [joined, hempty, Setoid.map_bot]
    rw [e, ite_eq_right (isolated σ T zero_ne_one)]
    simp [markedPair, marks]
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · have hn := mt (Setoid.symm' _) (isolated σ S (show (1 : Fin 2) ≠ 0 from one_ne_zero))
    have e : joined (σ, S, ∅) = σ.map inr ⊔ (armBlock S).map (place 0) := by
      simp [joined, hempty, Setoid.map_bot]
    rw [e, ite_eq_right hn]
    simp [markedPair, marks]
  have htop : markedPair ⊤ univ univ (σ, S, T) = 1 := by
    simp [markedPair, marks, show S.Nonempty from ⟨x, hx⟩, show T.Nonempty from ⟨y, hy⟩]
  rw [htop, contact_iff σ hx hy]
  simp only [markedPair_sum _ _ hx hy, mul_ite, mul_one, mul_zero]
  rw [sep_sum]
  split <;> simp

private noncomputable def weights (μ : Setoid A → ℝ) (t s : A → ℝ) (w : Config A) : ℝ :=
  μ w.1 * (armMass t w.2.1 * armMass s w.2.2)

private theorem sum_armBlock (t : A → ℝ) (f : Setoid (Option A) → ℝ) :
    ∑ π, starCenterLaw t π * f π = ∑ S, armMass t S * f (armBlock S) := by
  simp only [starCenterLaw, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq, armMass, armBlock]

private theorem mean_contact (μ : Setoid A → ℝ) (t s : A → ℝ) :
    connProb (lawJoin (lawMap inr μ) (lawJoin (lawMap (place 0) (starCenterLaw t))
      (lawMap (place 1) (starCenterLaw s)))) (inl 0) (inl 1) = lawExp (weights μ t s) contact := by
  classical
  rw [connProb_def, lawProb_eq_sum_mul, lawExp_apply]
  unfold contact joined
  simp only [sum_lawJoin_mul, mul_assoc, ← mul_sum, sum_lawMap_mul, sum_armBlock, weights,
    Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

private theorem mean_markedPair (μ : Setoid A → ℝ) {t s : A → ℝ}
    (ht : ∀ i, t i ≠ 1) (hs : ∀ i, s i ≠ 1) (π : Setoid A)
    (hDt : 1 + ∑ K ∈ blockSet π, ((∏ i ∈ K, (1 - t i)⁻¹) - 1) ≠ 0)
    (hDs : 1 + ∑ K ∈ blockSet π, ((∏ i ∈ K, (1 - s i)⁻¹) - 1) ≠ 0) (L K : Finset A) :
    lawExp (weights μ t s) (markedPair π L K) =
      lowerSum π (lawJoin (lawJoin μ (starLaw t)) (starLaw s)) *
        (starPointedVal π L t * starPointedVal π K s) := by
  have h (ν ρ : Setoid A → ℝ) : lowerSum π (lawJoin ν ρ) = lowerSum π ν * lowerSum π ρ :=
    lawProb_Iic_lawJoin _ _ _
  rw [h, h, mul_assoc (lowerSum π μ), mul_assoc (lowerSum π μ),
    mul_mul_mul_comm (lowerSum π (starLaw t)),
    lowerSum_mul_starPointedVal _ _ ht hDt, lowerSum_mul_starPointedVal _ _ hs hDs,
    lowerSum_apply, lawProb_eq_sum_mul]
  simp only [lawExp_apply, Fintype.sum_prod_type, sum_mul_sum, weights, markedPair]
  simp only [mul_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun S _ => sum_congr rfl fun T _ => ?_
  ac_rfl

/-- **Exact paired response.** After adding two independent fresh stars, the separation
probability of their centres is a linear functional of the new marginal on the old labels. -/
theorem pairedResponse_exact [Nonempty A] {μ : Setoid A → ℝ} (hμ : ∑ σ, μ σ = 1)
    {t s : A → ℝ} (ht1 : ∀ i, t i ≠ 1) (hs1 : ∀ i, s i ≠ 1)
    (hDt : ∀ π : Setoid A, 1 + ∑ K ∈ blockSet π, ((∏ i ∈ K, (1 - t i)⁻¹) - 1) ≠ 0)
    (hDs : ∀ π : Setoid A, 1 + ∑ K ∈ blockSet π, ((∏ i ∈ K, (1 - s i)⁻¹) - 1) ≠ 0) :
    let emb0 : Option A → Fin 2 ⊕ A := Option.elim' (inl (0 : Fin 2)) inr
    let emb1 : Option A → Fin 2 ⊕ A := Option.elim' (inl (1 : Fin 2)) inr
    let ρ : Setoid (Fin 2 ⊕ A) → ℝ := lawJoin (lawMap inr μ)
      (lawJoin (lawMap emb0 (starCenterLaw t)) (lawMap emb1 (starCenterLaw s)))
    let lam : Setoid A → ℝ := lawComap inr ρ
    1 - connProb ρ (inl 0) (inl 1) = pairedResponse t s lam := by
  dsimp only
  rw [lawComap_inr_twoStars, pairedResponse_eq, mean_contact, contact_eq, map_sub,
    sub_sub_eq_add_sub]
  have he (π : Setoid A) := mean_markedPair μ ht1 hs1 π (hDt π) (hDs π)
  simp only [map_sum, map_smul, smul_eq_mul, he, lowerSum_top, sum_lawJoin, hμ, sum_starLaw,
    one_mul, mul_assoc, mul_sum]
  ring

/-- Exact separation for two fresh stars with rates in `[0, 1)`. -/
theorem pairedResponse_exact_of_mem_Ico [Nonempty A] {μ : Setoid A → ℝ} (hμ : ∑ σ, μ σ = 1)
    {t s : A → ℝ} (ht : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1) (hs : ∀ i, s i ∈ Set.Ico (0 : ℝ) 1) :
    let ρ := lawJoin (lawMap inr μ) (lawJoin
      (lawMap (Option.elim' (inl (0 : Fin 2)) inr) (starCenterLaw t))
      (lawMap (Option.elim' (inl (1 : Fin 2)) inr) (starCenterLaw s)))
    1 - connProb ρ (inl 0) (inl 1) = pairedResponse t s (lawComap inr ρ) :=
  pairedResponse_exact hμ (fun i => (ht i).2.ne) (fun i => (hs i).2.ne)
    (fun π => (starPointedVal_den_pos ht π).ne') (fun π => (starPointedVal_den_pos hs π).ne')

end Percolation.BondPair
