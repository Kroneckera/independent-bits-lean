/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product
public import PosetLaws.Laws.CommonVariable
public import Mathlib.Analysis.Convex.Caratheodory

/-!
# Independent variables with values in chains

Let `X₁, …, X_d` be independent random variables with values in finite chains, with any laws, and
let `g` be an increasing map of `(X₁, …, X_d)` into a finite poset `P`. Then the law of
`g(X₁, …, X_d)` is the law of an increasing map of `d (|P| - 1)` independent bits, whatever the
lengths of the chains are (`pushMass_prod_mem_finiteImageLawsDim`).

Proof: keep the laws of all variables but one. The law of the result depends linearly on the law of
the remaining variable, so it is a convex combination of points of the simplex of the laws on `P`,
and by Carathéodory's theorem `|P|` of these points are enough (`exists_support_card_le`). So we may
replace the laws of the variables, one after the other, by laws that charge at most `|P|` points of
the chain. Such a law comes from `|P| - 1` bits.

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset Function BernoulliCube

/-! ### Carathéodory's theorem for laws -/

/-- Points of a simplex of laws that are affinely independent are linearly independent, so there are
at most as many as points in the poset. -/
theorem card_le_of_affineIndependent {P : Type*} [Fintype P] {ι : Type*} [Fintype ι]
    {z : ι → P → ℝ} (hz : ∀ i, ∑ v, z i v = 1) (h : AffineIndependent ℝ z) :
    Fintype.card ι ≤ Fintype.card P := by
  have hl : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∑ i, c i = 0 := by
      have h1 : ∑ v, (∑ i, c i • z i) v = 0 := by rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [sum_comm] at h1
      simpa only [← mul_sum, hz, mul_one] using h1
    exact fun i => affineIndependent_iff.1 h univ c h0 hc i (mem_univ i)
  simpa using hl.fintype_card_le_finrank

/-- **Few points are enough**: a convex combination of laws on `P`, indexed by a finite type, is a
convex combination with at most `|P|` nonzero weights. -/
theorem exists_support_card_le {P α : Type*} [Fintype P] [Fintype α] {ν : α → P → ℝ}
    (hν : ∀ a, ∑ v, ν a v = 1) {w : α → ℝ} (hw : w ∈ simplex α) :
    ∃ w' ∈ simplex α, #{a | w' a ≠ 0} ≤ Fintype.card P ∧
      ∑ a, w' a • ν a = ∑ a, w a • ν a := by
  classical
  have hmem : ∑ a, w a • ν a ∈ convexHull ℝ (Set.range ν) :=
    (convex_convexHull ℝ _).sum_mem (fun a _ => hw.1 a) hw.2 fun a _ =>
      subset_convexHull ℝ _ ⟨a, rfl⟩
  obtain ⟨ι, _, z, c, hz, haff, hc0, hc1, hc⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  choose e he using fun i => hz ⟨i, rfl⟩
  have hcard := card_le_of_affineIndependent (fun i => by rw [← he i]; exact hν _) haff
  refine ⟨pushMass e c, ⟨fun a => sum_nonneg fun i _ => (hc0 i).le, (sum_pushMass e c).trans hc1⟩,
    ?_, ?_⟩
  · have hsub : (univ.filter fun a => pushMass e c a ≠ 0) ⊆ univ.image e := fun a ha => by
      by_contra h
      refine (mem_filter.1 ha).2 (sum_eq_zero fun i hi => absurd ?_ h)
      exact mem_image.2 ⟨i, mem_univ i, (mem_filter.1 hi).2⟩
    exact ((card_le_card hsub).trans card_image_le).trans hcard
  · rw [← hc]
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_pushMass_mul e c fun a => ν a v]
    simp only [he]

/-! ### Independent variables on chains -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {α : κ → Type*} [∀ i, Fintype (α i)]
  [∀ i, DecidableEq (α i)] {P : Type*} [Fintype P] [DecidableEq P]

omit [Fintype P] in
/-- The law of a function of independent variables depends linearly on the law of one of them. -/
theorem pushMass_prod_update (g : (∀ i, α i) → P) (w : ∀ i, α i → ℝ) (i : κ) (u : α i → ℝ) :
    pushMass g (fun k => ∏ j, update w i u j (k j)) =
      ∑ a, u a • pushMass g fun k => ∏ j, update w i (Pi.single a 1) j (k j) := by
  have hprod : ∀ (u : α i → ℝ) (k : ∀ i, α i),
      ∏ j, update w i u j (k j) = u (k i) * ∏ j ∈ univ.erase i, w j (k j) := fun u k => by
    rw [← mul_prod_erase univ _ (mem_univ i), update_self]
    exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  funext v
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pushMass_apply, hprod, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  simp [Pi.single_apply]

/-- The laws of the variables can be replaced by laws that charge at most `|P|` points each, without
a change of the law of the result. -/
theorem exists_small_supports (g : (∀ i, α i) → P) {w : ∀ i, α i → ℝ}
    (hw : ∀ i, w i ∈ simplex (α i)) (s : Finset κ) :
    ∃ w' : ∀ i, α i → ℝ, (∀ i, w' i ∈ simplex (α i)) ∧
      (∀ i ∈ s, #{a | w' i a ≠ 0} ≤ Fintype.card P) ∧
      pushMass g (fun k => ∏ i, w' i (k i)) = pushMass g fun k => ∏ i, w i (k i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, hw, fun i hi => absurd hi (notMem_empty i), rfl⟩
  | insert i s hi ih =>
    obtain ⟨w', hw', hs, hlaw⟩ := ih
    have hpt : ∀ a : α i, (Pi.single a 1 : α i → ℝ) ∈ simplex (α i) := fun a =>
      ⟨fun b => by rw [Pi.single_apply]; split_ifs <;> norm_num, Fintype.sum_pi_single' a 1⟩
    have hupd : ∀ {u : α i → ℝ}, u ∈ simplex (α i) → ∀ j, update w' i u j ∈ simplex (α j) :=
      fun {u} hu j => by
        rcases eq_or_ne j i with rfl | hj
        · rwa [update_self]
        · rw [update_of_ne hj]; exact hw' j
    obtain ⟨u, hu, hcard, hsum⟩ := exists_support_card_le
      (ν := fun a => pushMass g fun k => ∏ j, update w' i (Pi.single a 1) j (k j))
      (fun a => (sum_pushMass _ _).trans (prod_mem_simplex (hupd (hpt a))).2) (hw' i)
    refine ⟨update w' i u, hupd hu, fun j hj => ?_, ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · rwa [update_self]
      · rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hs j hj
    · rw [pushMass_prod_update, hsum, ← pushMass_prod_update, update_eq_self, hlaw]

/-- A law of positive masses at no more than `n` points of a finite chain comes from `n - 1`
bits. -/
theorem mem_finiteImageLawsDim_of_linearOrder {β : Type*} [Fintype β] [LinearOrder β]
    [MeasurableSpace β] {u : β → ℝ} (hu : u ∈ simplex β) {n : ℕ} (hn : #{a | u a ≠ 0} ≤ n) :
    u ∈ finiteImageLawsDim β (n - 1) := by
  refine finiteImageLawsDim_mono β (Nat.sub_le_sub_right ?_ 1)
    (mem_finiteImageLawsDim_of_isChain (R := {a | u a ≠ 0}) (fun a _ b _ _ => le_total a b) hu
      fun a ha => not_not.1 ha)
  rwa [← Set.ncard_coe_finset, coe_filter_univ] at hn

/-- **Independent variables on chains.** Let `X i` be `d` independent variables with values in
finite chains and with the laws `w i`, and let `g` be an increasing map into a finite poset `P`.
Then the law of `g (X₁, …, X_d)` is the law of an increasing map of `d (|P| - 1)` independent bits.
-/
theorem pushMass_prod_mem_finiteImageLawsDim {β : κ → Type*} [∀ i, Fintype (β i)]
    [∀ i, LinearOrder (β i)] [PartialOrder P] [MeasurableSpace P] {g : (∀ i, β i) → P}
    (hg : Monotone g) {w : ∀ i, β i → ℝ} (hw : ∀ i, w i ∈ simplex (β i)) :
    pushMass g (fun k => ∏ i, w i (k i)) ∈
      finiteImageLawsDim P (Fintype.card κ * (Fintype.card P - 1)) := by
  classical
  obtain ⟨w', hw', hs, hlaw⟩ := exists_small_supports g hw univ
  rw [← hlaw]
  -- each variable is an increasing function of `|P| - 1` bits
  have hread := fun i => by
    letI : MeasurableSpace (β i) := ⊤
    exact mem_finiteImageLawsDim_iff_readingLaw.1
      (mem_finiteImageLawsDim_of_linearOrder (hw' i) (hs i (mem_univ i)))
  choose p f hp hf hpf using hread
  let q : (Σ _ : κ, Fin (Fintype.card P - 1)) → ℝ := fun e => p e.1 e.2
  let F : ((Σ _ : κ, Fin (Fintype.card P - 1)) → Bool) → ∀ i, β i := fun x i =>
    f i fun b => x ⟨i, b⟩
  have hF : Monotone F := fun x y hxy i => hf i fun b => hxy ⟨i, b⟩
  have hlawF : readingLaw q F = fun k => ∏ i, w' i (k i) := funext fun k => by
    have h := bernExp_prod_sigma q fun i y => if f i y = k i then (1 : ℝ) else 0
    rw [prod_congr rfl fun i _ => congrFun (hpf i) (k i)]
    refine (bernExp_congr q fun x => ?_).trans h
    rw [prod_boole]
    simp [F, funext_iff]
  rw [← hlawF, pushMass_readingLaw]
  exact readingLaw_mem_finiteImageLawsDim (fun e => hp e.1 e.2) (hg.comp hF) (by simp)

end PosetLaws.Laws
