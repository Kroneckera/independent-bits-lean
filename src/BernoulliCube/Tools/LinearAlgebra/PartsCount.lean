/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# How often the parts of partitions can come back

Mathlib-only tool. Outline: `GUIDE.md` §15.

Let `P` be a nonempty subset of a finite set `W`, and let every set `W \ {i}`, `i ∈ P`, be divided
into parts `a i j` with `j` in a set of `m` elements. Let `N j` be the number of different `j`-th
parts. Then `∑ j, N j ≥ #P + m - 1` (`card_add_card_le_sum_card_image`).

The proof counts dimensions. A vector `t` on `P` and numbers `s j`, for all `j` except one index
`j₀`, define a function on the pairs `(j, c)` of an index and a `j`-th part `c`: the sum of `t i`
over the `i ∈ P` with `a i j = c`, and in addition `s j` at the part `a i₀ j` of one fixed `i₀`. If
this function vanishes, then its sum over the `j₀`-th parts shows `∑ i, t i = 0`, its sum over the
`j`-th parts `s j = 0`, and its sum over all parts that contain `x ∈ P` the equality `t x = 0`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

/-- **How often parts can come back.** For `i ∈ P ⊆ W` let `W \ {i}` be the union of pairwise
disjoint sets `a i j`, with `j` in a set of `m ≥ 1` elements. Then the numbers of different `j`-th
parts have at least the sum `#P + m - 1`. -/
theorem card_add_card_le_sum_card_image {ι J : Type*} [DecidableEq ι] [Fintype J] [Nonempty J]
    {W P : Finset ι} (hPW : P ⊆ W) (hP : P.Nonempty) {a : ι → J → Finset ι}
    (hd : ∀ i ∈ P, Pairwise (Function.onFun Disjoint (a i)))
    (hU : ∀ i ∈ P, univ.biUnion (a i) = W.erase i) :
    #P + Fintype.card J ≤ ∑ j, #(P.image fun i => a i j) + 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hP
  let j₀ : J := Classical.arbitrary J
  let F : ((P → ℝ) × ({j // j ≠ j₀} → ℝ)) →ₗ[ℝ]
      ((Σ j, {c // c ∈ P.image fun i => a i j}) → ℝ) :=
    { toFun := fun v p => (∑ i : P, if a i p.1 = p.2 then v.1 i else 0) +
        if h : p.1 ≠ j₀ then if a i₀ p.1 = p.2 then v.2 ⟨p.1, h⟩ else 0 else 0
      map_add' := fun v v' => by
        ext p
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ite_add_zero, sum_add_distrib]
        split_ifs <;> ring
      map_smul' := fun r v => by
        ext p
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, mul_sum, mul_ite, mul_zero]
        split_ifs <;> simp }
  -- sums over the parts with index `j`
  have hsum (v : (P → ℝ) × ({j // j ≠ j₀} → ℝ)) (j : J) (f : Finset ι → ℝ) :
      ∑ c : {c // c ∈ P.image fun i => a i j}, f c * F v ⟨j, c⟩ =
        ∑ i : P, f (a i j) * v.1 i + if h : j ≠ j₀ then f (a i₀ j) * v.2 ⟨j, h⟩ else 0 := by
    have h1 (i : P) : ∑ c : {c // c ∈ P.image fun i => a i j},
        f c * (if a i j = c then v.1 i else 0) = f (a i j) * v.1 i := by
      rw [Fintype.sum_eq_single ⟨a i j, mem_image_of_mem _ i.property⟩]
      · simp
      · intro c hc
        rw [ite_eq_right fun h => hc (Subtype.ext h.symm), mul_zero]
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm, sum_congr rfl fun i _ => h1 i]
    congr 1
    by_cases h : j ≠ j₀
    · simp only [dite_eq_left h]
      rw [Fintype.sum_eq_single ⟨a i₀ j, mem_image_of_mem _ hi₀⟩]
      · simp
      · intro c hc
        rw [ite_eq_right fun h => hc (Subtype.ext h.symm), mul_zero]
    · simp [dite_eq_right h]
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 (j : J) (f : Finset ι → ℝ) := hsum v j f
    simp only [hv, Pi.zero_apply, mul_zero, sum_const_zero] at h0
    have ht : ∑ i, v.1 i = 0 := by simpa using (h0 j₀ fun _ => 1).symm
    have hs : v.2 = 0 := funext fun j => by
      have := h0 j fun _ => 1
      simp only [one_mul, ht, zero_add, dite_eq_left j.property] at this
      exact this.symm
    refine Prod.ext (funext fun x => ?_) hs
    have hx : ∑ j, ∑ i : P, (if x.val ∈ a i j then (1 : ℝ) else 0) * v.1 i = 0 :=
      sum_eq_zero fun j _ => by
        have := h0 j fun c => if x.val ∈ c then 1 else 0
        simp only [hs, Pi.zero_apply, mul_zero, dite_eq_ite, ite_self, add_zero] at this
        exact this.symm
    have hone (i : P) : ∑ j, (if x.val ∈ a i j then (1 : ℝ) else 0) = if i = x then 0 else 1 := by
      have hmem : (∃ j, x.val ∈ a i j) ↔ x.val ≠ i := by
        rw [← (mem_erase (s := W)).trans (and_iff_left (hPW x.property)), ← hU i i.property]
        simp
      split_ifs with h
      · subst h
        exact sum_eq_zero fun j _ => ite_eq_right fun hj => hmem.1 ⟨j, hj⟩ rfl
      · obtain ⟨j, hj⟩ := hmem.2 fun h' => h (Subtype.ext h'.symm)
        rw [Fintype.sum_eq_single j fun j' hj' => ite_eq_right fun hx' =>
          disjoint_left.1 (hd i i.property hj') hx' hj, ite_eq_left hj]
    rw [sum_comm, sum_congr rfl fun i _ => by rw [← sum_mul, hone]] at hx
    simp only [ite_mul, zero_mul, one_mul] at hx
    have : ∑ i, (if i = x then 0 else v.1 i) = ∑ i, v.1 i - v.1 x := by
      rw [← sum_erase_eq_sub (mem_univ x), ← filter_ne' univ x, sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all
    rw [this, ht, zero_sub, neg_eq_zero] at hx
    exact hx
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  simp only [Fintype.card_coe] at h
  have := Fintype.card_pos (α := J)
  omega

end BernoulliCube
