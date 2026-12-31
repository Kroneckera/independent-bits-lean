/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Insertion
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Sahi's inequalities of all orders for products of chains

Let `X₁, …, X_m` be independent random elements, and for `j = 1, …, n` let `A_j` be the event that
conditions `X_e ∈ C_{j,e}` are fulfilled for all `e`. If for every `e` the sets
`C_{1,e}, …, C_{n,e}` are nested (of any two, one contains the other), then `Eₙ(A₁, …, Aₙ) ≥ 0`
(`sahiSum_measureReal_nonneg_of_nested`). Here `Eₙ` is Sahi's functional of order `n`.

The probability of the intersection of the `A_j`, `j ∈ B`, is `∏ e, min_{j ∈ B} a_{j,e}` with
`a_{j,e} = P(X_e ∈ C_{j,e})`. So the theorem is a statement about numbers of the unit interval
(`sahiSum_prod_inf_nonneg`). Its proof removes the factors one after the other. Let `s_j` be the
numbers of one factor, and let `s_i` be the smallest one. If another number `s_k` is raised to one,
the functional does not increase: only the block of `k` changes, and the rest of the partition
contributes the functional of a smaller set of indices, which is nonnegative by induction
(`sahiSum_raise_le`). When all `s_k` with `k ≠ i` are one, `s_i` is a factor of the functional
(`le_sahiSum_inf_mul`).

The theorem is due to Lieb and Sahi. The mathematics is in *Monotone Functions of Independent Bits*,
the chapter on more than three increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset unitInterval

variable {ι κ : Type*} [DecidableEq ι]

/-- If `m` grows at the sets that contain `k`, but not at those that also contain `i`, and if the
functionals of `m` on the smaller sets that contain `i` are nonnegative, then the functional does
not increase. -/
theorem sahiSum_raise_le {m m' : Finset ι → ℝ} {S : Finset ι} {i k : ι} (hi : i ∈ S) (hk : k ∈ S)
    (h : ∀ B ⊆ S, k ∉ B → m' B = m B) (hle : ∀ B ⊆ S, k ∈ B → m B ≤ m' B)
    (heq : ∀ B ⊆ S, k ∈ B → i ∈ B → m' B = m B) (hS : ∀ T ⊂ S, i ∈ T → 0 ≤ sahiSum m T) :
    sahiSum m' S ≤ sahiSum m S := by
  rw [← sub_nonpos, sahiSum_sub_sahiSum hk h, neg_nonpos]
  refine sum_nonneg fun T hT => ?_
  obtain ⟨hTS, hkT⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTS
  by_cases hiT : i ∈ T
  · rw [heq T hTS hkT hiT, sub_self, mul_zero, zero_mul]
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hle T hTS hkT)))
      (hS _ (sdiff_ssubset hTS ⟨k, hkT⟩) (mem_sdiff.2 ⟨hi, hiT⟩))

/-- **Removing one factor.** Let `s_i` be the smallest of the numbers `s_j`, `j ∈ S`. Suppose that
the functionals of `B ↦ (min_{j ∈ B} s'_j) β(B)` on all smaller sets are nonnegative, for all
numbers `s'_j` in `[0, 1]`. Then on `S` the factor `min_{j ∈ B} s_j` can be replaced by the factor
`s_i` in front of the functional, which does not increase. -/
theorem le_sahiSum_inf_mul {β : Finset ι → ℝ} (hβ : ∀ B, 0 ≤ β B) {S : Finset ι} {s : ι → I} {i : ι}
    (hi : i ∈ S) (hs : ∀ j ∈ S, s i ≤ s j)
    (hS : ∀ T ⊂ S, T.Nonempty → ∀ s' : ι → I, 0 ≤ sahiSum (fun B => (B.inf s' : I) * β B) T) :
    s i * sahiSum β S ≤ sahiSum (fun B => (B.inf s : I) * β B) S := by
  -- raise the numbers `s j`, `j ∈ J`, to one
  have key : ∀ J ⊆ S.erase i, sahiSum (fun B => (B.inf (J.piecewise (1 : ι → I) s) : I) * β B) S ≤
      sahiSum (fun B => (B.inf s : I) * β B) S := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; rw [piecewise_empty]
    | insert k J hkJ ih =>
      intro hJ
      obtain ⟨hk, hJ⟩ := insert_subset_iff.1 hJ
      refine le_trans ?_ (ih hJ)
      set t := J.piecewise (1 : ι → I) s with ht
      have htk : (insert k J).piecewise (1 : ι → I) s = Function.update t k 1 :=
        piecewise_insert _ _ _ _
      have hti : ∀ j ∈ S, t i ≤ t j := fun j hj => by
        rw [ht, piecewise_eq_of_notMem _ _ _ fun h => (mem_erase.1 (hJ h)).1 rfl]
        by_cases hjJ : j ∈ J
        · rw [piecewise_eq_of_mem _ _ _ hjJ]; exact le_one'
        · rw [piecewise_eq_of_notMem _ _ _ hjJ]; exact hs j hj
      have hle : t ≤ Function.update t k 1 := le_update_iff.2 ⟨le_one', fun _ _ => le_rfl⟩
      rw [htk]
      refine sahiSum_raise_le hi (mem_of_mem_erase hk) (fun B _ hkB => ?_) (fun B _ _ => ?_)
        (fun B hB _ hiB => ?_) fun T hT hiT => hS T hT ⟨i, hiT⟩ t
      · rw [inf_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hkB) _ _]
      · exact mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 (inf_mono_fun fun j _ => hle j))
          (hβ B)
      · have h1 : B.inf t = t i :=
          le_antisymm (inf_le hiB) (Finset.le_inf fun j hj => hti j (hB hj))
        have h2 : B.inf (Function.update t k 1) ≤ t i :=
          (inf_le hiB).trans_eq (Function.update_of_ne (mem_erase.1 hk).1.symm _ _)
        rw [le_antisymm (h2.trans_eq h1.symm) (inf_mono_fun fun j _ => hle j)]
  refine le_trans (le_of_eq (Eq.symm ?_)) (key _ subset_rfl)
  have ht : ∀ j ∈ S, j ≠ i → (S.erase i).piecewise (1 : ι → I) s j = 1 := fun j hj hji =>
    piecewise_eq_of_mem _ _ _ (mem_erase.2 ⟨hji, hj⟩)
  have hti : (S.erase i).piecewise (1 : ι → I) s i = s i :=
    piecewise_eq_of_notMem _ _ _ (notMem_erase i S)
  refine sahiSum_eq_mul_of_mem hi _ (fun B hB hiB => ?_) fun B hB hiB => ?_
  · refine congrArg (fun x : I => (x : ℝ) * β B) (le_antisymm ((inf_le hiB).trans_eq hti) ?_)
    refine Finset.le_inf fun j hj => ?_
    obtain rfl | hji := eq_or_ne j i
    · exact hti.ge
    · rw [ht j (hB hj) hji]; exact le_one'
  · rw [inf_congr rfl fun j hj => ht j (hB hj) fun h => hiB (h ▸ hj)]
    rw [show B.inf (fun _ => (1 : I)) = 1 from
      le_antisymm le_one' (Finset.le_inf fun _ _ => le_rfl), Set.Icc.coe_one, one_mul]

/-- **Products of chains, as a statement about numbers**: for numbers `a j e` of the unit interval
and `m B = ∏ e ∈ K, min_{j ∈ B} a j e` Sahi's functional is nonnegative. -/
theorem sahiSum_prod_inf_nonneg (a : ι → κ → I) (K : Finset κ) {S : Finset ι} (hS : S.Nonempty) :
    0 ≤ sahiSum (fun B => ∏ e ∈ K, ((B.inf fun j => a j e : I) : ℝ)) S := by
  classical
  induction S using Finset.strongInduction generalizing a K with
  | H S ih =>
    induction K using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact sahiSum_one_nonneg hS
    | insert e K he ihK =>
      obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => a j e) hS
      have h := le_sahiSum_inf_mul (s := fun j => a j e)
        (β := fun B => ∏ e ∈ K, ((B.inf fun j => a j e : I) : ℝ))
        (fun B => prod_nonneg fun _ _ => nonneg _) hi hmin fun T hT hT' s' => by
          have := ih T hT (fun j => Function.update (a j) e (s' j)) (insert e K) hT'
          simp only [prod_insert he, Function.update_self] at this
          refine this.trans_eq (sahiSum_congr fun B _ _ => congrArg _ ?_)
          refine prod_congr rfl fun e' he' => ?_
          simp only [Function.update_of_ne (show e' ≠ e from fun h => he (h ▸ he'))]
      simp only [prod_insert he]
      exact (mul_nonneg (nonneg _) ihK).trans h

section Events

open MeasureTheory ProbabilityTheory

variable [Fintype κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓧 : κ → Type*} [∀ e, MeasurableSpace (𝓧 e)] {X : ∀ e, Ω → 𝓧 e} {C : ι → ∀ e, Set (𝓧 e)}

/-- **Sahi's inequalities of all orders for products of chains.** Let `X e` be independent random
elements, and let `A j` be the event that `X e ∈ C j e` for all `e`. If for every `e` the sets
`C j e` are nested, then Sahi's functional of the events `A j` is nonnegative, for every number of
events. -/
theorem sahiSum_measureReal_nonneg_of_nested (hX : iIndepFun X P)
    (hC : ∀ j e, MeasurableSet (C j e)) (hn : ∀ e i j, C i e ⊆ C j e ∨ C j e ⊆ C i e)
    {S : Finset ι} (hS : S.Nonempty) :
    0 ≤ sahiSum (fun B => P.real (⋂ j ∈ B, ⋂ e, X e ⁻¹' C j e)) S := by
  have := hX.isProbabilityMeasure
  let a : ι → κ → I := fun j e => ⟨P.real (X e ⁻¹' C j e), measureReal_nonneg, measureReal_le_one⟩
  -- the smallest of nested sets
  have hmin : ∀ (B : Finset ι) (e : κ), B.Nonempty → ∃ i ∈ B, ∀ j ∈ B, C i e ⊆ C j e := by
    intro B e hB
    induction hB using Finset.Nonempty.cons_induction with
    | singleton i => exact ⟨i, by simp⟩
    | cons k B hk hB ih =>
      obtain ⟨i, hi, h⟩ := ih
      obtain hik | hki := hn e i k
      · exact ⟨i, mem_cons_of_mem hi, fun j hj => (mem_cons.1 hj).elim (fun h' => h' ▸ hik) (h j)⟩
      · exact ⟨k, mem_cons_self k B, fun j hj =>
          (mem_cons.1 hj).elim (fun h' => h' ▸ subset_rfl) fun h' => hki.trans (h j h')⟩
  refine (sahiSum_prod_inf_nonneg a univ hS).trans_eq (sahiSum_congr fun B _ hB => ?_)
  have hset : ⋂ j ∈ B, ⋂ e, X e ⁻¹' C j e = ⋂ e ∈ (univ : Finset κ), X e ⁻¹' ⋂ j ∈ B, C j e := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]; exact ⟨fun h e _ j hj => h j hj e,
      fun h j hj e => h e (mem_univ e) j hj⟩
  rw [hset, measureReal_def, hX.measure_inter_preimage_eq_mul univ fun e _ =>
    B.measurableSet_biInter fun j _ => hC j e, ENNReal.toReal_prod]
  refine prod_congr rfl fun e _ => ?_
  obtain ⟨i, hi, h⟩ := hmin B e hB
  have h1 : ⋂ j ∈ B, C j e = C i e :=
    (Set.biInter_subset_of_mem hi).antisymm (Set.subset_iInter₂ h)
  have h2 : B.inf (fun j => a j e) = a i e := le_antisymm (inf_le hi)
    (Finset.le_inf fun j hj => measureReal_mono (Set.preimage_mono (h j hj)))
  rw [h1, h2]
  rfl

end Events

end PosetLaws.Sahi
