/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import BernoulliCube.Product
public import Percolation.Law.Algebra
public import Percolation.Law.Star
public import Percolation.Network.HubPartition
public import Percolation.Undecidability.Defs

/-!
# Stars: the partition and the law of independent stars

Outline: `GUIDE.md` §10.4. Source: the setting of the hub undecidability theorem (catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4): a bond network without an edge
between two hidden vertices is a family of independent stars with hidden centres.

* The terminal partition of independent stars is the join of the blocks of their open arms
  (`Network.termPartition_starFamily`, from `Network.termPartition_eq_sup_iSup_block` of
  `Network/HubPartition`: networks whose hyperedges have at most one hidden member).
* The law of independent stars is the join of the laws `starLaw` of the single stars
  (`Law/Star`; `starFamilyLaw_sumElim`, `starFamilyLaw_option`, `starFamilyLaw_of_isEmpty`,
  `starFamilyLaw_eq_starLaw`); it has total mass one (`sum_starFamilyLaw`).
* `leafLaw q`: for one star with a sure arm at the root, the leaves are joined to the root
  independently with the arm probabilities `q` (`lawProb_leafLaw`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Independent stars as a network -/

namespace Network

variable {T : Type*} [DecidableEq T] {H : Type*} [DecidableEq H]

/-- Every arm of a star has one hidden member. -/
theorem starFamily_filter_isRight_card (e : H × T) :
    (((starFamily T H).members e).filter fun v => v.isRight).card ≤ 1 := by
  simp [Finset.filter_insert, Finset.filter_singleton]

/-- Independent stars form a bond network. -/
theorem isBond_starFamily : (starFamily T H).IsBond := fun _ =>
  (Finset.card_insert_le _ _).trans (by simp)

/-- **The partition of independent stars** is the join of the blocks of the open arms of the
stars. -/
theorem termPartition_starFamily (z : H × T → Bool) :
    (starFamily T H).termPartition Sum.inl z = ⨆ h, Setoid.block {i | z (h, i) = true} := by
  rw [termPartition_eq_sup_iSup_block _ starFamily_filter_isRight_card z]
  have hbot : (⨆ (e : H × T) (_ : z e = true),
      Setoid.block {i | Sum.inl i ∈ (starFamily T H).members e}) = ⊥ := by
    refine le_bot_iff.1 (iSup_le fun e => iSup_le fun _ => le_of_eq ?_)
    refine Setoid.block_eq_bot_iff.2 fun x hx y hy => ?_
    simp only [Set.mem_ofPred_eq, starFamily_members, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_false, Sum.inl.injEq] at hx hy
    exact hx.trans hy.symm
  rw [hbot, sup_bot_eq]
  refine iSup_congr fun h => congrArg Setoid.block (Set.ext fun i => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h', i'⟩, hz, hi, hh⟩
    simp only [starFamily_members, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at hi hh
    obtain rfl : i = i' := hi
    obtain rfl : h = h' := hh
    exact hz
  · intro hz
    exact ⟨(h, i), hz, by simp [starFamily_members], by simp [starFamily_members]⟩

end Network

/-! ### The law of one star and the law of independent stars -/

section Stars

variable {T : Type*} [Fintype T] [DecidableEq T]

variable {H H' : Type*} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

/-- The law of independent stars is the law of the join of the blocks of their open arms. -/
theorem starFamilyLaw_apply (p : H → T → ℝ) (π : Setoid T) :
    starFamilyLaw p π =
      bernProb (fun e : H × T => p e.1 e.2)
        {z | ⨆ h, Setoid.block {i | z (h, i) = true} = π} := by
  simp only [starFamilyLaw_def, Network.termLaw_apply, Network.termPartition_starFamily]

/-- Renaming the stars does not change the law. -/
theorem starFamilyLaw_comp_equiv (e : H' ≃ H) (p : H → T → ℝ) :
    starFamilyLaw (fun h' => p (e h')) = starFamilyLaw p := by
  funext π
  rw [starFamilyLaw_apply, starFamilyLaw_apply]
  have hset : {x : H × T → Bool | x ∘ Equiv.prodCongr e (Equiv.refl T) ∈
      {z : H' × T → Bool | ⨆ h', Setoid.block {i | z (h', i) = true} = π}} =
      {x : H × T → Bool | ⨆ h, Setoid.block {i | x (h, i) = true} = π} :=
    Set.ext fun x => (congrArg (· = π)
      (Equiv.iSup_comp (g := fun h => Setoid.block {i | x (h, i) = true}) e)).to_iff
  rw [← hset]
  exact (bernProb_comp_equiv (Equiv.prodCongr e (Equiv.refl T)) (fun x : H × T => p x.1 x.2) _).symm

/-- **Joins of star families**: the law of two independent families of stars is the join of their
laws. -/
theorem starFamilyLaw_sumElim (p : H → T → ℝ) (p' : H' → T → ℝ) :
    starFamilyLaw (Sum.elim p p') = lawJoin (starFamilyLaw p) (starFamilyLaw p') := by
  have hnet : Network.starFamily T (H ⊕ H') =
      ((Network.starFamily T H).glue (Network.starFamily T H')).comp
        (Equiv.sumProdDistrib H H' T) := by
    refine Network.ext ?_
    funext x
    rcases x with ⟨h | h, t⟩ <;>
      simp only [Network.starFamily_members, Network.members_comp, Equiv.sumProdDistrib_apply_left,
        Equiv.sumProdDistrib_apply_right, Network.glue, Network.members_union_inl,
        Network.members_union_inr, Network.members_map, Finset.image_insert,
        Finset.image_singleton, Sum.map_inl, Sum.map_inr, id]
  have hbias : (fun e : (H ⊕ H') × T => Sum.elim p p' e.1 e.2) =
      Sum.elim (fun e : H × T => p e.1 e.2) (fun e : H' × T => p' e.1 e.2) ∘
        Equiv.sumProdDistrib H H' T := by
    funext x
    rcases x with ⟨h | h, t⟩ <;> rfl
  rw [starFamilyLaw_def, hnet, hbias, Network.termLaw_comp, Network.termLaw_glue]
  rfl

/-- The law of no stars is the point mass at the finest partition. -/
theorem starFamilyLaw_of_isEmpty [IsEmpty H] (p : H → T → ℝ) :
    starFamilyLaw p = Pi.single ⊥ 1 := by
  funext π
  rw [starFamilyLaw_apply, Pi.single_apply]
  simp only [iSup_of_empty]
  by_cases h : π = ⊥
  · have hs : {z : H × T → Bool | (⊥ : Setoid T) = π} = Set.univ := by
      ext z
      simp [h]
    rw [hs, bernProb_univ]
    simp [h]
  · have h' : ¬ (⊥ : Setoid T) = π := fun h'' => h h''.symm
    have hs : {z : H × T → Bool | (⊥ : Setoid T) = π} = ∅ := by
      ext z
      simp [h']
    rw [hs, bernProb_empty]
    simp [h]

/-- The law of one star. -/
theorem starFamilyLaw_eq_starLaw [Unique H] (p : H → T → ℝ) :
    starFamilyLaw p = starLaw (p default) := by
  funext π
  have hs : {z : H × T → Bool | ⨆ h, Setoid.block {i | z (h, i) = true} = π} =
      {x : H × T → Bool | x ∘ (Equiv.uniqueProd T H).symm ∈
        {y : T → Bool | Setoid.block {i | y i = true} = π}} := by
    ext z
    simp only [Set.mem_ofPred_eq, iSup_unique, Function.comp_apply, Equiv.uniqueProd_symm_apply]
  have hcoe : ∀ x : T → Bool,
      ((univ.filter fun i => x i = true : Finset T) : Set T) = {i | x i = true} := fun x => by
    ext i
    simp
  rw [starFamilyLaw_apply, starLaw_apply, hs, bernProb_comp_equiv (Equiv.uniqueProd T H).symm,
    bernProb_def, bernExp]
  refine Fintype.sum_equiv (openSetEquiv T) _ _ fun x => ?_
  simp only [openSetEquiv_apply, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hcoe,
    bernWeight_eq_prod_filter, Function.comp_apply, Equiv.uniqueProd_symm_apply]
  split_ifs <;> simp

/-- **One more star**: the law of independent stars is the join of the law of one star with the
law of the others. With `starFamilyLaw_of_isEmpty`, the law of independent stars is the join of
the laws of the single stars. -/
theorem starFamilyLaw_option (p : Option H → T → ℝ) :
    starFamilyLaw p = lawJoin (starLaw (p none)) (starFamilyLaw fun h => p (some h)) := by
  rw [← starFamilyLaw_comp_equiv (Equiv.optionEquivSumPUnit.{0} H).symm p,
    ← starFamilyLaw_eq_starLaw (fun _ : Unit => p none), lawJoin_comm]
  convert starFamilyLaw_sumElim (fun h => p (some h)) (fun _ : Unit => p none) using 2
  funext x
  cases x <;> rfl

/-- Independent stars have total mass one. -/
theorem sum_starFamilyLaw (p : H → T → ℝ) : ∑ σ, starFamilyLaw p σ = 1 :=
  Network.sum_termLaw_eq_one _ _ _

end Stars

/-! ### Independent leaves -/

section Leaves

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **Independent leaves**: one star with a sure arm at the root `none` and an arm of probability
`q l` at every leaf `some l`. -/
noncomputable def leafLaw (q : Λ → ℝ) : Setoid (Option Λ) → ℝ :=
  starFamilyLaw fun (_ : Fin 1) c => c.elim 1 q

/-- The total mass of `leafLaw`. -/
theorem sum_leafLaw (q : Λ → ℝ) : ∑ σ, leafLaw q σ = 1 :=
  sum_starFamilyLaw _

/-- Under `leafLaw q` the leaves of `S` are joined to the root and those of `S'` are not with
probability `∏_S q ∏_{S'} (1 - q)`. -/
theorem lawProb_leafLaw (q : Λ → ℝ) {S S' : Finset Λ} (h : Disjoint S S') :
    lawProb (leafLaw q) {σ | (∀ l ∈ S, σ none (some l)) ∧ ∀ l ∈ S', ¬σ none (some l)} =
      (∏ l ∈ S, q l) * ∏ l ∈ S', (1 - q l) := by
  classical
  let e : Λ ↪ Fin 1 × Option Λ := Function.Embedding.some.trans (Function.Embedding.sectR 0 _)
  have hset (x : Fin 1 × Option Λ → Bool) : (Network.starFamily (Option Λ) (Fin 1)).termPartition
      Sum.inl (Function.update x (0, none) true) ∈
        {σ : Setoid (Option Λ) | (∀ l ∈ S, σ none (some l)) ∧ ∀ l ∈ S', ¬σ none (some l)} ↔
      (∀ a ∈ S.map e, x a = true) ∧ ∀ a ∈ S'.map e, x a = false := by
    simp [Network.termPartition_starFamily, Setoid.block_rel, e]
  rw [leafLaw, starFamilyLaw_def, lawProb_termLaw, ← bernExp_ite_one,
    bernExp_split _ _ ((0 : Fin 1), none)]
  simp only [Option.elim_none, sub_self, zero_mul, add_zero, one_mul, hset, bernExp_ite_one]
  rw [bernProb_forall_true_and_forall_false _ ((disjoint_map e).2 h), prod_map, prod_map]
  rfl

/-- Under `leafLaw q` the leaves of `S` are joined to the root with probability `∏_S q`. -/
theorem lawProb_leafLaw_forall (q : Λ → ℝ) (S : Finset Λ) :
    lawProb (leafLaw q) {σ | ∀ l ∈ S, σ none (some l)} = ∏ l ∈ S, q l := by
  simpa using lawProb_leafLaw q (disjoint_empty_right S)

/-- Under `leafLaw q` the leaf `l` is joined to the root with probability `q l`. -/
theorem lawProb_leafLaw_single (q : Λ → ℝ) (l : Λ) :
    lawProb (leafLaw q) {σ | σ none (some l)} = q l := by
  simpa using lawProb_leafLaw_forall q {l}

end Leaves

end Percolation
