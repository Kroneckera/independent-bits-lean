/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Decision.Statements
public import PosetLaws.Undecidability.Membership.FiniteMembership
public import ComputableAnalysis.Computability.ComputablePred

/-!
# Decidability of membership in the finite image laws with `m` inputs

Membership of rational laws in the finite image laws with a fixed number of inputs `F_m(P)` is
decidable, given that real feasibility of polynomial systems is (GUIDE.md §9).

Statement in words: `F_m(P)` consists of the reading laws of monotone maps on `m` Bernoulli
inputs (`mem_finiteImageLawsDim_iff_readingLaw`), and monotone maps and order isomorphisms
transport it (`pushMass_mem_finiteImageLawsDim`, `comp_orderIso_mem_finiteImageLawsDim_iff`). A
rational law on a coded poset is the reading law of a monotone map on `N` inputs iff some table
`t` of a monotone map `{0,1}^N → P` (`List.listsOver`, `TableMono`) has a feasible membership system
`membershipSystem |P| q N t` (`exists_readingLaw_iff_exists_realFeasible`, in
`Membership/FiniteMembership`), so it lies in `F_m(P)` iff a finite disjunction over the tables
holds, each disjunct decidable when real feasibility is
(`mem_finiteImageLawsDim_iff_exists_realFeasible`). So membership in `F_m(P)` is decidable,
uniformly in a coded poset
(`finiteMembershipDimDecidableUniform_of_realFeasibilityDecidable`), hence for a fixed poset
through its code (`finiteMembershipDimDecidable_of_finiteMembershipDimDecidableUniform`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset Mrdp BernoulliCube PosetLaws.Tools Primrec PosetLaws.Laws

/-! ### Membership -/

/-- A rational law on a coded poset lies in `F_m(P)` iff, for some table of a monotone map on
`m` inputs, its membership system is feasible over the reals. -/
theorem mem_finiteImageLawsDim_iff_exists_realFeasible (c : PosetCode) (h : c.IsPartialOrder)
    (q : RatVec ℕ) (m : ℕ) :
    q.onPoset c h ∈ finiteImageLawsDim (c.Poset h) m ↔
      ∃ t ∈ (List.range c.1).listsOver (2 ^ m), TableMono (fun a b => (a, b) ∈ c.2) m t ∧
        (membershipSystem c.1 q m t).RealFeasible :=
  mem_finiteImageLawsDim_iff_readingLaw.trans (exists_readingLaw_iff_exists_realFeasible c h q m)

/-- **Membership in `F_m(P)` is decidable, uniformly in the poset**, given that real feasibility
is. -/
theorem finiteMembershipDimDecidableUniform_of_realFeasibilityDecidable
    (h : RealFeasibilityDecidable) : FiniteMembershipDimDecidableUniform := by
  -- the data `x = ((c, m), q)` and a table `t`, in the context `(x, t)`
  have hF : ComputablePred fun z : ((PosetCode × ℕ) × RatVec ℕ) × List ℕ =>
      (membershipSystem z.1.1.1.1 z.1.2 z.1.1.2 z.2).RealFeasible :=
    ComputablePred.comp h (primrec_membershipSystem.comp
      (((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)).pair
        ((snd.comp (fst.comp fst)).pair snd))).to_comp
  have hD : ComputablePred fun z : ((PosetCode × ℕ) × RatVec ℕ) × List ℕ =>
      TableMono (fun a b => (a, b) ∈ z.1.1.1.2) z.1.1.2 z.2 := by
    have hle : PrimrecPred fun y : List (ℕ × ℕ) × ℕ × ℕ => (y.2.1, y.2.2) ∈ y.1 :=
      PrimrecRel.list_mem.comp snd fst
    have hmono := primrecPred_tableMono (r := fun (l : List (ℕ × ℕ)) a b => (a, b) ∈ l) hle
    exact (hmono.comp (((snd.comp (fst.comp (fst.comp fst))).pair
      (snd.comp (fst.comp fst))).pair snd)).computablePred
  have hL : Computable fun x : (PosetCode × ℕ) × RatVec ℕ =>
      (List.range x.1.1.1).listsOver (2 ^ x.1.2) :=
    (list_listsOver.comp (list_range.comp (fst.comp (fst.comp fst)))
      (Primrec.nat_pow.comp (const 2) (snd.comp fst))).to_comp
  have hV : ComputablePred fun x : (PosetCode × ℕ) × RatVec ℕ => x.1.1.IsPartialOrder :=
    (primrecPred_isPartialOrder.comp (fst.comp fst)).computablePred
  refine (ComputablePred.and hV
    (ComputablePred.exists_mem_list hL (p := fun x t =>
      TableMono (fun a b => (a, b) ∈ x.1.1.2) x.1.2 t ∧
        (membershipSystem x.1.1.1 x.2 x.1.2 t).RealFeasible)
      (ComputablePred.and hD hF))).of_eq
    fun x => ?_
  constructor
  · rintro ⟨hx, hq⟩
    exact ⟨hx, (mem_finiteImageLawsDim_iff_exists_realFeasible x.1.1 hx x.2 x.1.2).2 hq⟩
  · rintro ⟨hx, hq⟩
    exact ⟨hx, (mem_finiteImageLawsDim_iff_exists_realFeasible x.1.1 hx x.2 x.1.2).1 hq⟩

/-- **Membership in `F_m(P)` is decidable for a fixed poset**, from the uniform version. -/
theorem finiteMembershipDimDecidable_of_finiteMembershipDimDecidableUniform
    (h : FiniteMembershipDimDecidableUniform) : FiniteMembershipDimDecidable := by
  intro P _ _ _ _ _
  refine ComputablePred.computable_of_manyOneReducible
    ⟨fun x : ℕ × RatVec P => ((posetCodeOf P, x.1), RatVec.toNat x.2),
      ((Computable.const _).pair Computable.fst).pair
        (primrec_ratVec_toNat.to_comp.comp Computable.snd), fun x => ?_⟩ h
  dsimp only
  rw [← onPoset_toNat_comp_posetCodeIso, comp_orderIso_mem_finiteImageLawsDim_iff]
  exact ⟨fun hq => ⟨isPartialOrder_posetCodeOf P, hq⟩, fun ⟨_, hq⟩ => hq⟩

end PosetLaws.Undecidability
