/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import Percolation.Undecidability.Pair.SiteMain.Layout.Stars

/-!
# Mandatory and optional arms in signed cut readings

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Core 36-terminal subset `V` and endpoint maps -/

/-- The 36 core mark/socket terminals `{0, …, 35}` inside `Fin n`. -/
def coreV (n : ℕ) : Finset (Fin n) :=
  univ.filter fun v : Fin n => v.val < 36

/-- The original vertex set of the two stars consists of the 36 marks and sockets. -/
theorem siteMainStarData_V_eq (n : ℕ) (hn : siteMainOverhead ≤ n) (r : ℝ) :
    (siteMainStarData n hn r).V = coreV n := rfl

/-- Core mark `B_x` as an element of `coreV n`. -/
def coreBInV {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) : coreV n :=
  ⟨⟨coreB x, (coreB_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩, by
    simp only [coreV, mem_filter, mem_univ, true_and]; have := coreB_lt x; omega⟩

/-- Core socket `A_x` as an element of `coreV n`. -/
def coreAInV {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) : coreV n :=
  ⟨⟨coreA x, (coreA_lt x).trans (by unfold siteMainOverhead at hn; omega)⟩, by
    simp only [coreV, mem_filter, mem_univ, true_and]; exact coreA_lt x⟩

/-- Arm endpoint `(x, k)` as an element of `coreV n`. -/
def armEndptInV {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) (k : ArmKind) : coreV n :=
  ⟨⟨armEndptIdx x k, (armEndptIdx_lt_36 x k).trans (by unfold siteMainOverhead at hn; omega)⟩, by
    simp only [coreV, mem_filter, mem_univ, true_and]; exact armEndptIdx_lt_36 x k⟩

/-- Core endpoint of an arm of kind `markRed`. -/
@[simp] theorem armEndptInV_markRed {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) :
    armEndptInV hn x .markRed = coreBInV hn x := rfl

/-- Core endpoint of an arm of kind `markBlue`. -/
@[simp] theorem armEndptInV_markBlue {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) :
    armEndptInV hn x .markBlue = coreBInV hn x := rfl

/-- Core endpoint of an arm of kind `sockMandRed`. -/
@[simp] theorem armEndptInV_sockMandRed {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) :
    armEndptInV hn x .sockMandRed = coreAInV hn x := rfl

/-- Core endpoint of an arm of kind `sockOptRed`. -/
@[simp] theorem armEndptInV_sockOptRed {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) :
    armEndptInV hn x .sockOptRed = coreAInV hn x := rfl

/-- Core endpoint of an arm of kind `sockOptBlue`. -/
@[simp] theorem armEndptInV_sockOptBlue {n : ℕ} (hn : siteMainOverhead ≤ n) (x : Port18) :
    armEndptInV hn x .sockOptBlue = coreAInV hn x := rfl

/-! ### Active, mandatory, and optional `(Port18 × ArmKind)` pairs of a role -/

/-- `Fintype` instance on `ArmKind` (5 constructors). -/
instance instFintypeArmKind : Fintype ArmKind :=
  Fintype.ofEquiv (Fin 5)
    { toFun := finToArmKind
      invFun := armKindToFin
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

/-- Active `(port, armKind)` pairs enabled by `role`. -/
def activePairs (role : Port18 → PortRole) : Finset (Port18 × ArmKind) :=
  univ.filter fun p => armUsedByRole (role p.1) p.2 = true

/-- Mandatory active pairs of `role`. -/
def mandPairs (role : Port18 → PortRole) : Finset (Port18 × ArmKind) :=
  (activePairs role).filter fun p => p.2.isOptional = false

/-- Optional active pairs of `role`. -/
def optPairs (role : Port18 → PortRole) : Finset (Port18 × ArmKind) :=
  (activePairs role).filter fun p => p.2.isOptional = true

/-- An arm cannot be both mandatory and optional. -/
theorem disjoint_mandPairs_optPairs (role : Port18 → PortRole) :
    Disjoint (mandPairs role) (optPairs role) :=
  Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [mandPairs, optPairs, mem_filter] at h1 h2
    rw [h1.2] at h2; cases h2.2

/-- The mandatory and optional arms exhaust the active pairs. -/
theorem mandPairs_union_optPairs (role : Port18 → PortRole) :
    mandPairs role ∪ optPairs role = activePairs role := by
  ext p
  simp only [mem_union, mandPairs, optPairs, mem_filter]
  cases p.2.isOptional <;> simp

/-- The optional arm count agrees with the count in the query encoding. -/
theorem card_optPairs_eq (role : Port18 → PortRole) :
    (optPairs role).card = assignOptCount role := by
  unfold assignOptCount
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun a ha b hb hEq => ?_)
    (fun x hx => ?_)
  · simp only [optPairs, activePairs, mem_filter, mem_univ, true_and] at hp ⊢
    cases h : role p.1 <;> cases hk : p.2 <;>
      simp_all [armUsedByRole, ArmKind.isOptional]
  · simp only [optPairs, activePairs, mem_filter, mem_univ, true_and] at ha hb
    refine Prod.ext hEq ?_
    rw [hEq] at ha
    cases hr : role b.1 <;> cases ha2 : a.2 <;> cases hb2 : b.2 <;>
      simp_all [armUsedByRole, ArmKind.isOptional]
  · simp only [mem_filter, mem_univ, true_and] at hx
    rcases hx with hr | hb
    · refine ⟨(x, .sockOptBlue), ?_, rfl⟩
      simp only [optPairs, activePairs, mem_filter, mem_univ, true_and]
      rw [hr]; exact ⟨rfl, rfl⟩
    · refine ⟨(x, .sockOptRed), ?_, rfl⟩
      simp only [optPairs, activePairs, mem_filter, mem_univ, true_and]
      rw [hb]; exact ⟨rfl, rfl⟩

/-- There is at most one optional arm per port. -/
theorem card_optPairs_le (role : Port18 → PortRole) : (optPairs role).card ≤ 18 := by
  rw [card_optPairs_eq]; unfold assignOptCount
  exact (card_le_univ _).trans_eq card_port18

/-- The degree contribution is at most three per port. -/
theorem card_mandPairs_add_two_optPairs_le (role : Port18 → PortRole) :
    (mandPairs role).card + 2 * (optPairs role).card ≤ 54 := by
  have hm_biu : mandPairs role = (univ : Finset Port18).biUnion fun x =>
      (mandPairs role).filter fun p => p.1 = x := by
    ext p; simp
  have ho_biu : optPairs role = (univ : Finset Port18).biUnion fun x =>
      (optPairs role).filter fun p => p.1 = x := by
    ext p; simp
  have hdisj : ∀ (S : Finset (Port18 × ArmKind)),
      ((univ : Finset Port18) : Set Port18).PairwiseDisjoint fun x => S.filter fun p => p.1 = x :=
    fun S x _ y _ hxy => Finset.disjoint_left.2 fun p h1 h2 =>
      hxy ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  rw [hm_biu, ho_biu, card_biUnion (hdisj _), card_biUnion (hdisj _), mul_sum, ← sum_add_distrib]
  have hpt : ∀ x : Port18,
      ((mandPairs role).filter fun p => p.1 = x).card +
        2 * ((optPairs role).filter fun p => p.1 = x).card ≤ 3 := fun x => by
    have h1 : ((mandPairs role).filter fun p => p.1 = x).card =
        (univ.filter fun k : ArmKind =>
          armUsedByRole (role x) k = true ∧ k.isOptional = false).card := by
      refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun a ha b hb hEq => ?_)
        (fun k hk => ?_)
      · simp only [mandPairs, activePairs, mem_filter, mem_univ, true_and] at hp ⊢
        rw [hp.2] at hp; exact ⟨hp.1.1, hp.1.2⟩
      · simp only [mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) hEq
      · simp only [mem_filter, mem_univ, true_and] at hk
        refine ⟨(x, k), ?_, rfl⟩
        simp [mandPairs, activePairs, hk.1, hk.2]
    have h2 : ((optPairs role).filter fun p => p.1 = x).card =
        (univ.filter fun k : ArmKind =>
          armUsedByRole (role x) k = true ∧ k.isOptional = true).card := by
      refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun a ha b hb hEq => ?_)
        (fun k hk => ?_)
      · simp only [optPairs, activePairs, mem_filter, mem_univ, true_and] at hp ⊢
        rw [hp.2] at hp; exact ⟨hp.1.1, hp.1.2⟩
      · simp only [mem_filter] at ha hb; exact Prod.ext (ha.2.trans hb.2.symm) hEq
      · simp only [mem_filter, mem_univ, true_and] at hk
        refine ⟨(x, k), ?_, rfl⟩
        simp [optPairs, activePairs, hk.1, hk.2]
    rw [h1, h2]
    cases role x <;> decide
  calc ∑ x : Port18, (((mandPairs role).filter fun p => p.1 = x).card +
          2 * ((optPairs role).filter fun p => p.1 = x).card)
      ≤ ∑ _x : Port18, (3 : ℕ) := sum_le_sum fun x _ => hpt x
    _ = 54 := by simp

end Percolation.SiteMain
