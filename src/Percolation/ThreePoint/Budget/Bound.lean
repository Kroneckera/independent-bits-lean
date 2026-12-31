/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.DepthFirst
public import Percolation.ThreePoint.Budget.Step

/-!
# All charges are paid from the budget

Explore the cluster of the active vertices in a bond network depth first, without reading an edge at
the vertex `a`. The payoff `Network.payoff` is the sum of `ρ i * exp (L i / 2)` over the vertices
`i` of this cluster. Here `L i` is the charge of `i`, and `ρ i` is its contact rate: the edges
between `a` and `i` are all closed with probability `exp (-ρ i)`.

`Network.payoff_le_budget`: the mean of the payoff over the event `Network.apart a U R S` is at most
the budget `Network.budget p a U R S`. The proof is an induction over the first edge `e` that is
read. If `e` is open and its end `z` hangs only on `e`, then the vertices behind `z` get the charge
of `e`. They form the cluster of `z` in the situation in which `U` is protected, too, and by
`Network.charge_depthFirst_append` they have the same charges there. So the payoff satisfies the
recursion `Network.bernExp_payoff_peel`, and `Network.budget_step` is the matching inequality for
the budgets.
-/

@[expose] public section

open BernoulliCube Finset Real

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] (G : Network V E)
  {a : V} (ρ : EdgeRule E a) (p : E → ℝ)

/-- **The payoff**: the sum of `contactRate i * exp (L i / 2)` over the cluster of the list `ℓ` of
active vertices, where `L i` is the charge of `i` in the depth-first exploration from `ℓ` with the
protected vertices `R`. -/
noncomputable def payoff (ℓ : List V) (R : Finset V) (ω : E → Bool) : ℝ :=
  ∑ i ∈ G.cluster ω ℓ.toFinset,
    G.contactRate p a i * exp ((depthFirst ρ G ℓ).charge p R ω i / 2)

/-- Unfolding of `Network.payoff`. -/
theorem payoff_def (ℓ : List V) (R : Finset V) (ω : E → Bool) : G.payoff ρ p ℓ R ω =
    ∑ i ∈ G.cluster ω ℓ.toFinset,
      G.contactRate p a i * exp ((depthFirst ρ G ℓ).charge p R ω i / 2) :=
  rfl

/-- The payoff in `G.erase e` does not see the state of `e`. -/
theorem payoff_erase_update (ℓ : List V) (R : Finset V) (e : E) (ω : E → Bool) (b : Bool) :
    (G.erase e).payoff ρ p ℓ R (Function.update ω e b) = (G.erase e).payoff ρ p ℓ R ω := by
  simp only [payoff_def, erase_cluster_update, Exploration.charge_update]

variable {G ρ}

/-- **Nothing to read.** Then the active vertices are their own cluster, there are no charges, and
the payoff is the logarithm in the budget. -/
theorem payoff_eq_of_none (hG : G.IsBond) (hp₁ : ∀ e, p e < 1) {ℓ : List V}
    (h : ρ.first G ℓ = none) {R : Finset V} {S : Set (V × V)} {ω : E → Bool}
    (hω : ω ∈ G.apart a ℓ.toFinset R S) :
    G.payoff ρ p ℓ R ω = -log (G.missProb p a ℓ.toFinset (G.cluster ω R)) := by
  have hcl : G.cluster ω ℓ.toFinset = ℓ.toFinset :=
    (G.cluster_subset subset_rfl fun e he hd => absurd
      (G.members_subset_cluster he (fun hd' => hd (hd'.mono_right (G.subset_cluster ω _)))
        (EdgeRule.of_first_eq_none h e hd)) hω.1).antisymm (G.subset_cluster ω _)
  have ha : a ∉ ℓ.toFinset := fun h => hω.1 (G.subset_cluster ω _ h)
  rw [G.neg_log_missProb_eq_sum hG hp₁ ha hω.2.1 hω.2.2.1 (EdgeRule.of_first_eq_none h),
    payoff_def, hcl]
  refine sum_congr rfl fun i _ => ?_
  rw [G.charge_depthFirst_of_none ρ p R h, zero_div, exp_zero, mul_one]

/-- **The payoff after an open first edge** `e`. The vertices that are cut off from the active ones
when `e` is closed get the additional factor `exp ((1 - p e) * α / 2)`. They form the cluster of the
new end of `e`, and their charges are those of the exploration from this end. -/
theorem payoff_of_open (hG : G.IsBond) {ℓ : List V} {e : E} (h : ρ.first G ℓ = some e)
    {R : Finset V} {S : Set (V × V)} (hS : ∀ q ∈ S, q.1 ∈ R) {ω : E → Bool} (hω : ω e = true) :
    (G.apart a ℓ.toFinset R S).indicator (G.payoff ρ p ℓ R) ω =
      ((G.erase e).apart a (ℓ.toFinset ∪ G.members e) R S).indicator
          ((G.erase e).payoff ρ p (G.pushMembers e ℓ) R) ω +
        (exp ((1 - p e) * G.edgeRisk p a (ℓ.toFinset ∪ R) e / 2) - 1) *
          ((G.erase e).apart a (G.members e \ ℓ.toFinset) (R ∪ ℓ.toFinset)
            (protectPairs ℓ.toFinset R S)).indicator
            ((G.erase e).payoff ρ p (G.members e \ ℓ.toFinset).toList (R ∪ ℓ.toFinset)) ω := by
  classical
  obtain ⟨he, hea⟩ := EdgeRule.of_first_eq_some h
  obtain ⟨N, hNdef⟩ : ∃ N, N = G.members e \ ℓ.toFinset := ⟨_, rfl⟩
  have hUN : ℓ.toFinset ∪ G.members e = ℓ.toFinset ∪ N := by
    rw [hNdef, union_sdiff_self_eq_union]
  have hN : #N ≤ 1 := hNdef ▸ hG.card_members_sdiff_le_one he
  have hlist : G.pushMembers e ℓ = N.toList ++ ℓ := by rw [hNdef, pushMembers]
  have hmem := mem_apart_iff_of_open (a := a) (R := R) hS hω he
  have hstar := mem_apart_protect_iff (G := G.erase e) (a := a) (U := ℓ.toFinset) (R := R) (N := N)
    (S := S) (ω := ω)
  rw [← hNdef]
  rw [hUN] at hmem ⊢
  by_cases hA : ω ∈ (G.erase e).apart a (ℓ.toFinset ∪ N) R S
  swap
  · rw [Set.indicator_of_notMem (hmem.not.2 hA), Set.indicator_of_notMem hA,
      Set.indicator_of_notMem fun h' => hA (hstar.1 h').1, mul_zero, add_zero]
  rw [Set.indicator_of_mem (hmem.2 hA), Set.indicator_of_mem hA]
  -- the payoff of `G`, split into the old payoff and the additional factor
  have hsum : G.payoff ρ p ℓ R ω = (G.erase e).payoff ρ p (G.pushMembers e ℓ) R ω +
      (exp ((1 - p e) * G.edgeRisk p a (ℓ.toFinset ∪ R) e / 2) - 1) *
        ∑ i ∈ (G.erase e).cluster ω (ℓ.toFinset ∪ N) with i ∉ (G.erase e).cluster ω ℓ.toFinset,
          G.contactRate p a i *
            exp ((depthFirst ρ (G.erase e) (G.pushMembers e ℓ)).charge p R ω i / 2) := by
    have hcl : (G.erase e).cluster ω (G.pushMembers e ℓ).toFinset =
        (G.erase e).cluster ω (ℓ.toFinset ∪ N) := by rw [toFinset_pushMembers, hUN]
    rw [payoff_def, payoff_def, hcl, G.cluster_eq_erase_union hω he, hUN, mul_sum, sum_filter,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [G.charge_depthFirst_of_some ρ p R h, ite_eq_left hω, contactRate_erase G p hea, hUN]
    by_cases hi' : i ∈ (G.erase e).cluster ω ℓ.toFinset
    · simp only [hi, hi', not_true_eq_false, and_false, ite_false, add_zero]
    · simp only [hi, hi', not_false_eq_true, and_true, ite_true]
      rw [add_div, exp_add]
      ring
  rw [hsum]
  refine congrArg (HAdd.hAdd _) (congrArg (HMul.hMul _) ?_)
  by_cases hd : Disjoint N ((G.erase e).cluster ω ℓ.toFinset)
  · -- the vertices that are cut off form the cluster of `N`
    have hA' := hstar.2 ⟨hA, hd⟩
    have hd' : Disjoint ((G.erase e).cluster ω N) ((G.erase e).cluster ω ℓ.toFinset) :=
      (G.erase e).disjoint_cluster_iff.2 hd
    have hset : ((G.erase e).cluster ω (ℓ.toFinset ∪ N)).filter
        (· ∉ (G.erase e).cluster ω ℓ.toFinset) = (G.erase e).cluster ω N := by
      ext i
      have h' : i ∈ (G.erase e).cluster ω N → i ∉ (G.erase e).cluster ω ℓ.toFinset := fun h =>
        disjoint_left.1 hd' h
      rw [mem_filter, mem_cluster_union]
      tauto
    rw [Set.indicator_of_mem hA', hset, payoff_def]
    refine sum_congr (by rw [toList_toFinset]) fun i hi => ?_
    rw [toList_toFinset] at hi
    rw [contactRate_erase G p hea, hlist, (G.erase e).charge_depthFirst_append ρ p R N.toList ℓ
      (by rw [toList_toFinset]; exact hA'.1)
      (by rw [toList_toFinset]; exact hd'.mono_right ((G.erase e).subset_cluster ω _))
      (by rwa [toList_toFinset])]
  · -- `N` is joined to `ℓ` without `e`, and no vertex is cut off
    rw [Set.indicator_of_notMem fun h' => hd (hstar.1 h').2]
    refine sum_eq_zero fun i hi => absurd ?_ (mem_filter.1 hi).2
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
    have hNz : N ⊆ (G.erase e).cluster ω ℓ.toFinset := fun y hy =>
      card_le_one.1 hN y hy z hz ▸ hz'
    exact (G.erase e).cluster_subset_cluster (union_subset ((G.erase e).subset_cluster ω _) hNz)
      (mem_filter.1 hi).1

/-- **The recursion for the mean payoff** along the first edge that is read. -/
theorem bernExp_payoff_peel (hG : G.IsBond) {ℓ : List V} {e : E} (h : ρ.first G ℓ = some e)
    {R : Finset V} {S : Set (V × V)} (hS : ∀ q ∈ S, q.1 ∈ R) :
    bernExp p ((G.apart a ℓ.toFinset R S).indicator (G.payoff ρ p ℓ R)) =
      (1 - p e) * bernExp p (((G.erase e).apart a ℓ.toFinset R S).indicator
          ((G.erase e).payoff ρ p ℓ R)) +
        p e * bernExp p (((G.erase e).apart a (ℓ.toFinset ∪ G.members e) R S).indicator
          ((G.erase e).payoff ρ p (G.pushMembers e ℓ) R)) +
        p e * (exp ((1 - p e) * G.edgeRisk p a (ℓ.toFinset ∪ R) e / 2) - 1) *
          bernExp p (((G.erase e).apart a (G.members e \ ℓ.toFinset) (R ∪ ℓ.toFinset)
            (protectPairs ℓ.toFinset R S)).indicator
            ((G.erase e).payoff ρ p (G.members e \ ℓ.toFinset).toList (R ∪ ℓ.toFinset))) := by
  classical
  have hupd : ∀ (ℓ' : List V) (U' R' : Finset V) (S' : Set (V × V)) (ω : E → Bool) (b : Bool),
      ((G.erase e).apart a U' R' S').indicator ((G.erase e).payoff ρ p ℓ' R')
        (Function.update ω e b) =
      ((G.erase e).apart a U' R' S').indicator ((G.erase e).payoff ρ p ℓ' R') ω :=
    fun ℓ' U' R' S' ω b => by
      simp only [Set.indicator_apply, update_mem_apart_erase, payoff_erase_update]
  have h₀ : ∀ ω : E → Bool, (G.apart a ℓ.toFinset R S).indicator (G.payoff ρ p ℓ R)
      (Function.update ω e false) = ((G.erase e).apart a ℓ.toFinset R S).indicator
        ((G.erase e).payoff ρ p ℓ R) ω := fun ω => by
    have hc := Function.update_self e false ω
    have hmem : Function.update ω e false ∈ G.apart a ℓ.toFinset R S ↔
        ω ∈ (G.erase e).apart a ℓ.toFinset R S :=
      (mem_apart_iff_of_closed hc).trans (update_mem_apart_erase ω false)
    have hpay : G.payoff ρ p ℓ R (Function.update ω e false) =
        (G.erase e).payoff ρ p ℓ R ω := by
      rw [← G.payoff_erase_update ρ p ℓ R e ω false, payoff_def, payoff_def,
        ← G.cluster_eq_erase_of_closed hc]
      refine sum_congr rfl fun i _ => ?_
      rw [G.charge_depthFirst_of_some ρ p R h, hc,
        contactRate_erase G p (EdgeRule.of_first_eq_some h).2]
      simp
    simp only [Set.indicator_apply, hmem, hpay]
  have h₁ := fun ω : E → Bool => payoff_of_open (p := p) hG h hS (Function.update_self e true ω)
  simp only [hupd] at h₁
  rw [bernExp_split p _ e, bernExp_congr p h₀, bernExp_congr p h₁, bernExp_add, bernExp_const_mul]
  ring

/-- **The budget pays for all charges.** Let no edge of a bond network be surely open. Explore the
cluster of the list `ℓ` of active vertices depth first, with the protected vertices `R`. The mean of
`∑ i, contactRate i * exp (L i / 2)` over the event that `a`, `ℓ` and `R` are apart is at most the
mean of `log (1 / u)` over the same event. The sum is over the cluster of `ℓ`, `L i` is the charge
of `i`, and `u` is the probability that `a` misses `ℓ` in the network without the cluster of `R`.
See `Network.mem_apart_iff_pairwise` for the most important event of this kind. -/
theorem payoff_le_budget (hG : G.IsBond) (hp : IsBias p) (hp₁ : ∀ e, p e < 1) (ℓ : List V)
    (R : Finset V) (S : Set (V × V)) (hS : ∀ q ∈ S, q.1 ∈ R) :
    bernExp p ((G.apart a ℓ.toFinset R S).indicator (G.payoff ρ p ℓ R)) ≤
      G.budget p a ℓ.toFinset R S := by
  induction hn : G.numNonempty using Nat.strong_induction_on generalizing G ℓ R S with
  | _ n ih =>
  subst hn
  -- the event is decreasing, so it is empty if it fails when all edges are closed
  by_cases h₀ : (fun _ => false) ∈ G.apart a ℓ.toFinset R S
  swap
  · have hempty : G.apart a ℓ.toFinset R S = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => h₀ <| by
      have hle : (fun _ => false) ≤ ω := fun _ => Bool.false_le _
      exact ⟨fun h => hω.1 (G.cluster_mono hle _ h), fun h => hω.2.1 (G.cluster_mono hle _ h),
        hω.2.2.1.mono_right (G.cluster_mono hle _), fun q hq h => hω.2.2.2 q hq (G.conn_mono hle h)⟩
    rw [budget_def, hempty, Set.indicator_empty, Set.indicator_empty]
  cases h : ρ.first G ℓ with
  | none =>
    refine (bernExp_congr p fun ω => ?_).le
    by_cases hω : ω ∈ G.apart a ℓ.toFinset R S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, payoff_eq_of_none p hG hp₁ h hω]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
  | some e =>
    obtain ⟨he, -⟩ := EdgeRule.of_first_eq_some h
    have hlt : (G.erase e).numNonempty < G.numNonempty := G.numNonempty_erase_lt
      ((not_disjoint_iff_nonempty_inter.1 he).mono inter_subset_left)
    have i₀ := ih _ hlt (hG.erase e) ℓ R S hS rfl
    have i₁ := ih _ hlt (hG.erase e) (G.pushMembers e ℓ) R S hS rfl
    have i₂ := ih _ hlt (hG.erase e) (G.members e \ ℓ.toFinset).toList (R ∪ ℓ.toFinset)
      (protectPairs ℓ.toFinset R S)
      (fun q hq => mem_union_left _ (hq.elim (hS q) fun h => h.1)) rfl
    rw [toFinset_pushMembers] at i₁
    rw [toList_toFinset] at i₂
    refine le_trans ?_ (budget_step hG hp hp₁ hS h₀ he)
    rw [bernExp_payoff_peel p hG h hS]
    have hr := (hp e).1
    have h1 : 0 ≤ exp ((1 - p e) * G.edgeRisk p a (ℓ.toFinset ∪ R) e / 2) - 1 := by
      have h2 := G.edgeRisk_nonneg hp a (ℓ.toFinset ∪ R) e
      have h3 := sub_nonneg.2 (hp e).2
      exact sub_nonneg.2 (one_le_exp (by positivity))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left i₀ (sub_nonneg.2 (hp e).2))
      (mul_le_mul_of_nonneg_left i₁ hr)) (mul_le_mul_of_nonneg_left i₂ (mul_nonneg hr h1))

end Percolation.Network
