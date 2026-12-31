/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Jensen
public import Percolation.ThreePoint.Budget.Exploration
public import Percolation.ThreePoint.Budget.Protected
public import Percolation.Tools.Analysis.NegMulLogOneSub

/-!
# The budget and one reading

The budget `Network.budget p a U R S` is the mean of `log (1 / u)` over the event
`Network.apart a U R S`, where `u` is the probability that `a` misses the active set `U` in the
network without the cluster of the protected set `R`.

Let the edge `e` meet `U`, let `r` be its probability, `N` the set of its ends outside `U`, and `α`
its risk for `U ∪ R`. The main result `Network.budget_step` compares the budget with three budgets
in the network without `e`:

* `W₀`, the budget for the same sets, and `W₁`, the budget for the active set `U ∪ N`;
* `W⋆`, the budget for the active set `N`, in which `U` is protected, too, and must not be joined to
  `R`.

It says that `(1 - r) W₀ + r W₁ + r (exp ((1 - r) α / 2) - 1) W⋆` is at most the budget. The proof
explores the cluster of `R` in the first budgets and the cluster of `R ∪ U` in the last one. Then
it uses Jensen's inequality for the function `x ↦ negMulLog (1 - x)`, and the positive correlation
`Network.apart_mul_le`.
-/

@[expose] public section

open BernoulliCube Finset Real

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] (G : Network V E)

/-! ### The separation event along one hyperedge -/

variable {G} in
omit [DecidableEq V] in
/-- The event `Network.apart` in `G.erase e` does not see the state of `e`. -/
theorem update_mem_apart_erase {a : V} {U R : Finset V} {S : Set (V × V)} {e : E} (ω : E → Bool)
    (b : Bool) : Function.update ω e b ∈ (G.erase e).apart a U R S ↔
      ω ∈ (G.erase e).apart a U R S := by
  simp only [mem_apart, erase_cluster_update]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun q _ => not_congr ?_
  rw [← mem_cluster_singleton, ← mem_cluster_singleton, erase_cluster_update]

variable {G} in
omit [DecidableEq V] in
/-- A closed hyperedge may be erased. -/
theorem mem_apart_iff_of_closed {a : V} {U R : Finset V} {S : Set (V × V)} {e : E} {ω : E → Bool}
    (h : ω e = false) : ω ∈ G.apart a U R S ↔ ω ∈ (G.erase e).apart a U R S := by
  simp only [mem_apart, G.cluster_eq_erase_of_closed h]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun q _ => not_congr ?_
  rw [← mem_cluster_singleton, ← mem_cluster_singleton, G.cluster_eq_erase_of_closed h]

variable {G} in
/-- If the active set and an open hyperedge at it are not joined to `R`, the hyperedge does not
change the cluster of `R`. -/
theorem disjoint_cluster_iff_of_open {U R : Finset V} {e : E} {ω : E → Bool} (h : ω e = true)
    (he : ¬Disjoint (G.members e) U) : Disjoint U (G.cluster ω R) ↔
      Disjoint (U ∪ G.members e) ((G.erase e).cluster ω R) := by
  rw [← G.disjoint_cluster_comm, G.cluster_eq_erase_union h he, (G.erase e).disjoint_cluster_comm]

variable {G} in
/-- An open hyperedge at a set `U` that is not joined to `R` may be erased, for the events that
concern `R`. -/
theorem mem_apart_empty_inter_iff_of_open {a : V} {U R : Finset V} {S : Set (V × V)}
    (hS : ∀ q ∈ S, q.1 ∈ R) {e : E} {ω : E → Bool} (h : ω e = true)
    (he : ¬Disjoint (G.members e) U) :
    ω ∈ G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)} ↔
      ω ∈ (G.erase e).apart a ∅ R S ∩
        {ω | Disjoint (U ∪ G.members e) ((G.erase e).cluster ω R)} := by
  change ω ∈ G.apart a ∅ R S ∧ Disjoint U (G.cluster ω R) ↔ ω ∈ (G.erase e).apart a ∅ R S ∧ _
  rw [disjoint_cluster_iff_of_open h he]
  refine and_congr_left fun hd => ?_
  have hd' := (G.erase e).disjoint_cluster_comm.2 hd
  rw [mem_apart, mem_apart, cluster_empty, cluster_empty, G.cluster_eq_erase_of_disjoint hd']
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (by simp) ?_
  refine forall₂_congr fun q hq => not_congr ?_
  rw [← mem_cluster_singleton, ← mem_cluster_singleton, G.cluster_eq_erase_of_disjoint
    (hd'.mono_left (singleton_subset_iff.2 (hS q hq)))]

variable {G} in
/-- An open hyperedge at the active set may be erased when its members become active. -/
theorem mem_apart_iff_of_open {a : V} {U R : Finset V} {S : Set (V × V)}
    (hS : ∀ q ∈ S, q.1 ∈ R) {e : E} {ω : E → Bool} (h : ω e = true)
    (he : ¬Disjoint (G.members e) U) :
    ω ∈ G.apart a U R S ↔ ω ∈ (G.erase e).apart a (U ∪ G.members e) R S := by
  have key : ∀ (H : Network V E) (W : Finset V), ω ∈ H.apart a W R S ↔
      a ∉ H.cluster ω W ∧ ω ∈ H.apart a ∅ R S ∩ {ω | Disjoint W (H.cluster ω R)} := fun H W => by
    rw [Set.mem_inter_iff, mem_apart, mem_apart, cluster_empty, Set.mem_ofPred_eq]
    simp only [notMem_empty, not_false_eq_true, disjoint_empty_left, true_and]
    tauto
  rw [key, key, G.cluster_eq_erase_union h he, mem_apart_empty_inter_iff_of_open hS h he]

/-- The pairs that are kept apart when the active set `U` becomes protected, too. -/
def protectPairs (U R : Finset V) (S : Set (V × V)) : Set (V × V) :=
  S ∪ {q | q.1 ∈ R ∧ q.2 ∈ U}

variable {G} in
omit [DecidableEq E] in
/-- Without active vertices and with `U` protected, the event is the old one. -/
theorem mem_apart_empty_iff {a : V} {U R : Finset V} {S : Set (V × V)} {ω : E → Bool} :
    ω ∈ G.apart a ∅ (R ∪ U) (protectPairs U R S) ↔ ω ∈ G.apart a U R S := by
  have h : (∀ q ∈ {q : V × V | q.1 ∈ R ∧ q.2 ∈ U}, ¬G.conn ω q.1 q.2) ↔
      Disjoint U (G.cluster ω R) := by
    rw [disjoint_left]
    simp only [mem_cluster, not_exists, not_and, Set.mem_ofPred_eq, Prod.forall]
    exact ⟨fun h x hx y hy hyx => h y x ⟨hy, hx⟩ hyx, fun h y x hyx hc => h hyx.2 y hyx.1 hc⟩
  rw [mem_apart, mem_apart, cluster_empty, mem_cluster_union, not_or]
  simp only [protectPairs, Set.mem_union, or_imp, forall_and, h, notMem_empty, not_false_eq_true,
    disjoint_empty_left, true_and]
  tauto

variable {G} in
omit [DecidableEq E] in
/-- **The third situation.** The event that `U ∪ N`, `R` and `a`
are apart and `U` is not joined to `N` is the event for the active set `N` in which `U` is
protected. -/
theorem mem_apart_protect_iff {a : V} {U R N : Finset V} {S : Set (V × V)} {ω : E → Bool} :
    ω ∈ G.apart a N (R ∪ U) (protectPairs U R S) ↔
      ω ∈ G.apart a (U ∪ N) R S ∧ Disjoint N (G.cluster ω U) := by
  have h := mem_apart_empty_iff (G := G) (a := a) (U := U) (R := R) (S := S) (ω := ω)
  rw [mem_apart, cluster_empty] at h
  simp only [notMem_empty, not_false_eq_true, disjoint_empty_left, true_and] at h
  have h' : ω ∈ G.apart a N (R ∪ U) (protectPairs U R S) ↔ a ∉ G.cluster ω N ∧
      Disjoint N (G.cluster ω (R ∪ U)) ∧ ω ∈ G.apart a U R S := by
    rw [← h, mem_apart]
    tauto
  rw [h', mem_apart, mem_apart, disjoint_cluster_union, disjoint_union_left, mem_cluster_union,
    not_or]
  exact ⟨fun ⟨h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩ => ⟨⟨⟨h4, h1⟩, h5, ⟨h6, h2⟩, h7⟩, h3⟩,
    fun ⟨⟨⟨h4, h1⟩, h5, ⟨h6, h2⟩, h7⟩, h3⟩ => ⟨h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩⟩

variable [Fintype E]

/-! ### The budget -/

/-- **The budget**: the mean of `log (1 / u)` over the event that `a`, the active set `U` and the
protected set `R` are apart, where `u` is the probability that `a` misses `U` in the network without
the cluster of `R`. -/
noncomputable def budget (p : E → ℝ) (a : V) (U R : Finset V) (S : Set (V × V)) : ℝ :=
  bernExp p ((G.apart a U R S).indicator fun ω => -log (G.missProb p a U (G.cluster ω R)))

/-- Unfolding of `Network.budget`. -/
theorem budget_def (p : E → ℝ) (a : V) (U R : Finset V) (S : Set (V × V)) :
    G.budget p a U R S =
      bernExp p ((G.apart a U R S).indicator fun ω => -log (G.missProb p a U (G.cluster ω R))) :=
  rfl

/-- The budget, after the cluster of `R` has been explored. -/
theorem budget_eq (p : E → ℝ) (a : V) (U R : Finset V) {S : Set (V × V)}
    (hS : ∀ q ∈ S, q.1 ∈ R) : G.budget p a U R S =
      bernExp p ((G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator fun ω =>
        negMulLog (G.missProb p a U (G.cluster ω R))) := by
  rw [budget_def, G.bernExp_apart_eq p a U R hS fun T => -log (G.missProb p a U T)]
  refine bernExp_congr p fun ω => congrFun (congrArg _ (funext fun ω => ?_)) ω
  rw [negMulLog]
  ring

/-! ### The three situations -/

section Step

variable {G} {p : E → ℝ} {a : V} {U R N : Finset V} {S : Set (V × V)}

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- If `N` has at most one vertex and is joined to `a`, but `X` is not, then `N` is not joined to
`X`. -/
private theorem disjoint_cluster_of_mem (hN : #N ≤ 1) {X : Finset V} {ω : E → Bool}
    (haN : a ∈ G.cluster ω N) (haX : a ∉ G.cluster ω X) : Disjoint N (G.cluster ω X) := by
  rw [disjoint_left]
  intro x hx hxX
  obtain rfl : N = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => card_le_one.1 hN y hy x hx⟩
  exact haX (G.cluster_subset_cluster (singleton_subset_iff.2 hxX) haN)

/-- The event that `U`, `R` and `a` are apart, once the cluster of `R` has been explored. -/
private theorem bernProb_apart_eq (hS : ∀ q ∈ S, q.1 ∈ R) (P : Finset V → Prop) [DecidablePred P] :
    bernProb p (G.apart a U R S ∩ {ω | P (G.cluster ω R)}) =
      bernExp p ((G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator fun ω =>
        (if P (G.cluster ω R) then 1 else 0) * G.missProb p a U (G.cluster ω R)) := by
  classical
  rw [← G.bernExp_apart_eq p a U R hS fun T => if P T then 1 else 0, bernProb_def]
  refine bernExp_congr p fun ω => ?_
  by_cases h1 : ω ∈ G.apart a U R S <;> by_cases h2 : P (G.cluster ω R) <;> simp [h1, h2]

omit [DecidableEq E] in
/-- The event that `U`, `R` and `a` are apart and `N` is not joined to `R`, by the connection of
`N` with `a`. -/
private theorem bernProb_apart_split [DecidableEq E] (hN : #N ≤ 1) :
    bernProb p (G.apart a U R S ∩ {ω | Disjoint N (G.cluster ω R)}) =
      bernProb p (G.apart a (U ∪ N) R S) +
        bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) := by
  have hd : Disjoint (G.apart a (U ∪ N) R S) (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) :=
    Set.disjoint_left.2 fun ω h1 h2 => h1.1 (G.mem_cluster_union.2 (Or.inr h2.2))
  rw [← bernProb_union_disjoint p hd]
  congr 1
  ext ω
  have h := disjoint_cluster_of_mem (G := G) (a := a) (X := R) (ω := ω) hN
  simp only [Set.mem_inter_iff, Set.mem_union, mem_apart, Set.mem_ofPred_eq, mem_cluster_union,
    disjoint_union_left]
  tauto

/-- **The mean risk after the exploration of the cluster of `R`.** -/
private theorem bernExp_weight_mul_eq (hp : IsBias p) (hp₁ : ∀ e, p e < 1)
    (hS : ∀ q ∈ S, q.1 ∈ R) (hN : #N ≤ 1) (haU : a ∉ U) [∀ T, Decidable (Disjoint N T)] :
    (bernExp p fun ω => (G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator
      (fun ω => G.missProb p a U (G.cluster ω R)) ω *
        if Disjoint N (G.cluster ω R) then 1 - G.missProb p a (U ∪ N) (G.cluster ω R) /
          G.missProb p a U (G.cluster ω R) else 0) =
      bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) := by
  classical
  have h1 := bernProb_apart_eq (G := G) (p := p) (a := a) (U := U) hS fun T => Disjoint N T
  have h2 := bernProb_apart_eq (G := G) (p := p) (a := a) (U := U ∪ N) hS fun _ => True
  simp only [Set.ofPred_true, Set.inter_univ, ite_true, one_mul] at h2
  rw [← sub_eq_iff_eq_add'.2 (bernProb_apart_split (G := G) (p := p) (a := a) (U := U) (R := R)
    (S := S) hN), h1, h2, ← bernExp_sub]
  refine bernExp_congr p fun ω => ?_
  have hu := (G.missProb_pos hp hp₁ haU (G.cluster ω R)).ne'
  by_cases hB : ω ∈ G.apart a ∅ R S <;> by_cases hU : Disjoint U (G.cluster ω R) <;>
    by_cases hD : Disjoint N (G.cluster ω R) <;> simp [hB, hU, hD]
  field_simp

/-- **The budget along one reading**, after the cluster of `R` in the network without `e` has been
explored. If this cluster meets `N`, then `e` has to be closed. -/
private theorem budget_peel [∀ T, Decidable (Disjoint N T)] (hS : ∀ q ∈ S, q.1 ∈ R) {e : E}
    (he : ¬Disjoint (G.members e) U) (hUN : U ∪ G.members e = U ∪ N) :
    G.budget p a U R S = bernExp p (((G.erase e).apart a ∅ R S ∩
      {ω | Disjoint U ((G.erase e).cluster ω R)}).indicator fun ω =>
        (1 - p e) * negMulLog (G.missProb p a U ((G.erase e).cluster ω R)) +
          p e * if Disjoint N ((G.erase e).cluster ω R) then
            negMulLog (G.missProb p a U ((G.erase e).cluster ω R)) else 0) := by
  classical
  have h₀ : ∀ ω : E → Bool, (G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator
      (fun ω => negMulLog (G.missProb p a U (G.cluster ω R))) (Function.update ω e false) =
      ((G.erase e).apart a ∅ R S ∩ {ω | Disjoint U ((G.erase e).cluster ω R)}).indicator
        (fun ω => negMulLog (G.missProb p a U ((G.erase e).cluster ω R))) ω := fun ω => by
    have hc := Function.update_self e false ω
    have hmem : Function.update ω e false ∈ G.apart a ∅ R S ↔ ω ∈ (G.erase e).apart a ∅ R S :=
      (mem_apart_iff_of_closed hc).trans (update_mem_apart_erase ω false)
    have hcl : G.cluster (Function.update ω e false) R = (G.erase e).cluster ω R := by
      rw [G.cluster_eq_erase_of_closed hc, G.erase_cluster_update]
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_ofPred_eq, hmem, hcl]
  have h₁ : ∀ ω : E → Bool, (G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator
      (fun ω => negMulLog (G.missProb p a U (G.cluster ω R))) (Function.update ω e true) =
      ((G.erase e).apart a ∅ R S ∩ {ω | Disjoint U ((G.erase e).cluster ω R)}).indicator
        (fun ω => if Disjoint N ((G.erase e).cluster ω R) then
          negMulLog (G.missProb p a U ((G.erase e).cluster ω R)) else 0) ω := fun ω => by
    have ho := Function.update_self e true ω
    have hiff := mem_apart_empty_inter_iff_of_open (a := a) hS ho he
    rw [hUN] at hiff
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, update_mem_apart_erase,
      G.erase_cluster_update, disjoint_union_left] at hiff
    by_cases h : ω ∈ (G.erase e).apart a ∅ R S ∧ Disjoint U ((G.erase e).cluster ω R) ∧
        Disjoint N ((G.erase e).cluster ω R)
    · have hcl : G.cluster (Function.update ω e true) R = (G.erase e).cluster ω R := by
        have hd : Disjoint R
            ((G.erase e).cluster (Function.update ω e true) (U ∪ G.members e)) := by
          rw [(G.erase e).disjoint_cluster_comm, G.erase_cluster_update, hUN, disjoint_union_left]
          exact h.2
        rw [G.cluster_eq_erase_of_disjoint hd, G.erase_cluster_update]
      rw [Set.indicator_of_mem (hiff.2 h), Set.indicator_of_mem (show ω ∈ _ ∩ _ from ⟨h.1, h.2.1⟩),
        ite_eq_left h.2.2, hcl]
    · rw [Set.indicator_of_notMem fun h' => h (hiff.1 h')]
      by_cases h' : ω ∈ (G.erase e).apart a ∅ R S ∧ Disjoint U ((G.erase e).cluster ω R)
      · rw [Set.indicator_of_mem (show ω ∈ _ ∩ _ from h'),
          ite_eq_right fun h'' => h ⟨h'.1, h'.2, h''⟩]
      · rw [Set.indicator_of_notMem fun h'' => h' h'']
  rw [G.budget_eq p a U R hS, bernExp_split p _ e, bernExp_congr p h₀, bernExp_congr p h₁, add_comm,
    ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add]
  refine bernExp_congr p fun ω => ?_
  by_cases h : ω ∈ (G.erase e).apart a ∅ R S ∩ {ω | Disjoint U ((G.erase e).cluster ω R)}
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, mul_zero, add_zero]

/-- **The budget of the third situation** is at most `M * ψ(ᾱ)`, where `M` is the probability that
`U`, `R` and `a` are apart, `ᾱ` is the conditional probability of `a ∼ N`, and
`ψ(x) = negMulLog (1 - x)`. -/
private theorem budget_protect_le (hp : IsBias p) (hS : ∀ q ∈ S, q.1 ∈ R) (hN : #N ≤ 1)
    (hM : 0 < bernProb p (G.apart a U R S)) :
    G.budget p a N (R ∪ U) (protectPairs U R S) ≤ bernProb p (G.apart a U R S) *
      negMulLog (1 - bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) /
        bernProb p (G.apart a U R S)) := by
  classical
  have hS' : ∀ q ∈ protectPairs U R S, q.1 ∈ R ∪ U := fun q hq =>
    mem_union_left _ (hq.elim (hS q) fun h => h.1)
  have hset : G.apart a ∅ (R ∪ U) (protectPairs U R S) = G.apart a U R S :=
    Set.ext fun ω => mem_apart_empty_iff
  -- `x ω`: the probability that `N` is joined to `a` off the clusters of `R ∪ U`
  set x : (E → Bool) → ℝ := fun ω => if Disjoint N (G.cluster ω (R ∪ U)) then
    1 - G.missProb p a N (G.cluster ω (R ∪ U)) else 0 with hx
  have hx01 : ∀ ω, x ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
    simp only [hx]
    split_ifs
    · exact ⟨sub_nonneg.2 (G.missProb_le_one hp _), sub_le_self 1 (G.missProb_nonneg hp _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hw : (bernExp p fun ω => (G.apart a U R S).indicator 1 ω * x ω) =
      bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) := by
    have h1 := bernProb_apart_eq (G := G) (p := p) (a := a) (U := N) hS' fun _ => True
    simp only [Set.ofPred_true, Set.inter_univ, ite_true, one_mul, hset] at h1
    have h2 : bernProb p (G.apart a U R S ∩ {ω | Disjoint N (G.cluster ω (R ∪ U))}) =
        bernProb p (G.apart a N (R ∪ U) (protectPairs U R S)) +
          bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) := by
      have h := bernProb_apart_split (G := G) (p := p) (a := a) (U := ∅) (R := R ∪ U) (N := N)
        (S := protectPairs U R S) hN
      rwa [hset, empty_union] at h
    rw [← sub_eq_iff_eq_add'.2 h2, h1, bernProb_def, ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    by_cases hA : ω ∈ G.apart a U R S <;> by_cases hD : Disjoint N (G.cluster ω (R ∪ U)) <;>
      simp [hx, hA, hD]
  have h := concaveOn_negMulLog_one_sub.neg.mul_map_bernExp_div_le hp
    (w := (G.apart a U R S).indicator 1) (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    hM hx01
  rw [hw, ← bernProb_def] at h
  simp only [Pi.neg_apply, mul_neg, bernExp_neg, neg_le_neg_iff] at h
  refine le_of_eq_of_le ?_ h
  rw [G.budget_eq p a N _ hS', hset]
  refine bernExp_congr p fun ω => ?_
  by_cases hA : ω ∈ G.apart a U R S <;> by_cases hD : Disjoint N (G.cluster ω (R ∪ U)) <;>
    simp [hx, hA, hD]

/-- **The risk grows with the knowledge**: the probability that `a` is joined to `N`, given that `a`
misses `U ∪ R`, is at most its probability given that `U`, `R` and `a` are apart. -/
private theorem risk_le (hp : IsBias p) (hS : ∀ q ∈ S, q.1 ∈ R)
    (hM : 0 < bernProb p (G.apart a U R S)) :
    bernProb p {ω | a ∉ G.cluster ω (U ∪ R) ∧ a ∈ G.cluster ω (U ∪ R ∪ N)} /
        bernProb p {ω | a ∉ G.cluster ω (U ∪ R)} ≤
      bernProb p (G.apart a U R S ∩ {ω | a ∈ G.cluster ω N}) / bernProb p (G.apart a U R S) := by
  have hS' : ∀ q ∈ protectPairs U R S, q.1 ∈ R ∪ U := fun q hq =>
    mem_union_left _ (hq.elim (hS q) fun h => h.1)
  have hset : G.apart a ∅ (R ∪ U) (protectPairs U R S) = G.apart a U R S :=
    Set.ext fun ω => mem_apart_empty_iff
  have h := G.apart_mul_le hp a N (R ∪ U) hS'
  rw [hset] at h
  have hpos : 0 < bernProb p {ω | a ∉ G.cluster ω (R ∪ U)} :=
    hM.trans_le (bernProb_mono hp fun ω hω => by
      rw [Set.mem_ofPred_eq, mem_cluster_union, not_or]
      exact ⟨hω.2.1, hω.1⟩)
  have hset' : {ω | a ∉ G.cluster ω (R ∪ U) ∧ a ∈ G.cluster ω (R ∪ U ∪ N)} =
      {ω | a ∉ G.cluster ω (R ∪ U) ∧ a ∈ G.cluster ω N} := by
    ext ω
    simp only [Set.mem_ofPred_eq, G.mem_cluster_union (U := R ∪ U) (B := N)]
    tauto
  rw [union_comm U R, hset', div_le_div_iff₀ hpos hM]
  linarith

end Step

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- An edge of a bond network that meets `U` has at most one end outside `U`. -/
theorem IsBond.card_members_sdiff_le_one {G : Network V E} (hG : G.IsBond) {U : Finset V} {e : E}
    (he : ¬Disjoint (G.members e) U) : #(G.members e \ U) ≤ 1 := by
  obtain ⟨w, -, hw⟩ := hG.exists_union_eq_insert he
  have hsub : G.members e \ U ⊆ {w} := fun x hx => by
    rw [mem_sdiff] at hx
    have hx' : x ∈ insert w U := hw ▸ mem_union_right _ hx.1
    exact mem_singleton.2 ((mem_insert.1 hx').resolve_right hx.2)
  exact (card_le_card hsub).trans (card_singleton w).le

/-- **One reading and the budget.** Let the edge `e` of a bond network meet the active set `U`, let
`r` be its probability, and `N` the set of its ends outside `U`. The left side combines three
budgets of the network without `e`: for the same sets, for the active set `U ∪ G.members e`, and for
the active set `N`, in which `U` is protected. The factor of the last one contains the risk of `e`
for the set `U ∪ R`. -/
theorem budget_step {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (hp₁ : ∀ e, p e < 1) {a : V} {U R : Finset V} {S : Set (V × V)} (hS : ∀ q ∈ S, q.1 ∈ R)
    (h₀ : (fun _ => false) ∈ G.apart a U R S) {e : E} (he : ¬Disjoint (G.members e) U) :
    (1 - p e) * (G.erase e).budget p a U R S +
        p e * (G.erase e).budget p a (U ∪ G.members e) R S +
        p e * (exp ((1 - p e) * G.edgeRisk p a (U ∪ R) e / 2) - 1) *
          (G.erase e).budget p a (G.members e \ U) (R ∪ U) (protectPairs U R S) ≤
      G.budget p a U R S := by
  classical
  obtain ⟨N, hNdef⟩ : ∃ N, N = G.members e \ U := ⟨_, rfl⟩
  have hUN : ∀ X, X ∪ U ∪ G.members e = X ∪ U ∪ N := fun X => by
    rw [hNdef, union_assoc, union_assoc, union_sdiff_self_eq_union]
  have hUN' : U ∪ G.members e = U ∪ N := by rw [hNdef, union_sdiff_self_eq_union]
  have hN : #N ≤ 1 := hNdef ▸ hG.card_members_sdiff_le_one he
  -- `B`: the cluster `T` of `R` contains neither `a` nor a vertex of `U`
  have ha : a ∉ U := fun h => h₀.1 (G.subset_cluster _ U h)
  have h₀' : (fun _ => false) ∈ (G.erase e).apart a U R S := (mem_apart_iff_of_closed rfl).1 h₀
  have hM : 0 < bernProb p ((G.erase e).apart a U R S) := bernProb_pos_of_closed_mem hp hp₁ h₀'
  set M := bernProb p ((G.erase e).apart a U R S) with hMdef
  set Q := bernProb p ((G.erase e).apart a U R S ∩ {ω | a ∈ (G.erase e).cluster ω N}) with hQdef
  set B := (G.erase e).apart a ∅ R S ∩ {ω | Disjoint U ((G.erase e).cluster ω R)} with hB
  set u : (E → Bool) → ℝ := fun ω => (G.erase e).missProb p a U ((G.erase e).cluster ω R) with hu
  set u' : (E → Bool) → ℝ := fun ω => (G.erase e).missProb p a (U ∪ N) ((G.erase e).cluster ω R)
    with hu'
  set x : (E → Bool) → ℝ := fun ω => if Disjoint N ((G.erase e).cluster ω R) then 1 - u' ω / u ω
    else 0 with hx
  have hu0 : ∀ ω, 0 < u ω := fun ω => (G.erase e).missProb_pos hp hp₁ ha _
  have hu'0 : ∀ ω, 0 ≤ u' ω := fun ω => (G.erase e).missProb_nonneg hp _
  have hu'u : ∀ ω, u' ω ≤ u ω := fun ω => (G.erase e).missProb_anti hp subset_union_left _
  have hx01 : ∀ ω, x ω ∈ Set.Icc (0 : ℝ) 1 := fun ω => by
    simp only [hx]
    split_ifs
    · exact ⟨sub_nonneg.2 (div_le_one_of_le₀ (hu'u ω) (hu0 ω).le),
        sub_le_self 1 (div_nonneg (hu'0 ω) (hu0 ω).le)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  -- the total weight, and the mean of `x`
  have hwM : bernExp p (B.indicator u) = M := by
    have h := bernProb_apart_eq (G := G.erase e) (p := p) (a := a) (U := U) hS fun _ => True
    simp only [Set.ofPred_true, Set.inter_univ, ite_true, one_mul] at h
    exact h.symm
  have hwQ : (bernExp p fun ω => B.indicator u ω * x ω) = Q :=
    bernExp_weight_mul_eq (G := G.erase e) hp hp₁ hS hN ha
  -- the difference of the budgets
  have hdiff : G.budget p a U R S - (1 - p e) * (G.erase e).budget p a U R S -
      p e * (G.erase e).budget p a (U ∪ G.members e) R S = bernExp p fun ω => B.indicator u ω *
        (negMulLog (1 - p e * x ω) - p e * negMulLog (1 - x ω)) := by
    rw [budget_peel hS he hUN', (G.erase e).budget_eq p a U R hS, hUN',
      (G.erase e).budget_eq p a _ R hS, ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_sub,
      ← bernExp_sub]
    refine bernExp_congr p fun ω => ?_
    have hpeel := G.missProb_peel p a ((G.erase e).cluster ω R) he
    rw [hUN'] at hpeel
    by_cases h : ω ∈ B
    · have hd : Disjoint (G.members e) ((G.erase e).cluster ω R) ↔
          Disjoint N ((G.erase e).cluster ω R) := by
        have h1 : Disjoint U ((G.erase e).cluster ω R) := h.2
        have h2 : Disjoint (U ∪ G.members e) ((G.erase e).cluster ω R) ↔
          Disjoint (U ∪ N) ((G.erase e).cluster ω R) := by rw [hUN']
        rwa [disjoint_union_left, disjoint_union_left, and_iff_right h1, and_iff_right h1] at h2
      simp only [hd] at hpeel
      by_cases hD : Disjoint N ((G.erase e).cluster ω R)
      · have h' : ω ∈ (G.erase e).apart a ∅ R S ∩
            {ω | Disjoint (U ∪ N) ((G.erase e).cluster ω R)} :=
          ⟨h.1, disjoint_union_left.2 ⟨h.2, hD⟩⟩
        rw [ite_eq_left hD] at hpeel
        have e1 : G.missProb p a U ((G.erase e).cluster ω R) = u ω * (1 - p e * x ω) := by
          rw [hpeel]
          simp only [hx, ite_eq_left hD]
          have := (hu0 ω).ne'
          field_simp
          ring
        have e2 : u' ω = u ω * (1 - x ω) := by
          simp only [hx, ite_eq_left hD]
          have := (hu0 ω).ne'
          field_simp
          ring
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h',
          Set.indicator_of_mem h, ite_eq_left hD, e1]
        change _ - _ * negMulLog (u ω) - _ * negMulLog (u' ω) = _
        rw [e2, negMulLog_mul, negMulLog_mul]
        ring
      · have h' : ω ∉ (G.erase e).apart a ∅ R S ∩
            {ω | Disjoint (U ∪ N) ((G.erase e).cluster ω R)} := fun h' =>
          hD (disjoint_union_left.1 h'.2).2
        rw [ite_eq_right hD] at hpeel
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_notMem h',
          Set.indicator_of_mem h, ite_eq_right hD, hpeel]
        simp [hx, hD]
    · have h' : ω ∉ (G.erase e).apart a ∅ R S ∩
          {ω | Disjoint (U ∪ N) ((G.erase e).cluster ω R)} := fun h' =>
        h ⟨h'.1, (disjoint_union_left.1 h'.2).1⟩
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h',
        Set.indicator_of_notMem h]
      ring
  have hJ := (convexOn_negMulLog_one_sub_mul (hp e).1 (hp e).2).mul_map_bernExp_div_le hp
    (w := B.indicator u) (fun ω => Set.indicator_nonneg (fun ω _ => (hu0 ω).le) ω)
    (hwM ▸ hM) hx01
  rw [hwM, hwQ, ← hdiff] at hJ
  -- the conditional probability `Q / M` lies between the risk and one
  have hQM : Q / M ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (bernProb_nonneg hp _) hM.le,
      div_le_one_of_le₀ (bernProb_mono hp Set.inter_subset_left) hM.le⟩
  have hrisk : G.edgeRisk p a (U ∪ R) e ≤ Q / M := by
    have h := risk_le (G := G.erase e) (N := N) hp hS hM
    rw [edgeRisk_def, union_comm U R, hUN R, union_comm R U]
    exact h
  have hstar := budget_protect_le (G := G.erase e) hp hS hN hM
  have hexp := mul_exp_mul_negMulLog_one_sub_le (hp e).1 (hp e).2 hQM.1 hQM.2
  have hψ : 0 ≤ negMulLog (1 - Q / M) :=
    negMulLog_nonneg (sub_nonneg.2 hQM.2) (sub_le_self 1 hQM.1)
  have h1p : 0 ≤ 1 - p e := sub_nonneg.2 (hp e).2
  rw [← hNdef]
  calc _ ≤ (1 - p e) * (G.erase e).budget p a U R S +
        p e * (G.erase e).budget p a (U ∪ G.members e) R S +
        p e * (exp ((1 - p e) * (Q / M) / 2) - 1) * (M * negMulLog (1 - Q / M)) := by
        have hr0 := G.edgeRisk_nonneg hp a (U ∪ R) e
        have h1 : 0 ≤ exp ((1 - p e) * G.edgeRisk p a (U ∪ R) e / 2) - 1 :=
          sub_nonneg.2 (one_le_exp (by positivity))
        have h2 : exp ((1 - p e) * G.edgeRisk p a (U ∪ R) e / 2) ≤
            exp ((1 - p e) * (Q / M) / 2) := by gcongr
        have h3 := mul_le_mul_of_nonneg_left hstar (mul_nonneg (hp e).1 h1)
        have h4 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) (hp e).1) (mul_nonneg hM.le hψ)
        linarith
    _ ≤ G.budget p a U R S := by
        have h5 := mul_le_mul_of_nonneg_left hexp hM.le
        linarith

end Percolation.Network
