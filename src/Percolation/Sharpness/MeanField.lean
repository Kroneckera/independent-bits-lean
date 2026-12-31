/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Sharpness.Differential
public import Percolation.Sharpness.SimonLieb

/-!
# The exit from a finite set in an infinite network

Outline: `GUIDE.md` §12.4.

The events of `Percolation.Sharpness.Differential` for a finite set `Λ` of vertices of an infinite
network read only the hyperedges that meet `Λ` (`Network.measureReal_hitEvent_compl_eq`,
`Network.sum_measureReal_boundaryEvent_eq`). If these are finitely many, the results of that module
hold in the infinite network. Let `θ(p)` be the probability that `o ∈ Λ` is joined to the outside of
`Λ` at the common bias `p`.

* `Network.div_le_measureReal_hitEvent_compl`: the **mean-field lower bound**
  `θ(q) ≥ (q - p) / (q (1 - p))`, if at the bias `p` the mean number of the open hyperedges through
  which the cluster of `o` inside `S` leaves `S` is at least one for all `S ⊆ Λ` that contain `o`.
* `Network.exists_hasDerivAt_measureReal_hitEvent_compl`: the **differential inequality** of
  Duminil-Copin and Tassion before it is integrated: `θ` is differentiable in `(0, 1)`, and
  `p (1 - p) θ'(p) ≥ m (1 - θ(p))`, where `m` is a lower bound of these mean numbers.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

section Subnetwork

variable {G} {Λ : Finset V} {F : Finset E}

/-- The clusters of the network of the hyperedges in `F` at the restriction of `ω`. -/
private theorem joins_comp_restrict (ω : E → Bool) (x y : V) :
    (G.comp ((↑) : F → E)).Joins (F.restrict ω) x y ↔
      ∃ e ∈ F, ω e = true ∧ x ∈ G.members e ∧ y ∈ G.members e := by
  simp only [joins_iff, Finset.restrict_def, members_comp, Subtype.exists, exists_prop]

/-- If `F` contains all hyperedges that meet `Λ`, then the event that a point of `Λ` is joined to
the outside of `Λ` is decided by the network of the hyperedges in `F`. -/
theorem restrict_mem_hitEvent_compl_iff (hF : ∀ e, ¬Disjoint (G.members e) Λ → e ∈ F)
    (ω : E → Bool) (o : V) :
    F.restrict ω ∈ (G.comp ((↑) : F → E)).hitEvent (Λ : Set V)ᶜ o ↔
      ω ∈ G.hitEvent (Λ : Set V)ᶜ o := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, conn_of_hom (G := G.comp ((↑) : F → E)) id ((↑) : F → E) (fun _ _ h => h) h⟩
  · rintro ⟨y, hy, h⟩
    by_contra hout
    set r := (G.comp ((↑) : F → E)).conn (F.restrict ω)
    have hin : ∀ z, r o z → z ∈ Λ := fun z hz => by
      by_contra hzΛ
      exact hout ⟨z, by simpa using hzΛ, hz⟩
    refine hy (hin y (mem_of_conn (W := {z | r o z}) (fun e he a ha haW b hb => ?_) h
      (r.refl' o)))
    exact r.trans' haW (Relation.EqvGen.rel _ _ ((joins_comp_restrict ω a b).2
      ⟨e, hF e (Finset.not_disjoint_iff.2 ⟨a, ha, hin a haW⟩), he, ha, hb⟩))

/-- If `F` contains all hyperedges that meet `Λ`, then the probability that a point of `Λ` is joined
to the outside of `Λ` is that in the network of the hyperedges in `F`. -/
theorem measureReal_hitEvent_compl_eq [DecidableEq E]
    (hF : ∀ e, ¬Disjoint (G.members e) Λ → e ∈ F) (p : E → unitInterval) (o : V) :
    (bernMeasure p).real (G.hitEvent (Λ : Set V)ᶜ o) =
      bernProb (fun e : F => (p e : ℝ)) ((G.comp ((↑) : F → E)).hitEvent (Λ : Set V)ᶜ o) := by
  rw [← bernMeasure_real_restrict_preimage p F]
  exact congrArg _ (Set.ext fun ω => (restrict_mem_hitEvent_compl_iff hF ω o).symm)

/-- If `F` contains all hyperedges that meet `Λ`, then the probabilities of the boundary events of
`S ⊆ Λ` are those in the network of the hyperedges in `F`. -/
theorem sum_measureReal_boundaryEvent_eq [DecidableEq E]
    (hF : ∀ e, ¬Disjoint (G.members e) Λ → e ∈ F) (p : E → unitInterval) {S : Finset V}
    (hS : S ⊆ Λ) (o : V) : ∑ e ∈ F, (bernMeasure p).real (G.boundaryEvent S o e) =
      ∑ e : F, bernProb (fun e : F => (p e : ℝ))
        ((G.comp ((↑) : F → E)).boundaryEvent S o e) := by
  rw [← sum_coe_sort F]
  refine sum_congr rfl fun e _ => ?_
  rw [← bernMeasure_real_restrict_preimage p F]
  refine congrArg _ (Set.ext fun ω => ?_)
  rw [Set.mem_preimage, mem_boundaryEvent, mem_boundaryEvent, members_comp,
    G.conn_inside_comp fun e he ⟨a, ha⟩ => hF e (not_disjoint_iff.2 ⟨a, ha, hS (he ha)⟩)]

end Subnetwork

/-- The probability of a boundary event of `S` is at least the probability that `o` is connected
inside `S` to a given end of the hyperedge in `S`. -/
theorem connProbIn_le_measureReal_boundaryEvent (p : E → unitInterval) {S : Set V} (o : V) {e : E}
    {x : V} (hx : x ∈ G.members e) (hxS : x ∈ S) (he : ¬(G.members e : Set V) ⊆ S) :
    G.connProbIn p S o x ≤ (bernMeasure p).real (G.boundaryEvent S o e) :=
  measureReal_mono fun _ hω => ⟨he, x, hx, hxS, hω⟩

/-- **The mean-field lower bound for a finite set in an infinite network.** Let `F` be a finite set
of hyperedges that contains all hyperedges that meet the finite set `Λ ∋ o`. Suppose that at the
bias `p`, for every `S ⊆ Λ` that contains `o`, the mean number of the open hyperedges that leave `S`
from the cluster of `o` inside `S` is at least one. Then at every bias `q ≥ p` the point `o` is
joined to the outside of `Λ` with probability at least `(q - p) / (q (1 - p))`. -/
theorem div_le_measureReal_hitEvent_compl {Λ : Finset V} {o : V} (ho : o ∈ Λ) {F : Finset E}
    (hF : ∀ e, ¬Disjoint (G.members e) Λ → e ∈ F) {p q : unitInterval} (hpq : p ≤ q)
    (h : ∀ S ⊆ Λ, o ∈ S →
      1 ≤ p * ∑ e ∈ F, (bernMeasure fun _ => p).real (G.boundaryEvent S o e)) :
    (q - p : ℝ) / (q * (1 - p)) ≤
      (bernMeasure fun _ => q).real (G.hitEvent (Λ : Set V)ᶜ o) := by
  classical
  rw [measureReal_hitEvent_compl_eq hF]
  refine (G.comp ((↑) : F → E)).div_le_bernProb_hitEvent ho unitInterval.nonneg' hpq
    unitInterval.le_one' fun S hS hoS => ?_
  rw [← sum_measureReal_boundaryEvent_eq hF (fun _ => p) hS o]
  exact h S hS hoS

/-- **The differential inequality for the exit from a finite set.** Let `F` be a finite set of
hyperedges that contains all hyperedges that meet the finite set `Λ ∋ o`. Suppose that at the bias
`p ∈ (0, 1)`, for every `S ⊆ Λ` that contains `o`, the mean number of the open hyperedges that leave
`S` from the cluster of `o` inside `S` is at least `m`. Then the probability `θ` that `o` is joined
to the outside of `Λ` has at `p` a derivative `D` with `m (1 - θ(p)) ≤ p (1 - p) D`. -/
theorem exists_hasDerivAt_measureReal_hitEvent_compl {Λ : Finset V} {o : V} (ho : o ∈ Λ)
    {F : Finset E} (hF : ∀ e, ¬Disjoint (G.members e) Λ → e ∈ F) {p : unitInterval}
    (hp0 : 0 < p) (hp1 : p < 1) {m : ℝ} (h : ∀ S ⊆ Λ, o ∈ S →
      m ≤ p * ∑ e ∈ F, (bernMeasure fun _ => p).real (G.boundaryEvent S o e)) :
    ∃ D, HasDerivAt (fun t : ℝ => (bernMeasure fun _ => Set.projIcc 0 1 zero_le_one t).real
        (G.hitEvent (Λ : Set V)ᶜ o)) D p ∧
      m * (1 - (bernMeasure fun _ => p).real (G.hitEvent (Λ : Set V)ᶜ o)) ≤ p * (1 - p) * D := by
  classical
  have hp0' : (0 : ℝ) < p := hp0
  have hp1' : (p : ℝ) < 1 := hp1
  set G' := G.comp ((↑) : F → E)
  set A := G'.hitEvent (Λ : Set V)ᶜ o
  have hθ (q : unitInterval) : (bernMeasure fun _ => q).real (G.hitEvent (Λ : Set V)ᶜ o) =
      bernProb (fun _ => (q : ℝ)) A := measureReal_hitEvent_compl_eq hF _ o
  refine ⟨∑ e, influence (fun _ => (p : ℝ)) (A.indicator 1) e, ?_, ?_⟩
  · refine (hasDerivAt_bernExp_const (A.indicator 1) (p : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hp0' hp1'] with t ht
    rw [hθ, Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩, bernProb]
  · have key := G'.mul_one_sub_le_sum_influence_hitEvent (fun _ => ⟨hp0'.le, hp1'.le⟩) ho
      (c := m / p) fun S hS hoS => by
        rw [div_le_iff₀' hp0', ← sum_measureReal_boundaryEvent_eq hF (fun _ => p) hS o]
        exact h S hS hoS
    rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀ hp0'] at key
    rw [hθ]
    exact key.trans_eq (by ring)

end Percolation.Network
