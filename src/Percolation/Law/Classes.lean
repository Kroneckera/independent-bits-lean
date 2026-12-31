/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Basic
public import Percolation.Network.Operations

/-!
# The classes of terminal-partition laws

Outline: `GUIDE.md` §3.2.

The classes `hyperLaws T`, `bondLaws T` and `siteLaws T` are defined by networks and graphs with the
vertices `T ⊕ Fin h`, whose terminals are the points of `T`. This module shows that the choice of
the vertices, of the labels and of the terminal map does not matter, compares the classes, and
gives the basic properties of the closure `bondClosure T`.

* `boundedBondLaws T h m` and `rankLaws T k` are the laws of the bond networks with `h` hidden
  vertices and `m` edges, and of the networks whose hyperedges have at most `k` members.
* `Network.termLaw_comp`, `Network.termLaw_map` and `Network.termLaw_pend`: relabelling the
  hyperedges, an injective relabelling of the vertices, and new terminals attached by sure
  hyperedges do not change the law. Hyperedges with at most one member may be dropped
  (`Network.termLaw_comp_of_card_le_one`).
* `Network.termLaw_mem_hyperLaws` and `Network.termLaw_mem_bondLaws`: the law of a finite network
  with an arbitrary terminal map `t : T → V` belongs to the class. Both follow from the normal form
  `Network.exists_termLaw_eq`.
* `siteLaws_eq_hyperLaws`: site percolation with open terminals and hyperedge percolation have the
  same laws. One inclusion replaces a site by a hyperedge (`siteLaw_eq_termLaw_ofSites`), the other
  uses the incidence graph (`Network.termLaw_eq_siteLaw_incidence`).
* `isCompact_bondClosure`: the closure of the bond laws is compact. Its points are probability
  vectors (`nonneg_of_mem_bondClosure`, `sum_eq_one_of_mem_bondClosure`).
-/

@[expose] public section

open BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

/-! ### Inclusions -/

/-- Laws of bond networks are laws of hyperedge networks. -/
theorem bondLaws_subset_hyperLaws (T : Type*) : bondLaws T ⊆ hyperLaws T :=
  fun _ ⟨h, m, G, p, _, hp, hν⟩ => ⟨h, m, G, p, hp, hν⟩

/-- Laws of bond networks lie in the closed law space. -/
theorem bondLaws_subset_bondClosure (T : Type*) : bondLaws T ⊆ bondClosure T :=
  subset_closure

/-! ### Classes of small networks -/

section Small

variable {T : Type*}

/-- The laws of the bond networks with the terminals `T`, `h` hidden vertices, and `m` edges. -/
def boundedBondLaws (T : Type*) (h m : ℕ) : Set (Setoid T → ℝ) :=
  {ν | ∃ (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    G.IsBond ∧ IsBias p ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `boundedBondLaws`. -/
theorem mem_boundedBondLaws_iff {h m : ℕ} {ν : Setoid T → ℝ} :
    ν ∈ boundedBondLaws T h m ↔ ∃ (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      G.IsBond ∧ IsBias p ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- The laws of the networks with the terminals `T` whose hyperedges have at most `k` members. -/
def rankLaws (T : Type*) (k : ℕ) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    (∀ e, (G.members e).card ≤ k) ∧ IsBias p ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `rankLaws`. -/
theorem mem_rankLaws_iff {k : ℕ} {ν : Setoid T → ℝ} :
    ν ∈ rankLaws T k ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      (∀ e, (G.members e).card ≤ k) ∧ IsBias p ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Hyperedges with at most two members are bonds. -/
theorem rankLaws_two (T : Type*) : rankLaws T 2 = bondLaws T :=
  rfl

/-- Larger hyperedges give more laws. -/
theorem rankLaws_mono (T : Type*) : Monotone (rankLaws T) :=
  fun _ _ hkl _ ⟨h, m, G, p, hG, hp, hν⟩ => ⟨h, m, G, p, fun e => (hG e).trans hkl, hp, hν⟩

/-- The laws with bounded hyperedges are laws of hyperedge networks. -/
theorem rankLaws_subset_hyperLaws (T : Type*) (k : ℕ) : rankLaws T k ⊆ hyperLaws T :=
  fun _ ⟨h, m, G, p, _, hp, hν⟩ => ⟨h, m, G, p, hp, hν⟩

end Small

/-! ### Laws of networks with an arbitrary terminal map -/

namespace Network

variable {V W E E' T K : Type*} [Fintype E] [DecidableEq E]

/-- **Hyperedges with at most one member may be dropped**: if every hyperedge outside the range of
an injective relabelling `κ` has at most one member, the relabelled network has the same law. -/
theorem termLaw_comp_of_card_le_one [Fintype E'] [DecidableEq E'] (G : Network V E) {κ : E' → E}
    (hκ : κ.Injective) (hG : ∀ e, e ∉ Set.range κ → (G.members e).card ≤ 1) (t : T → V)
    (p : E → ℝ) : (G.comp κ).termLaw t (p ∘ κ) = G.termLaw t p := by
  have hconn (ω : E → Bool) : (G.comp κ).conn (ω ∘ κ) = G.conn ω := by
    refine le_antisymm (Setoid.eqvGen_le fun x y ⟨e', he', hx, hy⟩ => .rel _ _ ⟨κ e', he', hx, hy⟩)
      (Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_)
    by_cases hr : e ∈ Set.range κ
    · obtain ⟨e', rfl⟩ := hr
      exact .rel _ _ ⟨e', he, hx, hy⟩
    · rw [Finset.card_le_one.1 (hG e hr) x hx y hy]
  funext π
  have h := bernProb_comp_embedding ⟨κ, hκ⟩ p {ω' | (G.comp κ).termPartition t ω' = π}
  rw [termLaw_apply, termLaw_apply]
  refine h.symm.trans (congrArg _ (Set.ext fun ω => ?_))
  simp only [Set.mem_ofPred_eq, termPartition]
  exact iff_of_eq (congrArg (fun r : Setoid V => r.comap t = π) (hconn ω))

/-- Relabelling of the hyperedges does not change the law. -/
theorem termLaw_comp [Fintype E'] [DecidableEq E'] (G : Network V E) (e : E' ≃ E) (t : T → V)
    (p : E → ℝ) : (G.comp e).termLaw t (p ∘ e) = G.termLaw t p :=
  G.termLaw_comp_of_card_le_one e.injective (fun x hx => absurd (e.surjective x) hx) t p

/-- An injective relabelling of the vertices does not change the law. -/
theorem termLaw_map [DecidableEq W] (G : Network V E) {g : V → W} (hg : g.Injective) (t : T → V)
    (p : E → ℝ) : (G.map g).termLaw (g ∘ t) p = G.termLaw t p :=
  termLaw_congr (fun ω => by
    rw [termPartition, termPartition, conn_map, Setoid.comap_comp, Setoid.comap_map_eq _ _ hg]) p

/-- New terminals attached by hyperedges that are open with probability one have the law of the
vertices to which they are attached. -/
theorem termLaw_pend [Fintype T] [DecidableEq T] (G : Network V E) (t : T → V) (p : E → ℝ) :
    (G.pend t).termLaw Sum.inl (Sum.elim p fun _ => 1) = G.termLaw t p := by
  funext π
  simp only [termLaw_apply, bernProb_sumElim_one, Set.mem_ofPred_eq, termPartition_pend]

/-- **Normal form of a terminal law.** The law of a finite network with the terminals `t : T → V` is
the law of a network with the vertices `T ⊕ Fin h`, the labels `Fin m` and the terminals
`Sum.inl`. It may be taken to be a bond network if the given network is one. -/
theorem exists_termLaw_eq [Finite T] [Finite V] (G : Network V E) (t : T → V) {p : E → ℝ}
    (hp : IsBias p) :
    ∃ (h m : ℕ) (G' : Network (T ⊕ Fin h) (Fin m)) (p' : Fin m → ℝ),
      (G.IsBond → G'.IsBond) ∧ IsBias p' ∧ G.termLaw t p = G'.termLaw Sum.inl p' := by
  classical
  have := Fintype.ofFinite T
  obtain ⟨h, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨m, ⟨eE⟩⟩ := Finite.exists_equiv_fin (E ⊕ T)
  have hg : (Sum.map id eV : T ⊕ V → T ⊕ Fin h).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, eV.injective⟩
  have hq : IsBias (Sum.elim p fun _ : T => 1) := hp.sumElim fun _ => ⟨zero_le_one, le_rfl⟩
  refine ⟨h, m, ((G.pend t).map (Sum.map id eV)).comp eE.symm,
    (Sum.elim p fun _ => 1) ∘ eE.symm, fun hb => isBond_comp (isBond_map (isBond_pend hb t) _) _,
    fun _ => hq _, ?_⟩
  rw [termLaw_comp, ← G.termLaw_pend t p]
  exact ((G.pend t).termLaw_map hg Sum.inl _).symm

/-- The law of a finite network with arbitrary terminals belongs to `hyperLaws`. -/
theorem termLaw_mem_hyperLaws [Finite T] [Finite V] (G : Network V E) (t : T → V) {p : E → ℝ}
    (hp : IsBias p) : G.termLaw t p ∈ hyperLaws T := by
  obtain ⟨h, m, G', p', -, hp', hG'⟩ := G.exists_termLaw_eq t hp
  exact ⟨h, m, G', p', hp', hG'⟩

/-- The law of a finite bond network with arbitrary terminals belongs to `bondLaws`. -/
theorem termLaw_mem_bondLaws [Finite T] [Finite V] (G : Network V E) (hG : G.IsBond) (t : T → V)
    {p : E → ℝ} (hp : IsBias p) : G.termLaw t p ∈ bondLaws T := by
  obtain ⟨h, m, G', p', hb, hp', hG'⟩ := G.exists_termLaw_eq t hp
  exact ⟨h, m, G', p', hb hG, hp', hG'⟩

/-- The law of a network with the terminals `T` is the law of site percolation on its incidence
graph, when the sites of the vertices are open with probability one. -/
theorem termLaw_eq_siteLaw_incidence [Fintype K] [DecidableEq K] (G : Network (T ⊕ K) E)
    (p : E → ℝ) : G.termLaw Sum.inl p = siteLaw G.incidence (Sum.elim (fun _ => 1) p) := by
  have h (ω : E → Bool) : G.termPartition Sum.inl ω =
      (siteConn G.incidence (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) ω))).comap
        Sum.inl := by
    rw [termPartition, ← siteConn_incidence]
    rfl
  funext π
  simp only [termLaw_apply, siteLaw_apply, bernProb_one_sumElim, Set.mem_ofPred_eq, h]

end Network

/-! ### Site percolation and hyperedge percolation -/

section Site

variable {T K K' : Type*} [Fintype K] [DecidableEq K]

/-- The law of site percolation is the law of the hyperedge network `Network.ofSites A`, when the
hyperedges of the terminals are open with probability one. -/
theorem siteLaw_eq_termLaw_ofSites [Fintype T] [DecidableEq T] (A : SimpleGraph (T ⊕ K))
    [A.LocallyFinite] (p : K → ℝ) :
    siteLaw A p = (Network.ofSites A).termLaw (fun s => .inl (.inl s))
      (Sum.elim (fun _ => 1) p) := by
  funext π
  simp only [Network.termLaw_apply, siteLaw_apply, bernProb_one_sumElim, Set.mem_ofPred_eq,
    ← Network.termPartition_ofSites]
  rfl

/-- Relabelling of the sites that are not terminals does not change the law. -/
theorem siteLaw_comap_equiv [Fintype K'] [DecidableEq K'] (A : SimpleGraph (T ⊕ K)) (e : K' ≃ K)
    (p : K → ℝ) :
    siteLaw (A.comap (Equiv.sumCongr (Equiv.refl T) e)) (p ∘ e) = siteLaw A p := by
  funext π
  have h (ω : K → Bool) : Sum.elim (fun _ => true) (ω ∘ e) =
      Sum.elim (fun _ => true) ω ∘ Equiv.sumCongr (Equiv.refl T) e := by
    funext x
    cases x <;> rfl
  simp only [siteLaw_apply, ← bernProb_comp_equiv, Set.mem_ofPred_eq, h, siteConn_comap_equiv]
  rfl

/-- The law of site percolation on a finite graph belongs to `hyperLaws`. -/
theorem siteLaw_mem_hyperLaws [Finite T] (A : SimpleGraph (T ⊕ K)) {p : K → ℝ} (hp : IsBias p) :
    siteLaw A p ∈ hyperLaws T := by
  classical
  have := Fintype.ofFinite T
  rw [siteLaw_eq_termLaw_ofSites]
  exact (Network.ofSites A).termLaw_mem_hyperLaws _
    (Sum.forall.2 ⟨fun _ => ⟨zero_le_one, le_rfl⟩, hp⟩)

/-- The law of site percolation with finitely many sites besides the terminals belongs to
`siteLaws`. -/
theorem siteLaw_mem_siteLaws (A : SimpleGraph (T ⊕ K)) {p : K → ℝ} (hp : IsBias p) :
    siteLaw A p ∈ siteLaws T :=
  ⟨_, _, p ∘ (Fintype.equivFin K).symm, fun _ => hp _, (siteLaw_comap_equiv A _ p).symm⟩

/-- The law of a hyperedge network with finitely many vertices besides the terminals belongs to
`siteLaws`. -/
theorem Network.termLaw_mem_siteLaws {T K E : Type*} [Finite K] [Fintype E] [DecidableEq E]
    (G : Network (T ⊕ K) E) {p : E → ℝ} (hp : IsBias p) : G.termLaw Sum.inl p ∈ siteLaws T := by
  classical
  have := Fintype.ofFinite K
  rw [termLaw_eq_siteLaw_incidence]
  exact siteLaw_mem_siteLaws _ (Sum.forall.2 ⟨fun _ => ⟨zero_le_one, le_rfl⟩, hp⟩)

/-- **Site percolation and hyperedge percolation have the same laws** of the partition of a finite
set of terminals, when the terminals are open. -/
theorem siteLaws_eq_hyperLaws (T : Type*) [Finite T] : siteLaws T = hyperLaws T := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨h, A, p, hp, rfl⟩
    exact siteLaw_mem_hyperLaws A hp
  · rintro _ ⟨h, m, G, p, hp, rfl⟩
    exact G.termLaw_mem_siteLaws hp

end Site

/-! ### The closed law space -/

section Closure

variable {T : Type*}

/-- The closed law space is closed. -/
theorem isClosed_bondClosure (T : Type*) : IsClosed (bondClosure T) :=
  isClosed_closure

/-- **The closed law space is compact**: it is a closed subset of the cube `[0, 1] ^ Setoid T`. -/
theorem isCompact_bondClosure (T : Type*) : IsCompact (bondClosure T) :=
  isCompact_closure_of_subset_hyperLaws (bondLaws_subset_hyperLaws T)

/-- Points of the closed law space have nonnegative coordinates. -/
theorem nonneg_of_mem_bondClosure {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) (π : Setoid T) :
    0 ≤ μ π := by
  refine closure_minimal (t := {μ : Setoid T → ℝ | 0 ≤ μ π}) ?_
    (isClosed_le continuous_const (continuous_apply π)) hμ
  rintro _ ⟨h, m, G, p, -, hp, rfl⟩
  exact G.termLaw_nonneg _ hp π

/-- The coordinates of a point of the closed law space add up to one. -/
theorem sum_eq_one_of_mem_bondClosure [Finite T] {μ : Setoid T → ℝ} (hμ : μ ∈ bondClosure T) :
    ∑ π, μ π = 1 := by
  refine closure_minimal (t := {μ : Setoid T → ℝ | ∑ π, μ π = 1}) ?_
    (isClosed_eq (by fun_prop) continuous_const) hμ
  rintro _ ⟨h, m, G, p, -, -, rfl⟩
  exact G.sum_termLaw_eq_one _ p

end Closure

end Percolation
