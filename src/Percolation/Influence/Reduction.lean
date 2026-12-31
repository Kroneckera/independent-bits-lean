/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.MajorityInfluence
public import BernoulliCube.Pinned
public import Mathlib.Data.Sym.Card
public import Percolation.FourPoint.Defs
public import Percolation.Influence.ClusterMass

/-!
# Reductions to the core model

Outline: `GUIDE.md` §11.2.

Sources: the thinned-arm influence bound, §1 (deterministic sites), the logarithmic gain for
influences, §5 (contraction with masses) and §10 (bounded members).

The word `BernoulliCube.pinWord σ F τ` is `τ` on `F` and `σ` elsewhere; with deterministic
coordinates off `F`, means and influences are those of the cube on `F` (`BernoulliCube.Pinned`).

* **Contraction.** `G.contract σ F` moves each member to the representative of its `σ`-cluster.
  If `σ` closes `F`, the clusters of `pinWord σ F τ` are the preimages of those of the contraction
  at `τ`, and masses and contacts are preserved (`Network.conn_pinWord`,
  `Network.clusterMass_pinWord`, `Network.contacts_pinWord`).
* **Sure pins and bounded members.** The influences of the random hyperedges on `x ∼ y` are the
  influences at the bias `q` in the contraction of the sure hyperedges
  (`Network.sum_influence_conn_eq_contract`). `Network.conn_boundedMembers_iff` shows that the
  bounded-members network joins its terminal slots exactly when `G` joins `x` and `y`.
* **The core model.** `Network.sum_influence_conn_le_of_core` combines the reductions. With the
  bound `√m` for increasing functions of `m` fair bits it gives the trivial bound for the influences
  of a fair network (`Network.sum_influence_le_sqrt`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} (G : Network V E)

/-! ### Contraction of the clusters of a word -/

section Contract

/-- A representative of the cluster of `v` in the word `σ`. -/
noncomputable def clusterRep (σ : E → Bool) (v : V) : V :=
  (Quotient.mk (G.conn σ) v).out

/-- A vertex is joined to its representative. -/
theorem conn_clusterRep (σ : E → Bool) (v : V) : G.conn σ (G.clusterRep σ v) v :=
  Quotient.mk_out (s := G.conn σ) v

/-- Two vertices have the same representative exactly when they are joined. -/
theorem clusterRep_eq_clusterRep_iff (σ : E → Bool) {v v' : V} :
    G.clusterRep σ v = G.clusterRep σ v' ↔ G.conn σ v v' := by
  unfold clusterRep
  refine ⟨fun h => ?_, fun h => congrArg Quotient.out (Quotient.sound (s := G.conn σ) h)⟩
  have h' := congrArg (Quotient.mk (G.conn σ)) h
  rw [Quotient.out_eq, Quotient.out_eq] at h'
  exact Quotient.exact h'

/-- A representative represents itself. -/
@[simp]
theorem clusterRep_clusterRep (σ : E → Bool) (v : V) :
    G.clusterRep σ (G.clusterRep σ v) = G.clusterRep σ v :=
  (G.clusterRep_eq_clusterRep_iff σ).2 (G.conn_clusterRep σ v)

variable [DecidableEq V] [DecidableEq E]

/-- **The contraction** of the clusters of the word `σ`, keeping the hyperedges of `F`: every
member is moved to the representative of its cluster. -/
noncomputable def contract (σ : E → Bool) (F : Finset E) : Network V F :=
  ⟨fun e => (G.members e).image (G.clusterRep σ)⟩

omit [DecidableEq E] in
/-- The members of a hyperedge of the contraction. -/
theorem contract_members (σ : E → Bool) (F : Finset E) (e : F) :
    (G.contract σ F).members e = (G.members e).image (G.clusterRep σ) :=
  rfl

/-- Closing the hyperedges of `F` in `σ` keeps `σ` below every word `pinWord σ F τ`. -/
private theorem le_pinWord {σ : E → Bool} {F : Finset E} (hσ : ∀ e ∈ F, σ e = false)
    (τ : F → Bool) : σ ≤ pinWord σ F τ := fun e => by
  by_cases he : e ∈ F
  · simp [hσ e he]
  · simp [pinWord_of_notMem τ he]

/-- **The contraction has the clusters**: if `σ` closes the hyperedges of `F`, the clusters of
`pinWord σ F τ` are the preimages of the clusters of the contraction at `τ`. -/
theorem conn_pinWord {σ : E → Bool} {F : Finset E} (hσ : ∀ e ∈ F, σ e = false) (τ : F → Bool) :
    G.conn (pinWord σ F τ) = ((G.contract σ F).conn τ).comap (G.clusterRep σ) := by
  set B : Setoid V := ⨆ (e : F) (_ : τ e = true), Setoid.block (G.members e : Set V)
  have hblock : ∀ e : F, τ e = true → Setoid.block (G.members e : Set V) ≤ B :=
    fun e he => le_iSup₂_of_le e he le_rfl
  have hsplit : G.conn (pinWord σ F τ) = B ⊔ G.conn σ := by
    refine le_antisymm (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
      (sup_le (iSup₂_le fun e he => Setoid.block_le_iff.2 fun x hx y hy =>
        G.conn_of_mem_members (by rwa [pinWord_of_mem τ e.property]) hx hy)
        (G.conn_mono (le_pinWord hσ τ)))
    by_cases hF : e ∈ F
    · rw [pinWord_of_mem τ hF] at he
      exact (le_sup_left : B ≤ B ⊔ G.conn σ) (hblock ⟨e, hF⟩ he (Or.inr ⟨ha, hb⟩))
    · rw [pinWord_of_notMem τ hF] at he
      exact (le_sup_right : G.conn σ ≤ B ⊔ G.conn σ) (G.conn_of_mem_members he ha hb)
  have hker : Setoid.ker (G.clusterRep σ) = G.conn σ :=
    Setoid.ext fun a b => Setoid.ker_def.trans (G.clusterRep_eq_clusterRep_iff σ)
  have hmap : (G.contract σ F).conn τ = B.map (G.clusterRep σ) := by
    simp only [B, Setoid.map_iSup, Setoid.map_block, conn_eq_iSup, contract_members,
      Finset.coe_image]
  rw [hmap, Setoid.comap_map_eq_sup_ker, hker]
  exact hsplit

variable [Fintype V] [Fintype E]

/-- The masses of the contraction: each representative carries the mass of its cluster in `σ`,
with the hyperedges open in `σ`; the other vertices carry nothing. -/
noncomputable def contractMass (σ : E → Bool) (w : V → ℝ) (ν : E → ℝ) (v : V) : ℝ :=
  if G.clusterRep σ v = v then G.clusterMass w ν σ {v} else 0

omit [DecidableEq E] [Fintype V] [Fintype E] in
/-- In the contraction, a connection ends at its start or at a representative. -/
private theorem eq_or_clusterRep_of_conn_contract {σ : E → Bool} {F : Finset E} (τ : F → Bool)
    {x y : V} (h : (G.contract σ F).conn τ x y) : x = y ∨ G.clusterRep σ y = y := by
  rw [(G.contract σ F).conn_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc _ =>
    obtain ⟨e, -, -, hc⟩ := hbc
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    exact Or.inr (G.clusterRep_clusterRep σ z)

omit [Fintype V] [Fintype E] in
/-- Connection in `pinWord σ F τ` is connection of the representatives in the contraction. -/
private theorem conn_pinWord_iff {σ : E → Bool} {F : Finset E} (hσ : ∀ e ∈ F, σ e = false)
    (τ : F → Bool) (a b : V) :
    G.conn (pinWord σ F τ) a b ↔
      (G.contract σ F).conn τ (G.clusterRep σ a) (G.clusterRep σ b) := by
  rw [G.conn_pinWord hσ τ]
  exact Iff.rfl

omit [DecidableEq V] [Fintype E] in
/-- A vertex is in a cluster of `pinWord σ F τ` exactly when its representative is. -/
private theorem mem_cluster_rep_iff {σ : E → Bool} {F : Finset E}
    (hσ : ∀ e ∈ F, σ e = false) (τ : F → Bool) (U : Finset V) (v : V) :
    G.clusterRep σ v ∈ G.cluster (pinWord σ F τ) U ↔ v ∈ G.cluster (pinWord σ F τ) U := by
  have hrep : G.conn (pinWord σ F τ) (G.clusterRep σ v) v :=
    G.conn_mono (le_pinWord hσ τ) (G.conn_clusterRep σ v)
  simp only [mem_cluster]
  exact exists_congr fun u => and_congr_right fun _ => Setoid.rel_congr_right _ hrep

omit [Fintype E] in
/-- The clusters of the contraction are the images of the clusters of `pinWord σ F τ`. -/
private theorem cluster_contract_eq_image {σ : E → Bool} {F : Finset E}
    (hσ : ∀ e ∈ F, σ e = false) (τ : F → Bool) (U : Finset V) :
    (G.contract σ F).cluster τ (U.image (G.clusterRep σ)) =
      (G.cluster (pinWord σ F τ) U).image (G.clusterRep σ) := by
  ext v'
  rw [Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, hx, hxv⟩ := mem_cluster.1 h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    rcases G.eq_or_clusterRep_of_conn_contract τ hxv with rfl | hfix
    · exact ⟨u, G.subset_cluster _ U hu, rfl⟩
    · have hconn : G.conn (pinWord σ F τ) u v' :=
        (G.conn_pinWord_iff hσ τ u v').2 (by rw [hfix]; exact hxv)
      exact ⟨v', mem_cluster.2 ⟨u, hu, hconn⟩, hfix⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, huy⟩ := mem_cluster.1 hy
    exact mem_cluster.2 ⟨G.clusterRep σ u, Finset.mem_image_of_mem _ hu,
      (G.conn_pinWord_iff hσ τ u y).1 huy⟩

omit [Fintype E] in
/-- A hyperedge of the contraction meets the cluster of the contraction exactly when its members
meet the cluster of `pinWord σ F τ`. -/
private theorem not_disjoint_image_iff {σ : E → Bool} {F : Finset E}
    (hσ : ∀ e ∈ F, σ e = false) (τ : F → Bool) (U M : Finset V) :
    ¬Disjoint (M.image (G.clusterRep σ))
        ((G.contract σ F).cluster τ (U.image (G.clusterRep σ))) ↔
      ¬Disjoint M (G.cluster (pinWord σ F τ) U) := by
  rw [G.cluster_contract_eq_image hσ τ U, Finset.not_disjoint_iff, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨a, ha, haK⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, hyr⟩ := Finset.mem_image.1 haK
    refine ⟨m, hm, (G.mem_cluster_rep_iff hσ τ U m).1 ?_⟩
    rw [← hyr]
    exact (G.mem_cluster_rep_iff hσ τ U y).2 hy
  · rintro ⟨m, hm, hmK⟩
    exact ⟨G.clusterRep σ m, Finset.mem_image_of_mem _ hm, Finset.mem_image_of_mem _ hmK⟩

/-- **The contraction preserves the masses of clusters**, if `σ` closes the hyperedges of `F`. -/
theorem clusterMass_pinWord {σ : E → Bool} {F : Finset E} (hσ : ∀ e ∈ F, σ e = false)
    (w : V → ℝ) (ν : E → ℝ) (τ : F → Bool) (U : Finset V) :
    G.clusterMass w ν (pinWord σ F τ) U =
      (G.contract σ F).clusterMass (G.contractMass σ w ν) (fun e => ν e) τ
        (U.image (G.clusterRep σ)) := by
  set K := G.cluster (pinWord σ F τ) U with hKdef
  -- `σ ≤ pinWord σ F τ`, so `K` is closed under the hyperedges open in `σ`
  have hK : G.cluster σ K = K :=
    (G.cluster_subset subset_rfl fun e he hm =>
      G.members_subset_cluster (Bool.le_iff_imp.1 (le_pinWord hσ τ e) he) hm).antisymm
      (G.subset_cluster σ K)
  have hopen : G.openCluster σ K = (G.openCluster (pinWord σ F τ) U).filter (· ∉ F) := by
    ext e
    rw [mem_openCluster, hK, Finset.mem_filter, mem_openCluster]
    by_cases he : e ∈ F <;> simp [he, hσ e, ← hKdef]
  have hfix : ∀ r ∈ K.image (G.clusterRep σ), G.clusterRep σ r = r := by
    rintro r hr
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hr
    exact G.clusterRep_clusterRep σ y
  -- distinct representatives have distinct `σ`-clusters
  have hinj : Set.InjOn (fun r => G.cluster σ {r}) (K.image (G.clusterRep σ) : Set V) := by
    intro r hr r' hr' h
    have hc : G.conn σ r' r := mem_cluster_singleton.1 (by
      dsimp only at h; rw [← h]; exact mem_cluster_singleton.2 ((G.conn σ).refl' r))
    exact (hfix r hr).symm.trans (((G.clusterRep_eq_clusterRep_iff σ).2
      ((G.conn σ).symm' hc)).trans (hfix r' hr'))
  have hsum : ∑ v ∈ K.image (G.clusterRep σ), G.contractMass σ w ν v = G.clusterMass w ν σ K := by
    have hcl : K.image (fun v => G.cluster σ {v}) =
        (K.image (G.clusterRep σ)).image (fun r => G.cluster σ {r}) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ =>
        (G.cluster_singleton_eq (mem_cluster_singleton_comm.2 (G.conn_clusterRep σ v))).symm
    rw [← G.sum_clusterMass_image σ K, hcl, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun r hr => by
      rw [contractMass, ite_eq_left (hfix r hr), clusterMass_cluster]
  have hsub : (G.contract σ F).openCluster τ (U.image (G.clusterRep σ)) =
      (G.openCluster (pinWord σ F τ) U).subtype fun e => e ∈ F := by
    ext e'
    rw [Finset.mem_subtype, mem_openCluster, mem_openCluster, contract_members,
      pinWord_of_mem τ e'.property]
    exact and_congr Iff.rfl (G.not_disjoint_image_iff hσ τ U _)
  rw [G.clusterMass_def w ν (pinWord σ F τ) U,
    (G.contract σ F).clusterMass_def (G.contractMass σ w ν) (fun e => ν e) τ,
    G.cluster_contract_eq_image hσ τ U, ← hKdef, hsub, Finset.sum_subtype_eq_sum_filter, hsum,
    G.clusterMass_def w ν σ K, hK, hopen,
    ← Finset.sum_filter_add_sum_filter_not (G.openCluster (pinWord σ F τ) U) (· ∈ F)]
  ring

omit [Fintype E] in
/-- Distinct clusters of `pinWord σ F ρ` have distinct images in the contraction. -/
private theorem eq_of_image_eq_cluster {σ : E → Bool} {F : Finset E}
    (hσ : ∀ e ∈ F, σ e = false) (ρ : F → Bool) {v₁ v₂ : V}
    (h : (G.cluster (pinWord σ F ρ) {v₁}).image (G.clusterRep σ) =
      (G.cluster (pinWord σ F ρ) {v₂}).image (G.clusterRep σ)) :
    G.cluster (pinWord σ F ρ) {v₁} = G.cluster (pinWord σ F ρ) {v₂} := by
  have h₁ : ∀ v : V, (G.cluster (pinWord σ F ρ) {v}).image (G.clusterRep σ) =
      (G.contract σ F).cluster ρ {G.clusterRep σ v} := fun v => by
    rw [← G.cluster_contract_eq_image hσ ρ {v}, Finset.image_singleton]
  have hmem : G.clusterRep σ v₂ ∈ (G.contract σ F).cluster ρ {G.clusterRep σ v₁} := by
    rw [← h₁ v₁, h]
    exact Finset.mem_image_of_mem _ (G.subset_cluster _ {v₂} (Finset.mem_singleton_self v₂))
  have hc : G.conn (pinWord σ F ρ) v₁ v₂ :=
    (G.conn_pinWord_iff hσ ρ v₁ v₂).2 (mem_cluster_singleton.1 hmem)
  exact (G.cluster_singleton_eq (mem_cluster_singleton.2 hc)).symm

/-- **The contraction preserves the contacts** of the hyperedges of `F`, if `σ` closes them. -/
theorem contacts_pinWord {σ : E → Bool} {F : Finset E} (hσ : ∀ e ∈ F, σ e = false)
    (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (τ : F → Bool) (i : F) :
    G.contacts w ν s (pinWord σ F τ) i =
      (G.contract σ F).contacts (G.contractMass σ w ν) (fun e => ν e) s τ i := by
  have hupd : Function.update (pinWord σ F τ) (i : E) false =
      pinWord σ F (Function.update τ i false) := (pinWord_update σ F τ i false).symm
  have hA : ((G.members (i : E)).image (G.clusterRep σ)).image
      (fun v' => (G.contract σ F).cluster (Function.update τ i false) {v'}) =
      ((G.members (i : E)).image fun v =>
        G.cluster (pinWord σ F (Function.update τ i false)) {v}).image
        (fun C => C.image (G.clusterRep σ)) := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun v _ => ?_
    have h := G.cluster_contract_eq_image hσ (Function.update τ i false) {v}
    rw [Finset.image_singleton] at h
    exact h
  have hinj : Set.InjOn (fun C : Finset V => C.image (G.clusterRep σ))
      (((G.members (i : E)).image fun v =>
        G.cluster (pinWord σ F (Function.update τ i false)) {v} : Finset (Finset V)) :
          Set (Finset V)) := by
    rintro C₁ hC₁ C₂ hC₂ h
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₁)
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hC₂)
    exact G.eq_of_image_eq_cluster hσ _ h
  rw [contacts_def, contacts_def, adjClusters_def, adjClusters_def, hupd, contract_members, hA]
  conv_rhs => rw [Finset.filter_image]
  rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  congr 1
  refine Finset.filter_congr fun C _ => ?_
  rw [G.clusterMass_pinWord hσ w ν _ C]

end Contract

/-! ### Pins -/

/-- **Pins**: with biases in `{0, q, 1}` and `q ∉ {0, 1}`, the influences of the random hyperedges
on the connection of `x` and `y` are the influences at the common bias `q` in the contraction of
the sure hyperedges. -/
theorem sum_influence_conn_eq_contract [DecidableEq V] [Fintype E] [DecidableEq E] {p : E → ℝ}
    {q : ℝ} (hp : ∀ e, p e = 0 ∨ p e = q ∨ p e = 1) (hq0 : q ≠ 0) (hq1 : q ≠ 1) (x y : V) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e =
      ∑ e, influence (fun _ => q)
        ({τ | (G.contract (sureConfig p) (randomEdges p)).conn τ (G.clusterRep (sureConfig p) x)
          (G.clusterRep (sureConfig p) y)}.indicator 1) e := by
  have hoff : ∀ e ∉ randomEdges p, p e = 0 ∨ p e = 1 := fun e he => by
    rcases hp e with h | h | h
    · exact .inl h
    · exact absurd (mem_randomEdges.2 ⟨h ▸ hq0, h ▸ hq1⟩) he
    · exact .inr h
  have hq : (fun i : randomEdges p => p i) = fun _ => q := funext fun i => by
    obtain ⟨h0, h1⟩ := mem_randomEdges.1 i.property
    rcases hp i with h | h | h
    exacts [absurd h h0, h, absurd h h1]
  have hσ : ∀ e ∈ randomEdges p, sureConfig p e = false := fun e he => by
    simp [sureConfig_apply, (mem_randomEdges.1 he).2]
  have hf : (fun τ => {ω | G.conn ω x y}.indicator (1 : (E → Bool) → ℝ)
      (pinWord (sureConfig p) (randomEdges p) τ)) =
        {τ | (G.contract (sureConfig p) (randomEdges p)).conn τ (G.clusterRep (sureConfig p) x)
          (G.clusterRep (sureConfig p) y)}.indicator 1 := by
    funext τ
    classical
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr (by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, G.conn_pinWord hσ τ,
      Setoid.comap_rel]) rfl rfl
  rw [sum_influence_eq_sum_influence_pinWord hoff, hq, hf]

/-! ### Bounded members -/

section BoundedMembers

variable [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The network with bounded members** for the terminals `x`, `y`: the vertices are the terminal
slots `inl false` (for `x`) and `inl true` (for `y`) and the pairs `s(i, j)` of hyperedges. The
hyperedge `i` has the pairs `s(i, j)` for `j = i` and every `j` meeting `i`, and the slot of each
terminal it contains. -/
noncomputable def boundedMembers (x y : V) : Network (Bool ⊕ Sym2 E) E :=
  ⟨fun i => ({b | (if b then y else x) ∈ G.members i} : Finset Bool).image Sum.inl ∪
    ({j | j = i ∨ ¬Disjoint (G.members i) (G.members j)} : Finset E).image
      fun j => Sum.inr s(i, j)⟩

/-- The hyperedges of `G.boundedMembers x y` have at most `|E| + 2` members. -/
theorem card_members_boundedMembers_le (x y : V) (i : E) :
    #((G.boundedMembers x y).members i) ≤ Fintype.card E + 2 := by
  refine (card_union_le _ _).trans ?_
  have hA : #(({b | (if b then y else x) ∈ G.members i} : Finset Bool).image
      (Sum.inl : Bool → Bool ⊕ Sym2 E)) ≤ Fintype.card Bool :=
    card_image_le.trans (card_le_univ _)
  have hB : #(({j | j = i ∨ ¬Disjoint (G.members i) (G.members j)} : Finset E).image
      fun j => (Sum.inr s(i, j) : Bool ⊕ Sym2 E)) ≤ Fintype.card E :=
    card_image_le.trans (card_le_univ _)
  rw [Fintype.card_bool] at hA
  omega

/-- The hyperedges of `G.boundedMembers x y` have members. -/
theorem members_boundedMembers_nonempty (x y : V) (i : E) :
    ((G.boundedMembers x y).members i).Nonempty :=
  ⟨Sum.inr s(i, i), mem_union_right _ (mem_image.2 ⟨i, by simp, rfl⟩)⟩

/-- A terminal slot is a member of the hyperedge `i` exactly when the terminal is. -/
private theorem mem_boundedMembers_inl {x y : V} {i : E} (b : Bool) :
    Sum.inl b ∈ (G.boundedMembers x y).members i ↔ (if b then y else x) ∈ G.members i := by
  simp [boundedMembers]

/-- A pair is a member of the hyperedge `i` exactly when it is `s(i, l)` with `l = i` or `l`
meeting `i`. -/
private theorem mem_boundedMembers_inr {x y : V} {i : E} {t : Sym2 E} :
    Sum.inr t ∈ (G.boundedMembers x y).members i ↔
      ∃ l, (l = i ∨ ¬Disjoint (G.members i) (G.members l)) ∧ s(i, l) = t := by
  simp [boundedMembers]

/-- The pair `s(i, i)` is a member of the hyperedge `i`. -/
private theorem mem_boundedMembers_self {x y : V} (i : E) :
    (Sum.inr s(i, i) : Bool ⊕ Sym2 E) ∈ (G.boundedMembers x y).members i :=
  (G.mem_boundedMembers_inr).2 ⟨i, Or.inl rfl, rfl⟩

/-- Two hyperedges sharing a member of the bounded network are equal or meet. -/
private theorem eq_or_not_disjoint_of_mem_boundedMembers {x y : V} {i j : E}
    {a : Bool ⊕ Sym2 E} (ha : a ∈ (G.boundedMembers x y).members i)
    (hb : a ∈ (G.boundedMembers x y).members j) :
    i = j ∨ ¬Disjoint (G.members i) (G.members j) := by
  cases a with
  | inl b =>
    exact Or.inr (Finset.not_disjoint_iff.2 ⟨_, (G.mem_boundedMembers_inl b).1 ha,
      (G.mem_boundedMembers_inl b).1 hb⟩)
  | inr t =>
    obtain ⟨l, hl, hil⟩ := (G.mem_boundedMembers_inr).1 ha
    obtain ⟨k, -, hjk⟩ := (G.mem_boundedMembers_inr).1 hb
    subst hil
    rcases Sym2.eq_iff.1 hjk with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · subst h1
      exact hl.imp Eq.symm id

/-- Two open hyperedges that meet are joined through their pairs with themselves. -/
private theorem conn_pair_of_not_disjoint {x y : V} {ω : E → Bool} {i j : E} (hi : ω i = true)
    (hj : ω j = true) (hm : ¬Disjoint (G.members i) (G.members j)) :
    (G.boundedMembers x y).conn ω (Sum.inr s(i, i)) (Sum.inr s(j, j)) :=
  ((G.boundedMembers x y).conn ω).trans'
    (conn_of_mem_members hi (G.mem_boundedMembers_self i)
      ((G.mem_boundedMembers_inr).2 ⟨j, Or.inr hm, rfl⟩))
    (conn_of_mem_members hj ((G.mem_boundedMembers_inr).2 ⟨i, Or.inr fun h => hm h.symm,
      Sym2.eq_swap⟩) (G.mem_boundedMembers_self j))

/-- **Bounded members**: for `x ≠ y`, the network with bounded members joins the two terminal slots
exactly when `G` joins `x` and `y`. -/
theorem conn_boundedMembers_iff {x y : V} (hxy : x ≠ y) (ω : E → Bool) :
    (G.boundedMembers x y).conn ω (.inl false) (.inl true) ↔ G.conn ω x y := by
  constructor
  · intro h
    rw [(G.boundedMembers x y).conn_iff_reflTransGen] at h
    -- a vertex reached from the slot of `x` is that slot, or lies in a hyperedge all of whose
    -- members are joined to `x`
    have key : ∀ a, Relation.ReflTransGen ((G.boundedMembers x y).Joins ω) (.inl false) a →
        a = .inl false ∨ ∃ i, a ∈ (G.boundedMembers x y).members i ∧
          ∀ v ∈ G.members i, G.conn ω x v := by
      intro a ha
      induction ha with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        obtain ⟨j, hj, h1, h2⟩ := hbc
        refine Or.inr ⟨j, h2, fun v hv => ?_⟩
        rcases ih with rfl | ⟨i, hi1, hi2⟩
        · exact conn_of_mem_members hj (by simpa using (G.mem_boundedMembers_inl false).1 h1) hv
        · rcases eq_or_not_disjoint_of_mem_boundedMembers G hi1 h1 with rfl | hmeet
          · exact hi2 v hv
          · obtain ⟨w, hwi, hwj⟩ := Finset.not_disjoint_iff.1 hmeet
            exact (G.conn ω).trans' (hi2 w hwi) (conn_of_mem_members hj hwj hv)
    rcases key (.inl true) h with h' | ⟨i, hi1, hi2⟩
    · simp at h'
    · exact hi2 y (by simpa using (G.mem_boundedMembers_inl true).1 hi1)
  · intro h
    -- a vertex reached from `x` is `x`, or lies in a hyperedge joined to the slot of `x`
    have key : ∀ v, Relation.ReflTransGen (G.Joins ω) x v → v = x ∨
        ∃ i, ω i = true ∧ v ∈ G.members i ∧
          (G.boundedMembers x y).conn ω (.inl false) (.inr s(i, i)) := by
      intro v hv
      induction hv with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        obtain ⟨j, hj, h1, h2⟩ := hbc
        refine Or.inr ⟨j, hj, h2, ?_⟩
        rcases ih with hvx | ⟨i, hi, hvi, hconn⟩
        · have hin : (.inl false : Bool ⊕ Sym2 E) ∈ (G.boundedMembers x y).members j :=
            (G.mem_boundedMembers_inl false).2 (by simpa [hvx] using h1)
          exact conn_of_mem_members hj hin (G.mem_boundedMembers_self j)
        · exact ((G.boundedMembers x y).conn ω).trans' hconn
            (conn_pair_of_not_disjoint G hi hj (Finset.not_disjoint_iff.2 ⟨_, hvi, h1⟩))
    rcases key y (G.conn_iff_reflTransGen.1 h) with hyx | ⟨i, hi, hyi, hconn⟩
    · exact absurd hyx.symm hxy
    · exact ((G.boundedMembers x y).conn ω).trans' hconn
        (conn_of_mem_members hi (G.mem_boundedMembers_self i)
          ((G.mem_boundedMembers_inl true).2 (by simpa using hyi)))

end BoundedMembers

/-! ### The core model -/

/-- **Reduction to the core model** (pins and bounded members): the influences of the random
hyperedges on `x ∼ y` of a network with biases in `{0, q, 1}`, `q ∉ {0, 1}`, are bounded by every
`M ≥ 0` that bounds, at the common bias `q`, the total influence on the connection of the two
terminal slots in every network on `Bool ⊕ Sym2 (randomEdges p)` whose hyperedges have members, at
most `|randomEdges p| + 2` of them. -/
theorem sum_influence_conn_le_of_core {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) {p : E → ℝ} {q : ℝ} (hp : ∀ e, p e = 0 ∨ p e = q ∨ p e = 1) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (x y : V) {M : ℝ} (hM : 0 ≤ M)
    (hcore : ∀ G' : Network (Bool ⊕ Sym2 (randomEdges p)) (randomEdges p),
      (∀ i, (G'.members i).Nonempty ∧ #(G'.members i) ≤ #(randomEdges p) + 2) →
        ∑ e, influence (fun _ => q) ({τ | G'.conn τ (.inl false) (.inl true)}.indicator 1) e ≤
          M) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ M := by
  classical
  have := Fintype.ofFinite V
  rw [G.sum_influence_conn_eq_contract hp hq0 hq1 x y]
  set G₁ := G.contract (sureConfig p) (randomEdges p)
  by_cases hxy : G.clusterRep (sureConfig p) x = G.clusterRep (sureConfig p) y
  · -- the terminals are joined by sure hyperedges: the event is sure
    rw [hxy]
    refine (Finset.sum_eq_zero fun e _ => ?_).trans_le hM
    have hc : {τ | G₁.conn τ (G.clusterRep (sureConfig p) y)
        (G.clusterRep (sureConfig p) y)}.indicator (1 : (randomEdges p → Bool) → ℝ) =
          fun _ => 1 := funext fun τ => by simp
    rw [hc]
    exact (bernExp_congr _ fun _ => sub_self (1 : ℝ)).trans (bernExp_const _ 0)
  · set a := G.clusterRep (sureConfig p) x
    set b := G.clusterRep (sureConfig p) y
    refine le_of_eq_of_le (Finset.sum_congr rfl fun e _ => ?_)
      (hcore (G₁.boundedMembers a b) fun i => ⟨G₁.members_boundedMembers_nonempty a b i,
        (G₁.card_members_boundedMembers_le a b i).trans_eq (by rw [Fintype.card_coe])⟩)
    refine congrArg (influence _ · e) (funext fun τ => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, G₁.conn_boundedMembers_iff hxy τ]

/-- **The trivial bound**: in a finite hyperedge network whose random hyperedges are fair, at most
`m` of them, the influences on the connection of two vertices sum to at most `√m`. -/
theorem sum_influence_le_sqrt {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) {p : E → ℝ} (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V)
    {m : ℕ} (hcard : #(randomEdges p) ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ √m := by
  refine G.sum_influence_conn_le_of_core hp (by norm_num) (by norm_num) x y (Real.sqrt_nonneg _)
    fun G' _ => ?_
  refine (sum_influence_le_sqrt_card fun ω => ⟨Set.indicator_one_nonneg _ ω,
    Set.indicator_le_self' (fun _ _ => zero_le_one) ω⟩).trans ?_
  rw [Fintype.card_coe]
  exact Real.sqrt_le_sqrt (Nat.cast_le.2 hcard)

end Network

end Percolation
