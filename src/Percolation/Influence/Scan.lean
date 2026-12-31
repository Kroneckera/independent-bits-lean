/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.ClusterExploration

/-!
# Scans of a network

Outline: `GUIDE.md` §11.3. Sources: the thinned-arm influence bound, §2 (the freshness rule) and §3
("Survival with multiplicity"); the logarithmic gain for influences, §3.

A *scan* runs through the seeds `σs 0, σs 1, …`, each a set `U` of vertices with an optional
hyperedge `z`, from the dead hyperedges `D₀` in the configuration `ω`. Its state `(W, D)`
(`Network.scanState`) is the set `W` of the deleted vertices and the set `D` of the revealed
hyperedges. A live seed (`Network.SeedLive`: `U` off `W`, `z` off `D`) is explored in the residual
configuration `D.piecewise ⊥ ω`; its cluster is deleted, and the seed hyperedge and every hyperedge
that meets the cluster are revealed.

* **A scan reads only what it reveals** (`Network.trial_congr`, `Network.scanState_eq_of_eqOn`).
* **A live seed is explored as in the whole network** (`Network.cluster_scanState_of_seedLive`,
  `Network.clusterMass_scanState_of_seedLive`): at every configuration `x ≤ ω`, it has the same
  roots, cluster and mass in the residual configuration `D.piecewise ⊥ x` as in
  `D₀.piecewise ⊥ x`. Indeed the deleted vertices are closed under the hyperedges open in
  `D₀.piecewise ⊥ ω`, and a revealed open hyperedge lies in them
  (`Network.members_subset_scanState`).
* **Scans of hyperedge seeds** `(∅, z)`: after `t` trials the deleted vertices are the cluster of
  the roots of the first `t` seeds (`Network.scanState_of_fst_eq_empty`), and a seed is live when
  its hyperedge is neither dead nor an earlier seed and does not meet them
  (`Network.seedLive_of_fst_eq_empty_iff`).
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E : Type*}

/-! ### Live seeds -/

/-- A seed `(U, z)` is live in the state `(W, D)` of a scan: its vertices avoid the deleted vertices
`W`, and its hyperedge, if any, is not among the revealed hyperedges `D`. -/
def SeedLive (σ : Finset V × Option E) (st : Finset V × Finset E) : Prop :=
  Disjoint σ.1 st.1 ∧ ∀ e ∈ σ.2, e ∉ st.2

/-- Unfolding of `Network.SeedLive`. -/
theorem seedLive_iff {σ : Finset V × Option E} {st : Finset V × Finset E} :
    SeedLive σ st ↔ Disjoint σ.1 st.1 ∧ ∀ e ∈ σ.2, e ∉ st.2 :=
  Iff.rfl

variable [DecidableEq V] [DecidableEq E]

instance (σ : Finset V × Option E) (st : Finset V × Finset E) : Decidable (SeedLive σ st) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [Fintype V] (G : Network V E)

/-! ### The states of a scan -/

/-- The cluster explored by the trial of the seed `σ` when the hyperedges of `D` are revealed: the
cluster of the roots of the seed in the residual configuration. -/
noncomputable def trialCluster (ω : E → Bool) (σ : Finset V × Option E) (D : Finset E) :
    Finset V :=
  G.cluster (D.piecewise ⊥ ω) (G.exploreRoots σ.1 σ.2 (D.piecewise ⊥ ω))

/-- Unfolding of `Network.trialCluster`. -/
theorem trialCluster_def (ω : E → Bool) (σ : Finset V × Option E) (D : Finset E) :
    G.trialCluster ω σ D =
      G.cluster (D.piecewise ⊥ ω) (G.exploreRoots σ.1 σ.2 (D.piecewise ⊥ ω)) :=
  rfl

variable [Fintype E]

/-- One trial of a scan in the state `(W, D)`: when the seed is live, its cluster in the residual
configuration is deleted, and the seed and every hyperedge that meets the cluster are revealed. -/
noncomputable def scanStep (ω : E → Bool) (σ : Finset V × Option E) (st : Finset V × Finset E) :
    Finset V × Finset E :=
  if SeedLive σ st then
    (st.1 ∪ G.trialCluster ω σ st.2,
      st.2 ∪ σ.2.toFinset ∪
        ({e | ¬Disjoint (G.members e) (G.trialCluster ω σ st.2)} : Finset E))
  else st

variable {G} in
/-- The deleted vertices after the trial of a live seed. -/
theorem scanStep_fst_of_seedLive {ω : E → Bool} {σ : Finset V × Option E}
    {st : Finset V × Finset E} (h : SeedLive σ st) :
    (G.scanStep ω σ st).1 = st.1 ∪ G.trialCluster ω σ st.2 := by
  rw [scanStep, ite_eq_left h]

variable {G} in
/-- The revealed hyperedges after the trial of a live seed. -/
theorem mem_scanStep_snd_of_seedLive {ω : E → Bool} {σ : Finset V × Option E}
    {st : Finset V × Finset E} (h : SeedLive σ st) {e : E} :
    e ∈ (G.scanStep ω σ st).2 ↔
      e ∈ st.2 ∨ e ∈ σ.2 ∨ ¬Disjoint (G.members e) (G.trialCluster ω σ st.2) := by
  rw [scanStep, ite_eq_left h]
  simp

variable {G} in
/-- The trial of a seed that is not live changes nothing. -/
theorem scanStep_of_not_seedLive {ω : E → Bool} {σ : Finset V × Option E}
    {st : Finset V × Finset E} (h : ¬SeedLive σ st) : G.scanStep ω σ st = st :=
  ite_eq_right h

/-- The state of the scan of the seeds `σs 0, σs 1, …` from the dead hyperedges `D₀` after `k`
trials: the deleted vertices and the revealed hyperedges. -/
noncomputable def scanState (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (ω : E → Bool) :
    ℕ → Finset V × Finset E
  | 0 => (∅, D₀)
  | k + 1 => G.scanStep ω (σs k) (scanState σs D₀ ω k)

variable (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (ω : E → Bool)

/-- The scan starts with no deleted vertex and the dead hyperedges revealed. -/
@[simp]
theorem scanState_zero : G.scanState σs D₀ ω 0 = (∅, D₀) :=
  rfl

/-- The state after one more trial. -/
theorem scanState_succ (k : ℕ) :
    G.scanState σs D₀ ω (k + 1) = G.scanStep ω (σs k) (G.scanState σs D₀ ω k) :=
  rfl

/-- The deleted vertices grow along the scan. -/
theorem scanState_fst_mono : Monotone fun k => (G.scanState σs D₀ ω k).1 :=
  monotone_nat_of_le_succ fun k => by
    by_cases h : SeedLive (σs k) (G.scanState σs D₀ ω k)
    · rw [scanState_succ, scanStep_fst_of_seedLive h]
      exact subset_union_left
    · rw [scanState_succ, scanStep_of_not_seedLive h]

/-- The revealed hyperedges grow along the scan. -/
theorem scanState_snd_mono : Monotone fun k => (G.scanState σs D₀ ω k).2 :=
  monotone_nat_of_le_succ fun k => by
    by_cases h : SeedLive (σs k) (G.scanState σs D₀ ω k)
    · exact fun e he => (mem_scanStep_snd_of_seedLive h).2 (.inl he)
    · rw [scanState_succ, scanStep_of_not_seedLive h]

/-- The dead hyperedges are revealed. -/
theorem subset_scanState_snd (k : ℕ) : D₀ ⊆ (G.scanState σs D₀ ω k).2 :=
  G.scanState_snd_mono σs D₀ ω (Nat.zero_le k)

/-- Every hyperedge that meets a deleted vertex is revealed. -/
theorem not_disjoint_subset_scanState (k : ℕ) {e : E}
    (he : ¬Disjoint (G.members e) (G.scanState σs D₀ ω k).1) :
    e ∈ (G.scanState σs D₀ ω k).2 := by
  induction k with
  | zero => simp at he
  | succ k ih =>
    by_cases h : SeedLive (σs k) (G.scanState σs D₀ ω k)
    · rw [scanState_succ, scanStep_fst_of_seedLive h, disjoint_union_right, not_and_or] at he
      exact (mem_scanStep_snd_of_seedLive h).2 (he.imp ih .inr)
    · rw [scanState_succ, scanStep_of_not_seedLive h] at he ⊢
      exact ih he

/-! ### A scan reads only what it reveals -/

section Congr

variable {G σs D₀ ω}

/-- **A trial reads only what it reveals**: two configurations that agree on the hyperedges
revealed after a live trial give the trial the same roots, the same cluster and the same open
hyperedges in the residual configuration. -/
theorem trial_congr {ω' : E → Bool} {σ : Finset V × Option E} {st : Finset V × Finset E}
    (hσ : SeedLive σ st) (h : ∀ e ∈ (G.scanStep ω σ st).2, ω e = ω' e) :
    G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω') =
        G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω) ∧
      G.trialCluster ω' σ st.2 = G.trialCluster ω σ st.2 ∧
      G.openCluster (st.2.piecewise ⊥ ω') (G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω')) =
        G.openCluster (st.2.piecewise ⊥ ω) (G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω)) := by
  have hx : ∀ e ∈ (G.scanStep ω σ st).2, st.2.piecewise ⊥ ω' e = st.2.piecewise ⊥ ω e :=
    fun e he => by rw [piecewise_bot_apply, piecewise_bot_apply, h e he]
  have hroots : G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω') =
      G.exploreRoots σ.1 σ.2 (st.2.piecewise ⊥ ω) :=
    G.exploreRoots_congr fun z hz => hx z ((mem_scanStep_snd_of_seedLive hσ).2 (.inr (.inl hz)))
  have hmeet : ∀ e, ¬Disjoint (G.members e) (G.trialCluster ω σ st.2) →
      st.2.piecewise ⊥ ω' e = st.2.piecewise ⊥ ω e := fun e he =>
    hx e ((mem_scanStep_snd_of_seedLive hσ).2 (.inr (.inr he)))
  rw [trialCluster_def, hroots]
  exact ⟨rfl, cluster_eq_of_forall_not_disjoint hmeet, openCluster_eq_of_forall_not_disjoint hmeet⟩

/-- **The scan reads only what it reveals**: a configuration that agrees with `ω` on the
hyperedges revealed after `k` trials on `ω` has the same states of the scan up to the trial `k`. -/
theorem scanState_eq_of_eqOn {ω' : E → Bool} {k : ℕ}
    (h : ∀ e ∈ (G.scanState σs D₀ ω k).2, ω e = ω' e) {j : ℕ} (hjk : j ≤ k) :
    G.scanState σs D₀ ω' j = G.scanState σs D₀ ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scanState_succ, scanState_succ, ih (Nat.le_of_succ_le hjk)]
    by_cases hσ : SeedLive (σs j) (G.scanState σs D₀ ω j)
    · simp only [scanStep,
        (trial_congr hσ fun e he => h e (G.scanState_snd_mono σs D₀ ω hjk he)).2.1]
    · rw [scanStep_of_not_seedLive hσ, scanStep_of_not_seedLive hσ]

end Congr

/-! ### Residual clusters -/

variable {G σs D₀ ω}

/-- **A revealed open hyperedge is deleted**: a revealed hyperedge that is open and not dead has
all its members among the deleted vertices. -/
theorem members_subset_scanState {k : ℕ} {e : E} (he : e ∈ (G.scanState σs D₀ ω k).2)
    (ho : D₀.piecewise ⊥ ω e = true) : G.members e ⊆ (G.scanState σs D₀ ω k).1 := by
  obtain ⟨hω, he₀⟩ := piecewise_bot_eq_true.1 ho
  induction k with
  | zero => exact absurd he he₀
  | succ k ih =>
    by_cases h : SeedLive (σs k) (G.scanState σs D₀ ω k)
    · rw [scanState_succ, scanStep_fst_of_seedLive h]
      by_cases hek : e ∈ (G.scanState σs D₀ ω k).2
      · exact (ih hek).trans subset_union_left
      -- a hyperedge revealed by this trial is open in the residual configuration
      have ho' := piecewise_bot_eq_true.2 ⟨hω, hek⟩
      refine Subset.trans ?_ subset_union_right
      rcases ((mem_scanStep_snd_of_seedLive h).1 he).resolve_left hek with hz | hd
      · refine Subset.trans ?_ (G.subset_cluster _ _)
        rw [Option.mem_def.1 hz, G.exploreRoots_some_of_true ho']
        exact subset_union_right
      · exact G.members_subset_cluster ho' hd
    · rw [scanState_succ, scanStep_of_not_seedLive h] at he ⊢
      exact ih he

variable {x : E → Bool} {k : ℕ}

/-- The deleted vertices miss the cluster of every root set off them, at every configuration below
`ω`. -/
theorem disjoint_cluster_scanState (hx : x ≤ ω) {U : Finset V}
    (hU : Disjoint U (G.scanState σs D₀ ω k).1) :
    Disjoint (G.cluster (D₀.piecewise ⊥ x) U) (G.scanState σs D₀ ω k).1 :=
  G.disjoint_cluster_of_forall (fun _ he hd => members_subset_scanState
    (G.not_disjoint_subset_scanState σs D₀ ω k hd)
      (Bool.le_iff_imp.1 (piecewise_bot_mono D₀ hx _) he)) hU

/-- Off the deleted vertices the residual configuration of a scan is the starting one: they agree
on every hyperedge that meets the cluster of a root set off the deleted vertices. -/
theorem piecewise_scanState_eq (hx : x ≤ ω) {U : Finset V}
    (hU : Disjoint U (G.scanState σs D₀ ω k).1) {e : E}
    (he : ¬Disjoint (G.members e) (G.cluster (D₀.piecewise ⊥ x) U)) :
    (G.scanState σs D₀ ω k).2.piecewise ⊥ x e = D₀.piecewise ⊥ x e := by
  refine le_antisymm (piecewise_bot_anti (G.subset_scanState_snd σs D₀ ω k) x e)
    (Bool.le_iff_imp.2 fun ho => piecewise_bot_eq_true.2 ⟨(piecewise_bot_eq_true.1 ho).1,
      fun heD => ?_⟩)
  obtain ⟨v, hv, hvU⟩ := not_disjoint_iff.1 he
  exact disjoint_left.1 (disjoint_cluster_scanState hx hU) hvU
    (members_subset_scanState heD (Bool.le_iff_imp.1 (piecewise_bot_mono D₀ hx e) ho) hv)

/-- **Residual clusters**: off the deleted vertices, the clusters in the residual configuration of a
scan are those of the starting configuration, at every `x ≤ ω`. -/
theorem cluster_scanState (hx : x ≤ ω) {U : Finset V}
    (hU : Disjoint U (G.scanState σs D₀ ω k).1) :
    G.cluster ((G.scanState σs D₀ ω k).2.piecewise ⊥ x) U = G.cluster (D₀.piecewise ⊥ x) U :=
  cluster_eq_of_forall_not_disjoint fun _ => piecewise_scanState_eq hx hU

/-- The masses of the residual clusters off the deleted vertices. -/
theorem clusterMass_scanState (hx : x ≤ ω) {U : Finset V}
    (hU : Disjoint U (G.scanState σs D₀ ω k).1) (w : V → ℝ) (ν : E → ℝ) :
    G.clusterMass w ν ((G.scanState σs D₀ ω k).2.piecewise ⊥ x) U =
      G.clusterMass w ν (D₀.piecewise ⊥ x) U :=
  clusterMass_eq_of_forall_not_disjoint w ν fun _ => piecewise_scanState_eq hx hU

variable {σ : Finset V × Option E}

/-- The roots of a live seed avoid the deleted vertices, in every configuration. -/
theorem disjoint_exploreRoots_of_seedLive (hσ : SeedLive σ (G.scanState σs D₀ ω k))
    (x : E → Bool) : Disjoint (G.exploreRoots σ.1 σ.2 x) (G.scanState σs D₀ ω k).1 := by
  rcases hz : σ.2 with _ | z
  · exact hσ.1
  · have hd : Disjoint (G.members z) (G.scanState σs D₀ ω k).1 := not_not.1 fun hd =>
      hσ.2 z hz (G.not_disjoint_subset_scanState σs D₀ ω k hd)
    simp only [exploreRoots]
    split_ifs
    exacts [disjoint_union_left.2 ⟨hσ.1, hd⟩, hσ.1]

/-- A live seed has the same roots in the residual configuration as in the starting one. -/
theorem exploreRoots_scanState_of_seedLive (hσ : SeedLive σ (G.scanState σs D₀ ω k))
    (x : E → Bool) :
    G.exploreRoots σ.1 σ.2 ((G.scanState σs D₀ ω k).2.piecewise ⊥ x) =
      G.exploreRoots σ.1 σ.2 (D₀.piecewise ⊥ x) :=
  G.exploreRoots_congr fun z hz => by
    simp [hσ.2 z hz, mt (@G.subset_scanState_snd _ _ _ _ _ _ σs D₀ ω k z)
      (hσ.2 z hz)]

/-- **A live seed is explored as in the whole network**: at every configuration `x ≤ ω` it has the
same cluster in the residual configuration of its trial as in `D₀.piecewise ⊥ x`. -/
theorem cluster_scanState_of_seedLive (hx : x ≤ ω) (hσ : SeedLive σ (G.scanState σs D₀ ω k)) :
    G.cluster ((G.scanState σs D₀ ω k).2.piecewise ⊥ x)
        (G.exploreRoots σ.1 σ.2 ((G.scanState σs D₀ ω k).2.piecewise ⊥ x)) =
      G.cluster (D₀.piecewise ⊥ x) (G.exploreRoots σ.1 σ.2 (D₀.piecewise ⊥ x)) := by
  rw [exploreRoots_scanState_of_seedLive hσ,
    cluster_scanState hx (disjoint_exploreRoots_of_seedLive hσ _)]

/-- **A live seed is explored as in the whole network**, for the mass of its cluster. -/
theorem clusterMass_scanState_of_seedLive (hx : x ≤ ω)
    (hσ : SeedLive σ (G.scanState σs D₀ ω k)) (w : V → ℝ) (ν : E → ℝ) :
    G.clusterMass w ν ((G.scanState σs D₀ ω k).2.piecewise ⊥ x)
        (G.exploreRoots σ.1 σ.2 ((G.scanState σs D₀ ω k).2.piecewise ⊥ x)) =
      G.clusterMass w ν (D₀.piecewise ⊥ x) (G.exploreRoots σ.1 σ.2 (D₀.piecewise ⊥ x)) := by
  rw [exploreRoots_scanState_of_seedLive hσ,
    clusterMass_scanState hx (disjoint_exploreRoots_of_seedLive hσ _)]

/-! ### Scans of hyperedge seeds -/

section EdgeSeeds

variable (G)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The roots of the first `t` seeds `(U, z)` of a scan in the configuration `ω`, the members of
open seeds `z` included. -/
def seedRoots (σs : ℕ → Finset V × Option E) (ω : E → Bool) (t : ℕ) : Finset V :=
  (range t).biUnion fun k => G.exploreRoots (σs k).1 (σs k).2 ω

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Unfolding of `Network.seedRoots`. -/
theorem seedRoots_def (σs : ℕ → Finset V × Option E) (ω : E → Bool) (t : ℕ) :
    G.seedRoots σs ω t = (range t).biUnion fun k => G.exploreRoots (σs k).1 (σs k).2 ω :=
  rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The roots of one more seed. -/
theorem seedRoots_succ (σs : ℕ → Finset V × Option E) (ω : E → Bool) (t : ℕ) :
    G.seedRoots σs ω (t + 1) = G.seedRoots σs ω t ∪ G.exploreRoots (σs t).1 (σs t).2 ω := by
  rw [seedRoots, seedRoots, range_add_one, biUnion_insert, union_comm]

/-- **The state of a scan of hyperedge seeds.** For seeds `(∅, z)` from the dead hyperedges `D₀`,
with `ω₀ = D₀.piecewise ⊥ ω`, after `t` trials the deleted vertices are the cluster in `ω₀` of
the roots of the first `t` seeds, and the revealed hyperedges are `D₀`, the first `t` seeds and
the hyperedges that meet the deleted vertices. -/
theorem scanState_of_fst_eq_empty {σs : ℕ → Finset V × Option E} (hσ : ∀ k, (σs k).1 = ∅)
    (D₀ : Finset E) (ω : E → Bool) (t : ℕ) :
    G.scanState σs D₀ ω t =
      (G.cluster (D₀.piecewise ⊥ ω) (G.seedRoots σs (D₀.piecewise ⊥ ω) t),
        D₀ ∪ (range t).biUnion (fun k => (σs k).2.toFinset) ∪
          ({e | ¬Disjoint (G.members e)
            (G.cluster (D₀.piecewise ⊥ ω) (G.seedRoots σs (D₀.piecewise ⊥ ω) t))} : Finset E)) := by
  induction t with
  | zero => simp [seedRoots_def]
  | succ t ih =>
    set ω₀ := D₀.piecewise ⊥ ω
    have hW : (G.scanState σs D₀ ω t).1 = G.cluster ω₀ (G.seedRoots σs ω₀ t) := by rw [ih]
    have hD : ∀ e, e ∈ (G.scanState σs D₀ ω t).2 ↔ e ∈ D₀ ∨ (∃ k < t, e ∈ (σs k).2) ∨
        ¬Disjoint (G.members e) (G.cluster ω₀ (G.seedRoots σs ω₀ t)) := fun e => by
      rw [ih]; simp
    rw [seedRoots_succ, cluster_union, ← hW]
    by_cases h : SeedLive (σs t) (G.scanState σs D₀ ω t)
    · have hT : G.trialCluster ω (σs t) (G.scanState σs D₀ ω t).2 =
          G.cluster ω₀ (G.exploreRoots (σs t).1 (σs t).2 ω₀) :=
        cluster_scanState_of_seedLive le_rfl h
      refine Prod.ext (by rw [scanState_succ, scanStep_fst_of_seedLive h, hT])
        (Finset.ext fun e => ?_)
      rw [scanState_succ, mem_scanStep_snd_of_seedLive h, hD, hT, hW]
      simp only [mem_union, mem_biUnion, mem_range, Option.mem_toFinset, mem_filter, mem_univ,
        true_and, disjoint_union_right, not_and_or, Nat.lt_succ_iff_lt_or_eq, or_and_right,
        exists_or, exists_eq_left, or_assoc, or_left_comm, or_comm]
    · -- the hyperedge of a seed that is not live is revealed, so its roots are deleted
      obtain ⟨z, hz, hzD⟩ : ∃ z ∈ (σs t).2, z ∈ (G.scanState σs D₀ ω t).2 := by
        simpa [seedLive_iff, hσ t] using h
      have hR : G.exploreRoots (σs t).1 (σs t).2 ω₀ ⊆ (G.scanState σs D₀ ω t).1 := by
        rw [hσ t, Option.mem_def.1 hz, exploreRoots]
        split_ifs with ho
        · simpa using members_subset_scanState hzD ho
        · exact empty_subset _
      have hC : (G.scanState σs D₀ ω t).1 ∪ G.cluster ω₀ (G.exploreRoots (σs t).1 (σs t).2 ω₀) =
          (G.scanState σs D₀ ω t).1 := by
        rw [hW] at hR ⊢
        exact union_eq_left.2 (G.cluster_subset_cluster hR)
      rw [scanState_succ, scanStep_of_not_seedLive h, hC]
      refine Prod.ext rfl (Finset.ext fun e => ?_)
      have hze : e ∈ (σs t).2 → e ∈ (G.scanState σs D₀ ω t).2 := fun he => by
        obtain rfl : z = e := Option.some.inj ((Option.mem_def.1 hz).symm.trans he)
        exact hzD
      rw [hD, hW] at *
      simp only [mem_union, mem_biUnion, mem_range, Option.mem_toFinset, mem_filter, mem_univ,
        true_and, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
      exact ⟨fun h => h.elim (fun h => .inl (.inl h)) fun h => h.imp (fun h => .inr (.inl h)) id,
        fun h => h.elim (fun h => h.elim .inl fun h => h.elim (fun h => .inr (.inl h)) hze)
          fun h => .inr (.inr h)⟩

/-- **Live hyperedge seeds.** In a scan of hyperedge seeds, the seed of the trial `t` is live when
its hyperedge, if any, is neither dead nor an earlier seed and does not meet the cluster of the
roots of the earlier seeds. -/
theorem seedLive_of_fst_eq_empty_iff {σs : ℕ → Finset V × Option E} (hσ : ∀ k, (σs k).1 = ∅)
    (D₀ : Finset E) (ω : E → Bool) (t : ℕ) :
    SeedLive (σs t) (G.scanState σs D₀ ω t) ↔
      ∀ z ∈ (σs t).2, z ∉ D₀ ∧ (∀ k < t, z ∉ (σs k).2) ∧
        Disjoint (G.members z)
          (G.cluster (D₀.piecewise ⊥ ω) (G.seedRoots σs (D₀.piecewise ⊥ ω) t)) := by
  rw [G.scanState_of_fst_eq_empty hσ D₀ ω t, seedLive_iff]
  simp only [hσ t, disjoint_empty_left, true_and, mem_union, mem_biUnion, mem_range,
    Option.mem_toFinset, mem_filter, mem_univ, not_or, not_exists, not_and, not_not, and_assoc]

/-- **A live hyperedge seed is explored as in the whole network**: the case of
`Network.clusterMass_scanState_of_seedLive` for seeds without vertices. -/
theorem clusterMass_residual_eq {σs : ℕ → Finset V × Option E} (hσ : ∀ k, (σs k).1 = ∅)
    {D₀ : Finset E} {ω x : E → Bool} (hx : x ≤ ω) {t : ℕ}
    (hlive : SeedLive (σs t) (G.scanState σs D₀ ω t)) (w : V → ℝ) (ν : E → ℝ) :
    G.clusterMass w ν ((G.scanState σs D₀ ω t).2.piecewise ⊥ x)
        (G.exploreRoots ∅ (σs t).2 ((G.scanState σs D₀ ω t).2.piecewise ⊥ x)) =
      G.clusterMass w ν (D₀.piecewise ⊥ x) (G.exploreRoots ∅ (σs t).2 (D₀.piecewise ⊥ x)) := by
  simpa only [hσ t] using clusterMass_scanState_of_seedLive hx hlive w ν

end EdgeSeeds

end Percolation.Network
