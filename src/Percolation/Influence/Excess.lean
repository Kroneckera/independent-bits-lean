/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.Influence.ClusterMass

/-!
# The excess mass `G_s`

Outline: `GUIDE.md` §11.2. Sources: the thinned-arm influence bound, §3 (the insertion increment),
and the logarithmic gain for influences, §1 (the representation of `G_s` through atoms).

Give the vertices the masses `w ≥ 0` and the hyperedges the masses `ν ≥ 0`. The excess
`G_s = ∑_C (mass C - s)₊` (`Network.excessMass`) over the clusters, for `s ≥ 0`, is at most the
total mass (`Network.excessMass_le`) and equals `∑_z m_z (Y_z - s)₊ / Y_z`, the sum over the atoms
(`Network.excessMass_eq_sum_atomMass`).

**Insertion.** Opening the hyperedge `i` merges the clusters that meet it, with the mass of `i`
(`Network.clusterMass_update_true_members`). A sum over the clusters `C` of terms that depend only
on `C` and on the states of the hyperedges that meet `C` changes by the term of the merged cluster
minus the terms of the clusters that were merged (`Network.coordDeriv_sum_cluster`, and
`Network.coordDeriv_clusterSum` for a function of the mass). Hence opening `i` increases `G_s` by at
least `s (k_{i,s} - 1)₊`, where `k_{i,s}` counts the clusters of mass at least `s` that meet `i`
(`Network.mul_contacts_sub_one_le_coordDeriv`), and `G_s` grows with the configuration
(`Network.excessMass_mono`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)
  {w : V → ℝ} {ν : E → ℝ} {s : ℝ}

/-- **`G_s` is at most the total mass**, for nonnegative masses and `s ≥ 0`. -/
theorem excessMass_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (hs : 0 ≤ s) (ω : E → Bool) :
    G.excessMass w ν s ω ≤ ∑ v, w v + ∑ e, ν e :=
  calc G.excessMass w ν s ω
      ≤ ∑ C ∈ univ.image (fun v => G.cluster ω {v}), G.clusterMass w ν ω C :=
        sum_le_sum fun C _ => max_le (sub_le_self _ hs) (G.clusterMass_nonneg hw hν ω C)
    _ = G.clusterMass w ν ω univ := G.sum_clusterMass_image ω univ
    _ ≤ ∑ v, w v + ∑ e, ν e :=
        add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hw v)
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hν e)

/-- **`G_s` through the atoms**: `G_s = ∑_z m_z (Y_z - s)₊ / Y_z` for `s ≥ 0`, the sum over the
vertices and the hyperedges with their masses `m_z`. -/
theorem excessMass_eq_sum_atomMass (hs : 0 ≤ s) (ω : E → Bool) :
    G.excessMass w ν s ω =
      ∑ z, Sum.elim w ν z * (max (G.atomMass w ν ω z - s) 0 / G.atomMass w ν ω z) := by
  rw [← G.sum_clusterMass_mul_eq_sum_atomMass (h := fun y => max (y - s) 0 / y) (by simp) ω]
  refine sum_congr rfl fun C _ => ?_
  rcases eq_or_ne (G.clusterMass w ν ω C) 0 with h | h
  · simp [h, hs]
  · exact (mul_div_cancel₀ _ h).symm

/-! ### Insertion of a hyperedge -/

variable [DecidableEq E]

/-- **The merged cluster.** Opening a hyperedge `i` with members merges the clusters that meet it:
the mass of the new cluster is the mass of `i` plus the masses of those clusters. -/
theorem clusterMass_update_true_members {i : E} (hi : (G.members i).Nonempty) (ω : E → Bool) :
    G.clusterMass w ν (Function.update ω i true) (G.members i) =
      ν i + ∑ C ∈ G.adjClusters ω i, G.clusterMass w ν (Function.update ω i false) C := by
  obtain ⟨x, hx⟩ := hi
  have hopen : G.openCluster (Function.update ω i true) (G.members i) =
      insert i (G.openCluster (Function.update ω i false) (G.members i)) := by
    ext e
    simp only [mem_insert, mem_openCluster, cluster_update_members]
    rcases eq_or_ne e i with rfl | hei
    · simpa using not_disjoint_iff.2 ⟨x, hx, G.subset_cluster ω _ hx⟩
    · simp only [Function.update_of_ne hei, hei, false_or]
  rw [adjClusters_def, sum_clusterMass_image, clusterMass_def, clusterMass_def, hopen,
    sum_insert (by simp), cluster_update_members, cluster_update_members]
  ring

omit [Fintype E] in
/-- **Sums over the clusters on insertion.** Let `F ω U` depend only on the cluster of `U` and on
the states of the hyperedges that meet it, with `F ω ∅ = 0`. Opening `i` adds to `∑_C F ω C` the
term of the merged cluster and removes those of the clusters that meet `i`. -/
theorem coordDeriv_sum_cluster {F : (E → Bool) → Finset V → ℝ} (h0 : ∀ ω, F ω ∅ = 0)
    (hcl : ∀ ω U, F ω (G.cluster ω U) = F ω U)
    (hF : ∀ ω ω' U, (∀ e, ¬Disjoint (G.members e) (G.cluster ω U) → ω' e = ω e) →
      F ω' U = F ω U) (ω : E → Bool) (i : E) :
    coordDeriv (fun ω => ∑ C ∈ univ.image (fun v => G.cluster ω {v}), F ω C) i ω =
      F (Function.update ω i true) (G.members i) -
        ∑ C ∈ G.adjClusters ω i, F (Function.update ω i false) C := by
  -- a hyperedge that does not meet a cluster does not change its term
  have hup : ∀ (ω : E → Bool) (U : Finset V) (b : Bool), Disjoint (G.members i) (G.cluster ω U) →
      F (Function.update ω i b) U = F ω U := fun ω U b hd =>
    hF _ _ _ fun e he => Function.update_of_ne (by rintro rfl; exact he hd) _ _
  rw [coordDeriv_apply]
  rcases (G.members i).eq_empty_or_nonempty with hi | hi
  · have hd : ∀ U : Finset V, Disjoint (G.members i) U := fun U => hi ▸ disjoint_empty_left U
    simp only [cluster_update_of_disjoint (hd _), hup ω _ _ (hd _), adjClusters_def, hi, h0,
      image_empty, sum_empty, sub_self]
  set ω₀ := Function.update ω i false
  have hω₁ : Function.update ω i true = Function.update ω₀ i true := by simp [ω₀]
  rw [hω₁]
  set ω₁ := Function.update ω₀ i true
  -- the vertices split into the merged cluster `K` and the vertices off `K`
  set K := G.cluster ω₀ (G.members i)
  have hK : G.cluster ω₁ (G.members i) = K := G.cluster_update_members ω₀ i true
  have hoff : ∀ v ∈ Kᶜ, Disjoint (G.members i) (G.cluster ω₀ {v}) := fun v hv =>
    G.disjoint_cluster_comm.1 (disjoint_singleton_left.2 (mem_compl.1 hv))
  have himage : ∀ f : V → Finset V, univ.image f = K.image f ∪ Kᶜ.image f := fun f => by
    rw [← image_union, union_compl]
  -- a cluster rooted off `K` does not lie in `K`
  have hdisj : ∀ ω' : E → Bool, (∀ v ∈ Kᶜ, G.cluster ω' {v} = G.cluster ω₀ {v}) → ∀ S,
      (∀ C ∈ S, C ⊆ K) → Disjoint S (Kᶜ.image fun v => G.cluster ω' {v}) := fun ω' h S hS =>
    disjoint_left.2 fun C hC hC' => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hC'
      exact mem_compl.1 hv (hS _ hC (G.subset_cluster ω' {v} (mem_singleton_self v)))
  -- at `ω₀` the clusters inside `K` are those that meet `i`
  have h₀ : K.image (fun v => G.cluster ω₀ {v}) = G.adjClusters ω i := by
    refine subset_antisymm (image_subset_iff.2 fun v hv => ?_)
      (image_subset_image (G.subset_cluster ω₀ _))
    obtain ⟨u, hu, huv⟩ := mem_cluster.1 hv
    exact mem_image.2 ⟨u, hu, (G.cluster_singleton_eq (mem_cluster_singleton.2 huv)).symm⟩
  have h₀K : ∀ C ∈ G.adjClusters ω i, C ⊆ K := fun C hC => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hC
    exact G.cluster_mono_right ω₀ (singleton_subset_iff.2 hu)
  -- at `ω₁` the only cluster inside `K` is `K`
  have h₁ : K.image (fun v => G.cluster ω₁ {v}) = {K} := by
    refine eq_singleton_iff_nonempty_unique_mem.2 ⟨(hi.mono (G.subset_cluster ω₀ _)).image _,
      forall_mem_image.2 fun v hv => ?_⟩
    obtain ⟨u, hu, huv⟩ := mem_cluster.1 (hK.symm ▸ hv)
    rw [G.cluster_singleton_eq (mem_cluster_singleton.2 huv),
      ← G.cluster_members_eq_of_mem (by simp [ω₁]) hu, hK]
  have hcl' : ∀ v ∈ Kᶜ, G.cluster ω₁ {v} = G.cluster ω₀ {v} := fun v hv =>
    cluster_update_of_disjoint (hoff v hv) true
  have hsum : ∑ C ∈ Kᶜ.image (fun v => G.cluster ω₁ {v}), F ω₁ C =
      ∑ C ∈ Kᶜ.image (fun v => G.cluster ω₀ {v}), F ω₀ C := by
    rw [image_congr hcl']
    refine sum_congr rfl (forall_mem_image.2 fun v hv => ?_)
    exact hup ω₀ _ _ (by rw [cluster_cluster]; exact hoff v hv)
  rw [himage, himage, sum_union (hdisj ω₁ hcl' _ (by simp [h₁])),
    sum_union (hdisj ω₀ (fun _ _ => rfl) _ (by rwa [h₀])), h₀, h₁, sum_singleton, hsum, ← hK, hcl]
  ring

/-- **The increment of a sum over the clusters**, for a function `φ` of the mass with `φ 0 = 0`:
opening `i` adds the term of the merged cluster and removes those of the clusters that meet `i`. -/
theorem coordDeriv_clusterSum {φ : ℝ → ℝ} (h0 : φ 0 = 0) (ω : E → Bool) (i : E) :
    coordDeriv (G.clusterSum w ν φ) i ω =
      φ (G.clusterMass w ν (Function.update ω i true) (G.members i)) -
        ∑ C ∈ G.adjClusters ω i, φ (G.clusterMass w ν (Function.update ω i false) C) :=
  G.coordDeriv_sum_cluster (F := fun ω U => φ (G.clusterMass w ν ω U)) (fun _ => by simpa)
    (fun _ _ => by simp) (fun _ _ _ h => by
      simp only [clusterMass_eq_of_forall_not_disjoint _ _ h]) ω i

/-- **The arithmetic of merging**: for nonnegative masses `μ j` with total at most `M`, `k` of them
at least `r`, `∑ (μ j - r)₊ + r (k - 1)₊ ≤ (M - r)₊`. -/
theorem sum_max_sub_add_mul_card_sub_one_le {ι : Type*} (A : Finset ι) {μ : ι → ℝ} {M r : ℝ}
    (hμ : ∀ j ∈ A, 0 ≤ μ j) (hM : ∑ j ∈ A, μ j ≤ M) :
    ∑ j ∈ A, max (μ j - r) 0 + r * ((#{j ∈ A | r ≤ μ j} - 1 : ℕ) : ℝ) ≤ max (M - r) 0 := by
  have hsum : ∑ j ∈ A, max (μ j - r) 0 = ∑ j ∈ A with r ≤ μ j, μ j - r * #{j ∈ A | r ≤ μ j} := by
    rw [← sum_filter_of_ne (p := fun j => r ≤ μ j) fun j _ h => ?_,
      sum_congr rfl fun j hj => max_eq_left (sub_nonneg.2 (mem_filter.1 hj).2), sum_sub_distrib,
      sum_const, nsmul_eq_mul, mul_comm r]
    by_contra hlt
    exact h (max_eq_right (sub_nonpos.2 (not_le.1 hlt).le))
  have hle : ∑ j ∈ A with r ≤ μ j, μ j ≤ M :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hμ j hj).trans hM
  rcases Nat.eq_zero_or_pos #{j ∈ A | r ≤ μ j} with h0 | hpos
  · simp [hsum, card_eq_zero.1 h0]
  · rw [hsum, Nat.cast_pred hpos]
    exact le_max_of_le_left (by linarith)

/-- **The insertion increment**: for nonnegative masses and `s ≥ 0`, opening the hyperedge `i`
increases `G_s` by at least `s (k_{i,s} - 1)₊`. -/
theorem mul_contacts_sub_one_le_coordDeriv (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (hs : 0 ≤ s)
    (ω : E → Bool) (i : E) :
    s * ((G.contacts w ν s ω i - 1 : ℕ) : ℝ) ≤ coordDeriv (G.excessMass w ν s) i ω := by
  have h := sum_max_sub_add_mul_card_sub_one_le (G.adjClusters ω i)
    (fun C _ => G.clusterMass_nonneg hw hν (Function.update ω i false) C) (r := s)
    (M := G.clusterMass w ν (Function.update ω i true) (G.members i)) (by
      rcases (G.members i).eq_empty_or_nonempty with hi | hi
      · simp [adjClusters_def, hi]
      · rw [G.clusterMass_update_true_members hi]
        exact le_add_of_nonneg_left (hν i))
  have hd := G.coordDeriv_clusterSum (w := w) (ν := ν) (φ := fun y => max (y - s) 0) (by simpa) ω i
  exact (le_sub_iff_add_le'.2 h).trans_eq hd.symm

omit [DecidableEq E] in
/-- **`G_s` grows with the configuration**, for nonnegative masses and `s ≥ 0`. -/
theorem excessMass_mono (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (hs : 0 ≤ s) :
    Monotone (G.excessMass w ν s) := by
  classical
  refine monotone_of_le_update fun x i => ?_
  cases hb : x i with
  | true => rw [← hb, Function.update_eq_self]
  | false =>
    have h := (mul_nonneg hs (Nat.cast_nonneg _)).trans
      (G.mul_contacts_sub_one_le_coordDeriv hw hν hs x i)
    rwa [coordDeriv_apply, ← hb, Function.update_eq_self, sub_nonneg] at h

/-- **Two large clusters at `i`**: if at least two clusters of mass at least `s` meet `i`, opening
`i` increases `G_s` by at least `s`. -/
theorem le_coordDeriv_of_two_le_contacts (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) (hs : 0 ≤ s)
    {ω : E → Bool} {i : E} (h : 2 ≤ G.contacts w ν s ω i) :
    s ≤ coordDeriv (G.excessMass w ν s) i ω :=
  (le_mul_of_one_le_right hs (by exact_mod_cast Nat.le_sub_one_of_lt h)).trans
    (G.mul_contacts_sub_one_le_coordDeriv hw hν hs ω i)

end Percolation.Network
