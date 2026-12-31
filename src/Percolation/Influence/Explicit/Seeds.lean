/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Jensen
public import BernoulliCube.OpenBits
public import BernoulliCube.ZeroCovariance
public import Percolation.Influence.Explicit.Contacts

/-!
# Deleting the clusters of random seeds

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Give the two terminals `x`, `y` the mass `m` (`terminalMass`) and every hyperedge the mass `1`, and
open the hyperedges, at most `m` of them, with the probability `0.4985 ≤ u ≤ 1 / 2`. Let
`b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`. For a scale `s = 16 ^ j`, `j ≥ 2 b`, and `0 < T < m`, let `J_i` say
that at least two clusters of mass at least `s` meet `i` once `i` is closed, and that inserting `i`
gives a cluster of mass at most `T`. Then (`Network.sum_bernProb_contacts_le_seedDeletion`)
`∑ᵢ P_u(J_i) ≤ 525 m √(T / b) / s + 23`.

Select every hyperedge as a seed independently with the probability `1 - e ^ (-1 / T)`, and the two
terminals. In the network `G.attach σ x`, where `x` joins every selected hyperedge, the cluster `W`
of `{x, y}` is the union of the clusters of the seeds. The residual network
`(G.attach σ x).residual W` is fresh given `W` (`Network.bernExp_cluster_fresh`) and has no
terminal; its clusters are the clusters of `G` without a seed.

* `Network.two_le_contacts_residual_attach`: on `J_i`, with `i` closed and no seed among the open
  hyperedges of the merged cluster, `i` keeps its two large contacts in the residual network;
* `BernoulliCube.exp_neg_one_le_bernProb_forall_false`: that happens with probability at least
  `e ^ (-1)` over the seeds, since the merged cluster has at most `T` open hyperedges;
* `Network.bernExp_clusterSum_sq_residual_attach_le`: the residual network has `E Q ≤ m T / e`, by
  `y e ^ (-y / T) ≤ T / e` (`BernoulliCube.bernProb_forall_false_mul_card_le`);
* the contact bound on the residual network (`Network.sum_bernExp_contacts_sub_one_le_sqrt`),
  averaged over the seeds and the explored clusters with Jensen's inequality for `√·`
  (`BernoulliCube.bernExp_sqrt_le_sqrt`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Functions of the residual network -/

/-- The contacts in a residual network do not read the deleted hyperedges. -/
theorem contacts_residual_avoid (W : Finset V) (w : V → ℝ) (ν : E → ℝ) (s : ℝ)
    (ω : E → Bool) (i : E) :
    (G.residual W).contacts w ν s (G.avoid W ω) i = (G.residual W).contacts w ν s ω i := by
  have hkey : G.avoid W (Function.update (G.avoid W ω) i false) =
      G.avoid W (Function.update ω i false) := by
    funext e
    by_cases he : e = i
    · subst he
      simp [avoid_apply]
    · simp only [avoid_apply, Function.update_of_ne he]
      cases ω e <;> cases decide (Disjoint (G.members e) W) <;> simp
  rw [contacts_def, contacts_def, adjClusters_def, adjClusters_def]
  simp only [cluster_residual, clusterMass_residual, hkey]

omit [DecidableEq E] in
/-- A sum over the clusters of a residual network does not read the deleted hyperedges. -/
theorem clusterSum_residual_avoid (W : Finset V) (w : V → ℝ) (ν : E → ℝ) (φ : ℝ → ℝ)
    (ω : E → Bool) :
    (G.residual W).clusterSum w ν φ (G.avoid W ω) = (G.residual W).clusterSum w ν φ ω := by
  have hA : G.avoid W (G.avoid W ω) = G.avoid W ω := by
    funext e
    simp [avoid_apply]
  simp only [clusterSum_def, cluster_residual, clusterMass_residual, hA]

/-! ### The seeds -/

omit [DecidableEq E] in
/-- **Away from the seeds nothing changes.** If the cluster of `U` in `G` contains neither `x` nor
`y`, and none of its open hyperedges is a seed, then `U` has the same cluster, with the same open
hyperedges, in the residual network after the deletion of the cluster of `{x, y}` in
`G.attach σ x`. -/
private theorem residual_attach_eq {σ ω : E → Bool} {x y : V} {U : Finset V}
    (hx : x ∉ G.cluster ω U) (hy : y ∉ G.cluster ω U)
    (hσ : ∀ e ∈ G.openCluster ω U, σ e = false) :
    ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).cluster ω U = G.cluster ω U ∧
      ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).openCluster ω U =
        G.openCluster ω U := by
  -- an open hyperedge of `G.attach σ x` at the cluster of `U` is not a seed
  have hm : ∀ e, ω e = true → ¬Disjoint ((G.attach σ x).members e) (G.cluster ω U) →
      (G.attach σ x).members e = G.members e := fun e he hd => by
    obtain ⟨v, hv, hvC⟩ := not_disjoint_iff.1 hd
    have hv' : v ∈ G.members e := by
      rw [attach_members] at hv
      split_ifs at hv
      exacts [(mem_insert.1 hv).resolve_left fun h => hx (h ▸ hvC), hv]
    exact G.attach_members_of_eq_false
      (hσ e (mem_openCluster.2 ⟨he, not_disjoint_iff.2 ⟨v, hv', hvC⟩⟩)) x
  have hsub : ∀ e, ω e = true → ¬Disjoint ((G.attach σ x).members e) (G.cluster ω U) →
      (G.attach σ x).members e ⊆ G.cluster ω U := fun e he hd => by
    have h := hm e he hd
    rw [h] at hd ⊢
    exact G.members_subset_cluster he hd
  -- so the cluster of the seeds misses it
  have hW := (G.attach σ x).disjoint_cluster_of_forall (U := {x, y}) hsub (by simp [hx, hy])
  have key : ∀ e, ω e = true ∧ ¬Disjoint (G.members e) (G.cluster ω U) ∨
      ω e = true ∧ ¬Disjoint (((G.attach σ x).residual
        ((G.attach σ x).cluster ω {x, y})).members e) (G.cluster ω U) → ω e = true ∧ ω e = true ∧
          ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).members e = G.members e := by
    rintro e (⟨he, hd⟩ | ⟨he, hd⟩)
    · have hd' : ¬Disjoint ((G.attach σ x).members e) (G.cluster ω U) :=
        fun h => hd (h.mono_left (G.members_subset_attach σ x e))
      rw [residual_members, ite_eq_left (hW.symm.mono_left (hsub e he hd')), hm e he hd']
      exact ⟨he, he, rfl⟩
    · rw [residual_members] at hd ⊢
      split_ifs at hd ⊢ with h
      · exact ⟨he, he, hm e he hd⟩
      · exact absurd (disjoint_empty_left _) hd
  exact ⟨cluster_eq_of_forall_members key, openCluster_eq_of_forall_members key⟩

/-- **A contact pair survives the deletion of the seed clusters.** Let `i` be closed, with two
contacts of mass at least `s` for the masses `terminalMass x y m ≥ 0`, and let inserting `i` give
a cluster of mass at most `T < m` none of whose open hyperedges is a seed. Then `i` keeps two
contacts of mass at least `s` in the residual network after the deletion of the cluster of
`{x, y}` in `G.attach σ x`, for the masses `0` on the vertices. -/
theorem two_le_contacts_residual_attach {x y : V} {m s T : ℝ} (hTm : T < m)
    (hm : 0 ≤ m) {σ ω : E → Bool} {i : E} (hi : ω i = false)
    (h2 : 2 ≤ G.contacts (terminalMass x y m) 1 s ω i)
    (hT : G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T)
    (hσ : ∀ e ∈ G.openCluster (Function.update ω i true) (G.members i), σ e = false) :
    2 ≤ ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).contacts 0 1 s ω i := by
  set ω₁ := Function.update ω i true
  have hupd : Function.update ω i false = ω := by rw [← hi, Function.update_eq_self]
  have hle : ω ≤ ω₁ := le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩
  have hterm := terminalMass_nonneg (x := x) (y := y) hm
  -- the merged cluster contains neither terminal
  have hM : ∀ t, terminalMass x y m t = m → t ∉ G.cluster ω₁ (G.members i) := fun t ht hmem =>
    absurd ((G.le_clusterMass_of_mem (ν := 1) hterm (fun _ => zero_le_one) hmem).trans hT)
      (by rw [ht]; exact hTm.not_ge)
  have hx := hM x (by simp [terminalMass])
  have hy := hM y (by simp [terminalMass])
  -- so the clusters of the members of `i` do not change
  have hv : ∀ v ∈ G.members i, G.cluster ω {v} ⊆ G.cluster ω₁ (G.members i) := fun v hv =>
    (G.cluster_mono hle {v}).trans (G.cluster_mono_right ω₁ (singleton_subset_iff.2 hv))
  have key := fun v (hvi : v ∈ G.members i) => G.residual_attach_eq (σ := σ) (ω := ω) (U := {v})
    (fun h => hx (hv v hvi h)) (fun h => hy (hv v hvi h)) fun e he => hσ e (by
      obtain ⟨ho, hd⟩ := mem_openCluster.1 he
      exact mem_openCluster.2 ⟨Bool.le_iff_imp.1 (hle e) ho, fun h => hd (h.mono_right (hv v hvi))⟩)
  set H := (G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})
  have hmem : H.members i = G.members i := by
    rcases (G.members i).eq_empty_or_nonempty with h0 | ⟨u, hu⟩
    · simp [contacts_def, adjClusters_def, h0] at h2
    have hσi : σ i = false := hσ i (mem_openCluster.2 ⟨by simp [ω₁], not_disjoint_iff.2
      ⟨u, hu, G.subset_cluster _ _ hu⟩⟩)
    rw [residual_members, G.attach_members_of_eq_false hσi, ite_eq_left]
    refine disjoint_comm.1 (((G.attach σ x).disjoint_cluster_of_forall (U := {x, y})
      (W := G.cluster ω₁ (G.members i)) (fun e he hd => ?_) (by simp [hx, hy])).mono_right
        (G.subset_cluster _ _))
    obtain ⟨v, hve, hvC⟩ := not_disjoint_iff.1 hd
    have hve' : v ∈ G.members e := by
      rw [attach_members] at hve
      split_ifs at hve
      exacts [(mem_insert.1 hve).resolve_left fun h => hx (h ▸ hvC), hve]
    have ho := Bool.le_iff_imp.1 (hle e) he
    have hd' : ¬Disjoint (G.members e) (G.cluster ω₁ (G.members i)) :=
      not_disjoint_iff.2 ⟨v, hve', hvC⟩
    rw [G.attach_members_of_eq_false (hσ e (mem_openCluster.2 ⟨ho, hd'⟩))]
    exact G.members_subset_cluster ho hd'
  -- off the terminals the masses are the numbers of open hyperedges
  have hmass : ∀ v ∈ G.members i, H.clusterMass 0 1 ω {v} =
      G.clusterMass (terminalMass x y m) 1 ω {v} := fun v hvi => by
    rw [clusterMass_def, clusterMass_def, (key v hvi).1, (key v hvi).2]
    refine congrArg (· + _) (sum_congr rfl fun t ht => ?_)
    have h := hv v hvi ht
    rw [Pi.zero_apply, terminalMass, ite_eq_right]
    rintro (rfl | rfl)
    exacts [hx h, hy h]
  have hadj : H.adjClusters ω i = G.adjClusters ω i := by
    rw [adjClusters_def, adjClusters_def, hupd, hmem]
    exact image_congr fun v hvi => (key v hvi).1
  rw [contacts_def, hupd, hadj]
  rw [contacts_def, hupd] at h2
  refine h2.trans_eq (congrArg card (filter_congr fun C hC => ?_))
  rw [adjClusters_def, hupd] at hC
  obtain ⟨v, hvi, rfl⟩ := mem_image.1 hC
  rw [clusterMass_cluster, ← hmass v hvi, ← (key v hvi).1, clusterMass_cluster]

/-- The event `J_i` does not read the state of `i`. -/
private theorem update_mem_contacts_clusterMass_iff (w : V → ℝ) (s T : ℝ) (i : E) (ω : E → Bool)
    (b : Bool) : Function.update ω i b ∈ {ω : E → Bool | 2 ≤ G.contacts w 1 s ω i ∧
      G.clusterMass w 1 (Function.update ω i true) (G.members i) ≤ T} ↔
    ω ∈ {ω : E → Bool | 2 ≤ G.contacts w 1 s ω i ∧
      G.clusterMass w 1 (Function.update ω i true) (G.members i) ≤ T} := by
  have h : G.contacts w 1 s (Function.update ω i b) i = G.contacts w 1 s ω i :=
    G.dependsOn_contacts w 1 s i fun j hj => Function.update_of_ne hj b ω
  simp only [Set.mem_ofPred_eq, h, Function.update_idem]

omit [DecidableEq E] in
/-- A merged cluster of mass at most `T` has at most `T` open hyperedges, for nonnegative vertex
masses and unit hyperedge masses. -/
theorem card_openCluster_le_of_clusterMass_le {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {T : ℝ}
    {ω : E → Bool} {U : Finset V} (h : G.clusterMass w 1 ω U ≤ T) :
    (#(G.openCluster ω U) : ℝ) ≤ T := by
  rw [clusterMass_def] at h
  have h0 : 0 ≤ ∑ v ∈ G.cluster ω U, w v := Finset.sum_nonneg fun v _ => hw v
  have h1 : ∑ e ∈ G.openCluster ω U, (1 : E → ℝ) e = (#(G.openCluster ω U) : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **The seeds, step 1**: the probability of `J_i` is at most `2 e` times the
expected number of contacts in excess in the residual network. -/
theorem sum_bernProb_le_two_mul_exp_mul (x y : V) {m s T u : ℝ} (hT : 0 < T)
    (hTm : T < m) (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) :
    ∑ i, bernProb (fun _ => u)
        {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
          G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T} ≤
      2 * Real.exp 1 * bernExp (fun _ => 1 - Real.exp (-T⁻¹)) (fun σ =>
        bernExp (fun _ => u) (fun ω => ∑ i,
          ((((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).contacts 0 1 s ω i - 1 :
            ℕ) : ℝ))) := by
  have hmpos : 0 < m := hT.trans hTm
  have hw : ∀ v, 0 ≤ terminalMass x y m v := terminalMass_nonneg hmpos.le
  have hθ : IsBias (fun _ : E => 1 - Real.exp (-T⁻¹)) := fun _ =>
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp [hT.le])), sub_le_self _ (Real.exp_pos _).le⟩
  have hub : IsBias (fun _ : E => u) := fun _ => ⟨hu, by linarith⟩
  have key : ∀ i, bernProb (fun _ => u)
      {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
        G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T} ≤
      2 * Real.exp 1 * bernExp (fun _ => u) (fun ω => bernExp (fun _ => 1 - Real.exp (-T⁻¹))
        (fun σ => ((((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).contacts 0 1 s
          ω i - 1 : ℕ) : ℝ))) := by
    intro i
    refine (bernProb_le_two_mul_bernProb_false_inter hub hu' fun ω b =>
      G.update_mem_contacts_clusterMass_iff _ s T i ω b).trans ?_
    rw [mul_assoc]
    gcongr
    rw [bernProb_def, ← bernExp_const_mul]
    refine bernExp_mono hub fun ω => ?_
    by_cases hω : ω ∈ {ω | ω i = false} ∩ {ω | 2 ≤ G.contacts (terminalMass x y m) 1 s ω i ∧
        G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T}
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      obtain ⟨hi, h2, hTi⟩ := hω
      have hP := exp_neg_one_le_bernProb_forall_false hT
        (G.card_openCluster_le_of_clusterMass_le hw hTi)
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp 1 * bernProb (fun _ => 1 - Real.exp (-T⁻¹))
            {σ | ∀ e ∈ G.openCluster (Function.update ω i true) (G.members i), σ e = false} := by
          gcongr
        _ ≤ _ := by
          gcongr
          rw [bernProb_def]
          refine bernExp_mono hθ fun σ => ?_
          by_cases hσ : σ ∈
              {σ | ∀ e ∈ G.openCluster (Function.update ω i true) (G.members i), σ e = false}
          · rw [Set.indicator_of_mem hσ, Pi.one_apply]
            have h2' := G.two_le_contacts_residual_attach hTm hmpos.le hi h2 hTi hσ
            have : 1 ≤ (((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).contacts
                0 1 s ω i - 1 : ℕ) := by omega
            exact_mod_cast this
          · rw [Set.indicator_of_notMem hσ]
            positivity
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_pos 1).le (bernExp_nonneg hθ fun _ => by positivity)
  calc _ ≤ ∑ i, 2 * Real.exp 1 * bernExp (fun _ => u) (fun ω =>
        bernExp (fun _ => 1 - Real.exp (-T⁻¹)) (fun σ => ((((G.attach σ x).residual
          ((G.attach σ x).cluster ω {x, y})).contacts 0 1 s ω i - 1 : ℕ) : ℝ))) :=
        sum_le_sum fun i _ => key i
    _ = _ := by
      rw [← mul_sum, ← bernExp_finset_sum, bernExp_comm]
      congr 1
      refine bernExp_congr _ fun σ => ?_
      rw [← bernExp_finset_sum]

/-- Jensen's inequality for `√·` in the form used here:
`E (k √(c f) + d) ≤ k √(c E f) + d` for `f ≥ 0`. -/
private theorem bernExp_mul_sqrt_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : IsBias p) {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (d : ℝ) : bernExp p (fun ω => k * √(c * f ω) + d) ≤ k * √(c * bernExp p f) + d := by
  have h := bernExp_sqrt_le_sqrt hp fun ω => mul_nonneg hc (hf ω)
  rw [bernExp_const_mul] at h
  rw [bernExp_add, bernExp_const, bernExp_const_mul]
  gcongr

/-- **The seeds, step 2**: for fixed seeds, the contact bound on the fresh residual network,
averaged over the cluster of the seeds with Jensen's inequality. -/
theorem bernExp_sum_contacts_residual_attach_le (σ : E → Bool) (x y : V) {m j : ℕ} {u : ℝ}
    (hE : Fintype.card E ≤ m) (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hj : 2 * Nat.log (2 ^ 32) m ≤ j)
    (hu : 0.4985 ≤ u) (hu' : u ≤ 1 / 2) :
    bernExp (fun _ => u) (fun ω => ∑ i,
        ((((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).contacts 0 1 (16 ^ j) ω i -
          1 : ℕ) : ℝ)) ≤
      158 / 16 ^ j * √(m / Nat.log (2 ^ 32) m * bernExp (fun _ => u) (fun ω =>
        ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).clusterSum 0 1 (· ^ 2) ω)) +
          4.2 := by
  have hub : IsBias (fun _ : E => u) := fun _ => ⟨by linarith, by linarith⟩
  -- the residual network is fresh given the cluster of the seeds
  rw [(G.attach σ x).bernExp_residual_fresh (fun _ => u) {x, y}
    (fun W ω => ∑ i, ((((G.attach σ x).residual W).contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ))
    fun W ω => by simp only [contacts_residual_avoid],
    (G.attach σ x).bernExp_residual_fresh (fun _ => u) {x, y}
    (fun W ω => ((G.attach σ x).residual W).clusterSum 0 1 (· ^ 2) ω)
    fun W ω => clusterSum_residual_avoid _ W 0 1 _ ω]
  refine (bernExp_mono hub fun ω => ?_).trans (bernExp_mul_sqrt_add_le hub (fun ω =>
    bernExp_nonneg hub fun ω' => clusterSum_nonneg _ 0 1 sq_nonneg ω') (by positivity)
      (by positivity) _)
  rw [bernExp_finset_sum]
  refine (sum_bernExp_contacts_sub_one_le_sqrt _ hE hb hj hu hu').trans_eq ?_
  rw [mul_div_right_comm, mul_div_right_comm (m : ℝ)]

/-- In the residual network after the deletion of the seed clusters, the cluster of an open
hyperedge `e` is the cluster of `e` in `G` when none of its open hyperedges is a seed, and is
empty otherwise. Hence its mass is at most `#(openCluster ω (members e))`, and `0` unless no open
hyperedge of that cluster is a seed. -/
theorem atomMass_residual_attach_le (σ ω : E → Bool) (x y : V) (e : E) :
    ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).atomMass 0 1 ω (.inr e) ≤
      if ∀ f ∈ G.openCluster ω (G.members e), σ f = false then
        (#(G.openCluster ω (G.members e)) : ℝ) else 0 := by
  have h0 : 0 ≤ if ∀ f ∈ G.openCluster ω (G.members e), σ f = false then
      (#(G.openCluster ω (G.members e)) : ℝ) else 0 := by split_ifs <;> positivity
  rw [atomMass_inr]
  by_cases hω : ω e = true
  swap
  · rwa [ite_eq_right hω]
  rw [ite_eq_left hω, residual_members]
  by_cases hd : Disjoint ((G.attach σ x).members e) ((G.attach σ x).cluster ω {x, y})
  swap
  · rwa [ite_eq_right hd, clusterMass_empty]
  have hxW := (G.attach σ x).subset_cluster ω {x, y} (mem_insert_self x {y})
  have hyW := (G.attach σ x).subset_cluster ω {x, y} (mem_insert_of_mem (mem_singleton_self y))
  have hσe : σ e = false := by
    by_contra h
    exact disjoint_left.1 hd (G.mem_attach_members_of_eq_true (by simpa using h) x) hxW
  -- the cluster of `e` in `G` misses the cluster of the seeds, so none of its hyperedges is one
  have hC : Disjoint (G.cluster ω (G.members e)) ((G.attach σ x).cluster ω {x, y}) :=
    G.disjoint_cluster_of_forall (fun g hg h => (G.members_subset_attach σ x g).trans
      ((G.attach σ x).members_subset_cluster hg fun h' =>
        h (h'.mono_left (G.members_subset_attach σ x g))))
      (hd.mono_left (G.members_subset_attach σ x e))
  have hseed : ∀ f ∈ G.openCluster ω (G.members e), σ f = false := fun f hf => by
    obtain ⟨hfo, hfd⟩ := mem_openCluster.1 hf
    by_contra h
    have hf := (G.attach σ x).members_subset_cluster hfo (not_disjoint_iff.2
      ⟨x, G.mem_attach_members_of_eq_true (by simpa using h) x, hxW⟩)
    exact hfd (hC.symm.mono_left ((G.members_subset_attach σ x f).trans hf))
  rw [ite_eq_left hd, G.attach_members_of_eq_false hσe, clusterMass_zero_one, ite_eq_left hseed,
    (G.residual_attach_eq (disjoint_right.1 hC hxW) (disjoint_right.1 hC hyW) hseed).2]

/-- **The seeds, step 3**: the residual network has `E Q ≤ m T / e`, averaged over the
seeds. -/
theorem bernExp_clusterSum_sq_residual_attach_le (x y : V) {m : ℕ} (hE : Fintype.card E ≤ m)
    {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    bernExp (fun _ => 1 - Real.exp (-T⁻¹)) (fun σ => bernExp (fun _ => u) (fun ω =>
        ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).clusterSum 0 1 (· ^ 2) ω)) ≤
      m * (T / Real.exp 1) := by
  have hθ : IsBias (fun _ : E => 1 - Real.exp (-T⁻¹)) := fun _ =>
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp [hT.le])), sub_le_self _ (Real.exp_pos _).le⟩
  have hub : IsBias (fun _ : E => u) := fun _ => ⟨hu, hu'⟩
  rw [bernExp_comm]
  calc _ ≤ bernExp (fun _ => u) (fun _ => (Fintype.card E : ℝ) * (T / Real.exp 1)) :=
        bernExp_mono hub fun ω => ?_
    _ = Fintype.card E * (T / Real.exp 1) := bernExp_const _ _
    _ ≤ m * (T / Real.exp 1) := by gcongr
  have hQ : ∀ σ,
      ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).clusterSum 0 1 (· ^ 2) ω =
        ∑ e, ((G.attach σ x).residual ((G.attach σ x).cluster ω {x, y})).atomMass 0 1 ω (.inr e) :=
    fun σ => by
      rw [clusterSum_sq_eq_sum_atomMass, Fintype.sum_sum_type]
      simp
  rw [bernExp_congr _ hQ, bernExp_finset_sum]
  calc _ ≤ ∑ e : E, bernExp (fun _ => 1 - Real.exp (-T⁻¹)) (fun σ =>
        if ∀ f ∈ G.openCluster ω (G.members e), σ f = false then
          (#(G.openCluster ω (G.members e)) : ℝ) else 0) :=
        sum_le_sum fun e _ => bernExp_mono hθ fun σ => G.atomMass_residual_attach_le σ ω x y e
    _ ≤ ∑ _e : E, T / Real.exp 1 := sum_le_sum fun e _ => by
        rw [show (fun σ : E → Bool => if ∀ f ∈ G.openCluster ω (G.members e), σ f = false then
            (#(G.openCluster ω (G.members e)) : ℝ) else 0) =
            {σ : E → Bool | ∀ f ∈ G.openCluster ω (G.members e), σ f = false}.indicator
              fun _ => (#(G.openCluster ω (G.members e)) : ℝ) from funext fun σ => by
            simp only [Set.indicator_apply, Set.mem_ofPred_eq],
          bernExp_indicator_const, mul_comm]
        exact bernProb_forall_false_mul_card_le hT _
    _ = Fintype.card E * (T / Real.exp 1) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The final arithmetic: `2 e · 158 / √e ≤ 525` and `8.4 e ≤ 23`. -/
private theorem two_mul_exp_mul_le {m b s T : ℝ} (hm : 0 ≤ m) (hs : 0 < s) :
    2 * Real.exp 1 * (158 / s * √(m / b * (m * (T / Real.exp 1))) + 4.2) ≤
      525 * m * √(T / b) / s + 23 := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(Real.exp 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (Real.exp_pos 1)
  have hr2 : Real.exp 1 = r ^ 2 := by rw [hr, Real.sq_sqrt (Real.exp_pos 1).le]
  have he := Real.exp_one_lt_d9
  rw [hr2] at he
  have hr' : r ≤ 1.65 := by nlinarith
  have hsq : √(m / b * (m * (T / r ^ 2))) = m * √(T / b) / r := by
    rw [show m / b * (m * (T / r ^ 2)) = (m / r) ^ 2 * (T / b) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hr2, hsq]
  have ha : 0 ≤ m * √(T / b) / s := by positivity
  calc _ = 316 * r * (m * √(T / b) / s) + 8.4 * r ^ 2 := by
        field_simp
        ring
    _ ≤ 316 * 1.65 * (m * √(T / b) / s) + 23 := by gcongr; linarith
    _ ≤ 525 * (m * √(T / b) / s) + 23 := by gcongr; norm_num
    _ = _ := by ring

/-- **Deleting the clusters of random seeds.** With the masses `m` at the terminals `x`, `y` and `1`
on at most `m` hyperedges, all open with the probability `0.4985 ≤ u ≤ 1 / 2`,
`b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8`, a scale `s = 16 ^ j`, `j ≥ 2 b`, and `0 < T < m`, the hyperedges
with two contacts of mass at least `s` whose insertion gives a cluster of mass at most `T` have
total probability at most `525 m √(T / b) / s + 23`. -/
theorem sum_bernProb_contacts_le_seedDeletion (x y : V) {m j : ℕ} {T u : ℝ}
    (hE : Fintype.card E ≤ m) (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hj : 2 * Nat.log (2 ^ 32) m ≤ j)
    (hT : 0 < T) (hTm : T < m) (hu : 0.4985 ≤ u) (hu' : u ≤ 1 / 2) :
    ∑ i, bernProb (fun _ => u)
        {ω | 2 ≤ G.contacts (terminalMass x y m) 1 (16 ^ j) ω i ∧
          G.clusterMass (terminalMass x y m) 1 (Function.update ω i true) (G.members i) ≤ T} ≤
      525 * m * √(T / Nat.log (2 ^ 32) m) / 16 ^ j + 23 := by
  have hu0 : 0 ≤ u := le_trans (by norm_num) hu
  have hθ : IsBias (fun _ : E => 1 - Real.exp (-T⁻¹)) := fun _ =>
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (by simp [hT.le])), sub_le_self _ (Real.exp_pos _).le⟩
  have hub : IsBias (fun _ : E => u) := fun _ => ⟨hu0, by linarith⟩
  -- average over the seeds, with Jensen's inequality
  have h := (bernExp_mono hθ fun σ => G.bernExp_sum_contacts_residual_attach_le σ x y hE hb hj
    hu hu').trans (bernExp_mul_sqrt_add_le hθ (fun σ => bernExp_nonneg hub fun ω =>
      clusterSum_nonneg _ 0 1 sq_nonneg ω) (by positivity) (by positivity) _)
  refine (G.sum_bernProb_le_two_mul_exp_mul x y hT hTm hu0 hu').trans
    (le_trans ?_ (two_mul_exp_mul_le (Nat.cast_nonneg m) (by positivity : (0 : ℝ) < 16 ^ j)))
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
  gcongr
  exact G.bernExp_clusterSum_sq_residual_attach_le x y hE hT hu0 (by linarith)

end Percolation.Network
