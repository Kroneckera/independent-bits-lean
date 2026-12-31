/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Excess
public import BernoulliCube.Variance
public import Percolation.Network.FreshExterior

/-!
# The variance of the excess mass

Outline: `GUIDE.md` §11.2.

For masses `w` of the vertices and `ν` of the hyperedges, `Var G_s ≤ E ∑_C (mass C) ^ 2` for the
excess `G_s = ∑_C (mass C - s)₊` (`Network.bernExp_sq_excessMass_sub_le`). Over the atoms `z`,
`G_s = ∑_z m_z f_z` with `f_z = (Y_z - s)₊ / Y_z`. Deleting the cluster `K` of the roots of `z`
leaves a configuration fresh for `f_z`, and the loss `G_s - G_s(ω - K)` is at most the mass of `K`,
so `f_z (G_s - G_s(ω - K)) ≤ Y_z`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)

/-- **`Q` through the atoms**: `∑_C (mass C) ^ 2 = ∑_z m_z Y_z`, the sum over the vertices and the
hyperedges with their masses `m_z` and the masses `Y_z` of their clusters. -/
theorem clusterSum_sq_eq_sum_atomMass (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) :
    G.clusterSum w ν (· ^ 2) ω = ∑ z, Sum.elim w ν z * G.atomMass w ν ω z := by
  simpa only [sq] using G.sum_clusterMass_mul_eq_sum_atomMass (h := fun y : ℝ => y) rfl ω

/-! ### Atoms, hits and shares -/

/-- The root set of an atom: `{v}` for a vertex `v`, the members of a hyperedge. -/
private def atomRoot : V ⊕ E → Finset V := Sum.elim (fun v : V => ({v} : Finset V)) G.members

/-- The gate of an atom: a vertex is always open, a hyperedge is open when it is. -/
private def atomGate (ω : E → Bool) : V ⊕ E → Bool := Sum.elim (fun _ : V => true) ω

/-- The atom `z'` is hit by the cluster `K`: it is open and one of its roots lies in `K`. -/
private def atomHit (K : Finset V) (ω : E → Bool) (z' : V ⊕ E) : Bool :=
  atomGate ω z' && decide (¬Disjoint (atomRoot G z') K)

/-- The weighted hits of the cluster `K`: the sum of the masses of the atoms that it hits. -/
private noncomputable def hitSum (w : V → ℝ) (ν : E → ℝ) (K : Finset V) (ω : E → Bool) : ℝ :=
  ∑ z', Sum.elim w ν z' * (if atomHit G K ω z' = true then 1 else 0)

/-- The share `(y - s)₊ / y` of an atom of mass `y`. -/
private noncomputable def atomShare (s y : ℝ) : ℝ := max (y - s) 0 / y

/-- The function of the cluster `W` and the configuration, whose value at the cluster of the roots
of `z` is the share of `z`; it reads only the hyperedges that meet `W`. -/
private noncomputable def phiFresh (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (z : V ⊕ E) (W : Finset V)
    (ω : E → Bool) : ℝ :=
  if atomHit G W ω z = true then atomShare s (G.hitSum w ν W ω) else 0

omit [Fintype V] [DecidableEq V] [Fintype E] in
private theorem sumElim_nonneg {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) (z : V ⊕ E) : 0 ≤ Sum.elim w ν z := by
  rcases z with v | e
  exacts [hw v, hν e]

private theorem atomShare_nonneg {s y : ℝ} (hy : 0 ≤ y) : 0 ≤ atomShare s y :=
  div_nonneg (le_max_right _ _) hy

private theorem atomShare_le_one {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) : atomShare s y ≤ 1 :=
  div_le_one_of_le₀ (max_le (by linarith) hy) hy

private theorem atomShare_zero (s : ℝ) : atomShare s 0 = 0 :=
  div_zero _

private theorem atomMass_eq_ite (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) (z : V ⊕ E) :
    G.atomMass w ν ω z =
      if atomGate ω z = true then G.clusterMass w ν ω (atomRoot G z) else 0 := by
  rcases z with v | e
  · simp [atomGate, atomRoot]
  · by_cases h : ω e = true <;> simp [atomMass_inr, atomGate, atomRoot, h]

/-- Deleting the cluster of `B` leaves the mass of an atom whose roots miss that cluster. -/
private theorem atomMass_avoid_eq (w : V → ℝ) (ν : E → ℝ) {ω : E → Bool} {B : Finset V}
    {z : V ⊕ E} (h : Disjoint (atomRoot G z) (G.cluster ω B)) :
    G.atomMass w ν (G.avoid (G.cluster ω B) ω) z = G.atomMass w ν ω z := by
  have hc : G.clusterMass w ν (G.avoid (G.cluster ω B) ω) (atomRoot G z) =
      G.clusterMass w ν ω (atomRoot G z) := by
    refine clusterMass_eq_of_forall_not_disjoint (G := G) w ν fun e he => ?_
    by_cases ho : ω e = true
    · have hd : Disjoint (G.members e) (G.cluster ω B) :=
        Disjoint.mono_left (G.members_subset_cluster ho he) ((G.disjoint_cluster_iff).2 h)
      simp [avoid_apply, ho, hd]
    · simp [avoid_apply, ho]
  have hg : atomGate (G.avoid (G.cluster ω B) ω) z = atomGate ω z := by
    cases z with
    | inl v => rfl
    | inr e =>
      have hd : Disjoint (G.members e) (G.cluster ω B) := h
      simp [atomGate, avoid_apply, hd]
  rw [atomMass_eq_ite, atomMass_eq_ite, hg, hc]

private theorem atomShare_sub_avoid_le (w : V → ℝ) (ν : E → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {s : ℝ} (hs : 0 ≤ s) (ω : E → Bool) (B : Finset V) (z' : V ⊕ E) :
    atomShare s (G.atomMass w ν ω z') -
        atomShare s (G.atomMass w ν (G.avoid (G.cluster ω B) ω) z') ≤
      if atomHit G (G.cluster ω B) ω z' = true then 1 else 0 := by
  split_ifs with h
  · exact (sub_le_self _ (atomShare_nonneg (G.atomMass_nonneg hw hν _ _))).trans
      (atomShare_le_one hs (G.atomMass_nonneg hw hν _ _))
  refine sub_nonpos.2 ?_
  by_cases hg : atomGate ω z' = true
  · by_cases hd : Disjoint (atomRoot G z') (G.cluster ω B)
    · simp only [G.atomMass_avoid_eq w ν hd, le_refl]
    · exact absurd (by simp [atomHit, hg, hd]) h
  · have h0 : G.atomMass w ν ω z' = 0 := by rw [atomMass_eq_ite, ite_eq_right hg]
    rw [h0, atomShare_zero]
    exact atomShare_nonneg (G.atomMass_nonneg hw hν _ _)

/-- The weighted hits of a cluster `K = K_B(ω)` sum to the mass of `K`. -/
private theorem hitSum_cluster (w : V → ℝ) (ν : E → ℝ) (ω : E → Bool) (B : Finset V) :
    G.hitSum w ν (G.cluster ω B) ω = G.clusterMass w ν ω (G.cluster ω B) := by
  rw [hitSum, Fintype.sum_sum_type, clusterMass_def]
  congr 1
  · have key : ∀ v : V, Sum.elim w ν (Sum.inl v) *
        (if atomHit G (G.cluster ω B) ω (Sum.inl v) = true then 1 else 0) =
        if v ∈ G.cluster ω B then w v else 0 := by
      intro v
      by_cases hv : v ∈ G.cluster ω B <;>
        simp [atomHit, atomGate, atomRoot, hv, Finset.disjoint_singleton_left]
    rw [cluster_cluster]
    simp only [key, Finset.sum_ite_mem, Finset.univ_inter]
  · rw [openCluster, cluster_cluster, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hω : ω e = true <;> by_cases hd : Disjoint (G.members e) (G.cluster ω B) <;>
      simp [atomHit, atomGate, atomRoot, hω, hd]

/-- The loss of `G_s` from deleting the cluster `K = K_B(ω)` is at most the mass of `K`. -/
private theorem excessMass_sub_avoid_le (w : V → ℝ) (ν : E → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {s : ℝ} (hs : 0 ≤ s) (ω : E → Bool) (B : Finset V) :
    G.excessMass w ν s ω - G.excessMass w ν s (G.avoid (G.cluster ω B) ω) ≤
      G.clusterMass w ν ω (G.cluster ω B) := by
  rw [G.excessMass_eq_sum_atomMass hs ω, G.excessMass_eq_sum_atomMass hs (G.avoid _ ω),
    ← sum_sub_distrib]
  calc _ ≤ ∑ z', Sum.elim w ν z' * (if atomHit G (G.cluster ω B) ω z' = true then 1 else 0) :=
        sum_le_sum fun z' _ => by
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (G.atomShare_sub_avoid_le w ν hw hν hs ω B z')
            (sumElim_nonneg hw hν z')
    _ = G.clusterMass w ν ω (G.cluster ω B) := G.hitSum_cluster w ν ω B

/-- The share of an atom times the mass of the cluster of its root is at most its mass. -/
private theorem atomShare_mul_clusterMass_le {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {s : ℝ} (hs : 0 ≤ s) (ω : E → Bool) (z : V ⊕ E) :
    atomShare s (G.atomMass w ν ω z) * G.clusterMass w ν ω (G.cluster ω (atomRoot G z)) ≤
      G.atomMass w ν ω z := by
  by_cases hg : atomGate ω z = true
  · rw [atomMass_eq_ite, ite_eq_left hg, G.clusterMass_cluster]
    exact mul_le_of_le_one_left (G.clusterMass_nonneg hw hν ω _)
      (atomShare_le_one hs (G.clusterMass_nonneg hw hν ω _))
  · simp [atomMass_eq_ite, hg, atomShare]

/-- The function `phiFresh` reads only the hyperedges that meet `W`. -/
private theorem dependsOn_phiFresh (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (z : V ⊕ E) (W : Finset V) :
    DependsOn (G.phiFresh w ν s z W) (G.readSet ∅ W) := by
  intro ω ω' h
  have hat : ∀ z', atomHit G W ω z' = atomHit G W ω' z' := by
    intro z'
    rcases z' with v | e
    · simp [atomHit, atomGate, atomRoot]
    · by_cases hd : Disjoint (G.members e) W
      · simp [atomHit, atomGate, atomRoot, hd]
      · have he := h e (mem_readSet.2 ⟨Finset.disjoint_empty_right _, hd⟩)
        simp [atomHit, atomGate, atomRoot, he]
  have hsum : G.hitSum w ν W ω = G.hitSum w ν W ω' := by
    unfold hitSum
    simp only [hat]
  unfold phiFresh
  simp only [hat, hsum]

/-- At the cluster of the roots of `z`, `phiFresh` is the share of `z`. -/
private theorem phiFresh_cluster (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (z : V ⊕ E) (ω : E → Bool) :
    G.phiFresh w ν s z (G.cluster ω (atomRoot G z)) ω = atomShare s (G.atomMass w ν ω z) := by
  unfold phiFresh
  by_cases hg : atomGate ω z = true
  · by_cases hd : Disjoint (atomRoot G z) (G.cluster ω (atomRoot G z))
    · have h0 : atomRoot G z = ∅ :=
        Finset.eq_empty_of_forall_notMem fun x hx =>
          Finset.disjoint_left.1 hd hx (G.subset_cluster ω _ hx)
      simp [atomHit, atomMass_eq_ite, hg, h0, clusterMass_def, atomShare]
    · have hh : atomHit G (G.cluster ω (atomRoot G z)) ω z = true := by
        simp [atomHit, hg, hd]
      rw [ite_eq_left hh, G.hitSum_cluster w ν ω, atomMass_eq_ite, ite_eq_left hg,
        G.clusterMass_cluster]
  · have hn : ¬atomHit G (G.cluster ω (atomRoot G z)) ω z = true := by
      simp [atomHit, hg]
    rw [ite_eq_right hn, atomMass_eq_ite, ite_eq_right hg, atomShare_zero]

/-- Deleting a cluster `K_W` leaves the configuration outside `K_W` as it is. -/
private theorem dependsOn_excess_avoid (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (W : Finset V) :
    DependsOn (fun ω => G.excessMass w ν s (G.avoid W ω)) (G.readSet ∅ W)ᶜ := fun ω ω' h => by
  have hav : G.avoid W ω = G.avoid W ω' :=
    G.dependsOn_avoid W fun e he => h e fun hm => (mem_readSet.1 hm).2 he
  simp only [hav]

/-- The covariance of the share of an atom with `G_s` is at most the mean of the share times the
loss of `G_s` from deleting the cluster of the roots of the atom. -/
private theorem bernCov_atomShare_le [DecidableEq E] {p : E → ℝ} (hp : IsBias p)
    {w : V → ℝ} {ν : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {s : ℝ} (hs : 0 ≤ s) (z : V ⊕ E) :
    bernCov p (fun ω => atomShare s (G.atomMass w ν ω z)) (G.excessMass w ν s) ≤
      bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) *
        (G.excessMass w ν s ω - G.excessMass w ν s (G.avoid (G.cluster ω (atomRoot G z)) ω))) := by
  have key := G.bernExp_cluster_strong p ∅ (atomRoot G z) (fun W => G.phiFresh w ν s z W)
    (fun W ω => G.excessMass w ν s (G.avoid W ω))
    (fun W => G.dependsOn_phiFresh w ν s z W) (fun W => G.dependsOn_excess_avoid w ν s W)
  simp only [G.avoid_empty, G.phiFresh_cluster] at key
  have hA : bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) *
      G.excessMass w ν s (G.avoid (G.cluster ω (atomRoot G z)) ω)) ≤
      bernExp p (fun ω => atomShare s (G.atomMass w ν ω z)) * bernExp p (G.excessMass w ν s) := by
    rw [key]
    calc _ ≤ bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) *
            bernExp p (G.excessMass w ν s)) :=
          bernExp_mono hp fun ω => mul_le_mul_of_nonneg_left
            (bernExp_mono hp fun ω' => G.excessMass_mono hw hν hs (G.avoid_le _ ω'))
            (atomShare_nonneg (G.atomMass_nonneg hw hν _ _))
      _ = bernExp p (fun ω => atomShare s (G.atomMass w ν ω z)) *
            bernExp p (G.excessMass w ν s) := by
          simp only [mul_comm _ (bernExp p (G.excessMass w ν s)), bernExp_const_mul]
  have hsplit : bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) * G.excessMass w ν s ω) =
      bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) *
        (G.excessMass w ν s ω - G.excessMass w ν s (G.avoid (G.cluster ω (atomRoot G z)) ω))) +
      bernExp p (fun ω => atomShare s (G.atomMass w ν ω z) *
        G.excessMass w ν s (G.avoid (G.cluster ω (atomRoot G z)) ω)) := by
    rw [← bernExp_add]
    exact bernExp_congr p fun ω => by ring
  simp only [bernCov]
  linarith [hsplit, hA]

/-- **The variance of `G_s` is at most `E Q`**, for nonnegative masses, `s ≥ 0` and every bias:
`Var G_s ≤ E ∑_C (mass C) ^ 2`. -/
theorem bernExp_sq_excessMass_sub_le [DecidableEq E] {p : E → ℝ} (hp : IsBias p)
    {w : V → ℝ} {ν : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {s : ℝ} (hs : 0 ≤ s) :
    bernExp p (fun ω => (G.excessMass w ν s ω - bernExp p (G.excessMass w ν s)) ^ 2) ≤
      bernExp p (G.clusterSum w ν (· ^ 2)) := by
  have hvar : bernExp p (fun ω => (G.excessMass w ν s ω - bernExp p (G.excessMass w ν s)) ^ 2) =
      bernCov p (G.excessMass w ν s) (G.excessMass w ν s) := by
    rw [bernExp_sub_sq_eq, sub_self]
    ring
  have hfun : G.excessMass w ν s =
      fun ω => ∑ z, Sum.elim w ν z * atomShare s (G.atomMass w ν ω z) :=
    funext fun ω => G.excessMass_eq_sum_atomMass hs ω
  have hcov : bernCov p (G.excessMass w ν s) (G.excessMass w ν s) =
      ∑ z, Sum.elim w ν z * bernCov p (fun ω => atomShare s (G.atomMass w ν ω z))
        (G.excessMass w ν s) := by
    nth_rw 1 [hfun]
    simp only [bernCov_finset_sum_left, bernCov_const_mul_left]
  rw [hvar, hcov]
  calc ∑ z, Sum.elim w ν z * bernCov p (fun ω => atomShare s (G.atomMass w ν ω z))
        (G.excessMass w ν s)
      ≤ ∑ z, Sum.elim w ν z * bernExp p (fun ω => G.atomMass w ν ω z) :=
        sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          ((G.bernCov_atomShare_le hp hw hν hs z).trans <| bernExp_mono hp fun ω =>
            (mul_le_mul_of_nonneg_left (G.excessMass_sub_avoid_le w ν hw hν hs ω (atomRoot G z))
              (atomShare_nonneg (G.atomMass_nonneg hw hν ω z))).trans
              (G.atomShare_mul_clusterMass_le hw hν hs ω z))
          (sumElim_nonneg hw hν z)
    _ = bernExp p (fun ω => ∑ z, Sum.elim w ν z * G.atomMass w ν ω z) := by
        simp only [bernExp_finset_sum, bernExp_const_mul]
    _ = bernExp p (G.clusterSum w ν (· ^ 2)) :=
        bernExp_congr p fun ω => (G.clusterSum_sq_eq_sum_atomMass w ν ω).symm

end Percolation.Network
