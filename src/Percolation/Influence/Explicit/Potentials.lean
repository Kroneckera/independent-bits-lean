/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Percolation.Influence.Excess

/-!
# Potentials of the masses of clusters

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Give the vertices masses `w ≥ 0` and the hyperedges masses `ν ≥ 0`, and let `Yₑ` be the mass of the
cluster of the hyperedge `e`.

* `logCount β a y = ⌊log_β (y / a)⌋₊` counts the thresholds `a β ^ k ≤ y`, `k ≥ 1`; it grows with
  `y` and gains one on multiplying `y` by `β` past `a β` (`logCount_add_one_le`).
  `doublingCount s d y = logCount 2 (s / 2) (min y (2 d))` counts the doublings `s 2 ^ k` up to the
  cap `2 d`.
* `Network.edgePotential w ν f ω = ∑ₑ 1[ωₑ] f (Yₑ)` is monotone for a monotone `f ≥ 0`.
* **Opening a hyperedge** `i` merges the clusters that meet it: the merged mass is at least the sum
  of the masses of two of them (`Network.add_clusterMass_le_of_mem_adjClusters`), and each open
  hyperedge of an adjacent cluster `C` moves from the mass of `C` to the merged mass, so
  `D_i (∑ₑ 1[ωₑ] f (Yₑ)) ≥ #(open hyperedges of C) (f (merged mass) - f (mass of C))`
  (`Network.card_mul_sub_le_coordDeriv_edgePotential`).
* **At the fair level** the expectation is at most `#E f (K) / 2` when the masses of the
  clusters are at most `K` (`Network.bernExp_half_edgePotential_le`).
* With terminal masses `m` and unit hyperedge masses, a cluster lighter than `m` has as mass the
  number of its open hyperedges (`Network.card_openCluster_eq_clusterMass`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### Counting thresholds on a logarithmic scale -/

section LogCount

/-- The number `⌊log_β (y / a)⌋₊` of the thresholds `a β ^ k`, `k ≥ 1`, that are at most `y`
(for `y ≥ 0`, `a > 0` and `β > 1`). -/
noncomputable def logCount (β a y : ℝ) : ℕ :=
  ⌊Real.logb β (y / a)⌋₊

/-- Unfolding of `logCount`. -/
theorem logCount_def (β a y : ℝ) : logCount β a y = ⌊Real.logb β (y / a)⌋₊ :=
  rfl

variable {β a y y' : ℝ}

/-- No threshold lies below `0`. -/
@[simp]
theorem logCount_zero (β a : ℝ) : logCount β a 0 = 0 := by
  simp [logCount]

/-- The count grows with `y ≥ 0`. -/
theorem logCount_mono (hβ : 1 < β) (ha : 0 < a) (hy : 0 ≤ y) (h : y ≤ y') :
    logCount β a y ≤ logCount β a y' := by
  rcases hy.eq_or_lt with rfl | hy0
  · rw [logCount_zero]
    exact Nat.zero_le _
  · rw [logCount_def, logCount_def]
    apply Nat.floor_mono
    exact Real.logb_le_logb_of_le hβ (div_pos hy0 ha) (by gcongr)

/-- The count is monotone on `[0, ∞)`. -/
theorem monotoneOn_logCount (hβ : 1 < β) (ha : 0 < a) :
    MonotoneOn (fun y => (logCount β a y : ℝ)) (Set.Ici 0) := fun _ hy _ _ h =>
  Nat.cast_le.2 (logCount_mono hβ ha hy h)

/-- **One more threshold**: multiplying by `β` and passing `a β` adds a threshold. -/
theorem logCount_add_one_le (hβ : 1 < β) (ha : 0 < a) (hy : 0 ≤ y) (h : β * y ≤ y')
    (h' : a * β ≤ y') : logCount β a y + 1 ≤ logCount β a y' := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβy : β ≤ y' / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact h'
  have hlog1 : 1 ≤ Real.logb β (y' / a) := by
    calc (1 : ℝ) = Real.logb β β := (Real.logb_self_eq_one hβ).symm
      _ ≤ Real.logb β (y' / a) := Real.logb_le_logb_of_le hβ hβ0 hβy
  by_cases hay : a ≤ y
  · have hy0 : 0 < y := ha.trans_le hay
    have hL : 0 ≤ Real.logb β (y / a) := Real.logb_nonneg hβ ((one_le_div ha).2 hay)
    have hmul : β * (y / a) ≤ y' / a := by
      rw [← mul_div_assoc]
      gcongr
    have hlog : 1 + Real.logb β (y / a) ≤ Real.logb β (y' / a) := by
      have h2 := Real.logb_le_logb_of_le hβ (mul_pos hβ0 (div_pos hy0 ha)) hmul
      rw [Real.logb_mul hβ0.ne' (div_pos hy0 ha).ne', Real.logb_self_eq_one hβ] at h2
      exact h2
    rw [logCount_def, logCount_def]
    calc ⌊Real.logb β (y / a)⌋₊ + 1 = ⌊Real.logb β (y / a) + 1⌋₊ :=
          (Nat.floor_add_one hL).symm
      _ ≤ ⌊Real.logb β (y' / a)⌋₊ := Nat.floor_mono (by linarith)
  · rw [not_le] at hay
    have h0 : logCount β a y = 0 := by
      rcases hy.eq_or_lt with rfl | hy0
      · exact logCount_zero β a
      · rw [logCount_def]
        apply Nat.floor_of_nonpos
        exact (Real.logb_neg hβ (div_pos hy0 ha) ((div_lt_one ha).2 hay)).le
    rw [h0, zero_add, logCount_def]
    exact Nat.le_floor (by rwa [Nat.cast_one])

/-- A positive count needs the first threshold `a β`. -/
theorem mul_le_of_logCount_pos (hβ : 1 < β) (ha : 0 < a) (hy : 0 ≤ y)
    (h : 0 < logCount β a y) : a * β ≤ y := by
  by_contra hlt
  rw [not_le] at hlt
  rcases hy.eq_or_lt with rfl | hy0
  · rw [logCount_zero] at h
    exact lt_irrefl _ h
  · have hr : y / a < β := by
      rw [div_lt_iff₀ ha, mul_comm]
      exact hlt
    have hL : Real.logb β (y / a) < 1 :=
      calc Real.logb β (y / a) < Real.logb β β := Real.logb_lt_logb hβ (div_pos hy0 ha) hr
        _ = 1 := Real.logb_self_eq_one hβ
    have h0 : logCount β a y = 0 := by
      rw [logCount_def]
      exact Nat.floor_eq_zero.2 hL
    omega

/-- The count is at most `log_β (y / a)` once `y ≥ a`. -/
theorem logCount_le_logb (hβ : 1 < β) (ha : 0 < a) (h : a ≤ y) :
    (logCount β a y : ℝ) ≤ Real.logb β (y / a) :=
  Nat.floor_le (Real.logb_nonneg hβ ((one_le_div ha).2 h))

end LogCount

/-- The doubling count `ψ(y) = ⌊log₂ (min y (2 d) / (s / 2))⌋₊` of the small side: the number of
`k ≥ 0` with `s 2 ^ k ≤ y` and `s 2 ^ k ≤ 2 d`. -/
noncomputable def doublingCount (s d y : ℝ) : ℕ :=
  logCount 2 (s / 2) (min y (2 * d))

/-- Unfolding of `doublingCount`. -/
theorem doublingCount_def (s d y : ℝ) : doublingCount s d y = logCount 2 (s / 2) (min y (2 * d)) :=
  rfl

/-- The doubling count is monotone on `[0, ∞)`. -/
theorem monotoneOn_doublingCount {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    MonotoneOn (fun t => (doublingCount s d t : ℝ)) (Set.Ici 0) := by
  intro t ht t' ht' htt'
  have h0 : 0 ≤ min t (2 * d) := le_min (Set.mem_Ici.1 ht) (by linarith)
  have hmin : min t (2 * d) ≤ min t' (2 * d) := min_le_min_right _ htt'
  exact Nat.cast_le.2 (logCount_mono one_lt_two (half_pos hs) h0 hmin)

/-- **One more doubling**: if `s ≤ y < d` and `2 y ≤ y'`, the doubling count of `y'` exceeds that
of `y`. -/
theorem doublingCount_add_one_le {s d y y' : ℝ} (hs : 0 < s) (hsy : s ≤ y) (hyd : y < d)
    (hy' : 2 * y ≤ y') : doublingCount s d y + 1 ≤ doublingCount s d y' := by
  have hm : min y (2 * d) = y := min_eq_left (by linarith)
  have h0 : 0 ≤ min y (2 * d) := by
    rw [hm]
    linarith
  have h1 : 2 * min y (2 * d) ≤ min y' (2 * d) := by
    rw [hm]
    exact le_min hy' (by linarith)
  have h2 : s / 2 * 2 ≤ min y' (2 * d) := by
    refine le_min ?_ ?_ <;> linarith
  rw [doublingCount_def, doublingCount_def]
  exact logCount_add_one_le one_lt_two (half_pos hs) h0 h1 h2

/-! ### Potentials over the hyperedges -/

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)

/-- The potential `∑ₑ 1[ωₑ] f (Yₑ)` of the open hyperedges, where `Yₑ` is the mass of the cluster
of `e`. -/
noncomputable def edgePotential (w : V → ℝ) (ν : E → ℝ) (f : ℝ → ℝ) (ω : E → Bool) : ℝ :=
  ∑ e, if ω e = true then f (G.clusterMass w ν ω (G.members e)) else 0

/-- Unfolding of `Network.edgePotential`. -/
theorem edgePotential_def (w : V → ℝ) (ν : E → ℝ) (f : ℝ → ℝ) (ω : E → Bool) :
    G.edgePotential w ν f ω =
      ∑ e, if ω e = true then f (G.clusterMass w ν ω (G.members e)) else 0 :=
  rfl

variable {G} {w : V → ℝ} {ν : E → ℝ}

/-- An edge potential of a function that is nonnegative on `[0, ∞)` is nonnegative. -/
theorem edgePotential_nonneg (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {f : ℝ → ℝ}
    (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) (ω : E → Bool) : 0 ≤ G.edgePotential w ν f ω :=
  sum_nonneg fun e _ => by
    split_ifs
    · exact hf0 _ (G.clusterMass_nonneg hw hν ω _)
    · exact le_rfl

/-- One term `1[ωₑ] f (Yₑ)` of an edge potential is monotone in the configuration. -/
private theorem edgeTerm_mono (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) {ω ω' : E → Bool}
    (h : ω ≤ ω') (e : E) :
    (if ω e = true then f (G.clusterMass w ν ω (G.members e)) else 0) ≤
      if ω' e = true then f (G.clusterMass w ν ω' (G.members e)) else 0 := by
  split_ifs with hoe hoe'
  · exact hf (Set.mem_Ici.2 (G.clusterMass_nonneg hw hν ω _))
      (Set.mem_Ici.2 (G.clusterMass_nonneg hw hν ω' _)) (G.clusterMass_mono hw hν h _)
  · exact absurd (Bool.le_iff_imp.1 (h e) hoe) hoe'
  · exact hf0 _ (G.clusterMass_nonneg hw hν ω' _)
  · exact le_rfl

/-- An edge potential of a monotone function that is nonnegative on `[0, ∞)` is monotone. -/
theorem monotone_edgePotential (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) :
    Monotone (G.edgePotential w ν f) := by
  intro ω ω' h
  rw [G.edgePotential_def, G.edgePotential_def]
  exact sum_le_sum fun e _ => edgeTerm_mono (G := G) hw hν hf hf0 h e

/-- A cluster lighter than `m` contains no terminal, so with unit hyperedge masses its mass is the
number of its open hyperedges. -/
theorem card_openCluster_eq_clusterMass {x y : V} {m : ℝ} (hm : 0 ≤ m) {ω : E → Bool}
    {U : Finset V} (h : G.clusterMass (terminalMass x y m) 1 ω U < m) :
    ((G.openCluster ω U).card : ℝ) = G.clusterMass (terminalMass x y m) 1 ω U := by
  have hsum : ∑ v ∈ G.cluster ω U, terminalMass x y m v = 0 := sum_eq_zero fun v hv => by
    by_contra h0
    have hmv : terminalMass x y m v = m := by
      unfold terminalMass at h0 ⊢
      split_ifs at h0 ⊢ <;> simp_all
    exact h.not_ge (hmv.symm.trans_le (G.le_clusterMass_of_mem (terminalMass_nonneg hm)
      (fun _ => zero_le_one) hv))
  rw [clusterMass_def, hsum, zero_add]
  simp

/-! ### Opening a hyperedge between clusters -/

variable [DecidableEq E]

/-- A cluster adjacent to `i` (read with `i` closed) is the cluster of each of its open
hyperedges. -/
theorem cluster_members_eq_of_mem_openCluster {ω : E → Bool} {i e : E} {C : Finset V}
    (hC : C ∈ G.adjClusters ω i) (he : e ∈ G.openCluster (Function.update ω i false) C) :
    G.cluster (Function.update ω i false) (G.members e) = C := by
  obtain ⟨v, -, rfl⟩ := mem_image.1 hC
  obtain ⟨ho, hd⟩ := mem_openCluster.1 he
  rw [cluster_cluster] at hd
  obtain ⟨x, hxe, hxC⟩ := not_disjoint_iff.1 hd
  rw [G.cluster_members_eq_of_mem ho hxe, G.cluster_singleton_eq hxC]

/-- After `i` opens, the cluster of an open hyperedge of a cluster adjacent to `i` is the cluster
of `i`. -/
theorem cluster_members_update_true_eq {ω : E → Bool} {i e : E} {C : Finset V}
    (hC : C ∈ G.adjClusters ω i) (he : e ∈ G.openCluster (Function.update ω i false) C) :
    G.cluster (Function.update ω i true) (G.members e) =
      G.cluster (Function.update ω i true) (G.members i) := by
  have hle : Function.update ω i false ≤ Function.update ω i true :=
    Function.update_mono (Bool.false_le true)
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hC
  obtain ⟨ho, hd⟩ := mem_openCluster.1 he
  rw [cluster_cluster] at hd
  exact G.cluster_members_eq_of_not_disjoint_cluster (Bool.le_iff_imp.1 (hle e) ho) (by simp)
    fun h => hd (h.mono_right ((G.cluster_mono hle {v}).trans
      (G.cluster_mono_right _ (singleton_subset_iff.2 hv))))

/-- **Merging two clusters**: two distinct clusters adjacent to `i` lie in the cluster of `i` once
`i` opens, so the merged mass is at least the sum of their masses. -/
theorem add_clusterMass_le_of_mem_adjClusters (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e)
    {ω : E → Bool} {i : E} {C C' : Finset V} (hC : C ∈ G.adjClusters ω i)
    (hC' : C' ∈ G.adjClusters ω i) (hne : C ≠ C') :
    G.clusterMass w ν (Function.update ω i false) C +
        G.clusterMass w ν (Function.update ω i false) C' ≤
      G.clusterMass w ν (Function.update ω i true) (G.members i) := by
  have hi : (G.members i).Nonempty := by
    obtain ⟨v, hv, -⟩ := mem_image.1 hC
    exact ⟨v, hv⟩
  have hpair : ∑ D ∈ {C, C'}, G.clusterMass w ν (Function.update ω i false) D ≤
      ∑ D ∈ G.adjClusters ω i, G.clusterMass w ν (Function.update ω i false) D :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hC (singleton_subset_iff.2 hC'))
      fun D _ _ => G.clusterMass_nonneg hw hν _ D
  rw [sum_pair hne] at hpair
  rw [G.clusterMass_update_true_members hi ω]
  linarith [hν i]

/-- **Charging the open hyperedges of an adjacent cluster.** When `i` opens, each open hyperedge
of a cluster `C` adjacent to `i` moves from the mass of `C` to the merged mass, and no term of an
edge potential decreases. -/
theorem card_mul_sub_le_coordDeriv_edgePotential (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) (ω : E → Bool)
    (i : E) {C : Finset V} (hC : C ∈ G.adjClusters ω i) :
    (G.openCluster (Function.update ω i false) C).card *
        (f (G.clusterMass w ν (Function.update ω i true) (G.members i)) -
          f (G.clusterMass w ν (Function.update ω i false) C)) ≤
      coordDeriv (G.edgePotential w ν f) i ω := by
  have hle : Function.update ω i false ≤ Function.update ω i true :=
    Function.update_mono (Bool.false_le true)
  rw [coordDeriv_apply, edgePotential_def, edgePotential_def, ← sum_sub_distrib, ← nsmul_eq_mul,
    ← sum_const]
  refine (sum_le_sum fun e he => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun e _ _ => sub_nonneg.2 (edgeTerm_mono hw hν hf hf0 hle e))
  -- an open hyperedge of `C` has the mass of `C` before, and the merged mass after
  have ho := (mem_openCluster.1 he).1
  have hC' : G.cluster (Function.update ω i false) C = C := by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hC
    exact G.cluster_cluster _ _
  rw [ite_eq_left ho, ite_eq_left (Bool.le_iff_imp.1 (hle e) ho),
    G.clusterMass_congr (G.cluster_members_update_true_eq hC he),
    G.clusterMass_congr ((G.cluster_members_eq_of_mem_openCluster hC he).trans hC'.symm)]

/-- The discrete derivatives of an edge potential of a monotone function are nonnegative. -/
theorem coordDeriv_edgePotential_nonneg (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 0 ≤ ν e) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Set.Ici 0)) (hf0 : ∀ y, 0 ≤ y → 0 ≤ f y) (ω : E → Bool) (i : E) :
    0 ≤ coordDeriv (G.edgePotential w ν f) i ω :=
  coordDeriv_nonneg (monotone_edgePotential hw hν hf hf0) i ω

/-! ### The expectation at the fair level -/

/-- **An edge potential at the fair level**: if the masses of the clusters are at most `K`, then
`E_{1/2} ∑ₑ 1[ωₑ] f(Yₑ) ≤ #E f(K) / 2` for an increasing `f`: each hyperedge is open with the
probability `1 / 2`. -/
theorem bernExp_half_edgePotential_le {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {K : ℝ}
    (hK : ∀ ω U, G.clusterMass w ν ω U ≤ K) :
    bernExp (fun _ => (1 / 2 : ℝ)) (G.edgePotential w ν f) ≤ Fintype.card E * (f K / 2) := by
  have hbias : IsBias (fun _ : E => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  calc bernExp (fun _ => (1 / 2 : ℝ)) (G.edgePotential w ν f)
      ≤ bernExp (fun _ => (1 / 2 : ℝ)) (fun ω => ∑ e, f K * bitInd (ω e)) := by
        refine bernExp_mono hbias fun ω => ?_
        rw [edgePotential_def]
        refine sum_le_sum fun e _ => ?_
        have h0 := G.clusterMass_nonneg hw hν ω (G.members e)
        cases h : ω e
        · simp [bitInd]
        · simpa [bitInd] using hf h0 (h0.trans (hK ω _)) (hK ω _)
    _ = Fintype.card E * (f K / 2) := by
        rw [bernExp_finset_sum]
        simp only [bernExp_const_mul, bernExp_bit, sum_const, card_univ, nsmul_eq_mul]
        ring

end Network

end Percolation
