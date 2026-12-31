/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.Basic
public import Percolation.Tools.Probability.PoissonThinning

/-!
# Atom counts and the likelihood of a cluster

Whether a vertex set is a cluster depends only on its incident edges. Reindexing a cluster
sum by vertex sets therefore reduces each summand to a fixed marginal of the Poisson law.
We use this reduction to change the intensity for cluster sums and for the cluster of a
fixed vertex. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Clusters of Poisson counts -/

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
/-- The vertices in the class `q` of the occupied edges. -/
noncomputable def clusterSet (G : Network V E) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) : Finset V :=
  univ.filter fun v => Quotient.mk _ v = q

omit [Fintype E] in
/-- The cluster of a representative consists of the vertices connected to it. -/
@[simp]
theorem mem_clusterSet_iff (G : Network V E) (k : E → ℕ) (u w : V) :
    w ∈ clusterSet G k ⟦u⟧ ↔ G.conn (openOfCount k) u w := by
  simp only [clusterSet, mem_filter, mem_univ, true_and, Quotient.eq]
  exact ⟨(G.conn _).symm', (G.conn _).symm'⟩

variable [DecidableEq V]

/-- Edges meeting a set of vertices. -/
def incEdges (G : Network V E) (A : Finset V) : Finset E :=
  univ.filter fun e => ¬Disjoint (G.members e) A

omit [Fintype V] in
/-- Incidence only requires a single common vertex. -/
@[simp]
theorem mem_incEdges {G : Network V E} {A : Finset V} {e : E} :
    e ∈ incEdges G A ↔ ¬Disjoint (G.members e) A := by simp [incEdges]

/-- Count the atoms of each edge meeting the class once. -/
noncomputable def clusterAtoms (G : Network V E) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) : ℕ :=
  ∑ e ∈ incEdges G (clusterSet G k q), k e

/-- Total rate scanned while exploring a whole component, counting internal edges once. -/
noncomputable def clusterRate (G : Network V E) (r : E → ℝ) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) : ℝ :=
  ∑ e ∈ incEdges G (clusterSet G k q), r e

/-- Every component sees a rate in the interval from zero to the total rate. -/
theorem clusterRate_mem (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) : clusterRate G r k q ∈ Set.Icc 0 (∑ e, r e) :=
  ⟨sum_nonneg fun e _ => hr e, sum_le_univ_sum_of_nonneg hr⟩

/-- A single component contains at most all atoms. -/
theorem clusterAtoms_le (G : Network V E) (k : E → ℕ) (q : Quotient (G.conn (openOfCount k))) :
    clusterAtoms G k q ≤ ∑ e, k e := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Likelihood of incident counts at intensity `1 - t` relative to intensity one. -/
noncomputable def compLikelihood (t I : ℝ) (y : ℕ) : ℝ := Real.exp (t * I) * (1 - t) ^ y

/-- At the original intensity the likelihood is one. -/
@[simp]
theorem compLikelihood_zero (I : ℝ) (y : ℕ) : compLikelihood 0 I y = 1 := by
  simp [compLikelihood]

/-- Average over an edge sampled proportionally to its rate and independent Poisson counts. -/
noncomputable def seededExp (r : E → ℝ) (φ : E → (E → ℕ) → ℝ) : ℝ :=
  (∑ e, r e)⁻¹ * ∑ e, r e * poissonExp 1 r (φ e)

variable [DecidableEq E]

open Classical in
/-- Count in the component of an additional atom placed on edge `e`. -/
noncomputable def seededAtoms (G : Network V E) (e : E) (k : E → ℕ) : ℕ :=
  if h : (G.members e).Nonempty then
    clusterAtoms G (Function.update k e (k e + 1)) ⟦h.choose⟧
  else 0

open Classical in
/-- Incident rate in the component of an additional atom placed on edge `e`. -/
noncomputable def seededRate (G : Network V E) (r : E → ℝ) (e : E) (k : E → ℕ) : ℝ :=
  if h : (G.members e).Nonempty then
    clusterRate G r (Function.update k e (k e + 1)) ⟦h.choose⟧
  else 0

/-- The rate of a seeded cluster is bounded by the same total rate. -/
theorem seededRate_mem (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (e : E) (k : E → ℕ) :
    seededRate G r e k ∈ Set.Icc 0 (∑ f, r f) := by
  unfold seededRate
  split
  · exact clusterRate_mem G hr _ _
  · exact ⟨le_rfl, sum_nonneg fun f _ => hr f⟩

open Classical in
/-- Mean excess count above `s`, normalized by the total rate. -/
noncomputable def excessAtoms (G : Network V E) (r : E → ℝ) (v s : ℝ) : ℝ :=
  (∑ e, r e)⁻¹ * poissonExp v r fun k =>
    ∑ q : Quotient (G.conn (openOfCount k)), max ((clusterAtoms G k q : ℝ) - s) 0

open Classical in
/-- Expected number of classes with at least `s` atoms. -/
noncomputable def largeClusterCount (G : Network V E) (r : E → ℝ) (v s : ℝ) : ℝ :=
  poissonExp v r fun k =>
    ∑ q : Quotient (G.conn (openOfCount k)), if s ≤ (clusterAtoms G k q : ℝ) then (1 : ℝ) else 0

open Classical in
/-- Expected original crossing rate between classes with at least `s` atoms each. -/
noncomputable def candidateRate (G : Network V E) (r : E → ℝ) (v s : ℝ) : ℝ :=
  poissonExp v r fun k =>
    ∑ P ∈ (G.conn (openOfCount k)).classPairs,
      if P.lift ⟨fun A B => s ≤ (clusterAtoms G k A : ℝ) ∧ s ≤ (clusterAtoms G k B : ℝ),
          fun _ _ => propext and_comm⟩ then
        G.crossingRate r (G.conn (openOfCount k)) P
      else 0

omit [DecidableEq E] in
/-- The candidate rate is nonnegative at every nonnegative intensity. -/
theorem candidateRate_nonneg (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {v : ℝ}
    (hv : 0 ≤ v) (s : ℝ) : 0 ≤ candidateRate G r v s := by
  refine poissonExp_nonneg hv hr fun k => sum_nonneg fun P _ => ?_
  split
  · exact G.crossingRate_nonneg hr _ _
  · exact le_rfl

end Percolation.CrossingRate

/-! ### Locality and likelihood of a Poisson cluster -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V]

/-- A vertex set is a cluster if it is one class of the occupied configuration. -/
def IsCluster (G : Network V E) (k : E → ℕ) (A : Finset V) : Prop :=
  ∃ q : Quotient (G.conn (openOfCount k)), clusterSet G k q = A

/-- Membership in a cluster identifies the class of the vertex. -/
theorem mem_clusterSet_eq (G : Network V E) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) (x : V) :
    x ∈ clusterSet G k q ↔ Quotient.mk (G.conn (openOfCount k)) x = q := by
  simp only [clusterSet, mem_filter, mem_univ, true_and]

/-- Distinct classes have distinct vertex sets. -/
theorem clusterSet_injective (G : Network V E) (k : E → ℕ) :
    Function.Injective (clusterSet G k) := by
  intro q q' h
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact (mem_clusterSet_eq G k q' x).mp (h ▸ (mem_clusterSet_eq G k _ x).mpr rfl)

/-- Each occupied class gives a cluster. -/
@[simp]
theorem isCluster_clusterSet (G : Network V E) (k : E → ℕ)
    (q : Quotient (G.conn (openOfCount k))) : IsCluster G k (clusterSet G k q) := ⟨q, rfl⟩

open Classical in
/-- Reindex a sum over classes by the vertex sets which occur as clusters. -/
theorem sum_clusters_eq {M : Type*} [AddCommMonoid M] (G : Network V E) (k : E → ℕ)
    (F : Finset V → M) :
    ∑ q : Quotient (G.conn (openOfCount k)), F (clusterSet G k q) =
      ∑ A : Finset V, if IsCluster G k A then F A else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun q _ => clusterSet G k q) (fun q _ => ?_)
    (fun _ _ _ _ h => clusterSet_injective G k h) (fun A hA => ?_) (fun _ _ => rfl)
  · exact mem_filter.mpr ⟨mem_univ _, isCluster_clusterSet G k q⟩
  · obtain ⟨q, hq⟩ := (mem_filter.mp hA).2
    exact ⟨q, mem_univ _, hq⟩

variable [Fintype E] [DecidableEq V]

/-- A cluster is nonempty, closed under occupied edges, and connected even after all
edges disjoint from it have been removed. -/
theorem isCluster_iff [DecidableEq E] (G : Network V E) (k : E → ℕ) (A : Finset V) :
    IsCluster G k A ↔ A.Nonempty ∧
      (∀ e, 0 < k e → ¬Disjoint (G.members e) A → G.members e ⊆ A) ∧
      ∀ u ∈ A, ∀ v ∈ A,
        G.conn (openOfCount fun e => if e ∈ incEdges G A then k e else 0) u v := by
  constructor
  · rintro ⟨q, rfl⟩
    have hmem := mem_clusterSet_eq G k q
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := Quotient.exists_rep q
      exact ⟨x, (hmem x).mpr hx⟩
    · intro e he hd x hx
      obtain ⟨a, ha, haq⟩ := not_disjoint_iff.mp hd
      have hxa := Network.conn_of_mem_members ((openOfCount_apply k e).mpr he) hx ha
      exact (hmem x).mpr ((Quotient.sound hxa).trans ((hmem a).mp haq))
    · intro u hu v hv
      have huq := (hmem u).mp hu
      have huv := Quotient.exact (huq.trans ((hmem v).mp hv).symm)
      refine Network.conn_of_forall_mem huv fun e he a ha hua => ?_
      have haq := (hmem a).mpr ((Quotient.sound hua).symm.trans huq)
      have hin := mem_incEdges.mpr (not_disjoint_iff.mpr ⟨a, ha, haq⟩)
      rw [openOfCount_apply, ite_eq_left hin]
      exact (openOfCount_apply k e).mp he
  · rintro ⟨⟨u, hu⟩, hclosed, hconn⟩
    refine ⟨⟦u⟧, ?_⟩
    ext w
    rw [mem_clusterSet_iff]
    constructor
    · intro huw
      refine Network.mem_of_conn (W := (A : Set V)) ?_ huw hu
      intro e he a ha haA b hb
      exact hclosed e ((openOfCount_apply k e).mp he) (not_disjoint_iff.mpr ⟨a, ha, haA⟩) hb
    · intro hw
      refine G.conn_mono ?_ (hconn u hu w hw)
      intro e
      apply Bool.le_iff_imp.mpr
      rw [openOfCount_apply, openOfCount_apply]
      split <;> simp

/-- Changing counts on edges disjoint from `A` preserves the event that `A` is a cluster. -/
theorem isCluster_congr (G : Network V E) {k k' : E → ℕ} {A : Finset V}
    (h : ∀ e ∈ incEdges G A, k e = k' e) : IsCluster G k A ↔ IsCluster G k' A := by
  classical
  have heq : (fun e => if e ∈ incEdges G A then k e else 0) =
      (fun e => if e ∈ incEdges G A then k' e else 0) := by
    funext e
    split
    · exact h e ‹_›
    · rfl
  rw [isCluster_iff, isCluster_iff, heq]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun e => ?_
  by_cases hd : Disjoint (G.members e) A
  · simp [hd]
  · rw [h e (mem_incEdges.mpr hd)]

/-! ## Integrating out the edges disjoint from a cluster -/

open Classical in
/-- The contribution of `A` to a cluster sum, evaluated on its incident counts alone.
The event is tested by extending the counts by zero off the incident edges. -/
noncomputable def clusterTerm (G : Network V E) (A : Finset V) (φ : ℕ → ℝ)
    (a : incEdges G A → ℕ) : ℝ :=
  if IsCluster G (Subtype.val.extend a 0) A then φ (∑ e, a e) else 0

open Classical in
/-- Evaluating the local contribution on the restriction of a full configuration. -/
theorem clusterTerm_restrict (G : Network V E) (A : Finset V) (φ : ℕ → ℝ) (k : E → ℕ) :
    clusterTerm G A φ (fun e => k e) =
      if IsCluster G k A then φ (∑ e ∈ incEdges G A, k e) else 0 := by
  have h : IsCluster G (Subtype.val.extend (fun e : incEdges G A => k e) 0) A ↔
      IsCluster G k A := isCluster_congr G fun _ he => Function.extend_val_apply he
  simp only [clusterTerm, h, sum_coe_sort (incEdges G A) k]

/-- A polynomial bound on the test function gives polynomial growth on incident counts. -/
theorem polyGrowth_clusterTerm (G : Network V E) (A : Finset V) {φ : ℕ → ℝ} {C : ℝ} {d : ℕ}
    (hC : 0 ≤ C) (hφ : ∀ y, |φ y| ≤ C * (1 + (y : ℝ)) ^ d) :
    PolyGrowth (clusterTerm G A φ) := by
  refine ⟨C, d, hC, fun a => ?_⟩
  unfold clusterTerm
  split
  · simpa only [Nat.cast_sum] using hφ (∑ e, a e)
  · rw [abs_zero]
    positivity

open Classical in
/-- The cluster sum is the sum of the local contributions over all candidate vertex sets. -/
theorem sum_clusters_eq_sum_clusterTerm (G : Network V E) (k : E → ℕ)
    (φ : Finset V → ℕ → ℝ) :
    ∑ q : Quotient (G.conn (openOfCount k)), φ (clusterSet G k q) (clusterAtoms G k q) =
      ∑ A : Finset V, clusterTerm G A (φ A) (fun e => k e) := by
  simp_rw [clusterTerm_restrict]
  exact sum_clusters_eq G k fun A => φ A (∑ e ∈ incEdges G A, k e)

open Classical in
/-- Local polynomial growth suffices for polynomial growth of the whole cluster sum. -/
theorem polyGrowth_sum_clusters (G : Network V E) {φ : Finset V → ℕ → ℝ}
    (hφ : ∀ A, PolyGrowth (clusterTerm G A (φ A))) :
    PolyGrowth fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      φ (clusterSet G k q) (clusterAtoms G k q) := by
  simp_rw [sum_clusters_eq_sum_clusterTerm G _ φ]
  exact PolyGrowth.finset_sum univ fun A _ => polyGrowth_restrict _ (hφ A)

open Classical in
/-- Compute a cluster sum under the Poisson law by integrating each term on its own
incident edges. The test may depend on both the vertex set and the atom count. -/
theorem poissonExp_sum_clusters_eq (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {v : ℝ} (hv : 0 ≤ v) {φ : Finset V → ℕ → ℝ}
    (hφ : ∀ A, PolyGrowth (clusterTerm G A (φ A))) :
    poissonExp v r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      φ (clusterSet G k q) (clusterAtoms G k q)) =
      ∑ A : Finset V, poissonExp v (fun e : incEdges G A => r e) (clusterTerm G A (φ A)) := by
  simp_rw [sum_clusters_eq_sum_clusterTerm G _ φ]
  rw [poissonExp_finset_sum univ hv hr (f := fun A k => clusterTerm G A (φ A) (fun e => k e))
    (fun A _ => polyGrowth_restrict _ (hφ A))]
  exact sum_congr rfl fun A _ => poissonExp_restrict _ hv hr (hφ A)

/-! ## Changing the intensity -/

/-- Component likelihoods are nonnegative up to and including complete thinning. -/
theorem compLikelihood_nonneg {t : ℝ} (ht : t ≤ 1) (I : ℝ) (y : ℕ) :
    0 ≤ compLikelihood t I y :=
  mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr ht) _)

/-- A bound on the incident rate gives a uniform bound on the likelihood. -/
theorem abs_compLikelihood_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {I M : ℝ}
    (hIM : I ≤ M) (y : ℕ) : |compLikelihood t I y| ≤ Real.exp (t * M) := by
  rw [abs_of_nonneg (compLikelihood_nonneg ht1 I y)]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (sub_nonneg.mpr ht1) (sub_le_self _ ht0))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hIM ht0))

open Classical in
/-- Lowering the intensity is equivalent to weighting each cluster by its own likelihood.
This holds for polynomially growing local contributions, including at the two endpoints. -/
theorem poissonExp_sum_clusters_scale_of_polyGrowth (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {φ : Finset V → ℕ → ℝ}
    (hφ : ∀ A, PolyGrowth (clusterTerm G A (φ A))) :
    poissonExp (1 - t) r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      φ (clusterSet G k q) (clusterAtoms G k q)) =
    poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
      compLikelihood t (clusterRate G r k q) (clusterAtoms G k q) *
        φ (clusterSet G k q) (clusterAtoms G k q)) := by
  let tilt (A : Finset V) (y : ℕ) := compLikelihood t (∑ e ∈ incEdges G A, r e) y * φ A y
  have hterm (A : Finset V) (a : incEdges G A → ℕ) :
      clusterTerm G A (tilt A) a =
        compLikelihood t (∑ e : incEdges G A, r e) (∑ e, a e) * clusterTerm G A (φ A) a := by
    simp only [clusterTerm, tilt, sum_coe_sort (incEdges G A) r, mul_ite, mul_zero]
  have htilt (A : Finset V) : PolyGrowth (clusterTerm G A (tilt A)) := by
    rw [funext (hterm A)]
    exact (polyGrowth_of_bdd (Real.exp_pos _).le fun _ =>
      abs_compLikelihood_le ht0 ht1 le_rfl _).mul (hφ A)
  rw [poissonExp_sum_clusters_eq G hr (sub_nonneg.mpr ht1) hφ]
  refine Eq.trans ?_ (poissonExp_sum_clusters_eq G hr zero_le_one htilt).symm
  refine sum_congr rfl fun A _ => ?_
  rw [poissonExp_def, poissonExp_def]
  refine tsum_congr fun a => ?_
  rw [poissonWeight_one_sub, hterm, compLikelihood, mul_comm _ (poissonWeight 1 _ _), mul_assoc]

/-- Component-likelihood identity for a bounded function of the atom count. -/
theorem poissonExp_sum_clusters_scale (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {φ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ y, |φ y| ≤ C) :
    open Classical in
    poissonExp (1 - t) r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        φ (clusterAtoms G k q)) =
      poissonExp 1 r (fun k => ∑ q : Quotient (G.conn (openOfCount k)),
        compLikelihood t (clusterRate G r k q) (clusterAtoms G k q) * φ (clusterAtoms G k q)) :=
  poissonExp_sum_clusters_scale_of_polyGrowth G hr ht0.le ht1.le (φ := fun _ => φ)
    fun A => polyGrowth_clusterTerm G A (d := 0) hC fun y => by simpa using hφ y

/-- The likelihood of the cluster containing any fixed vertex has mean one. -/
theorem poissonExp_compLikelihood_clusterAt (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : V) :
    poissonExp 1 r (fun k => compLikelihood t (clusterRate G r k ⟦x⟧)
      (clusterAtoms G k ⟦x⟧)) = 1 := by
  classical
  have h := poissonExp_sum_clusters_scale_of_polyGrowth G hr ht0 ht1
    (φ := fun A _ => if x ∈ A then 1 else 0)
    (fun A => polyGrowth_clusterTerm G A (d := 0) zero_le_one fun _ => by split <;> simp)
  simpa only [mem_clusterSet_eq, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ↓reduceIte, poissonExp_const] using h.symm

end Percolation.CrossingRate
