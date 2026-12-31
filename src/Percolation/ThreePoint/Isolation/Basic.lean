/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Percolation.Elimination.Transfer
public import Percolation.Network.Deletion
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.Defs
public import Percolation.Tools.Analysis.LogConvex

/-!
# Isolation inequalities

Outline: `GUIDE.md` §7.1.

Let `t : T → V` be terminals of a bond network and `S` a finite set of terminals. Write `o_S` for
the probability that the terminals of `S` are pairwise disconnected (`Network.separationProb`) and
`I_i^S` for the probability that `i` is joined to no other terminal of `S`
(`Network.isolationProb`).

* **Transfer** (`Network.isolation_transfer`): given that `j` is isolated, the events `t j ∼ v`
  and "the terminals are separated" are positively associated (`BHK06`, Theorem 1.3).
* **Lift** (`Network.separationProb_rpow_le_of_lift`): if `o_S ^ β ≤ ∏_{j ∈ S} (I_j^S) ^ {b_j}` on
  every bond network, `b_j < β`, and the quadratic form
  `(β X - ∑ bⱼ Eⱼ) ^ 2 - a β X ^ 2 + a ∑ bⱼ Eⱼ ^ 2` is nonnegative for `Eⱼ ≥ 0`, `∑ Eⱼ ≤ X`, then a
  new terminal `i` with the weight `a > 0` may be added:
  `o_{S ∪ i} ^ β ≤ (I_i) ^ a ∏_{j ∈ S} (I_j) ^ {b_j}`. The proof is an induction over the edges at
  `i`: the probability that `i` is isolated is affine along the edge, and the bound
  `(o ^ β ∏ I_j ^ {-b_j}) ^ {1 / a}` it has to exceed is convex, by `convexOn_rpow_mul_prod_rpow`.
  The relative losses satisfy `∑ εⱼ ≤ ξ` by transfer, because the edge has one far end. The step
  along one edge is `Network.separationProb_rpow_le_of_edge`.
* **Golden ratio** (`Network.separationProb_rpow_goldenRatio_le`, `isolProb_goldenRatio`): with
  all weights one and `β = φ ^ 2` the form is at least `((β - 1) ^ 2 - β) X ^ 2 = 0`, so the lift
  closes on itself: `o ^ (φ ^ 2) ≤ ∏ᵢ Iᵢ` for any number of terminals.
* **Weighted isolation for three terminals** (`isolProb_weighted`):
  `o ^ (β + γ) ≤ Iᵢ ^ α Iⱼ ^ β Iₖ ^ γ` when `α (β ^ 2 + β γ + γ ^ 2) ≤ β γ (β + γ)`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions goldenRatio

namespace Percolation

namespace Network

variable {V E T : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : T → V) (p : E → ℝ)

/-! ### Separation and isolation probabilities -/

/-- `o_S`: the probability that the terminals in `S` are pairwise disconnected. -/
noncomputable def separationProb (S : Finset T) : ℝ :=
  bernProb p {ω | ∀ i ∈ S, ∀ j ∈ S, G.conn ω (t i) (t j) → i = j}

/-- Unfolding of `Network.separationProb`. -/
theorem separationProb_def (S : Finset T) : G.separationProb t p S =
    bernProb p {ω | ∀ i ∈ S, ∀ j ∈ S, G.conn ω (t i) (t j) → i = j} :=
  rfl

/-- `I_i^S`: the probability that the terminal `i` is joined to no other terminal of `S`. -/
noncomputable def isolationProb (S : Finset T) (i : T) : ℝ :=
  bernProb p {ω | ∀ j ∈ S, G.conn ω (t i) (t j) → j = i}

/-- Unfolding of `Network.isolationProb`. -/
theorem isolationProb_def (S : Finset T) (i : T) : G.isolationProb t p S i =
    bernProb p {ω | ∀ j ∈ S, G.conn ω (t i) (t j) → j = i} :=
  rfl

variable {p}

/-- Separation probabilities are nonnegative. -/
theorem separationProb_nonneg (hp : IsBias p) (S : Finset T) : 0 ≤ G.separationProb t p S :=
  bernProb_nonneg hp _

/-- Isolation probabilities are nonnegative. -/
theorem isolationProb_nonneg (hp : IsBias p) (S : Finset T) (i : T) :
    0 ≤ G.isolationProb t p S i :=
  bernProb_nonneg hp _

/-- If the terminals of `S` are separated, each of them is isolated. -/
theorem separationProb_le_isolationProb (hp : IsBias p) {S : Finset T} {i : T} (hi : i ∈ S) :
    G.separationProb t p S ≤ G.isolationProb t p S i :=
  bernProb_mono hp fun _ hω j hj hij => (hω i hi j hj hij).symm

/-- No terminals are separated with probability one. -/
@[simp]
theorem separationProb_empty : G.separationProb t p ∅ = 1 := by
  simp [separationProb, bernProb_univ]

/-- Two terminals: each is isolated exactly when the two are separated. -/
theorem isolationProb_pair [DecidableEq T] {i j : T} (hij : i ≠ j) :
    G.isolationProb t p {i, j} i = G.separationProb t p {i, j} := by
  rw [isolationProb_def, separationProb_def]
  refine congrArg (bernProb p) (Set.ext fun ω => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h a ha b hb hc
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at hc
      rw [hb] at hc ⊢
      exact (hij (h j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hc).symm).elim
    · rw [hb] at hc
      rw [ha] at hc ⊢
      exact (hij (h j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hc.symm).symm).elim
    · rw [ha, hb]
  · intro h k hk hc
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rfl
    · exact (h _ (by simp) _ (by simp) hc).symm

/-- The law of a network: `μ ⊥` is the probability that all terminals are separated. -/
theorem termLaw_bot [Fintype T] : G.termLaw t p ⊥ = G.separationProb t p univ := by
  rw [termLaw_apply, separationProb_def]
  refine congrArg (bernProb p) (Set.ext fun ω => ?_)
  simp only [Set.mem_ofPred_eq, Setoid.ext_iff, Setoid.bot_def, termPartition_apply,
    Finset.mem_univ, true_implies]
  constructor
  · intro h i j hc
    exact (h i j).1 hc
  · intro h x y
    refine ⟨fun hc => h x y hc, fun hxy => hxy ▸ (G.conn ω).refl' (t x)⟩

/-- The law of a network: `isolProb μ i` is the probability that `i` is isolated from all other
terminals. -/
theorem isolProb_termLaw_eq [Fintype T] (i : T) :
    isolProb (G.termLaw t p) i = G.isolationProb t p univ i := by
  rw [isolProb_termLaw, isolationProb]
  simp

/-! ### One edge at the root -/

section Edge

variable [DecidableEq V] (p)

/-- Separation probabilities are affine in the probability of an edge. -/
theorem separationProb_eq_erase_add_contract {e : E} {x w : V} (he : G.members e = {x, w})
    (S : Finset T) : G.separationProb t p S = (1 - p e) * (G.erase e).separationProb t p S +
      p e * ((G.erase e).map (contractTo x w)).separationProb (contractTo x w ∘ t) p S :=
  G.bernProb_termPartition_mem he t p {π | ∀ i ∈ S, ∀ j ∈ S, π i j → i = j}

/-- Isolation probabilities are affine in the probability of an edge. -/
theorem isolationProb_eq_erase_add_contract {e : E} {x w : V} (he : G.members e = {x, w})
    (S : Finset T) (i : T) : G.isolationProb t p S i =
      (1 - p e) * (G.erase e).isolationProb t p S i +
        p e * ((G.erase e).map (contractTo x w)).isolationProb (contractTo x w ∘ t) p S i :=
  G.bernProb_termPartition_mem he t p {π | ∀ j ∈ S, π i j → j = i}

variable {p}

/-- Joining two vertices separates fewer terminals. -/
theorem separationProb_map_contractTo_le (hp : IsBias p) (x w : V) (S : Finset T) :
    (G.map (contractTo x w)).separationProb (contractTo x w ∘ t) p S ≤ G.separationProb t p S :=
  G.bernProb_map_contractTo_le x w t hp (A := {π | ∀ i ∈ S, ∀ j ∈ S, π i j → i = j})
    fun _ _ hle hπ i hi j hj hij => hπ i hi j hj (hle hij)

/-- Joining two vertices isolates fewer terminals. -/
theorem isolationProb_map_contractTo_le (hp : IsBias p) (x w : V) (S : Finset T) (i : T) :
    (G.map (contractTo x w)).isolationProb (contractTo x w ∘ t) p S i ≤
      G.isolationProb t p S i :=
  G.bernProb_map_contractTo_le x w t hp (A := {π | ∀ j ∈ S, π i j → j = i})
    fun _ _ hle hπ j hj hij => hπ j hj (hle hij)

omit [DecidableEq V] in
/-- **The base of the induction at a root.** If no edge joins `t i` to another vertex and no other
terminal of `S` sits at `t i`, the root is isolated and the other probabilities are those of
`S`. -/
theorem isolationProb_insert_of_forall_members [DecidableEq T] {S : Finset T} {i : T} (hi : i ∉ S)
    (hx : ∀ e, t i ∈ G.members e → G.members e = {t i}) (hS : ∀ j ∈ S, t j ≠ t i) :
    G.separationProb t p (insert i S) = G.separationProb t p S ∧
      G.isolationProb t p (insert i S) i = 1 ∧
      ∀ j ∈ S, G.isolationProb t p (insert i S) j = G.isolationProb t p S j := by
  have hfar : ∀ j ∈ S, ∀ ω, ¬ G.conn ω (t i) (t j) := fun j hj ω hc =>
    hS j hj (((G.conn_iff_eq_of_forall_members hx ω).1 hc).symm)
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [separationProb_def, separationProb_def]
    refine congrArg (bernProb p) (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, Finset.mem_insert]
    constructor
    · intro h a ha b hb hc
      exact h a (Or.inr ha) b (Or.inr hb) hc
    · intro h a ha b hb hc
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hfar b hb ω hc).elim
      · exact (hfar a ha ω ((G.conn ω).symm' hc)).elim
      · exact h a ha b hb hc
  · rw [isolationProb_def]
    have : {ω | ∀ k ∈ insert i S, G.conn ω (t i) (t k) → k = i} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω k hk hc => ?_
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rfl
      · exact (hfar k hk ω hc).elim
    rw [this, bernProb_univ]
  · rw [isolationProb_def, isolationProb_def]
    refine congrArg (bernProb p) (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, Finset.mem_insert]
    constructor
    · intro h k hk hc
      exact h k (Or.inr hk) hc
    · intro h k hk hc
      rcases hk with rfl | hk
      · exact (hfar j hj ω ((G.conn ω).symm' hc)).elim
      · exact h k hk hc

omit [DecidableEq V] in
/-- Two terminals of `S` at the same vertex are never separated. -/
theorem separationProb_eq_zero_of_eq {S : Finset T} {i j : T} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (h : t i = t j) : G.separationProb t p S = 0 := by
  have hempty : {ω | ∀ a ∈ S, ∀ b ∈ S, G.conn ω (t a) (t b) → a = b} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => hij ?_
    refine hω i hi j hj ?_
    rw [h]
  rw [separationProb_def, hempty, bernProb_empty]

end Edge

/-! ### Transfer -/

section Transfer

variable [Finite V]

omit [Finite V] [Fintype E] [DecidableEq E] in
/-- **Separation off a cluster.** The terminals of `S` are separated exactly when `j ∈ S` is joined
to no other terminal of `S`, and the terminals of `S` other than `j` are separated after the cluster
of `t j` has been deleted. -/
theorem separated_iff_avoid_cluster [Fintype V] [DecidableEq V] [DecidableEq T] {S : Finset T}
    {j : T} (hj : j ∈ S) (ω : E → Bool) : (∀ i ∈ S, ∀ k ∈ S, G.conn ω (t i) (t k) → i = k) ↔
      (∀ k ∈ S, G.conn ω (t j) (t k) → k = j) ∧ ∀ i ∈ S.erase j, ∀ k ∈ S.erase j,
        G.conn (G.avoid (G.cluster ω {t j}) ω) (t i) (t k) → i = k := by
  refine ⟨fun h => ⟨fun k hk hc => (h j hj k hk hc).symm, fun i hi k hk hc =>
    h i (mem_of_mem_erase hi) k (mem_of_mem_erase hk) (G.conn_mono (G.avoid_le _ ω) hc)⟩, ?_⟩
  rintro ⟨h1, h2⟩ i hi k hk hc
  rcases eq_or_ne i j with rfl | hij
  · exact (h1 k hk hc).symm
  rcases eq_or_ne k j with rfl | hkj
  · exact h1 i hi ((G.conn ω).symm' hc)
  refine h2 i (mem_erase.2 ⟨hij, hi⟩) k (mem_erase.2 ⟨hkj, hk⟩) ?_
  exact (G.conn_avoid_iff_of_subset_cluster subset_rfl fun h =>
    hij (h1 i hi (mem_cluster_singleton.1 h))).2 hc

/-- **Transfer.** Given that the terminal `j ∈ S` is isolated, the event that it is joined to the
vertex `v` and the event that the terminals of `S` are separated are positively associated:
`P(Rⱼ, t j ∼ v) o_S ≤ I_j^S P(O_S, t j ∼ v)`. It is `BHK06`, Theorem 1.3, for the cluster of
`t j` avoiding the other terminals, with the increasing function `P(S \ {j} separated off the
cluster)` of the cluster, computed in a fresh exterior. -/
theorem isolation_transfer (hp : IsBias p) {S : Finset T} {j : T} (hj : j ∈ S) (v : V) :
    bernProb p {ω | (∀ k ∈ S, G.conn ω (t j) (t k) → k = j) ∧ G.conn ω (t j) v} *
        G.separationProb t p S ≤
      G.isolationProb t p S j *
        bernProb p {ω | (∀ i ∈ S, ∀ k ∈ S, G.conn ω (t i) (t k) → i = k) ∧ G.conn ω (t j) v} := by
  classical
  have := Fintype.ofFinite V
  -- the cluster of `t j` avoids the other terminals exactly when `j` is isolated
  have hiso : ∀ ω : E → Bool, Disjoint {t j} (G.cluster ω ((S.erase j).image t)) ↔
      ∀ k ∈ S, G.conn ω (t j) (t k) → k = j := fun ω => by
    rw [G.disjoint_singleton_cluster_image_iff]
    exact ⟨fun h k hk hc => by_contra fun hkj => h k (mem_erase.2 ⟨hkj, hk⟩) hc,
      fun h k hk hc => ne_of_mem_erase hk (h k (mem_of_mem_erase hk) hc)⟩
  -- the two increasing functions of this cluster
  set f : Finset V → ℝ := fun C => if v ∈ C then 1 else 0
  set g : Finset V → ℝ := fun C => bernProb p {ω | ∀ i ∈ S.erase j, ∀ k ∈ S.erase j,
    G.conn (G.avoid C ω) (t i) (t k) → i = k}
  have hf : Monotone f := Monotone.ite_one_zero fun _ _ hC hv => hC hv
  have hg : Monotone g := fun C C' hC => bernProb_mono hp fun ω hω i hi k hk hc =>
    hω i hi k hk (G.conn_mono (G.avoid_anti hC ω) hc)
  -- in the fresh exterior, `g` turns the isolation of `j` into the separation of `S`
  have hfresh : ∀ F : Finset V → ℝ,
      G.rootedWeight p {t j} ((S.erase j).image t) (fun C => F C * g C) = bernExp p fun ω =>
        if ∀ i ∈ S, ∀ k ∈ S, G.conn ω (t i) (t k) → i = k then F (G.cluster ω {t j}) else 0 := by
    intro F
    have h := G.rootedWeight_mul_fresh p {t j} ((S.erase j).image t) F fun _ ω =>
      if ∀ i ∈ S.erase j, ∀ k ∈ S.erase j, G.conn ω (t i) (t k) → i = k then 1 else 0
    simp only [bernExp_ite_one, hiso, mul_ite, mul_one, mul_zero, ← ite_and,
      ← G.separated_iff_avoid_cluster t hj] at h
    exact h
  have hfv : G.rootedWeight p {t j} ((S.erase j).image t) f =
      bernProb p {ω | (∀ k ∈ S, G.conn ω (t j) (t k) → k = j) ∧ G.conn ω (t j) v} := by
    simp only [rootedWeight_apply, hiso, f, mem_cluster_singleton, ← ite_and, bernExp_ite_one]
  have hg1 : G.rootedWeight p {t j} ((S.erase j).image t) g = G.separationProb t p S := by
    have h := hfresh fun _ => 1
    simp only [one_mul, bernExp_ite_one] at h
    exact h
  have hfg : G.rootedWeight p {t j} ((S.erase j).image t) (fun C => f C * g C) = bernProb p
      {ω | (∀ i ∈ S, ∀ k ∈ S, G.conn ω (t i) (t k) → i = k) ∧ G.conn ω (t j) v} := by
    simp only [hfresh, f, mem_cluster_singleton, ← ite_and, bernExp_ite_one]
  have hA : G.avoidProb p {t j} ((S.erase j).image t) = G.isolationProb t p S j := by
    simp only [avoidProb_apply, hiso, bernExp_ite_one, isolationProb_def]
  rw [← hfv, ← hg1, ← hA, ← hfg]
  exact G.rootedWeight_mul_le hp {t j} ((S.erase j).image t) hf hg

/-- **The losses along an edge at the root.** Let `w` be joined to the root `t i`. The relative
loss of each isolation probability is at most the share of the loss of the separation probability
in which `w` is joined to that terminal; these shares add up to at most the total loss, because
`w` is one vertex. -/
theorem isolation_loss [DecidableEq V] [DecidableEq T] (hp : IsBias p) {S : Finset T} {i : T}
    (hi : i ∉ S) (w : V) :
    ∃ d : T → ℝ, (∀ j ∈ S, (G.isolationProb t p (insert i S) j -
        (G.map (contractTo (t i) w)).isolationProb (contractTo (t i) w ∘ t) p (insert i S) j) *
          G.separationProb t p (insert i S) ≤ G.isolationProb t p (insert i S) j * d j) ∧
      ∑ j ∈ S, d j ≤ G.separationProb t p (insert i S) -
        (G.map (contractTo (t i) w)).separationProb (contractTo (t i) w ∘ t) p (insert i S) := by
  classical
  refine ⟨fun j => bernProb p {ω | (∀ a ∈ insert i S, ∀ b ∈ insert i S,
    G.conn ω (t a) (t b) → a = b) ∧ G.conn ω (t j) w}, fun j hj => ?_, ?_⟩
  · have hne : j ≠ i := fun h => hi (h ▸ hj)
    have hset : {ω | ∀ k ∈ insert i S, (G.map (contractTo (t i) w)).conn ω
        ((contractTo (t i) w ∘ t) j) ((contractTo (t i) w ∘ t) k) → k = j} =
        {ω | ∀ k ∈ insert i S, G.conn ω (t j) (t k) → k = j} \ {ω | G.conn ω (t j) w} := by
      ext ω
      simp only [Function.comp_apply, conn_map_contractTo_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · intro h
        refine ⟨fun k hk hc => h k hk (Or.inl hc), fun hC => hne ?_⟩
        exact (h i (mem_insert_self i S) (Or.inr (Or.inr ⟨hC, (G.conn ω).refl' (t i)⟩))).symm
      · rintro ⟨hR, hC⟩ k hk (hc | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hR k hk hc
        · exact (hne (hR i (mem_insert_self i S) h1).symm).elim
        · exact (hC h1).elim
    have h := bernProb_inter_add_bernProb_diff p
      {ω | ∀ k ∈ insert i S, G.conn ω (t j) (t k) → k = j} {ω | G.conn ω (t j) w}
    rw [← hset] at h
    have hI : bernProb p ({ω | ∀ k ∈ insert i S, G.conn ω (t j) (t k) → k = j} ∩
        {ω | G.conn ω (t j) w}) = bernProb p {ω | (∀ k ∈ insert i S, G.conn ω (t j) (t k) → k = j)
          ∧ G.conn ω (t j) w} := rfl
    have hy : G.isolationProb t p (insert i S) j -
        (G.map (contractTo (t i) w)).isolationProb (contractTo (t i) w ∘ t) p (insert i S) j =
        bernProb p {ω | (∀ k ∈ insert i S, G.conn ω (t j) (t k) → k = j) ∧ G.conn ω (t j) w} := by
      simp only [isolationProb_def]
      linarith
    rw [hy]
    exact G.isolation_transfer t hp (mem_insert_of_mem hj) w
  · have hsub : {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, (G.map (contractTo (t i) w)).conn ω
        ((contractTo (t i) w ∘ t) a) ((contractTo (t i) w ∘ t) b) → a = b} ⊆
        {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, G.conn ω (t a) (t b) → a = b} := by
      intro ω h a ha b hb hab
      exact h a ha b hb ((G.conn_map_contractTo_iff (t i) w ω (t a) (t b)).2 (Or.inl hab))
    have h := bernProb_inter_add_bernProb_diff p
      {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, G.conn ω (t a) (t b) → a = b}
      {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, (G.map (contractTo (t i) w)).conn ω
        ((contractTo (t i) w ∘ t) a) ((contractTo (t i) w ∘ t) b) → a = b}
    rw [Set.inter_eq_right.2 hsub] at h
    -- the loss of the separation probability is the mass of the pairwise separated
    -- configurations in which the contraction joins two terminals
    have hdiff : G.separationProb t p (insert i S) -
        (G.map (contractTo (t i) w)).separationProb (contractTo (t i) w ∘ t) p (insert i S) =
        bernProb p ({ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, G.conn ω (t a) (t b) → a = b} \
          {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, (G.map (contractTo (t i) w)).conn ω
            ((contractTo (t i) w ∘ t) a) ((contractTo (t i) w ∘ t) b) → a = b}) := by
      simp only [separationProb_def]
      linarith
    rw [hdiff]
    calc ∑ j ∈ S, bernProb p {ω | (∀ a ∈ insert i S, ∀ b ∈ insert i S,
            G.conn ω (t a) (t b) → a = b) ∧ G.conn ω (t j) w}
        = bernExp p (fun ω => ∑ j ∈ S, ({ω | (∀ a ∈ insert i S, ∀ b ∈ insert i S,
            G.conn ω (t a) (t b) → a = b) ∧ G.conn ω (t j) w}.indicator 1) ω) :=
          (bernExp_finset_sum p S _).symm
      _ ≤ bernProb p ({ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, G.conn ω (t a) (t b) → a = b} \
          {ω | ∀ a ∈ insert i S, ∀ b ∈ insert i S, (G.map (contractTo (t i) w)).conn ω
            ((contractTo (t i) w ∘ t) a) ((contractTo (t i) w ∘ t) b) → a = b}) := by
          rw [bernProb_def]
          refine bernExp_mono hp fun ω => ?_
          by_cases hex : ∃ j ∈ S, (∀ a ∈ insert i S, ∀ b ∈ insert i S,
              G.conn ω (t a) (t b) → a = b) ∧ G.conn ω (t j) w
          · obtain ⟨j0, hj0, hO, hC0⟩ := hex
            have hR : ¬ ∀ a ∈ insert i S, ∀ b ∈ insert i S,
                (G.map (contractTo (t i) w)).conn ω ((contractTo (t i) w ∘ t) a)
                  ((contractTo (t i) w ∘ t) b) → a = b := by
              intro h1
              have h2 := h1 j0 (mem_insert_of_mem hj0) i (mem_insert_self i S)
                ((G.conn_map_contractTo_iff (t i) w ω (t j0) (t i)).2
                  (Or.inr (Or.inr ⟨hC0, (G.conn ω).refl' (t i)⟩)))
              exact hi (by rw [← h2]; exact hj0)
            have hcross : ∀ j ∈ S, j ≠ j0 → ¬ ((∀ a ∈ insert i S, ∀ b ∈ insert i S,
                G.conn ω (t a) (t b) → a = b) ∧ G.conn ω (t j) w) := by
              rintro j hj hne ⟨_, hCj⟩
              exact hne (hO j0 (mem_insert_of_mem hj0) j (mem_insert_of_mem hj)
                ((G.conn ω).trans' hC0 ((G.conn ω).symm' hCj))).symm
            rw [Finset.sum_eq_single_of_mem j0 hj0
              (fun j hj hne => Set.indicator_of_notMem (hcross j hj hne) _)]
            simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_sdiff, hC0, hR,
              Pi.one_apply, and_true, not_false_eq_true, le_refl]
          · refine le_trans (le_of_eq (Finset.sum_eq_zero fun j hj => ?_))
              (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
            exact Set.indicator_of_notMem (fun h => hex ⟨j, hj, h⟩) _

end Transfer

/-! ### The lift -/

/-- **One step of the isolation inequalities.** Let `e = {t i, w}` be an edge of a bond network, and
suppose that the inequality `o ^ β ≤ Iᵢ ^ a * ∏ⱼ Iⱼ ^ bⱼ` holds in the network without `e` and, if
`w` is not one of the terminals `t j`, also in the network in which `e` is contracted. Then it holds
in the network. The quadratic form in the hypothesis `hQ` makes the right function convex along the
edge. -/
theorem separationProb_rpow_le_of_edge [DecidableEq V] [Finite V] [DecidableEq T]
    {G : Network V E} (t : T → V) (hp : IsBias p) {S : Finset T} {i : T} (hi : i ∉ S) {a β : ℝ}
    {b : T → ℝ} (ha : 0 < a)
    (hβ : 0 < β) (hb : ∀ j ∈ S, 0 ≤ b j) (hbβ : ∀ j ∈ S, b j < β)
    (hQ : ∀ (X : ℝ) (E : T → ℝ), (∀ j ∈ S, 0 ≤ E j) → ∑ j ∈ S, E j ≤ X →
      0 ≤ (β * X - ∑ j ∈ S, b j * E j) ^ 2 - a * β * X ^ 2 + a * ∑ j ∈ S, b j * E j ^ 2)
    {e : E} {w : V} (he : G.members e = {t i, w})
    (h₀ : (G.erase e).separationProb t p (insert i S) ^ β ≤
      (G.erase e).isolationProb t p (insert i S) i ^ a *
        ∏ j ∈ S, (G.erase e).isolationProb t p (insert i S) j ^ b j)
    (h₁ : (∀ j ∈ S, t j ≠ w) →
      ((G.erase e).map (contractTo (t i) w)).separationProb (contractTo (t i) w ∘ t) p
          (insert i S) ^ β ≤
        ((G.erase e).map (contractTo (t i) w)).isolationProb (contractTo (t i) w ∘ t) p
            (insert i S) i ^ a *
          ∏ j ∈ S, ((G.erase e).map (contractTo (t i) w)).isolationProb (contractTo (t i) w ∘ t) p
            (insert i S) j ^ b j) :
    G.separationProb t p (insert i S) ^ β ≤ G.isolationProb t p (insert i S) i ^ a *
      ∏ j ∈ S, G.isolationProb t p (insert i S) j ^ b j := by
  obtain ⟨d, hd, hds⟩ := (G.erase e).isolation_loss t hp hi w
  have hins : i ∈ insert i S := mem_insert_self i S
  set G' := (G.erase e).map (contractTo (t i) w) with hG'
  set t' := contractTo (t i) w ∘ t with ht'
  have h₁' : G'.separationProb t' p (insert i S) ^ β ≤ G'.isolationProb t' p (insert i S) i ^ a *
      ∏ j ∈ S, G'.isolationProb t' p (insert i S) j ^ b j := by
    by_cases hw : ∀ j ∈ S, t j ≠ w
    · exact h₁ hw
    -- if `w` is a terminal, the contraction joins two terminals
    push Not at hw
    obtain ⟨j, hj, hjw⟩ := hw
    have hij : t' i = t' j := by
      rw [ht', Function.comp_apply, Function.comp_apply, hjw, contractTo_self]
      by_cases hiw : t i = w
      · rw [hiw, contractTo_self]
      · exact contractTo_of_ne _ hiw
    rw [G'.separationProb_eq_zero_of_eq t' hins (mem_insert_of_mem hj) (fun h => hi (h ▸ hj)) hij,
      Real.zero_rpow hβ.ne']
    exact mul_nonneg (Real.rpow_nonneg (G'.isolationProb_nonneg t' hp _ _) _)
      (prod_nonneg fun j _ => Real.rpow_nonneg (G'.isolationProb_nonneg t' hp _ _) _)
  rw [G.separationProb_eq_erase_add_contract t p he,
    G.isolationProb_eq_erase_add_contract t p he,
    prod_congr rfl fun j _ => by rw [G.isolationProb_eq_erase_add_contract t p he]]
  exact rpow_le_prod_rpow_of_affine S ha hβ hb hbβ hQ (hp e).1 (hp e).2
    (separationProb_nonneg _ _ hp _)
    ((G.erase e).separationProb_map_contractTo_le t hp _ _ _)
    (separationProb_le_isolationProb _ _ hp hins)
    ((G.erase e).isolationProb_map_contractTo_le t hp _ _ _ _)
    (fun j hj => separationProb_le_isolationProb _ _ hp (mem_insert_of_mem hj))
    (fun j _ => (G.erase e).isolationProb_map_contractTo_le t hp _ _ _ _)
    (fun j hj => separationProb_le_isolationProb _ _ hp (mem_insert_of_mem hj)) hd hds h₀ h₁'

/-- **Lift of an isolation inequality to one more terminal.** If `o_S ^ β ≤ ∏ⱼ (I_j^S) ^ bⱼ` on
every bond network, `0 ≤ bⱼ < β`, and the form `(β X - ∑ bⱼ Eⱼ) ^ 2 - a β X ^ 2 + a ∑ bⱼ Eⱼ ^ 2`
is nonnegative for `Eⱼ ≥ 0` and `∑ Eⱼ ≤ X`, then for a new terminal `i` with the weight `a > 0`,
`o_{S ∪ i} ^ β ≤ (I_i) ^ a ∏ⱼ (I_j) ^ bⱼ` on every bond network. -/
theorem separationProb_rpow_le_of_lift [Finite V] [DecidableEq T] {S : Finset T} {i : T}
    (hi : i ∉ S) {a β : ℝ} {b : T → ℝ} (ha : 0 < a) (hβ : 0 < β) (hb : ∀ j ∈ S, 0 ≤ b j)
    (hbβ : ∀ j ∈ S, b j < β)
    (hQ : ∀ (X : ℝ) (E : T → ℝ), (∀ j ∈ S, 0 ≤ E j) → ∑ j ∈ S, E j ≤ X →
      0 ≤ (β * X - ∑ j ∈ S, b j * E j) ^ 2 - a * β * X ^ 2 + a * ∑ j ∈ S, b j * E j ^ 2)
    (hp : IsBias p)
    (hbase : ∀ (G : Network V E) (t : T → V), G.IsBond →
      G.separationProb t p S ^ β ≤ ∏ j ∈ S, G.isolationProb t p S j ^ b j)
    {G : Network V E} (hG : G.IsBond) (t : T → V) :
    G.separationProb t p (insert i S) ^ β ≤
      G.isolationProb t p (insert i S) i ^ a *
        ∏ j ∈ S, G.isolationProb t p (insert i S) j ^ b j := by
  classical
  refine IsBond.induction_at i (P := fun G t => G.separationProb t p (insert i S) ^ β ≤
      G.isolationProb t p (insert i S) i ^ a *
        ∏ j ∈ S, G.isolationProb t p (insert i S) j ^ b j) ?_ ?_ hG t
  · intro G t hG hx
    by_cases hS : ∃ j ∈ S, t j = t i
    · obtain ⟨j, hj, hji⟩ := hS
      rw [G.separationProb_eq_zero_of_eq t (mem_insert_self i S) (mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj)) hji.symm, Real.zero_rpow hβ.ne']
      exact mul_nonneg (Real.rpow_nonneg (G.isolationProb_nonneg t hp _ _) _)
        (prod_nonneg fun j _ => Real.rpow_nonneg (G.isolationProb_nonneg t hp _ _) _)
    push Not at hS
    obtain ⟨hsep, hroot, hfar⟩ := G.isolationProb_insert_of_forall_members t hi hx hS
    rw [hsep, hroot, Real.one_rpow, one_mul, prod_congr rfl fun j hj => by rw [hfar j hj]]
    exact hbase G t hG
  · intro G t e w hG hw he h₀ h₁
    exact separationProb_rpow_le_of_edge t hp hi ha hβ hb hbβ hQ he h₀ fun _ => h₁

/-! ### The golden ratio -/

/-- With unit weights and `β = φ ^ 2` the form of the lift is nonnegative, since
`(β - 1) ^ 2 = β`. -/
theorem goldenRatio_liftForm {ι : Type*} (s : Finset ι) (X : ℝ) (E : ι → ℝ)
    (hE : ∀ j ∈ s, 0 ≤ E j) (hX : ∑ j ∈ s, E j ≤ X) :
    0 ≤ (φ ^ 2 * X - ∑ j ∈ s, 1 * E j) ^ 2 - 1 * φ ^ 2 * X ^ 2 + 1 * ∑ j ∈ s, 1 * E j ^ 2 := by
  have hT : 0 ≤ ∑ j ∈ s, E j := sum_nonneg hE
  have hS : 0 ≤ ∑ j ∈ s, E j ^ 2 := sum_nonneg fun j _ => sq_nonneg (E j)
  have hX0 : 0 ≤ X := hT.trans hX
  have hφ0 : 0 ≤ φ := Real.goldenRatio_pos.le
  have hA : φ * X ≤ φ ^ 2 * X - ∑ j ∈ s, E j := by
    rw [Real.goldenRatio_sq]
    nlinarith
  have hB : (φ * X) ^ 2 ≤ (φ ^ 2 * X - ∑ j ∈ s, E j) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hφ0 hX0) hA 2
  have hC := mul_pow φ X 2
  simp only [one_mul]
  nlinarith

/-- **Isolation inequality with the golden ratio** for a bond network:
`o_S ^ (φ ^ 2) ≤ ∏_{i ∈ S} I_i^S` for every finite set `S` of terminals. -/
theorem separationProb_rpow_goldenRatio_le [Finite V] (hp : IsBias p) (S : Finset T)
    {G : Network V E} (hG : G.IsBond) (t : T → V) :
    G.separationProb t p S ^ (φ ^ 2) ≤ ∏ i ∈ S, G.isolationProb t p S i := by
  classical
  have hβ : (0 : ℝ) < φ ^ 2 := pow_pos Real.goldenRatio_pos 2
  induction S using Finset.induction_on generalizing G t with
  | empty => simp
  | insert i S hi ih =>
    have h := separationProb_rpow_le_of_lift hi one_pos hβ (fun _ _ => zero_le_one)
      (fun _ _ => by nlinarith [Real.one_lt_goldenRatio]) (goldenRatio_liftForm S) hp
      (fun G t hG => by simpa using ih hG t) hG t
    rw [prod_insert hi]
    simpa using h

end Network

/-! ### Laws in the closed law space -/

/-- **Isolation inequality with the golden ratio** in the closed law space of bond percolation:
`μ ⊥ ^ (φ ^ 2) ≤ ∏ᵢ isolProb μ i`. -/
theorem isolProb_goldenRatio {T : Type*} [Fintype T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondClosure T) : μ ⊥ ^ (φ ^ 2) ≤ ∏ i, isolProb μ i := by
  classical
  have hφ : (0 : ℝ) ≤ φ ^ 2 := by positivity
  have hS : IsClosed {μ : Setoid T → ℝ | μ ⊥ ^ (φ ^ 2) ≤ ∏ i, isolProb μ i} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_apply ⊥).rpow_const fun _ => Or.inr hφ
    · exact continuous_finsetProd _ fun i _ => continuous_isolProb i
  refine bondClosure_subset_of_forall_termLaw_mem hS ?_ hμ
  intro n m G p hG hp
  simp only [Set.mem_ofPred_eq]
  rw [Network.termLaw_bot]
  simp only [Network.isolProb_termLaw_eq]
  exact Network.separationProb_rpow_goldenRatio_le hp univ hG Sum.inl

/-- The form of the lift for two far terminals with the weights `β`, `γ`, the exponent `β + γ`,
and a root weight `α ≤ β γ (β + γ) / (β ^ 2 + β γ + γ ^ 2)`. -/
theorem weighted_liftForm {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (h : α * (β ^ 2 + β * γ + γ ^ 2) ≤ β * γ * (β + γ)) {X u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hX : u + v ≤ X) :
    0 ≤ ((β + γ) * X - (β * u + γ * v)) ^ 2 - α * (β + γ) * X ^ 2 +
      α * (β * u ^ 2 + γ * v ^ 2) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ X = u + v + w := ⟨X - u - v, by linarith, by ring⟩
  have hD : 0 < β ^ 2 + β * γ + γ ^ 2 := by positivity
  have hfifth : 0 ≤ β * γ * (β + γ) - α * (β ^ 2 + β * γ + γ ^ 2) := sub_nonneg.2 h
  have hu2 : u ^ 2 ≤ (u + v + w) ^ 2 := pow_le_pow_left₀ hu (by linarith) 2
  have hv2 : v ^ 2 ≤ (u + v + w) ^ 2 := pow_le_pow_left₀ hv (by linarith) 2
  have hX2 : 0 ≤ (β + γ) * (u + v + w) ^ 2 - β * u ^ 2 - γ * v ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hu2 hβ.le, mul_le_mul_of_nonneg_left hv2 hγ.le]
  have key : (β ^ 2 + β * γ + γ ^ 2) *
      (((β + γ) * (u + v + w) - (β * u + γ * v)) ^ 2 - α * (β + γ) * (u + v + w) ^ 2 +
        α * (β * u ^ 2 + γ * v ^ 2)) =
      (γ ^ 2 * u - β ^ 2 * v) ^ 2 + 2 * γ ^ 3 * (β + γ) * u * w +
        2 * β ^ 3 * (β + γ) * v * w + (β + γ) ^ 2 * (β ^ 2 + γ ^ 2) * w ^ 2 +
        (β * γ * (β + γ) - α * (β ^ 2 + β * γ + γ ^ 2)) *
          ((β + γ) * (u + v + w) ^ 2 - β * u ^ 2 - γ * v ^ 2) := by
    ring
  have t2 : 0 ≤ 2 * γ ^ 3 * (β + γ) * u * w := by positivity
  have t3 : 0 ≤ 2 * β ^ 3 * (β + γ) * v * w := by positivity
  have t4 : 0 ≤ (β + γ) ^ 2 * (β ^ 2 + γ ^ 2) * w ^ 2 := by positivity
  have t5 := mul_nonneg hfifth hX2
  have hsum : 0 ≤ (β ^ 2 + β * γ + γ ^ 2) *
      (((β + γ) * (u + v + w) - (β * u + γ * v)) ^ 2 - α * (β + γ) * (u + v + w) ^ 2 +
        α * (β * u ^ 2 + γ * v ^ 2)) := by
    rw [key]
    have t1 := sq_nonneg (γ ^ 2 * u - β ^ 2 * v)
    linarith
  exact (mul_nonneg_iff_of_pos_left hD).1 hsum

/-- **Weighted isolation for three terminals** in a bond network: if
`α (β ^ 2 + β γ + γ ^ 2) ≤ β γ (β + γ)`, then `o ^ (β + γ) ≤ Iᵢ ^ α Iⱼ ^ β Iₖ ^ γ`. -/
theorem Network.separationProb_rpow_le_weighted {V E T : Type*} [Finite V] [Fintype E]
    [DecidableEq E] [DecidableEq T] {p : E → ℝ} (hp : IsBias p) {G : Network V E}
    (hG : G.IsBond) (t : T → V) {i j k : T} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α * (β ^ 2 + β * γ + γ ^ 2) ≤ β * γ * (β + γ)) :
    G.separationProb t p {i, j, k} ^ (β + γ) ≤ G.isolationProb t p {i, j, k} i ^ α *
      G.isolationProb t p {i, j, k} j ^ β * G.isolationProb t p {i, j, k} k ^ γ := by
  have hβγ : 0 < β + γ := add_pos hβ hγ
  have h0 : 0 ≤ G.separationProb t p {i, j, k} := G.separationProb_nonneg t hp _
  rcases hα.eq_or_lt with rfl | hα'
  · -- the root has weight zero: only the two far terminals matter
    have hoj : G.separationProb t p {i, j, k} ≤ G.isolationProb t p {i, j, k} j :=
      G.separationProb_le_isolationProb t hp (by simp)
    have hok : G.separationProb t p {i, j, k} ≤ G.isolationProb t p {i, j, k} k :=
      G.separationProb_le_isolationProb t hp (by simp)
    rw [Real.rpow_zero, one_mul, Real.rpow_add' h0 hβγ.ne']
    exact mul_le_mul (Real.rpow_le_rpow h0 hoj hβ.le) (Real.rpow_le_rpow h0 hok hγ.le)
      (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (G.isolationProb_nonneg t hp _ _) _)
  · have hbj : (if j = j then β else γ) = β := by simp
    have hbk : (if k = j then β else γ) = γ := by simp [hjk.symm]
    have hi : i ∉ ({j, k} : Finset T) := by simp [hij, hik]
    -- the two weights of the far terminals lie in `[0, β + γ)`
    have hw : ∀ l ∈ ({j, k} : Finset T), 0 ≤ (if l = j then β else γ) ∧
        (if l = j then β else γ) < β + γ := fun l _ => by
      split_ifs <;> constructor <;> linarith
    have hQ : ∀ (X : ℝ) (E : T → ℝ), (∀ l ∈ ({j, k} : Finset T), 0 ≤ E l) →
        ∑ l ∈ ({j, k} : Finset T), E l ≤ X →
        0 ≤ ((β + γ) * X - ∑ l ∈ ({j, k} : Finset T), (if l = j then β else γ) * E l) ^ 2 -
          α * (β + γ) * X ^ 2 +
        α * ∑ l ∈ ({j, k} : Finset T), (if l = j then β else γ) * E l ^ 2 := by
      intro X E hE hX
      have hu : 0 ≤ E j := hE j (by simp)
      have hv : 0 ≤ E k := hE k (by simp)
      rw [Finset.sum_pair hjk] at hX
      simp only [Finset.sum_pair hjk, hbk]
      exact weighted_liftForm hβ hγ h hu hv hX
    have hbase : ∀ (G' : Network V E) (t' : T → V), G'.IsBond →
        G'.separationProb t' p {j, k} ^ (β + γ) ≤
          ∏ l ∈ ({j, k} : Finset T), G'.isolationProb t' p {j, k} l ^ (if l = j then β else γ) := by
      intro G' t' _
      have hI_j : G'.isolationProb t' p {j, k} j = G'.separationProb t' p {j, k} :=
        G'.isolationProb_pair t' hjk
      have hI_k : G'.isolationProb t' p {j, k} k = G'.separationProb t' p {j, k} := by
        rw [Finset.pair_comm]
        exact G'.isolationProb_pair t' hjk.symm
      have h0 : 0 ≤ G'.separationProb t' p {j, k} := G'.separationProb_nonneg t' hp _
      rw [Finset.prod_pair hjk, hbj, hbk, hI_j, hI_k]
      exact (Real.rpow_add' h0 hβγ.ne').le
    have h := Network.separationProb_rpow_le_of_lift hi hα' hβγ (fun l hl => (hw l hl).1)
      (fun l hl => (hw l hl).2) hQ hp hbase hG t
    simpa only [Finset.prod_pair hjk, hbk, mul_assoc, ↓reduceIte] using h

/-- **Weighted isolation for three terminals** in the closed law space of bond percolation. -/
theorem isolProb_weighted {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α * (β ^ 2 + β * γ + γ ^ 2) ≤ β * γ * (β + γ)) :
    μ ⊥ ^ (β + γ) ≤ isolProb μ i ^ α * isolProb μ j ^ β * isolProb μ k ^ γ := by
  have hβγ : 0 ≤ β + γ := by linarith
  have hS : IsClosed {μ : Setoid (Fin 3) → ℝ |
      μ ⊥ ^ (β + γ) ≤ isolProb μ i ^ α * isolProb μ j ^ β * isolProb μ k ^ γ} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_apply ⊥).rpow_const fun _ => Or.inr hβγ
    · exact (((continuous_isolProb i).rpow_const fun _ => Or.inr hα).mul
        ((continuous_isolProb j).rpow_const fun _ => Or.inr hβ.le)).mul
        ((continuous_isolProb k).rpow_const fun _ => Or.inr hγ.le)
  refine bondClosure_subset_of_forall_termLaw_mem hS ?_ hμ
  intro n m G p hG hp
  have key : ∀ a b c x : Fin 3, a ≠ b → a ≠ c → b ≠ c → x = a ∨ x = b ∨ x = c := by decide
  have huniv : (univ : Finset (Fin 3)) = {i, j, k} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact key i j k x hij hik hjk
  simp only [Set.mem_ofPred_eq]
  rw [Network.termLaw_bot]
  simp only [Network.isolProb_termLaw_eq]
  rw [huniv]
  exact Network.separationProb_rpow_le_weighted hp hG Sum.inl hij hik hjk hα hβ hγ h

end Percolation
