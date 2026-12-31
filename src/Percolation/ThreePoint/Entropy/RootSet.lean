/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.BHK
public import Percolation.Network.EdgeInduction
public import Percolation.ThreePoint.Defs
public import Percolation.ThreePoint.Entropy.Potential

/-!
# The entropy potential of a root set

Outline: `GUIDE.md` §7.6. Source: the entropy bound for three-terminal laws of bond percolation,
§§2–4.

Let `a`, `c` be vertices of a finite bond network and `U` a root set. The entropy potential
`Network.rootSetPotential` evaluates `entropyPotential` at `u = P(a ≁ U)`, `δ = P(a ≁ U, c ∼ U)`,
the probability `t` of `c ∼ U` after the edges at `a` have been deleted, `y = P(c ∼ U ∪ {a})`, and
`σ = P(a ∼ U, c ∼ U)`. It is nonnegative for every root set `U ∌ a`
(`Network.rootSetPotential_nonneg`), by induction over the edges at `U`
(`Network.induction_rootSet`). An edge between `U` and another vertex `w ≠ a` is handled by the
concavity of the potential along the edge (`concaveOn_entropyPotential`); the local inequality that
it needs is `Network.entropy_local_inequality`, which rests on the repulsion of the separated
clusters of `a` and `U` (`Network.defect_repulsion`). An edge between `U` and `a` only scales the
potential (`entropyPotential_scale`). When `c` enters `U`, the potential is
`(c₁ - c₂) u log (1 / u) ≥ 0`.

`Network.concaveOn_entropyPotential_update` is the concavity along an edge for the potential
`δ * (c₁ * log (1 / δ) + c₂ * log u) - (σ - (1 - u) * y)`, in which `t` is replaced by `1`. For one
root `b` the number `σ - (1 - u) y` is the covariance of the events `a ∼ b` and `c ∼ {a, b}`.
-/

@[expose] public section

open BernoulliCube Finset Real
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### The potential of a root set -/

/-- **The entropy potential of a root set.** For the root `a`, the vertex `c` and the root set `U`,
`entropyPotential` at `u = P(a ≁ U)`, `δ = P(a ≁ U, c ∼ U)`, the probability `t` of `c ∼ U` after
the edges at `a` have been deleted, `y = P(c ∼ U ∪ {a})`, and `σ = P(a ∼ U, c ∼ U)`. -/
noncomputable def rootSetPotential (p : E → ℝ) (c₁ c₂ : ℝ) (a c : V) (U : Finset V) : ℝ :=
  entropyPotential c₁ c₂ (bernProb p {ω | a ∉ G.cluster ω U})
    (bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U})
    (bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) U})
    (bernProb p {ω | c ∈ G.cluster ω (insert a U)})
    (bernProb p {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U})

/-- Unfolding of `Network.rootSetPotential`. -/
theorem rootSetPotential_def (p : E → ℝ) (c₁ c₂ : ℝ) (a c : V) (U : Finset V) :
    G.rootSetPotential p c₁ c₂ a c U =
      entropyPotential c₁ c₂ (bernProb p {ω | a ∉ G.cluster ω U})
        (bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U})
        (bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) U})
        (bernProb p {ω | c ∈ G.cluster ω (insert a U)})
        (bernProb p {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U}) :=
  rfl

section Facts

variable {p : E → ℝ} (hp : IsBias p) {a c : V}
include hp

/-- The defect is at most `t`: on `a ≁ U` the deletion of the edges at `a` does not change the
cluster of `U`. -/
theorem bernProb_defect_le_deleted (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} ≤
      bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) U} := by
  refine bernProb_mono hp fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hd : Disjoint U (G.cluster ω {a}) :=
    G.disjoint_cluster_comm.2 (Finset.disjoint_singleton_left.2 hω.1)
  rw [G.cluster_avoid_of_subset (G.subset_cluster ω {a}) hd]
  exact hω.2

/-- `t` grows with the root set. -/
theorem bernProb_deleted_mono {U U' : Finset V} (h : U ⊆ U') :
    bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) U} ≤
      bernProb p {ω | c ∈ G.cluster (G.avoid {a} ω) U'} :=
  bernProb_mono hp fun _ hω => G.cluster_mono_right _ h hω

omit [DecidableEq V] in
/-- `u = P(a ≁ U)` decreases as the root set grows. -/
theorem bernProb_not_mem_cluster_anti {U U' : Finset V} (h : U ⊆ U') :
    bernProb p {ω | a ∉ G.cluster ω U'} ≤ bernProb p {ω | a ∉ G.cluster ω U} :=
  bernProb_mono hp fun _ hω ha => hω (G.cluster_mono_right _ h ha)

omit [DecidableEq V] in
/-- `y = P(c ∼ U ∪ {a})` grows with the root set. -/
theorem bernProb_mem_cluster_mono {U U' : Finset V} (h : U ⊆ U') :
    bernProb p {ω | c ∈ G.cluster ω U} ≤ bernProb p {ω | c ∈ G.cluster ω U'} :=
  bernProb_mono hp fun _ hω => G.cluster_mono_right _ h hω

end Facts

/-! ### The local inequality -/

section Local

variable {p : E → ℝ} (hp : IsBias p) {a c w : V}
include hp

omit hp [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- If `c ∼ w`, then `c ∉ cl(X)` exactly when `cl(w)` is disjoint from `X`. -/
private theorem not_mem_cluster_iff_disjoint {ω : E → Bool} {c w : V} {X : Finset V}
    (h : c ∈ G.cluster ω {w}) : c ∉ G.cluster ω X ↔ Disjoint (G.cluster ω {w}) X := by
  classical
  rw [G.mem_cluster_iff_inter_nonempty, G.cluster_singleton_eq h,
    Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm, Finset.not_nonempty_iff_eq_empty]

omit hp in
/-- The propositional identity behind `Network.bernProb_defect_insert`. -/
private theorem defect_insert_prop {P Q R S T : Prop} (f1 : Q → (S ↔ T)) (f2 : S → (Q ↔ T)) :
    (¬(Q ∨ P) ∧ (S ∨ R)) ∨ (¬P ∧ Q ∧ R) ↔ (¬P ∧ R) ∨ ((S ∧ ¬(T ∨ R)) ∧ ¬P) := by
  tauto

omit hp in
/-- Adding the root `w`: `a ≁ U` is destroyed exactly when `a ∼ w`. -/
theorem bernProb_not_mem_cluster_insert (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω U} = bernProb p {ω | a ∉ G.cluster ω (insert w U)} +
      bernProb p {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w}} := by
  have hd : Disjoint {ω | a ∉ G.cluster ω (insert w U)}
      {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w}} :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      h1 (G.mem_cluster_insert.2 (Or.inl h2.2))
  rw [← bernProb_union_disjoint p hd]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, G.mem_cluster_insert]
  tauto

omit hp in
/-- Adding the root `w`: `c ∼ U ∪ {a}` is created exactly when `c ∼ w` and `c ≁ U ∪ {a}`. -/
theorem bernProb_mem_cluster_insert (U : Finset V) :
    bernProb p {ω | c ∈ G.cluster ω (insert a (insert w U))} =
      bernProb p {ω | c ∈ G.cluster ω (insert a U)} +
        bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)} := by
  have hd : Disjoint {ω | c ∈ G.cluster ω (insert a U)}
      {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)} :=
    Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1
  rw [← bernProb_union_disjoint p hd, Finset.insert_comm a w U]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, G.mem_cluster_insert]
  tauto

omit hp in
/-- Adding the root `w`: the defect is created on `c ∼ w`, `c ≁ U ∪ {a}`, `a ≁ U`, and it is
destroyed on `a ∼ w`, `a ≁ U`, `c ∼ U`. -/
theorem bernProb_defect_insert (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω (insert w U) ∧ c ∈ G.cluster ω (insert w U)} +
        bernProb p {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w} ∧ c ∈ G.cluster ω U} =
      bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} +
        bernProb p {ω | (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧
          a ∉ G.cluster ω U} := by
  have hD1 : Disjoint {ω | a ∉ G.cluster ω (insert w U) ∧ c ∈ G.cluster ω (insert w U)}
      {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w} ∧ c ∈ G.cluster ω U} :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      h1.1 (G.mem_cluster_insert.2 (Or.inl h2.2.1))
  have hD0 : Disjoint {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U}
      {ω | (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧ a ∉ G.cluster ω U} :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      h2.1.2 (G.mem_cluster_insert.2 (Or.inr h1.2))
  rw [← bernProb_union_disjoint p hD1, ← bernProb_union_disjoint p hD0]
  congr 1
  ext ω
  have f1 : a ∈ G.cluster ω {w} → (c ∈ G.cluster ω {w} ↔ c ∈ G.cluster ω {a}) :=
    fun h => by rw [G.cluster_singleton_eq h]
  have f2 : c ∈ G.cluster ω {w} → (a ∈ G.cluster ω {w} ↔ c ∈ G.cluster ω {a}) :=
    fun h => by rw [← G.cluster_singleton_eq h, G.mem_cluster_comm]
  simp only [Set.mem_union, Set.mem_ofPred_eq, G.mem_cluster_insert]
  exact defect_insert_prop f1 f2

omit [DecidableEq V] in
/-- **Repulsion** of the clusters of `a` and `U` given `a ≁ U`, for `w` in the first and `c` in the
second. -/
theorem defect_repulsion (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω U} *
        bernProb p {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w} ∧ c ∈ G.cluster ω U} ≤
      bernProb p {ω | a ∉ G.cluster ω U ∧ a ∈ G.cluster ω {w}} *
        bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} := by
  classical
  have hA : IsUpperSet {S : Finset V | w ∈ S} := fun _ _ h hS => h hS
  have hB : IsUpperSet {S : Finset V | c ∈ S} := fun _ _ h hS => h hS
  have h := G.bernProb_disjoint_cluster_inter_le hp {a} U hA hB
  have e1 : G.avoidProb p {a} U = bernProb p {ω | a ∉ G.cluster ω U} := by
    rw [avoidProb_apply]
    simp only [Finset.disjoint_singleton_left]
    exact bernExp_ite_one p _
  have hdc : ∀ ω, Disjoint U (G.cluster ω {a}) ↔ a ∉ G.cluster ω U := fun ω => by
    rw [G.disjoint_cluster_comm, Finset.disjoint_singleton_left]
  have hwa : ∀ ω, w ∈ G.cluster ω {a} ↔ a ∈ G.cluster ω {w} := fun ω => G.mem_cluster_comm
  rw [e1] at h
  simpa only [Set.mem_ofPred_eq, Finset.disjoint_singleton_left, hdc, hwa] using h

/-- **The fresh exterior of the cluster of `w`.** Given that the cluster of `w` contains `c` and
avoids `U ∪ {a}`, the event `a ≁ U` is decided off this cluster, where it is at least as likely as
in a fresh configuration. -/
theorem fresh_le_defect (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω U} *
        bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)} ≤
      bernProb p {ω | (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧
        a ∉ G.cluster ω U} := by
  classical
  have key := G.bernExp_cluster_fresh p ∅ {w}
    (fun W => if c ∈ W ∧ Disjoint W (insert a U) then (1 : ℝ) else 0)
    (fun _ ω' => if a ∉ G.cluster ω' U then (1 : ℝ) else 0)
  simp only [G.avoid_empty] at key
  have hcond : ∀ ω : E → Bool, (c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U)) ↔
      c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U) := fun ω => by
    by_cases hc : c ∈ G.cluster ω {w}
    · simp only [hc, true_and, G.not_mem_cluster_iff_disjoint hc, iff_self]
    · simp only [hc, false_and, iff_self]
  have hpt : ∀ ω : E → Bool,
      (if c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U) then (1 : ℝ) else 0) *
          (if a ∉ G.cluster (G.avoid (G.cluster ω {w}) ω) U then (1 : ℝ) else 0) =
        if (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧ a ∉ G.cluster ω U then
          (1 : ℝ) else 0 := by
    intro ω
    by_cases h : c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U)
    · have hav := G.cluster_avoid_of_subset (subset_refl (G.cluster ω {w}))
        (h.2.mono_right (Finset.subset_insert a U)).symm
      have h' := (G.not_mem_cluster_iff_disjoint h.1).2 h.2
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), one_mul, hav]
      simp only [h.1, h', not_false_eq_true, true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]
      split_ifs with h2
      · exact (h ⟨h2.1.1, (G.not_mem_cluster_iff_disjoint h2.1.1).1 h2.1.2⟩).elim
      · rfl
  have hPF : bernExp p (fun ω => if c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U)
      then (1 : ℝ) else 0) =
      bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)} := by
    refine (bernExp_congr p fun ω => ?_).trans (bernExp_ite_one p _)
    exact if_congr (hcond ω) rfl rfl
  have hinner : ∀ W : Finset V, bernProb p {ω | a ∉ G.cluster ω U} ≤
      bernExp p (fun ω' => if a ∉ G.cluster (G.avoid W ω') U then (1 : ℝ) else 0) := by
    intro W
    have hsub : {ω' | a ∉ G.cluster ω' U} ⊆ {ω' | a ∉ G.cluster (G.avoid W ω') U} :=
      fun _ hω h => hω (G.cluster_mono (G.avoid_le W _) U h)
    exact (bernProb_mono hp hsub).trans_eq (bernExp_ite_one p _).symm
  calc bernProb p {ω | a ∉ G.cluster ω U} *
        bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)}
      = bernExp p (fun ω => bernProb p {ω | a ∉ G.cluster ω U} *
          (if c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U) then (1 : ℝ)
            else 0)) := by
        rw [← hPF, bernExp_const_mul]
    _ ≤ bernExp p (fun ω => (if c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U)
          then (1 : ℝ) else 0) * bernExp p (fun ω' =>
            if a ∉ G.cluster (G.avoid (G.cluster ω {w}) ω') U then (1 : ℝ) else 0)) :=
        bernExp_mono hp fun ω => by
          split_ifs with h
          · rw [mul_one, one_mul]
            exact hinner _
          · simp
    _ = bernExp p (fun ω => (if c ∈ G.cluster ω {w} ∧ Disjoint (G.cluster ω {w}) (insert a U)
          then (1 : ℝ) else 0) *
            (if a ∉ G.cluster (G.avoid (G.cluster ω {w}) ω) U then (1 : ℝ) else 0)) := key.symm
    _ = bernProb p {ω | (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧
          a ∉ G.cluster ω U} := (bernExp_congr p hpt).trans (bernExp_ite_one p _)

/-- **The local inequality** (Lemma 1 of the source). Let `u`, `δ`, `y` be the numbers of the
potential for the root sets `U` (index `0`) and `insert w U` (index `1`). Then
`u₀ ^ 2 (y₁ - y₀) ≤ u₀ δ₁ - u₁ δ₀`. -/
theorem entropy_local_inequality (U : Finset V) :
    bernProb p {ω | a ∉ G.cluster ω U} ^ 2 *
        (bernProb p {ω | c ∈ G.cluster ω (insert a (insert w U))} -
          bernProb p {ω | c ∈ G.cluster ω (insert a U)}) ≤
      bernProb p {ω | a ∉ G.cluster ω U} *
          bernProb p {ω | a ∉ G.cluster ω (insert w U) ∧ c ∈ G.cluster ω (insert w U)} -
        bernProb p {ω | a ∉ G.cluster ω (insert w U)} *
          bernProb p {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} := by
  have hu := G.bernProb_not_mem_cluster_insert (p := p) (a := a) (w := w) U
  have hy := G.bernProb_mem_cluster_insert (p := p) (a := a) (c := c) (w := w) U
  have hd := G.bernProb_defect_insert (p := p) (a := a) (c := c) (w := w) U
  have hrep := G.defect_repulsion hp (a := a) (c := c) (w := w) U
  have hfresh := G.fresh_le_defect hp (a := a) (c := c) (w := w) U
  have hu0 := bernProb_nonneg hp {ω | a ∉ G.cluster ω U}
  set u₀ := bernProb p {ω | a ∉ G.cluster ω U}
  rw [hy, add_sub_cancel_left]
  -- `u₀ δ₁ - u₁ δ₀ = u₀ (δ₁ - δ₀) + (u₀ - u₁) δ₀`
  calc u₀ ^ 2 * bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)}
      = u₀ * (u₀ * bernProb p {ω | c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)}) := by ring
    _ ≤ u₀ * bernProb p {ω | (c ∈ G.cluster ω {w} ∧ c ∉ G.cluster ω (insert a U)) ∧
          a ∉ G.cluster ω U} := mul_le_mul_of_nonneg_left hfresh hu0
    _ ≤ _ := by linear_combination (-u₀) * hd + hrep - bernProb p {ω | a ∉ G.cluster ω U ∧
          c ∈ G.cluster ω U} * hu

end Local

/-! ### The induction -/

section Induction

variable {p : E → ℝ} (hp : IsBias p) {c₁ c₂ : ℝ} {a c : V}
include hp

omit hp in
/-- **Peeling an edge at a root set.** If `U ∪ e = U'`, the peeled probability of a predicate on the
cluster of `U` is the mixture of its values on `G.erase e` at `U` and at `U'`. -/
private theorem bernProb_cluster_peel_union (p : E → ℝ) {e : E} {U U' : Finset V}
    (hU : ¬Disjoint (G.members e) U) (hw : U ∪ G.members e = U') (P : Finset V → Prop) :
    bernProb p {ω | P (G.cluster ω U)} =
      (1 - p e) * bernProb p {ω | P ((G.erase e).cluster ω U)} +
        p e * bernProb p {ω | P ((G.erase e).cluster ω U')} := by
  rw [G.bernProb_cluster_peel p hU P, hw]
/-- **The vertex `c` is a root.** Then the potential is `(c₁ - c₂) u log (1 / u)`. -/
theorem rootSetPotential_nonneg_of_mem (hc : c₂ ≤ c₁) {U : Finset V} (hcU : c ∈ U) :
    0 ≤ G.rootSetPotential p c₁ c₂ a c U := by
  have h1 : {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} = {ω | a ∉ G.cluster ω U} :=
    Set.ext fun ω => ⟨fun h => h.1, fun h => ⟨h, G.subset_cluster ω U hcU⟩⟩
  have h2 : {ω | c ∈ G.cluster (G.avoid {a} ω) U} = Set.univ :=
    Set.eq_univ_of_forall fun ω => G.subset_cluster _ U hcU
  have h3 : {ω | c ∈ G.cluster ω (insert a U)} = Set.univ :=
    Set.eq_univ_of_forall fun ω => G.subset_cluster ω (insert a U) (Finset.mem_insert_of_mem hcU)
  have h4 : {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U} = {ω | a ∉ G.cluster ω U}ᶜ :=
    Set.ext fun ω => ⟨fun h hn => hn h.1, fun h => ⟨not_not.1 h, G.subset_cluster ω U hcU⟩⟩
  rw [G.rootSetPotential_def, h1, h2, h3, h4, bernProb_univ, bernProb_compl]
  exact entropyPotential_self_nonneg hc (bernProb_nonneg hp _) (bernProb_le_one hp _)

omit hp in
/-- **No edge meets the root set.** Then the cluster of `U` is `U`, and the potential vanishes when
`a, c ∉ U`. -/
theorem rootSetPotential_nonneg_of_disjoint {U : Finset V} (ha : a ∉ U) (hcU : c ∉ U)
    (h : ∀ e, Disjoint (G.members e) U) : 0 ≤ G.rootSetPotential p c₁ c₂ a c U := by
  have hcl : ∀ ω, G.cluster ω U = U := fun ω =>
    Finset.Subset.antisymm (G.cluster_subset subset_rfl fun e _ hd => absurd (h e) hd)
      (G.subset_cluster ω U)
  have h1 : {ω | a ∉ G.cluster ω U} = Set.univ :=
    Set.eq_univ_of_forall fun ω => by simp only [Set.mem_ofPred_eq, hcl ω]; exact ha
  have h2 : {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, hcl ω, Set.mem_empty_iff_false, iff_false]
    exact fun h => hcU h.2
  have h3 : {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, hcl ω, Set.mem_empty_iff_false, iff_false]
    exact fun h => hcU h.2
  rw [G.rootSetPotential_def, h1, h2, h3, bernProb_univ, bernProb_empty, entropyPotential_zero]
  simp

/-- **An edge `{a, x}` with `x ∈ U`.** When it is open, `a` joins `U`; the potential with the
edge is at least `1 - p e` times the potential without it. -/
theorem rootSetPotential_nonneg_of_root_edge (hc : c₂ ≤ c₁) {U : Finset V} {e : E} {x : V}
    (hx : x ∈ U) (he : G.members e = {a, x})
    (h₀ : 0 ≤ (G.erase e).rootSetPotential p c₁ c₂ a c U) :
    0 ≤ G.rootSetPotential p c₁ c₂ a c U := by
  have hae : a ∈ G.members e := by rw [he]; simp
  have hU : ¬Disjoint (G.members e) U := Finset.not_disjoint_iff.2 ⟨x, by rw [he]; simp, hx⟩
  have hUa : ¬Disjoint (G.members e) (insert a U) := fun h =>
    hU (h.mono_right (Finset.subset_insert a U))
  have hUm : U ∪ G.members e = insert a U := by
    rw [he, Finset.union_insert, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hx)]
  have hUm' : insert a U ∪ G.members e = insert a U :=
    Finset.union_eq_left.2 (by rw [he]; simp [hx])
  -- the clusters at `insert a U` contain `a`, so the peeled terms with `a ∉` vanish
  have hA : ∀ ω, a ∈ (G.erase e).cluster ω (insert a U) := fun ω =>
    (G.erase e).subset_cluster ω _ (Finset.mem_insert_self a U)
  have hE : {ω | a ∉ (G.erase e).cluster ω (insert a U)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω h => h (hA ω)
  have hE2 : {ω | a ∉ (G.erase e).cluster ω (insert a U) ∧
      c ∈ (G.erase e).cluster ω (insert a U)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω h => h.1 (hA ω)
  have hσ2 : {ω | a ∈ (G.erase e).cluster ω (insert a U) ∧
      c ∈ (G.erase e).cluster ω (insert a U)} = {ω | c ∈ (G.erase e).cluster ω (insert a U)} :=
    Set.ext fun ω => and_iff_right_of_imp fun _ => hA ω
  have hu := G.bernProb_cluster_peel_union p hU hUm (fun K => a ∉ K)
  rw [hE, bernProb_empty, mul_zero, add_zero] at hu
  have hδ := G.bernProb_cluster_peel_union p hU hUm (fun K => a ∉ K ∧ c ∈ K)
  rw [hE2, bernProb_empty, mul_zero, add_zero] at hδ
  have hy : bernProb p {ω | c ∈ G.cluster ω (insert a U)} =
      bernProb p {ω | c ∈ (G.erase e).cluster ω (insert a U)} := by
    rw [G.bernProb_cluster_peel_union p hUa hUm' (fun K => c ∈ K)]
    ring
  have hσ := G.bernProb_cluster_peel_union p hU hUm (fun K => a ∈ K ∧ c ∈ K)
  rw [hσ2] at hσ
  have hT : ∀ ω, G.cluster (G.avoid {a} ω) U =
      (G.erase e).cluster ((G.erase e).avoid {a} ω) U := by
    intro ω
    have hc0 : G.avoid {a} ω e = false := by
      simp [avoid_apply, Finset.disjoint_singleton_right, hae]
    have hupd : G.avoid {a} ω = Function.update ((G.erase e).avoid {a} ω) e false := by
      funext f
      rcases eq_or_ne f e with rfl | hf
      · simp [hc0]
      · simp [avoid_apply, hf]
    rw [G.cluster_eq_erase_of_closed hc0 U, hupd, G.erase_cluster_update]
  have hδ0 : 0 ≤ bernProb p {ω | a ∉ (G.erase e).cluster ω U ∧ c ∈ (G.erase e).cluster ω U} :=
    bernProb_nonneg hp _
  have hδu : bernProb p {ω | a ∉ (G.erase e).cluster ω U ∧ c ∈ (G.erase e).cluster ω U} ≤
      bernProb p {ω | a ∉ (G.erase e).cluster ω U} :=
    bernProb_mono hp fun _ hω => hω.1
  have hδt := (G.erase e).bernProb_defect_le_deleted hp (a := a) (c := c) U
  rw [G.rootSetPotential_def, hu, hδ, hy, hσ]
  simp only [hT]
  rw [(G.erase e).rootSetPotential_def] at h₀
  exact (mul_nonneg (sub_nonneg.2 (hp e).2) h₀).trans
    (entropyPotential_scale hc (hp e).1 (hp e).2 hδ0 hδu hδt)

/-- **An edge between `U` and a vertex `w ≠ a`.** The potential is concave in the probability
of the edge, so it is nonnegative when it is nonnegative without the edge and with `w` added to the
roots. -/
theorem rootSetPotential_nonneg_of_edge (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    {U : Finset V} {e : E} {w : V} (he : ¬Disjoint (G.members e) U) (hea : a ∉ G.members e)
    (hw : U ∪ G.members e = insert w U)
    (h₀ : 0 ≤ (G.erase e).rootSetPotential p c₁ c₂ a c U)
    (h₁ : 0 ≤ (G.erase e).rootSetPotential p c₁ c₂ a c (insert w U)) :
    0 ≤ G.rootSetPotential p c₁ c₂ a c U := by
  have hUa : ¬Disjoint (G.members e) (insert a U) := fun h =>
    he (h.mono_right (Finset.subset_insert a U))
  have hUa' : insert a U ∪ G.members e = insert a (insert w U) := by
    rw [Finset.insert_union, hw]
  have hS : Disjoint (G.members e) {a} := Finset.disjoint_singleton_right.2 hea
  have hUw : U ⊆ insert w U := Finset.subset_insert w U
  have hu := G.bernProb_cluster_peel_union p he hw (fun K => a ∉ K)
  have hδ := G.bernProb_cluster_peel_union p he hw (fun K => a ∉ K ∧ c ∈ K)
  have hσ := G.bernProb_cluster_peel_union p he hw (fun K => a ∈ K ∧ c ∈ K)
  have hy := G.bernProb_cluster_peel_union p hUa hUa' (fun K => c ∈ K)
  have ht := G.bernProb_cluster_avoid_peel p hS he (fun K => c ∈ K)
  rw [hw] at ht
  rw [(G.erase e).rootSetPotential_def] at h₀
  rw [(G.erase e).rootSetPotential_def] at h₁
  rw [G.rootSetPotential_def, hu, hδ, ht, hy, hσ]
  have hdu₀ : bernProb p {ω | a ∉ (G.erase e).cluster ω U ∧ c ∈ (G.erase e).cluster ω U} ≤
      bernProb p {ω | a ∉ (G.erase e).cluster ω U} :=
    bernProb_mono hp fun _ hω => hω.1
  have hdu₁ : bernProb p {ω | a ∉ (G.erase e).cluster ω (insert w U) ∧
      c ∈ (G.erase e).cluster ω (insert w U)} ≤
      bernProb p {ω | a ∉ (G.erase e).cluster ω (insert w U)} :=
    bernProb_mono hp fun _ hω => hω.1
  exact entropyPotential_nonneg_of_ends hc₂ hc₁ (bernProb_nonneg hp _)
    ((G.erase e).bernProb_not_mem_cluster_anti hp hUw) (bernProb_le_one hp _)
    ((G.erase e).bernProb_deleted_mono hp hUw) (bernProb_le_one hp _) (bernProb_nonneg hp _)
    (bernProb_nonneg hp _) hdu₀ hdu₁
    ((G.erase e).bernProb_defect_le_deleted hp (a := a) (c := c) U)
    ((G.erase e).bernProb_defect_le_deleted hp (a := a) (c := c) (insert w U))
    ((G.erase e).bernProb_mem_cluster_mono hp (Finset.insert_subset_insert a hUw))
    ((G.erase e).entropy_local_inequality hp (a := a) (c := c) (w := w) U) h₀ h₁
    ⟨(hp e).1, (hp e).2⟩

/-- **The entropy potential is nonnegative** for every root set `U ∌ a` of a bond network. -/
theorem rootSetPotential_nonneg (hG : G.IsBond) (hc₂ : 2 < c₂) (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁)
    {U : Finset V} (ha : a ∉ U) : 0 ≤ G.rootSetPotential p c₁ c₂ a c U := by
  have hc : c₂ ≤ c₁ := le_trans (le_add_of_nonneg_right
    (one_div_nonneg.2 (sub_nonneg.2 hc₂.le))) hc₁
  induction G, U using induction_rootSet with
  | base G U h =>
    by_cases hcU : c ∈ U
    · exact G.rootSetPotential_nonneg_of_mem hp hc hcU
    · exact G.rootSetPotential_nonneg_of_disjoint ha hcU h
  | step G U e he ih₀ ih₁ =>
    by_cases hcU : c ∈ U
    · exact G.rootSetPotential_nonneg_of_mem hp hc hcU
    by_cases hea : a ∈ G.members e
    · obtain ⟨x, hx, hex⟩ := hG.exists_eq_pair ha he hea
      exact G.rootSetPotential_nonneg_of_root_edge hp hc hx hex (ih₀ (hG.erase e) ha)
    · obtain ⟨w, -, hwU⟩ := hG.exists_union_eq_insert he
      have ha' : a ∉ U ∪ G.members e := by simp [ha, hea]
      exact G.rootSetPotential_nonneg_of_edge hp hc₂ hc₁ he hea hwU (ih₀ (hG.erase e) ha)
        (hwU ▸ ih₁ (hG.erase e) ha')

end Induction

/-! ### One edge, for a potential with a larger first term -/

/-- **One step of the entropy bound.** Let the hyperedge `e` meet the root set `U` and add one
vertex `w ≠ a` to it. Then the potential
`δ * (c₁ * log (1 / δ) + c₂ * log u) - (σ - (1 - u) * y)` is a concave function of the probability
of `e`. -/
theorem concaveOn_entropyPotential_update {p : E → ℝ} (hp : IsBias p) {c₁ c₂ : ℝ} (hc₂ : 2 < c₂)
    (hc₁ : c₂ + 1 / (c₂ - 2) ≤ c₁) {a : V} (c : V) {U : Finset V} {e : E} {w : V}
    (he : ¬Disjoint (G.members e) U) (hw : U ∪ G.members e = insert w U) :
    ConcaveOn ℝ (Set.Icc 0 1) fun r => entropyPotential c₁ c₂
      (bernProb (Function.update p e r) {ω | a ∉ G.cluster ω U})
      (bernProb (Function.update p e r) {ω | a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U}) 1
      (bernProb (Function.update p e r) {ω | c ∈ G.cluster ω (insert a U)})
      (bernProb (Function.update p e r) {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U}) := by
  have hUa : ¬Disjoint (G.members e) (insert a U) := fun h =>
    he (h.mono_right (subset_insert a U))
  have hUa' : insert a U ∪ G.members e = insert a (insert w U) := by rw [insert_union, hw]
  have hUw : U ⊆ insert w U := subset_insert w U
  simp only [fun r => G.bernProb_cluster_update p he (fun K => a ∉ K) r,
    fun r => G.bernProb_cluster_update p he (fun K => a ∉ K ∧ c ∈ K) r,
    fun r => G.bernProb_cluster_update p he (fun K => a ∈ K ∧ c ∈ K) r,
    fun r => G.bernProb_cluster_update p hUa (fun K => c ∈ K) r, hw, hUa']
  have hdu : ∀ W : Finset V,
      bernProb p {ω | a ∉ (G.erase e).cluster ω W ∧ c ∈ (G.erase e).cluster ω W} ≤
        bernProb p {ω | a ∉ (G.erase e).cluster ω W} := fun W =>
    bernProb_mono hp fun _ hω => hω.1
  have h := concaveOn_entropyPotential hc₂ hc₁ (t₀ := 1) (t₁ := 1)
    (σ₀ := bernProb p {ω | a ∈ (G.erase e).cluster ω U ∧ c ∈ (G.erase e).cluster ω U})
    (σ₁ := bernProb p {ω | a ∈ (G.erase e).cluster ω (insert w U) ∧
      c ∈ (G.erase e).cluster ω (insert w U)}) (bernProb_nonneg hp _)
    ((G.erase e).bernProb_not_mem_cluster_anti hp hUw) (bernProb_le_one hp _) le_rfl le_rfl
    (bernProb_nonneg hp _) (bernProb_nonneg hp _) (hdu U) (hdu _)
    (bernProb_le_one hp _) (bernProb_le_one hp _)
    ((G.erase e).bernProb_mem_cluster_mono hp (insert_subset_insert a hUw))
    ((G.erase e).entropy_local_inequality hp (a := a) (c := c) (w := w) U)
  simpa only [mul_one, sub_add_cancel] using h


end Network

end Percolation
