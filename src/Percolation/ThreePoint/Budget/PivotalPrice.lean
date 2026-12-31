/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.DepthFirst
public import Percolation.ThreePoint.Entropy.Basic

/-!
# The price of a covariance in pivotal edges

Let `a`, `b`, `c` be vertices of a finite bond network, `v` the covariance of the events `a ∼ b` and
`a ∼ c`, and `q = P(a ∼ b)`. The defect is the event that `b` and `c` are joined and `a` is not
joined to them. On this event call an edge pivotal when it is open and its closing separates `b`
from `c`.

* `Network.bernCov_conn_le_exploration`: explore the cluster of `b`, by any rule, without reading an
  edge at `a`. Then `v` is at most the mean of `q + ∑ g, (1 - p g) * α g` over the defect event,
  where `g` runs over the pivotal edges and `α g` is the risk of `g` at the moment when it was read.
* `Network.bernCov_conn_le_pivotal`: `v` is at most the mean of `q + ∑ g, (1 - p g)` over the defect
  event.

The proof is an induction over the exploration for a root set `U` in place of `b`
(`Network.rootSetCov_le_charge`). It follows the covariance `Network.rootSetCov` of the events
`a ∼ U` and `c ∼ U ∪ {a}`. One reading changes its mean by `p e * (1 - p e)` times the product of
two effects of the edge `e`, and `Network.fresh_le_defect` bounds this product by the risk of `e`
times the probability that `e` becomes a pivotal edge of a defect.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### The covariance that is followed -/

/-- The covariance of the events `a ∼ U` and `c ∼ U ∪ {a}`; the event `a ∼ U ∼ c` is their
intersection. -/
noncomputable def rootSetCov (p : E → ℝ) (a c : V) (U : Finset V) : ℝ :=
  bernProb p {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U} -
    (1 - bernProb p {ω | a ∉ G.cluster ω U}) * bernProb p {ω | c ∈ G.cluster ω (insert a U)}

/-- Unfolding of `Network.rootSetCov`. -/
theorem rootSetCov_def (p : E → ℝ) (a c : V) (U : Finset V) : G.rootSetCov p a c U =
    bernProb p {ω | a ∈ G.cluster ω U ∧ c ∈ G.cluster ω U} -
      (1 - bernProb p {ω | a ∉ G.cluster ω U}) * bernProb p {ω | c ∈ G.cluster ω (insert a U)} :=
  rfl

/-- **One reading.** Let the hyperedge `e` meet the root set `U`. The covariance is the mean of the
covariances for `e` closed and open, plus `p e * (1 - p e)` times the product of the effects of `e`
on the two events. -/
theorem rootSetCov_peel (p : E → ℝ) (a c : V) {U : Finset V} {e : E}
    (he : ¬Disjoint (G.members e) U) :
    G.rootSetCov p a c U = (1 - p e) * (G.erase e).rootSetCov p a c U +
      p e * (G.erase e).rootSetCov p a c (U ∪ G.members e) + p e * (1 - p e) *
        (bernProb p {ω | a ∉ (G.erase e).cluster ω U} -
          bernProb p {ω | a ∉ (G.erase e).cluster ω (U ∪ G.members e)}) *
        (bernProb p {ω | c ∈ (G.erase e).cluster ω (insert a (U ∪ G.members e))} -
          bernProb p {ω | c ∈ (G.erase e).cluster ω (insert a U)}) := by
  have hUa : ¬Disjoint (G.members e) (insert a U) := fun h =>
    he (h.mono_right (subset_insert a U))
  simp only [rootSetCov_def]
  rw [G.bernProb_cluster_peel p he (fun K => a ∈ K ∧ c ∈ K),
    G.bernProb_cluster_peel p he (fun K => a ∉ K), G.bernProb_cluster_peel p hUa (fun K => c ∈ K),
    insert_union]
  ring

/-- **Nothing is left at the end.** If every hyperedge that meets `U` contains `a` or lies in `U`,
then the covariance vanishes. -/
theorem rootSetCov_eq_zero (hG : G.IsBond) (p : E → ℝ) {a : V} (c : V) {U : Finset V} (ha : a ∉ U)
    (h : ∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e ∨ G.members e ⊆ U) :
    G.rootSetCov p a c U = 0 := by
  -- induction over the hyperedges at `U`; the root set does not change
  have key : ∀ (G : Network V E) (W : Finset V), W = U → G.IsBond →
      (∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e ∨ G.members e ⊆ U) →
      G.rootSetCov p a c U = 0 := fun G W => by
    induction G, W using induction_rootSet with
    | base G W hW =>
      rintro rfl - -
      have hcl : ∀ ω, G.cluster ω W = W := fun ω =>
        (G.cluster_subset subset_rfl fun e _ hd => absurd (hW e) hd).antisymm (G.subset_cluster ω W)
      have h1 : {ω : E → Bool | a ∈ G.cluster ω W ∧ c ∈ G.cluster ω W} = ∅ := by
        simp [hcl, ha]
      have h2 : {ω : E → Bool | a ∉ G.cluster ω W} = Set.univ := by simp [hcl, ha]
      rw [rootSetCov_def, h1, h2, bernProb_empty, bernProb_univ, sub_self, zero_mul, sub_zero]
    | step G W e he ih₀ _ =>
      rintro rfl hG hW
      have h' : ∀ f, ¬Disjoint ((G.erase e).members f) W →
          a ∈ (G.erase e).members f ∨ (G.erase e).members f ⊆ W := fun f hf => by
        rcases eq_or_ne f e with rfl | hfe
        · simp at hf
        · rw [G.members_erase_of_ne hfe] at hf ⊢
          exact hW f hf
      have h0 := ih₀ rfl (hG.erase e) h'
      rw [G.rootSetCov_peel p a c he, h0]
      rcases hW e he with hae | hsub
      · obtain ⟨x, hx, hex⟩ := hG.exists_eq_pair ha he hae
        have hU' : W ∪ G.members e = insert a W := by
          rw [hex, union_insert, union_eq_left.2 (singleton_subset_iff.2 hx)]
        have hA : ∀ ω, a ∈ (G.erase e).cluster ω (insert a W) := fun ω =>
          (G.erase e).subset_cluster ω _ (mem_insert_self a W)
        have h1 : {ω | a ∉ (G.erase e).cluster ω (insert a W)} = ∅ := by simp [hA]
        have h2 : {ω | a ∈ (G.erase e).cluster ω (insert a W) ∧
            c ∈ (G.erase e).cluster ω (insert a W)} =
              {ω | c ∈ (G.erase e).cluster ω (insert a W)} := by simp [hA]
        rw [hU', insert_idem, rootSetCov_def, insert_idem, h1, h2, bernProb_empty]
        ring
      · rw [union_eq_left.2 hsub, h0]
        ring
  exact key G U rfl hG h

/-! ### The price along an exploration -/

/-- **The effects of an edge.** Let the edge `e` of a bond network meet the root set `U`. In the
network without `e`, the effect of `e` on `a ≁ U` times its effect on `c ∼ U ∪ {a}` is at most the
risk of `e` times the probability that `e` creates a defect. -/
theorem effect_mul_effect_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a c : V) {U : Finset V}
    {e : E} (he : ¬Disjoint (G.members e) U) :
    (bernProb p {ω | a ∉ (G.erase e).cluster ω U} -
        bernProb p {ω | a ∉ (G.erase e).cluster ω (U ∪ G.members e)}) *
      (bernProb p {ω | c ∈ (G.erase e).cluster ω (insert a (U ∪ G.members e))} -
        bernProb p {ω | c ∈ (G.erase e).cluster ω (insert a U)}) ≤
      G.edgeRisk p a U e * bernProb p {ω | (c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧
        c ∉ (G.erase e).cluster ω U) ∧ a ∉ (G.erase e).cluster ω (U ∪ G.members e)} := by
  obtain ⟨w, -, hw⟩ := hG.exists_union_eq_insert he
  have hu : bernProb p {ω | a ∉ (G.erase e).cluster ω U} -
      bernProb p {ω | a ∉ (G.erase e).cluster ω (U ∪ G.members e)} =
      bernProb p {ω | a ∉ (G.erase e).cluster ω U ∧
        a ∈ (G.erase e).cluster ω (U ∪ G.members e)} := by
    have hd : Disjoint {ω | a ∉ (G.erase e).cluster ω (U ∪ G.members e)}
        {ω | a ∉ (G.erase e).cluster ω U ∧ a ∈ (G.erase e).cluster ω (U ∪ G.members e)} :=
      Set.disjoint_left.2 fun ω h1 h2 => h1 h2.2
    rw [sub_eq_iff_eq_add', ← bernProb_union_disjoint p hd]
    congr 1
    ext ω
    have : a ∈ (G.erase e).cluster ω U → a ∈ (G.erase e).cluster ω (U ∪ G.members e) :=
      fun h => (G.erase e).cluster_mono_right ω subset_union_left h
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    tauto
  have hfresh := (G.erase e).fresh_le_defect hp (a := a) (c := c) (w := w) U
  have hy := (G.erase e).bernProb_mem_cluster_insert (p := p) (a := a) (c := c) (w := w) U
  have hsub : bernProb p {ω | (c ∈ (G.erase e).cluster ω {w} ∧
      c ∉ (G.erase e).cluster ω (insert a U)) ∧ a ∉ (G.erase e).cluster ω U} ≤
      bernProb p {ω | (c ∈ (G.erase e).cluster ω (insert w U) ∧ c ∉ (G.erase e).cluster ω U) ∧
        a ∉ (G.erase e).cluster ω (insert w U)} := by
    refine bernProb_mono hp fun ω ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨?_, ?_⟩, ?_⟩
    · exact (G.erase e).cluster_mono_right ω (by simp) h1
    · exact fun h => h2 ((G.erase e).cluster_mono_right ω (subset_insert a U) h)
    · rw [mem_cluster_insert, not_or]
      refine ⟨fun h => h2 ?_, h3⟩
      rw [mem_cluster_insert, (G.erase e).cluster_singleton_eq h]
      exact Or.inl h1
  rw [hu, hw, hy, add_sub_cancel_left, edgeRisk_def, hw]
  rcases (bernProb_nonneg hp {ω | a ∉ (G.erase e).cluster ω U}).eq_or_lt with h0 | hpos
  · have h1 : bernProb p {ω | a ∉ (G.erase e).cluster ω U ∧
        a ∈ (G.erase e).cluster ω (insert w U)} = 0 :=
      le_antisymm (h0 ▸ bernProb_mono hp fun _ h => h.1) (bernProb_nonneg hp _)
    rw [h1]
    simp
  · rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_assoc, mul_comm (bernProb p {ω | c ∈ _ ∧ _})]
    exact mul_le_mul_of_nonneg_left (hfresh.trans hsub) (bernProb_nonneg hp _)

open Classical in
/-- **The price along an exploration**, for a root set `U`: the covariance of `a ∼ U` and
`c ∼ U ∪ {a}` is at most the mean of the charge of `c` over the event that `c` is joined to `U` and
`a` is not. -/
theorem rootSetCov_le_charge {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    {a : V} (c : V) {U : Finset V} (haU : a ∉ U) (t : Exploration a G U) :
    G.rootSetCov p a c U ≤ bernExp p fun ω =>
      if a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U then t.charge p ∅ ω c else 0 := by
  induction t with
  | @stop G U h =>
    rw [G.rootSetCov_eq_zero hG p c haU h]
    exact bernExp_nonneg hp fun ω => by simp
  | @read G U e he ha U' hU' t₀ t₁ ih₀ ih₁ =>
    subst hU'
    have ih₀ := ih₀ (hG.erase e) haU
    have ih₁ := ih₁ (hG.erase e) (by simp [haU, ha])
    -- the mean of the charge
    have hE : (bernExp p fun ω => if a ∉ G.cluster ω U ∧ c ∈ G.cluster ω U then
        (Exploration.read e he ha rfl t₀ t₁).charge p ∅ ω c else 0) =
        (1 - p e) * (bernExp p fun ω => if a ∉ (G.erase e).cluster ω U ∧
          c ∈ (G.erase e).cluster ω U then t₀.charge p ∅ ω c else 0) +
        p e * ((bernExp p fun ω => if a ∉ (G.erase e).cluster ω (U ∪ G.members e) ∧
          c ∈ (G.erase e).cluster ω (U ∪ G.members e) then t₁.charge p ∅ ω c else 0) +
          (1 - p e) * (G.edgeRisk p a U e * bernProb p {ω |
            (c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧ c ∉ (G.erase e).cluster ω U) ∧
              a ∉ (G.erase e).cluster ω (U ∪ G.members e)})) := by
      have h₀ : ∀ ω, (if a ∉ G.cluster (Function.update ω e false) U ∧
          c ∈ G.cluster (Function.update ω e false) U then
          (Exploration.read e he ha rfl t₀ t₁).charge p ∅ (Function.update ω e false) c else 0) =
          if a ∉ (G.erase e).cluster ω U ∧ c ∈ (G.erase e).cluster ω U then
            t₀.charge p ∅ ω c else 0 := fun ω => by
        rw [G.cluster_eq_erase_of_closed (Function.update_self e false ω), G.erase_cluster_update,
          Exploration.charge_read, Function.update_self, t₀.charge_update]
        simp
      have h₁ : ∀ ω, (if a ∉ G.cluster (Function.update ω e true) U ∧
          c ∈ G.cluster (Function.update ω e true) U then
          (Exploration.read e he ha rfl t₀ t₁).charge p ∅ (Function.update ω e true) c else 0) =
          (if a ∉ (G.erase e).cluster ω (U ∪ G.members e) ∧
            c ∈ (G.erase e).cluster ω (U ∪ G.members e) then t₁.charge p ∅ ω c else 0) +
          (1 - p e) * (G.edgeRisk p a U e *
            if (c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧ c ∉ (G.erase e).cluster ω U) ∧
              a ∉ (G.erase e).cluster ω (U ∪ G.members e) then 1 else 0) := fun ω => by
        rw [G.cluster_eq_erase_union (Function.update_self e true ω) he, G.erase_cluster_update,
          Exploration.charge_read, Function.update_self, t₁.charge_update, G.erase_cluster_update,
          G.erase_cluster_update, union_empty]
        by_cases h1 : a ∈ (G.erase e).cluster ω (U ∪ G.members e)
        · simp [h1]
        by_cases h2 : c ∈ (G.erase e).cluster ω (U ∪ G.members e)
        · by_cases h3 : c ∈ (G.erase e).cluster ω U <;> simp [h1, h2, h3]
        · simp [h2]
      rw [bernExp_split p _ e, add_comm, bernExp_congr p h₀, bernExp_congr p h₁, bernExp_add,
        bernExp_const_mul, bernExp_const_mul, bernExp_ite_one]
    have hr := mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)
    have hloc := mul_le_mul_of_nonneg_left (G.effect_mul_effect_le hG hp a c he) hr
    have h0 := mul_le_mul_of_nonneg_left ih₀ (sub_nonneg.2 (hp e).2)
    have h1 := mul_le_mul_of_nonneg_left ih₁ (hp e).1
    rw [G.rootSetCov_peel p a c he, hE]
    linarith

/-! ### Three vertices -/

section Three

variable {p : E → ℝ} (hp : IsBias p)
include hp

/-- **The price in pivotal edges, along an exploration.** Let `a`, `b`, `c` be vertices of a bond
network, and explore the cluster of `b` by any rule without reading an edge at `a`. The covariance
of the events `a ∼ b` and `a ∼ c` is at most the mean of `P(a ∼ b) + ∑ g, (1 - p g) * α g` over the
event that `b ∼ c` and `a ≁ b`. The sum is over the open edges `g` whose closing separates `b` from
`c`, and `α g` is the risk of `g` at the moment when it was read. -/
theorem bernCov_conn_le_exploration (hG : G.IsBond) {a b : V} (c : V) (t : Exploration a G {b}) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      bernExp p ({ω | G.conn ω b c ∧ ¬G.conn ω a b}.indicator fun ω =>
        bernProb p {ω | G.conn ω a b} +
          ∑ g ∈ G.pivotalEdges ω {b} c, (1 - p g) * t.risk p ∅ ω g) := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · have h1 : {ω : E → Bool | G.conn ω a a} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (G.conn ω).refl' a
    have h2 : {ω : E → Bool | G.conn ω a c ∧ ¬G.conn ω a a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.2 ((G.conn ω).refl' a)
    rw [h2, h1, Set.indicator_univ, Set.indicator_empty]
    exact ((bernCov_const_left p 1 _).trans (bernExp_const p 0).symm).le
  have h := rootSetCov_le_charge hG hp c (by simpa using hab) t
  have hset : ∀ ω, (a ∉ G.cluster ω {b} ∧ c ∈ G.cluster ω {b}) ↔
      G.conn ω b c ∧ ¬G.conn ω a b := fun ω => by
    rw [mem_cluster_singleton_comm, mem_cluster_singleton, and_comm]
  have hδ : bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} =
      bernExp p fun ω => if a ∉ G.cluster ω {b} ∧ c ∈ G.cluster ω {b} then 1 else 0 := by
    simp only [hset, bernExp_ite_one]
  rw [G.bernCov_conn_eq a b c, ← rootSetCov_def, hδ, ← bernExp_const_mul]
  refine (add_le_add_right h _).trans_eq ?_
  rw [← bernExp_add]
  refine bernExp_congr p fun ω => ?_
  by_cases hω : G.conn ω b c ∧ ¬G.conn ω a b
  · rw [Set.indicator_of_mem (by exact hω), ite_eq_left ((hset ω).2 hω),
      ite_eq_left ((hset ω).2 hω), mul_one, Exploration.charge_def]
  · rw [Set.indicator_of_notMem (by exact hω), ite_eq_right fun h => hω ((hset ω).1 h),
      ite_eq_right fun h => hω ((hset ω).1 h), mul_zero, add_zero]

omit [DecidableEq V] in
/-- **The price in pivotal edges.** In a bond network the covariance of the events `a ∼ b` and
`a ∼ c` is at most the mean of `P(a ∼ b) + ∑ g, (1 - p g)` over the event that `b ∼ c` and `a ≁ b`.
The sum is over the open edges `g` whose closing separates `b` from `c`. The covariance is
nonnegative (`Network.bernCov_conn_nonneg`). -/
theorem bernCov_conn_le_pivotal (hG : G.IsBond) (a b c : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      bernExp p ({ω | G.conn ω b c ∧ ¬G.conn ω a b}.indicator fun ω =>
        bernProb p {ω | G.conn ω a b} + ∑ g ∈ G.pivotalEdges ω {b} c, (1 - p g)) := by
  classical
  obtain ⟨t⟩ := nonempty_exploration a G {b}
  refine (G.bernCov_conn_le_exploration hp hG c t).trans (bernExp_mono hp fun ω => ?_)
  refine Set.indicator_le_indicator (add_le_add_right (sum_le_sum fun g _ => ?_) _)
  exact mul_le_of_le_one_right (sub_nonneg.2 (hp g).2) (t.risk_mem_Icc hp ∅ ω g).2

end Three

end Percolation.Network
