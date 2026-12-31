/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.EdgeInduction

/-!
# Explorations of a cluster, risks, and charges

An exploration of the cluster of a root set `U` reads the hyperedges at `U` one after the other. An
open hyperedge adds its members to `U`. The hyperedges that contain a fixed vertex `a` are never
read. Which hyperedge is read next is told by a rule, which may depend on everything that has been
read. So an exploration is a binary tree (`Network.Exploration`).

* `Network.edgeRisk`: the risk of a hyperedge `e` for a set `W` is the conditional probability, in
  the network without `e`, that `e` leads to `a`, given that `W` is not joined to `a`.
* `Network.Exploration.risk`: the risk of a hyperedge at the moment when it is read. The set `W` is
  the union of the vertices found so far and of a fixed set `R` of protected vertices.
* `Network.pivotalEdges`: the open hyperedges whose closing separates a vertex `c` from `U`.
* `Network.Exploration.charge`: the sum of the numbers `(1 - p g) * risk g` over these hyperedges.
  It satisfies a recursion along the exploration (`Network.Exploration.charge_read`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **An exploration** of the cluster of the root set `U` that never reads a hyperedge at `a`. It is
a binary tree. In `stop` every hyperedge that meets `U` contains `a` or lies in `U`. In `read` the
hyperedge `e` is read; the exploration goes on with `t₀` if `e` is closed, and with `t₁` and the
root set `U' = U ∪ G.members e` if `e` is open. In both cases `e` is erased. -/
inductive Exploration (a : V) : Network V E → Finset V → Type _
  /-- All hyperedges at the root set have been read. -/
  | stop {G : Network V E} {U : Finset V}
      (h : ∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e ∨ G.members e ⊆ U) : Exploration a G U
  /-- The hyperedge `e` is read next. -/
  | read {G : Network V E} {U : Finset V} (e : E) (he : ¬Disjoint (G.members e) U)
      (ha : a ∉ G.members e) {U' : Finset V} (hU' : U' = U ∪ G.members e)
      (t₀ : Exploration a (G.erase e) U) (t₁ : Exploration a (G.erase e) U') : Exploration a G U

variable [Fintype V] (G : Network V E)

/-! ### Pivotal hyperedges -/

section Pivotal

variable [Fintype E]

open Classical in
/-- The open hyperedges whose closing separates the vertex `c` from the root set `U`. If `c` is not
joined to `U`, there are none. -/
noncomputable def pivotalEdges (ω : E → Bool) (U : Finset V) (c : V) : Finset E :=
  {g | ω g = true ∧ IsPivotal {η | c ∈ G.cluster η U} g ω}

variable {G}

omit [DecidableEq V] in
/-- Closing a hyperedge of `G.pivotalEdges ω U c` separates `c`, which is joined to `U` in `ω`. -/
theorem mem_pivotalEdges {ω : E → Bool} {U : Finset V} {c : V} {g : E} :
    g ∈ G.pivotalEdges ω U c ↔
      c ∈ G.cluster ω U ∧ c ∉ G.cluster (Function.update ω g false) U := by
  classical
  have hA : IsUpperSet {η | c ∈ G.cluster η U} := fun _ _ h hc => G.cluster_mono h U hc
  rw [pivotalEdges, mem_filter_univ, isPivotal_iff_of_isUpperSet hA]
  simp only [Set.mem_ofPred_eq]
  cases hg : ω g
  · have h : Function.update ω g false = ω := by rw [← hg, Function.update_eq_self]
    rw [h]
    simp
  · have h : Function.update ω g true = ω := by rw [← hg, Function.update_eq_self]
    rw [h]
    simp

omit [DecidableEq V] in
/-- The pivotal hyperedges are open. -/
theorem apply_eq_true_of_mem_pivotalEdges {ω : E → Bool} {U : Finset V} {c : V} {g : E}
    (hg : g ∈ G.pivotalEdges ω U c) : ω g = true := by
  classical
  exact (mem_filter_univ g).1 hg |>.1

omit [DecidableEq V] in
/-- No hyperedge separates a root from the root set. -/
theorem pivotalEdges_eq_empty_of_mem {ω : E → Bool} {U : Finset V} {c : V} (hc : c ∈ U) :
    G.pivotalEdges ω U c = ∅ :=
  eq_empty_of_forall_notMem fun _ h => (mem_pivotalEdges.1 h).2 (G.subset_cluster _ U hc)

omit [DecidableEq V] in
/-- An erased hyperedge is not pivotal. -/
theorem notMem_pivotalEdges_erase (e : E) (ω : E → Bool) (U : Finset V) (c : V) :
    e ∉ (G.erase e).pivotalEdges ω U c := fun h => by
  rw [mem_pivotalEdges, erase_cluster_update] at h
  exact h.2 h.1

omit [DecidableEq V] in
/-- The pivotal hyperedges of `G.erase e` do not see the state of `e`. -/
theorem pivotalEdges_erase_update (e : E) (ω : E → Bool) (b : Bool) (U : Finset V) (c : V) :
    (G.erase e).pivotalEdges (Function.update ω e b) U c = (G.erase e).pivotalEdges ω U c := by
  ext g
  rcases eq_or_ne g e with rfl | hg
  · exact iff_of_false (notMem_pivotalEdges_erase g _ U c) (notMem_pivotalEdges_erase g _ U c)
  · rw [mem_pivotalEdges, mem_pivotalEdges, Function.update_comm hg.symm, erase_cluster_update,
      erase_cluster_update]

omit [DecidableEq V] in
/-- A closed hyperedge may be erased. -/
theorem pivotalEdges_eq_erase_of_closed {e : E} {ω : E → Bool} (h : ω e = false) (U : Finset V)
    (c : V) : G.pivotalEdges ω U c = (G.erase e).pivotalEdges ω U c := by
  ext g
  rw [mem_pivotalEdges, mem_pivotalEdges, G.cluster_eq_erase_of_closed h,
    G.cluster_eq_erase_of_closed (e := e) (ω := Function.update ω g false)
      (by rcases eq_or_ne e g with rfl | he <;> simp [*])]

/-- Let the open hyperedge `e` meet the root set. The other pivotal hyperedges are those of
`G.erase e` for the larger root set, and `e` is pivotal when `c` is separated from the old one. -/
theorem mem_pivotalEdges_iff_of_open {e : E} {ω : E → Bool} (h : ω e = true) {U : Finset V}
    (he : ¬Disjoint (G.members e) U) {c : V} {g : E} :
    g ∈ G.pivotalEdges ω U c ↔
      g ∈ (G.erase e).pivotalEdges ω (U ∪ G.members e) c ∨ g = e ∧
        c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧ c ∉ (G.erase e).cluster ω U := by
  rcases eq_or_ne g e with rfl | hg
  · simp only [notMem_pivotalEdges_erase, true_and, false_or]
    rw [mem_pivotalEdges, G.cluster_eq_erase_union h he,
      G.cluster_eq_erase_of_closed (Function.update_self g false ω), erase_cluster_update]
  · rw [mem_pivotalEdges, mem_pivotalEdges, G.cluster_eq_erase_union h he,
      G.cluster_eq_erase_union (e := e) (ω := Function.update ω g false)
        (by rw [Function.update_of_ne hg.symm, h]) he]
    simp [hg]

end Pivotal

/-! ### Risks and charges -/

variable [Fintype E]

/-- **The risk of a hyperedge** `e` for the set `W`: in the network without `e`, the conditional
probability that `W ∪ G.members e` is joined to `a`, given that `W` is not. -/
noncomputable def edgeRisk (p : E → ℝ) (a : V) (W : Finset V) (e : E) : ℝ :=
  bernProb p {ω | a ∉ (G.erase e).cluster ω W ∧ a ∈ (G.erase e).cluster ω (W ∪ G.members e)} /
    bernProb p {ω | a ∉ (G.erase e).cluster ω W}

/-- Unfolding of `Network.edgeRisk`. -/
theorem edgeRisk_def (p : E → ℝ) (a : V) (W : Finset V) (e : E) : G.edgeRisk p a W e =
    bernProb p {ω | a ∉ (G.erase e).cluster ω W ∧ a ∈ (G.erase e).cluster ω (W ∪ G.members e)} /
      bernProb p {ω | a ∉ (G.erase e).cluster ω W} :=
  rfl

/-- A risk is nonnegative. -/
theorem edgeRisk_nonneg {p : E → ℝ} (hp : IsBias p) (a : V) (W : Finset V) (e : E) :
    0 ≤ G.edgeRisk p a W e :=
  div_nonneg (bernProb_nonneg hp _) (bernProb_nonneg hp _)

/-- A risk is at most one. -/
theorem edgeRisk_le_one {p : E → ℝ} (hp : IsBias p) (a : V) (W : Finset V) (e : E) :
    G.edgeRisk p a W e ≤ 1 :=
  div_le_one_of_le₀ (bernProb_mono hp fun _ h => h.1) (bernProb_nonneg hp _)

namespace Exploration

variable {G} {a : V} {U : Finset V}

/-- **The risk of a hyperedge** `g` at the moment when it is read in the configuration `ω`: the
number `Network.edgeRisk` in the network that is left, for the set of the vertices found so far and
of the protected vertices `R`. It is `0` if `g` is not read. -/
noncomputable def risk (p : E → ℝ) (R : Finset V) {G : Network V E} {U : Finset V} :
    Exploration a G U → (E → Bool) → E → ℝ
  | stop _, _, _ => 0
  | read e _ _ _ t₀ t₁, ω, g =>
    if g = e then G.edgeRisk p a (U ∪ R) e
    else if ω e = true then t₁.risk p R ω g else t₀.risk p R ω g

/-- After the last reading there are no risks. -/
@[simp]
theorem risk_stop (p : E → ℝ) (R : Finset V)
    (h : ∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e ∨ G.members e ⊆ U) (ω : E → Bool)
    (g : E) : (stop h : Exploration a G U).risk p R ω g = 0 := by
  rw [risk]

/-- The recursion for the risks. -/
theorem risk_read (p : E → ℝ) (R : Finset V) {e : E} (he : ¬Disjoint (G.members e) U)
    (ha : a ∉ G.members e) {U' : Finset V} (hU' : U' = U ∪ G.members e)
    (t₀ : Exploration a (G.erase e) U) (t₁ : Exploration a (G.erase e) U') (ω : E → Bool) (g : E) :
    (read e he ha hU' t₀ t₁).risk p R ω g =
      if g = e then G.edgeRisk p a (U ∪ R) e
      else if ω e = true then t₁.risk p R ω g else t₀.risk p R ω g := by
  rw [risk]

/-- Risks lie in `[0, 1]`. -/
theorem risk_mem_Icc {p : E → ℝ} (hp : IsBias p) (R : Finset V) (t : Exploration a G U)
    (ω : E → Bool) (g : E) : t.risk p R ω g ∈ Set.Icc (0 : ℝ) 1 := by
  induction t with
  | stop h => simp
  | @read G U e he ha U' hU' t₀ t₁ ih₀ ih₁ =>
    rw [risk_read]
    split_ifs
    · exact ⟨G.edgeRisk_nonneg hp a _ e, G.edgeRisk_le_one hp a _ e⟩
    · exact ih₁
    · exact ih₀

/-- The risks do not depend on the state of an empty hyperedge. -/
theorem risk_update (p : E → ℝ) (R : Finset V) (t : Exploration a G U) {e : E}
    (he : G.members e = ∅) (ω : E → Bool) (b : Bool) (g : E) :
    t.risk p R (Function.update ω e b) g = t.risk p R ω g := by
  induction t with
  | stop h => simp
  | @read G U f hf ha U' hU' t₀ t₁ ih₀ ih₁ =>
    have hfe : f ≠ e := fun h => hf (by rw [h, he]; exact disjoint_empty_left U)
    have he' : (G.erase f).members e = ∅ := by rw [G.members_erase_of_ne hfe.symm, he]
    rw [risk_read, risk_read, ih₀ he', ih₁ he', Function.update_of_ne hfe]

/-- **The charge** of the vertex `c` in the configuration `ω`: the sum of `(1 - p g) * α g` over the
open hyperedges `g` whose closing separates `c` from the root set, where `α g` is the risk of `g`
at the moment when it was read. -/
noncomputable def charge (p : E → ℝ) (R : Finset V) (t : Exploration a G U) (ω : E → Bool)
    (c : V) : ℝ :=
  ∑ g ∈ G.pivotalEdges ω U c, (1 - p g) * t.risk p R ω g

/-- Unfolding of `Network.Exploration.charge`. -/
theorem charge_def (p : E → ℝ) (R : Finset V) (t : Exploration a G U) (ω : E → Bool) (c : V) :
    t.charge p R ω c = ∑ g ∈ G.pivotalEdges ω U c, (1 - p g) * t.risk p R ω g :=
  rfl

/-- After the last reading there are no charges. -/
@[simp]
theorem charge_stop (p : E → ℝ) (R : Finset V)
    (h : ∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e ∨ G.members e ⊆ U) (ω : E → Bool)
    (c : V) : (stop h : Exploration a G U).charge p R ω c = 0 := by
  simp [charge_def]

/-- A root has no charge. -/
theorem charge_eq_zero_of_mem (p : E → ℝ) (R : Finset V) (t : Exploration a G U) (ω : E → Bool)
    {c : V} (hc : c ∈ U) : t.charge p R ω c = 0 := by
  rw [charge_def, pivotalEdges_eq_empty_of_mem hc, sum_empty]

/-- Charges are nonnegative. -/
theorem charge_nonneg {p : E → ℝ} (hp : IsBias p) (R : Finset V) (t : Exploration a G U)
    (ω : E → Bool) (c : V) : 0 ≤ t.charge p R ω c :=
  sum_nonneg fun g _ => mul_nonneg (sub_nonneg.2 (hp g).2) (t.risk_mem_Icc hp R ω g).1

/-- The charges in `G.erase e` do not see the state of `e`. -/
theorem charge_update (p : E → ℝ) (R : Finset V) {e : E} (t : Exploration a (G.erase e) U)
    (ω : E → Bool) (b : Bool) (c : V) :
    t.charge p R (Function.update ω e b) c = t.charge p R ω c := by
  simp only [charge_def, pivotalEdges_erase_update, t.risk_update p R (G.members_erase_self e)]

open Classical in
/-- **The recursion for the charges.** Let the hyperedge `e` be read first. If it is closed, it
brings no charge. If it is open, it brings the charge `(1 - p e) * α` to the vertices that are
separated from the root set when `e` is closed, where `α` is the risk of `e`. -/
theorem charge_read (p : E → ℝ) (R : Finset V) {e : E} (he : ¬Disjoint (G.members e) U)
    (ha : a ∉ G.members e) {U' : Finset V} (hU' : U' = U ∪ G.members e)
    (t₀ : Exploration a (G.erase e) U) (t₁ : Exploration a (G.erase e) U') (ω : E → Bool) (c : V) :
    (read e he ha hU' t₀ t₁).charge p R ω c =
      if ω e = true then t₁.charge p R ω c +
        (if c ∈ (G.erase e).cluster ω U' ∧ c ∉ (G.erase e).cluster ω U then
          (1 - p e) * G.edgeRisk p a (U ∪ R) e else 0)
      else t₀.charge p R ω c := by
  have hne : ∀ {W : Finset V}, ∀ g ∈ (G.erase e).pivotalEdges ω W c, g ≠ e := fun g hg h =>
    notMem_pivotalEdges_erase (G := G) e ω _ c (h ▸ hg)
  by_cases hω : ω e = true
  · rw [ite_eq_left hω]
    simp only [charge_def, risk_read, hω, ite_true]
    subst hU'
    have hset : G.pivotalEdges ω U c = (G.erase e).pivotalEdges ω (U ∪ G.members e) c ∪
        (if c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧ c ∉ (G.erase e).cluster ω U then {e}
          else ∅) := by
      ext g
      rw [mem_pivotalEdges_iff_of_open hω he, mem_union]
      split_ifs with h
      · simp [h]
      · simp only [h, and_false, notMem_empty]
    have hdis : Disjoint ((G.erase e).pivotalEdges ω (U ∪ G.members e) c)
        (if c ∈ (G.erase e).cluster ω (U ∪ G.members e) ∧ c ∉ (G.erase e).cluster ω U then {e}
          else ∅) := by
      split_ifs
      · exact disjoint_singleton_right.2 (notMem_pivotalEdges_erase e ω _ c)
      · exact disjoint_empty_right _
    rw [hset, sum_union hdis]
    congr 1
    · exact sum_congr rfl fun g hg => by rw [ite_eq_right (hne g hg)]
    · split_ifs with h <;> simp
  · have hω' : ω e = false := by simpa using hω
    rw [ite_eq_right hω]
    simp only [charge_def, risk_read, hω', Bool.false_eq_true, ite_false]
    rw [pivotalEdges_eq_erase_of_closed hω']
    exact sum_congr rfl fun g hg => by rw [ite_eq_right (hne g hg)]

end Exploration

end Percolation.Network
