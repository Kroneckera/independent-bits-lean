/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.ClusterMass
public import Percolation.Influence.Transcript

/-!
# Cluster explorations

Outline: `GUIDE.md` §11.2.

Sources: the thinned-arm influence bound, §2 and §3 (the exploration of a cluster probe by probe),
and the logarithmic gain for influences, §1 (the size test of an atom).

The **cluster exploration** `G.exploreNext U z stop` reads the next hyperedge from the transcript
so far (`Percolation.Influence.Transcript`): the roots `U` and an optional seed `z` (probed first)
start it, and while `stop` fails on the reached vertices and the open probes it probes an unprobed
hyperedge meeting the reached set (`exploreNext_eq_none_iff`).
The probes are fresh (`exploreNext_fresh`), so the rule is a `BernoulliCube.ProbeRule`
(`Network.exploreRule`). Along its run `history k x`:

* the reached set lies in the cluster of the roots, and so do the open probes
  (`reached_exploreRule_history_subset`, `openEdges_exploreRule_history_subset`); with masses
  `ν ≥ 1` the open probes number at most the mass of the cluster
  (`card_openEdges_exploreRule_history_le_clusterMass`);
* at exhaustion the reached set and the open probes are the cluster's
  (`reached_exploreRule_history_card_of_not_stop`,
  `openEdges_exploreRule_history_card_of_not_stop`);
* a monotone stopping condition holds at the end exactly when it holds on the cluster
  (`stop_exploreRule_history_card_iff`);
* the mass of the cluster of an atom is the mass of the cluster of the roots of its exploration
  (`atomMass_eq_clusterMass_exploreRoots`);
* with the stop at mass `t ≥ 0`, at most `t + 1` probes are open
  (`card_openEdges_exploreRule_history_massStop_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : Network V E)

/-! ### The roots of an exploration -/

/-- The roots of the exploration on `x`: `U`, with the members of the seed if it is open. -/
def exploreRoots (U : Finset V) (z : Option E) (x : E → Bool) : Finset V :=
  match z with
  | none => U
  | some e => if x e then U ∪ G.members e else U

omit [DecidableEq E] in
/-- The roots without a seed. -/
@[simp]
theorem exploreRoots_none (U : Finset V) (x : E → Bool) : G.exploreRoots U none x = U :=
  rfl

omit [DecidableEq E] in
/-- The roots with an open seed. -/
theorem exploreRoots_some_of_true {U : Finset V} {z : E} {x : E → Bool} (hz : x z = true) :
    G.exploreRoots U (some z) x = U ∪ G.members z := by
  simp [exploreRoots, hz]

omit [DecidableEq E] in
/-- The roots with a closed seed. -/
theorem exploreRoots_some_of_false {U : Finset V} {z : E} {x : E → Bool} (hz : x z = false) :
    G.exploreRoots U (some z) x = U := by
  simp [exploreRoots, hz]

omit [DecidableEq E] in
/-- The roots read only the state of the seed. -/
theorem exploreRoots_congr {U : Finset V} {z : Option E} {x x' : E → Bool}
    (h : ∀ e ∈ z, x e = x' e) : G.exploreRoots U z x = G.exploreRoots U z x' := by
  rcases z with _ | e
  · rfl
  · simp only [exploreRoots, h e rfl]

omit [DecidableEq E] in
/-- The roots grow with the configuration. -/
theorem exploreRoots_mono (U : Finset V) (z : Option E) {x x' : E → Bool} (h : x ≤ x') :
    G.exploreRoots U z x ⊆ G.exploreRoots U z x' := by
  rcases z with _ | e
  · exact subset_rfl
  · simp only [exploreRoots]
    split_ifs with he he'
    exacts [subset_rfl, absurd (Bool.le_iff_imp.1 (h e) he) he', subset_union_left, subset_rfl]

/-! ### The exploration rule -/

section Rule

variable [Fintype E]

open Classical in
/-- **The cluster exploration** from the roots `U` and the optional seed hyperedge `z`, with the
stopping condition `stop`: the next probe given the transcript `h`. The seed is probed first. Then,
unless `stop` holds on the reached vertices and the open probes, the next probe is an unprobed
hyperedge that meets the reached set (a fixed choice among them), and there is none at
exhaustion. -/
noncomputable def exploreNext (U : Finset V) (z : Option E) (stop : Finset V → Finset E → Prop)
    (h : List (E × Bool)) : Option E :=
  if h = [] ∧ z.isSome then z
  else if stop (G.reached U h) (openEdges h) then none
  else ({e | e ∉ probedEdges h ∧ ¬Disjoint (G.members e) (G.reached U h)} : Finset E).toList.head?

/-- The seed is probed first. -/
theorem exploreNext_nil_some (U : Finset V) (z : E) (stop : Finset V → Finset E → Prop) :
    G.exploreNext U (some z) stop [] = some z := by
  simp [exploreNext]

/-- **The next probe is the seed, or an unprobed hyperedge that meets the reached set while the
stopping condition fails.** -/
private theorem exploreNext_eq_some_cases {U : Finset V} {z : Option E}
    {stop : Finset V → Finset E → Prop} {h : List (E × Bool)} {e : E}
    (he : G.exploreNext U z stop h = some e) :
    (h = [] ∧ z = some e) ∨ (¬stop (G.reached U h) (openEdges h) ∧ e ∉ probedEdges h ∧
      ¬Disjoint (G.members e) (G.reached U h)) := by
  classical
  unfold exploreNext at he
  by_cases h1 : h = [] ∧ z.isSome
  · simp only [h1] at he
    exact Or.inl ⟨h1.1, he⟩
  · simp only [h1, ↓reduceIte] at he
    by_cases h2 : stop (G.reached U h) (openEdges h)
    · simp [h2] at he
    · simp only [h2, ↓reduceIte] at he
      exact Or.inr ⟨h2, (Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_head? he))).2⟩

/-- **The probes are fresh**: the rule never probes a hyperedge twice. -/
theorem exploreNext_fresh {U : Finset V} {z : Option E} {stop : Finset V → Finset E → Prop}
    {h : List (E × Bool)} {e : E} (he : G.exploreNext U z stop h = some e) :
    e ∉ probedEdges h := by
  rcases G.exploreNext_eq_some_cases he with ⟨rfl, -⟩ | ⟨-, hp, -⟩
  · simp
  · exact hp

/-- Off the seed step, a probe meets the reached set, and the stopping condition fails. -/
theorem exploreNext_meets {U : Finset V} {z : Option E} {stop : Finset V → Finset E → Prop}
    {h : List (E × Bool)} {e : E} (he : G.exploreNext U z stop h = some e)
    (hh : h ≠ [] ∨ z = none) :
    ¬Disjoint (G.members e) (G.reached U h) ∧ ¬stop (G.reached U h) (openEdges h) := by
  rcases G.exploreNext_eq_some_cases he with ⟨rfl, rfl⟩ | ⟨hs, -, hd⟩
  · simp at hh
  · exact ⟨hd, hs⟩

/-- Off the seed step, the rule stops exactly when `stop` holds or every hyperedge that meets the
reached set is probed. -/
theorem exploreNext_eq_none_iff {U : Finset V} {z : Option E}
    {stop : Finset V → Finset E → Prop} {h : List (E × Bool)} (hh : h ≠ [] ∨ z = none) :
    G.exploreNext U z stop h = none ↔ stop (G.reached U h) (openEdges h) ∨
      ∀ e, ¬Disjoint (G.members e) (G.reached U h) → e ∈ probedEdges h := by
  classical
  have hseed : ¬(h = [] ∧ z.isSome) := by
    rintro ⟨rfl, hz⟩
    rcases hh with hh | hh
    · exact hh rfl
    · simp [hh] at hz
  rw [exploreNext]
  simp only [hseed, ↓reduceIte]
  by_cases hs : stop (G.reached U h) (openEdges h)
  · simp [hs]
  · simp only [hs, ↓reduceIte, false_or]
    rw [List.head?_eq_none_iff, Finset.toList_eq_nil, Finset.filter_eq_empty_iff]
    constructor
    · intro hall e hd
      by_contra hp
      exact hall (Finset.mem_univ e) ⟨hp, hd⟩
    · intro hall e _ hp
      exact hp.1 (hall e hp.2)

/-- **The cluster exploration as a probe rule** on the hyperedges. -/
noncomputable def exploreRule (U : Finset V) (z : Option E) (stop : Finset V → Finset E → Prop) :
    ProbeRule E where
  next := G.exploreNext U z stop
  next_fresh _ _ he hmem := G.exploreNext_fresh he (by simpa [probedEdges] using hmem)

/-- The next probe of the exploration rule. -/
@[simp]
theorem exploreRule_next (U : Finset V) (z : Option E) (stop : Finset V → Finset E → Prop)
    (h : List (E × Bool)) : (G.exploreRule U z stop).next h = G.exploreNext U z stop h :=
  rfl

/-- **A new open probe** of a transcript step is an open probe of the previous transcript, or the
probe the rule chose, which is open. -/
private theorem mem_openEdges_history_succ {U : Finset V} {z : Option E}
    {stop : Finset V → Finset E → Prop} {x : E → Bool} {k : ℕ} {e : E}
    (he : e ∈ openEdges ((G.exploreRule U z stop).history (k + 1) x)) :
    e ∈ openEdges ((G.exploreRule U z stop).history k x) ∨
      (x e = true ∧ G.exploreNext U z stop ((G.exploreRule U z stop).history k x) = some e) := by
  rw [ProbeRule.history_succ, exploreRule_next] at he
  cases hn : G.exploreNext U z stop ((G.exploreRule U z stop).history k x) with
  | none =>
    rw [hn] at he
    exact Or.inl (by simpa using he)
  | some f =>
    rw [hn] at he
    change e ∈ openEdges (_ ++ [(f, x f)]) at he
    by_cases hxf : x f = true
    · rw [hxf, openEdges_append_true, Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Or.inr ⟨hxf, rfl⟩
      · exact Or.inl he
    · rw [Bool.not_eq_true] at hxf
      rw [hxf, openEdges_append_false] at he
      exact Or.inl he

/-- **While the exploration goes on, its open probes are fewer than the stopping mass** `t > 0`, for
`w ≥ 0` and `ν ≥ 1`. -/
theorem card_openEdges_lt_of_exploreNext_ne_none {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {t : ℝ} (ht : 0 < t) {U : Finset V} {z : Option E} {h : List (E × Bool)}
    (hn : G.exploreNext U z (massStop w ν t) h ≠ none) : (#(openEdges h) : ℝ) < t := by
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hn
  rcases eq_or_ne h [] with rfl | hh
  · simpa using ht
  · exact (G.card_openEdges_le_reachedMass hw hν U h).trans_lt
      (not_le.1 (G.exploreNext_meets he (.inl hh)).2)

/-- **At most `t + 1` open probes** when the exploration stops at mass `t ≥ 0`, for `w ≥ 0` and
`ν ≥ 1`: before the last open probe the reached mass is below `t`. -/
theorem card_openEdges_exploreRule_history_massStop_le {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {t : ℝ} (ht : 0 ≤ t) (U : Finset V) (z : Option E) (x : E → Bool)
    (k : ℕ) :
    (#(openEdges ((G.exploreRule U z (massStop w ν t)).history k x)) : ℝ) ≤ t + 1 := by
  induction k with
  | zero => simpa using add_nonneg ht zero_le_one
  | succ k ih =>
    set r := G.exploreRule U z (massStop w ν t)
    cases hf : G.exploreNext U z (massStop w ν t) (r.history k x) with
    | none =>
      refine le_trans ?_ ih
      exact_mod_cast card_le_card fun e he =>
        (G.mem_openEdges_history_succ he).resolve_right fun h =>
          Option.some_ne_none _ (h.2.symm.trans hf)
    | some f =>
      have hle : (#(openEdges (r.history k x)) : ℝ) ≤ t := by
        rcases eq_or_ne (r.history k x) [] with hh | hh
        · simpa [hh] using ht
        · exact (G.card_openEdges_le_reachedMass hw hν U _).trans
            (not_le.1 (G.exploreNext_meets hf (.inl hh)).2).le
      have hsub : openEdges (r.history (k + 1) x) ⊆ insert f (openEdges (r.history k x)) :=
        fun e he => (G.mem_openEdges_history_succ he).elim mem_insert_of_mem fun h =>
          mem_insert.2 (.inl (Option.some.inj (h.2.symm.trans hf)))
      have hc : (#(openEdges (r.history (k + 1) x)) : ℝ) ≤ #(openEdges (r.history k x)) + 1 := by
        exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
      linarith

end Rule

/-! ### Explorations and clusters -/

variable [Fintype V] [Fintype E]

/-- **Along the run the reached set lies in the cluster of the roots, and every open probe is the
seed or meets the reached set.** -/
private theorem exploreRule_history_subset_cluster (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool) (k : ℕ) :
    G.reached U ((G.exploreRule U z stop).history k x) ⊆ G.cluster x (G.exploreRoots U z x) ∧
      ∀ e ∈ openEdges ((G.exploreRule U z stop).history k x), x e = true ∧
        (z = some e ∨ ¬Disjoint (G.members e) (G.cluster x (G.exploreRoots U z x))) := by
  have hU : U ⊆ G.cluster x (G.exploreRoots U z x) := by
    refine (?_ : U ⊆ G.exploreRoots U z x).trans (G.subset_cluster x _)
    rcases z with _ | e
    · exact subset_rfl
    · simp only [exploreRoots]
      split_ifs <;> simp
  induction k with
  | zero =>
    refine ⟨?_, fun e he => ?_⟩
    · rw [ProbeRule.history_zero, reached_def, openEdges_nil, Finset.biUnion_empty,
        Finset.union_empty]
      exact hU
    · simp [ProbeRule.history_zero] at he
  | succ k ih =>
    have hopen : ∀ e ∈ openEdges ((G.exploreRule U z stop).history (k + 1) x), x e = true ∧
        (z = some e ∨ ¬Disjoint (G.members e) (G.cluster x (G.exploreRoots U z x))) := by
      intro e he
      rcases G.mem_openEdges_history_succ he with he' | ⟨hxe, hn⟩
      · exact ih.2 e he'
      · refine ⟨hxe, ?_⟩
        rcases G.exploreNext_eq_some_cases hn with ⟨-, hz⟩ | ⟨-, -, hd⟩
        · exact Or.inl hz
        · exact Or.inr fun hc => hd (Disjoint.mono_right ih.1 hc)
    refine ⟨fun v hv => ?_, hopen⟩
    rw [reached_def] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact hU hv
    · obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨hxe, hd⟩ := hopen e he
      rcases hd with rfl | hd
      · have hr : v ∈ G.exploreRoots U (some e) x := by
          rw [G.exploreRoots_some_of_true hxe]
          exact mem_union_right _ hve
        exact G.subset_cluster x _ hr
      · exact G.members_subset_cluster hxe hd hve

/-- **The reached set lies in the cluster of the roots.** -/
theorem reached_exploreRule_history_subset (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool) (k : ℕ) :
    G.reached U ((G.exploreRule U z stop).history k x) ⊆ G.cluster x (G.exploreRoots U z x) :=
  (G.exploreRule_history_subset_cluster U z stop x k).1

/-- **The open probes are open hyperedges of the cluster of the roots**, when the seed has
members. -/
theorem openEdges_exploreRule_history_subset {U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) (stop : Finset V → Finset E → Prop)
    (x : E → Bool) (k : ℕ) :
    openEdges ((G.exploreRule U z stop).history k x) ⊆ G.openCluster x (G.exploreRoots U z x) := by
  intro e he
  obtain ⟨hxe, hd⟩ := (G.exploreRule_history_subset_cluster U z stop x k).2 e he
  refine mem_openCluster.2 ⟨hxe, ?_⟩
  rcases hd with rfl | hd
  · obtain ⟨a, ha⟩ := hz e rfl
    have hr : a ∈ G.exploreRoots U (some e) x := by
      rw [G.exploreRoots_some_of_true hxe]
      exact mem_union_right _ ha
    exact Finset.not_disjoint_iff.2 ⟨a, ha, G.subset_cluster x _ hr⟩
  · exact hd

/-- The reached mass is at most the mass of the cluster of the roots. -/
theorem reachedMass_exploreRule_history_le {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) (stop : Finset V → Finset E → Prop)
    (x : E → Bool) (k : ℕ) :
    G.reachedMass w ν U ((G.exploreRule U z stop).history k x) ≤
      G.clusterMass w ν x (G.exploreRoots U z x) := by
  rw [reachedMass_def, clusterMass_def]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (G.reached_exploreRule_history_subset U z stop x k)
      (fun v _ _ => hw v))
    (Finset.sum_le_sum_of_subset_of_nonneg (G.openEdges_exploreRule_history_subset hz stop x k)
      (fun e _ _ => hν e))

/-- **Open probes give mass**: with `w ≥ 0` and `ν ≥ 1`, the number of open probes among the first
`k` is at most the mass of the cluster of the roots. -/
theorem card_openEdges_exploreRule_history_le_clusterMass {w : V → ℝ} {ν : E → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e) {U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) (stop : Finset V → Finset E → Prop)
    (x : E → Bool) (k : ℕ) :
    (#(openEdges ((G.exploreRule U z stop).history k x)) : ℝ) ≤
      G.clusterMass w ν x (G.exploreRoots U z x) :=
  (G.card_openEdges_le_reachedMass hw hν U _).trans
    (G.reachedMass_exploreRule_history_le hw (fun e => zero_le_one.trans (hν e)) hz stop x k)

omit [Fintype V] in
/-- The seed, when it is the seed of the exploration, is probed first, at its answer. -/
private theorem exploreRule_history_card_seed_mem (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool) {e : E} (hz : z = some e) :
    (e, x e) ∈ (G.exploreRule U z stop).history (Fintype.card E) x := by
  subst hz
  have hnx : (G.exploreRule U (some e) stop).next [] = some e :=
    G.exploreNext_nil_some U e stop
  have h1 : (G.exploreRule U (some e) stop).history 1 x = [(e, x e)] := by
    have h := ProbeRule.history_succ_of_next_eq_some (G.exploreRule U (some e) stop) hnx 0 x
    rw [ProbeRule.history_zero] at h
    exact h
  have hp := ProbeRule.history_prefix (r := G.exploreRule U (some e) stop) (k := 1)
    (l := Fintype.card E) (Fintype.card_pos_iff.2 ⟨e⟩) x
  rw [h1] at hp
  exact hp.subset (List.mem_singleton_self _)

omit [Fintype V] in
/-- The run of the exploration is nonempty, or there is no seed. -/
private theorem exploreRule_history_card_ne_nil_or (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool) :
    (G.exploreRule U z stop).history (Fintype.card E) x ≠ [] ∨ z = none := by
  rcases z with _ | e
  · exact Or.inr rfl
  · exact Or.inl (List.ne_nil_of_mem (G.exploreRule_history_card_seed_mem U _ stop x rfl))

omit [Fintype V] in
/-- A hyperedge that meets the reached set, at the end of the run, is probed. -/
private theorem probedEdges_history_card_of_meets (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool)
    (h : ¬stop (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))
      (openEdges ((G.exploreRule U z stop).history (Fintype.card E) x)))
    {e : E}
    (he : ¬Disjoint (G.members e)
      (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))) :
    e ∈ probedEdges ((G.exploreRule U z stop).history (Fintype.card E) x) := by
  have hn : G.exploreNext U z stop ((G.exploreRule U z stop).history (Fintype.card E) x) = none :=
    (G.exploreRule U z stop).next_history_card x
  rcases (G.exploreNext_eq_none_iff (U := U) (stop := stop)
    (G.exploreRule_history_card_ne_nil_or U z stop x)).1 hn with h' | h'
  · exact absurd h' h
  · exact h' e he

omit [Fintype V] in
/-- An open hyperedge that meets the reached set, at the end of the run, is an open probe. -/
private theorem openEdges_history_card_of_meets (U : Finset V) (z : Option E)
    (stop : Finset V → Finset E → Prop) (x : E → Bool)
    (h : ¬stop (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))
      (openEdges ((G.exploreRule U z stop).history (Fintype.card E) x)))
    {e : E}
    (he : ¬Disjoint (G.members e)
      (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x)))
    (hx : x e = true) :
    e ∈ openEdges ((G.exploreRule U z stop).history (Fintype.card E) x) := by
  obtain ⟨b, hb⟩ := mem_probedEdges.1 (G.probedEdges_history_card_of_meets U z stop x h he)
  have hb' : b = true := (ProbeRule.snd_eq_of_mem_history (G.exploreRule U z stop) hb).trans hx
  rw [hb'] at hb
  exact mem_openEdges.2 hb

/-- **Exhaustion: the reached set is the cluster.** If the stopping condition fails at the end, the
exploration has reached the whole cluster of the roots. -/
theorem reached_exploreRule_history_card_of_not_stop {U : Finset V} {z : Option E}
    {stop : Finset V → Finset E → Prop} {x : E → Bool}
    (h : ¬stop (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))
      (openEdges ((G.exploreRule U z stop).history (Fintype.card E) x))) :
    G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x) =
      G.cluster x (G.exploreRoots U z x) := by
  set r := G.exploreRule U z stop
  have hU : G.exploreRoots U z x ⊆ G.reached U (r.history (Fintype.card E) x) := by
    rcases z with _ | e
    · rw [G.exploreRoots_none]
      exact G.subset_reached U _
    · by_cases hxe : x e = true
      · rw [G.exploreRoots_some_of_true hxe]
        have hseed := G.exploreRule_history_card_seed_mem U (some e) stop x rfl
        rw [hxe] at hseed
        exact Finset.union_subset (G.subset_reached U _)
          (G.members_subset_reached (mem_openEdges.2 hseed))
      · rw [G.exploreRoots_some_of_false (Bool.eq_false_iff.2 hxe)]
        exact G.subset_reached U _
  exact Finset.Subset.antisymm (G.reached_exploreRule_history_subset U z stop x _)
    (G.cluster_subset hU fun e' hx' hmeet =>
      G.members_subset_reached (G.openEdges_history_card_of_meets U z stop x h hmeet hx'))

/-- **Exhaustion: the open probes are the open hyperedges of the cluster.** -/
theorem openEdges_exploreRule_history_card_of_not_stop {U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {stop : Finset V → Finset E → Prop}
    {x : E → Bool}
    (h : ¬stop (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))
      (openEdges ((G.exploreRule U z stop).history (Fintype.card E) x))) :
    openEdges ((G.exploreRule U z stop).history (Fintype.card E) x) =
      G.openCluster x (G.exploreRoots U z x) := by
  refine Finset.Subset.antisymm (G.openEdges_exploreRule_history_subset hz stop x _) ?_
  intro e he
  obtain ⟨hx, hm⟩ := mem_openCluster.1 he
  rw [← G.reached_exploreRule_history_card_of_not_stop h] at hm
  exact G.openEdges_history_card_of_meets U z stop x h hm hx

/-- **A monotone stopping condition is decided by the transcript**: it holds at the end of the
exploration exactly when it holds on the cluster of the roots and its open hyperedges. -/
theorem stop_exploreRule_history_card_iff {U : Finset V} {z : Option E}
    {stop : Finset V → Finset E → Prop} (hstop : IsMonotoneStop stop)
    (hz : ∀ e, z = some e → (G.members e).Nonempty) (x : E → Bool) :
    stop (G.reached U ((G.exploreRule U z stop).history (Fintype.card E) x))
        (openEdges ((G.exploreRule U z stop).history (Fintype.card E) x)) ↔
      stop (G.cluster x (G.exploreRoots U z x)) (G.openCluster x (G.exploreRoots U z x)) := by
  constructor
  · intro hs
    exact hstop (G.reached_exploreRule_history_subset U z stop x _)
      (G.openEdges_exploreRule_history_subset hz stop x _) hs
  · intro hs
    by_contra hn
    exact hn (by
      rw [G.reached_exploreRule_history_card_of_not_stop hn,
        G.openEdges_exploreRule_history_card_of_not_stop hz hn]
      exact hs)

/-- The roots of the exploration of an atom: the vertex itself, or the hyperedge as a seed. -/
def atomRoots : V ⊕ E → Finset V × Option E
  | .inl v => ({v}, none)
  | .inr e => (∅, some e)

omit [DecidableEq E] in
/-- The mass of the cluster of an atom is the mass of the cluster of the roots of its
exploration. -/
theorem atomMass_eq_clusterMass_exploreRoots {w : V → ℝ} {ν : E → ℝ} (z : V ⊕ E) (ω : E → Bool) :
    G.atomMass w ν ω z =
      G.clusterMass w ν ω (G.exploreRoots (atomRoots z).1 (atomRoots z).2 ω) := by
  rcases z with v | e
  · rfl
  · by_cases he : ω e = true
    · simp [atomRoots, exploreRoots_some_of_true G he, he]
    · simp [atomRoots, exploreRoots_some_of_false G (Bool.not_eq_true _ ▸ he), he]

/-- **The size test is decided by the transcript**: for `t ≤ D`, the cluster of the roots has
mass at least `t` exactly when the exploration stopped at mass `D` ends with reached mass at least
`t`. -/
theorem le_clusterMass_iff_le_reachedMass {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {t D : ℝ} (htD : t ≤ D) (x : E → Bool) :
    t ≤ G.clusterMass w ν x (G.exploreRoots U z x) ↔
      t ≤ G.reachedMass w ν U
        ((G.exploreRule U z (massStop w ν D)).history (Fintype.card E) x) := by
  refine ⟨fun h => ?_, fun h => h.trans (G.reachedMass_exploreRule_history_le hw hν hz _ x _)⟩
  by_cases hs : massStop w ν D
      (G.reached U ((G.exploreRule U z (massStop w ν D)).history (Fintype.card E) x))
      (openEdges ((G.exploreRule U z (massStop w ν D)).history (Fintype.card E) x))
  · exact htD.trans hs
  · rwa [reachedMass_def, G.reached_exploreRule_history_card_of_not_stop hs,
      G.openEdges_exploreRule_history_card_of_not_stop hz hs, ← clusterMass_def]

end Network

end Percolation
