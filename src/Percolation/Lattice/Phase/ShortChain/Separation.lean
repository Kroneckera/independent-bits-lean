/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ProbeRule.Concentration
public import Percolation.Influence.ClusterExploration
public import Percolation.Network.Operations

/-!
# Closed edges between two clusters

Outline: `GUIDE.md` §12.15a.

Let `B` be a set of vertices of a finite bond network in which every edge is open with the same
probability `p`. A closed edge is separating if its ends lie in two different clusters that both
meet `B`. The expected number of separating edges is at most `(3 / p) √(#B #E)`
(`Network.IsBond.mul_sum_bernProb_separating_le_sqrt`).

For a cluster `K` let `S_K` be the number of open edges at `K` minus `p` times the number `n_K` of
all edges at `K`. The sum of `S_K` over the clusters that meet `B` counts every separating edge
twice; if it is counted once, the mean of the sum is `0`. So `p` times the number of separating
edges is in the mean at most the sum of the `|S_K|`. The exploration of the cluster of one vertex
shows that `exp (z S_K - z² n_K / 2)` has a mean at most `1`, hence the mean of the positive part of
`|S_K| - z n_K / 2` is at most `2 / z`, and the sum of the `n_K` is at most `2 #E`. No logarithm
appears, since the vertices of `B` are treated one by one.

* `Network.separating`: the event that an edge is separating.
* `Network.bernExp_exp_sum_exploredEdges_le_one`: the exponential moment at one cluster.
* `Network.IsBond.mul_sum_bernProb_separating_le`: the bound with the free parameter `z`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

section Separation

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The event that the closed hyperedge `e` separates two of its members that are both joined to
the set `B`. -/
def separating (G : Network V E) (B : Finset V) (e : E) : Set (E → Bool) :=
  {ω | ω e = false ∧ ∃ u ∈ G.members e, ∃ v ∈ G.members e, ¬G.conn ω u v ∧
    (∃ a ∈ B, G.conn ω u a) ∧ ∃ b ∈ B, G.conn ω v b}

omit [DecidableEq V] [DecidableEq E] in
/-- Membership in the event `Network.separating`. -/
theorem mem_separating {G : Network V E} {B : Finset V} {e : E} {ω : E → Bool} :
    ω ∈ G.separating B e ↔ ω e = false ∧ ∃ u ∈ G.members e, ∃ v ∈ G.members e, ¬G.conn ω u v ∧
      (∃ a ∈ B, G.conn ω u a) ∧ ∃ b ∈ B, G.conn ω v b :=
  Iff.rfl

section Finite

variable [Fintype V] [Fintype E] (G : Network V E) {p z : ℝ}

/-- The exploration of the clusters of `U` probes exactly the hyperedges that meet them. -/
theorem prefixSet_exploreRule_eq_exploredEdges (U : Finset V) (ω : E → Bool) :
    (G.exploreRule U none fun _ _ => False).prefixSet (Fintype.card E) ω = G.exploredEdges U ω := by
  set r := G.exploreRule U none (fun _ _ => False)
  have hsub_k : ∀ k, r.prefixSet k ω ⊆ G.exploredEdges U ω := by
    intro k
    induction k with
    | zero =>
      intro e he
      simp [ProbeRule.prefixSet] at he
    | succ k ih =>
      intro e he
      rw [r.mem_prefixSet, ProbeRule.history_succ, Network.exploreRule_next] at he
      cases hn : G.exploreNext U none (fun _ _ => False) (r.history k ω) with
      | none =>
        rw [hn] at he
        exact ih (r.mem_prefixSet.2 (by simpa using he))
      | some f =>
        rw [hn, Option.map_some, Option.toList_some, List.mem_append, List.mem_singleton] at he
        rcases he with he | he
        · exact ih (r.mem_prefixSet.2 he)
        · have hfe : e = f := congrArg Prod.fst he
          subst hfe
          have hmeet := (G.exploreNext_meets hn (.inr rfl)).1
          have hreach := G.reached_exploreRule_history_subset U none (fun _ _ => False) ω k
          rw [G.exploreRoots_none] at hreach
          exact Network.mem_exploredEdges.2 fun hd => hmeet (hd.mono_right hreach)
  refine Finset.Subset.antisymm (hsub_k (Fintype.card E)) fun e he => ?_
  have hreach := G.reached_exploreRule_history_card_of_not_stop (U := U) (z := none)
    (stop := fun _ _ => False) (x := ω) not_false
  rw [G.exploreRoots_none] at hreach
  have hnone : G.exploreNext U none (fun _ _ => False) (r.history (Fintype.card E) ω) = none :=
    r.next_history_card ω
  have hall := ((G.exploreNext_eq_none_iff (U := U) (z := none) (stop := fun _ _ => False)
    (.inr rfl)).1 hnone).resolve_left not_false
  have hprobed : e ∈ probedEdges (r.history (Fintype.card E) ω) :=
    hall e (hreach.symm ▸ Network.mem_exploredEdges.1 he)
  obtain ⟨b, hb⟩ := mem_probedEdges.1 hprobed
  have hb' : b = ω e := r.snd_eq_of_mem_history hb
  exact r.mem_prefixSet.2 (hb' ▸ hb)

/-- The number of open hyperedges at the clusters of `U` has the mean `p` times the number of all
hyperedges at these clusters. -/
theorem bernExp_sum_exploredEdges_eq_zero (p : ℝ) (U : Finset V) :
    bernExp (fun _ => p) (fun ω => ∑ e ∈ G.exploredEdges U ω, (bitInd (ω e) - p)) = 0 := by
  have hEq : ∀ ω, ∑ e ∈ G.exploredEdges U ω, (bitInd (ω e) - p) =
      ∑ j ∈ range (Fintype.card E), ((G.exploreRule U none fun _ _ => False).answer j ω).elim 0
        fun a => bitInd a.2 - p := fun ω => by
    rw [← prefixSet_exploreRule_eq_exploredEdges G U ω]
    exact (G.exploreRule U none fun _ _ => False).sum_prefixSet_eq_sum_answer
      (fun a => bitInd a.2 - p) _ ω
  rw [bernExp_congr _ hEq]
  exact (G.exploreRule U none fun _ _ => False).bernExp_sum_answer_eq_zero _ fun _ _ => by
    simp only [bitInd_true, bitInd_false]; ring

/-- Hoeffding's lemma for two values: a centred variable with values `y₁`, `y₀` bounded by `K`
has `E e^Y ≤ e^{K ^ 2 / 2}`. -/
private theorem two_point_mean_exp_le {t y₁ y₀ K : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy : t * y₁ + (1 - t) * y₀ = 0) (h₁ : |y₁| ≤ K) (h₀ : |y₀| ≤ K) :
    t * Real.exp y₁ + (1 - t) * Real.exp y₀ ≤ Real.exp (K ^ 2 / 2) := by
  have h := bernExp_exp_mul_le (ι := Unit) (p := fun _ => t) (fun _ => ⟨ht0, ht1⟩)
    (Y := fun x => if x () then y₁ else y₀) (K := K) (fun x => by split_ifs <;> assumption)
    ((bernExp_comp_apply _ () fun b => if b then y₁ else y₀).trans (by simpa using hy)) 1
  rw [bernExp_comp_apply _ () fun b => Real.exp (1 * if b then y₁ else y₀)] at h
  simpa using h

/-- The one-bit condition `p e^{z (1 - p) - z ^ 2 / 2} + (1 - p) e^{-z p - z ^ 2 / 2} ≤ 1`. -/
private theorem one_bit_exp_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    p * Real.exp (z * (bitInd true - p) - z ^ 2 / 2) +
      (1 - p) * Real.exp (z * (bitInd false - p) - z ^ 2 / 2) ≤ 1 := by
  obtain ⟨hp0, hp1⟩ := hp
  have hy : p * (z * (bitInd true - p)) + (1 - p) * (z * (bitInd false - p)) = 0 := by
    simp only [bitInd_true, bitInd_false]; ring
  have h1 : |z * (bitInd true - p)| ≤ |z| := by
    rw [bitInd_true, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h0 : |z * (bitInd false - p)| ≤ |z| := by
    rw [bitInd_false, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg z) (abs_le.2 ⟨by linarith, by linarith⟩)
  have key := two_point_mean_exp_le hp0 hp1 hy h1 h0
  rw [sq_abs] at key
  rw [Real.exp_sub, Real.exp_sub]
  have hid : p * (Real.exp (z * (bitInd true - p)) / Real.exp (z ^ 2 / 2)) +
      (1 - p) * (Real.exp (z * (bitInd false - p)) / Real.exp (z ^ 2 / 2)) =
      (p * Real.exp (z * (bitInd true - p)) + (1 - p) * Real.exp (z * (bitInd false - p))) /
        Real.exp (z ^ 2 / 2) := by ring
  rw [hid, div_le_one (Real.exp_pos _)]
  exact key

/-- The exponential moment of the centred number of open hyperedges at the clusters of `U`,
compensated by the number of all hyperedges at these clusters. -/
theorem bernExp_exp_sum_exploredEdges_le_one (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Finset V) (z : ℝ) :
    bernExp (fun _ => p) (fun ω => Real.exp
      (∑ e ∈ G.exploredEdges U ω, (z * (bitInd (ω e) - p) - z ^ 2 / 2))) ≤ 1 := by
  have hp' : IsBias (fun _ : E => p) := fun _ => hp
  let r := G.exploreRule U none fun _ _ => False
  let f : E × Bool → ℝ := fun a => Real.exp (z * (bitInd a.2 - p) - z ^ 2 / 2)
  have hpt : ∀ ω, Real.exp (∑ e ∈ G.exploredEdges U ω, (z * (bitInd (ω e) - p) - z ^ 2 / 2)) =
      ∏ j ∈ range (Fintype.card E), (r.answer j ω).elim 1 f := fun ω => by
    rw [Real.exp_sum, ← prefixSet_exploreRule_eq_exploredEdges G U ω]
    exact r.prod_prefixSet_eq_prod_answer f _ ω
  have hbound : bernExp (fun _ => p) (fun ω => ∏ j ∈ range (Fintype.card E),
      (r.answer j ω).elim 1 f) ≤ ∏ _j ∈ range (Fintype.card E), (1 : ℝ) :=
    r.bernExp_prod_answer_le hp' (Fintype.card E) (g := fun _ => f) (c := fun _ => 1)
      (ρ := fun _ => 1) (fun _ a => (Real.exp_pos _).le) (fun _ => zero_le_one) (fun _ => le_rfl)
      fun _ i _ => one_bit_exp_le hp (z := z)
  rw [Finset.prod_const_one] at hbound
  simp only [hpt]
  exact hbound

/-- The centred exponent of `c` over a finite set of hyperedges, as a linear function of the sum. -/
private theorem sum_centred_exp_eq {E : Type*} (c p : ℝ) (F : Finset E) (y : E → Bool) :
    ∑ e ∈ F, (c * (bitInd (y e) - p) - c ^ 2 / 2) =
      c * ∑ e ∈ F, (bitInd (y e) - p) - c ^ 2 / 2 * (#F : ℝ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The pointwise bound: `z max(0, |S| - z n / 2) ≤ e^{z S - z² n / 2} + e^{-z S - z² n / 2}`. -/
private theorem max_zero_mul_le_exp_add {z S n : ℝ} (hz : 0 < z) :
    z * max 0 (|S| - z / 2 * n) ≤
      Real.exp (z * S - z ^ 2 / 2 * n) + Real.exp (-z * S - (-z) ^ 2 / 2 * n) := by
  rw [mul_max_of_nonneg _ _ hz.le, mul_zero, show z * (|S| - z / 2 * n) =
    z * |S| - z ^ 2 / 2 * n by ring]
  refine max_le (by positivity) ?_
  have hA := Real.add_one_le_exp (z * S - z ^ 2 / 2 * n)
  have hB := Real.add_one_le_exp (-z * S - (-z) ^ 2 / 2 * n)
  have hA' := Real.exp_pos (z * S - z ^ 2 / 2 * n)
  have hB' := Real.exp_pos (-z * S - (-z) ^ 2 / 2 * n)
  rcases abs_choice S with h | h <;> rw [h]
  · linarith
  · have hid : z * -S - z ^ 2 / 2 * n = -z * S - (-z) ^ 2 / 2 * n := by ring
    rw [hid]
    linarith

/-- **The deviation at one cluster.** For the centred number `S` of open hyperedges and the number
`n` of all hyperedges at the cluster of `v`, the mean of the positive part of `|S| - z n / 2` is at
most `2 / z`. -/
theorem bernExp_abs_sum_sub_le (hp : p ∈ Set.Icc (0 : ℝ) 1) (hz : 0 < z) (v : V) :
    bernExp (fun _ => p) (fun ω => max 0 (|∑ e ∈ G.exploredEdges {v} ω, (bitInd (ω e) - p)| -
      z / 2 * #(G.exploredEdges {v} ω))) ≤ 2 / z := by
  have hp' : IsBias (fun _ : E => p) := fun _ => hp
  have hpt : ∀ ω, z * max 0 (|∑ e ∈ G.exploredEdges {v} ω, (bitInd (ω e) - p)| -
      z / 2 * #(G.exploredEdges {v} ω)) ≤
      Real.exp (∑ e ∈ G.exploredEdges {v} ω, (z * (bitInd (ω e) - p) - z ^ 2 / 2)) +
        Real.exp (∑ e ∈ G.exploredEdges {v} ω, (-z * (bitInd (ω e) - p) - (-z) ^ 2 / 2)) :=
    fun ω => by
      rw [sum_centred_exp_eq, sum_centred_exp_eq]
      exact max_zero_mul_le_exp_add hz
  have hmean : z * bernExp (fun _ => p) (fun ω => max 0 (|∑ e ∈ G.exploredEdges {v} ω,
      (bitInd (ω e) - p)| - z / 2 * #(G.exploredEdges {v} ω))) ≤ 2 := by
    rw [← bernExp_const_mul]
    calc bernExp (fun _ => p) (fun ω => z * max 0 (|∑ e ∈ G.exploredEdges {v} ω,
            (bitInd (ω e) - p)| - z / 2 * #(G.exploredEdges {v} ω)))
        ≤ bernExp (fun _ => p) (fun ω =>
            Real.exp (∑ e ∈ G.exploredEdges {v} ω, (z * (bitInd (ω e) - p) - z ^ 2 / 2)) +
              Real.exp (∑ e ∈ G.exploredEdges {v} ω, (-z * (bitInd (ω e) - p) - (-z) ^ 2 / 2))) :=
          bernExp_mono hp' hpt
      _ = bernExp (fun _ => p) (fun ω =>
            Real.exp (∑ e ∈ G.exploredEdges {v} ω, (z * (bitInd (ω e) - p) - z ^ 2 / 2))) +
          bernExp (fun _ => p) (fun ω =>
            Real.exp (∑ e ∈ G.exploredEdges {v} ω, (-z * (bitInd (ω e) - p) - (-z) ^ 2 / 2))) :=
          bernExp_add _ _ _
      _ ≤ 1 + 1 := add_le_add (G.bernExp_exp_sum_exploredEdges_le_one hp {v} z)
          (G.bernExp_exp_sum_exploredEdges_le_one hp {v} (-z))
      _ = 2 := by norm_num
  exact (le_div_iff₀ hz).2 (by linarith)

/-- The clusters of the vertices of `B`. -/
noncomputable def clustersOf (B : Finset V) (ω : E → Bool) : Finset (Finset V) :=
  B.image fun v => G.cluster ω {v}

omit [DecidableEq E] [Fintype E] in
/-- A cluster of `B` containing a vertex `u` is the cluster of `u`. -/
private theorem cluster_eq_of_mem_clustersOf {B : Finset V} {ω : E → Bool} {K : Finset V}
    {u : V} (hK : K ∈ G.clustersOf B ω) (hu : u ∈ K) : G.cluster ω {u} = K := by
  simp only [clustersOf, Finset.mem_image] at hK
  obtain ⟨b, _, rfl⟩ := hK
  exact G.cluster_singleton_eq hu

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The vertices of one open hyperedge lie in one cluster. -/
private theorem cluster_eq_of_open_edge {ω : E → Bool} {e : E} {u u' : V} (hopen : ω e = true)
    (hu : u ∈ G.members e) (hu' : u' ∈ G.members e) :
    G.cluster ω {u} = G.cluster ω {u'} :=
  (G.cluster_singleton_eq (Network.mem_cluster_singleton.2
    (G.conn_of_mem_members hopen hu hu'))).symm

omit [DecidableEq E] in
/-- A hyperedge is explored exactly when some cluster of `B` meets it. -/
private theorem card_clustersOf_meeting_pos_iff (B : Finset V) (ω : E → Bool) (e : E) :
    e ∈ G.exploredEdges B ω ↔
      0 < #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) := by
  rw [Network.mem_exploredEdges, Network.not_disjoint_cluster_iff, Finset.card_pos]
  constructor
  · rintro ⟨v, hv, hnd⟩
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hv, hnd⟩⟩
  · rintro ⟨K, hK⟩
    obtain ⟨hKc, hnd⟩ := Finset.mem_filter.1 hK
    simp only [clustersOf, Finset.mem_image] at hKc
    obtain ⟨b, hb, rfl⟩ := hKc
    exact ⟨b, hb, hnd⟩

omit [DecidableEq E] [Fintype E] in
/-- A separating hyperedge meets two different clusters of `B`. -/
private theorem two_le_card_clustersOf_meeting {B : Finset V} {ω : E → Bool} {e : E}
    (hsep : ω ∈ G.separating B e) :
    2 ≤ #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) := by
  obtain ⟨_, u, hu, v, hv, hnc, ⟨a, ha, hua⟩, b, hb, hvb⟩ := hsep
  have h1 : G.cluster ω {a} ∈ (G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ha,
      Finset.not_disjoint_iff.2 ⟨u, hu, Network.mem_cluster_singleton_comm.2 hua⟩⟩
  have h2 : G.cluster ω {b} ∈ (G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hb,
      Finset.not_disjoint_iff.2 ⟨v, hv, Network.mem_cluster_singleton_comm.2 hvb⟩⟩
  have hne : G.cluster ω {a} ≠ G.cluster ω {b} := by
    intro heq
    have hb_in : b ∈ G.cluster ω {a} := by
      rw [heq]
      exact G.subset_cluster ω {b} (Finset.mem_singleton_self b)
    have hba : G.conn ω b a := Network.mem_cluster_singleton_comm.1 hb_in
    exact hnc ((G.conn ω).trans' ((G.conn ω).trans' hua ((G.conn ω).symm' hba))
      ((G.conn ω).symm' hvb))
  have hlt := Finset.one_lt_card.2 ⟨_, h1, _, h2, hne⟩
  omega

omit [DecidableEq E] in
/-- A separating hyperedge is explored. -/
private theorem explored_of_separating {B : Finset V} {ω : E → Bool} {e : E}
    (hsep : ω ∈ G.separating B e) : e ∈ G.exploredEdges B ω := by
  obtain ⟨_, u, hu, _, _, _, ⟨a, ha, hua⟩, _⟩ := hsep
  exact Network.mem_exploredEdges.2 (Network.not_disjoint_cluster_iff.2
    ⟨a, ha, Finset.not_disjoint_iff.2 ⟨u, hu, Network.mem_cluster_singleton_comm.2 hua⟩⟩)

omit [DecidableEq E] in
/-- An open explored hyperedge meets exactly one cluster of `B`. -/
private theorem card_clustersOf_meeting_eq_one_of_open {B : Finset V} {ω : E → Bool} {e : E}
    (hopen : ω e = true) (hexp : e ∈ G.exploredEdges B ω) :
    #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) = 1 :=
  Nat.le_antisymm (Finset.card_le_one.2 fun K hK K' hK' => by
    obtain ⟨hKc, hnd⟩ := Finset.mem_filter.1 hK
    obtain ⟨hK'c, hnd'⟩ := Finset.mem_filter.1 hK'
    obtain ⟨u, hu, huK⟩ := Finset.not_disjoint_iff.1 hnd
    obtain ⟨u', hu', hu'K⟩ := Finset.not_disjoint_iff.1 hnd'
    rw [← cluster_eq_of_mem_clustersOf G hKc huK, ← cluster_eq_of_mem_clustersOf G hK'c hu'K]
    exact cluster_eq_of_open_edge G hopen hu hu')
    (Nat.succ_le_of_lt ((card_clustersOf_meeting_pos_iff G B ω e).1 hexp))

/-- The pointwise form of the double counting: `p 1[e separating] ≤ (1[e explored] - m e) (b e - p)`
where `m e` is the number of clusters of `B` meeting `e`. -/
private theorem mul_indicator_separating_le_sub (hp : 0 ≤ p) (B : Finset V) (ω : E → Bool)
    (e : E) :
    p * (G.separating B e).indicator (1 : (E → Bool) → ℝ) ω ≤
      ((if e ∈ G.exploredEdges B ω then (1 : ℝ) else 0) -
        (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ)) *
        (bitInd (ω e) - p) := by
  by_cases hexp : e ∈ G.exploredEdges B ω
  · simp only [hexp, ↓reduceIte]
    by_cases hopen : ω e = true
    · have hnsep : ω ∉ G.separating B e := fun h => by
        have h0 := (mem_separating.1 h).1
        simp [hopen] at h0
      rw [Set.indicator_of_notMem hnsep, card_clustersOf_meeting_eq_one_of_open G hopen hexp]
      simp
    · have hfalse : ω e = false := Bool.eq_false_iff.2 hopen
      have hge1 : (1 : ℝ) ≤ #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) := by
        have h1 : 1 ≤ #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) :=
          (card_clustersOf_meeting_pos_iff G B ω e).1 hexp
        exact_mod_cast h1
      rw [hfalse, bitInd_false, zero_sub]
      by_cases hsep : ω ∈ G.separating B e
      · rw [Set.indicator_of_mem hsep, Pi.one_apply, mul_one]
        have h2 : (2 : ℝ) ≤ #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) := by
          exact_mod_cast two_le_card_clustersOf_meeting G hsep
        nlinarith [mul_nonneg hp (sub_nonneg.2 h2)]
      · rw [Set.indicator_of_notMem hsep, mul_zero]
        nlinarith [mul_nonneg hp (sub_nonneg.2 hge1)]
  · simp only [hexp, ↓reduceIte]
    have hm0 : #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) = 0 :=
      Nat.eq_zero_of_not_pos fun h => hexp ((card_clustersOf_meeting_pos_iff G B ω e).2 h)
    have hns : ω ∉ G.separating B e := fun h => hexp (explored_of_separating G h)
    rw [Set.indicator_of_notMem hns, hm0]
    simp

omit [DecidableEq E] in
/-- The sum over clusters of the centred numbers of their meeting hyperedges is the sum over
hyperedges of the number of clusters meeting them, weighted by the centred values. -/
private theorem sum_clustersOf_centred_eq (B : Finset V) (ω : E → Bool) (p : ℝ) :
    ∑ K ∈ G.clustersOf B ω, ∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p) =
      ∑ e, (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ) *
        (bitInd (ω e) - p) := by
  calc ∑ K ∈ G.clustersOf B ω, ∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)
      = ∑ K ∈ G.clustersOf B ω, ∑ e, if ¬Disjoint (G.members e) K then bitInd (ω e) - p else 0 :=
        Finset.sum_congr rfl fun K _ => Finset.sum_filter _ _
    _ = ∑ e, ∑ K ∈ G.clustersOf B ω, if ¬Disjoint (G.members e) K then bitInd (ω e) - p else 0 :=
        Finset.sum_comm
    _ = ∑ e, (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ) *
        (bitInd (ω e) - p) := Finset.sum_congr rfl fun e _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq E] in
/-- **Double counting of separating hyperedges.** The centred numbers of open hyperedges at the
single clusters of `B` count a separating hyperedge more than once, the one for all clusters
together counts it once. -/
theorem mul_card_separating_le (hp : 0 ≤ p) (B : Finset V) (ω : E → Bool) :
    p * ∑ e, (G.separating B e).indicator (1 : (E → Bool) → ℝ) ω ≤
      ∑ e ∈ G.exploredEdges B ω, (bitInd (ω e) - p) +
        ∑ K ∈ G.clustersOf B ω, |∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)| := by
  classical
  have hsplit : ∑ e, ((if e ∈ G.exploredEdges B ω then (1 : ℝ) else 0) -
      (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ)) *
        (bitInd (ω e) - p) =
      ∑ e ∈ G.exploredEdges B ω, (bitInd (ω e) - p) -
        ∑ e, (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ) *
          (bitInd (ω e) - p) := by
    calc _ = ∑ e, ((if e ∈ G.exploredEdges B ω then bitInd (ω e) - p else 0) -
          (#((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) : ℝ) *
            (bitInd (ω e) - p)) := Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
  have habs : -∑ K ∈ G.clustersOf B ω, ∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p) ≤
      ∑ K ∈ G.clustersOf B ω, |∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun K _ => neg_le_abs _
  have hle := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) =>
    mul_indicator_separating_le_sub G hp B ω e
  rw [Finset.mul_sum]
  linarith [sum_clustersOf_centred_eq G B ω p]

omit [DecidableEq E] [Fintype E] in
/-- In a bond network a hyperedge meets at most two clusters of `B`. -/
private theorem card_clustersOf_meeting_le_two (hG : G.IsBond) (B : Finset V) (ω : E → Bool)
    (e : E) : #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) ≤ 2 := by
  have hsub : (G.clustersOf B ω).filter (fun K => ¬Disjoint (G.members e) K) ⊆
      (G.members e).image fun u => G.cluster ω {u} := fun K hK => by
    obtain ⟨hKc, hnd⟩ := Finset.mem_filter.1 hK
    obtain ⟨u, hu, huK⟩ := Finset.not_disjoint_iff.1 hnd
    exact Finset.mem_image.2 ⟨u, hu, cluster_eq_of_mem_clustersOf G hKc huK⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (hG e))

omit [DecidableEq E] in
/-- In a bond network every edge meets at most two clusters. -/
theorem sum_card_clustersOf_le (hG : G.IsBond) (B : Finset V) (ω : E → Bool) :
    ∑ K ∈ G.clustersOf B ω, #{e | ¬Disjoint (G.members e) K} ≤ 2 * Fintype.card E := by
  calc ∑ K ∈ G.clustersOf B ω, #{e | ¬Disjoint (G.members e) K}
      = ∑ e, #((G.clustersOf B ω).filter fun K => ¬Disjoint (G.members e) K) := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _e : E, 2 := Finset.sum_le_sum fun e _ => card_clustersOf_meeting_le_two G hG B ω e
    _ = 2 * Fintype.card E := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The expectation of a term plus a constant plus a further term. -/
private theorem bernExp_add_const_add {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (f g : (ι → Bool) → ℝ) (c : ℝ) :
    bernExp q (fun x => f x + (c + g x)) = bernExp q f + (c + bernExp q g) := by
  simp only [bernExp_add, bernExp_const]

omit [DecidableEq E] in
/-- The hyperedges meeting the cluster of one vertex are the explored hyperedges of that vertex. -/
private theorem filter_disjoint_cluster_singleton (v : V) (ω : E → Bool) :
    (Finset.univ.filter fun e => ¬Disjoint (G.members e) (G.cluster ω {v})) =
      G.exploredEdges {v} ω := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_exploredEdges]

/-- A real number is at most `c n` plus the positive part of its excess over `c n`. -/
private theorem le_mul_add_max_sub (a c n : ℝ) : a ≤ c * n + max 0 (a - c * n) := by
  linarith [le_max_right 0 (a - c * n)]

omit [DecidableEq E] in
/-- The pointwise form of the double counting: the centred numbers at the single clusters of `B`
dominate the separating hyperedges, up to the term of each vertex. -/
private theorem mul_card_separating_le_pointwise (hG : G.IsBond) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hz : 0 < z) (B : Finset V) (ω : E → Bool) :
    p * ∑ e, (G.separating B e).indicator (1 : (E → Bool) → ℝ) ω ≤
      (∑ e ∈ G.exploredEdges B ω, (bitInd (ω e) - p)) + (z * Fintype.card E +
        ∑ v ∈ B, max 0 (|∑ e ∈ G.exploredEdges {v} ω, (bitInd (ω e) - p)| -
          z / 2 * #(G.exploredEdges {v} ω))) := by
  classical
  have h1 := G.mul_card_separating_le hp.1 B ω
  have hsum1 : ∑ K ∈ G.clustersOf B ω, |∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)| ≤
      ∑ K ∈ G.clustersOf B ω, (z / 2 * (#{e | ¬Disjoint (G.members e) K} : ℝ) +
        max 0 (|∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)| -
          z / 2 * (#{e | ¬Disjoint (G.members e) K} : ℝ))) :=
    Finset.sum_le_sum fun K _ => le_mul_add_max_sub _ _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
  have hn : ∑ K ∈ G.clustersOf B ω, (#{e | ¬Disjoint (G.members e) K} : ℝ) ≤
      2 * Fintype.card E := by
    exact_mod_cast G.sum_card_clustersOf_le hG B ω
  have hF : ∑ K ∈ G.clustersOf B ω, max 0 (|∑ e with ¬Disjoint (G.members e) K,
      (bitInd (ω e) - p)| - z / 2 * (#{e | ¬Disjoint (G.members e) K} : ℝ)) ≤
      ∑ v ∈ B, max 0 (|∑ e ∈ G.exploredEdges {v} ω, (bitInd (ω e) - p)| -
          z / 2 * #(G.exploredEdges {v} ω)) := by
    have h := Finset.sum_image_le_of_nonneg (s := B) (g := fun v => G.cluster ω {v})
      (f := fun K => max 0 (|∑ e with ¬Disjoint (G.members e) K, (bitInd (ω e) - p)| -
        z / 2 * (#{e | ¬Disjoint (G.members e) K} : ℝ))) fun K _ => le_max_left _ _
    simp only [filter_disjoint_cluster_singleton] at h
    exact h
  have hn' : z / 2 * ∑ K ∈ G.clustersOf B ω, (#{e | ¬Disjoint (G.members e) K} : ℝ) ≤
      z / 2 * (2 * Fintype.card E) :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  linarith

omit [DecidableEq V] [Fintype V] in
/-- The bound `Network.IsBond.mul_sum_bernProb_separating_le` for finitely many vertices. -/
private theorem mul_sum_bernProb_separating_le_of_finite [Finite V] (hG : G.IsBond)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (B : Finset V) (hz : 0 < z) :
    p * ∑ e, bernProb (fun _ => p) (G.separating B e) ≤ z * Fintype.card E + 2 * #B / z := by
  classical
  have := Fintype.ofFinite V
  have hmono := bernExp_mono (p := fun _ : E => p) (fun _ => hp)
    (fun ω => G.mul_card_separating_le_pointwise hG hp hz B ω)
  have hL : bernExp (fun _ : E => p) (fun ω => p * ∑ e, (G.separating B e).indicator
      (1 : (E → Bool) → ℝ) ω) = p * ∑ e, bernProb (fun _ => p) (G.separating B e) := by
    simp only [bernExp_const_mul, bernExp_finset_sum, bernProb_def]
  have hΦ : bernExp (fun _ : E => p) (fun ω => ∑ v ∈ B, max 0
      (|∑ e ∈ G.exploredEdges {v} ω, (bitInd (ω e) - p)| - z / 2 * #(G.exploredEdges {v} ω))) ≤
      2 * #B / z := by
    simp only [bernExp_finset_sum]
    calc _ ≤ ∑ v ∈ B, (2 / z) := Finset.sum_le_sum fun v _ => G.bernExp_abs_sum_sub_le hp hz v
      _ = 2 * #B / z := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hT := G.bernExp_sum_exploredEdges_eq_zero p B
  rw [bernExp_add_const_add, hL] at hmono
  linarith

end Finite

variable [Fintype E] {G : Network V E} {p z : ℝ}

omit [DecidableEq E] [Fintype E] in
/-- Connections of a network on a subtype are the connections of its image in `V`. -/
private theorem conn_map_val_iff {S : Finset V} (G' : Network S E) (ω : E → Bool) (a b : S) :
    (G'.map Subtype.val).conn ω a.val b.val ↔ G'.conn ω a b :=
  Setoid.ext_iff.1 (G'.comap_conn_map Subtype.val_injective ω) a b

omit [DecidableEq E] [Fintype E] in
/-- The separating events of a network on a finite set of vertices and of its image agree. -/
private theorem separating_map_val {S : Finset V} (G' : Network S E) (B : Finset V)
    (hBS : B ⊆ S) (e : E) :
    (G'.map Subtype.val).separating B e = G'.separating (B.subtype (· ∈ S)) e := by
  ext ω
  rw [mem_separating, mem_separating]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u, hu, v, hv, hnc, ⟨a, ha, hua⟩, ⟨b, hb, hvb⟩⟩
    obtain ⟨u', hu'', rfl⟩ := Finset.mem_image.1 (show u ∈ (G'.members e).image Subtype.val from hu)
    obtain ⟨v', hv'', rfl⟩ := Finset.mem_image.1 (show v ∈ (G'.members e).image Subtype.val from hv)
    obtain ⟨a', rfl⟩ : ∃ a' : S, a'.val = a := ⟨⟨a, hBS ha⟩, rfl⟩
    obtain ⟨b', rfl⟩ : ∃ b' : S, b'.val = b := ⟨⟨b, hBS hb⟩, rfl⟩
    exact ⟨u', hu'', v', hv'', fun h => hnc ((conn_map_val_iff G' ω u' v').2 h),
      ⟨a', Finset.mem_subtype.2 ha, (conn_map_val_iff G' ω u' a').1 hua⟩,
      ⟨b', Finset.mem_subtype.2 hb, (conn_map_val_iff G' ω v' b').1 hvb⟩⟩
  · rintro ⟨u', hu', v', hv', hnc, ⟨a', ha', hua'⟩, ⟨b', hb', hvb'⟩⟩
    exact ⟨u'.val, Finset.mem_image_of_mem _ hu', v'.val, Finset.mem_image_of_mem _ hv',
      fun h => hnc ((conn_map_val_iff G' ω u' v').1 h),
      ⟨a'.val, Finset.mem_subtype.1 ha', (conn_map_val_iff G' ω u' a').2 hua'⟩,
      ⟨b'.val, Finset.mem_subtype.1 hb', (conn_map_val_iff G' ω v' b').2 hvb'⟩⟩

omit [DecidableEq V] in
/-- **The number of closed edges between two clusters that meet `B`** in a finite bond network with
one bias `p`: `p E #{separating edges} ≤ z #E + 2 #B / z` for every `z > 0`. -/
theorem IsBond.mul_sum_bernProb_separating_le (hG : G.IsBond) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset V) (hz : 0 < z) :
    p * ∑ e, bernProb (fun _ => p) (G.separating B e) ≤ z * Fintype.card E + 2 * #B / z := by
  classical
  obtain ⟨S, G', hBS, rfl⟩ := G.exists_map_subtypeVal_eq B
  have hG' : G'.IsBond := fun e => by
    have h : ((G'.members e).image Subtype.val).card ≤ 2 := hG e
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
  have hcard : #(B.subtype (· ∈ S)) = #B := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => hBS hx]
  have key := G'.mul_sum_bernProb_separating_le_of_finite hG' hp (B.subtype (· ∈ S)) hz
  simp only [separating_map_val G' B hBS] at key ⊢
  rwa [hcard] at key

/-- For `z = √(a / b)` the two terms `z b` and `2 a / z` add up to `3 √(a b)`. -/
private theorem sqrt_div_mul_add_two_mul_div (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    √(a / b) * b + 2 * a / √(a / b) = 3 * √(a * b) := by
  have hs : 0 < √(a / b) := Real.sqrt_pos.2 (div_pos ha hb)
  have hs2 : √(a / b) ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have hsb : √(a / b) ^ 2 * b = a := by rw [hs2]; field_simp
  have hab : a * b = (√(a / b) * b) ^ 2 := by
    rw [mul_pow, hs2]; field_simp
  have h2 : 2 * a / √(a / b) = 2 * (√(a / b) * b) := by
    rw [div_eq_iff hs.ne']; linear_combination (-2 : ℝ) * hsb
  rw [hab, Real.sqrt_sq (mul_nonneg hs.le hb.le), h2]
  ring

omit [DecidableEq V] in
/-- The bound for the number of separating edges with a suitable constant `z`. -/
theorem IsBond.mul_sum_bernProb_separating_le_sqrt (hG : G.IsBond) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (B : Finset V) :
    p * ∑ e, bernProb (fun _ => p) (G.separating B e) ≤ 3 * √(#B * Fintype.card E) := by
  rcases Nat.eq_zero_or_pos #B with hB | hB
  · have hempty : ∀ e, G.separating B e = ∅ := fun e =>
      Set.eq_empty_of_forall_notMem fun ω hω => by
        simp [mem_separating, Finset.card_eq_zero.1 hB] at hω
    simp [hempty, hB, bernProb_def, bernExp]
  rcases Nat.eq_zero_or_pos (Fintype.card E) with hE | hE
  · have := Fintype.card_eq_zero_iff.1 hE
    simp
  have ha : (0 : ℝ) < #B := by exact_mod_cast hB
  have hb : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have h := IsBond.mul_sum_bernProb_separating_le hG hp B (Real.sqrt_pos.2 (div_pos ha hb))
  linarith [sqrt_div_mul_add_two_mul_div _ _ ha hb]

end Separation

end Percolation.Network
