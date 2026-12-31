/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Concentration
public import BernoulliCube.ProbeRule.Concentration
public import BernoulliCube.ProbeRule.Tilt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.Influence.ClusterExploration

/-!
# Survival of an arm under thinning

Outline: `GUIDE.md` §11.3. Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1;
sources: the thinned-arm influence bound, §2 (eq. (7)), and the logarithmic gain for influences, §2
(eq. (3)).

A *seed* `(U, z)` is a set `U` of vertices and an optional hyperedge `z`, probed first: its
cluster is rooted at `U` and, when `z` is open, at the members of `z` (`Network.exploreRoots` of
`Percolation.Influence.ClusterExploration`). The seed passes the
test `(S, ρ)` when the mass of its cluster reaches `S` or the cluster meets `ρ`
(`Network.SeedSucceeds`); the size test is `(s, ∅)` and the root test `(⊤, {ρ})`. It fails at the
scale `r` when its cluster has mass below `r` and misses `ρ` (`Network.SeedFails`). Hyperedges of
a set `D` are dead: they are closed, `D.piecewise ⊥ ω`.

In the monotone coupling of a lower level `u` and the base level `q`, `Network.survivalLoss` is
the probability that the seed passes the test at `q` and fails at the scale `r` at `u`, and
`Network.successProb` is the probability `w` of passing the test at `q`.

* `Network.sum_survivalLoss_le` (**survival of an arm**): for scales `r_j ≤ S`, levels
  `u_j = q - η_j` with `K η_j ≤ 1 / 2`, `K ≥ max (1 / q, 1 / (1 - q))`, a prefix factor `L` and
  hyperedge masses at least `1`,
  `∑_j P(pass at q, fail at r_j at u_j) ≤ w (√(2 K² ln (1 / w) ∑_k a_k²) + K² L ∑_j r_j η_j²)
    + ∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {L r_j}`, with the probe weights
  `a_k = ∑_{j : k < L r_j} η_j` (`Network.probeWeight`).
* `Network.sum_survivalLoss_le_of_le`: the form used for sequential trials, with a lower bound `θ`
  on `w`.
* `Network.sum_exp_mul_pow_le`: the prefix exceptions, the last sum above, are at most
  `#J e ^ {-t R}` if every scale is at least `R` and `1 + t ≤ L u_j (1 - 1 / e)`.

The constants for the scales `16 ^ j` of the sources are in `Percolation.Influence.SurvivalScales`.

The proof explores the cluster of the seed (`Percolation.Influence.ClusterExploration`), compares
the base word with the hybrid word that is lower on the first `L r` probes of the exploration of
the lower word (`BernoulliCube.ProbeRule.Tilt`), bounds the linear terms of `-log` of the
likelihood ratio by conditional transport of a sub-Gaussian adapted sum and the completed
prefixes with few opens by a Chernoff bound (`BernoulliCube.ProbeRule.Concentration`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)

/-! ### Seeds and their tests -/

/-- The seed `(U, z)` passes the test `(S, ρ)` in the configuration `ω`: the mass of its cluster
reaches `S`, or its cluster meets `ρ`. The cluster is rooted at `U` and, when the hyperedge `z` is
given and open, at its members (`Network.exploreRoots`). The size test is `(s, ∅)`, the root test
`(⊤, {ρ})`. -/
def SeedSucceeds (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ U : Finset V) (z : Option E)
    (ω : E → Bool) : Prop :=
  S ≤ (G.clusterMass w ν ω (G.exploreRoots U z ω) : WithTop ℝ) ∨
    ¬Disjoint ρ (G.cluster ω (G.exploreRoots U z ω))

/-- The seed `(U, z)` fails at the scale `r` in the configuration `ω`: its cluster has mass below
`r` and misses `ρ`. -/
def SeedFails (w : V → ℝ) (ν : E → ℝ) (ρ U : Finset V) (z : Option E) (r : ℝ)
    (ω : E → Bool) : Prop :=
  G.clusterMass w ν ω (G.exploreRoots U z ω) < r ∧
    Disjoint ρ (G.cluster ω (G.exploreRoots U z ω))

/-- The size test: the cluster of the seed has mass at least `s`. -/
@[simp]
theorem seedSucceeds_coe_empty {w : V → ℝ} {ν : E → ℝ} {s : ℝ} {U : Finset V} {z : Option E}
    {ω : E → Bool} :
    G.SeedSucceeds w ν s ∅ U z ω ↔ s ≤ G.clusterMass w ν ω (G.exploreRoots U z ω) := by
  simp [SeedSucceeds]

/-- The root test: the cluster of the seed meets `ρ`. -/
@[simp]
theorem seedSucceeds_top {w : V → ℝ} {ν : E → ℝ} {ρ U : Finset V} {z : Option E}
    {ω : E → Bool} :
    G.SeedSucceeds w ν ⊤ ρ U z ω ↔ ¬Disjoint ρ (G.cluster ω (G.exploreRoots U z ω)) := by
  simp [SeedSucceeds]

/-- Without roots to meet, a seed fails at the scale `r` when its cluster has mass below `r`. -/
@[simp]
theorem seedFails_empty {w : V → ℝ} {ν : E → ℝ} {U : Finset V} {z : Option E} {r : ℝ}
    {ω : E → Bool} :
    G.SeedFails w ν ∅ U z r ω ↔ G.clusterMass w ν ω (G.exploreRoots U z ω) < r := by
  simp [SeedFails]

/-! ### The survival of an arm -/

variable [DecidableEq E]

/-- The probability of passing the test `(S, ρ)` at the level `q`, with the hyperedges of `D`
closed. -/
noncomputable def successProb (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (U : Finset V) (z : Option E) (D : Finset E) (q : ℝ) : ℝ :=
  bernProb (fun _ => q) {ω | G.SeedSucceeds w ν S ρ U z (D.piecewise ⊥ ω)}

/-- In the monotone coupling of the levels `u ≤ q` (a word `x` of bias `u` and an independent
word `y` of bias `(q - u) / (1 - u)`, so that `x ⊔ y` has bias `q`), with the hyperedges of `D`
closed: the probability that the seed passes the test `(S, ρ)` at the level `q` and fails at the
scale `r` at the level `u`. -/
noncomputable def survivalLoss (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (U : Finset V) (z : Option E) (D : Finset E) (q u r : ℝ) : ℝ :=
  bernExp (fun _ => u) fun x => bernExp (fun _ => (q - u) / (1 - u)) fun y =>
    {ω | G.SeedSucceeds w ν S ρ U z ω}.indicator 1 (D.piecewise ⊥ (x ⊔ y)) *
      {ω | G.SeedFails w ν ρ U z r ω}.indicator 1 (D.piecewise ⊥ x)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The weight `a_k = ∑_{j ∈ J, k < L r_j} η_j` of the probe `k` (counted from `0`): the sum of
the thinnings `η_j` of the scales whose prefix of `L r_j` probes contains it. -/
def probeWeight {α : Type*} (J : Finset α) (r : α → ℕ) (η : α → ℝ) (L k : ℕ) : ℝ :=
  ∑ j ∈ J with k < L * r j, η j

/-- The loss at a scale is at most the probability of passing the test. -/
theorem survivalLoss_le_successProb (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ U : Finset V)
    (z : Option E) (D : Finset E) {q u : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ q) (hq1 : q < 1) (r : ℝ) :
    G.survivalLoss w ν S ρ U z D q u r ≤ G.successProb w ν S ρ U z D q := by
  have hlow : IsLowerBias (fun _ : E => u) fun _ => q := .const hu0 huq hq1
  rw [successProb, bernProb_def, ← bernExp_sup_tiltBias fun _ h => absurd h (huq.trans_lt hq1).ne]
  refine bernExp_mono hlow.isBias_left fun x => bernExp_mono hlow.isBias_tiltBias fun y => ?_
  exact mul_le_of_le_one_right (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_le_self' (fun _ _ => zero_le_one) _)

/-! ### The proof of the survival of an arm -/

section Proof

variable {G}

/-- The test `(S, ρ)` as a stopping condition of the cluster exploration, on the reached vertices
`R` and the open probes `O`. -/
private def testStop (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ R : Finset V) (O : Finset E) :
    Prop :=
  S ≤ ((∑ v ∈ R, w v + ∑ e ∈ O, ν e : ℝ) : WithTop ℝ) ∨ ¬Disjoint ρ R

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The test is a monotone stopping condition. -/
private theorem isMonotoneStop_testStop {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) (S : WithTop ℝ) (ρ : Finset V) :
    IsMonotoneStop (testStop w ν S ρ) := by
  intro R R' O O' hR hO h
  unfold testStop at h ⊢
  rcases h with h | h
  · refine Or.inl (le_trans h (WithTop.coe_le_coe.2 (add_le_add ?_ ?_)))
    · exact Finset.sum_le_sum_of_subset_of_nonneg hR fun v _ _ => hw v
    · exact Finset.sum_le_sum_of_subset_of_nonneg hO fun e _ _ => hν e
  · exact Or.inr fun hd => h (hd.mono_right hR)

/-- The test is decided by the full transcript of the exploration that stops at the test. -/
private theorem seedSucceeds_iff_of_history_eq {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {S : WithTop ℝ} {ρ U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {x x' : E → Bool}
    (h : (G.exploreRule U z (testStop w ν S ρ)).history (Fintype.card E) x =
      (G.exploreRule U z (testStop w ν S ρ)).history (Fintype.card E) x') :
    G.SeedSucceeds w ν S ρ U z x ↔ G.SeedSucceeds w ν S ρ U z x' := by
  have hst := isMonotoneStop_testStop hw hν S ρ
  change testStop w ν S ρ _ _ ↔ testStop w ν S ρ _ _
  rw [← G.stop_exploreRule_history_card_iff hst hz x,
    ← G.stop_exploreRule_history_card_iff hst hz x', h]

omit [DecidableEq E] in
/-- The test is increasing in the configuration. -/
private theorem seedSucceeds_mono {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 0 ≤ ν e) {S : WithTop ℝ} {ρ U : Finset V} {z : Option E} {x x' : E → Bool}
    (hxx' : x ≤ x') (h : G.SeedSucceeds w ν S ρ U z x) : G.SeedSucceeds w ν S ρ U z x' := by
  have hC : G.exploreRoots U z x ⊆ G.cluster x (G.exploreRoots U z x') :=
    (G.exploreRoots_mono U z hxx').trans (G.subset_cluster x _)
  refine h.imp (fun h => h.trans (WithTop.coe_le_coe.2 ?_)) fun h hd => h (hd.mono_right ?_)
  · exact (G.clusterMass_mono_right hw hν hC).trans (G.clusterMass_mono hw hν hxx' _)
  · exact (G.cluster_subset_cluster hC).trans (G.cluster_mono hxx' _)

/-- **A hybrid success over a lower failure**: if the hybrid word passes the test while the lower
word fails at the scale `r ≤ S`, the exploration of the lower word completes its first `k` probes
with fewer than `r` open answers. Either the hybrid succeeds within the prefix, which it shares
with the lower word, or it completes the prefix, whose open answers give the lower cluster mass. -/
private theorem probeCount_eq_and_openCount_lt {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) {S : WithTop ℝ} {ρ U : Finset V} {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {r : ℝ} (hrS : (r : WithTop ℝ) ≤ S)
    (k : ℕ) {x y : E → Bool}
    (hA : G.SeedSucceeds w ν S ρ U z ((G.exploreRule U z (testStop w ν S ρ)).hybrid k x y))
    (hF : G.SeedFails w ν ρ U z r x) :
    (G.exploreRule U z (testStop w ν S ρ)).probeCount k x = k ∧
      ((G.exploreRule U z (testStop w ν S ρ)).openCount k x : ℝ) < r := by
  set R := G.exploreRule U z (testStop w ν S ρ)
  have hν0 : ∀ e, 0 ≤ ν e := fun e => zero_le_one.trans (hν e)
  have hnotA : ¬G.SeedSucceeds w ν S ρ U z x := by
    rintro (h | h)
    · exact (WithTop.coe_le_coe.1 (hrS.trans h)).not_gt hF.1
    · exact h hF.2
  have hlen : R.probeCount k x = k := by
    by_contra hne
    have hlt : (R.history k x).length < k := lt_of_le_of_ne (R.length_history_le k x) hne
    have hfull : R.history (Fintype.card E) (R.hybrid k x y) = R.history (Fintype.card E) x := by
      have hx' := R.history_hybrid k x y
      rw [R.history_card_eq_of_next_eq_none (R.next_history_eq_none (hx' ▸ hlt)), hx',
        R.history_card_eq_of_next_eq_none (R.next_history_eq_none hlt)]
    exact hnotA ((seedSucceeds_iff_of_history_eq hw hν0 hz hfull).1 hA)
  refine ⟨hlen, lt_of_not_ge fun hge => ?_⟩
  have h1 := G.card_openEdges_exploreRule_history_le_clusterMass (U := U) hw hν hz
    (testStop w ν S ρ) x k
  rw [card_openEdges_history] at h1
  exact (hge.trans h1).not_gt hF.1

/-- **The loss of the test at one scale** in a network without dead hyperedges: at most the mean
of `1 - L_k` on the success, `L_k` the likelihood ratio of the first `k` probes, plus the
probability of a completed prefix with fewer than `r` opens. -/
private theorem survivalLoss_le_core {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) (S : WithTop ℝ) (ρ U : Finset V) {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {q u : ℝ} (hu0 : 0 ≤ u) (huq : u ≤ q)
    (hq1 : q < 1) {r : ℝ} (hrS : (r : WithTop ℝ) ≤ S) (k : ℕ) :
    G.survivalLoss w ν S ρ U z ∅ q u r ≤
      bernExp (fun _ => q) (fun x =>
          (1 - (G.exploreRule U z (testStop w ν S ρ)).lr (fun _ => u) (fun _ => q) k x) *
            {x | G.SeedSucceeds w ν S ρ U z x}.indicator 1 x) +
        Real.exp r * (1 - u + u / Real.exp 1) ^ k := by
  set R := G.exploreRule U z (testStop w ν S ρ)
  set A : Set (E → Bool) := {x | G.SeedSucceeds w ν S ρ U z x}
  set F : Set (E → Bool) := {x | G.SeedFails w ν ρ U z r x}
  set C : Set (E → Bool) := {x | R.probeCount k x = k ∧ (R.openCount k x : ℝ) < r}
  set pu : E → ℝ := fun _ => u
  set pt : E → ℝ := tiltBias pu fun _ => q
  have hν0 : ∀ e, 0 ≤ ν e := fun e => zero_le_one.trans (hν e)
  have hlow : IsLowerBias pu fun _ => q := fun _ => ⟨hu0, huq, hq1⟩
  have hpu : IsBias pu := hlow.isBias_left
  have hpt : IsBias pt := hlow.isBias_tiltBias
  have hind : ∀ (B : Set (E → Bool)) x, 0 ≤ B.indicator (1 : (E → Bool) → ℝ) x ∧
      B.indicator (1 : (E → Bool) → ℝ) x ≤ 1 := fun B x =>
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) x,
      Set.indicator_le_self' (fun _ _ => zero_le_one) x⟩
  have hptw : ∀ x y, A.indicator (1 : (E → Bool) → ℝ) (x ⊔ y) * F.indicator 1 x ≤
      (A.indicator 1 (x ⊔ y) - A.indicator 1 (R.hybrid k x y)) + C.indicator 1 x := by
    intro x y
    by_cases hh : R.hybrid k x y ∈ A
    · have hb : x ⊔ y ∈ A := seedSucceeds_mono hw hν0 (R.hybrid_le k x y) hh
      simp only [Set.indicator_of_mem hh, Set.indicator_of_mem hb, Pi.one_apply, sub_self,
        zero_add, one_mul]
      by_cases hF : x ∈ F
      · rw [Set.indicator_of_mem hF,
          Set.indicator_of_mem
            (show x ∈ C from probeCount_eq_and_openCount_lt hw hν hz hrS k hh hF)]
      · rw [Set.indicator_of_notMem hF]
        exact (hind C x).1
    · rw [Set.indicator_of_notMem hh, sub_zero]
      calc A.indicator (1 : (E → Bool) → ℝ) (x ⊔ y) * F.indicator 1 x
          ≤ A.indicator 1 (x ⊔ y) * 1 := mul_le_mul_of_nonneg_left (hind F x).2 (hind A _).1
        _ ≤ A.indicator 1 (x ⊔ y) + C.indicator 1 x := by
          rw [mul_one]
          exact le_add_of_nonneg_right (hind C x).1
  have hsup := bernExp_sup_tiltBias (p' := pu) (p := fun _ => q)
    (fun _ h => absurd h (huq.trans_lt hq1).ne) (A.indicator (1 : (E → Bool) → ℝ))
  have hhyb := R.bernExp_hybrid hlow k (A.indicator (1 : (E → Bool) → ℝ))
  have hC : (bernExp pu fun x => bernExp pt fun _ => C.indicator (1 : (E → Bool) → ℝ) x) ≤
      Real.exp r * (1 - u + u / Real.exp 1) ^ k := by
    simp only [bernExp_const]
    exact R.bernProb_openCount_lt_le hpu (huq.trans hq1.le) (fun _ _ => le_rfl) k r
  calc G.survivalLoss w ν S ρ U z ∅ q u r
      = bernExp pu fun x => bernExp pt fun y =>
          A.indicator (1 : (E → Bool) → ℝ) (x ⊔ y) * F.indicator 1 x := by
        simp only [survivalLoss, Finset.piecewise_empty]
        rfl
    _ ≤ bernExp pu fun x => bernExp pt fun y =>
          (A.indicator (1 : (E → Bool) → ℝ) (x ⊔ y) - A.indicator 1 (R.hybrid k x y)) +
            C.indicator 1 x :=
        bernExp_mono hpu fun x => bernExp_mono hpt fun y => hptw x y
    _ = (bernExp pu fun x => bernExp pt fun y => A.indicator (1 : (E → Bool) → ℝ) (x ⊔ y)) -
          (bernExp pu fun x => bernExp pt fun y => A.indicator 1 (R.hybrid k x y)) +
          bernExp pu fun x => bernExp pt fun _ => C.indicator 1 x := by
        rw [← bernExp_sub, ← bernExp_add]
        refine bernExp_congr _ fun x => ?_
        rw [← bernExp_sub, ← bernExp_add]
    _ = bernExp (fun _ => q) (fun x => (1 - R.lr pu (fun _ => q) k x) * A.indicator 1 x) +
          bernExp pu fun x => bernExp pt fun _ => C.indicator (1 : (E → Bool) → ℝ) x := by
        rw [hsup, hhyb, ← bernExp_sub]
        congr 1
        exact bernExp_congr _ fun x => by ring
    _ ≤ _ := add_le_add le_rfl hC

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The weights of the prefixes**: summing the scores of the prefixes of `L r_j` probes with the
thinnings `η_j` gives the score sum with the probe weights `a_i`. -/
private theorem sum_mul_sum_range_eq {α : Type*} (J : Finset α) (r : α → ℕ) (η : α → ℝ) (L : ℕ)
    (Y : ℕ → ℝ) :
    ∑ j ∈ J, η j * ∑ i ∈ range (L * r j), Y i =
      ∑ i ∈ range (L * J.sup r), probeWeight J r η L i * Y i := by
  simp only [mul_sum, probeWeight, sum_mul]
  refine sum_comm' fun j i => ?_
  simp only [mem_range, mem_filter]
  exact ⟨fun ⟨hj, hi⟩ => ⟨⟨hj, hi⟩, hi.trans_le (Nat.mul_le_mul_left L (le_sup (f := r) hj))⟩,
    fun h => h.1⟩

/-- **Survival of an arm without dead hyperedges** and with a seed hyperedge with members. -/
private theorem sum_survivalLoss_le_core {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e, 1 ≤ ν e) (S : WithTop ℝ) (ρ U : Finset V) {z : Option E}
    (hz : ∀ e, z = some e → (G.members e).Nonempty) {q K : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hKq : q⁻¹ ≤ K) (hK1q : (1 - q)⁻¹ ≤ K) {α : Type*}
    (J : Finset α) (r : α → ℕ) (u : α → ℝ) (hu : ∀ j ∈ J, u j ≤ q)
    (huK : ∀ j ∈ J, K * (q - u j) ≤ 1 / 2) (hrS : ∀ j ∈ J, ((r j : ℝ) : WithTop ℝ) ≤ S)
    (L : ℕ) :
    ∑ j ∈ J, G.survivalLoss w ν S ρ U z ∅ q (u j) (r j) ≤
      G.successProb w ν S ρ U z ∅ q *
          (Real.sqrt (2 * K ^ 2 * Real.log (G.successProb w ν S ρ U z ∅ q)⁻¹ *
              ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) +
            K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2) +
        ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
  set R := G.exploreRule U z (testStop w ν S ρ)
  set A : Set (E → Bool) := {x | G.SeedSucceeds w ν S ρ U z x}
  set p : E → ℝ := fun _ => q
  set N := L * J.sup r
  set a : ℕ → ℝ := probeWeight J r (fun j => q - u j) L
  set W : (E → Bool) → ℝ := fun x => ∑ i ∈ range N, a i * R.score p i x
  have hp : IsBias p := fun _ => ⟨hq0.le, hq1.le⟩
  have hK0 : 0 < K := (inv_pos.2 hq0).trans_le hKq
  have hu0 : ∀ j ∈ J, 0 ≤ u j := fun j hj => by
    have h1 := huK j hj
    have h2 : q⁻¹ * (q - u j) ≤ K * (q - u j) :=
      mul_le_mul_of_nonneg_right hKq (sub_nonneg.2 (hu j hj))
    rw [inv_mul_eq_div, div_le_iff₀ hq0] at h2
    nlinarith
  have hexc : 0 ≤ ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
    refine sum_nonneg fun j hj => mul_nonneg (Real.exp_pos _).le (pow_nonneg ?_ _)
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have := div_nonneg (hu0 j hj) he.le
    linarith [hu j hj]
  have hwA : G.successProb w ν S ρ U z ∅ q = bernProb p A := by
    simp only [successProb, Finset.piecewise_empty]
    rfl
  rw [hwA]
  rcases (bernProb_nonneg hp A).eq_or_lt with hw0 | hwpos
  · -- no success: every loss vanishes
    have h0 : ∑ j ∈ J, G.survivalLoss w ν S ρ U z ∅ q (u j) (r j) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      have := G.survivalLoss_le_successProb w ν S ρ U z ∅ (hu0 j hj) (hu j hj) hq1 (r j)
      rwa [hwA, ← hw0] at this
    rw [← hw0, zero_mul, zero_add]
    exact h0.trans hexc
  -- the linear terms of `1 - L` at every scale
  have hpt : ∀ x, ∑ j ∈ J, (1 - R.lr (fun _ => u j) p (L * r j) x) * A.indicator 1 x ≤
      A.indicator W x + (K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2) * A.indicator 1 x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      calc ∑ j ∈ J, (1 - R.lr (fun _ => u j) p (L * r j) x)
          ≤ ∑ j ∈ J, ((q - u j) * ∑ i ∈ range (L * r j), R.score p i x +
              ((L * r j : ℕ) : ℝ) * (q - u j) ^ 2 * K ^ 2) :=
            sum_le_sum fun j hj => R.one_sub_lr_le hq0 hq1 hKq hK1q (hu j hj) (huK j hj) _ x
        _ = W x + K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2 := by
            rw [sum_add_distrib, sum_mul_sum_range_eq J r (fun j => q - u j) L
              (fun i => R.score p i x), mul_sum]
            congr 1
            refine sum_congr rfl fun j _ => ?_
            push_cast
            ring
    · simp [Set.indicator_of_notMem hx]
  -- the sub-Gaussian bound on the score sum
  have hσ : ∀ t, 0 < t → bernExp p (fun x => Real.exp (t * W x)) ≤
      Real.exp (t ^ 2 * (K * Real.sqrt (∑ i ∈ range N, a i ^ 2)) ^ 2 / 2) := by
    intro t _
    have hK : ∀ i b, R.Reads i → |probeScore p (i, b)| ≤ K := fun i b _ =>
      abs_probeScore_le hq0 hq1 hKq hK1q b
    refine (R.bernExp_exp_sum_score_le hp hK N a t).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (a i))]
    ring_nf
  have htr := bernExp_indicator_le_of_exp_le hp hσ hwpos
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg (a i))] at htr
  calc ∑ j ∈ J, G.survivalLoss w ν S ρ U z ∅ q (u j) (r j)
      ≤ ∑ j ∈ J, (bernExp p (fun x => (1 - R.lr (fun _ => u j) p (L * r j) x) * A.indicator 1 x)
          + Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j)) :=
        sum_le_sum fun j hj => survivalLoss_le_core hw hν S ρ U hz (hu0 j hj) (hu j hj) hq1
          (hrS j hj) (L * r j)
    _ = bernExp p (fun x => ∑ j ∈ J, (1 - R.lr (fun _ => u j) p (L * r j) x) * A.indicator 1 x)
          + ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
        rw [sum_add_distrib, bernExp_finset_sum]
    _ ≤ bernExp p (fun x => A.indicator W x +
            (K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2) * A.indicator 1 x)
          + ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) :=
        add_le_add (bernExp_mono hp hpt) le_rfl
    _ ≤ bernProb p A * (Real.sqrt (2 * K ^ 2 * Real.log (bernProb p A)⁻¹ *
            ∑ k ∈ range N, a k ^ 2) + K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2)
          + ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
        refine add_le_add ?_ le_rfl
        rw [bernExp_add, bernExp_const_mul, mul_add]
        refine add_le_add (htr.trans_eq ?_) (le_of_eq (mul_comm _ _))
        congr 2
        ring

/-- **Dead hyperedges as empty hyperedges**: a seed has the same roots, cluster and mass in the
network with the hyperedges of `D` emptied (and given mass `1`) as with the hyperedges of `D`
closed. -/
private theorem restrict_dead (w : V → ℝ) (ν : E → ℝ) (U : Finset V) (z : Option E)
    (D : Finset E) (x : E → Bool) :
    (G.restrict (· ∉ D)).cluster x ((G.restrict (· ∉ D)).exploreRoots U z x) =
        G.cluster (D.piecewise ⊥ x) (G.exploreRoots U z (D.piecewise ⊥ x)) ∧
      (G.restrict (· ∉ D)).clusterMass w (D.piecewise 1 ν) x
          ((G.restrict (· ∉ D)).exploreRoots U z x) =
        G.clusterMass w ν (D.piecewise ⊥ x) (G.exploreRoots U z (D.piecewise ⊥ x)) := by
  have h := piecewise_bot_apply D x
  have hroots : (G.restrict (· ∉ D)).exploreRoots U z x =
      G.exploreRoots U z (D.piecewise ⊥ x) := by
    rcases z with _ | e
    · rfl
    · by_cases hd : e ∈ D <;> simp [exploreRoots, members_restrict, hd]
  rw [hroots, G.cluster_restrict h, G.clusterMass_restrict h, clusterMass_def, clusterMass_def]
  refine ⟨rfl, congrArg _ (sum_congr rfl fun e he => ?_)⟩
  exact Finset.piecewise_eq_of_notMem _ _ _ (piecewise_bot_eq_true.1 (mem_openCluster.1 he).1).2

omit [DecidableEq E] [Fintype V] [Fintype E] in
/-- A seed hyperedge without members roots nothing: it may be dropped. -/
private theorem exploreRoots_filter (U : Finset V) (z : Option E) (x : E → Bool) :
    G.exploreRoots U (z.filter fun e => decide (G.members e).Nonempty) x =
      G.exploreRoots U z x := by
  rcases z with _ | e
  · rfl
  · by_cases hm : (G.members e).Nonempty
    · simp [Option.filter, hm]
    · simp [Option.filter, exploreRoots, not_nonempty_iff_eq_empty.1 hm]

end Proof

/-- **Survival of an arm under thinning** (thinned-arm source, §2, general form of (7)). Let the
hyperedges outside `D` have masses at least `1`, the vertices nonnegative masses, `0 < q < 1`,
`K ≥ max (1 / q, 1 / (1 - q))`, and, for every scale `j ∈ J`, a level `u_j ≤ q` with
`K (q - u_j) ≤ 1 / 2` and a scale `r_j ≤ S`. With `w` the probability of passing the test at the
level `q` and the prefix factor `L`,
`∑_j P(pass at q, fail at r_j at u_j) ≤ w (√(2 K² ln (1 / w) ∑_k a_k²) + K² L ∑_j r_j η_j²)
  + ∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {L r_j}`, where `η_j = q - u_j`. -/
theorem sum_survivalLoss_le {w : V → ℝ} {ν : E → ℝ} {D : Finset E} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e ∉ D, 1 ≤ ν e) (S : WithTop ℝ) (ρ U : Finset V) (z : Option E) {q K : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hKq : q⁻¹ ≤ K) (hK1q : (1 - q)⁻¹ ≤ K) {α : Type*}
    (J : Finset α) (r : α → ℕ) (u : α → ℝ) (hu : ∀ j ∈ J, u j ≤ q)
    (huK : ∀ j ∈ J, K * (q - u j) ≤ 1 / 2) (hrS : ∀ j ∈ J, ((r j : ℝ) : WithTop ℝ) ≤ S)
    (L : ℕ) :
    ∑ j ∈ J, G.survivalLoss w ν S ρ U z D q (u j) (r j) ≤
      G.successProb w ν S ρ U z D q *
          (Real.sqrt (2 * K ^ 2 * Real.log (G.successProb w ν S ρ U z D q)⁻¹ *
              ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) +
            K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2) +
        ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
  set G' := G.restrict (· ∉ D)
  set ν' : E → ℝ := D.piecewise 1 ν
  set z' := z.filter fun e => decide (G'.members e).Nonempty
  have hν' : ∀ e, 1 ≤ ν' e := fun e => by
    by_cases he : e ∈ D
    · simp [ν', Finset.piecewise_eq_of_mem _ _ _ he]
    · simpa [ν', Finset.piecewise_eq_of_notMem _ _ _ he] using hν e he
  have hz' : ∀ e, z' = some e → (G'.members e).Nonempty := fun e he => by
    simpa using (Option.filter_eq_some_iff.1 he).2
  have hroots : ∀ x, G'.exploreRoots U z' x = G'.exploreRoots U z x := fun x =>
    exploreRoots_filter U z x
  have hS : ∀ x, G'.SeedSucceeds w ν' S ρ U z' x ↔
      G.SeedSucceeds w ν S ρ U z (D.piecewise ⊥ x) := fun x => by
    obtain ⟨hC, hM⟩ := restrict_dead (G := G) w ν U z D x
    simp only [SeedSucceeds, hroots, G', ν', hC, hM]
  have hF : ∀ r x, G'.SeedFails w ν' ρ U z' r x ↔
      G.SeedFails w ν ρ U z r (D.piecewise ⊥ x) := fun r x => by
    obtain ⟨hC, hM⟩ := restrict_dead (G := G) w ν U z D x
    simp only [SeedFails, hroots, G', ν', hC, hM]
  have hind : ∀ (P P' : (E → Bool) → Prop), (∀ v, P' v ↔ P (D.piecewise ⊥ v)) →
      ∀ v, {ω | P ω}.indicator (1 : (E → Bool) → ℝ) (D.piecewise ⊥ v) =
        {ω | P' ω}.indicator 1 v :=
    fun P P' h v => by
      by_cases hv : P' v
      · rw [Set.indicator_of_mem (show D.piecewise ⊥ v ∈ {ω | P ω} from (h v).1 hv),
          Set.indicator_of_mem (show v ∈ {ω | P' ω} from hv)]
        rfl
      · rw [Set.indicator_of_notMem
          (show D.piecewise ⊥ v ∉ {ω | P ω} from fun h' => hv ((h v).2 h')),
          Set.indicator_of_notMem (show v ∉ {ω | P' ω} from hv)]
  have hloss : ∀ u r, G.survivalLoss w ν S ρ U z D q u r = G'.survivalLoss w ν' S ρ U z' ∅ q u r :=
    fun u r => by
      simp only [survivalLoss, Finset.piecewise_empty]
      refine bernExp_congr _ fun x => bernExp_congr _ fun y => ?_
      rw [hind (G.SeedSucceeds w ν S ρ U z) (G'.SeedSucceeds w ν' S ρ U z') hS,
        hind (G.SeedFails w ν ρ U z r) (G'.SeedFails w ν' ρ U z' r) (hF r)]
  have hprob : G.successProb w ν S ρ U z D q = G'.successProb w ν' S ρ U z' ∅ q := by
    simp only [successProb, Finset.piecewise_empty]
    congr 1
    ext x
    exact (hS x).symm
  simp only [hloss, hprob]
  exact sum_survivalLoss_le_core hw hν' S ρ U hz' hq0 hq1 hKq hK1q J r u hu huK hrS L

/-- **Survival above a threshold**: when the probability `w` of passing the test is at least
`θ > 0`, the loss is at most `c_θ w` plus the prefix exceptions, with
`c_θ = √(2 K² ln (1 / θ) ∑_k a_k²) + K² L ∑_j r_j η_j²`. -/
theorem sum_survivalLoss_le_of_le {w : V → ℝ} {ν : E → ℝ} {D : Finset E} (hw : ∀ v, 0 ≤ w v)
    (hν : ∀ e ∉ D, 1 ≤ ν e) (S : WithTop ℝ) (ρ U : Finset V) (z : Option E) {q K : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hKq : q⁻¹ ≤ K) (hK1q : (1 - q)⁻¹ ≤ K) {α : Type*}
    (J : Finset α) (r : α → ℕ) (u : α → ℝ) (hu : ∀ j ∈ J, u j ≤ q)
    (huK : ∀ j ∈ J, K * (q - u j) ≤ 1 / 2) (hrS : ∀ j ∈ J, ((r j : ℝ) : WithTop ℝ) ≤ S)
    (L : ℕ) {θ : ℝ} (hθ : 0 < θ) (hθw : θ ≤ G.successProb w ν S ρ U z D q) :
    ∑ j ∈ J, G.survivalLoss w ν S ρ U z D q (u j) (r j) ≤
      (Real.sqrt (2 * K ^ 2 * Real.log θ⁻¹ *
          ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) +
        K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2) * G.successProb w ν S ρ U z D q +
      ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) := by
  have hw0 : 0 < G.successProb w ν S ρ U z D q := lt_of_lt_of_le hθ hθw
  have hlog : Real.log (G.successProb w ν S ρ U z D q)⁻¹ ≤ Real.log θ⁻¹ :=
    Real.log_le_log (inv_pos.mpr hw0) (inv_anti₀ hθ hθw)
  have hA : 0 ≤ ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsq : Real.sqrt (2 * K ^ 2 * Real.log (G.successProb w ν S ρ U z D q)⁻¹ *
        ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) ≤
      Real.sqrt (2 * K ^ 2 * Real.log θ⁻¹ *
        ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog (by positivity)) hA)
  have h1 := G.sum_survivalLoss_le hw hν S ρ U z hq0 hq1 hKq hK1q J r u hu huK hrS L
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add_left hsq (K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2)) hw0.le
  linarith [h1, h2, mul_comm (G.successProb w ν S ρ U z D q)
    (Real.sqrt (2 * K ^ 2 * Real.log θ⁻¹ *
      ∑ k ∈ range (L * J.sup r), probeWeight J r (fun j => q - u j) L k ^ 2) +
        K ^ 2 * L * ∑ j ∈ J, (r j : ℝ) * (q - u j) ^ 2)]

/-! ### The prefix exceptions -/

/-- **Completed prefixes with few opens**: if `1 + t ≤ L u (1 - 1 / e)` and `0 ≤ u ≤ 1`, then
`e ^ r (1 - u + u / e) ^ {L r} ≤ e ^ {-t r}`. -/
theorem exp_mul_pow_le_exp_neg {u t : ℝ} {L r : ℕ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : 1 + t ≤ L * u * (1 - (Real.exp 1)⁻¹)) :
    Real.exp r * (1 - u + u / Real.exp 1) ^ (L * r) ≤ Real.exp (-(t * r)) := by
  have he : 1 - (Real.exp 1)⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.2 (Real.exp_pos 1).le)
  have ha : 1 - u + u / Real.exp 1 = 1 - u * (1 - (Real.exp 1)⁻¹) := by ring
  have h0 : 0 ≤ 1 - u * (1 - (Real.exp 1)⁻¹) :=
    sub_nonneg.2 ((mul_le_of_le_one_right hu0 he).trans hu1)
  calc Real.exp r * (1 - u + u / Real.exp 1) ^ (L * r)
      ≤ Real.exp r * Real.exp (-(u * (1 - (Real.exp 1)⁻¹))) ^ (L * r) := by
        rw [ha]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) _)
          (Real.exp_pos _).le
    _ = Real.exp (r - r * (L * u * (1 - (Real.exp 1)⁻¹))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ Real.exp (-(t * r)) := Real.exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)])

/-- **The prefix exceptions**: if `1 + t ≤ L u_j (1 - 1 / e)`, `0 ≤ u_j ≤ 1` and `R ≤ r_j` for
every scale, with `t ≥ 0`, then `∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {L r_j} ≤ #J e ^ {-t R}`. -/
theorem sum_exp_mul_pow_le {α : Type*} (J : Finset α) {r : α → ℕ} {u : α → ℝ} {L : ℕ}
    {t R : ℝ} (ht : 0 ≤ t)
    (hu : ∀ j ∈ J, 0 ≤ u j ∧ u j ≤ 1 ∧ 1 + t ≤ L * u j * (1 - (Real.exp 1)⁻¹))
    (hR : ∀ j ∈ J, R ≤ r j) :
    ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j) ≤
      #J * Real.exp (-(t * R)) := by
  calc ∑ j ∈ J, Real.exp (r j) * (1 - u j + u j / Real.exp 1) ^ (L * r j)
      ≤ ∑ _j ∈ J, Real.exp (-(t * R)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨h0, h1, h2⟩ := hu j hj
        have hR' : t * R ≤ t * r j := mul_le_mul_of_nonneg_left (hR j hj) ht
        exact (exp_mul_pow_le_exp_neg (r := r j) (L := L) h0 h1 h2).trans
          (Real.exp_le_exp.mpr (by linarith))
    _ = #J * Real.exp (-(t * R)) := by rw [Finset.sum_const, nsmul_eq_mul]

end Percolation.Network
