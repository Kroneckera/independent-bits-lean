/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.WindowScores
public import BernoulliCube.ZeroCovariance
public import Percolation.Influence.Trials

/-!
# Survival of a terminal arm through a pivotal hyperedge

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

The core network has the terminals `x ≠ y` of mass `m` (`terminalMass x y m`) and hyperedges of
mass `1`; the scales are `16 ^ j ≤ m`, `a ≤ j < a + n`, at levels `u_j` slightly below `1 / 2`.
The hyperedge `i` is pivotal for `x ∼ y` at `z` when, with `i` closed, `x` and `y` lie in distinct
clusters that both meet `i`. The arm of `x` through `i` **fails** at the threshold `s`
(`Network.ArmFails`) when every member of `i` in the cluster of `x` has a thinned cluster of mass
below `s`.

**The scan** (`Network.armSeeds`, on the sequential trials of `Influence/Trials`): with `i` dead,
the trial `0` explores the cluster `C_y` of `y`; the trials `1, 2, …` explore the members of `i` in
the order of `(G.members i).toList`, each in the residual network, and succeed when they reach `x`
(`Network.ArmScanSucceeds`). When `i` is pivotal:

* the deleted vertices avoid the cluster `C_x` of `x` before the first success
  (`disjoint_scanState_cluster`); the residual cluster of a member of `i` in `C_x` is then `C_x`
  (`Network.cluster_scanState`), so some trial succeeds (`exists_armScanSucceeds`);
* a successful seed is a member of `i` joined to `x`, so if the arm of `x` fails at a lower level,
  that seed fails there (`seedFails_of_armFails`).

Conversely, after an exposure of `C_y` that misses `x` and meets `i`, a success makes `i` pivotal
(`conn_of_armScan_exposure`). The sequential trials with the survival of an arm (root test, `K = 2`)
give `Network.sum_bernExp_coordDeriv_mul_armFails_le`, for any prefix factor and any threshold; the
constant of survival and the prefix exceptions stay explicit, and `Influence/SurvivalScales`
estimates them.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Arms through a hyperedge -/

/-- The arm of `x` through the hyperedge `i` **fails** at the threshold `s` for the lower
configuration `ω` below `z`: every member of `i` joined to `x` at `z` once `i` is closed has, at
`ω` with `i` closed, a cluster of mass below `s`. -/
def ArmFails (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (x : V) (ω z : E → Bool) : Prop :=
  ∀ v ∈ G.members i, G.conn (Function.update z i false) x v →
    G.clusterMass w ν (Function.update ω i false) {v} < s

/-- Unfolding of `Network.ArmFails`. -/
theorem armFails_def (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (x : V) (ω z : E → Bool) :
    G.ArmFails w ν s i x ω z ↔ ∀ v ∈ G.members i, G.conn (Function.update z i false) x v →
      G.clusterMass w ν (Function.update ω i false) {v} < s :=
  Iff.rfl

/-! ### The arm scan -/

/-- The seeds of the scan of the arm of `x` through `i`: first the terminal `y`, then the members
of `i` in the order of `(G.members i).toList`, then `y` again. -/
noncomputable def armSeeds (i : E) (y : V) (k : ℕ) : Finset V × Option E :=
  ({if k = 0 then y else (G.members i).toList.getD (k - 1) y}, none)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The first seed is the terminal `y`. -/
@[simp]
theorem armSeeds_zero (i : E) (y : V) : G.armSeeds i y 0 = ({y}, none) := by
  simp [armSeeds]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The seed `k + 1` is the member `k` of `i`, or `y` past the last member. -/
theorem armSeeds_succ (i : E) (y : V) (k : ℕ) :
    G.armSeeds i y (k + 1) = ({(G.members i).toList.getD k y}, none) := by
  simp [armSeeds]

/-- The trial `k` of the arm scan succeeds at `z`: its seed is live and its residual cluster
contains `x`. -/
def ArmScanSucceeds (i : E) (x y : V) (z : E → Bool) (k : ℕ) : Prop :=
  SeedLive (G.armSeeds i y k) (G.scanState (G.armSeeds i y) {i} z k) ∧
    x ∈ G.cluster ((G.scanState (G.armSeeds i y) {i} z k).2.piecewise ⊥ z)
      (G.armSeeds i y k).1

/-- Unfolding of `Network.ArmScanSucceeds`. -/
theorem armScanSucceeds_def (i : E) (x y : V) (z : E → Bool) (k : ℕ) :
    G.ArmScanSucceeds i x y z k ↔
      SeedLive (G.armSeeds i y k) (G.scanState (G.armSeeds i y) {i} z k) ∧
        x ∈ G.cluster ((G.scanState (G.armSeeds i y) {i} z k).2.piecewise ⊥ z)
          (G.armSeeds i y k).1 :=
  Iff.rfl

variable {L : ℕ}

/-- The exposure of the arm scan run at the level index `b`: the cluster of `y` with `i` closed
misses `x` and meets `i`. -/
def armExposure (i : E) (x y : V) (b : ℕ) : Set (E × Fin L → Bool) :=
  {ξ | x ∉ (G.scanState (G.armSeeds i y) {i} (levelConfig b ξ) 1).1 ∧
    ¬Disjoint (G.members i) (G.scanState (G.armSeeds i y) {i} (levelConfig b ξ) 1).1}

/-- Unfolding of `Network.armExposure`. -/
theorem mem_armExposure {i : E} {x y : V} {b : ℕ} {ξ : E × Fin L → Bool} :
    ξ ∈ G.armExposure i x y b ↔
      x ∉ (G.scanState (G.armSeeds i y) {i} (levelConfig b ξ) 1).1 ∧
        ¬Disjoint (G.members i) (G.scanState (G.armSeeds i y) {i} (levelConfig b ξ) 1).1 :=
  Iff.rfl

variable {G}

/-! ### The states of the arm scan -/

/-- **A trial of the arm scan sees the whole cluster of its seed**: it succeeds exactly when its
seed is live and joined to `x` with `i` closed. -/
theorem armScanSucceeds_iff {i : E} {x y : V} {z : E → Bool} {k : ℕ} :
    G.ArmScanSucceeds i x y z k ↔
      SeedLive (G.armSeeds i y k) (G.scanState (G.armSeeds i y) {i} z k) ∧
        x ∈ G.cluster (Function.update z i false) (G.armSeeds i y k).1 := by
  refine and_congr_right fun hlive => ?_
  rw [cluster_scanState le_rfl hlive.1, piecewise_singleton_bot]

/-- The deleted vertices after a trial of a live seed. -/
private theorem scanState_armSeeds_succ_fst {i : E} {y : V} {z : E → Bool} {k : ℕ}
    (h : SeedLive (G.armSeeds i y k) (G.scanState (G.armSeeds i y) {i} z k)) :
    (G.scanState (G.armSeeds i y) {i} z (k + 1)).1 = (G.scanState (G.armSeeds i y) {i} z k).1 ∪
      G.cluster (Function.update z i false) (G.armSeeds i y k).1 := by
  rw [scanState_succ, scanStep_fst_of_seedLive h, trialCluster_def,
    cluster_scanState_of_seedLive le_rfl h, piecewise_singleton_bot]
  rfl

/-- After the trial `0` the deleted vertices are the cluster of `y` with `i` closed. -/
theorem scanState_armSeeds_one_fst (i : E) (y : V) (z : E → Bool) :
    (G.scanState (G.armSeeds i y) {i} z 1).1 = G.cluster (Function.update z i false) {y} := by
  rw [scanState_armSeeds_succ_fst (seedLive_iff.2 ⟨by simp, by simp⟩)]
  simp

/-- **Before the first success the deleted vertices avoid the cluster of `x`**, when `x` and `y`
are not joined with `i` closed. -/
theorem disjoint_scanState_cluster {i : E} {x y : V} {z : E → Bool}
    (hxy : ¬G.conn (Function.update z i false) x y) {k : ℕ} (hk : 1 ≤ k)
    (hno : ∀ k' ∈ Ico 1 k, ¬G.ArmScanSucceeds i x y z k') :
    Disjoint (G.scanState (G.armSeeds i y) {i} z k).1
      (G.cluster (Function.update z i false) {x}) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [scanState_armSeeds_one_fst, disjoint_comm]
    exact disjoint_cluster_singleton.2 hxy
  | succ n hn ih =>
    have hdisj := ih fun k' hk' => hno k' (Ico_subset_Ico_right n.le_succ hk')
    by_cases hlive : SeedLive (G.armSeeds i y n) (G.scanState (G.armSeeds i y) {i} z n)
    · rw [scanState_armSeeds_succ_fst hlive, disjoint_union_left]
      refine ⟨hdisj, disjoint_comm.1 (G.disjoint_cluster_iff.2 (disjoint_singleton_left.2 ?_))⟩
      exact fun hx => hno n (mem_Ico.2 ⟨hn, n.lt_succ_self⟩) (armScanSucceeds_iff.2 ⟨hlive, hx⟩)
    · rwa [scanState_succ, scanStep_of_not_seedLive hlive]

/-- **A success is a member of `i` joined to `x`** with `i` closed. -/
theorem exists_mem_members_of_armScanSucceeds {i : E} {x y : V} {z : E → Bool} {k : ℕ}
    (hk : 1 ≤ k) (h : G.ArmScanSucceeds i x y z k) :
    ∃ v ∈ G.members i, (G.armSeeds i y k).1 = {v} ∧ G.conn (Function.update z i false) x v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨hlive, hx⟩ := armScanSucceeds_iff.1 h
  rw [armSeeds_succ] at hlive hx ⊢
  refine ⟨_, ?_, rfl, mem_cluster_singleton_comm.1 hx⟩
  by_cases hm : m < (G.members i).toList.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact mem_toList.1 (List.getElem_mem hm)
  · -- past the last member the seed is `y`, which was deleted by the trial `0`
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hm), Option.getD_none] at hlive
    refine absurd (G.scanState_fst_mono (G.armSeeds i y) {i} z hk ?_)
      (disjoint_singleton_left.1 hlive.1)
    beta_reduce
    rw [scanState_armSeeds_one_fst]
    exact G.subset_cluster _ _ (mem_singleton_self y)

/-- **Pivotality forces a success** among the trials of the members of `i`. -/
theorem exists_armScanSucceeds {i : E} {x y : V} {z : E → Bool}
    (h1 : G.conn (Function.update z i true) x y) (h0 : ¬G.conn (Function.update z i false) x y) :
    ∃ k ∈ Ico 1 (#(G.members i) + 1), G.ArmScanSucceeds i x y z k := by
  obtain ⟨a, ha, hxa⟩ : ∃ a ∈ G.members i, G.conn (Function.update z i false) x a := by
    have h := G.conn_update_false_or (e := i) h1
    rw [Function.update_idem] at h
    obtain ⟨a, ha, -, -, hxa, -⟩ := h.resolve_left h0
    exact ⟨a, ha, hxa⟩
  obtain ⟨p, hp, hpa⟩ := List.getElem_of_mem (mem_toList.2 ha)
  have hseed : (G.armSeeds i y (p + 1)).1 = {a} := by
    rw [armSeeds_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, hpa,
      Option.getD_some]
  rw [length_toList] at hp
  by_contra hno
  push Not at hno
  have hdisj := disjoint_scanState_cluster h0 (Nat.succ_pos p) fun k' hk' =>
    hno k' (Ico_subset_Ico_right (by omega) hk')
  refine hno (p + 1) (mem_Ico.2 ⟨Nat.succ_pos p, Nat.succ_lt_succ hp⟩)
    (armScanSucceeds_iff.2 ⟨seedLive_iff.2 ⟨?_, fun e he => by simp [armSeeds] at he⟩, ?_⟩)
  · rw [hseed, disjoint_singleton_left]
    exact fun h => disjoint_left.1 hdisj h (mem_cluster_singleton.2 hxa)
  · rw [hseed]
    exact mem_cluster_singleton_comm.2 hxa

/-- **A failing arm makes the successful seed fail**: the residual cluster of the seed at the
lower configuration `ω` has mass below `s` and misses `x`, for a threshold `s ≤ m`. -/
theorem seedFails_of_armFails {i : E} {x y : V} {z ω : E → Bool} {m : ℕ} {s : ℝ}
    (hs : s ≤ m) {k : ℕ} (hk : 1 ≤ k) (h : G.ArmScanSucceeds i x y z k)
    (hf : G.ArmFails (terminalMass x y m) 1 s i x ω z) :
    G.SeedFails (terminalMass x y m) 1 {x} (G.armSeeds i y k).1 none s
      ((G.scanState (G.armSeeds i y) {i} z k).2.piecewise ⊥ ω) := by
  obtain ⟨v, hvm, hv, hxv⟩ := exists_mem_members_of_armScanSucceeds hk h
  have hw : ∀ u, 0 ≤ terminalMass x y (m : ℝ) u := terminalMass_nonneg (Nat.cast_nonneg m)
  have hν : ∀ e, (0 : ℝ) ≤ (1 : E → ℝ) e := fun _ => zero_le_one
  have hle := piecewise_bot_anti (G.subset_scanState_snd (G.armSeeds i y) {i} z k) ω
  rw [piecewise_singleton_bot] at hle
  have hlt := (G.clusterMass_mono hw hν hle {v}).trans_lt (hf v hvm hxv)
  rw [SeedFails, exploreRoots_none, hv]
  refine ⟨hlt, disjoint_singleton_left.2 fun hx => hlt.not_ge (hs.trans ?_)⟩
  simpa [terminalMass] using G.le_clusterMass_of_mem hw hν hx

/-- With `i` pivotal, the exposure of the cluster of `y` misses `x` and meets `i`. -/
theorem armScan_exposure {i : E} {x y : V} {z : E → Bool}
    (h1 : G.conn (Function.update z i true) x y) (h0 : ¬G.conn (Function.update z i false) x y) :
    x ∉ (G.scanState (G.armSeeds i y) {i} z 1).1 ∧
      ¬Disjoint (G.members i) (G.scanState (G.armSeeds i y) {i} z 1).1 := by
  rw [scanState_armSeeds_one_fst]
  refine ⟨fun hx => h0 ((G.conn _).symm' (mem_cluster_singleton.1 hx)), ?_⟩
  have h1' := G.conn_update_false_or (e := i) h1
  rw [Function.update_idem] at h1'
  rcases h1' with h | ⟨a, -, b, hb, -, hby⟩
  · exact absurd h h0
  · exact Finset.not_disjoint_iff.2 ⟨b, hb, mem_cluster_singleton.2 ((G.conn _).symm' hby)⟩

/-- Conversely, after an exposure that misses `x` and meets `i`, a later success makes `i`
pivotal. -/
theorem conn_of_armScan_exposure {i : E} {x y : V} {z : E → Bool}
    (hx : x ∉ (G.scanState (G.armSeeds i y) {i} z 1).1)
    (hi : ¬Disjoint (G.members i) (G.scanState (G.armSeeds i y) {i} z 1).1) {k : ℕ}
    (hk : 1 ≤ k) (h : G.ArmScanSucceeds i x y z k) :
    G.conn (Function.update z i true) x y ∧ ¬G.conn (Function.update z i false) x y := by
  rw [scanState_armSeeds_one_fst] at hx hi
  have hle : Function.update z i false ≤ Function.update z i true := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj]
  obtain ⟨v, hvm, -, hxv⟩ := exists_mem_members_of_armScanSucceeds (G := G) hk h
  obtain ⟨b, hbm, hb⟩ := Finset.not_disjoint_iff.1 hi
  have hxv' := G.conn_mono hle hxv
  have hbv : G.conn (Function.update z i true) v b :=
    conn_of_mem_members (G := G) (Function.update_self ..) hvm hbm
  have hby : G.conn (Function.update z i true) b y :=
    G.conn_mono hle ((G.conn _).symm' (mem_cluster_singleton.1 hb))
  refine ⟨(G.conn _).trans' hxv' ((G.conn _).trans' hbv hby),
    fun h => hx (mem_cluster_singleton.2 ((G.conn _).symm' h))⟩

/-! ### The arm scan on the coupling of the levels -/

/-- A trial of the arm scan passes the root test at `x` exactly when it succeeds. -/
theorem mem_scanSuccess_armSeeds_iff {w : V → ℝ} {ν : E → ℝ} {i : E} {x y : V} {b k : ℕ}
    {ξ : E × Fin L → Bool} :
    ξ ∈ G.scanSuccess w ν ⊤ {x} (G.armSeeds i y) {i} b k ↔
      G.ArmScanSucceeds i x y (levelConfig b ξ) k := by
  have hnone : ∀ k, (G.armSeeds i y k).2 = none := fun k => rfl
  simp only [scanSuccess, Set.mem_ofPred_eq, hnone, seedSucceeds_top, exploreRoots_none,
    armScanSucceeds_def, Finset.disjoint_singleton_left, not_not]

/-- The exposure is known after the trial `0`. -/
theorem isScanHistory_armExposure (i : E) (x y : V) (b : ℕ) :
    G.IsScanHistory (L := L) (G.armSeeds i y) {i} b 1 ((G.armExposure i x y b).indicator 1) := by
  unfold IsScanHistory
  classical
  intro ξ ξ'
  simp only [Set.indicator_apply, Pi.one_apply, mem_armExposure,
    G.scanState_piecewise_scanRevealed (σs := G.armSeeds i y) (D₀ := {i}) (b := b)
      (j := 1) (k := 1) le_rfl]

/-- The indicator of a set of `1` is `1` on the set. -/
private theorem indicator_one_eq_one_of_mem {α : Type*} {s : Set α} {a : α} (h : a ∈ s) :
    s.indicator (1 : α → ℝ) a = 1 :=
  Set.indicator_of_mem h 1

/-- The indicator of a set of `1` is nonnegative. -/
private theorem indicator_one_nonneg {α : Type*} (s : Set α) (a : α) :
    0 ≤ s.indicator (1 : α → ℝ) a :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) a

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- A connection event with the hyperedge `i` pivotal has coordinate derivative `1`. -/
private theorem coordDeriv_conn_eq_one {i : E} {x y : V} {z : E → Bool}
    (h1 : G.conn (Function.update z i true) x y) (h0 : ¬G.conn (Function.update z i false) x y) :
    coordDeriv ({ω | G.conn ω x y}.indicator 1) i z = 1 := by
  simp [coordDeriv_apply, h1, h0]

/-- **The failing arms are counted at the first success**: summed over scales `j ∈ J` with lower
level indices `a j` and thresholds `r j ≤ m`, the arm failures of a pivotal `i` are at most the
failures of the first successful trial after the exposure. -/
theorem coordDeriv_mul_sum_armFails_le {i : E} {x y : V} {m b : ℕ} {α : Type*} (J : Finset α)
    (a r : α → ℕ) (hr : ∀ j ∈ J, (r j : ℝ) ≤ m) (ξ : E × Fin L → Bool) :
    coordDeriv ({ω | G.conn ω x y}.indicator 1) i (levelConfig b ξ) *
        ∑ j ∈ J, {ξ | G.ArmFails (terminalMass x y m) 1 (r j) i x (levelConfig (a j) ξ)
          (levelConfig b ξ)}.indicator 1 ξ ≤
      (G.armExposure i x y b).indicator 1 ξ *
        ∑ k ∈ Ico 1 (#(G.members i) + 1),
          (G.scanSuccess (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b k).indicator 1 ξ *
            (G.scanSuccessBefore (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b 1
              k)ᶜ.indicator 1 ξ *
            ∑ j ∈ J, (G.scanFail (terminalMass x y m) 1 {x} (G.armSeeds i y) {i} b k (a j)
              (r j)).indicator 1 ξ := by
  classical
  by_cases hpiv : G.conn (Function.update (levelConfig b ξ) i true) x y ∧
      ¬G.conn (Function.update (levelConfig b ξ) i false) x y
  · obtain ⟨h1, h0⟩ := hpiv
    have hcd := coordDeriv_conn_eq_one h1 h0
    have hexp : ξ ∈ G.armExposure i x y b := G.mem_armExposure.2 (armScan_exposure h1 h0)
    have hlt : ∃ k, 1 ≤ k ∧ k < #(G.members i) + 1 ∧
        G.ArmScanSucceeds i x y (levelConfig b ξ) k := by
      obtain ⟨k₀, hk₀, hs₀⟩ := exists_armScanSucceeds h1 h0
      exact ⟨k₀, (Finset.mem_Ico.1 hk₀).1, (Finset.mem_Ico.1 hk₀).2, hs₀⟩
    obtain ⟨k₁, ⟨hk₁, hk₁lt, hk₁s⟩, hmin⟩ : ∃ k₁, (1 ≤ k₁ ∧ k₁ < #(G.members i) + 1 ∧
        G.ArmScanSucceeds i x y (levelConfig b ξ) k₁) ∧ ∀ j < k₁,
        ¬(1 ≤ j ∧ j < #(G.members i) + 1 ∧ G.ArmScanSucceeds i x y (levelConfig b ξ) j) :=
      ⟨Nat.find hlt, Nat.find_spec hlt, fun j hj => Nat.find_min hlt hj⟩
    have hk₁mem : k₁ ∈ Ico 1 (#(G.members i) + 1) := Finset.mem_Ico.2 ⟨hk₁, hk₁lt⟩
    have hsucc : (G.scanSuccess (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b
        k₁).indicator (1 : (E × Fin L → Bool) → ℝ) ξ = 1 :=
      indicator_one_eq_one_of_mem (mem_scanSuccess_armSeeds_iff.2 hk₁s)
    have hbefore : (G.scanSuccessBefore (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b 1
        k₁)ᶜ.indicator (1 : (E × Fin L → Bool) → ℝ) ξ = 1 := by
      refine indicator_one_eq_one_of_mem ?_
      rw [Set.mem_compl_iff]
      rintro ⟨j, hj, hjs⟩
      obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.1 hj
      exact hmin j hjk ⟨hj1, by omega, mem_scanSuccess_armSeeds_iff.1 hjs⟩
    have hfail : ∀ j ∈ J, {ξ | G.ArmFails (terminalMass x y m) 1 (r j) i x (levelConfig (a j) ξ)
        (levelConfig b ξ)}.indicator (1 : (E × Fin L → Bool) → ℝ) ξ ≤
        (G.scanFail (terminalMass x y m) 1 {x} (G.armSeeds i y) {i} b k₁ (a j) (r j)).indicator
          (1 : (E × Fin L → Bool) → ℝ) ξ := by
      intro j hj
      by_cases hf : G.ArmFails (terminalMass x y m) 1 (r j) i x (levelConfig (a j) ξ)
          (levelConfig b ξ)
      · have hmem : ξ ∈ G.scanFail (terminalMass x y m) 1 {x} (G.armSeeds i y) {i} b k₁ (a j)
            (r j) := seedFails_of_armFails (hr j hj) hk₁ hk₁s hf
        simp [hf, hmem]
      · exact le_trans (le_of_eq (Set.indicator_of_notMem hf _)) (indicator_one_nonneg _ ξ)
    rw [hcd, indicator_one_eq_one_of_mem hexp, one_mul, one_mul]
    refine (Finset.sum_le_sum hfail).trans ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k =>
      (G.scanSuccess (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b k).indicator 1 ξ *
        (G.scanSuccessBefore (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} b 1 k)ᶜ.indicator
          1 ξ * ∑ j ∈ J, (G.scanFail (terminalMass x y m) 1 {x} (G.armSeeds i y) {i} b k (a j)
            (r j)).indicator 1 ξ)
      (fun k _ => mul_nonneg (mul_nonneg (indicator_one_nonneg _ ξ) (indicator_one_nonneg _ ξ))
        (Finset.sum_nonneg fun j _ => indicator_one_nonneg _ ξ)) hk₁mem)
    simp only [hsucc, hbefore, one_mul]
  · rw [coordDeriv_indicator_eq_zero_iff.2 fun h =>
      hpiv ((isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn x y) i _).1 h), zero_mul]
    exact mul_nonneg (indicator_one_nonneg _ ξ) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (indicator_one_nonneg _ ξ) (indicator_one_nonneg _ ξ))
        (Finset.sum_nonneg fun j _ => indicator_one_nonneg _ ξ))

/-- **A success after the exposure makes `i` pivotal.** -/
theorem armExposure_mul_scanSuccessBefore_le {w : V → ℝ} {ν : E → ℝ} {i : E} {x y : V}
    {b n : ℕ} (ξ : E × Fin L → Bool) :
    (G.armExposure i x y b).indicator 1 ξ *
        (G.scanSuccessBefore w ν ⊤ {x} (G.armSeeds i y) {i} b 1 n).indicator 1 ξ ≤
      coordDeriv ({ω | G.conn ω x y}.indicator 1) i (levelConfig b ξ) := by
  by_cases hA : ξ ∈ G.armExposure i x y b
  · by_cases hB : ξ ∈ G.scanSuccessBefore w ν ⊤ {x} (G.armSeeds i y) {i} b 1 n
    · obtain ⟨k, hk, hks⟩ := id hB
      obtain ⟨hk1, -⟩ := Finset.mem_Ico.1 hk
      obtain ⟨hx, hi⟩ := G.mem_armExposure.1 hA
      obtain ⟨h1, h0⟩ :=
        conn_of_armScan_exposure hx hi hk1 (mem_scanSuccess_armSeeds_iff.1 hks)
      rw [Set.indicator_of_mem hA, Set.indicator_of_mem hB, coordDeriv_conn_eq_one h1 h0]
      simp
    · rw [Set.indicator_of_notMem hB, mul_zero]
      exact coordDeriv_nonneg (G.isUpperSet_setOf_conn x y).monotone_indicator_one i _
  · rw [Set.indicator_of_notMem hA, zero_mul]
    exact coordDeriv_nonneg (G.isUpperSet_setOf_conn x y).monotone_indicator_one i _

/-! ### Survival of one arm -/

variable (G) (x y : V) (m : ℕ) {u : ℕ → ℝ}

/-- The levels of the scales `a ≤ j < a + n`, each window a single level `u j`, increase. -/
private theorem monotone_scaleLevels {a n : ℕ} (hn : 0 < n)
    (hu : ∀ j ∈ Ico a (a + n), 1 / 4 ≤ u j ∧ u j ≤ 1 / 2)
    (hmono : ∀ j ∈ Ico a (a + n), j + 1 ∈ Ico a (a + n) → u j ≤ u (j + 1)) :
    Monotone (windowLevels (fun k => u (a + k)) (fun k => u (a + k)) n (1 / 2)) := by
  have hmem : ∀ k, k < n → a + k ∈ Ico a (a + n) := fun k hk =>
    mem_Ico.2 ⟨Nat.le_add_right _ _, by omega⟩
  refine monotone_windowLevels ?_ (fun k _ => le_rfl) (fun k hk => ?_)
    (fun k hk => (hu _ (hmem k hk)).2) (by norm_num)
  · show 0 ≤ u (a + 0)
    linarith [(hu _ (hmem 0 hn)).1]
  · exact hmono _ (hmem k (by omega)) (hmem (k + 1) hk)

/-- The arm expectation of one scale on the coupling of levels: `u` is the level of the index `a`
and `1 / 2` the level of the index `top`. -/
private theorem bernExp_armFails_eq_levelBias (i : E) (s : ℝ) {ℓ : ℕ → ℝ} {u : ℝ} {a top L : ℕ}
    (h0 : ℓ 0 = 0) (hne : ∀ j, ℓ j ≠ 1) (ha : a ≤ top) (htop : top ≤ L) (hu : ℓ a = u)
    (hc : ℓ top = 1 / 2) :
    bernExp (fun _ => u) (fun ω => bernExp (fun _ => (1 / 2 - u) / (1 - u)) fun ω' =>
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') *
          {ω' | G.ArmFails (terminalMass x y m) 1 s i x ω (ω ⊔ ω')}.indicator 1 ω') =
      bernExp (levelBias ℓ L) (fun ξ =>
        coordDeriv ({ω | G.conn ω x y}.indicator 1) i (levelConfig top ξ) *
          {ξ | G.ArmFails (terminalMass x y m) 1 s i x (levelConfig a ξ)
            (levelConfig top ξ)}.indicator 1 ξ) := by
  have h := bernExp_levelConfig_two (L := L) (ℓ := ℓ) h0 hne ha htop
    (fun p z => coordDeriv ({ω | G.conn ω x y}.indicator 1) i z *
      {z' | G.ArmFails (terminalMass x y m) 1 s i x p z'}.indicator 1 z)
  rw [hu, hc] at h
  exact h.symm

/-- The survival of the arm of `x` through `i` at the top level `1 / 2`: the expectation over the
levels of the scan is at most the influence of `i`. -/
private theorem exposure_levelBias_le (i : E) {ℓ : ℕ → ℝ} {L top n : ℕ} (h0 : ℓ 0 = 0)
    (hmono : Monotone ℓ) (hlt : ∀ k, ℓ k < 1) (htop : top ≤ L) (hc : ℓ top = 1 / 2) :
    bernExp (levelBias ℓ L) (fun ξ => (G.armExposure i x y top).indicator 1 ξ *
        (G.scanSuccessBefore (terminalMass x y m) 1 ⊤ {x} (G.armSeeds i y) {i} top 1 n).indicator
          1 ξ) ≤
      influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i := by
  calc _ ≤ bernExp (levelBias ℓ L) (fun ξ =>
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (levelConfig top ξ)) :=
        bernExp_mono (isBias_levelBias (ι := E) (L := L) hmono hlt) fun ξ =>
          armExposure_mul_scanSuccessBefore_le (G := G) ξ
    _ = bernExp (fun _ => ℓ top) (coordDeriv ({ω | G.conn ω x y}.indicator 1) i) :=
        bernExp_levelConfig h0 (fun k => (hlt k).ne) htop _
    _ = influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i := by
        rw [hc]
        rfl

variable {x y m}

/-- **Survival of one arm** on the scales `16 ^ j`, `a ≤ j < a + n`, for any prefix factor `L` and
threshold `θ`. At increasing levels `u_j ∈ [1 / 4, 1 / 2]`, the probabilities that `i` is pivotal
for the connection of `x` and `y` at `1 / 2` while the arm of `x` through `i` fails at `16 ^ j` at
the level `u_j` sum to at most `c_θ Iᵢ` plus the exceptions, one set for each member of `i`. -/
theorem sum_bernExp_coordDeriv_mul_armFails_le {a n : ℕ} (L : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (hJm : ∀ j ∈ Ico a (a + n), (16 : ℝ) ^ j ≤ m)
    (hu : ∀ j ∈ Ico a (a + n), 1 / 4 ≤ u j ∧ u j ≤ 1 / 2)
    (hmono : ∀ j ∈ Ico a (a + n), j + 1 ∈ Ico a (a + n) → u j ≤ u (j + 1)) (i : E) :
    ∑ j ∈ Ico a (a + n),
        bernExp (fun _ => u j) (fun ω => bernExp (fun _ => (1 / 2 - u j) / (1 - u j)) fun ω' =>
          coordDeriv ({ω | G.conn ω x y}.indicator 1) i (ω ⊔ ω') *
            {ω' | G.ArmFails (terminalMass x y m) 1 (16 ^ j) i x ω (ω ⊔ ω')}.indicator 1 ω') ≤
      (√(2 * 2 ^ 2 * Real.log θ⁻¹ * ∑ k ∈ range (L * (Ico a (a + n)).sup (16 ^ ·)),
          probeWeight (Ico a (a + n)) (16 ^ ·) (fun j => 1 / 2 - u j) L k ^ 2) +
        2 ^ 2 * L * ∑ j ∈ Ico a (a + n), ((16 ^ j : ℕ) : ℝ) * (1 / 2 - u j) ^ 2) *
          influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i +
        (#(G.members i) + 1 : ℕ) * (n * θ + ∑ j ∈ Ico a (a + n),
          Real.exp ((16 ^ j : ℕ) : ℝ) * (1 - u j + u j / Real.exp 1) ^ (L * 16 ^ j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hI : 0 ≤ influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) i :=
      influence_nonneg (fun _ => ⟨by norm_num, by norm_num⟩)
        (G.isUpperSet_setOf_conn x y).monotone_indicator_one i
    simp only [add_zero, Ico_self, sum_empty, Nat.cast_zero, zero_mul, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hI
  -- the coupling of the levels `u j`, the index of `u j` being `2 (j - a) + 1`
  have hmonoℓ := monotone_scaleLevels hn hu hmono
  have hle := windowLevels_le hmonoℓ
  have h0 := windowLevels_zero (fun k => u (a + k)) (fun k => u (a + k)) n (1 / 2)
  have hc := windowLevels_of_le (fun k => u (a + k)) (fun k => u (a + k)) (le_refl (2 * n + 1))
    (1 / 2)
  have hla : ∀ j ∈ Ico a (a + n), windowLevels (fun k => u (a + k)) (fun k => u (a + k)) n (1 / 2)
      (2 * (j - a) + 1) = u j := fun j hj => by
    have hj := mem_Ico.1 hj
    rw [windowLevels_bot _ _ (by omega) _, Nat.add_sub_cancel' hj.1]
  generalize windowLevels (fun k => u (a + k)) (fun k => u (a + k)) n (1 / 2) = ℓ at *
  have hlt : ∀ k, ℓ k < 1 := fun k => (hle k).trans_lt (by norm_num)
  have hap : ∀ j ∈ Ico a (a + n), 2 * (j - a) + 1 ≤ 2 * n + 1 := fun j hj => by
    have := mem_Ico.1 hj
    omega
  have hscan := G.sum_scan_first_le (w := terminalMass x y m) (ν := 1)
    (terminalMass_nonneg (Nat.cast_nonneg m)) (G.armSeeds i y) {i} (fun _ _ => le_rfl) ⊤ {x}
    (#(G.members i) + 1) h0 hmonoℓ hlt (le_refl (2 * n + 1)) (by rw [hc]; norm_num) (K := 2)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num) (Ico a (a + n)) (fun j => 2 * (j - a) + 1)
    (fun j => 16 ^ j) hap (fun j hj => by rw [hc, hla j hj]; linarith [(hu j hj).1])
    (fun _ _ => le_top) L hθ (G.armExposure i x y (2 * n + 1))
    (isScanHistory_armExposure (G := G) i x y (2 * n + 1))
  -- the levels in the constants are `1 / 2` and `u j`
  have eP : ∀ k, probeWeight (Ico a (a + n)) (16 ^ ·)
      (fun j => ℓ (2 * n + 1) - ℓ (2 * (j - a) + 1)) L k =
        probeWeight (Ico a (a + n)) (16 ^ ·) (fun j => 1 / 2 - u j) L k := fun k =>
    sum_congr rfl fun j hj => by simp only [hc, hla j (mem_filter.1 hj).1]
  have eC : ∑ j ∈ Ico a (a + n), ((16 ^ j : ℕ) : ℝ) * (ℓ (2 * n + 1) - ℓ (2 * (j - a) + 1)) ^ 2 =
      ∑ j ∈ Ico a (a + n), ((16 ^ j : ℕ) : ℝ) * (1 / 2 - u j) ^ 2 :=
    sum_congr rfl fun j hj => by rw [hc, hla j hj]
  have eE : ∑ j ∈ Ico a (a + n), Real.exp ((16 ^ j : ℕ) : ℝ) *
      (1 - ℓ (2 * (j - a) + 1) + ℓ (2 * (j - a) + 1) / Real.exp 1) ^ (L * 16 ^ j) =
        ∑ j ∈ Ico a (a + n), Real.exp ((16 ^ j : ℕ) : ℝ) *
          (1 - u j + u j / Real.exp 1) ^ (L * 16 ^ j) :=
    sum_congr rfl fun j hj => by rw [hla j hj]
  simp only [eP, eC, eE, Nat.card_Ico, Nat.add_sub_cancel_left] at hscan
  -- the coordinate `i` is counted at the first success of the scan
  rw [sum_congr rfl fun j hj => G.bernExp_armFails_eq_levelBias x y m i (16 ^ j) h0
    (fun k => (hlt k).ne) (hap j hj) le_rfl (hla j hj) hc, ← bernExp_finset_sum]
  refine (bernExp_mono (isBias_levelBias (ι := E) hmonoℓ hlt) fun ξ => ?_).trans
    (hscan.trans (add_le_add (mul_le_mul_of_nonneg_left
      (G.exposure_levelBias_le x y m i h0 hmonoℓ hlt le_rfl hc) (by positivity)) le_rfl))
  have h := coordDeriv_mul_sum_armFails_le (G := G) (i := i) (x := x) (y := y) (b := 2 * n + 1)
    (Ico a (a + n)) (fun j => 2 * (j - a) + 1) (fun j => 16 ^ j)
    (fun j hj => by exact_mod_cast hJm j hj) ξ
  simpa only [mul_sum, Nat.cast_pow, Nat.cast_ofNat] using h

end Network

end Percolation
