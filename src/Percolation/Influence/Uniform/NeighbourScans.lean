/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Uniform.ScanBound

/-!
# Scans of the neighbours of a hyperedge

Outline: `GUIDE.md` §11.5. Source: the logarithmic gain for influences, §3, eqs. (4) and (6).

Scan the neighbours of a hyperedge `i` at a base level, with `i` closed, and compare with lower
levels. A scan bound (`Percolation.Influence.Uniform.ScanBound`) limits the heavy clusters that a
lower level loses along every scan. Two families of scans turn it into a bound on the contacts of
`i` that the markers of the lower levels miss.

* **The forward scan** (`Network.ScanBound.bernExp_sum_lostAfterFirst_le`, eq. (6)) runs through the
  neighbours of `i` in order. Its successes are the heavy first open neighbours of `i`, its live
  open seeds the first open ones; selecting the trials after the first success gives the losses
  after the first.
* **The reversed scans** (`Network.ScanBound.bernExp_sum_lostOther_le`), one for each neighbour
  `z₀`, start with `z₀`, go on when `z₀` is a heavy first open neighbour, and select the trials
  before the next success, up to `M` live open seeds. The scan started at `z₀` sees whether the
  first heavy first open neighbour other than `z₀` is lost (`Network.lostOther`). When there are
  exactly two of them, the scan started at the second one sees the first loss
  (`Network.ScanBound.bernExp_sum_lostFirst_le`).
* **Missed contacts** (`Network.ScanBound.bernExp_sum_contacts_le`): together with the pointwise
  inequality `Network.contacts_sub_one_mul_le`, the excess contacts of `i` missed by the markers of
  the lower levels are bounded by the isolated heavy members and the first open neighbours of `i`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)
  {w : V → ℝ} {ν : E → ℝ}

/-! ### The scan of the neighbours -/

section Neighbours

variable {i : E}

/-- The seeds of the **scan of the neighbours** of `i`: the hyperedges meeting `i`, in order. -/
noncomputable def nbrSeeds (i : E) (k : ℕ) : Finset V × Option E :=
  (∅, (G.nbrList i)[k]?)

/-- The seeds of the **reversed scan** from `z`: first `z`, then the neighbours of `i`. -/
noncomputable def revSeeds (i z : E) : ℕ → Finset V × Option E
  | 0 => (∅, some z)
  | k + 1 => G.nbrSeeds i k

omit [Fintype V] in
/-- The scan of the neighbours runs through hyperedges. -/
theorem nbrSeeds_fst (i : E) (k : ℕ) : (G.nbrSeeds i k).1 = ∅ :=
  rfl

omit [Fintype V] in
/-- The reversed scans run through hyperedges. -/
theorem revSeeds_fst (i z : E) (k : ℕ) : (G.revSeeds i z k).1 = ∅ := by
  cases k <;> rfl

omit [Fintype V] in
/-- The seeds of the scan of the neighbours. -/
theorem nbrSeeds_snd_eq_some_iff {k : ℕ} {z : E} :
    (G.nbrSeeds i k).2 = some z ↔ z ∈ G.nbrs i ∧ G.nbrRank i z = k :=
  ⟨G.mem_nbrs_of_getElem?, fun ⟨hz, hk⟩ => hk ▸ G.nbrList_getElem?_nbrRank hz⟩

omit [Fintype V] in
/-- Every trial of the scan of the neighbours has a seed. -/
theorem exists_nbrSeeds_snd_eq_some {k : ℕ} (hk : k < (G.nbrList i).length) :
    ∃ z, (G.nbrSeeds i k).2 = some z :=
  ⟨_, List.getElem?_eq_getElem hk⟩

omit [Fintype V] in
/-- A sum over the trials of the scan of the neighbours is a sum over the neighbours. -/
theorem sum_range_nbrList {f : ℕ → ℝ} {g : E → ℝ} (h : ∀ z ∈ G.nbrs i, f (G.nbrRank i z) = g z) :
    ∑ k ∈ range (G.nbrList i).length, f k = ∑ z ∈ G.nbrs i, g z := by
  refine (sum_nbij (G.nbrRank i) (fun z hz => ?_) (G.injOn_nbrRank i) (fun k hk => ?_)
    fun z hz => (h z hz).symm).symm
  · exact mem_range.2 (List.getElem?_eq_some_iff.1 (G.nbrList_getElem?_nbrRank hz)).1
  · obtain ⟨z, hz⟩ := G.exists_nbrSeeds_snd_eq_some (mem_range.1 (mem_coe.1 hk))
    exact ⟨z, (G.nbrSeeds_snd_eq_some_iff.1 hz).1, (G.nbrSeeds_snd_eq_some_iff.1 hz).2⟩

variable {L : ℕ} {b : ℕ} {ξ : E × Fin L → Bool}

/-- **The live open seeds of the scan of the neighbours** are the first open neighbours. -/
theorem mem_scanOpen_nbrSeeds_iff {z : E} (hz : z ∈ G.nbrs i) :
    ξ ∈ G.scanOpen (G.nbrSeeds i) {i} b (G.nbrRank i z) ↔ z ∈ G.firstOpen i (levelConfig b ξ) := by
  have hk := G.nbrSeeds_snd_eq_some_iff.2 ⟨hz, rfl⟩
  have hzi := (G.mem_nbrs.1 hz).1
  simp only [scanOpen, Set.mem_ofPred_eq, hk, Option.some.injEq, exists_eq_left', mem_firstOpen, hz,
    true_and, IsFirstOpen]
  rw [G.seedLive_iff_forall_disjoint (G.nbrSeeds_fst i) _ hk hzi, and_comm]
  refine and_congr_right fun _ => ⟨fun h z' hz' hr ho => ?_, fun h k hkr => ⟨fun e => ?_, ?_⟩⟩
  · exact (h _ hr).2 z' (G.nbrSeeds_snd_eq_some_iff.2 ⟨hz', rfl⟩) (G.mem_nbrs.1 hz').1 ho
  · exact hkr.ne' (G.nbrSeeds_snd_eq_some_iff.1 e).2
  · rintro z' e - ho
    obtain ⟨hz', rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 e
    exact h z' hz' hkr ho

/-- **The successes of the scan of the neighbours** are the heavy first open neighbours. -/
theorem mem_scanSuccess_nbrSeeds_iff {s : ℝ} (hs : 0 < s) {z : E} (hz : z ∈ G.nbrs i) :
    ξ ∈ G.scanSuccess w ν s ∅ (G.nbrSeeds i) {i} b (G.nbrRank i z) ↔
      z ∈ G.heavyFirst w ν s i (levelConfig b ξ) := by
  rw [G.mem_scanSuccess_iff_exists (G.nbrSeeds_fst i) hs, G.mem_scanOpen_nbrSeeds_iff hz,
    G.nbrSeeds_snd_eq_some_iff.2 ⟨hz, rfl⟩, mem_heavyFirst, mem_firstOpen]
  simp

omit [Fintype V] in
open Classical in
/-- Counting neighbours along the scan of the neighbours. -/
private theorem sum_range_nbrList_ite {p : ℕ → Prop} {S : Finset E} (hS : S ⊆ G.nbrs i)
    (h : ∀ z ∈ G.nbrs i, p (G.nbrRank i z) ↔ z ∈ S) :
    ∑ k ∈ range (G.nbrList i).length, (if p k then (1 : ℝ) else 0) = #S := by
  rw [G.sum_range_nbrList (g := fun z => if z ∈ S then (1 : ℝ) else 0) fun z hz => by
    simp only [h z hz], sum_boole, filter_mem_eq_inter, inter_eq_right.2 hS]

/-- An earlier trial of the scan of the neighbours succeeded when a heavy first open neighbour of
smaller rank exists. -/
private theorem mem_scanSuccessBefore_nbrSeeds_iff {s : ℝ} (hs : 0 < s) {k : ℕ} :
    ξ ∈ G.scanSuccessBefore w ν s ∅ (G.nbrSeeds i) {i} b 0 k ↔
      ∃ z ∈ G.heavyFirst w ν s i (levelConfig b ξ), G.nbrRank i z < k := by
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨-, z, hz, -⟩ := (G.mem_scanSuccess_iff_exists (G.nbrSeeds_fst i) hs).1 h
    obtain ⟨hzn, rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 hz
    exact ⟨z, (G.mem_scanSuccess_nbrSeeds_iff hs hzn).1 h, (mem_Ico.1 hj).2⟩
  · rintro ⟨z, hz, hk⟩
    exact ⟨_, mem_Ico.2 ⟨Nat.zero_le _, hk⟩,
      (G.mem_scanSuccess_nbrSeeds_iff hs (G.heavyFirst_subset_nbrs s i _ hz)).2 hz⟩

end Neighbours

variable {G} {L : ℕ} {α : Type*} {s : ℝ} {i : E} {ℓ : ℕ → ℝ} {b : ℕ} {J : Finset α} {a : α → ℕ}
  {r : α → ℝ} {C₁ C₂ : ℝ}

/-- **The losses after the first** (eq. (6)): on average they are at most `C₁` times the heavy first
open neighbours of `i` but one, plus the error for each first open neighbour. -/
theorem ScanBound.bernExp_sum_lostAfterFirst_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂)
    (hs : 0 < s) (hβ : IsBias (levelBias (ι := E) ℓ L)) (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    (hb : b ≤ L) (hq : 0 < ℓ b) (ha : ∀ j ∈ J, a j ≤ b) (hC₂ : 0 ≤ C₂) :
    bernExp (levelBias ℓ L) (fun ξ => ∑ j ∈ J,
        (G.lostAfterFirst w ν s i (levelConfig b ξ) (levelConfig (a j) ξ) (r j) : ℝ)) ≤
      C₁ * bernExp (levelBias ℓ L) (fun ξ =>
          ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ)) +
        C₂ / ℓ b * bernExp (levelBias ℓ L) fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ) := by
  classical
  have key := h.sum_le h0 h1 hb hq.ne' (G.nbrSeeds_fst i)
    (fun k hk => G.exists_nbrSeeds_snd_eq_some hk)
    (χ := fun k => (G.scanSuccessBefore w ν s ∅ (G.nbrSeeds i) {i} b 0 k).indicator 1)
    (fun k ξ => Set.indicator_nonneg (fun _ _ => zero_le_one) ξ)
    fun k => G.isScanHistory_indicator_scanSuccessBefore w ν s ∅ (G.nbrSeeds i) {i} b 0 k
  simp only [← bernExp_finset_sum] at key
  refine (le_of_eq (bernExp_congr _ fun ξ => ?_)).trans (key.trans (add_le_add
    (le_of_eq (congrArg _ (bernExp_congr _ fun ξ => ?_)))
      (mul_le_mul_of_nonneg_left (bernExp_mono hβ fun ξ => ?_) (div_nonneg hC₂ hq.le))))
  · -- the losses, trial by trial
    rw [G.sum_range_nbrList (g := fun z => ∑ j ∈ J,
      if z ∈ G.heavyFirst w ν s i (levelConfig b ξ) ∧
        (∃ z' ∈ G.heavyFirst w ν s i (levelConfig b ξ), G.nbrRank i z' < G.nbrRank i z) ∧
          G.atomMass w ν (Function.update (levelConfig (a j) ξ) i false) (.inr z) < r j
      then (1 : ℝ) else 0), sum_comm]
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_boole, lostAfterFirst]
      refine congrArg _ (congrArg card (ext fun z => ?_))
      simp only [mem_filter]
      exact ⟨fun hz => ⟨G.heavyFirst_subset_nbrs s i _ hz.1, hz⟩, And.right⟩
    · intro z hz
      by_cases hzH : z ∈ G.heavyFirst w ν s i (levelConfig b ξ)
      · have hS := (G.mem_scanSuccess_nbrSeeds_iff (b := b) (ξ := ξ) hs hz).2 hzH
        rw [Set.indicator_of_mem hS, Pi.one_apply, one_mul, sum_mul]
        refine sum_congr rfl fun j hj => ?_
        simp only [Set.indicator_apply, Pi.one_apply, G.mem_scanSuccessBefore_nbrSeeds_iff hs,
          G.mem_scanFail_iff (G.nbrSeeds_fst i) (ha j hj)
            (G.nbrSeeds_snd_eq_some_iff.2 ⟨hz, rfl⟩) hS.1, hzH, true_and, ite_and, mul_ite, mul_one,
          mul_zero]
      · rw [Set.indicator_of_notMem (mt (G.mem_scanSuccess_nbrSeeds_iff hs hz).1 hzH)]
        simp [hzH]
  · -- the successes after the first
    rw [range_eq_Ico, G.sum_indicator_scanSuccess_after_first]
    refine congrArg (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) (Nat.cast_injective (R := ℝ) ?_)
    rw [← range_eq_Ico, ← sum_boole]
    exact G.sum_range_nbrList_ite (G.heavyFirst_subset_nbrs s i _)
      fun z hz => G.mem_scanSuccess_nbrSeeds_iff hs hz
  · -- the live open seeds
    rw [← G.sum_range_nbrList_ite (p := fun k => ξ ∈ G.scanOpen (G.nbrSeeds i) {i} b k)
      (fun z hz => (G.mem_firstOpen.1 hz).1) fun z hz => G.mem_scanOpen_nbrSeeds_iff hz]
    refine sum_le_sum fun k _ => mul_le_of_le_one_right
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ξ) (Set.indicator_le_self' ?_ ξ) |>.trans ?_
    · exact fun _ _ => zero_le_one
    · simp only [Set.indicator_apply, le_refl]

/-! ### The reversed scans -/

/-- Whether `z` is a heavy first open neighbour of `i` is decided by `z` and by the hyperedges that
meet its cluster, `i` closed. -/
private theorem mem_heavyFirst_congr {ω ω' : E → Bool} {z : E} (hz : ω z = ω' z)
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster (Function.update ω i false) (G.members z)) →
      ω e = ω' e) : z ∈ G.heavyFirst w ν s i ω ↔ z ∈ G.heavyFirst w ν s i ω' := by
  have hag : ∀ e, ¬Disjoint (G.members e) (G.cluster (Function.update ω i false) (G.members z)) →
      Function.update ω' i false e = Function.update ω i false e := fun e he => by
    by_cases hi : e = i <;> simp [hi, h e he]
  simp only [mem_heavyFirst, IsFirstOpen, cluster_eq_of_forall_not_disjoint hag,
    clusterMass_eq_of_forall_not_disjoint w ν hag, hz]
  refine and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall₃_congr fun z' _ _ => ?_
  by_cases hd : Disjoint (G.members z') (G.cluster (Function.update ω i false) (G.members z))
  · simp [hd]
  · rw [h z' hd]

/-- Whether a reversed scan started at a heavy first open neighbour is known after its first
trial. -/
private theorem isScanHistory_mem_heavyFirst (z₀ : E) :
    G.IsScanHistory (L := L) (G.revSeeds i z₀) {i} b 1
      ({ξ | z₀ ∈ G.heavyFirst w ν s i (levelConfig b ξ)}.indicator 1) := by
  refine G.isScanHistory_of_eqOn fun ξ ξ' h => ?_
  have hag : ∀ e ∈ (G.scanState (G.revSeeds i z₀) {i} (levelConfig b ξ) 1).2,
      levelConfig b ξ e = levelConfig b ξ' e := fun e he =>
    levelConfig_congr fun m _ => h (e, m) (mem_product.2 ⟨he, mem_univ _⟩)
  rw [G.scanState_of_fst_eq_empty (G.revSeeds_fst i z₀), piecewise_singleton] at hag
  simp only [range_one, singleton_biUnion, revSeeds, Option.toFinset_some, mem_union,
    mem_singleton, mem_filter, mem_univ, true_and, seedRoots_def] at hag
  have hz : levelConfig b ξ z₀ = levelConfig b ξ' z₀ := hag z₀ (.inl (.inr rfl))
  have hiff : z₀ ∈ G.heavyFirst w ν s i (levelConfig b ξ) ↔
      z₀ ∈ G.heavyFirst w ν s i (levelConfig b ξ') := by
    by_cases hi : z₀ = i
    · exact iff_of_false (fun hm => (G.mem_nbrs.1 (G.mem_heavyFirst.1 hm).1.1).1 hi)
        fun hm => (G.mem_nbrs.1 (G.mem_heavyFirst.1 hm).1.1).1 hi
    cases ho : levelConfig b ξ z₀
    · exact iff_of_false (fun hm => by simp [(G.mem_heavyFirst.1 hm).1.2.1] at ho)
        fun hm => by simp [hz, (G.mem_heavyFirst.1 hm).1.2.1] at ho
    · refine mem_heavyFirst_congr hz fun e he => hag e (.inr ?_)
      rwa [exploreRoots_some_of_true _ (by rw [Function.update_of_ne hi]; exact ho), empty_union]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff, Pi.one_apply]

/-- **The live open seeds of a reversed scan** that starts at a first open neighbour `z₀` of `i` are
first open neighbours, and each one appears once. -/
private theorem mem_firstOpen_of_scanOpen {z₀ : E} {ξ : E × Fin L → Bool}
    (hz₀ : z₀ ∈ G.firstOpen i (levelConfig b ξ)) {k : ℕ} {z : E}
    (hk : (G.revSeeds i z₀ k).2 = some z) (h : ξ ∈ G.scanOpen (G.revSeeds i z₀) {i} b k) :
    z ∈ G.firstOpen i (levelConfig b ξ) ∧ ∀ k' < k, (G.revSeeds i z₀ k').2 ≠ some z := by
  obtain ⟨hl, z', hz', ho⟩ := h
  obtain rfl : z = z' := Option.some_injective _ (hk.symm.trans hz')
  have hd := (G.seedLive_iff_forall_disjoint (G.revSeeds_fst i z₀) _ hk
    (G.ne_of_seedLive (G.revSeeds_fst i z₀) hk hl)).1 hl
  refine ⟨?_, fun k' hk' => (hd k' hk').1⟩
  rcases k with _ | k
  · rwa [← Option.some_injective _ hk]
  · obtain ⟨hzn, rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 hk
    refine G.mem_firstOpen.2 ⟨hzn, ho, fun z' hz' hr => (hd _ (Nat.succ_lt_succ hr)).2 z' ?_
      (G.mem_nbrs.1 hz').1⟩
    exact G.nbrSeeds_snd_eq_some_iff.2 ⟨hz', rfl⟩

/-- **The successes of a reversed scan** started at a heavy first open neighbour `z₀` of `i`: the
trial after the one of a neighbour succeeds when this is another heavy first open neighbour. -/
private theorem mem_scanSuccess_revSeeds_iff (hs : 0 < s) {z₀ z : E} {ξ : E × Fin L → Bool}
    (hz₀ : z₀ ∈ G.heavyFirst w ν s i (levelConfig b ξ)) (hz : z ∈ G.nbrs i) :
    ξ ∈ G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b (G.nbrRank i z + 1) ↔
      z ∈ G.heavyFirst w ν s i (levelConfig b ξ) ∧ z ≠ z₀ := by
  have hk : (G.revSeeds i z₀ (G.nbrRank i z + 1)).2 = some z :=
    G.nbrSeeds_snd_eq_some_iff.2 ⟨hz, rfl⟩
  have hF := G.heavyFirst_subset_firstOpen s i _ hz₀
  rw [G.mem_scanSuccess_iff_exists (G.revSeeds_fst i z₀) hs]
  constructor
  · rintro ⟨ho, z', hz', hm⟩
    obtain rfl : z = z' := Option.some_injective _ (hk.symm.trans hz')
    obtain ⟨h1, h2⟩ := mem_firstOpen_of_scanOpen hF hk ho
    exact ⟨G.mem_heavyFirst.2 ⟨G.mem_firstOpen.1 h1, hm⟩,
      fun h => h2 0 (Nat.succ_pos _) (congrArg some h.symm)⟩
  · rintro ⟨hH, hne⟩
    obtain ⟨⟨-, ho, hfo⟩, hm⟩ := G.mem_heavyFirst.1 hH
    have hzi := (G.mem_nbrs.1 hz).1
    refine ⟨⟨(G.seedLive_iff_forall_disjoint (G.revSeeds_fst i z₀) _ hk hzi).2
      fun k' hk' => ⟨fun e => ?_, fun z' hz' hi' ho' => ?_⟩, z, hk, ho⟩, z, hk, hm⟩
    · rcases k' with _ | k'
      · exact hne (Option.some_injective _ e).symm
      · exact (Nat.lt_of_succ_lt_succ hk').ne' (G.nbrSeeds_snd_eq_some_iff.1 e).2
    · rcases k' with _ | k'
      · -- the clusters of two first open neighbours are disjoint
        obtain rfl : z₀ = z' := Option.some_injective _ hz'
        obtain ⟨hn₀, hf₀⟩ := G.mem_firstOpen.1 hF
        refine not_not.1 fun hd => hne (G.eq_of_isFirstOpen hz hn₀ ⟨ho, hfo⟩ hf₀
          (G.cluster_members_eq_of_not_disjoint_cluster ?_ ?_ hd).symm)
        · rwa [Function.update_of_ne hi']
        · rwa [Function.update_of_ne hzi]
      · obtain ⟨hn', rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 hz'
        exact hfo z' hn' (Nat.lt_of_succ_lt_succ hk') ho'

open Classical in
/-- The selection of the reversed scan from `z₀`: after the first trial, while `z₀` is a heavy first
open neighbour of `i`, no other one was found and fewer than `M` live seeds were open. -/
private noncomputable def revSelect (G : Network V E) (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E)
    (b M : ℕ) (z₀ : E) (k : ℕ) (ξ : E × Fin L → Bool) : ℝ :=
  if k ≠ 0 ∧ z₀ ∈ G.heavyFirst w ν s i (levelConfig b ξ) ∧
    ξ ∉ G.scanSuccessBefore w ν s ∅ (G.revSeeds i z₀) {i} b 1 k ∧
      Nat.count (fun j => ξ ∈ G.scanOpen (G.revSeeds i z₀) {i} b j) k < M then 1 else 0

/-- The selection is known when the trial starts. -/
private theorem isScanHistory_revSelect (M : ℕ) (z₀ : E) (k : ℕ) :
    G.IsScanHistory (L := L) (G.revSeeds i z₀) {i} b k (revSelect G w ν s i b M z₀ k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun ξ ξ' => by simp [revSelect]
  · have e := (((isScanHistory_mem_heavyFirst (G := G) (w := w) (ν := ν) (s := s) (i := i)
      (b := b) (L := L) z₀).mono hk).mul (G.isScanHistory_indicator_compl_scanSuccessBefore w ν
        s ∅ (G.revSeeds i z₀) {i} b 1 k)).mul
          (G.isScanHistory_count_scanOpen (G.revSeeds i z₀) {i} b k M)
    convert e using 1
    funext ξ
    simp only [revSelect, Pi.mul_apply, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Pi.one_apply, hk.ne', ne_eq, not_false_eq_true, true_and, ite_and, mul_ite, mul_one,
      mul_zero]
    split_ifs <;> rfl

/-- The reversed scans select at most `2 (#heavyFirst - 1)₊` successes. -/
private theorem sum_scanSuccess_mul_revSelect_le (hs : 0 < s) (M n : ℕ) (ξ : E × Fin L → Bool) :
    ∑ z₀ ∈ G.nbrs i, ∑ k ∈ range n,
        (G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b k).indicator 1 ξ *
          revSelect G w ν s i b M z₀ k ξ ≤
      2 * ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ) := by
  classical
  set H := G.heavyFirst w ν s i (levelConfig b ξ) with hH
  have hterm : ∀ z₀ ∈ G.nbrs i, ∑ k ∈ range n,
      (G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b k).indicator 1 ξ *
        revSelect G w ν s i b M z₀ k ξ ≤ if z₀ ∈ H ∧ 1 < #H then 1 else 0 := by
    intro z₀ _
    split_ifs with hc
    · -- at most one selected success
      refine le_trans (b := ∑ k ∈ Ico 1 n,
        (G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b k).indicator
            (1 : (E × Fin L → Bool) → ℝ) ξ *
          (G.scanSuccessBefore w ν s ∅ (G.revSeeds i z₀) {i} b 1 k)ᶜ.indicator 1 ξ) ?_ ?_
      · rw [range_eq_Ico, ← sum_subset (Ico_subset_Ico_left zero_le_one) fun k hk hk' => ?_]
        · refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
            (Set.indicator_nonneg (fun _ _ => zero_le_one) ξ)
          simp only [revSelect, Set.indicator_apply, Set.mem_compl_iff, Pi.one_apply]
          split_ifs <;> simp_all
        · have h0 : k = 0 := by
            simp only [mem_Ico] at hk hk'
            omega
          simp [h0, revSelect]
      · rw [G.sum_indicator_scanSuccess_first]
        exact Set.indicator_le_self' (fun _ _ => zero_le_one) ξ
    · refine le_of_eq (sum_eq_zero fun k _ => ?_)
      by_contra hne
      obtain ⟨hS, hχ⟩ := mul_ne_zero_iff.1 hne
      have hS := Set.mem_of_indicator_ne_zero hS
      simp only [revSelect, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hχ
      obtain ⟨hk, hz₀, -⟩ := hχ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      obtain ⟨-, z, hz, -⟩ := (G.mem_scanSuccess_iff_exists (G.revSeeds_fst i z₀) hs).1 hS
      obtain ⟨hzn, rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 hz
      obtain ⟨hzH, hne⟩ := (mem_scanSuccess_revSeeds_iff hs hz₀ hzn).1 hS
      exact hc ⟨hz₀, one_lt_card.2 ⟨z, hzH, z₀, hz₀, hne⟩⟩
  refine (sum_le_sum hterm).trans ?_
  rw [sum_boole]
  by_cases hc : 1 < #H
  · have h1 : #{z₀ ∈ G.nbrs i | z₀ ∈ H ∧ 1 < #H} ≤ #H :=
      card_le_card fun z hz => (mem_filter.1 hz).2.1
    exact_mod_cast h1.trans (by omega : #H ≤ 2 * (#H - 1))
  · simp only [hc, and_false, filter_false, card_empty, Nat.cast_zero]
    positivity

/-- Each reversed scan selects at most `M` live open seeds. -/
private theorem sum_scanOpen_mul_revSelect_le (M n : ℕ) (ξ : E × Fin L → Bool) :
    ∑ z₀ ∈ G.nbrs i, ∑ k ∈ range n,
        (G.scanOpen (G.revSeeds i z₀) {i} b k).indicator 1 ξ * revSelect G w ν s i b M z₀ k ξ ≤
      M * (#(G.firstOpen i (levelConfig b ξ)) : ℝ) := by
  classical
  have hterm : ∀ z₀ ∈ G.nbrs i, ∑ k ∈ range n,
      (G.scanOpen (G.revSeeds i z₀) {i} b k).indicator 1 ξ * revSelect G w ν s i b M z₀ k ξ ≤
        if z₀ ∈ G.firstOpen i (levelConfig b ξ) then (M : ℝ) else 0 := by
    intro z₀ _
    split_ifs with hz₀
    · set p : ℕ → Prop := fun j => ξ ∈ G.scanOpen (G.revSeeds i z₀) {i} b j with hp
      calc _ ≤ ∑ k ∈ range n, if p k ∧ Nat.count p k < M then (1 : ℝ) else 0 :=
            sum_le_sum fun k _ => by
              simp only [revSelect, Set.indicator_apply, Pi.one_apply, hp]
              split_ifs <;> simp_all
        _ = #{k ∈ range n | p k ∧ Nat.count p k < M} := sum_boole _ _
        _ ≤ M := by
            refine Nat.cast_le.2 ((card_le_card_of_injOn (Nat.count p) (t := range M) ?_ ?_).trans
              (card_range M).le)
            · exact fun k hk => mem_coe.2 (mem_range.2 (mem_filter.1 hk).2.2)
            · exact fun k hk k' hk' => Nat.count_injective (mem_filter.1 hk).2.1
                (mem_filter.1 hk').2.1
    · refine le_of_eq (sum_eq_zero fun k _ => ?_)
      have hz₀' : z₀ ∉ G.heavyFirst w ν s i (levelConfig b ξ) :=
        fun h => hz₀ (G.heavyFirst_subset_firstOpen s i _ h)
      simp [revSelect, hz₀']
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← sum_filter, filter_mem_eq_inter,
    inter_eq_right.2 fun z hz => (G.mem_firstOpen.1 hz).1, sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- The pairs `(z₀, z)` of heavy first open neighbours of `i` in `ω` in which `z` is the first one
other than `z₀` and its cluster at the lower word `x` has mass below `r`: the first losses that the
reversed scans see. -/
noncomputable def lostOther (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (ω x : E → Bool) (r : ℝ) :
    ℕ :=
  ∑ z₀ ∈ G.heavyFirst w ν s i ω, #{z ∈ G.heavyFirst w ν s i ω | z ≠ z₀ ∧
    (∀ z' ∈ G.heavyFirst w ν s i ω, z' ≠ z₀ → G.nbrRank i z ≤ G.nbrRank i z') ∧
      G.atomMass w ν (Function.update x i false) (.inr z) < r}

/-- When there are exactly two heavy first open neighbours, the first one is the first one other
than the second. -/
theorem lostFirst_le_lostOther {ω : E → Bool} (h : #(G.heavyFirst w ν s i ω) = 2) (x : E → Bool)
    (r : ℝ) : G.lostFirst w ν s i ω x r ≤ G.lostOther w ν s i ω x r := by
  classical
  obtain ⟨z₁, hz₁, hmin⟩ := exists_min_image (G.heavyFirst w ν s i ω) (G.nbrRank i)
    (card_pos.1 (by omega))
  obtain ⟨z₂, hz₂, hne⟩ := exists_mem_ne (by omega : 1 < #(G.heavyFirst w ν s i ω)) z₁
  refine le_trans (card_le_card fun z hz => ?_) (single_le_sum (f := fun z₀ =>
    #{z ∈ G.heavyFirst w ν s i ω | z ≠ z₀ ∧ (∀ z' ∈ G.heavyFirst w ν s i ω, z' ≠ z₀ →
      G.nbrRank i z ≤ G.nbrRank i z') ∧ G.atomMass w ν (Function.update x i false) (.inr z) < r})
    (fun _ _ => Nat.zero_le _) hz₂)
  obtain ⟨hzH, hzmin, hlow⟩ := mem_filter.1 hz
  obtain rfl := G.injOn_rank_heavyFirst s i _ hzH hz₁ ((hzmin z₁ hz₁).antisymm (hmin z hzH))
  exact mem_filter.2 ⟨hzH, hne.symm, fun z' hz' _ => hzmin z' hz', hlow⟩

/-- The reversed scan from a heavy first open neighbour `z₀` sees whether the first one other than
`z₀` is lost. -/
private theorem sum_lostOther_le_sum_revSelect (hs : 0 < s) (ha : ∀ j ∈ J, a j ≤ b) {M : ℕ}
    {ξ : E × Fin L → Bool} (hM : #(G.firstOpen i (levelConfig b ξ)) ≤ M) :
    ∑ j ∈ J, (G.lostOther w ν s i (levelConfig b ξ) (levelConfig (a j) ξ) (r j) : ℝ) ≤
      ∑ z₀ ∈ G.nbrs i, ∑ k ∈ range ((G.nbrList i).length + 1),
        (G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b k).indicator 1 ξ *
          (∑ j ∈ J, (G.scanFail w ν ∅ (G.revSeeds i z₀) {i} b k (a j) (r j)).indicator 1 ξ) *
            revSelect G w ν s i b M z₀ k ξ := by
  classical
  set H := G.heavyFirst w ν s i (levelConfig b ξ) with hHdef
  have hHn : ∀ z ∈ H, z ∈ G.nbrs i := fun z hz => G.heavyFirst_subset_nbrs s i _ hz
  have hHF : ∀ z ∈ H, z ∈ G.firstOpen i (levelConfig b ξ) :=
    fun z hz => G.heavyFirst_subset_firstOpen s i _ hz
  have hnn : ∀ z₀ k, 0 ≤ (G.scanSuccess w ν s ∅ (G.revSeeds i z₀) {i} b k).indicator 1 ξ *
      (∑ j ∈ J, (G.scanFail w ν ∅ (G.revSeeds i z₀) {i} b k (a j) (r j)).indicator 1 ξ) *
        revSelect G w ν s i b M z₀ k ξ := fun z₀ k => by
    refine mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)) ?_
    unfold revSelect
    split_ifs <;> norm_num
  simp only [lostOther, Nat.cast_sum]
  rw [sum_comm]
  refine (sum_le_sum fun z₂ hz₂ => ?_).trans (sum_le_sum_of_subset_of_nonneg hHn
    fun z₀ _ _ => sum_nonneg fun k _ => hnn z₀ k)
  rcases (H.erase z₂).eq_empty_or_nonempty with hE | hE
  · -- no other heavy first open neighbour
    refine (sum_eq_zero fun j _ => ?_).trans_le (sum_nonneg fun k _ => hnn z₂ k)
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun z hz h => (eq_empty_iff_forall_notMem.1 hE z) (mem_erase.2 ⟨h.1, hz⟩)
  -- the first one other than `z₂`
  obtain ⟨z₁, hz₁', hmin'⟩ := exists_min_image (H.erase z₂) (G.nbrRank i) hE
  obtain ⟨hne', hz₁⟩ := mem_erase.1 hz₁'
  have hne : z₂ ≠ z₁ := hne'.symm
  have hmin : ∀ z ∈ H, z ≠ z₂ → G.nbrRank i z₁ ≤ G.nbrRank i z := fun z hz h =>
    hmin' z (mem_erase.2 ⟨h, hz⟩)
  have hk : (G.revSeeds i z₂ (G.nbrRank i z₁ + 1)).2 = some z₁ :=
    G.nbrSeeds_snd_eq_some_iff.2 ⟨hHn z₁ hz₁, rfl⟩
  have hS : ξ ∈ G.scanSuccess w ν s ∅ (G.revSeeds i z₂) {i} b (G.nbrRank i z₁ + 1) :=
    (mem_scanSuccess_revSeeds_iff hs hz₂ (hHn z₁ hz₁)).2 ⟨hz₁, hne.symm⟩
  have hbefore : ξ ∉ G.scanSuccessBefore w ν s ∅ (G.revSeeds i z₂) {i} b 1
      (G.nbrRank i z₁ + 1) := by
    rintro ⟨k, hkI, hkS⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (mem_Ico.1 hkI).1)
    obtain ⟨-, z, hz, -⟩ := (G.mem_scanSuccess_iff_exists (G.revSeeds_fst i z₂) hs).1 hkS
    obtain ⟨hzn, rfl⟩ := G.nbrSeeds_snd_eq_some_iff.1 hz
    obtain ⟨hzH, hzne⟩ := (mem_scanSuccess_revSeeds_iff hs hz₂ hzn).1 hkS
    have := hmin z hzH hzne
    have := (mem_Ico.1 hkI).2
    omega
  have hcount : Nat.count (fun k => ξ ∈ G.scanOpen (G.revSeeds i z₂) {i} b k)
      (G.nbrRank i z₁ + 1) < M := by
    rw [Nat.count_eq_card_filter_range]
    refine lt_of_lt_of_le ?_ hM
    refine (card_le_card_of_injOn (fun k => (G.revSeeds i z₂ k).2.getD z₂)
      (t := (G.firstOpen i (levelConfig b ξ)).erase z₁) (fun k hk' => ?_)
        fun k hk' k' hk'' e => ?_).trans_lt (card_erase_lt_of_mem (hHF z₁ hz₁))
    · obtain ⟨hkr, ho⟩ := mem_filter.1 (mem_coe.1 hk')
      obtain ⟨-, z, hz, -⟩ := id ho
      simp only [hz, Option.getD_some]
      refine mem_coe.2 (mem_erase.2 ⟨?_, (mem_firstOpen_of_scanOpen (hHF z₂ hz₂) hz ho).1⟩)
      rintro rfl
      rcases k with _ | k
      · exact hne (Option.some_injective _ hz)
      · have := (G.nbrSeeds_snd_eq_some_iff.1 hz).2
        have := mem_range.1 hkr
        omega
    · obtain ⟨-, ho⟩ := mem_filter.1 (mem_coe.1 hk')
      obtain ⟨-, ho'⟩ := mem_filter.1 (mem_coe.1 hk'')
      obtain ⟨-, z, hz, -⟩ := id ho
      obtain ⟨-, z', hz', -⟩ := id ho'
      obtain rfl : z = z' := by simpa only [hz, hz', Option.getD_some] using e
      rcases lt_trichotomy k k' with hlt | heq | hlt
      · exact absurd hz ((mem_firstOpen_of_scanOpen (hHF z₂ hz₂) hz' ho').2 k hlt)
      · exact heq
      · exact absurd hz' ((mem_firstOpen_of_scanOpen (hHF z₂ hz₂) hz ho).2 k' hlt)
  refine le_trans ?_ (single_le_sum (fun k _ => hnn z₂ k) (mem_range.2 (Nat.succ_lt_succ
    (List.getElem?_eq_some_iff.1 (G.nbrList_getElem?_nbrRank (hHn z₁ hz₁))).1)))
  have hχ : revSelect G w ν s i b M z₂ (G.nbrRank i z₁ + 1) ξ = 1 :=
    ite_eq_left ⟨Nat.succ_ne_zero _, hz₂, hbefore, hcount⟩
  rw [Set.indicator_of_mem hS, hχ, Pi.one_apply, one_mul, mul_one]
  refine sum_le_sum fun j hj => ?_
  -- only `z₁` can be this loss
  have hsub : {z ∈ H | z ≠ z₂ ∧ (∀ z' ∈ H, z' ≠ z₂ → G.nbrRank i z ≤ G.nbrRank i z') ∧
      G.atomMass w ν (Function.update (levelConfig (a j) ξ) i false) (.inr z) < r j} ⊆
        if G.atomMass w ν (Function.update (levelConfig (a j) ξ) i false) (.inr z₁) < r j
        then {z₁} else ∅ := by
    intro z hz
    obtain ⟨hzH, hzne, hzmin, hlow⟩ := mem_filter.1 hz
    obtain rfl := G.injOn_rank_heavyFirst s i _ hzH hz₁
      ((hzmin z₁ hz₁ hne').antisymm (hmin z hzH hzne))
    rw [ite_eq_left hlow]
    exact mem_singleton_self z
  simp only [Set.indicator_apply, G.mem_scanFail_iff (G.revSeeds_fst i z₂) (ha j hj) hk hS.1,
    Pi.one_apply]
  refine (Nat.cast_le.2 (card_le_card hsub)).trans ?_
  split_ifs <;> simp

/-- **The reversed scans**: on average, the pairs of `Network.lostOther`, counted when there are at
most `M` first open neighbours of `i`, are at most `2 C₁` times the heavy first open neighbours but
one, plus `M` times the error for each first open neighbour. -/
theorem ScanBound.bernExp_sum_lostOther_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂)
    (hs : 0 < s) (hβ : IsBias (levelBias (ι := E) ℓ L)) (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    (hb : b ≤ L) (hq : 0 < ℓ b) (ha : ∀ j ∈ J, a j ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (M : ℕ) :
    bernExp (levelBias ℓ L) (fun ξ => ∑ j ∈ J,
        if #(G.firstOpen i (levelConfig b ξ)) ≤ M then
          (G.lostOther w ν s i (levelConfig b ξ) (levelConfig (a j) ξ) (r j) : ℝ) else 0) ≤
      C₁ * (2 * bernExp (levelBias ℓ L) (fun ξ =>
          ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ))) +
        C₂ / ℓ b * (M *
          bernExp (levelBias ℓ L) fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ)) := by
  have hχ : ∀ z₀ k (ξ : E × Fin L → Bool), 0 ≤ revSelect G w ν s i b M z₀ k ξ := fun z₀ k ξ => by
    unfold revSelect
    split_ifs <;> norm_num
  have key := sum_le_sum fun z₀ (_ : z₀ ∈ G.nbrs i) => h.sum_le h0 h1 hb hq.ne'
    (G.revSeeds_fst i z₀) (n := (G.nbrList i).length + 1) (fun k hk => by
      rcases k with _ | k
      · exact ⟨z₀, rfl⟩
      · exact G.exists_nbrSeeds_snd_eq_some (Nat.lt_of_succ_lt_succ hk))
    (hχ z₀) (isScanHistory_revSelect M z₀)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at key
  simp only [← bernExp_finset_sum] at key
  refine (bernExp_mono hβ fun ξ => ?_).trans (key.trans (add_le_add
    (mul_le_mul_of_nonneg_left ?_ hC₁) (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC₂ hq.le))))
  · by_cases hc : #(G.firstOpen i (levelConfig b ξ)) ≤ M
    · simpa only [hc, ite_true] using sum_lostOther_le_sum_revSelect hs ha hc
    · simp only [hc, ite_false, sum_const_zero]
      exact sum_nonneg fun z₀ _ => sum_nonneg fun k _ => mul_nonneg
        (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)) (hχ z₀ k ξ)
  · rw [← bernExp_const_mul]
    exact bernExp_mono hβ fun ξ => sum_scanSuccess_mul_revSelect_le hs M _ ξ
  · rw [← bernExp_const_mul]
    exact bernExp_mono hβ fun ξ => sum_scanOpen_mul_revSelect_le M _ ξ

/-- **The first loss** (the reversed scans): on average, the first losses counted when there are
exactly two heavy first open neighbours of `i` and at most `M` first open ones are at most `2 C₁`
times the heavy first open neighbours but one, plus `M` times the error for each first open
neighbour. -/
theorem ScanBound.bernExp_sum_lostFirst_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂)
    (hs : 0 < s) (hβ : IsBias (levelBias (ι := E) ℓ L)) (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    (hb : b ≤ L) (hq : 0 < ℓ b) (ha : ∀ j ∈ J, a j ≤ b) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (M : ℕ) :
    bernExp (levelBias ℓ L) (fun ξ => ∑ j ∈ J,
        if #(G.heavyFirst w ν s i (levelConfig b ξ)) = 2 ∧
            #(G.firstOpen i (levelConfig b ξ)) ≤ M then
          (G.lostFirst w ν s i (levelConfig b ξ) (levelConfig (a j) ξ) (r j) : ℝ) else 0) ≤
      C₁ * (2 * bernExp (levelBias ℓ L) (fun ξ =>
          ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ))) +
        C₂ / ℓ b * (M *
          bernExp (levelBias ℓ L) fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ)) :=
  (bernExp_mono hβ fun ξ => sum_le_sum fun j _ => by
    split_ifs with h2 hM hM
    exacts [Nat.cast_le.2 (G.lostFirst_le_lostOther h2.1 _ _), absurd h2.2 hM,
      Nat.cast_nonneg _, le_rfl]).trans
    (h.bernExp_sum_lostOther_le hs hβ h0 h1 hb hq ha hC₁ hC₂ M)

/-- **Missed contacts.** Let the marker of the scale `r j` be `1[k_{i, r j} ≥ 2]` at the level
`ℓ (a j)`. Summed over the scales, the excess contacts of `i` at the threshold `s` whose marker is
missed are on average at most the isolated heavy members of `i`, `4 C₁` times the excess contacts,
and an error for each first open neighbour of `i`, for every cut `M > 0`. -/
theorem ScanBound.bernExp_sum_contacts_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂)
    (hs : 0 < s) (hβ : IsBias (levelBias (ι := E) ℓ L)) (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    (hb : b ≤ L) (hq : 0 < ℓ b) (ha : ∀ j ∈ J, a j ≤ b) (hr : ∀ j ∈ J, 0 < r j) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) {M : ℕ} (hM : 0 < M) :
    bernExp (levelBias ℓ L) (fun ξ => ∑ j ∈ J,
        ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ) *
          (1 - if 2 ≤ G.contacts w ν (r j) (levelConfig (a j) ξ) i then 1 else 0)) ≤
      #J * bernExp (levelBias ℓ L) (fun ξ => (#(G.isolatedHeavy w s i (levelConfig b ξ)) : ℝ)) +
        4 * C₁ * bernExp (levelBias ℓ L) (fun ξ =>
          ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ)) +
        ((M + 2) * (C₂ / ℓ b) + #J / M) *
          bernExp (levelBias ℓ L) fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ) := by
  have hafter := h.bernExp_sum_lostAfterFirst_le hs hβ h0 h1 hb hq ha hC₂
  have hfirst := h.bernExp_sum_lostFirst_le hs hβ h0 h1 hb hq ha hC₁ hC₂ M
  -- the cut, by Markov's inequality
  have hcut : bernExp (levelBias ℓ L) (fun ξ =>
      if M < #(G.firstOpen i (levelConfig b ξ)) then (1 : ℝ) else 0) ≤
        1 / M * bernExp (levelBias ℓ L) fun ξ => (#(G.firstOpen i (levelConfig b ξ)) : ℝ) := by
    rw [← bernExp_const_mul]
    refine bernExp_mono hβ fun ξ => ?_
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    split_ifs with hlt
    · rw [one_div, ← div_eq_inv_mul, one_le_div hM']
      exact_mod_cast hlt.le
    · positivity
  have hheavy : bernExp (levelBias ℓ L) (fun ξ =>
      ((#(G.heavyFirst w ν s i (levelConfig b ξ)) - 1 : ℕ) : ℝ)) ≤
        bernExp (levelBias ℓ L) fun ξ => ((G.contacts w ν s (levelConfig b ξ) i - 1 : ℕ) : ℝ) :=
    bernExp_mono hβ fun ξ => Nat.cast_le.2
      (Nat.sub_le_sub_right (G.card_heavyFirst_le_contacts i (levelConfig b ξ)) 1)
  -- the pointwise inequality, summed over the scales
  refine (bernExp_mono hβ fun ξ => sum_le_sum fun j (hj : j ∈ J) =>
    G.contacts_sub_one_mul_le (w := w) (ν := ν) (s := s) (hr j hj) i
      (levelConfig_mono (ha j hj) ξ) M).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, bernExp_add, bernExp_const_mul]
  have e1 := mul_le_mul_of_nonneg_left hheavy hC₁
  have e2 := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α := ℝ) #J)
  rw [show (#J : ℝ) / M = #J * (1 / M) by ring]
  linarith only [e1, e2, hafter, hfirst]

end Percolation.Network
