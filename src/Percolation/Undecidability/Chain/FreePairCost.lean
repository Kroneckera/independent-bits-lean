/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.BreakCost

/-!
# A local free pair seen at the terminals

Require every other stage to be intact and to miss every probe. This costs at most
one factor of the reciprocal anchor mass, and makes the witnessing stage unique.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable {S : SerialStage (Fin 6)} {i j : Fin 6} {ω : Fin S.numEdges → Bool}

/-- Every probe outside the indicated pair is isolated in the stage graph. -/
def PairSupport (S : SerialStage (Fin 6)) (i j : Fin 6) : Prop :=
  ∀ k, k ≠ i → k ≠ j → ∀ e, Sum.inr (Sum.inl k) ∉ S.net.members e

/-- Swapping the two possible active probes does not change the support condition. -/
theorem PairSupport.symm (h : PairSupport S i j) : PairSupport S j i :=
  fun k hkj hki => h k hki hkj

/-- A probe outside the support cannot hit an end. -/
theorem PairSupport.no_hit (h : PairSupport S i j) {k : Fin 6} (hi : k ≠ i) (hj : k ≠ j) :
    ¬S.hitsEnd k ω := by
  rintro (hl | hr)
  · exact Sum.inl_ne_inr (isolated_of_no_incident_edges S.net ω (h k hi hj) hl)
  · exact Sum.inl_ne_inr (isolated_of_no_incident_edges S.net ω (h k hi hj) hr)

/-- The endpoints of any nontrivial probe connection exhaust the two-point support. -/
theorem PairSupport.endpoints (h : PairSupport S i j) {a b : Fin 6} (hne : a ≠ b)
    (hc : S.net.conn ω (.inr (.inl a)) (.inr (.inl b))) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  have hm {u v : Fin 6} (huv : u ≠ v) (he : S.net.conn ω (.inr (.inl u)) (.inr (.inl v))) :
      u = i ∨ u = j := by
    by_contra! hn
    exact huv (Sum.inl.inj (Sum.inr.inj
      (isolated_of_no_incident_edges S.net ω (h u hn.1 hn.2) he))).symm
  rcases hm hne hc with ha | ha <;> rcases hm hne.symm ((S.net.conn ω).symm' hc) with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact .inl ⟨ha, hb⟩
  · exact .inr ⟨ha, hb⟩
  · exact (hne (ha.trans hb.symm)).elim

/-- Free-pair connectivity is symmetric. -/
theorem freePair_symm (h : S.isFreePair i j ω) : S.isFreePair j i ω :=
  ⟨h.1.symm, (S.net.conn ω).symm' h.2.1, h.2.2.2, h.2.2.1⟩

/-- If a free pair occurs in a chain stage, all other probes are isolated there. -/
theorem pairSupport_of_freePair (C : SerialChain (Fin 6)) (z : Fin C.len)
    {ω : Fin (C.stages z).numEdges → Bool} (hf : (C.stages z).isFreePair i j ω) :
    PairSupport (C.stages z) i j := by
  rcases C.stage_kind z with hp | ⟨a, b, _, hs⟩
  · exact (SerialStage.IsParallel.no_freePair _ hp i j ω hf).elim
  change PairSupport (C.stages z) a b at hs
  rcases hs.endpoints hf.1 hf.2.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hs
  · exact hs.symm

variable (C : SerialChain (Fin 6))

private def lonePair (i j : Fin 6) (z : Fin C.len) : Set (C.Edge → Bool) :=
  {ω | ∀ w : Fin C.len, if w = z then (C.stages w).isFreePair i j (fun e => ω ⟨w, e⟩)
    else (C.stages w).intactNoHits (fun e => ω ⟨w, e⟩)}

private theorem lonePair_at {z : Fin C.len} {ω : C.Edge → Bool} (h : ω ∈ lonePair C i j z) :
    (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩) := by simpa only [↓reduceIte] using h z

private theorem lonePair_off {z w : Fin C.len} {ω : C.Edge → Bool} (h : ω ∈ lonePair C i j z)
    (hw : w ≠ z) : (C.stages w).intactNoHits (fun e => ω ⟨w, e⟩) := by
  simpa only [hw, ↓reduceIte] using h w

private theorem lonePair_subset (i j : Fin 6) (z : Fin C.len) :
    lonePair C i j z ⊆
      {ω | IsExactBlock (C.toNetwork.termPartition C.termMap ω) {.inr i, .inr j}} := by
  intro ω hw
  have hf := lonePair_at C hw
  have hs := pairSupport_of_freePair C z hf
  have hc := C.conn_embedVert z ω hf.2.1
  have hm (w : Fin C.len) (k : Fin 6) (hk : k = i ∨ k = j) :
      ¬(C.stages w).hitsEnd k (fun e => ω ⟨w, e⟩) := by
    by_cases he : w = z
    · subst w; rcases hk with rfl | rfl
      · exact hf.2.2.1
      · exact hf.2.2.2
    · exact (lonePair_off C hw he).2 k
  have hclosed (w : Fin C.len) (k l : Fin 6) (hk : k = i ∨ k = j)
      (hkl : (C.stages w).net.conn (fun e => ω ⟨w, e⟩) (.inr (.inl k)) (.inr (.inl l))) :
      l = i ∨ l = j := by
    by_cases he : k = l
    · rwa [← he]
    by_cases hwz : w = z
    · subst w
      exact (hs.endpoints he hkl).elim (fun h => .inr h.2) (fun h => .inl h.2)
    exact (C.no_freePair_of_intact w _ k l (lonePair_off C hw hwz).1
      ⟨he, hkl, hm w k hk, misses_of_conn (hm w k hk) hkl⟩).elim
  constructor
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (C.toNetwork.conn ω).refl' _
    · exact hc
    · exact (C.toNetwork.conn ω).symm' hc
    · exact (C.toNetwork.conn ω).refl' _
  · intro x hx y hxy
    have h (k : Fin 6) (hk : k = i ∨ k = j)
        (hky : C.toNetwork.termPartition C.termMap ω (.inr k) y) :
        y ∈ ({.inr i, .inr j} : Finset (Bool ⊕ Fin 6)) := by
      obtain ⟨l, hl, rfl⟩ := closed_probes C ω _ hm hclosed hk hky
      simpa only [mem_insert, mem_singleton, Sum.inr.injEq] using hl
    rcases mem_insert.mp hx with rfl | hx
    · exact h i (.inl rfl) hxy
    · rw [mem_singleton.mp hx] at hxy; exact h j (.inr rfl) hxy

private theorem lonePair_prob (i j : Fin 6) (z : Fin C.len) :
    bernProb C.toBias (lonePair C i j z) = (C.stages z).freePairProb i j *
      ∏ w ∈ univ.erase z, bernProb (C.stages w).bias {ω | (C.stages w).intactNoHits ω} := by
  rw [lonePair, C.bernProb_forall_stage (fun w ω =>
    if w = z then (C.stages w).isFreePair i j ω else (C.stages w).intactNoHits ω),
    ← mul_prod_erase univ _ (mem_univ z)]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun w hw => ?_)
  · simp only [↓reduceIte, SerialStage.freePairProb]
  · simp only [(mem_erase.mp hw).1, ↓reduceIte]

/-- The probability of an isolated anchor pair is a lower bound for the probability that
all stages other than a prescribed one are intact without hits. -/
theorem massA_le_prod_intactNoHits {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) (B : Finset (Fin C.len)) :
    massA μ ≤ ∏ w ∈ B, bernProb (C.stages w).bias {ω | (C.stages w).intactNoHits ω} := by
  rw [massA_eq_bernProb hC, ← C.bernProb_forall_stage_subset B
    (fun w ω => (C.stages w).intactNoHits ω)]
  exact bernProb_mono C.isBias_toBias fun _ hw w _ => intactNoHits_of_anchor hw w

/-- The total free-pair cost is bounded by the exact-pair mass divided by the anchor mass.
The chosen witnesses are disjoint because intact stages have no free pair. -/
theorem sum_freePairProb_le {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) (hA : 0 < massA μ) (i j : Fin 6) :
    ∑ z, (C.stages z).freePairProb i j ≤ exactPairProb μ i j / massA μ := by
  have hd : (↑(univ : Finset (Fin C.len)) : Set _).PairwiseDisjoint (lonePair C i j) := by
    intro z _ w _ hne
    exact Set.disjoint_left.mpr fun _ hz hw => C.no_freePair_of_intact z _ i j
      (lonePair_off C hw hne).1 (lonePair_at C hz)
  rw [le_div_iff₀ hA, sum_mul, exactPairProb_eq_bernProb hC]
  refine le_trans (b := ∑ z, bernProb C.toBias (lonePair C i j z)) (sum_le_sum fun z _ => ?_)
    (sum_bernProb_le_of_pairwiseDisjoint C.isBias_toBias hd (fun z _ => lonePair_subset C i j z))
  rw [lonePair_prob]
  exact mul_le_mul_of_nonneg_left (massA_le_prod_intactNoHits hC _)
    (bernProb_nonneg (C.stages z).isBias _)

/-- The probability of seeing this free pair in any stage is at most its summed cost. -/
theorem prob_some_freePair_le (i j : Fin 6) :
    bernProb C.toBias {ω | ∃ z : Fin C.len, (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩)} ≤
      ∑ z, (C.stages z).freePairProb i j := by
  rw [Set.ofPred_exists]
  refine (bernProb_iUnion_le C.isBias_toBias _).trans_eq (sum_congr rfl fun z _ => ?_)
  exact C.bernProb_stage z ((C.stages z).isFreePair i j)

end Percolation.BondChain
