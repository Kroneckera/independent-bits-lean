/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.LocalRates
public import Percolation.Undecidability.Chain.FreePairCost

/-!
# The free-pair cost for two weak probes

See `GUIDE.md` §10. Require a free pair in one stage, and only that every other stage
be intact and miss these two probes. The witnesses are disjoint and force an exact pair.
The remaining stages satisfy the restriction with probability at least one half, without
paying the reciprocal of the isolated anchor mass.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.NeutralCtx

private def pairMiss (S : SerialStage (Fin 6)) (i j : Fin 6) (ω : Fin S.numEdges → Bool) : Prop :=
  ω ∉ S.breakEvent ∧ ¬S.hitsEnd i ω ∧ ¬S.hitsEnd j ω

private def pairWitness (C : SerialChain (Fin 6)) (i j : Fin 6) (s : Fin C.len) :
    Set (C.Edge → Bool) :=
  {ω | ∀ z, if z = s then (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩)
    else pairMiss (C.stages z) i j (fun e => ω ⟨z, e⟩)}

private lemma witness_at {C : SerialChain (Fin 6)} {i j : Fin 6} {s : Fin C.len} {ω : C.Edge → Bool}
    (hw : ω ∈ pairWitness C i j s) : (C.stages s).isFreePair i j (fun e => ω ⟨s, e⟩) := by
  simpa only [↓reduceIte] using hw s

private lemma witness_off {C : SerialChain (Fin 6)} {i j : Fin 6} {s z : Fin C.len}
    {ω : C.Edge → Bool} (hw : ω ∈ pairWitness C i j s) (hz : z ≠ s) :
    pairMiss (C.stages z) i j (fun e => ω ⟨z, e⟩) := by
  simpa only [hz, ↓reduceIte] using hw z

private lemma witness_block (C : SerialChain (Fin 6)) (i j : Fin 6) (s : Fin C.len) :
    pairWitness C i j s ⊆
      {ω | IsExactBlock (C.toNetwork.termPartition C.termMap ω) {.inr i, .inr j}} := by
  intro ω hw
  have hf := witness_at hw
  have hs := pairSupport_of_freePair C s hf
  have hc := C.conn_embedVert s ω hf.2.1
  let P (k : Fin 6) := k = i ∨ k = j
  have misses (z : Fin C.len) (k) (hk : P k) :
      ¬(C.stages z).hitsEnd k (fun e => ω ⟨z, e⟩) := by
    have hboth : ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩) ∧
        ¬(C.stages z).hitsEnd j (fun e => ω ⟨z, e⟩) := by
      by_cases hz : z = s
      · subst z; exact hf.2.2
      · exact (witness_off hw hz).2
    rcases hk with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  have closed (z : Fin C.len) (k l) (hk : P k)
      (hkl : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inr (.inl k)) (.inr (.inl l))) : P l := by
    by_cases he : k = l
    · exact he ▸ hk
    by_cases hz : z = s
    · subst z
      exact (hs.endpoints he hkl).elim (fun h => .inr h.2) (fun h => .inl h.2)
    have hm := misses z k hk
    exact (C.no_freePair_of_intact z _ k l (witness_off hw hz).1
      ⟨he, hkl, hm, misses_of_conn hm hkl⟩).elim
  have hcl {k : Fin 6} (hk : P k) {x : Bool ⊕ Fin 6}
      (hr : C.toNetwork.termPartition C.termMap ω (.inr k) x) :
      x ∈ ({.inr i, .inr j} : Finset (Bool ⊕ Fin 6)) := by
    obtain ⟨l, hl, rfl⟩ := closed_probes C ω P misses closed hk hr
    simpa only [mem_insert, mem_singleton, Sum.inr.injEq] using hl
  constructor
  · intro x hx y hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (C.toNetwork.conn ω).refl' _
    · exact hc
    · exact (C.toNetwork.conn ω).symm' hc
    · exact (C.toNetwork.conn ω).refl' _
  · intro x hx y hxy
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hcl (k := i) (.inl rfl) hxy
    · exact hcl (k := j) (.inr rfl) hxy

private lemma pairMiss_cost (S : SerialStage (Fin 6)) (i j : Fin 6) :
    1 - bernProb S.bias {ω | pairMiss S i j ω} ≤ S.breakProb + S.hitProb i + S.hitProb j := by
  rw [← bernProb_compl]
  have hsub : {ω | pairMiss S i j ω}ᶜ ⊆
      S.breakEvent ∪ {ω | S.hitsEnd i ω} ∪ {ω | S.hitsEnd j ω} := by
    intro ω h
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hn
    exact h ⟨hn.1.1, hn.1.2, hn.2⟩
  exact (bernProb_mono S.isBias hsub).trans ((bernProb_union_le S.isBias _ _).trans
    (add_le_add (bernProb_union_le S.isBias _ _) le_rfl))

private lemma sum_weak_hit_le (ctx : NeutralCtx) (i : Fin 4) :
    (∑ z, (ctx.C.stages z).hitProb (weakProbe i)) ≤ 3 / 2 * scaleH ctx.μ := by
  rw [← div_le_iff₀ ctx.h_pos, sum_div]
  exact (ctx.lambda_bounds i).2

private lemma pairMiss_half (ctx : NeutralCtx) (i j : Fin 4) (U : Finset (Fin ctx.C.len)) :
    1 / 2 ≤ ∏ z ∈ U, bernProb (ctx.C.stages z).bias
      {ω | pairMiss (ctx.C.stages z) (weakProbe i) (weakProbe j) ω} := by
  let p (z : Fin ctx.C.len) := bernProb (ctx.C.stages z).bias
    {ω | pairMiss (ctx.C.stages z) (weakProbe i) (weakProbe j) ω}
  have h0 (z) : 0 ≤ p z := bernProb_nonneg (ctx.C.stages z).isBias _
  have h1 (z) : p z ≤ 1 := bernProb_le_one (ctx.C.stages z).isBias _
  have hU : (∑ z ∈ U, (1 - p z)) ≤ 1 / 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ U)
      (fun z _ _ => sub_nonneg.mpr (h1 z))).trans ?_
    refine (sum_le_sum (fun z _ => pairMiss_cost (ctx.C.stages z) (weakProbe i)
      (weakProbe j))).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have hρ := ctx.ρ_le_y2.trans (pow_le_pow_left₀ ctx.hW.y_pos.le ctx.bounds.hy16 2)
    have hh := ctx.h_le_rpow23.trans (ctx.rpow23_le_sqrt_ρ.trans
      (ctx.sqrt_ρ_le_y.trans ctx.bounds.hy16))
    linarith only [sum_breakProb_le_rho ctx.hC ctx.hW.massA_pos, ctx.sum_weak_hit_le i,
      ctx.sum_weak_hit_le j, hρ, hh]
  have hb := (miss_product_bounds U (θ := fun z => 1 - p z)
    (fun z _ => ⟨sub_nonneg.mpr (h1 z), sub_le_self _ (h0 z)⟩)).1
  simp only [sub_sub_cancel] at hb
  exact (show 1 / 2 ≤ 1 - ∑ z ∈ U, (1 - p z) by linarith only [hU]).trans hb

/-- For weak probes it suffices to pay a factor of two, independently of the anchor mass. -/
theorem sum_weak_freePair_le (ctx : NeutralCtx) (i j : Fin 4) :
    ∑ z, (ctx.C.stages z).freePairProb (weakProbe i) (weakProbe j) ≤
      2 * exactPairProb ctx.μ (weakProbe i) (weakProbe j) := by
  let C := ctx.C
  let a := weakProbe i
  let b := weakProbe j
  have hd : (↑(univ : Finset (Fin C.len)) : Set _).PairwiseDisjoint (pairWitness C a b) := by
    intro s _ t _ hne
    exact Set.disjoint_left.mpr fun _ hs ht =>
      C.no_freePair_of_intact s _ a b (witness_off ht hne).1 (witness_at hs)
  rw [exactPairProb_eq_bernProb ctx.hC]
  have hu := sum_bernProb_le_of_pairwiseDisjoint C.isBias_toBias hd
    (fun z _ => witness_block C a b z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  have hw : bernProb C.toBias (pairWitness C a b z) = (C.stages z).freePairProb a b *
      ∏ w ∈ univ.erase z, bernProb (C.stages w).bias {ω | pairMiss (C.stages w) a b ω} := by
    rw [pairWitness, C.bernProb_forall_stage (fun w ω => if w = z then (C.stages w).isFreePair a b ω
      else pairMiss (C.stages w) a b ω), ← mul_prod_erase univ _ (mem_univ z)]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun w hw => ?_)
    · simp only [↓reduceIte, SerialStage.freePairProb]
    · simp only [(mem_erase.mp hw).1, ↓reduceIte]
  rw [hw]
  have hn : 0 ≤ (C.stages z).freePairProb a b := bernProb_nonneg (C.stages z).isBias _
  linarith only [mul_le_mul_of_nonneg_left (ctx.pairMiss_half i j (univ.erase z)) hn]

end Percolation.BondChain.NeutralCtx
