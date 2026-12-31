/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Compile.Heads
public import Percolation.Undecidability.Pair.Bond.Compile.Schedule
public import Percolation.Undecidability.Pair.Bond.Step.Main

/-!
# Eliminating a list of marginals

Each arity step replaces one marginal by two smaller ones and embeds the remaining readings
into the enlarged set of terminals. The sum of `3 ^ k` over the arities strictly decreases;
the number of terminals plus the remaining elimination cost stays constant. At the empty list,
relabelling switches from the marginal alphabet to the usual coding of pairs.
See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation.BondPair

variable {n k : ℕ}

private def margWeight (ms : MargSpec n) : ℕ := (ms.map fun s => 3 ^ s.1).sum

private theorem StepGeom.margWeight_lt (G : StepGeom) : margWeight G.msOut < margWeight G.msIn := by
  have hpow : 3 ^ (G.c + 1) ≤ 3 ^ G.m := Nat.pow_le_pow_right (by decide) G.hcm
  have hpos : 0 < 3 ^ G.m := pow_pos (by decide) _
  simp only [margWeight, msOut, msPre, msIn, MargSpec.mapLabels, List.map_cons, List.map_map,
    Function.comp_def, List.sum_cons, ← Nat.add_assoc, pow_succ' 3 G.m]
  exact Nat.add_lt_add_right (by omega) _

private theorem StepGeom.labels_eq (G : StepGeom) (hc : G.c = stepC (G.m + 1))
    (hk : G.m + 1 ≤ 8) : G.n₁ + specElimCost G.msOut = G.n + specElimCost G.msIn := by
  simp only [G.n₁_eq, msOut, msPre, msIn, specElimCost_mapLabels, specElimCost_cons]
  rw [elimCost_step (k := G.m + 1) (Nat.succ_le_succ G.hm) hk, Nat.add_sub_cancel, ← hc]
  simp only [Nat.add_assoc]

private theorem StepGeom.msOut_le_eight (G : StepGeom) (hk : G.m + 1 ≤ 8)
    (hr : ∀ s ∈ G.rest, s.1 ≤ 8) : ∀ s ∈ G.msOut, s.1 ≤ 8 := by
  have hm := (Nat.le_succ G.m).trans hk
  simp only [msOut, msPre, MargSpec.mapLabels, List.forall_mem_map, List.forall_mem_cons]
  exact ⟨hm, G.hcm.trans_le hm, hr⟩

/-- Either drop a small head or split it and transport the tail. -/
private theorem exists_smaller_spec (f : Fin k ↪ Fin n) (ms : MargSpec n)
    (hk : k ≤ 8) (hr : ∀ s ∈ ms, s.1 ≤ 8) (D : ℕ) :
    ∃ (n' : ℕ) (ms' : MargSpec n'), (∀ s ∈ ms', s.1 ≤ 8) ∧
      margWeight ms' < margWeight (⟨k, f⟩ :: ms) ∧
      n' + specElimCost ms' = n + specElimCost (⟨k, f⟩ :: ms) ∧
      ∃ (D' : ℕ) (F : PolyList (MargVar (⟨k, f⟩ :: ms)) → PolyList (MargVar ms')),
        Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧
          (IsPosSomewhere ms' (F P) ↔ IsPosSomewhere (⟨k, f⟩ :: ms) P) := by
  by_cases hs : k ≤ 2
  · obtain ⟨F, hF, h⟩ := exists_elim_small_head hs f ms
    refine ⟨n, ms, hr, ?_, ?_, D, F, hF, fun P hd => ⟨(h P).1.trans hd, ?_⟩⟩
    · simp only [margWeight, List.map_cons, List.sum_cons]
      exact Nat.lt_add_of_pos_left (pow_pos (by decide) _)
    · rw [specElimCost_cons, elimCost_eq_zero hs, Nat.zero_add]
    · refine exists_congr fun μ => and_congr_right fun hμ => ?_
      rw [(h P).2 μ (sum_eq_one_of_mem_bondClosure (subset_closure hμ))]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨hc, hcm⟩ := stepC_bounds (Nat.lt_of_not_ge hs) hk
    let G : StepGeom := ⟨n, m, stepC (m + 1), hc, hcm, f, ms⟩
    exact ⟨G.n₁, G.msOut, G.msOut_le_eight hk hr, G.margWeight_lt, G.labels_eq rfl hk,
      exists_arityStep G D⟩

private theorem exists_pair_relabelling (n : ℕ) :
    ∃ F : PolyList (MargVar ([] : MargSpec n)) → PolyList (Fin n × Fin n), Primrec F ∧
      ∀ P, (F P).degree = P.degree ∧
        ((∃ x ∈ bondPairLaws (Fin n), 0 < (F P).eval x) ↔ IsPosSomewhere [] P) := by
  let f : MargVar ([] : MargSpec n) → Fin n × Fin n := fun v => v
  refine ⟨PolyList.relabel f, PolyList.primrec_relabel (Primrec.dom_finite f),
    fun P => ⟨PolyList.degree_relabel _ _, ?_⟩⟩
  rw [bondPairLaws, pairLaws, Set.exists_mem_image, isPosSomewhere_iff]
  exact exists_congr fun μ => and_congr_right fun _ => by rw [PolyList.eval_relabel]; rfl

/-- Compile strict positivity at finitely many prescribed marginals and pair entries to strict
positivity on a pair matrix. The terminal count `N` includes exactly the cost of the list;
the output degree bound depends on the specification and the input bound, not the polynomial. -/
theorem exists_bondPair_elimSpec (ms : MargSpec n) (h : ∀ s ∈ ms, s.1 ≤ 8) (D : ℕ)
    {N : ℕ} (hN : n + specElimCost ms = N) :
    ∃ (D' : ℕ) (F : PolyList (MargVar ms) → PolyList (Fin N × Fin N)),
      Primrec F ∧ ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧
        ((∃ x ∈ bondPairLaws (Fin N), 0 < (F P).eval x) ↔ IsPosSomewhere ms P) := by
  induction hw : margWeight ms using Nat.strong_induction_on generalizing n D with
  | ind w ih =>
    cases ms with
    | nil =>
      rw [specElimCost_nil, Nat.add_zero] at hN
      subst N
      obtain ⟨F, hF, hf⟩ := exists_pair_relabelling n
      exact ⟨D, F, hF, fun P hd => ⟨(hf P).1.trans_le hd, (hf P).2⟩⟩
    | cons s ms =>
      obtain ⟨k, f⟩ := s
      obtain ⟨hk, hr⟩ := List.forall_mem_cons.mp h
      obtain ⟨n', ms', h', hlt, hcost, D', F, hF, hf⟩ := exists_smaller_spec f ms hk hr D
      obtain ⟨D'', R, hR, hr⟩ := ih _ (hlt.trans_eq hw) ms' h' D' (hcost.trans hN) rfl
      refine ⟨D'', R ∘ F, hR.comp hF, fun P hd => ?_⟩
      obtain ⟨hd', hp⟩ := hf P hd
      obtain ⟨hd'', hq⟩ := hr (F P) hd'
      exact ⟨hd'', hq.trans hp⟩

end Percolation.BondPair
