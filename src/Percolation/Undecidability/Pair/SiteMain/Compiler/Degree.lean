/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.CutRowBounds
public import Percolation.Undecidability.Pair.SiteMain.Compiler.GateBounds

/-!
# The label and degree budgets and the arithmetic identity

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (UsesOnly degree_append degree_const degree_mul_le degree_pow_le degree_smul
  degree_sub degree_sum_le eval_append eval_mul eval_pow eval_prod eval_smul eval_sum usesOnly_const
    usesOnly_sum)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Top-level label-usage and degree theorems for `sitePairEquationPoly` -/

/-- **`sitePairEquationPoly (b, g, P)` uses only off-diagonal pairs in `Fin n`.** -/
theorem usesLabels_sitePairEquationPoly {n b g : ℕ} (hn : b + siteMainOverhead ≤ n)
    {P : PolyList ℕ} (hP : P.UsesOnly {i | i < b}) (hdeg : P.degree ≤ g) :
    UsesLabels n (sitePairEquationPoly (b, g, P)) := by
  have hov : siteMainOverhead ≤ n := by omega
  unfold sitePairEquationPoly
  dsimp only
  split_ifs with hg0
  · exact usesOnly_const _
  · refine UsesOnly.append (UsesOnly.append
      (UsesOnly.smul (UsesOnly.append ?_ ?_) _)
      (UsesOnly.smul (UsesOnly.append (UsesOnly.append ?_ ?_) ?_) _)) ?_
    · refine usesOnly_sum fun q hq => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
      have hkf := (List.mem_filter.1 hk).2
      have hp := gateSpec_props g P k
      have hk_le : k.val + 2 ≤ siteMainUsedScalars := by
        have := k.isLt; unfold siteMainNumGates siteMainUsedScalars at *; omega
      have hspec : fixedGateSpec k = gateSpec g (1 + (P.coeffSum : ℤ)) k := by
        unfold gateSpec
        simp only [decide_eq_true_eq] at hkf
        simp [hkf.1, hkf.2.1, hkf.2.2]
      rw [hspec]
      exact UsesOnly.pow (UsesOnly.sub
        (UsesOnly.mul (usesLabels_of_usesScalarsBelow hk_le hov hp.1)
          (usesLabels_sVar (by
            have := k.isLt; unfold siteMainNumGates siteMainUsedScalars at *; omega) hov))
        (usesLabels_of_usesScalarsBelow hk_le hov hp.2.1)) 2
    · unfold dynGateSqSum
      have hs : idxS < siteMainUsedScalars := by unfold idxS siteMainUsedScalars; omega
      have hx : idxX < siteMainUsedScalars := by unfold idxX siteMainUsedScalars; omega
      have hu0 : idxU0 < siteMainUsedScalars := by unfold idxU0 siteMainUsedScalars; omega
      have hug : idxUg < siteMainUsedScalars := by unfold idxUg siteMainUsedScalars; omega
      have ht : idxT < siteMainUsedScalars := by unfold idxT siteMainUsedScalars; omega
      have htg : idxTg < siteMainUsedScalars := by unfold idxTg siteMainUsedScalars; omega
      refine UsesOnly.append (UsesOnly.append ?_ ?_) ?_
      · exact UsesOnly.pow (UsesOnly.sub
          (UsesOnly.mul (usesOnly_const _) (usesLabels_sVar hu0 hov))
          (UsesOnly.mul (usesLabels_sVar hs hov) (usesLabels_sVar hx hov))) 2
      · exact UsesOnly.pow (UsesOnly.sub
          (UsesOnly.mul (usesOnly_const _) (usesLabels_sVar hug hov))
          (UsesOnly.pow (usesLabels_sVar hu0 hov) g)) 2
      · exact UsesOnly.pow (UsesOnly.sub
          (UsesOnly.mul (usesOnly_const _) (usesLabels_sVar htg hov))
          (UsesOnly.pow (usesLabels_sVar ht hov) g)) 2
    · refine usesOnly_sum fun q hq => ?_
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hq
      unfold fixedRows at hR; simp only [List.mem_append] at hR
      rcases hR with (h1 | h2) | h3
      · exact UsesOnly.pow (fixedCoreRows_props hov R h1).1 2
      · exact UsesOnly.pow (fixedStarRows_props hov R h2).1 2
      · exact UsesOnly.pow (fixedCutRows_props hov R h3).1 2
    · refine usesOnly_sum fun q hq => ?_
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hq
      exact UsesOnly.pow (dynOutRows_props hn R hR).1 2
    · exact UsesOnly.pow (arithRow_props hn hP hdeg).1 2
    · intro t ht e he
      simp only [List.mem_singleton] at ht; subst ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      all_goals
        have hw : idxW < siteMainUsedScalars := by unfold idxW siteMainUsedScalars; omega
        exact usesLabels_sVar hw hov (1, [scalarVar idxW]) (by simp [sVar, PolyList.var]) _
          (by simp)

/-- **`sitePairEquationPoly (b, g, P)` has degree at most `max 8 (2 * g + 2)`.** -/
theorem degree_sitePairEquationPoly_le {b g : ℕ} {P : PolyList ℕ} (hdeg : P.degree ≤ g) :
    (sitePairEquationPoly (b, g, P)).degree ≤ max 8 (2 * g + 2) := by
  have hov : siteMainOverhead ≤ b + siteMainOverhead := by omega
  unfold sitePairEquationPoly
  dsimp only
  split_ifs with hg0
  · simp [PolyList.degree]
  · refine (degree_append _ _).trans_le (max_le ((degree_append _ _).trans_le (max_le
      ((degree_smul _ _).trans_le ((degree_append _ _).trans_le (max_le ?_ ?_)))
      ((degree_smul _ _).trans_le ((degree_append _ _).trans_le
        (max_le ((degree_append _ _).trans_le (max_le ?_ ?_)) ?_))))) ?_)
    · refine degree_sum_le fun q hq => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hq
      have hkf := (List.mem_filter.1 hk).2
      have hspec : fixedGateSpec k = gateSpec g (1 + (P.coeffSum : ℤ)) k := by
        unfold gateSpec; simp only [decide_eq_true_eq] at hkf; simp [hkf.1, hkf.2.1, hkf.2.2]
      have hgd : (PolyList.sub (PolyList.mul (fixedGateSpec k).1 (sVar (k.val +
          2))) (fixedGateSpec k).2).degree ≤
          max 2 g := by
        rw [hspec]; exact gatePoly_degree_le g P k
      exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 hgd)).trans (by omega)
    · unfold dynGateSqSum
      have he0 : (PolyList.pow (PolyList.sub (PolyList.mul (PolyList.const (2 * (1 +
          (P.coeffSum : ℤ)))) (sVar idxU0))
          (PolyList.mul (sVar idxS) (sVar idxX))) 2).degree ≤ 4 := by
        have hd : (PolyList.sub (PolyList.mul (PolyList.const (2 * (1 +
            (P.coeffSum : ℤ)))) (sVar idxU0))
            (PolyList.mul (sVar idxS) (sVar idxX))).degree ≤ 2 :=
          (degree_sub _ _).trans_le (max_le
            (((degree_mul_le _ _).trans (Nat.add_le_add ((degree_const _).trans_le (Nat.zero_le 1))
              (degree_sVar _).le)))
            ((degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sVar _).le)))
        exact (degree_pow_le _ 2).trans (by omega)
      have he1 : (PolyList.pow (PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxUg))
          (PolyList.pow (sVar idxU0) g)) 2).degree ≤
          2 * max 1 g :=
        (degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 ((degree_sub _ _).trans_le (max_le
          (((degree_mul_le _ _).trans (by simp only [degree_const, degree_sVar]; decide)).trans
            (le_max_left _ _))
          (((degree_pow_le _ _).trans (by simp only [degree_sVar, mul_one]; exact le_rfl)).trans
            (le_max_right _ _)))))
      have he26 : (PolyList.pow (PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxTg))
          (PolyList.pow (sVar idxT) g)) 2).degree ≤
          2 * max 1 g :=
        (degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 ((degree_sub _ _).trans_le (max_le
          (((degree_mul_le _ _).trans (by simp only [degree_const, degree_sVar]; decide)).trans
            (le_max_left _ _))
          (((degree_pow_le _ _).trans (by simp only [degree_sVar, mul_one]; exact le_rfl)).trans
            (le_max_right _ _)))))
      exact (degree_append _ _).trans_le (max_le ((degree_append _ _).trans_le
        (max_le (he0.trans (by omega)) (he1.trans (by omega)))) (he26.trans (by omega)))
    · refine degree_sum_le fun q hq => ?_
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hq
      unfold fixedRows at hR; simp only [List.mem_append] at hR
      rcases hR with (h1 | h2) | h3
      · exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 (fixedCoreRows_props hov R
          h1).2.1)).trans
          (by omega)
      · exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 (fixedStarRows_props hov R
          h2).2.1)).trans
          (by omega)
      · exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 (fixedCutRows_props hov R
          h3).2.1)).trans
          (by omega)
    · refine degree_sum_le fun q hq => ?_
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hq
      exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 (dynOutRows_props le_rfl R
        hR).2.1)).trans
        (by omega)
    · have hP : P.UsesOnly {i | i < P.varBound} := fun t ht i hi => PolyList.lt_varBound ht hi
      have ha := arithRow_props (n := P.varBound + siteMainOverhead) le_rfl hP hdeg
      exact ((degree_pow_le _ 2).trans (Nat.mul_le_mul_left 2 ha.2.1)).trans (by omega)
    · rw [PolyList.degree_le_iff]
      intro t ht; simp only [List.mem_singleton] at ht; subst ht; simp

/-! ### Exact evaluation of `clearedDPoly` and `arithRow` -/

/-- Evaluate the cleared input polynomial when the common step is nonzero. -/
theorem eval_clearedDPoly {g : ℕ} {P : PolyList ℕ} (hdeg : P.degree ≤ g)
    (x : ℕ × ℕ → ℝ) (hh : x (scalarVar idxHstar) ≠ 0) :
    (clearedDPoly g P).eval x =
      (x (scalarVar idxHstar)) ^ g *
        P.eval fun i => 1 + (connPoly (coreB outPortX0) (outLabel i)).eval x /
          x (scalarVar idxHstar) := by
  set h := x (scalarVar idxHstar)
  have hmono : ∀ m : List ℕ, m.length ≤ g →
      (clearedMonomial g m).eval x =
        h ^ g * (m.map fun i => 1 + (connPoly (coreB outPortX0) (outLabel i)).eval x / h).prod := by
    intro m hm
    unfold clearedMonomial
    simp only [eval_mul, eval_pow, eval_sVar, eval_prod, List.map_map,
      Function.comp_def, eval_append]
    have hprod : (m.map fun i => h + (connPoly (coreB outPortX0) (outLabel i)).eval x).prod =
        h ^ m.length * (m.map fun i =>
          1 + (connPoly (coreB outPortX0) (outLabel i)).eval x / h).prod := by
      induction m with
      | nil => simp
      | cons a as ih =>
        have hih := ih (by simp at hm; omega)
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        rw [hih]
        have hfac : h + (connPoly (coreB outPortX0) (outLabel a)).eval x =
            h * (1 + (connPoly (coreB outPortX0) (outLabel a)).eval x / h) := by
          field_simp [hh]
        rw [hfac]; ring
    rw [hprod, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  unfold clearedDPoly
  rw [eval_sum, List.map_map, PolyList.eval]
  have hmul : ∀ (L : List (ℤ × List ℕ)), (∀ t ∈ L, t.2.length ≤ g) →
      (L.map ((fun p => p.eval x) ∘ fun t => PolyList.smul t.1 (clearedMonomial g t.2))).sum =
      h ^ g * (L.map fun t => (t.1 : ℝ) * (t.2.map fun i =>
        1 + (connPoly (coreB outPortX0) (outLabel i)).eval x / h).prod).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons t ts ih =>
      have hih := ih fun u hu => hL u (.tail _ hu)
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [eval_smul, hmono t.2 (hL t (.head _)), hih]; ring
  exact hmul P fun t ht => PolyList.degree_le_iff.1 hdeg t ht

end Percolation.SiteMain
