/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Compiler.Gates

/-!
# Support, degree and Lipschitz bounds for the gates

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (UsesOnly coeffSum_append coeffSum_const coeffSum_mul coeffSum_pow
  coeffSum_smul coeffSum_sub degree_append degree_const degree_mul_le degree_pow_le degree_smul
    degree_sub usesOnly_const usesOnly_var)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Strict DAG ordering, degree, and Lipschitz bounds for the `2016` scalar gates -/

/-- Predicate that every variable appearing in `P` is `scalarVar j` with `j < bound`. -/
def UsesScalarsBelow (bound : ℕ) (P : PolyList (ℕ × ℕ)) : Prop :=
  P.UsesOnly {a | ∃ j < bound, a = scalarVar j}

/-- A scalar variable only reads the indicated scalar. -/
theorem usesScalarsBelow_sVar {b j : ℕ} (hj : j < b) : UsesScalarsBelow b (sVar j) :=
  usesOnly_var ⟨j, hj, rfl⟩

/-- A polynomial in allocated scalars fits the terminal budget. -/
theorem usesLabels_of_usesScalarsBelow {n b : ℕ} (hb : b ≤ siteMainUsedScalars)
    (hn : siteMainOverhead ≤ n) {p : PolyList (ℕ × ℕ)} (hp : UsesScalarsBelow b p) :
    UsesLabels n p := by
  intro t ht a ha
  obtain ⟨j, hj, rfl⟩ := hp t ht a ha
  unfold scalarVar scalarRoot scalarLeaf
  have hlt := scalarLeaf_lt_overhead_of_lt_used (hj.trans_le hb)
  unfold scalarLeaf at hlt
  exact ⟨by omega, by omega⟩

private lemma gate_const_props (m : ℕ) (c₁ c₂ : ℤ) :
    UsesScalarsBelow m (PolyList.const c₁) ∧ UsesScalarsBelow m (PolyList.const c₂) ∧
    (PolyList.const (σ := ℕ × ℕ) c₁).degree ≤ 1 ∧ (PolyList.const (σ := ℕ × ℕ) c₂).degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) c₁).degree * (PolyList.const (σ := ℕ × ℕ) c₁).coeffSum +
      (PolyList.const (σ := ℕ × ℕ) c₂).degree * (PolyList.const (σ := ℕ × ℕ) c₂).coeffSum ≤ 20000 :=
  ⟨usesOnly_const _, usesOnly_const _,
    by simp only [degree_const]; omega, by simp only [degree_const]; omega,
    by simp only [degree_const, zero_mul, zero_add]; omega⟩

private lemma gate_sVar_props {m j : ℕ} (c : ℤ) (hj : j < m) :
    UsesScalarsBelow m (PolyList.const c) ∧ UsesScalarsBelow m (sVar j) ∧
    (PolyList.const (σ := ℕ × ℕ) c).degree ≤ 1 ∧ (sVar j).degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) c).degree * (PolyList.const (σ := ℕ × ℕ) c).coeffSum +
      (sVar j).degree * (sVar j).coeffSum ≤ 20000 :=
  ⟨usesOnly_const _, usesScalarsBelow_sVar hj,
    by simp only [degree_const]; omega, by simp only [degree_sVar]; omega,
    by simp only [degree_const, degree_sVar, coeffSum_sVar, zero_mul, zero_add, mul_one]; omega⟩

private lemma gate_oneSub_props {m j : ℕ} (hj : j < m) :
    UsesScalarsBelow m (PolyList.const 1) ∧ UsesScalarsBelow m (PolyList.sub (PolyList.const
      1) (sVar j)) ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree ≤ 1 ∧ (PolyList.sub (PolyList.const 1) (sVar
      j)).degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree * (PolyList.const (σ := ℕ × ℕ) 1).coeffSum +
      (PolyList.sub (PolyList.const 1) (sVar j)).degree * (PolyList.sub (PolyList.const 1) (sVar
        j)).coeffSum ≤ 20000 := by
  have hd : (PolyList.sub (PolyList.const 1) (sVar j)).degree ≤ 1 :=
    (degree_sub _ _).trans_le (max_le (by simp only [degree_const]; omega) (degree_sVar _).le)
  have hc : (PolyList.sub (PolyList.const 1) (sVar j)).coeffSum = 2 := by
    simp only [coeffSum_sub, coeffSum_const, coeffSum_sVar, Int.natAbs_one]
  refine ⟨usesOnly_const _, UsesOnly.sub (usesOnly_const _)
    (usesScalarsBelow_sVar hj), by simp only [degree_const]; omega, hd.trans (by omega), ?_⟩
  simp only [degree_const, zero_mul, zero_add, hc]; omega

private lemma gate_mul_props {m i j : ℕ} (hi : i < m) (hj : j < m) :
    UsesScalarsBelow m (PolyList.const 1) ∧ UsesScalarsBelow m (PolyList.mul (sVar i) (sVar j)) ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree ≤ 1 ∧ (PolyList.mul (sVar i) (sVar j)).degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree * (PolyList.const (σ := ℕ × ℕ) 1).coeffSum +
      (PolyList.mul (sVar i) (sVar j)).degree * (PolyList.mul (sVar i) (sVar j)).coeffSum ≤
        20000 := by
  have hd : (PolyList.mul (sVar i) (sVar j)).degree ≤ 2 :=
    (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le (degree_sVar _).le)
  have hc : (PolyList.mul (sVar i) (sVar j)).coeffSum = 1 := by
    simp only [coeffSum_mul, coeffSum_sVar, mul_one]
  refine ⟨usesOnly_const _,
    UsesOnly.mul (usesScalarsBelow_sVar hi) (usesScalarsBelow_sVar hj),
    by simp only [degree_const]; omega, hd, ?_⟩
  simp only [degree_const, zero_mul, zero_add, hc]; omega

private lemma gate_quad_props {m i j : ℕ} {c : ℕ} (hc : c ≤ 55) (hi : i < m) (hj : j < m) :
    let r := PolyList.sub (PolyList.smul (c : ℤ) (sVar i)) (PolyList.smul (2 * (c : ℤ) ^ 2)
        (PolyList.mul (sVar i) (sVar j)))
    UsesScalarsBelow m (PolyList.const 1) ∧ UsesScalarsBelow m r ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree ≤ 1 ∧ r.degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree * (PolyList.const (σ := ℕ × ℕ) 1).coeffSum + r.degree *
      r.coeffSum ≤ 20000 := by
  dsimp only
  have hdeg : (PolyList.sub (PolyList.smul (c : ℤ) (sVar i))
      (PolyList.smul (2 * (c : ℤ) ^ 2) (PolyList.mul (sVar i) (sVar j)))).degree ≤ 2 :=
    (degree_sub _ _).trans_le (max_le
      (((degree_smul _ _).trans_le (degree_sVar _).le).trans (by omega))
      ((degree_smul _ _).trans_le ((degree_mul_le _ _).trans
        (Nat.add_le_add (degree_sVar _).le (degree_sVar _).le))))
  refine ⟨usesOnly_const _,
    UsesOnly.sub (UsesOnly.smul (usesScalarsBelow_sVar hi) _)
      (UsesOnly.smul (UsesOnly.mul (usesScalarsBelow_sVar hi)
        (usesScalarsBelow_sVar hj)) _),
    by simp only [degree_const]; omega, hdeg, ?_⟩
  simp only [degree_const, zero_mul, zero_add, coeffSum_sub, coeffSum_smul, coeffSum_mul,
    coeffSum_sVar, mul_one]
  have h1 : (c : ℤ).natAbs = c := Int.natAbs_natCast c
  have h2 : (2 * (c : ℤ) ^ 2).natAbs = 2 * c * c := by
    rw [show (2 * (c : ℤ) ^ 2) = ((2 * c * c : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  rw [h1, h2]
  have hcs : c + 2 * c * c ≤ 6200 := by nlinarith
  exact (Nat.mul_le_mul hdeg hcs).trans (by omega)

private lemma gate_optY_props {m i j : ℕ} (hi : i < m) (hj : j < m) :
    let l := ((PolyList.const 1) ++ (sVar i))
    UsesScalarsBelow m l ∧ UsesScalarsBelow m (sVar j) ∧
    l.degree ≤ 1 ∧ (sVar j).degree ≤ 2 ∧
    l.degree * l.coeffSum + (sVar j).degree * (sVar j).coeffSum ≤ 20000 := by
  dsimp only
  have hdl : (((PolyList.const 1) ++ (sVar i))).degree ≤ 1 :=
    (degree_append _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le 1))
      (degree_sVar _).le)
  refine ⟨UsesOnly.append (usesOnly_const _) (usesScalarsBelow_sVar hi),
    usesScalarsBelow_sVar hj, hdl, by simp only [degree_sVar]; omega, ?_⟩
  simp only [coeffSum_append, coeffSum_const, coeffSum_sVar, degree_sVar, mul_one, Int.natAbs_one]
  omega

private lemma gate_lagPrefix_props {m i j c : ℕ} (hc : c ≤ 55) (hi : i < m) (hj : j < m) :
    let r := PolyList.mul (sVar i) (PolyList.sub (PolyList.const 1) (PolyList.smul (c
        : ℤ) (sVar j)))
    UsesScalarsBelow m (PolyList.const 1) ∧ UsesScalarsBelow m r ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree ≤ 1 ∧ r.degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree * (PolyList.const (σ := ℕ × ℕ) 1).coeffSum + r.degree *
      r.coeffSum ≤ 20000 := by
  dsimp only
  have hdr : (PolyList.mul (sVar i) (PolyList.sub (PolyList.const 1) (PolyList.smul (c : ℤ) (sVar
      j)))).degree ≤ 2 :=
    (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
      ((degree_sub _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le 1))
        ((degree_smul _ _).trans_le (degree_sVar _).le))))
  refine ⟨usesOnly_const _,
    UsesOnly.mul (usesScalarsBelow_sVar hi)
      (UsesOnly.sub (usesOnly_const _)
        (UsesOnly.smul (usesScalarsBelow_sVar hj) _)),
    by simp only [degree_const]; omega, hdr, ?_⟩
  simp only [degree_const, zero_add, coeffSum_mul, coeffSum_sVar, one_mul,
    coeffSum_sub, coeffSum_const, coeffSum_smul, mul_one, Int.natAbs_natCast, Int.natAbs_one]
  exact (Nat.mul_le_mul hdr (show 1 + c ≤ 60 by omega)).trans (by omega)

private lemma gate_lagProd_props {m i j c : ℕ} (hc : c ≤ 55) (hi : i < m) (hj : j < m) :
    let l := PolyList.sub (PolyList.const 1) (PolyList.smul (c : ℤ) (sVar i))
    UsesScalarsBelow m l ∧ UsesScalarsBelow m (sVar j) ∧
    l.degree ≤ 1 ∧ (sVar j).degree ≤ 2 ∧
    l.degree * l.coeffSum + (sVar j).degree * (sVar j).coeffSum ≤ 20000 := by
  dsimp only
  have hdl : (PolyList.sub (PolyList.const 1) (PolyList.smul (c : ℤ) (sVar i))).degree ≤ 1 :=
    (degree_sub _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le 1))
      ((degree_smul _ _).trans_le (degree_sVar _).le))
  refine ⟨UsesOnly.sub (usesOnly_const _)
      (UsesOnly.smul (usesScalarsBelow_sVar hi) _),
    usesScalarsBelow_sVar hj, hdl, by simp only [degree_sVar]; omega, ?_⟩
  simp only [coeffSum_sub, coeffSum_const, coeffSum_smul, coeffSum_sVar, degree_sVar,
    mul_one, Int.natAbs_natCast, Int.natAbs_one]
  exact (Nat.add_le_add (Nat.mul_le_mul hdl (show 1 + c ≤ 60 by omega)) le_rfl).trans (by omega)

private lemma gate_lagBHalf_props {m i j : ℕ} (hi : i < m) (hj : j < m) :
    let r := PolyList.mul (sVar i) (((PolyList.const 1) ++ (sVar j)))
    UsesScalarsBelow m (PolyList.const 1) ∧ UsesScalarsBelow m r ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree ≤ 1 ∧ r.degree ≤ 2 ∧
    (PolyList.const (σ := ℕ × ℕ) 1).degree * (PolyList.const (σ := ℕ × ℕ) 1).coeffSum + r.degree *
      r.coeffSum ≤ 20000 := by
  dsimp only
  have hdr : (PolyList.mul (sVar i) (((PolyList.const 1) ++ (sVar j)))).degree ≤ 2 :=
    (degree_mul_le _ _).trans (Nat.add_le_add (degree_sVar _).le
      ((degree_append _ _).trans_le (max_le ((degree_const _).trans_le (Nat.zero_le 1))
        (degree_sVar _).le)))
  refine ⟨usesOnly_const _,
    UsesOnly.mul (usesScalarsBelow_sVar hi)
      (UsesOnly.append (usesOnly_const _) (usesScalarsBelow_sVar hj)),
    by simp only [degree_const]; omega, hdr, ?_⟩
  simp only [degree_const, zero_mul, zero_add, coeffSum_mul, coeffSum_sVar, one_mul,
    coeffSum_append, coeffSum_const, Int.natAbs_one]
  exact (Nat.mul_le_mul hdr le_rfl).trans (by omega)

private theorem fixedGateSpec_props_lo (k : Fin siteMainNumGates) (hm : k.val + 2 < 530) :
    let (l, r) := fixedGateSpec k
    UsesScalarsBelow (k.val + 2) l ∧ UsesScalarsBelow (k.val + 2) r ∧
    l.degree ≤ 1 ∧ r.degree ≤ 2 ∧ l.degree * l.coeffSum + r.degree * r.coeffSum ≤ 20000 := by
  unfold fixedGateSpec; dsimp only
  by_cases h1 : k.val + 2 < 26
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k.val + 2 < 4
    · simp only [h2, ↓reduceIte]; exact gate_const_props _ _ _
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k.val + 2 = 4
      · simp only [h3, ↓reduceIte]
        exact gate_mul_props (by unfold idxUg; omega) (by unfold idxUg; omega)
      · simp only [h3, ↓reduceIte]; exact gate_mul_props (by omega) (by omega)
  simp only [h1, ↓reduceIte]
  by_cases h2 : k.val + 2 = 26
  · simp only [h2, ↓reduceIte]
    exact gate_mul_props (by unfold idxA idxSq; omega) (by unfold idxA idxSq; omega)
  simp only [h2, ↓reduceIte]
  by_cases h3 : k.val + 2 = 27
  · simp only [h3, ↓reduceIte]
    exact gate_mul_props (by unfold idxT; omega) (by unfold idxS; omega)
  simp only [h3, ↓reduceIte]
  by_cases h4 : k.val + 2 = 28
  · simp only [h4, ↓reduceIte]; exact gate_const_props _ _ _
  simp only [h4, ↓reduceIte]
  by_cases h5 : k.val + 2 < 45
  · simp only [h5, ↓reduceIte]
    exact gate_mul_props (by unfold idxSPow idxS; split_ifs <;> omega) (by unfold idxS; omega)
  simp only [h5, ↓reduceIte]
  by_cases h6 : k.val + 2 < 72
  · simp only [h6, ↓reduceIte]
    exact gate_mul_props (by unfold idxAPow2 idxA idxSq idxT; split_ifs <;> omega)
      (by unfold idxAPow2 idxA idxSq idxT; split_ifs <;> omega)
  simp only [h6, ↓reduceIte]
  by_cases h7 : k.val + 2 = 72
  · simp only [h7, ↓reduceIte]
    exact gate_mul_props (by unfold idxTg; omega) (by unfold idxAPow2 idxA idxSq idxT; simp)
  simp only [h7, ↓reduceIte]
  by_cases h8 : k.val + 2 < 465
  · simp only [h8, ↓reduceDIte]
    by_cases hb : (k.val + 2 - 73) % 28 = 0
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact gate_sVar_props 1 (by unfold idxA idxSq; omega)
      · exact gate_const_props _ _ _
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact gate_mul_props (by unfold idxAExpStep; omega)
          (by unfold idxAPow2 idxA idxSq idxT; split_ifs <;> omega)
      · exact gate_sVar_props 1 (by unfold idxAExpStep; omega)
  simp only [h8, ↓reduceDIte]
  by_cases h9 : k.val + 2 < 473
  · simp only [h9, ↓reduceIte]
    exact gate_mul_props (by unfold idxTg; omega) (by unfold idxAExp idxAExpStep; omega)
  simp only [h9, ↓reduceIte]
  by_cases h10 : k.val + 2 = 473
  · simp only [h10, ↓reduceIte]
    exact gate_mul_props (by unfold idxScaleE; omega)
      (by unfold idxQStar idxAExp idxAExpStep; omega)
  simp only [h10, ↓reduceIte]
  by_cases h11 : k.val + 2 < 511
  · simp only [h11, ↓reduceIte]
    by_cases hd : k.val + 2 - 474 = 0
    · simp only [hd, ↓reduceIte]
      exact gate_mul_props (by unfold idxTg; omega) (by unfold idxAExp idxAExpStep; omega)
    · simp only [hd, ↓reduceIte]
      exact gate_mul_props (by unfold idxCutScale; omega) (by unfold idxA idxSq; omega)
  simp only [h11, ↓reduceIte]
  by_cases h12 : k.val + 2 < 527
  · simp only [h12, ↓reduceIte]
    by_cases ht : k.val + 2 - 511 = 0
    · simp only [ht, ↓reduceIte]; exact gate_oneSub_props (by unfold idxT; omega)
    · simp only [ht, ↓reduceIte]
      exact gate_mul_props (by unfold idxOneMinusTPow; omega) (by unfold idxOneMinusTPow; omega)
  simp only [h12, ↓reduceIte, hm]
  exact gate_mul_props (by unfold idxCutScale; split_ifs <;> omega)
    (by unfold idxOneMinusTPow; omega)

private theorem fixedGateSpec_props_hi (k : Fin siteMainNumGates) (hm : ¬(k.val + 2 < 530)) :
    let (l, r) := fixedGateSpec k
    UsesScalarsBelow (k.val + 2) l ∧ UsesScalarsBelow (k.val + 2) r ∧
    l.degree ≤ 1 ∧ r.degree ≤ 2 ∧ l.degree * l.coeffSum + r.degree * r.coeffSum ≤ 20000 := by
  have hk := k.isLt; unfold siteMainNumGates at hk
  unfold fixedGateSpec; dsimp only
  have hlt : ¬(k.val + 2 < 26) ∧ k.val + 2 ≠ 26 ∧ k.val + 2 ≠ 27 ∧ k.val + 2 ≠ 28 ∧
      ¬(k.val + 2 < 45) ∧ ¬(k.val + 2 < 72) ∧ k.val + 2 ≠ 72 ∧ ¬(k.val + 2 < 465) ∧
      ¬(k.val + 2 < 473) ∧ k.val + 2 ≠ 473 ∧ ¬(k.val + 2 < 511) ∧ ¬(k.val + 2 < 527) ∧
      ¬(k.val + 2 < 530) := by omega
  simp only [hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1, hlt.2.2.2.2.2.1,
    hlt.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2.2.2.1,
    hlt.2.2.2.2.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2.2.2.2.2.1, hlt.2.2.2.2.2.2.2.2.2.2.2.2,
    ↓reduceIte, ↓reduceDIte]
  by_cases h1 : k.val + 2 < 566
  · simp only [h1, ↓reduceIte]
    by_cases ht : k.val + 2 - 530 = 0
    · simp only [ht, ↓reduceIte]; exact gate_oneSub_props
        (by unfold idxR idxAExp idxAExpStep; omega)
    · simp only [ht, ↓reduceIte]
      exact gate_mul_props (by unfold idxOneMinusRPow; omega) (by unfold idxOneMinusRPow; omega)
  simp only [h1, ↓reduceIte]
  by_cases h2 : k.val + 2 < 578
  · simp only [h2, ↓reduceIte]
    exact gate_mul_props (by unfold idxOneMinusRPow2 idxOneMinusRPow; split_ifs <;> omega)
      (by unfold idxOneMinusRPow2 idxOneMinusRPow; split_ifs <;> omega)
  simp only [h2, ↓reduceIte]
  by_cases h3 : k.val + 2 < 617
  · simp only [h3, ↓reduceDIte]
    by_cases hb : (k.val + 2 - 578) % 13 = 0
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact gate_sVar_props 1 (by unfold idxOneMinusRPow; omega)
      · exact gate_const_props _ _ _
    · simp only [hb, ↓reduceIte]
      split_ifs
      · exact gate_mul_props (by unfold idxOMRExpStep; omega)
          (by unfold idxOneMinusRPow2 idxOneMinusRPow; split_ifs; omega)
      · exact gate_sVar_props 1 (by unfold idxOMRExpStep; omega)
  simp only [h3, ↓reduceDIte]
  by_cases h4 : k.val + 2 < 654
  · simp only [h4, ↓reduceIte]
    by_cases ht : k.val + 2 - 617 = 0
    · simp only [ht, ↓reduceIte]; exact gate_sVar_props 1 (by unfold idxOMRExp idxOMRExpStep; omega)
    · simp only [ht, ↓reduceIte]
      exact gate_mul_props (by unfold idxOMRL; omega) (by unfold idxOneMinusRPow; omega)
  simp only [h4, ↓reduceIte]
  by_cases h5 : k.val + 2 < 691
  · simp only [h5, ↓reduceIte]
    by_cases ht : k.val + 2 - 654 = 0
    · simp only [ht, ↓reduceIte]; exact gate_sVar_props 1 (by unfold idxOMRExp idxOMRExpStep; omega)
    · simp only [ht, ↓reduceIte]
      exact gate_mul_props (by unfold idxOMRR; omega) (by unfold idxOneMinusRPow; omega)
  simp only [h5, ↓reduceIte]
  by_cases h6 : k.val + 2 = 691
  · simp only [h6, ↓reduceIte]
    exact gate_mul_props (by unfold idxScaleE; omega) (by unfold idxOMRExp idxOMRExpStep; omega)
  simp only [h6, ↓reduceIte]
  by_cases h7 : k.val + 2 = 692
  · simp only [h7, ↓reduceIte]
    exact gate_mul_props (by unfold idxScaleE; omega) (by unfold idxOMRExp idxOMRExpStep; omega)
  simp only [h7, ↓reduceIte]
  by_cases h8 : k.val + 2 < 698
  · simp only [h8, ↓reduceIte]
    split_ifs
    · exact gate_mul_props (by unfold idxRhsCubic; omega) (by unfold idxOneMinusTPow; omega)
    · exact gate_mul_props (by unfold idxRhsLinear; omega) (by unfold idxOneMinusTPow; omega)
    · exact gate_mul_props (by unfold idxRhsLinear; omega) (by unfold idxOneMinusTPow; omega)
    · exact gate_mul_props (by unfold idxRhsCubic; omega) (by unfold idxOneMinusTPow; omega)
    · exact gate_mul_props (by unfold idxRHSBase; omega) (by unfold idxT; omega)
  simp only [h8, ↓reduceIte]
  by_cases h9 : k.val + 2 < 753
  · simp only [h9, ↓reduceIte]
    exact gate_quad_props (by omega) (by unfold idxRSq idxAExp idxAExpStep; omega)
      (by unfold idxRSq idxAExp idxAExpStep; omega)
  simp only [h9, ↓reduceIte]
  by_cases h10 : k.val + 2 < 808
  · simp only [h10, ↓reduceIte]
    exact gate_quad_props (by omega) (by unfold idxR idxAExp idxAExpStep; omega)
      (by unfold idxRSq idxAExp idxAExpStep; omega)
  simp only [h10, ↓reduceIte]
  by_cases h11 : k.val + 2 < 863
  · simp only [h11, ↓reduceIte]
    exact gate_optY_props (by unfold idxLayerC; omega) (by unfold idxLayerOptNum; omega)
  simp only [h11, ↓reduceIte]
  by_cases h12 : k.val + 2 < 918
  · simp only [h12, ↓reduceIte]
    by_cases hj : k.val + 2 - 863 = 0
    · simp only [hj, ↓reduceIte]
      exact gate_oneSub_props (by unfold idxRSq idxAExp idxAExpStep; omega)
    · simp only [hj, ↓reduceIte]
      exact gate_lagPrefix_props (by omega) (by unfold idxLagPrefix; omega)
        (by unfold idxRSq idxAExp idxAExpStep; omega)
  simp only [h12, ↓reduceIte]
  by_cases h13 : k.val + 2 < 973
  · simp only [h13, ↓reduceIte]
    exact gate_lagProd_props (by omega) (by unfold idxRSq idxAExp idxAExpStep; omega)
      (by unfold idxLagPrefix; omega)
  simp only [h13, ↓reduceIte]
  by_cases ho : (k.val + 2 - 973) % 19 = 0
  · simp only [ho, ↓reduceIte]; exact gate_sVar_props 2 (by unfold idxLagProd; omega)
  · simp only [ho, ↓reduceIte]
    exact gate_lagBHalf_props (by unfold idxLagBHalf; omega) (by unfold idxLayerC; omega)

/-- Each gate reads earlier scalars and satisfies the degree and Lipschitz budgets. -/
theorem gateSpec_props (g : ℕ) (P : PolyList ℕ) (k : Fin siteMainNumGates) :
    let H : ℤ := 1 + (P.coeffSum : ℤ)
    let (l, r) := gateSpec g H k
    UsesScalarsBelow (k.val + 2) l ∧ UsesScalarsBelow (k.val + 2) r ∧
    l.degree ≤ 1 ∧ r.degree ≤ max 2 g ∧
    l.degree * l.coeffSum + r.degree * r.coeffSum ≤ siteMainLip g P := by
  have hlip20k : 20000 ≤ siteMainLip g P := by
    have hfac : 1 ≤ lagrangeFact54 := Nat.factorial_pos 54
    unfold siteMainLip; omega
  have hlipg : g ≤ siteMainLip g P := by
    have h2 : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by omega)
    have h1 : g ≤ (g + 1) * 2 ^ g * (1 + P.coeffSum) := by
      calc g ≤ (g + 1) * 1 * 1 := by omega
        _ ≤ (g + 1) * 2 ^ g * (1 + P.coeffSum) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) (by omega)
    unfold siteMainLip; omega
  unfold gateSpec
  dsimp only
  by_cases h0 : k.val = 0
  · rw [ite_eq_left h0]
    refine ⟨usesOnly_const _,
      UsesOnly.mul (usesScalarsBelow_sVar (by unfold idxS; omega))
        (usesScalarsBelow_sVar (by unfold idxX; omega)),
      by simp, (degree_mul_le _ _).trans (by simp), ?_⟩
    have hd : (PolyList.mul (sVar idxS) (sVar idxX)).degree ≤ 2 :=
      (degree_mul_le _ _).trans (by simp)
    simp only [degree_const, zero_mul, zero_add, coeffSum_mul, coeffSum_sVar, mul_one]
    exact hd.trans (by omega)
  · rw [ite_eq_right h0]
    by_cases h1 : k.val = 1
    · rw [ite_eq_left h1]
      refine ⟨usesOnly_const _,
        UsesOnly.pow (usesScalarsBelow_sVar (by unfold idxU0; omega)) g,
        by simp, (degree_pow_le _ _).trans (by simp), ?_⟩
      have hd : (PolyList.pow (sVar idxU0) g).degree ≤ g := (degree_pow_le _ _).trans (by simp)
      simp only [degree_const, zero_mul, zero_add, coeffSum_pow, coeffSum_sVar, one_pow, mul_one]
      exact hd.trans hlipg
    · rw [ite_eq_right h1]
      by_cases h26 : k.val = 26
      · rw [ite_eq_left h26]
        refine ⟨usesOnly_const _,
          UsesOnly.pow (usesScalarsBelow_sVar (by unfold idxT; omega)) g,
          by simp, (degree_pow_le _ _).trans (by simp), ?_⟩
        have hd : (PolyList.pow (sVar idxT) g).degree ≤ g := (degree_pow_le _ _).trans (by simp)
        simp only [degree_const, zero_mul, zero_add, coeffSum_pow, coeffSum_sVar, one_pow,
          mul_one]
        exact hd.trans hlipg
      · rw [ite_eq_right h26]
        have hfix := if hm : k.val + 2 < 530 then fixedGateSpec_props_lo k hm
          else fixedGateSpec_props_hi k hm
        exact ⟨hfix.1, hfix.2.1, hfix.2.2.1, hfix.2.2.2.1.trans (le_max_left _ _),
          hfix.2.2.2.2.trans hlip20k⟩

/-- DAG ordering in the exact shape required by `scaled_gate_propagation_le`. -/
theorem gateSpec_order (g : ℕ) (P : PolyList ℕ) (k : Fin siteMainNumGates) :
    (∀ t ∈ (gateSpec g (1 + (P.coeffSum : ℤ)) k).1, ∀ a ∈ t.2,
      (∀ i : Fin siteMainNumGates, a ≠ scalarVar (i.val + 2)) ∨
        ∃ i : Fin siteMainNumGates, i.val < k.val ∧ a = scalarVar (i.val + 2)) ∧
    (∀ t ∈ (gateSpec g (1 + (P.coeffSum : ℤ)) k).2, ∀ a ∈ t.2,
      (∀ i : Fin siteMainNumGates, a ≠ scalarVar (i.val + 2)) ∨
        ∃ i : Fin siteMainNumGates, i.val < k.val ∧ a = scalarVar (i.val + 2)) := by
  have hof : ∀ {p : PolyList (ℕ × ℕ)}, UsesScalarsBelow (k.val + 2) p →
      ∀ t ∈ p, ∀ a ∈ t.2,
        (∀ i : Fin siteMainNumGates, a ≠ scalarVar (i.val + 2)) ∨
          ∃ i : Fin siteMainNumGates, i.val < k.val ∧ a = scalarVar (i.val + 2) := by
    intro p hp t ht a ha
    obtain ⟨j, hj, rfl⟩ := hp t ht a ha
    by_cases hj2 : j < 2
    · left; intro i hEq
      have h2 := congrArg Prod.snd hEq; unfold scalarVar scalarLeaf at h2; omega
    · right
      refine ⟨⟨j - 2, by have := k.isLt; unfold siteMainNumGates at *; omega⟩,
        by dsimp only; omega, ?_⟩
      exact congrArg scalarVar (by dsimp only; omega)
  have hp := gateSpec_props g P k
  exact ⟨hof hp.1, hof hp.2.1⟩

/-- The degree of a gate equation is at most the larger of two and the input degree. -/
theorem gatePoly_degree_le (g : ℕ) (P : PolyList ℕ) (k : Fin siteMainNumGates) :
    (gatePoly g (1 + (P.coeffSum : ℤ)) k).degree ≤ max 2 g := by
  have hp := gateSpec_props g P k
  unfold gatePoly
  refine (degree_sub _ _).trans_le (max_le ?_ hp.2.2.2.1)
  exact ((degree_mul_le _ _).trans (Nat.add_le_add hp.2.2.1 (degree_sVar _).le)).trans
    (le_max_left 2 g)

end Percolation.SiteMain
