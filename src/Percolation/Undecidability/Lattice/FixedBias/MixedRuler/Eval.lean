/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.ListPieces
public import Percolation.Tools.NumberTheory.Checksum
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Defs

/-!
# Evaluation with a common mixed difference

Outline: `GUIDE.md` §10.17. The normalized expression is a sum of geometric and arithmetic
penalties minus a reward. Its prefactor is positive when the mixed difference is nonzero
and all kernel readings are positive. The cofactor identity clears each modulus.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

open Finset

/-- Arbitrarily many pairwise coprime odd moduli can be chosen above any threshold. -/
theorem exists_coprime_odd_moduli (b N₀ : ℕ) :
    ∃ l : List ℕ, l.length = b ∧
      (∀ i < b, Odd ((l[i]?).getD 3) ∧ 2 * max N₀ 1 + 1 ≤ (l[i]?).getD 3) ∧
      (∀ i < b, ∀ j < b, i ≠ j → Nat.Coprime ((l[i]?).getD 3) ((l[j]?).getD 3)) := by
  induction b with
  | zero => exact ⟨[], rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ b ih =>
    obtain ⟨l, hlen, hodd, hcop⟩ := ih
    set m : ℕ := 2 * max N₀ 1 * l.prod + 1
    have hlprod_pos : 1 ≤ l.prod := by
      apply List.one_le_prod
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hge := (hodd i (hi.trans_eq hlen)).2
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at hge
      omega
    have hcop_m : ∀ i < b, Nat.Coprime m ((l[i]?).getD 3) := by
      intro i hi
      have hi' : i < l.length := hi.trans_eq hlen.symm
      rw [List.getElem?_eq_getElem hi', Option.getD_some]
      have hdiv := (List.dvd_prod (List.getElem_mem hi')).trans (dvd_mul_left _ (2 * max N₀ 1))
      exact Nat.coprime_of_dvd' fun k _ hk hk' => (Nat.dvd_add_right (hk'.trans hdiv)).1 hk
    have hm_odd : Odd m := ⟨max N₀ 1 * l.prod, by simp only [m]; ring⟩
    have hm_ge : 2 * max N₀ 1 + 1 ≤ m := by
      have h1 : 2 * max N₀ 1 ≤ 2 * max N₀ 1 * l.prod := Nat.le_mul_of_pos_right _ hlprod_pos
      omega
    have hget_lt : ∀ i < b, ((l ++ [m])[i]?).getD 3 = (l[i]?).getD 3 := fun i hi => by
      have hi' : i < l.length := by omega
      rw [List.getElem?_append_left hi']
    have hget_last : ((l ++ [m])[b]?).getD 3 = m := by
      rw [List.getElem?_append_right (by omega : l.length ≤ b)]
      simp [hlen]
    refine ⟨l ++ [m], by simp [hlen], fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | rfl
      · rw [hget_lt i hilt]; exact hodd i hilt
      · rw [hget_last]; exact ⟨hm_odd, hm_ge⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
        · rw [hget_lt i hilt, hget_lt j hjlt]; exact hcop i hilt j hjlt hij
        · rw [hget_lt i hilt, hget_last]
          exact (hcop_m i hilt).symm
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
        · rw [hget_last, hget_lt j hjlt]
          exact hcop_m j hjlt
        · exact (hij rfl).elim

/-- The common modulus as a product over the variable indices. -/
theorem prodMod_eq_finset_prod (param : MixedRulerParam) (b : ℕ) :
    prodMod param b = ∏ i ∈ Finset.range b, modulus param i :=
  List.prod_map_range _ _

/-- The cofactor omits precisely the designated index. -/
theorem coMod_eq_prod_erase (param : MixedRulerParam) (b i : ℕ) :
    coMod param b i = ∏ j ∈ (Finset.range b).erase i, modulus param j := by
  rw [coMod, List.prod_map_range, Finset.prod_ite_eq_prod_erase]

/-- Clearing the denominator of one reading leaves its cofactor. -/
theorem prodMod_eq_mul_coMod (param : MixedRulerParam) {b i : ℕ} (hi : i < b) :
    prodMod param b = modulus param i * coMod param b i := by
  rw [prodMod_eq_finset_prod, coMod_eq_prod_erase, Finset.mul_prod_erase _ _ (mem_range.2 hi)]

/-- The product of positive moduli is positive. -/
theorem prodMod_pos (param : MixedRulerParam) (b : ℕ)
    (hpos : ∀ i < b, 0 < modulus param i) : 0 < prodMod param b := by
  rw [prodMod_eq_finset_prod]
  exact Finset.prod_pos fun i hi => hpos i (Finset.mem_range.1 hi)

/-- The common denominator is the mixed difference on the four anchors. -/
theorem eval_sPoly (μ : ℕ × ℕ → ℝ) :
    sPoly.eval μ = μ (0, 2) + μ (1, 3) - μ (0, 3) - μ (1, 2) := by
  simp [sPoly, PolyList.eval_sub, PolyList.eval_append, tAY, tBZ, tAZ, tBY]

/-- The numerator of a mark is the mixed difference based at that mark. -/
theorem eval_wPoly (i : ℕ) (μ : ℕ × ℕ → ℝ) :
    (wPoly i).eval μ = μ (3, 4 + i) - μ (2, 4 + i) - μ (0, 3) + μ (0, 2) := by
  simp [wPoly, PolyList.eval_sub, PolyList.eval_append, tXZ, tXY, tAZ, tAY]

/-- The product of the readings from the first anchor to all marks. -/
theorem eval_pPoly (b : ℕ) (μ : ℕ × ℕ → ℝ) :
    (pPoly b).eval μ = ∏ i ∈ Finset.range b, μ (0, 4 + i) := by
  rw [pPoly, PolyList.eval_prod, List.map_map]
  simp only [List.prod_map_range, Function.comp_def, tAX, PolyList.eval_var]

/-- The product of the readings from the second anchor to all marks. -/
theorem eval_p'Poly (b : ℕ) (μ : ℕ × ℕ → ℝ) :
    (p'Poly b).eval μ = ∏ i ∈ Finset.range b, μ (1, 4 + i) := by
  rw [p'Poly, PolyList.eval_prod, List.map_map]
  simp only [List.prod_map_range, Function.comp_def, tBX, PolyList.eval_var]

private theorem eval_xSumPoly (b : ℕ) (μ : ℕ × ℕ → ℝ) :
    (xSumPoly b).eval μ = ∑ i ∈ Finset.range b, (μ (2, 4 + i) - μ (0, 2)) ^ 4 := by
  rw [xSumPoly, PolyList.eval_flatMap, List.sum_map_range]
  exact sum_congr rfl fun i _ => by simp [tXY, tAY]

private theorem eval_argPoly (param : MixedRulerParam) {b i : ℕ} (hi : i < b)
    (hm_pos : 0 < modulus param i)
    (μ : ℕ × ℕ → ℝ) (hs : sPoly.eval μ ≠ 0) :
    (argPoly param b i).eval μ =
      (prodMod param b : ℝ) * sPoly.eval μ *
        (1 + ((wPoly i).eval μ / sPoly.eval μ - (halfMod param i : ℝ)) /
          (modulus param i : ℝ)) := by
  have hmi : (modulus param i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hprod : (prodMod param b : ℝ) = (modulus param i : ℝ) * (coMod param b i : ℝ) := by
    exact_mod_cast prodMod_eq_mul_coMod param hi
  rw [argPoly, PolyList.eval_append, PolyList.eval_smul, PolyList.eval_smul]
  push_cast [Nat.cast_sub (halfMod_le param i)]
  rw [hprod]
  field_simp [hs, hmi]
  ring

/-- Evaluation of the homogenized equation off the singular set. -/
private theorem eval_gHomPoly (param : MixedRulerParam) {b g : ℕ} {D : PolyList ℕ}
    (hD : D.UsesOnly {i | i < b}) (hg : D.degree ≤ g)
    (hm_pos : ∀ i < b, 0 < modulus param i)
    (μ : ℕ × ℕ → ℝ) (hs : sPoly.eval μ ≠ 0) :
    (gHomPoly param b g D).eval μ =
      sPoly.eval μ ^ max g 3 * (prodMod param b : ℝ) ^ g *
        D.eval fun i =>
          1 + ((wPoly i).eval μ / sPoly.eval μ - (halfMod param i : ℝ)) /
            (modulus param i : ℝ) := by
  set s := sPoly.eval μ
  set m : ℝ := (prodMod param b : ℝ)
  set l := max g 3
  set u : ℕ → ℝ := fun i =>
    1 + ((wPoly i).eval μ / s - (halfMod param i : ℝ)) / (modulus param i : ℝ)
  rw [gHomPoly, PolyList.eval_flatMap, PolyList.eval, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hlen_g : t.2.length ≤ g := PolyList.degree_le_iff.1 hg t ht
  have hlen_l : t.2.length ≤ l := hlen_g.trans (le_max_left g 3)
  simp only [PolyList.eval_smul, PolyList.eval_mul, PolyList.eval_pow, PolyList.eval_prod,
    List.map_map, Function.comp_def, Int.cast_mul, Nat.cast_pow]
  have hprod_map : (t.2.map fun i => (argPoly param b i).eval μ).prod =
      (m * s) ^ t.2.length * (t.2.map u).prod := by
    have hcongr : t.2.map (fun i => (argPoly param b i).eval μ) =
        t.2.map fun i => (m * s) * u i :=
      List.map_congr_left fun i hi => by
        have hib : i < b := hD t ht i hi
        exact eval_argPoly param hib (hm_pos i hib) μ hs
    rw [hcongr, List.prod_map_mul, List.map_const', List.prod_replicate]
  rw [hprod_map, mul_pow]
  have hs_exp : s ^ (l - t.2.length) * s ^ t.2.length = s ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hlen_l]
  have hm_exp : m ^ (g - t.2.length) * m ^ t.2.length = m ^ g := by
    rw [← pow_add, Nat.sub_add_cancel hlen_g]
  push_cast
  change ((t.1 : ℝ) * m ^ (g - t.2.length)) *
      (s ^ (l - t.2.length) * (m ^ t.2.length * s ^ t.2.length * (t.2.map u).prod)) = _
  calc ((t.1 : ℝ) * m ^ (g - t.2.length)) *
        (s ^ (l - t.2.length) * (m ^ t.2.length * s ^ t.2.length * (t.2.map u).prod))
      = (s ^ (l - t.2.length) * s ^ t.2.length) * (m ^ (g - t.2.length) * m ^ t.2.length) *
        ((t.1 : ℝ) * (t.2.map u).prod) := by ring
    _ = s ^ l * m ^ g * ((t.1 : ℝ) * (t.2.map u).prod) := by rw [hs_exp, hm_exp]

/-- Evaluation of the homogenized checksum off the singular set. -/
private theorem eval_jHomPoly (param : MixedRulerParam) {b : ℕ}
    (hm_pos : ∀ i < b, 0 < modulus param i) (μ : ℕ × ℕ → ℝ) (hs : sPoly.eval μ ≠ 0) :
    (jHomPoly param b).eval μ =
      2 * sPoly.eval μ * ((prodMod param b : ℝ) *
        ((∑ i ∈ Finset.range b,
          ((wPoly i).eval μ / sPoly.eval μ - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
          (1 / 2 + (μ (0, 3) - μ (0, 2)) / sPoly.eval μ))) := by
  set s := sPoly.eval μ
  set m : ℝ := (prodMod param b : ℝ)
  rw [jHomPoly, PolyList.eval_sub, PolyList.eval_flatMap, PolyList.eval_smul, PolyList.eval_append,
    PolyList.eval_smul, PolyList.eval_sub, tAZ, tAY, PolyList.eval_var, PolyList.eval_var]
  rw [List.sum_map_range]
  have hsum : (∑ i ∈ Finset.range b,
      (((wPoly i).sub (sPoly.smul (halfMod param i : ℤ))).smul
        ((2 * coMod param b i : ℕ) : ℤ)).eval μ) =
      2 * s * m * ∑ i ∈ Finset.range b,
        ((wPoly i).eval μ / s - (halfMod param i : ℝ)) / (modulus param i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hib := Finset.mem_range.1 hi
    have hmi : (modulus param i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos i hib).ne'
    have hprod : m = (modulus param i : ℝ) * (coMod param b i : ℝ) := by
      simp only [m]; exact_mod_cast prodMod_eq_mul_coMod param hib
    simp only [PolyList.eval_smul, PolyList.eval_sub]
    push_cast
    rw [hprod]
    change (2 * (coMod param b i : ℝ)) * ((wPoly i).eval μ - (halfMod param i : ℝ) * s) = _
    field_simp [hs, hmi]
  rw [hsum]
  push_cast
  change 2 * s * m * _ - m * (s + 2 * (μ (0, 3) - μ (0, 2))) =
    2 * s * (m * (_ - (1 / 2 + (μ (0, 3) - μ (0, 2)) / s)))
  field_simp [hs]

/-- Collect the terms after clearing the mixed difference and the rational coefficients.
Here `S` stands for the common even power of the mixed difference. -/
private theorem collect_penalties {qD rD a s Q : ℝ} (hqD : qD ≠ 0) (hrD : rD ≠ 0)
    (ha : a ≠ 0) (hs : s ≠ 0) (hQ : Q ≠ 0) (qN rN M H S A B u v X G J P P' : ℝ) :
    rD * M ^ 2 * (Q * a ^ 2 * S * ((qD * A - qN) ^ 2 + (qD * B - qN) ^ 2)) +
      qD ^ 2 * rD * M ^ 2 * (Q * a ^ 2 * S * a ^ 2) +
      qD ^ 2 * rD * M ^ 2 * H ^ 16 * (S * s ^ 2) +
      (qD ^ 2 * rD * M ^ 2 * (Q * (S / s ^ 6) * (a ^ 8 * u ^ 8 + a ^ 8 * v ^ 8)) +
       qD ^ 2 * rD * M ^ 2 * (Q * (S / s ^ 2) * (a ^ 4 * X))) +
      (4 * (qD ^ 2 * rD) * (Q * a ^ 2 * (S * G ^ 2)) +
       qD ^ 2 * rD * (Q * a ^ 2 * (S / s ^ 2) * (2 * s * J) ^ 2) +
       -(qD ^ 2) * (a ^ 2 * S * (rD * P' - rN * P))) =
    qD ^ 2 * rD * Q * a ^ 2 * S *
      (M ^ 2 * ((A - qN / qD) ^ 2 + (B - qN / qD) ^ 2 + a ^ 2 + H ^ 16 * (s / a) ^ 2 / Q +
        (u ^ 8 + v ^ 8) / (s / a) ^ 6 + X / (s / a) ^ 2) +
        4 * G ^ 2 + 4 * J ^ 2 - (P' - rN / rD * P) / Q) := by
  field_simp
  ring

/-- Evaluation away from the singular case. After division by the positive prefactor,
the two arithmetic tests are the squared equation residual and the squared checksum. -/
theorem eval_mixedRulerPoly_eq (param : MixedRulerParam) {b g : ℕ} {D : PolyList ℕ}
    (hD : D.UsesOnly {i | i < b}) (hg : D.degree ≤ g)
    (hm_pos : ∀ i < b, 0 < modulus param i)
    {μ : ℕ × ℕ → ℝ} (ha_pos : 0 < μ (0, 2)) (hQ_pos : 0 < (qPoly b).eval μ)
    (hs : sPoly.eval μ ≠ 0) :
    let a := μ (0, 2)
    let s := sPoly.eval μ
    let h := s / a
    let du := μ (0, 3) / a - 1
    let dv := μ (1, 2) / a - 1
    let P := (pPoly b).eval μ
    let P' := (p'Poly b).eval μ
    let Q := P + P'
    let r : ℕ → ℝ := fun i => (wPoly i).eval μ / s
    let r0 : ℝ := 1 / 2 + (μ (0, 3) - a) / s
    let Gval : ℝ := (prodMod param b : ℝ) ^ g *
      D.eval fun i => 1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)
    let Jval : ℝ := (prodMod param b : ℝ) *
      ((∑ i ∈ Finset.range b, (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0)
    let Lval : ℝ := (μ (0, 1) - (param.unitApprox : ℝ)) ^ 2 +
      (μ (2, 3) - (param.unitApprox : ℝ)) ^ 2 + a ^ 2 +
      (heightBound param b g D : ℝ) ^ 16 * h ^ 2 / Q +
      (du ^ 8 + dv ^ 8) / h ^ 6 +
      (∑ i ∈ Finset.range b, (μ (2, 4 + i) / a - 1) ^ 4) / h ^ 2
    (mixedRulerPoly param b g D).eval μ =
      ((param.unitApprox.den : ℝ) ^ 2 * (param.signThresh.den : ℝ)) * Q * a ^ 2 *
        s ^ (2 * max g 3) *
        ((param.penalty : ℝ) ^ 2 * Lval + 4 * Gval ^ 2 + 4 * Jval ^ 2 -
          (P' - (param.signThresh : ℝ) * P) / Q) := by
  intro a s h du dv P P' Q r r0 Gval Jval Lval
  set l := max g 3
  have hl3 : 3 ≤ l := le_max_right g 3
  have hqD : (param.unitApprox.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 param.unitApprox.den_nz
  have hrD : (param.signThresh.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 param.signThresh.den_nz
  have hQ_ne : Q ≠ 0 := by
    have : Q = (qPoly b).eval μ := by simp [Q, P, P', qPoly, PolyList.eval_append]
    rw [this]; exact hQ_pos.ne'
  have hq_eq : (param.unitApprox : ℝ) = (param.unitApprox.num : ℝ) / (param.unitApprox.den : ℝ) :=
    Rat.cast_def param.unitApprox
  have hr_eq : (param.signThresh : ℝ) = (param.signThresh.num : ℝ) / (param.signThresh.den : ℝ) :=
    Rat.cast_def param.signThresh
  have hG_eq : (gHomPoly param b g D).eval μ = s ^ l * Gval := by
    rw [eval_gHomPoly param hD hg hm_pos μ hs]
    simp only [Gval, r, s, l, mul_assoc]
  have hJ_eq : (jHomPoly param b).eval μ = 2 * s * Jval := by
    rw [eval_jHomPoly param hm_pos μ hs]
  have hxS_eq : (xSumPoly b).eval μ =
      a ^ 4 * ∑ i ∈ Finset.range b, (μ (2, 4 + i) / a - 1) ^ 4 := by
    rw [eval_xSumPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (μ (2, 4 + i) - a) ^ 4
        = (a * (μ (2, 4 + i) / a - 1)) ^ 4 := by
          rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one]
      _ = a ^ 4 * (μ (2, 4 + i) / a - 1) ^ 4 := mul_pow _ _ _
  have hQ_eq : (qPoly b).eval μ = Q := by simp [Q, P, P', qPoly, PolyList.eval_append]
  have hs6 : s ^ (2 * l - 6) * s ^ 6 = s ^ (2 * l) := by rw [← pow_add]; congr 1; omega
  have hs2 : s ^ (2 * l - 2) * s ^ 2 = s ^ (2 * l) := by rw [← pow_add]; congr 1; omega
  have hpow (x : ℝ) : (x - μ (0, 2)) ^ 8 = a ^ 8 * (x / a - 1) ^ 8 := by
    rw [← mul_pow, mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one]
  have hdu8 : (μ (0, 3) - μ (0, 2)) ^ 8 = a ^ 8 * du ^ 8 := hpow _
  have hdv8 : (μ (1, 2) - μ (0, 2)) ^ 8 = a ^ 8 * dv ^ 8 := hpow _
  have hs6_eq : sPoly.eval μ ^ (2 * max g 3 - 6) = s ^ (2 * l) / s ^ 6 :=
    eq_div_of_mul_eq (pow_ne_zero 6 hs) hs6
  have hs2_eq : sPoly.eval μ ^ (2 * max g 3 - 2) = s ^ (2 * l) / s ^ 2 :=
    eq_div_of_mul_eq (pow_ne_zero 2 hs) hs2
  have hs_p2 : sPoly.eval μ ^ (2 * max g 3 + 2) = s ^ (2 * l) * s ^ 2 := pow_add s (2 * l) 2
  have hs2l_eq : sPoly.eval μ ^ (2 * max g 3) = s ^ (2 * l) := rfl
  have hg2 : (s ^ l * Gval) ^ 2 = s ^ (2 * l) * Gval ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm l 2]
  unfold mixedRulerPoly anchorPenalty ratioPenalty arithmeticReward
  dsimp only
  simp only [PolyList.eval_append, PolyList.eval_smul, PolyList.eval_mul, PolyList.eval_pow,
    PolyList.eval_sub, PolyList.eval_const, tAB, tYZ, tAY, tAZ, tBY, PolyList.eval_var,
    hQ_eq, hG_eq, hJ_eq, hxS_eq, hdu8, hdv8, hs6_eq, hs2_eq, hs_p2, hs2l_eq, hg2]
  push_cast
  simp only [Lval, hq_eq, hr_eq, h]
  exact collect_penalties hqD hrD ha_pos.ne' hs hQ_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Positivity of the factor cleared in the normalized polynomial evaluation. -/
theorem prefactor_pos (param : MixedRulerParam) (g : ℕ) {b : ℕ} {μ : ℕ × ℕ → ℝ}
    (ha : 0 < μ (0, 2)) (hQ : 0 < (qPoly b).eval μ) (hs : sPoly.eval μ ≠ 0) :
    0 < ((param.unitApprox.den : ℝ) ^ 2 * (param.signThresh.den : ℝ)) *
      ((pPoly b).eval μ + (p'Poly b).eval μ) * μ (0, 2) ^ 2 * sPoly.eval μ ^ (2 * max g 3) := by
  have hqD : (0 : ℝ) < param.unitApprox.den := Nat.cast_pos.2 param.unitApprox.pos
  have hrD : (0 : ℝ) < param.signThresh.den := Nat.cast_pos.2 param.signThresh.pos
  rw [qPoly, PolyList.eval_append] at hQ
  rw [pow_mul]
  exact mul_pos (by positivity) (pow_pos (sq_pos_of_ne_zero hs) _)

end Percolation.Lattice.MixedRuler
