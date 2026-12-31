/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Scalars.Bounds

/-!
# Exact satisfaction of the gate equations

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (eval_append eval_const eval_mul eval_pow eval_smul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact satisfaction of all `2016` gate equations -/

private lemma nat_mod_pow2_step (E bit : ℕ) (_hb : 0 < bit) :
    E % 2 ^ (bit + 1) =
      if (E / 2 ^ bit) % 2 = 1 then E % 2 ^ bit + 2 ^ bit else E % 2 ^ bit := by
  have h1 := Nat.div_add_mod E (2 ^ bit)
  have h2 := Nat.div_add_mod (E / 2 ^ bit) 2
  have hp : 2 ^ (bit + 1) = 2 ^ bit * 2 := pow_succ 2 bit
  have hlt1 : E % 2 ^ bit < 2 ^ bit := Nat.mod_lt _ (by positivity)
  have hlt2 : (E / 2 ^ bit) % 2 < 2 := Nat.mod_lt _ zero_lt_two
  have heq : E = (2 ^ bit * 2) * (E / 2 ^ bit / 2) +
      (E % 2 ^ bit + 2 ^ bit * ((E / 2 ^ bit) % 2)) := by
    have : 2 ^ bit * (2 * (E / 2 ^ bit / 2) + (E / 2 ^ bit) % 2) + E % 2 ^ bit = E := by
      rw [h2]; exact h1
    linarith
  have hmod : E % 2 ^ (bit + 1) = E % 2 ^ bit + 2 ^ bit * ((E / 2 ^ bit) % 2) := by
    have hmul2 : 2 ^ bit * ((E / 2 ^ bit) % 2) ≤ 2 ^ bit :=
      (Nat.mul_le_mul_left _ (by omega : (E / 2 ^ bit) % 2 ≤ 1)).trans_eq (Nat.mul_one _)
    rw [hp]; conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  split_ifs with hbit
  · rw [hbit, mul_one]
  · have h0 : (E / 2 ^ bit) % 2 = 0 := by omega
    rw [h0, mul_zero, add_zero]

private theorem exactScalarEnv_gate_eq_scales {g : ℕ} {H : ℤ} (base : ℕ × ℕ → ℝ)
    (k : Fin siteMainNumGates) (hc : 72 < k.val + 2) (hm : k.val + 2 < 530) :
    (gateSpec g H k).1.eval (exactScalarEnv g H base) *
        exactScalarEnv g H base (scalarVar (k.val + 2)) =
      (gateSpec g H k).2.eval (exactScalarEnv g H base) := by
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  have hy : ∀ j < siteMainUsedScalars,
      exactScalarEnv g H base (scalarVar j) = exactScalarVal g H s x j :=
    fun j hj => exactScalarEnv_scalarVar g H base hj
  have h0 : k.val ≠ 0 := by omega
  have h1 : k.val ≠ 1 := by omega
  have h26 : k.val ≠ 26 := by omega
  simp only [gateSpec, h0, h1, h26, ↓reduceIte, fixedGateSpec,
    show ¬ k.val + 2 < 26 by omega, show k.val + 2 ≠ 26 by omega,
    show k.val + 2 ≠ 27 by omega, show k.val + 2 ≠ 28 by omega,
    show ¬ k.val + 2 < 45 by omega, show ¬ k.val + 2 < 72 by omega,
    show k.val + 2 ≠ 72 by omega]
  by_cases c10 : k.val + 2 < 465
  · simp only [c10, ↓reduceDIte]
    set w : Fin 14 := ⟨(k.val + 2 - 73) / 28, by omega⟩
    set bit := (k.val + 2 - 73) % 28
    have hbit_lt : bit < 28 := Nat.mod_lt _ (by omega)
    have hl := exactScalarVal_idxAExpStep g H s x w hbit_lt
    rw [show idxAExpStep w.val bit = k.val + 2 by unfold idxAExpStep; dsimp [w, bit]; omega] at hl
    by_cases c11 : bit = 0
    · simp only [c11, ↓reduceIte]
      by_cases c12 : aTargetExp w % 2 = 1
      · simp only [c12, ↓reduceIte, eval_const, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy idxA (by unfold idxA idxSq siteMainUsedScalars; omega), hl,
          exactScalarVal_idxA, c11, zero_add, pow_one, c12, pow_one]
      · simp only [c12, ↓reduceIte, eval_const, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega), hl, c11, zero_add, pow_one,
          show aTargetExp w % 2 = 0 by omega, pow_zero]
    · simp only [c11, ↓reduceIte]
      have hstep := nat_mod_pow2_step (aTargetExp w) bit (by omega)
      by_cases c13 : (aTargetExp w / 2 ^ bit) % 2 = 1
      · simp only [c13, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy (idxAExpStep w.val (bit -
            1)) (by unfold idxAExpStep siteMainUsedScalars; have := w.isLt; omega),
          hy (idxAPow2 bit) (by
            unfold idxAPow2 idxA idxT idxSq siteMainUsedScalars; split_ifs <;> omega),
          hl, exactScalarVal_idxAExpStep g H s x w (bit := bit - 1) (by omega),
          exactScalarVal_idxAPow2 g H s x (e := bit) (by omega),
          show bit - 1 + 1 = bit by omega, ← pow_add, hstep, ite_eq_left c13]
      · simp only [c13, ↓reduceIte, eval_const, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy (idxAExpStep w.val (bit -
            1)) (by unfold idxAExpStep siteMainUsedScalars; have := w.isLt; omega),
          hl, exactScalarVal_idxAExpStep g H s x w (bit := bit - 1) (by omega),
          show bit - 1 + 1 = bit by omega, hstep, ite_eq_right c13]
  simp only [c10, ↓reduceDIte]
  by_cases c14 : k.val + 2 < 473
  · simp only [c14, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxTg (by unfold idxTg siteMainUsedScalars; omega),
      hy (idxAExp (k.val + 2 - 465 + 5)) (by unfold idxAExp idxAExpStep siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxScaleE g H s x (i := k.val + 2 - 465) (by omega)
    rw [show idxScaleE (k.val + 2 - 465) = k.val + 2 by unfold idxScaleE; omega] at hl
    rw [hl, exactScalarVal_idxTg, exactScalarVal_idxAExp g H s x ⟨k.val + 2 - 465 + 5, by omega⟩]
  simp only [c14, ↓reduceIte]
  by_cases c15 : k.val + 2 = 473
  · rw [ite_eq_left c15]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxScaleE 6) (by unfold idxScaleE siteMainUsedScalars; omega),
      hy idxQStar (by unfold idxQStar idxAExp idxAExpStep siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxScaleQStar g H s x
    rw [show idxScaleQStar = k.val + 2 by unfold idxScaleQStar; omega] at hl
    rw [hl, exactScalarVal_idxQStar]
  simp only [c15, ↓reduceIte]
  by_cases c16 : k.val + 2 < 511
  · simp only [c16, ↓reduceIte]
    by_cases hd0 : k.val + 2 - 474 = 0
    · rw [ite_eq_left hd0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy idxTg (by unfold idxTg siteMainUsedScalars; omega),
        hy (idxAExp 13) (by unfold idxAExp idxAExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxCutScale g H s x (d := 0) (by omega)
      rw [show idxCutScale 0 = k.val + 2 by unfold idxCutScale; omega] at hl
      rw [hl, exactScalarVal_idxTg, exactScalarVal_idxAExp g H s x ⟨13, by omega⟩]; rfl
    · rw [ite_eq_right hd0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxCutScale (k.val + 2 - 474 - 1)) (by unfold idxCutScale siteMainUsedScalars; omega),
        hy idxA (by unfold idxA idxSq siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxCutScale g H s x (d := k.val + 2 - 474) (by omega)
      rw [show idxCutScale (k.val + 2 - 474) = k.val + 2 by unfold idxCutScale; omega] at hl
      rw [hl, exactScalarVal_idxCutScale g H s x (d := k.val + 2 - 474 - 1) (by omega),
        exactScalarVal_idxA, show siteMainM - 216037 + (k.val + 2 - 474) =
          (siteMainM - 216037 + (k.val + 2 - 474 - 1)) + 1 by omega,
        pow_succ (exactA g H s x) (siteMainM - 216037 + (k.val + 2 - 474 - 1)), mul_assoc]
  simp only [c16, ↓reduceIte]
  by_cases c18 : k.val + 2 < 527
  · simp only [c18, ↓reduceIte]
    by_cases ht0 : k.val + 2 - 511 = 0
    · rw [ite_eq_left ht0]; simp only [eval_const, eval_sub, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy idxT (by unfold idxT siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOneMinusTPow g H s x (k := 0) (by omega)
      rw [show idxOneMinusTPow 0 = k.val + 2 by unfold idxOneMinusTPow; omega] at hl
      rw [hl, exactScalarVal_idxT, pow_one]
    · rw [ite_eq_right ht0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOneMinusTPow (k.val + 2 - 511 -
          1)) (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
        hy (idxOneMinusTPow 0) (by unfold idxOneMinusTPow siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOneMinusTPow g H s x (k := k.val + 2 - 511) (by omega)
      rw [show idxOneMinusTPow (k.val + 2 - 511) = k.val + 2 by unfold idxOneMinusTPow; omega] at hl
      rw [hl, exactScalarVal_idxOneMinusTPow g H s x (k := k.val + 2 - 511 - 1) (by omega),
        exactScalarVal_idxOneMinusTPow g H s x (k := 0) (by omega), pow_one,
        show k.val + 2 - 511 + 1 = (k.val + 2 - 511 - 1 + 1) + 1 by omega,
        pow_succ (1 - (exactA g H s x) ^ 2)]
  · simp only [c18, hm, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy _ (by unfold idxCutScale siteMainUsedScalars; split_ifs <;> omega),
      hy (idxOneMinusTPow 0) (by unfold idxOneMinusTPow siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxCutScaleOMT g H s x (w := k.val + 2 - 527) (by omega)
    rw [show idxCutScaleOMT (k.val + 2 - 527) = k.val + 2 by unfold idxCutScaleOMT; omega] at hl
    have hidx : (if k.val + 2 - 527 = 0 then idxCutScale 22
        else if k.val + 2 - 527 = 1 then idxCutScale 10 else idxCutScale 8) =
        idxCutScale (if k.val + 2 - 527 = 0 then 22
          else if k.val + 2 - 527 = 1 then 10 else 8) := by
      split_ifs <;> rfl
    rw [hl, hidx, exactScalarVal_idxOneMinusTPow g H s x (k := 0) (by omega), pow_one, mul_comm]

private theorem exactScalarEnv_gate_eq_lo {g : ℕ} {H : ℤ} (hH : 1 ≤ H) (base : ℕ × ℕ → ℝ)
    (k : Fin siteMainNumGates) (hm : k.val + 2 < 530) :
    (gateSpec g H k).1.eval (exactScalarEnv g H base) *
        exactScalarEnv g H base (scalarVar (k.val + 2)) =
      (gateSpec g H k).2.eval (exactScalarEnv g H base) := by
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  have hy : ∀ j < siteMainUsedScalars,
      exactScalarEnv g H base (scalarVar j) = exactScalarVal g H s x j :=
    fun j hj => exactScalarEnv_scalarVar g H base hj
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
  by_cases hc : 72 < k.val + 2
  · exact exactScalarEnv_gate_eq_scales base k hc hm
  unfold gateSpec
  by_cases h0 : k.val = 0
  · rw [ite_eq_left h0, h0]
    simp only [eval_const, eval_mul, eval_sVar, Int.cast_mul, Int.cast_ofNat]
    rw [hy 2 (by unfold siteMainUsedScalars; omega),
      hy idxS (by unfold idxS siteMainUsedScalars; omega),
      hy idxX (by unfold idxX siteMainUsedScalars; omega),
      show (2 : ℕ) = idxU0 from rfl, exactScalarVal_idxU0, exactScalarVal_idxS,
      exactScalarVal_idxX]
    field_simp [hH0]
  rw [ite_eq_right h0]
  by_cases h1 : k.val = 1
  · rw [ite_eq_left h1, h1]
    simp only [eval_const, eval_pow, eval_sVar, Int.cast_one, one_mul]
    rw [hy 3 (by unfold siteMainUsedScalars; omega),
      hy idxU0 (by unfold idxU0 siteMainUsedScalars; omega),
      show (3 : ℕ) = idxUg from rfl, exactScalarVal_idxUg, exactScalarVal_idxU0]
  rw [ite_eq_right h1]
  by_cases h26 : k.val = 26
  · rw [ite_eq_left h26, h26]
    simp only [eval_const, eval_pow, eval_sVar, Int.cast_one, one_mul]
    rw [hy 28 (by unfold siteMainUsedScalars; omega),
      hy idxT (by unfold idxT siteMainUsedScalars; omega),
      show (28 : ℕ) = idxTg from rfl, exactScalarVal_idxTg, exactScalarVal_idxT]
  rw [ite_eq_right h26]
  unfold fixedGateSpec; dsimp only
  by_cases c1 : k.val + 2 < 26
  · simp only [c1, show ¬(k.val + 2 < 4) by omega, ↓reduceIte]
    by_cases c3 : k.val + 2 = 4
    · rw [ite_eq_left c3]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy idxUg (by unfold idxUg siteMainUsedScalars; omega)]
      conv_lhs => rw [show k.val + 2 = idxSq 0 by unfold idxSq; omega]
      rw [exactScalarVal_idxSq g H s x (i := 0) (by omega), exactScalarVal_idxUg]; ring
    · rw [ite_eq_right c3]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (k.val + 2 - 1) (by unfold siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxSq g H s x (i := k.val + 2 - 4) (by omega)
      rw [show idxSq (k.val + 2 - 4) = k.val + 2 by unfold idxSq; omega] at hl
      have hr := exactScalarVal_idxSq g H s x (i := k.val + 2 - 5) (by omega)
      rw [show idxSq (k.val + 2 - 5) = k.val + 2 - 1 by unfold idxSq; omega] at hr
      rw [hl, hr, show k.val + 2 - 4 + 1 = (k.val + 2 - 5 + 1) + 1 by omega,
        pow_succ 2 (k.val + 2 - 5 + 1), mul_two, pow_add]
  simp only [c1, ↓reduceIte]
  by_cases c4 : k.val + 2 = 26
  · rw [ite_eq_left c4]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxA (by unfold idxA idxSq siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxT g H s x
    rw [show idxT = k.val + 2 by unfold idxT; omega] at hl
    rw [hl, exactScalarVal_idxA, sq]
  simp only [c4, ↓reduceIte]
  by_cases c5 : k.val + 2 = 27
  · rw [ite_eq_left c5]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxT (by unfold idxT siteMainUsedScalars; omega),
      hy idxS (by unfold idxS siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxHstar g H s x
    rw [show idxHstar = k.val + 2 by unfold idxHstar; omega] at hl
    rw [hl, exactScalarVal_idxT, exactScalarVal_idxS]
  simp only [c5, show k.val + 2 ≠ 28 by omega, ↓reduceIte]
  by_cases c7 : k.val + 2 < 45
  · simp only [c7, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxSPow (k.val + 2 - 27 -
        1)) (by unfold idxSPow idxS siteMainUsedScalars; split_ifs <;> omega),
      hy idxS (by unfold idxS siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxSPow g H s x (j := k.val + 2 - 27) (by omega) (by omega)
    rw [show idxSPow (k.val + 2 - 27) = k.val + 2 by
      unfold idxSPow; rw [ite_eq_right (by omega)]; omega] at hl
    rw [hl, exactScalarVal_idxSPow g H s x (j := k.val + 2 - 27 - 1) (by omega) (by omega),
      exactScalarVal_idxS]
    conv_lhs => rw [show k.val + 2 - 27 = (k.val + 2 - 27 - 1) + 1 by omega,
      pow_succ s (k.val + 2 - 27 - 1)]
  simp only [c7, ↓reduceIte]
  by_cases c8 : k.val + 2 < 72
  · simp only [c8, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxAPow2 (k.val + 2 - 43 -
        1)) (by unfold idxAPow2 idxA idxT idxSq siteMainUsedScalars; split_ifs <;> omega)]
    have hl := exactScalarVal_idxAPow2 g H s x (e := k.val + 2 - 43) (by omega)
    rw [show idxAPow2 (k.val + 2 - 43) = k.val + 2 by
      unfold idxAPow2; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega] at hl
    rw [hl, exactScalarVal_idxAPow2 g H s x (e := k.val + 2 - 43 - 1) (by omega)]
    conv_lhs => rw [show k.val + 2 - 43 = (k.val + 2 - 43 - 1) + 1 by omega,
      pow_succ 2 (k.val + 2 - 43 - 1), mul_two, pow_add]
  simp only [c8, ↓reduceIte]
  have c9 : k.val + 2 = 72 := by omega
  · rw [ite_eq_left c9]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxTg (by unfold idxTg siteMainUsedScalars; omega),
      hy (idxAPow2 28) (by
            unfold idxAPow2 idxA idxT idxSq siteMainUsedScalars; split_ifs <;> omega)]
    have hl := exactScalarVal_idxW g H s x
    rw [show idxW = k.val + 2 by unfold idxW; omega] at hl
    rw [hl, exactScalarVal_idxTg, exactScalarVal_idxAPow2 g H s x (e := 28) le_rfl]
    rfl

private theorem exactScalarEnv_gate_eq_mid {g : ℕ} {H : ℤ} (base : ℕ × ℕ → ℝ)
    (k : Fin siteMainNumGates) (hlo : ¬(k.val + 2 < 530)) (hhi : k.val + 2 < 698) :
    (gateSpec g H k).1.eval (exactScalarEnv g H base) *
        exactScalarEnv g H base (scalarVar (k.val + 2)) =
      (gateSpec g H k).2.eval (exactScalarEnv g H base) := by
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  have hy : ∀ j < siteMainUsedScalars,
      exactScalarEnv g H base (scalarVar j) = exactScalarVal g H s x j :=
    fun j hj => exactScalarEnv_scalarVar g H base hj
  unfold gateSpec fixedGateSpec; dsimp only
  simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 26 by omega,
    show ¬(k.val + 2 < 26) by omega, show k.val + 2 ≠ 26 by omega, show k.val + 2 ≠ 27 by omega,
    show k.val + 2 ≠ 28 by omega, show ¬(k.val + 2 < 45) by omega, show ¬(k.val + 2 < 72) by omega,
    show k.val + 2 ≠ 72 by omega, show ¬(k.val + 2 < 465) by omega,
    show ¬(k.val + 2 < 473) by omega, show k.val + 2 ≠ 473 by omega,
    show ¬(k.val + 2 < 511) by omega, show ¬(k.val + 2 < 527) by omega, hlo,
    ↓reduceIte, ↓reduceDIte]
  by_cases c1 : k.val + 2 < 566
  · simp only [c1, ↓reduceIte]
    by_cases ct0 : k.val + 2 - 530 = 0
    · rw [ite_eq_left ct0]; simp only [eval_const, eval_sub, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy idxR (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega)
      rw [show idxOneMinusRPow 0 = k.val + 2 by unfold idxOneMinusRPow; omega] at hl
      rw [hl, exactScalarVal_idxR, pow_one]
    · rw [ite_eq_right ct0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOneMinusRPow (k.val + 2 - 530 -
          1)) (by unfold idxOneMinusRPow siteMainUsedScalars; omega),
        hy (idxOneMinusRPow 0) (by unfold idxOneMinusRPow siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOneMinusRPow g H s x (k := k.val + 2 - 530) (by omega)
      rw [show idxOneMinusRPow (k.val + 2 - 530) = k.val + 2 by unfold idxOneMinusRPow; omega] at hl
      rw [hl, exactScalarVal_idxOneMinusRPow g H s x (k := k.val + 2 - 530 - 1) (by omega),
        exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega), pow_one,
        show k.val + 2 - 530 + 1 = (k.val + 2 - 530 - 1 + 1) + 1 by omega,
        pow_succ (1 - (exactA g H s x) ^ 2000)]
  simp only [c1, ↓reduceIte]
  by_cases c3 : k.val + 2 < 578
  · simp only [c3, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxOneMinusRPow2 (k.val + 2 - 565 -
        1)) (by unfold idxOneMinusRPow2 idxOneMinusRPow siteMainUsedScalars; split_ifs <;> omega)]
    have hl := exactScalarVal_idxOneMinusRPow2 g H s x (e := k.val + 2 - 565) (by omega)
    rw [show idxOneMinusRPow2 (k.val + 2 - 565) = k.val + 2 by
      unfold idxOneMinusRPow2; rw [ite_eq_right (by omega)]; omega] at hl
    rw [hl, exactScalarVal_idxOneMinusRPow2 g H s x (e := k.val + 2 - 565 - 1) (by omega)]
    conv_lhs => rw [show k.val + 2 - 565 = (k.val + 2 - 565 - 1) + 1 by omega,
      pow_succ 2 (k.val + 2 - 565 - 1), mul_two, pow_add]
  simp only [c3, ↓reduceIte]
  by_cases c4 : k.val + 2 < 617
  · simp only [c4, ↓reduceDIte]
    set w : Fin 3 := ⟨(k.val + 2 - 578) / 13, by omega⟩
    set bit := (k.val + 2 - 578) % 13
    have hbit_lt : bit < 13 := Nat.mod_lt _ (by omega)
    have hl := exactScalarVal_idxOMRExpStep g H s x w hbit_lt
    rw [show idxOMRExpStep w.val bit = k.val + 2 by
      unfold idxOMRExpStep; dsimp [w, bit]; omega] at hl
    by_cases c5 : bit = 0
    · simp only [c5, ↓reduceIte]
      by_cases c6 : omrTargetExp w % 2 = 1
      · simp only [c6, ↓reduceIte, eval_const, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy (idxOneMinusRPow 0) (by unfold idxOneMinusRPow siteMainUsedScalars; omega), hl,
          exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega), c5, zero_add, pow_one, c6,
          pow_one]
      · simp only [c6, ↓reduceIte, eval_const, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega), hl, c5, zero_add, pow_one,
          show omrTargetExp w % 2 = 0 by omega, pow_zero]
    · simp only [c5, ↓reduceIte]
      have hstep := nat_mod_pow2_step (omrTargetExp w) bit (by omega)
      by_cases c7 : (omrTargetExp w / 2 ^ bit) % 2 = 1
      · simp only [c7, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy (idxOMRExpStep w.val (bit -
            1)) (by unfold idxOMRExpStep siteMainUsedScalars; have := w.isLt; omega),
          hy (idxOneMinusRPow2 bit)
            (by unfold idxOneMinusRPow2 idxOneMinusRPow siteMainUsedScalars; split_ifs; omega),
          hl, exactScalarVal_idxOMRExpStep g H s x w (bit := bit - 1) (by omega),
          exactScalarVal_idxOneMinusRPow2 g H s x hbit_lt,
          show bit - 1 + 1 = bit by omega, ← pow_add, hstep, ite_eq_left c7]
      · simp only [c7, ↓reduceIte, eval_const, eval_sVar, Int.cast_one, one_mul]
        rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
          hy (idxOMRExpStep w.val (bit -
            1)) (by unfold idxOMRExpStep siteMainUsedScalars; have := w.isLt; omega),
          hl, exactScalarVal_idxOMRExpStep g H s x w (bit := bit - 1) (by omega),
          show bit - 1 + 1 = bit by omega, hstep, ite_eq_right c7]
  simp only [c4, ↓reduceDIte]
  by_cases c8 : k.val + 2 < 654
  · simp only [c8, ↓reduceIte]
    by_cases ct0 : k.val + 2 - 617 = 0
    · rw [ite_eq_left ct0]; simp only [eval_const, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOMRExp 1) (by unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOMRL g H s x (k := 0) (by omega)
      rw [show idxOMRL 0 = k.val + 2 by unfold idxOMRL; omega] at hl
      rw [hl, exactScalarVal_idxOMRExp g H s x ⟨1, by omega⟩]; rfl
    · rw [ite_eq_right ct0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOMRL (k.val + 2 - 617 - 1)) (by unfold idxOMRL siteMainUsedScalars; omega),
        hy (idxOneMinusRPow 0) (by unfold idxOneMinusRPow siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOMRL g H s x (k := k.val + 2 - 617) (by omega)
      rw [show idxOMRL (k.val + 2 - 617) = k.val + 2 by unfold idxOMRL; omega] at hl
      rw [hl, exactScalarVal_idxOMRL g H s x (k := k.val + 2 - 617 - 1) (by omega),
        exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega), pow_one,
        show 2934 + (k.val + 2 - 617) = (2934 + (k.val + 2 - 617 - 1)) + 1 by omega,
        pow_succ (1 - (exactA g H s x) ^ 2000)]
  simp only [c8, ↓reduceIte]
  by_cases c10 : k.val + 2 < 691
  · simp only [c10, ↓reduceIte]
    by_cases ct0 : k.val + 2 - 654 = 0
    · rw [ite_eq_left ct0]; simp only [eval_const, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOMRExp 0) (by unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOMRR g H s x (k := 0) (by omega)
      rw [show idxOMRR 0 = k.val + 2 by unfold idxOMRR; omega] at hl
      rw [hl, exactScalarVal_idxOMRExp g H s x ⟨0, by omega⟩]; rfl
    · rw [ite_eq_right ct0]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxOMRR (k.val + 2 - 654 - 1)) (by unfold idxOMRR siteMainUsedScalars; omega),
        hy (idxOneMinusRPow 0) (by unfold idxOneMinusRPow siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxOMRR g H s x (k := k.val + 2 - 654) (by omega)
      rw [show idxOMRR (k.val + 2 - 654) = k.val + 2 by unfold idxOMRR; omega] at hl
      rw [hl, exactScalarVal_idxOMRR g H s x (k := k.val + 2 - 654 - 1) (by omega),
        exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega), pow_one,
        show 1944 + (k.val + 2 - 654) = (1944 + (k.val + 2 - 654 - 1)) + 1 by omega,
        pow_succ (1 - (exactA g H s x) ^ 2000)]
  simp only [c10, ↓reduceIte]
  by_cases c12 : k.val + 2 = 691
  · rw [ite_eq_left c12]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxScaleE 0) (by unfold idxScaleE siteMainUsedScalars; omega),
      hy (idxOMRExp 2) (by unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega)]
    conv_lhs => rw [show k.val + 2 = idxRhsLinear by unfold idxRhsLinear; omega]
    rw [exactScalarVal_idxRhsLinear, exactScalarVal_idxOMRExp g H s x ⟨2, by omega⟩]; rfl
  simp only [c12, ↓reduceIte]
  by_cases c13 : k.val + 2 = 692
  · rw [ite_eq_left c13]; simp only [eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxScaleE 1) (by unfold idxScaleE siteMainUsedScalars; omega),
      hy (idxOMRExp 2) (by unfold idxOMRExp idxOMRExpStep siteMainUsedScalars; omega)]
    conv_lhs => rw [show k.val + 2 = idxRhsCubic by unfold idxRhsCubic; omega]
    rw [exactScalarVal_idxRhsCubic, exactScalarVal_idxOMRExp g H s x ⟨2, by omega⟩]; rfl
  · simp only [c13, hhi, ↓reduceIte]
    have hcases : k.val + 2 = 693 ∨ k.val + 2 = 694 ∨ k.val + 2 = 695 ∨
        k.val + 2 = 696 ∨ k.val + 2 = 697 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h]
    · simp only [show 693 - 693 = 0 from rfl, ↓reduceIte, eval_const, eval_mul, eval_sVar,
        Int.cast_one, one_mul]
      rw [hy 693 (by unfold siteMainUsedScalars; omega),
        hy idxRhsCubic (by unfold idxRhsCubic siteMainUsedScalars; omega),
        hy (idxOneMinusTPow 15) (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
        show (693 : ℕ) = idxRHSBase 0 from rfl,
        exactScalarVal_idxRHSBase g H s x ⟨0, by omega⟩,
        exactScalarVal_idxOneMinusTPow g H s x (k := 15) (by omega)]
    · simp only [show 694 - 693 = 1 from rfl, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, eval_const,
        eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy 694 (by unfold siteMainUsedScalars; omega),
        hy idxRhsLinear (by unfold idxRhsLinear siteMainUsedScalars; omega),
        hy (idxOneMinusTPow 11) (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
        show (694 : ℕ) = idxRHSBase 1 from rfl,
        exactScalarVal_idxRHSBase g H s x ⟨1, by omega⟩,
        exactScalarVal_idxOneMinusTPow g H s x (k := 11) (by omega)]
    · simp only [show 695 - 693 = 2 from rfl, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one, one_mul]
      rw [hy 695 (by unfold siteMainUsedScalars; omega),
        hy idxRhsLinear (by unfold idxRhsLinear siteMainUsedScalars; omega),
        hy (idxOneMinusTPow 5) (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
        show (695 : ℕ) = idxRHSBase 2 from rfl,
        exactScalarVal_idxRHSBase g H s x ⟨2, by omega⟩,
        exactScalarVal_idxOneMinusTPow g H s x (k := 5) (by omega)]
    · simp only [show 696 - 693 = 3 from rfl, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, eval_const, eval_mul, eval_sVar, Int.cast_one,
        one_mul]
      rw [hy 696 (by unfold siteMainUsedScalars; omega),
        hy idxRhsCubic (by unfold idxRhsCubic siteMainUsedScalars; omega),
        hy (idxOneMinusTPow 5) (by unfold idxOneMinusTPow siteMainUsedScalars; omega),
        show (696 : ℕ) = idxRHSBase 3 from rfl,
        exactScalarVal_idxRHSBase g H s x ⟨3, by omega⟩,
        exactScalarVal_idxOneMinusTPow g H s x (k := 5) (by omega)]
    · simp only [show 697 - 693 = 4 from rfl, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
        show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, eval_const, eval_mul,
        eval_sVar, Int.cast_one, one_mul]
      rw [hy 697 (by unfold siteMainUsedScalars; omega),
        hy (idxRHSBase 3) (by unfold idxRHSBase siteMainUsedScalars; omega),
        hy idxT (by unfold idxT siteMainUsedScalars; omega),
        show (697 : ℕ) = idxRHSBase 4 from rfl,
        exactScalarVal_idxRHSBase g H s x ⟨4, by omega⟩,
        exactScalarVal_idxRHSBase g H s x ⟨3, by omega⟩, exactScalarVal_idxT]

private lemma lagProd_mul_factor (u : ℝ) (j : Fin siteMainLayers) :
    (1 - ((j.val + 1 : ℕ) : ℝ) * u) * ∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * u) =
      ∏ i ∈ range (54 + 1), (1 - ((i + 1 : ℕ) : ℝ) * u) := by
  have hprod : ∏ i ∈ range (54 + 1), (1 - ((i + 1 : ℕ) : ℝ) * u) =
      ∏ i : Fin siteMainLayers, (1 - ((i.val + 1 : ℕ) : ℝ) * u) :=
    (Fin.prod_univ_eq_prod_range (fun i => 1 - ((i + 1 : ℕ) : ℝ) * u) siteMainLayers).symm
  rw [hprod]
  exact mul_prod_erase univ (fun i : Fin siteMainLayers => 1 - ((i.val + 1 : ℕ) : ℝ) * u)
    (mem_univ j)

private theorem exactScalarEnv_gate_eq_hi {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {base : ℕ × ℕ → ℝ} (hs : base (scalarVar idxS) ∈ Set.Icc (0 : ℝ) 1)
    (hx : base (scalarVar idxX) ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin siteMainNumGates) (hlo : ¬(k.val + 2 < 698)) :
    (gateSpec g H k).1.eval (exactScalarEnv g H base) *
        exactScalarEnv g H base (scalarVar (k.val + 2)) =
      (gateSpec g H k).2.eval (exactScalarEnv g H base) := by
  have hk := k.isLt; unfold siteMainNumGates at hk
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  have hy : ∀ j < siteMainUsedScalars,
      exactScalarEnv g H base (scalarVar j) = exactScalarVal g H s x j :=
    fun j hj => exactScalarEnv_scalarVar g H base hj
  unfold gateSpec fixedGateSpec; dsimp only
  simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, show k.val ≠ 26 by omega,
    show ¬(k.val + 2 < 26) by omega, show k.val + 2 ≠ 26 by omega, show k.val + 2 ≠ 27 by omega,
    show k.val + 2 ≠ 28 by omega, show ¬(k.val + 2 < 45) by omega, show ¬(k.val + 2 < 72) by omega,
    show k.val + 2 ≠ 72 by omega, show ¬(k.val + 2 < 465) by omega,
    show ¬(k.val + 2 < 473) by omega, show k.val + 2 ≠ 473 by omega,
    show ¬(k.val + 2 < 511) by omega, show ¬(k.val + 2 < 527) by omega,
    show ¬(k.val + 2 < 530) by omega, show ¬(k.val + 2 < 566) by omega,
    show ¬(k.val + 2 < 578) by omega, show ¬(k.val + 2 < 617) by omega,
    show ¬(k.val + 2 < 654) by omega, show ¬(k.val + 2 < 691) by omega,
    show k.val + 2 ≠ 691 by omega, show k.val + 2 ≠ 692 by omega, hlo,
    ↓reduceIte, ↓reduceDIte]
  by_cases c19 : k.val + 2 < 753
  · simp only [c19, ↓reduceIte, eval_const, eval_sub, eval_smul, eval_mul, eval_sVar,
      Int.cast_one, one_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxRSq (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxLayerC g H s x (j := k.val + 2 - 698) (by omega)
    rw [show idxLayerC (k.val + 2 - 698) = k.val + 2 by unfold idxLayerC; omega] at hl
    rw [hl, exactScalarVal_idxRSq]; ring
  simp only [c19, ↓reduceIte]
  by_cases c20 : k.val + 2 < 808
  · simp only [c20, ↓reduceIte, eval_const, eval_sub, eval_smul, eval_mul, eval_sVar,
      Int.cast_one, one_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxR (by unfold idxR idxAExp idxAExpStep siteMainUsedScalars; omega),
      hy idxRSq (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxLayerOptNum g H s x (j := k.val + 2 - 753) (by omega)
    rw [show idxLayerOptNum (k.val + 2 - 753) = k.val + 2 by unfold idxLayerOptNum; omega] at hl
    rw [hl, exactScalarVal_idxR, exactScalarVal_idxRSq]; ring
  simp only [c20, ↓reduceIte]
  by_cases c21 : k.val + 2 < 863
  · simp only [c21, ↓reduceIte, eval_append, eval_const, eval_sVar, Int.cast_one]
    set j : Fin siteMainLayers := ⟨k.val + 2 - 808, by unfold siteMainLayers; omega⟩
    have hj : j.val < 55 := j.isLt
    have hcj_pos : 0 < 1 + exactScalarVal g H s x (idxLayerC j.val) := by
      linarith [(exactScalarVal_mem_Icc hg hH hs hx (idxLayerC j.val)).1]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxLayerC j.val) (by unfold idxLayerC siteMainUsedScalars; omega),
      hy (idxLayerOptNum j.val) (by unfold idxLayerOptNum siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxLayerOptY g H s x j
    rw [show idxLayerOptY j.val = k.val + 2 by unfold idxLayerOptY; dsimp [j]; omega] at hl
    rw [hl, exactScalarVal_idxLayerC g H s x hj, exactScalarVal_idxLayerOptNum g H s x hj]
    rw [exactScalarVal_idxLayerC g H s x hj] at hcj_pos
    have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
    unfold layerB layerV; simp only [hr2]
    exact mul_div_cancel₀ _ hcj_pos.ne'
  simp only [c21, ↓reduceIte]
  by_cases c22 : k.val + 2 < 918
  · simp only [c22, ↓reduceIte]
    by_cases hj0 : k.val + 2 - 863 = 0
    · rw [ite_eq_left hj0]; simp only [eval_const, eval_sub, eval_sVar, Int.cast_one, one_mul]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy idxRSq (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxLagPrefix g H s x (j := 0) (by omega)
      rw [show idxLagPrefix 0 = k.val + 2 by unfold idxLagPrefix; omega] at hl
      rw [hl, exactScalarVal_idxRSq]; simp
    · rw [ite_eq_right hj0]; simp only [eval_const, eval_mul, eval_sub, eval_smul, eval_sVar,
        Int.cast_one, one_mul, Int.cast_natCast]
      rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
        hy (idxLagPrefix (k.val + 2 - 863 - 1)) (by unfold idxLagPrefix siteMainUsedScalars; omega),
        hy idxRSq (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega)]
      have hl := exactScalarVal_idxLagPrefix g H s x (j := k.val + 2 - 863) (by omega)
      rw [show idxLagPrefix (k.val + 2 - 863) = k.val + 2 by unfold idxLagPrefix; omega] at hl
      rw [hl, exactScalarVal_idxLagPrefix g H s x (j := k.val + 2 - 863 - 1) (by omega),
        exactScalarVal_idxRSq, prod_range_succ,
        show k.val + 2 - 863 - 1 + 1 = k.val + 2 - 863 by omega]
  simp only [c22, ↓reduceIte]
  by_cases c23 : k.val + 2 < 973
  · simp only [c23, ↓reduceIte, eval_sub, eval_const, eval_smul, eval_sVar, Int.cast_one,
      Int.cast_natCast]
    set j : Fin siteMainLayers := ⟨k.val + 2 - 918, by unfold siteMainLayers; omega⟩
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy idxRSq (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega),
      hy (idxLagPrefix 54) (by unfold idxLagPrefix siteMainUsedScalars; omega)]
    have hl := exactScalarVal_idxLagProd g H s x j
    rw [show idxLagProd j.val = k.val + 2 by unfold idxLagProd; dsimp [j]; omega] at hl
    rw [hl, exactScalarVal_idxRSq, exactScalarVal_idxLagPrefix g H s x (j := 54) (by omega)]
    have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
    unfold layerV; simp only [hr2]
    exact lagProd_mul_factor ((exactA g H s x) ^ 4000) j
  simp only [c23, ↓reduceIte]
  set j : Fin siteMainLayers := ⟨(k.val + 2 - 973) / 19, by unfold siteMainLayers; omega⟩
  set o := (k.val + 2 - 973) % 19
  have ho_lt : o < 19 := Nat.mod_lt _ (by omega)
  have hl := exactScalarVal_idxLagBHalf g H s x j ho_lt
  rw [show idxLagBHalf j.val o = k.val + 2 by unfold idxLagBHalf; dsimp [j, o]; omega] at hl
  by_cases ho0 : o = 0
  · rw [ite_eq_left ho0]; simp only [eval_const, eval_sVar, Int.cast_ofNat]
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxLagProd j.val) (by
        unfold idxLagProd siteMainUsedScalars
        have := j.isLt; unfold siteMainLayers at this; omega),
      hl, exactScalarVal_idxLagProd g H s x j, ho0]; ring
  · rw [ite_eq_right ho0]; simp only [eval_const, eval_mul, eval_append, eval_sVar,
      Int.cast_one, one_mul]
    have hj : j.val < 55 := j.isLt
    rw [hy (k.val + 2) (by unfold siteMainUsedScalars; omega),
      hy (idxLagBHalf j.val (o - 1)) (by unfold idxLagBHalf siteMainUsedScalars; omega),
      hy (idxLayerC j.val) (by unfold idxLayerC siteMainUsedScalars; omega), hl,
      exactScalarVal_idxLagBHalf g H s x j (o := o - 1) (by omega),
      exactScalarVal_idxLayerC g H s x hj]
    have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
    unfold layerB layerV; simp only [hr2]
    set B := 1 + ((j.val + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 4000 *
      (1 - 2 * (((j.val + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 4000))
    have hBo : B ^ o = B ^ (o - 1) * B := by
      conv_lhs => rw [show o = (o - 1) + 1 by omega, pow_succ]
    rw [hBo]; ring

/-- Every one of the `2016` gate equations vanishes identically on `exactScalarEnv`. -/
theorem exactScalarEnv_gate_eq {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {base : ℕ × ℕ → ℝ} (hs : base (scalarVar idxS) ∈ Set.Icc (0 : ℝ) 1)
    (hx : base (scalarVar idxX) ∈ Set.Icc (0 : ℝ) 1) (k : Fin siteMainNumGates) :
    (gateSpec g H k).1.eval (exactScalarEnv g H base) *
        exactScalarEnv g H base (scalarVar (k.val + 2)) =
      (gateSpec g H k).2.eval (exactScalarEnv g H base) := by
  by_cases h1 : k.val + 2 < 530
  · exact exactScalarEnv_gate_eq_lo hH base k h1
  · by_cases h2 : k.val + 2 < 698
    · exact exactScalarEnv_gate_eq_mid base k h1 h2
    · exact exactScalarEnv_gate_eq_hi hg hH hs hx k h2

end Percolation.SiteMain
