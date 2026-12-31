/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Layout.Stars
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Values

/-!
# Closed forms for the scalar leaves

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Closed-form equation lemmas for every scalar index -/

/-- The exact value stored at `idxS`. -/
theorem exactScalarVal_idxS (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxS = s := by
  simp [idxS, exactScalarVal, exactScalarValLo]

/-- The exact value stored at `idxX`. -/
theorem exactScalarVal_idxX (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxX = x := by
  simp [idxX, exactScalarVal, exactScalarValLo]

/-- The exact value stored at `idxU0`. -/
theorem exactScalarVal_idxU0 (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxU0 = s * x / (2 * (H : ℝ)) := by
  simp [idxU0, exactScalarVal, exactScalarValLo]

/-- The exact value stored at `idxUg`. -/
theorem exactScalarVal_idxUg (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxUg = (s * x / (2 * (H : ℝ))) ^ g := by
  simp [idxUg, exactScalarVal, exactScalarValLo]

/-- The exact value stored at `idxSq`. -/
theorem exactScalarVal_idxSq (g : ℕ) (H : ℤ) (s x : ℝ) {i : ℕ} (hi : i < 22) :
    exactScalarVal g H s x (idxSq i) = ((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ (i + 1)) := by
  unfold idxSq exactScalarVal exactScalarValLo
  simp only [show 4 + i < 530 by omega, show 4 + i ≠ 0 by omega, show 4 + i ≠ 1 by omega,
    show 4 + i ≠ 2 by omega, show 4 + i ≠ 3 by omega, show 4 + i < 26 by omega, ↓reduceIte]
  congr 2; omega

/-- The exact value stored at `idxA`. -/
theorem exactScalarVal_idxA (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxA = exactA g H s x :=
  exactScalarVal_idxSq g H s x (i := 21) (by omega)

/-- The exact value stored at `idxT`. -/
theorem exactScalarVal_idxT (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxT = (exactA g H s x) ^ 2 := by
  unfold idxT exactScalarVal exactScalarValLo exactA
  simp only [show 26 < 530 by omega, show (26 : ℕ) ≠ 0 by omega, show (26 : ℕ) ≠ 1 by omega,
    show (26 : ℕ) ≠ 2 by omega, show (26 : ℕ) ≠ 3 by omega, show ¬(26 < 26) by omega, ↓reduceIte]

/-- The exact value stored at `idxHstar`. -/
theorem exactScalarVal_idxHstar (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxHstar = (exactA g H s x) ^ 2 * s := by
  unfold idxHstar exactScalarVal exactScalarValLo exactA
  simp only [show 27 < 530 by omega, show (27 : ℕ) ≠ 0 by omega, show (27 : ℕ) ≠ 1 by omega,
    show (27 : ℕ) ≠ 2 by omega, show (27 : ℕ) ≠ 3 by omega, show ¬(27 < 26) by omega,
    show (27 : ℕ) ≠ 26 by omega, ↓reduceIte]

/-- The exact value stored at `idxTg`. -/
theorem exactScalarVal_idxTg (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxTg = ((exactA g H s x) ^ 2) ^ g := by
  unfold idxTg exactScalarVal exactScalarValLo exactA
  simp only [show 28 < 530 by omega, show (28 : ℕ) ≠ 0 by omega, show (28 : ℕ) ≠ 1 by omega,
    show (28 : ℕ) ≠ 2 by omega, show (28 : ℕ) ≠ 3 by omega, show ¬(28 < 26) by omega,
    show (28 : ℕ) ≠ 26 by omega, show (28 : ℕ) ≠ 27 by omega, ↓reduceIte]

/-- The exact value stored at `idxSPow`. -/
theorem exactScalarVal_idxSPow (g : ℕ) (H : ℤ) (s x : ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    exactScalarVal g H s x (idxSPow j) = s ^ j := by
  unfold idxSPow
  by_cases hj : j ≤ 1
  · have : j = 1 := by omega
    subst this; simp [exactScalarVal_idxS]
  · rw [ite_eq_right hj]
    unfold exactScalarVal exactScalarValLo
    simp only [show 29 + (j - 2) < 530 by omega, show 29 + (j - 2) ≠ 0 by omega,
      show 29 + (j - 2) ≠ 1 by omega, show 29 + (j - 2) ≠ 2 by omega,
      show 29 + (j - 2) ≠ 3 by omega, show ¬(29 + (j - 2) < 26) by omega,
      show 29 + (j - 2) ≠ 26 by omega, show 29 + (j - 2) ≠ 27 by omega,
      show 29 + (j - 2) ≠ 28 by omega, show 29 + (j - 2) < 45 by omega, ↓reduceIte]
    rw [show 29 + (j - 2) - 27 = j by omega]

/-- The exact value stored at `idxAPow2`. -/
theorem exactScalarVal_idxAPow2 (g : ℕ) (H : ℤ) (s x : ℝ) {e : ℕ} (he : e ≤ 28) :
    exactScalarVal g H s x (idxAPow2 e) = (exactA g H s x) ^ (2 ^ e) := by
  unfold idxAPow2
  by_cases h0 : e = 0
  · subst h0; simp [exactScalarVal_idxA]
  · rw [ite_eq_right h0]
    by_cases h1 : e = 1
    · subst h1; simp [exactScalarVal_idxT]
    · rw [ite_eq_right h1]
      unfold exactScalarVal exactScalarValLo exactA
      simp only [show 45 + (e - 2) < 530 by omega, show 45 + (e - 2) ≠ 0 by omega,
        show 45 + (e - 2) ≠ 1 by omega, show 45 + (e - 2) ≠ 2 by omega,
        show 45 + (e - 2) ≠ 3 by omega, show ¬(45 + (e - 2) < 26) by omega,
        show 45 + (e - 2) ≠ 26 by omega, show 45 + (e - 2) ≠ 27 by omega,
        show 45 + (e - 2) ≠ 28 by omega, show ¬(45 + (e - 2) < 45) by omega,
        show 45 + (e - 2) < 72 by omega, ↓reduceIte]
      rw [show 45 + (e - 2) - 43 = e by omega]

/-- The exact value stored at `idxW`. -/
theorem exactScalarVal_idxW (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxW = ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ siteMainM := by
  unfold idxW exactScalarVal exactScalarValLo exactA
  simp only [show 72 < 530 by omega, show (72 : ℕ) ≠ 0 by omega, show (72 : ℕ) ≠ 1 by omega,
    show (72 : ℕ) ≠ 2 by omega, show (72 : ℕ) ≠ 3 by omega, show ¬(72 < 26) by omega,
    show (72 : ℕ) ≠ 26 by omega, show (72 : ℕ) ≠ 27 by omega, show (72 : ℕ) ≠ 28 by omega,
    show ¬(72 < 45) by omega, show ¬(72 < 72) by omega, ↓reduceIte]

/-- The exact value stored at `idxAExpStep`. -/
theorem exactScalarVal_idxAExpStep (g : ℕ) (H : ℤ) (s x : ℝ) (w : Fin 14) {bit : ℕ}
    (hb : bit < 28) :
    exactScalarVal g H s x (idxAExpStep w.val bit) =
      (exactA g H s x) ^ (aTargetExp w % 2 ^ (bit + 1)) := by
  have hw := w.isLt
  unfold idxAExpStep exactScalarVal exactScalarValLo exactA
  simp only [show 73 + w.val * 28 + bit < 530 by omega, show 73 + w.val * 28 + bit ≠ 0 by omega,
    show 73 + w.val * 28 + bit ≠ 1 by omega, show 73 + w.val * 28 + bit ≠ 2 by omega,
    show 73 + w.val * 28 + bit ≠ 3 by omega, show ¬(73 + w.val * 28 + bit < 26) by omega,
    show 73 + w.val * 28 + bit ≠ 26 by omega, show 73 + w.val * 28 + bit ≠ 27 by omega,
    show 73 + w.val * 28 + bit ≠ 28 by omega, show ¬(73 + w.val * 28 + bit < 45) by omega,
    show ¬(73 + w.val * 28 + bit < 72) by omega, show 73 + w.val * 28 + bit ≠ 72 by omega,
    show 73 + w.val * 28 + bit < 465 by omega, ↓reduceIte, ↓reduceDIte]
  have h1 : (⟨(73 + w.val * 28 + bit - 73) / 28, by omega⟩ : Fin 14) = w :=
    Fin.ext (by dsimp; omega)
  have h2 : (73 + w.val * 28 + bit - 73) % 28 = bit := by omega
  rw [h1, h2]

/-- The exact value stored at `idxAExp`. -/
theorem exactScalarVal_idxAExp (g : ℕ) (H : ℤ) (s x : ℝ) (w : Fin 14) :
    exactScalarVal g H s x (idxAExp w.val) = (exactA g H s x) ^ (aTargetExp w) := by
  unfold idxAExp
  rw [exactScalarVal_idxAExpStep g H s x w (by omega),
    Nat.mod_eq_of_lt (aTargetExp_lt w)]

/-- The exact value stored at `idxQCore`. -/
theorem exactScalarVal_idxQCore (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxQCore = (exactA g H s x) ^ 128 := by
  unfold idxQCore
  exact exactScalarVal_idxAPow2 g H s x (e := 7) (by omega)

/-- The exact value stored at `idxSigCore`. -/
theorem exactScalarVal_idxSigCore (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxSigCore = (exactA g H s x) ^ 640 :=
  exactScalarVal_idxAExp g H s x ⟨0, by omega⟩

/-- The exact value stored at `idxR`. -/
theorem exactScalarVal_idxR (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxR = (exactA g H s x) ^ 2000 :=
  exactScalarVal_idxAExp g H s x ⟨1, by omega⟩

/-- The exact value stored at `idxRSq`. -/
theorem exactScalarVal_idxRSq (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxRSq = (exactA g H s x) ^ 4000 :=
  exactScalarVal_idxAExp g H s x ⟨2, by omega⟩

/-- The exact value stored at `idxQStar`. -/
theorem exactScalarVal_idxQStar (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxQStar = (exactA g H s x) ^ 4000000 :=
  exactScalarVal_idxAExp g H s x ⟨3, by omega⟩

/-- The exact value stored at `idxSigStar`. -/
theorem exactScalarVal_idxSigStar (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxSigStar = (exactA g H s x) ^ 24000000 :=
  exactScalarVal_idxAExp g H s x ⟨4, by omega⟩

/-- The exact value stored at `idxAMMinus1`. -/
theorem exactScalarVal_idxAMMinus1 (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxAMMinus1 = (exactA g H s x) ^ (siteMainM - 1) :=
  exactScalarVal_idxAExp g H s x ⟨5, by omega⟩

/-- The exact value stored at `idxScaleE`. -/
theorem exactScalarVal_idxScaleE (g : ℕ) (H : ℤ) (s x : ℝ) {i : ℕ} (hi : i < 8) :
    exactScalarVal g H s x (idxScaleE i) =
      ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ (aTargetExp ⟨i + 5, by omega⟩) := by
  unfold idxScaleE exactScalarVal exactScalarValLo exactA
  simp only [show 465 + i < 530 by omega, show 465 + i ≠ 0 by omega, show 465 + i ≠ 1 by omega,
    show 465 + i ≠ 2 by omega, show 465 + i ≠ 3 by omega, show ¬(465 + i < 26) by omega,
    show 465 + i ≠ 26 by omega, show 465 + i ≠ 27 by omega, show 465 + i ≠ 28 by omega,
    show ¬(465 + i < 45) by omega, show ¬(465 + i < 72) by omega, show 465 + i ≠ 72 by omega,
    show ¬(465 + i < 465) by omega, show 465 + i < 473 by omega, ↓reduceIte, ↓reduceDIte]
  have hfin : (⟨465 + i - 465 + 5, by omega⟩ : Fin 14) = ⟨i + 5, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin]

/-- The exact value stored at `idxScaleQStar`. -/
theorem exactScalarVal_idxScaleQStar (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxScaleQStar =
      exactScalarVal g H s x (idxScaleE 6) * (exactA g H s x) ^ 4000000 := by
  rw [exactScalarVal_idxScaleE g H s x (i := 6) (by omega)]
  unfold idxScaleQStar exactScalarVal exactScalarValLo exactA
  simp only [show 473 < 530 by omega, show (473 : ℕ) ≠ 0 by omega, show (473 : ℕ) ≠ 1 by omega,
    show (473 : ℕ) ≠ 2 by omega, show (473 : ℕ) ≠ 3 by omega, show ¬(473 < 26) by omega,
    show (473 : ℕ) ≠ 26 by omega, show (473 : ℕ) ≠ 27 by omega, show (473 : ℕ) ≠ 28 by omega,
    show ¬(473 < 45) by omega, show ¬(473 < 72) by omega, show (473 : ℕ) ≠ 72 by omega,
    show ¬(473 < 465) by omega, show ¬(473 < 473) by omega, ↓reduceIte, ↓reduceDIte]
  rfl

/-- The exact value stored at `idxCutScale`. -/
theorem exactScalarVal_idxCutScale (g : ℕ) (H : ℤ) (s x : ℝ) {d : ℕ} (hd : d < 37) :
    exactScalarVal g H s x (idxCutScale d) =
      ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ (siteMainM - 216037 + d) := by
  unfold idxCutScale exactScalarVal exactScalarValLo exactA
  simp only [show 474 + d < 530 by omega, show 474 + d ≠ 0 by omega, show 474 + d ≠ 1 by omega,
    show 474 + d ≠ 2 by omega, show 474 + d ≠ 3 by omega, show ¬(474 + d < 26) by omega,
    show 474 + d ≠ 26 by omega, show 474 + d ≠ 27 by omega, show 474 + d ≠ 28 by omega,
    show ¬(474 + d < 45) by omega, show ¬(474 + d < 72) by omega, show 474 + d ≠ 72 by omega,
    show ¬(474 + d < 465) by omega, show ¬(474 + d < 473) by omega, show 474 + d ≠ 473 by omega,
    show 474 + d < 511 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- The exact value stored at `idxOneMinusTPow`. -/
theorem exactScalarVal_idxOneMinusTPow (g : ℕ) (H : ℤ) (s x : ℝ) {k : ℕ} (hk : k < 16) :
    exactScalarVal g H s x (idxOneMinusTPow k) = (1 - (exactA g H s x) ^ 2) ^ (k + 1) := by
  unfold idxOneMinusTPow exactScalarVal exactScalarValLo exactA
  simp only [show 511 + k < 530 by omega, show 511 + k ≠ 0 by omega, show 511 + k ≠ 1 by omega,
    show 511 + k ≠ 2 by omega, show 511 + k ≠ 3 by omega, show ¬(511 + k < 26) by omega,
    show 511 + k ≠ 26 by omega, show 511 + k ≠ 27 by omega, show 511 + k ≠ 28 by omega,
    show ¬(511 + k < 45) by omega, show ¬(511 + k < 72) by omega, show 511 + k ≠ 72 by omega,
    show ¬(511 + k < 465) by omega, show ¬(511 + k < 473) by omega, show 511 + k ≠ 473 by omega,
    show ¬(511 + k < 511) by omega, show 511 + k < 527 by omega, ↓reduceIte, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- The exact value stored at `idxCutScaleOMT`. -/
theorem exactScalarVal_idxCutScaleOMT (g : ℕ) (H : ℤ) (s x : ℝ) {w : ℕ} (hw : w < 3) :
    exactScalarVal g H s x (idxCutScaleOMT w) =
      (1 - (exactA g H s x) ^ 2) *
        exactScalarVal g H s x (idxCutScale (if w = 0 then 22 else if w = 1 then 10 else 8)) := by
  have hd : (if w = 0 then 22 else if w = 1 then 10 else 8) < 37 := by split_ifs <;> omega
  rw [exactScalarVal_idxCutScale g H s x hd]
  unfold idxCutScaleOMT exactScalarVal exactScalarValLo exactA
  simp only [show 527 + w < 530 by omega, show 527 + w ≠ 0 by omega, show 527 + w ≠ 1 by omega,
    show 527 + w ≠ 2 by omega, show 527 + w ≠ 3 by omega, show ¬(527 + w < 26) by omega,
    show 527 + w ≠ 26 by omega, show 527 + w ≠ 27 by omega, show 527 + w ≠ 28 by omega,
    show ¬(527 + w < 45) by omega, show ¬(527 + w < 72) by omega, show 527 + w ≠ 72 by omega,
    show ¬(527 + w < 465) by omega, show ¬(527 + w < 473) by omega, show 527 + w ≠ 473 by omega,
    show ¬(527 + w < 511) by omega, show ¬(527 + w < 527) by omega, ↓reduceIte, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- The exact value stored at `idxOneMinusRPow`. -/
theorem exactScalarVal_idxOneMinusRPow (g : ℕ) (H : ℤ) (s x : ℝ) {k : ℕ} (hk : k < 36) :
    exactScalarVal g H s x (idxOneMinusRPow k) = (1 - (exactA g H s x) ^ 2000) ^ (k + 1) := by
  unfold idxOneMinusRPow exactScalarVal exactScalarValMid
  simp only [show ¬(530 + k < 530) by omega, show 530 + k < 698 by omega,
    show 530 + k < 566 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The exact value stored at `idxOneMinusRPow2`. -/
theorem exactScalarVal_idxOneMinusRPow2 (g : ℕ) (H : ℤ) (s x : ℝ) {e : ℕ} (he : e < 13) :
    exactScalarVal g H s x (idxOneMinusRPow2 e) = (1 - (exactA g H s x) ^ 2000) ^ (2 ^ e) := by
  unfold idxOneMinusRPow2
  by_cases h0 : e = 0
  · subst h0; simpa using exactScalarVal_idxOneMinusRPow g H s x (k := 0) (by omega)
  · rw [ite_eq_right h0]
    unfold exactScalarVal exactScalarValMid
    simp only [show ¬(566 + (e - 1) < 530) by omega, show 566 + (e - 1) < 698 by omega,
      show ¬(566 + (e - 1) < 566) by omega, show 566 + (e - 1) < 578 by omega, ↓reduceIte]
    rw [show 566 + (e - 1) - 565 = e by omega]

/-- The exact value stored at `idxOMRExpStep`. -/
theorem exactScalarVal_idxOMRExpStep (g : ℕ) (H : ℤ) (s x : ℝ) (w : Fin 3) {bit : ℕ}
    (hb : bit < 13) :
    exactScalarVal g H s x (idxOMRExpStep w.val bit) =
      (1 - (exactA g H s x) ^ 2000) ^ (omrTargetExp w % 2 ^ (bit + 1)) := by
  have hw := w.isLt
  unfold idxOMRExpStep exactScalarVal exactScalarValMid
  simp only [show ¬(578 + w.val * 13 + bit < 530) by omega,
    show 578 + w.val * 13 + bit < 698 by omega, show ¬(578 + w.val * 13 + bit < 566) by omega,
    show ¬(578 + w.val * 13 + bit < 578) by omega, show 578 + w.val * 13 + bit < 617 by omega,
    ↓reduceIte, ↓reduceDIte]
  have h1 : (⟨(578 + w.val * 13 + bit - 578) / 13, by omega⟩ : Fin 3) = w :=
    Fin.ext (by dsimp; omega)
  have h2 : (578 + w.val * 13 + bit - 578) % 13 = bit := by omega
  rw [h1, h2]

/-- The exact value stored at `idxOMRExp`. -/
theorem exactScalarVal_idxOMRExp (g : ℕ) (H : ℤ) (s x : ℝ) (w : Fin 3) :
    exactScalarVal g H s x (idxOMRExp w.val) =
      (1 - (exactA g H s x) ^ 2000) ^ (omrTargetExp w) := by
  unfold idxOMRExp
  rw [exactScalarVal_idxOMRExpStep g H s x w (by omega), Nat.mod_eq_of_lt (omrTargetExp_lt w)]

/-- The exact value stored at `idxOMRL`. -/
theorem exactScalarVal_idxOMRL (g : ℕ) (H : ℤ) (s x : ℝ) {k : ℕ} (hk : k < 37) :
    exactScalarVal g H s x (idxOMRL k) = (1 - (exactA g H s x) ^ 2000) ^ (2934 + k) := by
  unfold idxOMRL exactScalarVal exactScalarValMid
  simp only [show ¬(617 + k < 530) by omega, show 617 + k < 698 by omega,
    show ¬(617 + k < 566) by omega, show ¬(617 + k < 578) by omega,
    show ¬(617 + k < 617) by omega, show 617 + k < 654 by omega, ↓reduceIte, ↓reduceDIte,
    Nat.add_sub_cancel_left]

/-- The exact value stored at `idxOMRR`. -/
theorem exactScalarVal_idxOMRR (g : ℕ) (H : ℤ) (s x : ℝ) {k : ℕ} (hk : k < 37) :
    exactScalarVal g H s x (idxOMRR k) = (1 - (exactA g H s x) ^ 2000) ^ (1944 + k) := by
  unfold idxOMRR exactScalarVal exactScalarValMid
  simp only [show ¬(654 + k < 530) by omega, show 654 + k < 698 by omega,
    show ¬(654 + k < 566) by omega, show ¬(654 + k < 578) by omega,
    show ¬(654 + k < 617) by omega, show ¬(654 + k < 654) by omega,
    show 654 + k < 691 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- The exact value stored at `idxRhsLinear`. -/
theorem exactScalarVal_idxRhsLinear (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxRhsLinear =
      exactScalarVal g H s x (idxScaleE 0) * (1 - (exactA g H s x) ^ 2000) ^ 4950 := by
  rw [exactScalarVal_idxScaleE g H s x (by omega)]
  unfold idxRhsLinear exactScalarVal exactScalarValMid
  simp only [show ¬(691 < 530) by omega, show 691 < 698 by omega, show ¬(691 < 566) by omega,
    show ¬(691 < 578) by omega, show ¬(691 < 617) by omega, show ¬(691 < 654) by omega,
    show ¬(691 < 691) by omega, ↓reduceIte, ↓reduceDIte]

/-- The exact value stored at `idxRhsCubic`. -/
theorem exactScalarVal_idxRhsCubic (g : ℕ) (H : ℤ) (s x : ℝ) :
    exactScalarVal g H s x idxRhsCubic =
      exactScalarVal g H s x (idxScaleE 1) * (1 - (exactA g H s x) ^ 2000) ^ 4950 := by
  rw [exactScalarVal_idxScaleE g H s x (by omega)]
  unfold idxRhsCubic exactScalarVal exactScalarValMid
  simp only [show ¬(692 < 530) by omega, show 692 < 698 by omega, show ¬(692 < 566) by omega,
    show ¬(692 < 578) by omega, show ¬(692 < 617) by omega, show ¬(692 < 654) by omega,
    show ¬(692 < 691) by omega, show (692 : ℕ) ≠ 691 by omega, ↓reduceIte, ↓reduceDIte]

/-- The exact value stored at `idxRHSBase`. -/
theorem exactScalarVal_idxRHSBase (g : ℕ) (H : ℤ) (s x : ℝ) (w : Fin 5) :
    exactScalarVal g H s x (idxRHSBase w.val) =
      let r1 := exactScalarVal g H s x idxRhsLinear
      let r3 := exactScalarVal g H s x idxRhsCubic
      let t := (exactA g H s x) ^ 2
      match w with
      | ⟨0, _⟩ => r3 * (1 - t) ^ 16
      | ⟨1, _⟩ => r1 * (1 - t) ^ 12
      | ⟨2, _⟩ => r1 * (1 - t) ^ 6
      | ⟨3, _⟩ => r3 * (1 - t) ^ 6
      | ⟨4, _⟩ => r3 * (1 - t) ^ 6 * t := by
  have hw := w.isLt
  rw [exactScalarVal_idxRhsLinear, exactScalarVal_idxRhsCubic,
    exactScalarVal_idxScaleE g H s x (i := 0) (by omega),
    exactScalarVal_idxScaleE g H s x (i := 1) (by omega)]
  unfold idxRHSBase exactScalarVal exactScalarValMid
  simp only [show ¬(693 + w.val < 530) by omega, show 693 + w.val < 698 by omega,
    show ¬(693 + w.val < 566) by omega, show ¬(693 + w.val < 578) by omega,
    show ¬(693 + w.val < 617) by omega, show ¬(693 + w.val < 654) by omega,
    show ¬(693 + w.val < 691) by omega, show 693 + w.val ≠ 691 by omega,
    show 693 + w.val ≠ 692 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
  fin_cases w <;> simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
    show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega]

/-- The exact value stored at `idxLayerC`. -/
theorem exactScalarVal_idxLayerC (g : ℕ) (H : ℤ) (s x : ℝ) {j : ℕ} (hj : j < 55) :
    exactScalarVal g H s x (idxLayerC j) =
      let v := ((j + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 4000
      v * (1 - 2 * v) := by
  unfold idxLayerC exactScalarVal exactScalarValHi
  simp only [show ¬(698 + j < 530) by omega, show ¬(698 + j < 698) by omega,
    show 698 + j < 753 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The exact value stored at `idxLayerOptNum`. -/
theorem exactScalarVal_idxLayerOptNum (g : ℕ) (H : ℤ) (s x : ℝ) {j : ℕ} (hj : j < 55) :
    exactScalarVal g H s x (idxLayerOptNum j) =
      let v := ((j + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 4000
      ((j + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 2000 * (1 - 2 * v) := by
  unfold idxLayerOptNum exactScalarVal exactScalarValHi
  simp only [show ¬(753 + j < 530) by omega, show ¬(753 + j < 698) by omega,
    show ¬(753 + j < 753) by omega, show 753 + j < 808 by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- The exact value stored at `idxLayerOptY`. -/
theorem exactScalarVal_idxLayerOptY (g : ℕ) (H : ℤ) (s x : ℝ) (j : Fin siteMainLayers) :
    exactScalarVal g H s x (idxLayerOptY j.val) =
      let r := (exactA g H s x) ^ 2000
      ((j.val + 1 : ℕ) : ℝ) * r * (1 - 2 * layerV r j) / layerB r j := by
  have hj := j.isLt; unfold siteMainLayers at hj
  have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
  unfold idxLayerOptY exactScalarVal exactScalarValHi layerB layerV
  simp only [show ¬(808 + j.val < 530) by omega, show ¬(808 + j.val < 698) by omega,
    show ¬(808 + j.val < 753) by omega, show ¬(808 + j.val < 808) by omega,
    show 808 + j.val < 863 by omega, ↓reduceIte, Nat.add_sub_cancel_left, hr2]

/-- The exact value stored at `idxLagPrefix`. -/
theorem exactScalarVal_idxLagPrefix (g : ℕ) (H : ℤ) (s x : ℝ) {j : ℕ} (hj : j < 55) :
    exactScalarVal g H s x (idxLagPrefix j) =
      ∏ i ∈ range (j + 1), (1 - ((i + 1 : ℕ) : ℝ) * (exactA g H s x) ^ 4000) := by
  unfold idxLagPrefix exactScalarVal exactScalarValHi
  simp only [show ¬(863 + j < 530) by omega, show ¬(863 + j < 698) by omega,
    show ¬(863 + j < 753) by omega, show ¬(863 + j < 808) by omega,
    show ¬(863 + j < 863) by omega, show 863 + j < 918 by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

/-- The exact value stored at `idxLagProd`. -/
theorem exactScalarVal_idxLagProd (g : ℕ) (H : ℤ) (s x : ℝ) (j : Fin siteMainLayers) :
    exactScalarVal g H s x (idxLagProd j.val) =
      ∏ i ∈ univ.erase j, (1 - layerV ((exactA g H s x) ^ 2000) i) := by
  have hj := j.isLt; unfold siteMainLayers at hj
  have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
  unfold idxLagProd exactScalarVal exactScalarValHi layerV
  simp only [show ¬(918 + j.val < 530) by omega, show ¬(918 + j.val < 698) by omega,
    show ¬(918 + j.val < 753) by omega, show ¬(918 + j.val < 808) by omega,
    show ¬(918 + j.val < 863) by omega, show ¬(918 + j.val < 918) by omega,
    show 918 + j.val < 973 by omega, ↓reduceIte, ↓reduceDIte, hr2]
  have hj_eq : (⟨918 + j.val - 918, by unfold siteMainLayers; omega⟩ : Fin siteMainLayers) = j :=
    Fin.ext (by dsimp; omega)
  rw [hj_eq]

/-- The exact value stored at `idxLagBHalf`. -/
theorem exactScalarVal_idxLagBHalf (g : ℕ) (H : ℤ) (s x : ℝ) (j : Fin siteMainLayers) {o : ℕ}
    (ho : o < 19) :
    exactScalarVal g H s x (idxLagBHalf j.val o) =
      let r := (exactA g H s x) ^ 2000
      (∏ i ∈ univ.erase j, (1 - layerV r i)) * (layerB r j) ^ o / 2 := by
  have hj := j.isLt; unfold siteMainLayers at hj
  have hr2 : ((exactA g H s x) ^ 2000) ^ 2 = (exactA g H s x) ^ 4000 := by rw [← pow_mul]
  unfold idxLagBHalf exactScalarVal exactScalarValHi layerB layerV
  simp only [show ¬(973 + j.val * 19 + o < 530) by omega,
    show ¬(973 + j.val * 19 + o < 698) by omega, show ¬(973 + j.val * 19 + o < 753) by omega,
    show ¬(973 + j.val * 19 + o < 808) by omega, show ¬(973 + j.val * 19 + o < 863) by omega,
    show ¬(973 + j.val * 19 + o < 918) by omega, show ¬(973 + j.val * 19 + o < 973) by omega,
    show 973 + j.val * 19 + o < 2018 by omega, ↓reduceIte, ↓reduceDIte, hr2]
  have h1 : (⟨(973 + j.val * 19 + o - 973) / 19,
      by unfold siteMainLayers; omega⟩ : Fin siteMainLayers) = j :=
    Fin.ext (by dsimp; omega)
  have h1' : (973 + j.val * 19 + o - 973) / 19 = j.val := by omega
  have h2 : (973 + j.val * 19 + o - 973) % 19 = o := by omega
  rw [h1, h1', h2]

end Percolation.SiteMain
