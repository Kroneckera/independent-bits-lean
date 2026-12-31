/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.PellMatiyasevic.StepDown
public import Mathlib.Tactic.LinearCombination

/-!
# Diophantine definitions of `C = ψ_A(B)` by step-down (Jones (1982), Lemmas 2.27 and 2.28)

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571, §2, expresses
"`C` is the member of index `B` of the solutions of the Pell equation" by equations between
unknowns. This file proves the two forms that his constructions use: Lemma 2.27, where one product
of three numbers is a square (§3, few unknowns), and Lemma 2.28 with separate Pell equations (§5,
low degree). The mathematics is in `Mrdp.NumberTheory.PellMatiyasevic.StepDown`.

## Conventions

* Jones's `ψ_A(n)`, `χ_A(n)` (the solutions of `x² − (A² − 1)y² = 1`) are Mathlib's `Pell.yn`,
  `Pell.xn`, which take a proof of `1 < A`. "`C = ψ_A(n)`" is written `Pell.yn hA n = C`, or
  `∃ hA : 1 < A, Pell.yn hA n = C` when `A` is itself an unknown.
* All unknowns and parameters are natural numbers; every equation, divisibility and inequality
  in which Jones has a sign is stated in `ℤ`, after casting. "`X = □`" is `IsSquare` in `ℤ`.

## Main statements

* `Mrdp.Jones.yn_eq_iff_exists_isSquare_and_dvd` (Lemma 2.27);
* `Mrdp.Jones.yn_eq_iff_exists_pell_squares_of_sq_eq` (Lemma 2.28 in the form of §5, corrected).
-/

@[expose] public section

namespace Mrdp.Jones

/-! ### The index and the quotients of the step-down -/

/-- Given `A² ≤ X` (in `ℤ`) and `0 < F`, there is a natural `G` with `G = A + F²(X − A)` and
`A < G`. -/
private theorem exists_G_data {A F : ℕ} {X : ℤ} (hA : 1 < A) (hF : 0 < F) (hX : (A : ℤ) ^ 2 ≤ X) :
    ∃ G : ℕ, (G : ℤ) = (A : ℤ) + (F : ℤ) ^ 2 * (X - A) ∧ A < G := by
  have hA2 : (2 : ℤ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  have hF1 : (1 : ℤ) ≤ (F : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ F := by exact_mod_cast (show 1 ≤ F by omega)
    nlinarith
  have hX1 : (1 : ℤ) ≤ X - A := by nlinarith
  have hpos : (A : ℤ) < (A : ℤ) + (F : ℤ) ^ 2 * (X - A) := by nlinarith
  have hval : (0 : ℤ) ≤ (A : ℤ) + (F : ℤ) ^ 2 * (X - A) := by linarith
  refine ⟨((A : ℤ) + (F : ℤ) ^ 2 * (X - A)).toNat, Int.toNat_of_nonneg hval, ?_⟩
  have h := Int.toNat_of_nonneg hval
  have : (A : ℤ) < (((A : ℤ) + (F : ℤ) ^ 2 * (X - A)).toNat : ℤ) := by
    rw [h]; exact hpos
  exact_mod_cast this


/-- Necessity of the `H, I` part of the step-down: if `G ≡ 1 (mod C)`, `G ≡ A (mod F)` and
`1 < A < G`, then `ψ_G(B) = B + jC` with `j > 0` and `χ_G(B) = χ_A(B) + oF` with `o > 0`. -/
private theorem exists_yn_eq_add_and_xn_eq_add {A B C F G : ℕ} (hA : 1 < A) (hG : 1 < G)
    (hAG : A < G) (hB : 1 < B) (hGC : G ≡ 1 [MOD C]) (hGF : G ≡ A [MOD F]) :
    ∃ j, 0 < j ∧ Pell.yn hG B = B + j * C ∧
      ∃ o, 0 < o ∧ Pell.xn hG B = Pell.xn hA B + o * F := by
  have hy : B < Pell.yn hG B := by
    have := Pell.two_mul_le_yn hG hB
    omega
  have hx : Pell.xn hA B < Pell.xn hG B := Pell.xn_lt_xn_of_lt hA hG hAG (by omega)
  have hC : C ∣ G - 1 := (Nat.modEq_iff_dvd' hG.le).1 hGC.symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hy.le).1 ((Pell.yn_modEq_a_sub_one hG B).of_dvd hC).symm
  obtain ⟨o, ho⟩ := (Nat.modEq_iff_dvd' hx.le).1 (Pell.xy_modEq_of_modEq hA hG hGF.symm B).1
  refine ⟨j, Nat.pos_of_ne_zero ?_, by rw [mul_comm]; omega,
    o, Nat.pos_of_ne_zero ?_, by rw [mul_comm]; omega⟩
  · rintro rfl
    omega
  · rintro rfl
    omega

/-! ### Lemma 2.28: separate Pell equations -/

/-- If `F² = (A² − 1)E² + 1` with `1 ≤ E`, then `A² ≤ F²`. -/
private theorem sq_le_of_step {A E F : ℕ} (hA : 1 < A) (hE : 0 < E)
    (hF : (F : ℤ) ^ 2 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 + 1) : (A : ℤ) ^ 2 ≤ (F : ℤ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ (E : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
    nlinarith
  have h2 : (0 : ℤ) ≤ (A : ℤ) ^ 2 - 1 := by
    have : (2 : ℤ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
    nlinarith
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]

/-- The congruences of the step-down: if `C ∣ E`, `F² = (A² − 1)E² + 1` and `G = A + F²(F² − A)`,
then `G ≡ 1 (mod C)` and `G ≡ A (mod F)`. -/
private theorem stepDown_modEq {A C E F G : ℕ} (hCE : (C : ℤ) ∣ E)
    (hF : (F : ℤ) ^ 2 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 + 1)
    (hG : (G : ℤ) = A + (F : ℤ) ^ 2 * ((F : ℤ) ^ 2 - A)) :
    G ≡ 1 [MOD C] ∧ G ≡ A [MOD F] := by
  refine ⟨(Nat.modEq_iff_dvd.2 ?_).symm, Nat.modEq_iff_dvd.2 ⟨-((F : ℤ) * ((F : ℤ) ^ 2 - A)), ?_⟩⟩
  · have hF1 : (C : ℤ) ∣ (F : ℤ) ^ 2 - 1 := by
      rw [show (F : ℤ) ^ 2 - 1 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 by linear_combination hF]
      exact dvd_mul_of_dvd_right (dvd_pow hCE two_ne_zero) _
    rw [Nat.cast_one, show (G : ℤ) - 1 = ((F : ℤ) ^ 2 - 1) * ((F : ℤ) ^ 2 + 1 - A) by
      linear_combination hG]
    exact dvd_mul_of_dvd_left hF1 _
  · linear_combination -hG

/-- **Jones (1982), Lemma 2.28 in the form of §5** ((D31)–(D37), corrected): for `1 < A`,
`1 < B ≤ C` with `2B ≤ C` or `B` odd, and any `D` with `D² = (A² − 1)C² + 1`, `C = ψ_A(B)` if and
only if there are positive `i, j, o` (and `E, F, G, H, I`) with `I = D + oF`, `E = iC²`,
`F² = (A² − 1)E² + 1`, `G = A + F²(F² − A)`, `H = B + jC`, `I² = (G² − 1)H² + 1`.

Jones's (D33) reads `E = iC² + 1` and (D37) `I² = (G − 1)H² + 1`; his remark after Lemma 2.28
reads `G = A² + F²(F² − A)`. The forms here are the ones for which the step-down works. -/
theorem yn_eq_iff_exists_pell_squares_of_sq_eq {A B C D : ℕ} (hA : 1 < A) (hB : 1 < B)
    (hBC : B ≤ C) (hpar : 2 * B ≤ C ∨ Odd B) (hD : (D : ℤ) ^ 2 = ((A : ℤ) ^ 2 - 1) * C ^ 2 + 1) :
    Pell.yn hA B = C ↔
      ∃ (i j o E F G H I : ℕ), 0 < i ∧ 0 < j ∧ 0 < o ∧
        I = D + o * F ∧                                            -- (D31)
        E = i * C ^ 2 ∧                                            -- (D33), corrected
        (F : ℤ) ^ 2 = ((A : ℤ) ^ 2 - 1) * E ^ 2 + 1 ∧              -- (D34)
        (G : ℤ) = A + (F : ℤ) ^ 2 * ((F : ℤ) ^ 2 - A) ∧            -- (D35)
        H = B + j * C ∧                                            -- (D36)
        (I : ℤ) ^ 2 = ((G : ℤ) ^ 2 - 1) * H ^ 2 + 1 := by          -- (D37), corrected
  have hC0 : 0 < C := by omega
  constructor
  · intro hC
    -- `E = ψ_A(q)` is a multiple of `C²`, and `F = χ_A(q)`
    obtain ⟨q, hq, i, hi⟩ := Pell.exists_pos_dvd_yn hA (pow_pos hC0 2)
    have hE0 : 0 < Pell.yn hA q := hq.trans_le (Pell.yn_ge_n hA q)
    have hF := Pell.xn_sq_eq hA q
    have hCE : (C : ℤ) ∣ Pell.yn hA q := ⟨C * i, by rw [hi]; push_cast; ring⟩
    obtain ⟨G, hG, hAG⟩ := exists_G_data hA (Pell.x_pos hA q) (sq_le_of_step hA hE0 hF)
    obtain ⟨hGC, hGF⟩ := stepDown_modEq hCE hF hG
    have hG1 : 1 < G := hA.trans hAG
    obtain ⟨j, hj, hH, o, ho, hI⟩ := exists_yn_eq_add_and_xn_eq_add hA hG1 hAG hB hGC hGF
    refine ⟨i, j, o, Pell.yn hA q, Pell.xn hA q, G, Pell.yn hG1 B, Pell.xn hG1 B,
      Nat.pos_of_ne_zero ?_, hj, ho, ?_, by rw [hi, mul_comm], hF, hG, hH, Pell.xn_sq_eq hG1 B⟩
    · rintro rfl
      omega
    · rw [hI, Pell.xn_eq_of_sq_eq hA (x := D) (n := B) (by rw [hC]; exact hD)]
  · rintro ⟨i, j, o, E, F, G, H, I, hi, -, -, hID, hE, hF, hG, hH, hI⟩
    have hE0 : 0 < E := hE ▸ Nat.mul_pos hi (pow_pos hC0 2)
    obtain ⟨hGC, hGF⟩ := stepDown_modEq (C := C) ⟨i * C, by rw [hE]; push_cast; ring⟩ hF hG
    have hAF := sq_le_of_step hA hE0 hF
    have hG1 : 1 < G := by
      have h1 : (1 : ℤ) < A := by exact_mod_cast hA
      have h2 : (0 : ℤ) ≤ (F : ℤ) ^ 2 * ((F : ℤ) ^ 2 - A) :=
        mul_nonneg (sq_nonneg _) (by nlinarith)
      have : (1 : ℤ) < G := by rw [hG]; linarith
      exact_mod_cast this
    -- `C`, `E`, `H` are members of the sequences `ψ_A`, `ψ_A`, `ψ_G`, with roots `D`, `F`, `I`
    obtain ⟨p, rfl⟩ := Pell.exists_yn_eq_of_isSquare hA ⟨(D : ℤ), by rw [← hD, sq]⟩
    obtain ⟨q, rfl⟩ := Pell.exists_yn_eq_of_isSquare hA ⟨(F : ℤ), by rw [← hF, sq]⟩
    obtain ⟨r, rfl⟩ := Pell.exists_yn_eq_of_isSquare hG1 ⟨(I : ℤ), by rw [← hI, sq]⟩
    obtain rfl := Pell.xn_eq_of_sq_eq hA hD
    obtain rfl := Pell.xn_eq_of_sq_eq hA hF
    obtain rfl := Pell.xn_eq_of_sq_eq hG1 hI
    have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hE0
    have hcq : Pell.yn hA p ∣ q := Pell.dvd_of_ysq_dvd hA ⟨i, by rw [hE]; ring⟩
    rw [Pell.eq_of_xn_modEq_of_modEq hA hG1 hB hBC hpar hq hcq hGC hGF
      (by rw [hH]; exact (Nat.add_mul_modulus_modEq_iff).2 rfl)
      (by rw [hID]; exact (Nat.add_mul_modulus_modEq_iff).2 rfl)]

/-! ### Lemma 2.27: one product is a square -/

/-- If `a` is coprime to `c` and `a ∣ b − c` in `ℤ`, then `a` is coprime to `b`. -/
private theorem coprime_of_int_dvd_sub {a b c : ℕ} (hc : Nat.Coprime a c)
    (h : (a : ℤ) ∣ (b : ℤ) - c) :
    Nat.Coprime a b := by
  obtain ⟨k, hk⟩ := h
  have h1 : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  have h2 : IsCoprime (a : ℤ) ((c : ℤ) + a * k) := h1.add_mul_left_right k
  have hb : (b : ℤ) = (c : ℤ) + a * k := by linarith
  rw [← hb] at h2
  exact Nat.isCoprime_iff_coprime.1 h2

/-- If the product of three pairwise coprime naturals is a square, each factor is a square. -/
private theorem isSquare_of_mul_three_coprime {D F I : ℕ} (hDF : Nat.Coprime D F)
    (hDI : Nat.Coprime D I) (hFI : Nat.Coprime F I) (h : IsSquare (D * F * I)) :
    IsSquare D ∧ IsSquare F ∧ IsSquare I := by
  obtain ⟨r, hr⟩ := h
  have h2 : D * F * I = r ^ 2 := by rw [hr, sq]
  have hDFI : Nat.Coprime (D * F) I := Nat.coprime_mul_iff_left.2 ⟨hDI, hFI⟩
  have uI : IsUnit (gcd I (D * F)) := Nat.isUnit_iff.2 hDFI.symm.gcd_eq_one
  have uDF : IsUnit (gcd (D * F) I) := Nat.isUnit_iff.2 hDFI.gcd_eq_one
  have uD : IsUnit (gcd D F) := Nat.isUnit_iff.2 hDF.gcd_eq_one
  have uF : IsUnit (gcd F D) := Nat.isUnit_iff.2 hDF.symm.gcd_eq_one
  obtain ⟨i0, hi0⟩ := exists_eq_pow_of_mul_eq_pow uI (show I * (D * F) = r ^ 2 by rw [← h2]; ring)
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow uDF h2
  obtain ⟨d0, hd0⟩ := exists_eq_pow_of_mul_eq_pow uD ht
  obtain ⟨f0, hf0⟩ := exists_eq_pow_of_mul_eq_pow uF (show F * D = t ^ 2 by rw [mul_comm]; exact ht)
  exact ⟨⟨d0, by rw [hd0, sq]⟩, ⟨f0, by rw [hf0, sq]⟩, ⟨i0, by rw [hi0, sq]⟩⟩

/-- The step-down value `D = (A² − 1)C² + 1` with `C > 0` satisfies `A² ≤ D`. -/
private theorem sq_le_stepDown_D {A C D : ℕ} (hA : 1 < A) (hC : 0 < C)
    (hD : (D : ℤ) = ((A : ℤ) ^ 2 - 1) * (C : ℤ) ^ 2 + 1) : (A : ℤ) ^ 2 ≤ D := by
  have h2 : (2 : ℤ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  have hC1 : (1 : ℤ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hA21 : (0 : ℤ) ≤ (A : ℤ) ^ 2 - 1 := by nlinarith
  have hC21 : (0 : ℤ) ≤ (C : ℤ) ^ 2 - 1 := by nlinarith
  rw [hD]
  nlinarith [mul_nonneg hA21 hC21]

/-- For the step-down value `D = (A² − 1)C² + 1` with `C > 0`: `A ≤ C·D` and `A² ≤ C·D + 1`. -/
private theorem le_mul_stepDown_D {A C D : ℕ} (hA : 1 < A) (hC : 0 < C)
    (hD : (D : ℤ) = ((A : ℤ) ^ 2 - 1) * (C : ℤ) ^ 2 + 1) :
    (A : ℤ) ^ 2 ≤ (C : ℤ) * D + 1 ∧ (A : ℤ) ≤ (C : ℤ) * D := by
  have h1 := sq_le_stepDown_D hA hC hD
  have hC1 : (1 : ℤ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hD0 : (0 : ℤ) ≤ D := by positivity
  have h2 : (D : ℤ) ≤ (C : ℤ) * D := by nlinarith
  have hA1 : (A : ℤ) ≤ (A : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Jones (1982), Lemma 2.27** (`DFI` is a square; the step-down modulo `C`): for `1 < A`,
`1 < B ≤ C` with `2B ≤ C` or `B` odd, and any `J > 0`, `C = ψ_A(B)` if and only if there are
positive `i, j` with (A1) `DFI = □`, `F ∣ H − C`, where (A2)–(A7) define
`D = (A² − 1)C² + 1`, `E = iJDC²`, `F = (A² − 1)E² + 1`, `G = A + F(CD + 1 − A)`, `H = B + jC`,
`I = (G² − 1)H² + 1`.

The necessity takes `D = x_B²`, `F = x_q²` with `J D C² ∣ y_q`, and `G = A + F(CD + 1 − A)`; the
sufficiency splits `DFI` into squares (pairwise coprime), reads off `C = y_p`, `E = y_q`,
`H = y_r(G)` and applies `Pell.eq_of_yn_modEq_of_modEq`. -/
theorem yn_eq_iff_exists_isSquare_and_dvd {A B C : ℕ} (J : ℕ) (hA : 1 < A) (hB : 1 < B)
    (hBC : B ≤ C) (hpar : 2 * B ≤ C ∨ Odd B) (hJ : 0 < J) :
    Pell.yn hA B = C ↔
      ∃ (i j D E F G H I : ℕ), 0 < i ∧ 0 < j ∧
        IsSquare ((D : ℤ) * F * I) ∧ (F : ℤ) ∣ (H : ℤ) - C ∧      -- (A1)
        (D : ℤ) = ((A : ℤ) ^ 2 - 1) * C ^ 2 + 1 ∧                  -- (A2)
        E = i * J * D * C ^ 2 ∧                                    -- (A3)
        (F : ℤ) = ((A : ℤ) ^ 2 - 1) * E ^ 2 + 1 ∧                  -- (A4)
        (G : ℤ) = A + F * ((C : ℤ) * D + 1 - A) ∧                  -- (A5)
        H = B + j * C ∧                                            -- (A6)
        (I : ℤ) = ((G : ℤ) ^ 2 - 1) * H ^ 2 + 1 := by              -- (A7)
  have hC0 : 0 < C := by omega
  have hA2 : (2 : ℤ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  constructor
  · intro hC
    obtain ⟨D, hDdef⟩ : ∃ D : ℕ, D = Pell.xn hA B ^ 2 := ⟨_, rfl⟩
    have hDz : (D : ℤ) = ((A : ℤ) ^ 2 - 1) * (C : ℤ) ^ 2 + 1 := by
      rw [hDdef]; push_cast; rw [← hC]; exact Pell.xn_sq_eq hA B
    have hDpos : 0 < D := by
      have h1 := sq_le_stepDown_D hA hC0 hDz
      have : (0 : ℤ) < D := by
        have h2 : (0 : ℤ) < (A : ℤ) ^ 2 := pow_pos (by linarith) 2
        linarith
      exact_mod_cast this
    obtain ⟨q, hq, ⟨i, hi⟩⟩ :=
      Pell.exists_pos_dvd_yn hA (Nat.mul_pos (Nat.mul_pos hJ hDpos) (pow_pos hC0 2))
    obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = Pell.yn hA q := ⟨_, rfl⟩
    have hEpos : 0 < E := by
      have h := Pell.strictMono_y hA hq
      rw [Pell.yn_zero] at h
      rw [hEdef]; exact h
    have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hi; omega)
    have hEeq : E = i * J * D * C ^ 2 := by rw [hEdef, hi]; ring
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ, F = Pell.xn hA q ^ 2 := ⟨_, rfl⟩
    have hFz : (F : ℤ) = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 + 1 := by
      rw [hFdef, hEdef]; push_cast; exact Pell.xn_sq_eq hA q
    obtain ⟨G, hGz, hAG⟩ := exists_G_data (X := (C : ℤ) * D + 1) hA (Pell.x_pos hA q)
      (le_mul_stepDown_D hA hC0 hDz).1
    have hGF : (G : ℤ) = A + F * ((C : ℤ) * D + 1 - A) := by
      rw [hGz, hFdef]; push_cast; ring
    have hG1 : 1 < G := lt_trans hA hAG
    have hCE : C ^ 2 ∣ E := ⟨i * J * D, by rw [hEeq]; ring⟩
    have hCEz : (C : ℤ) ∣ (E : ℤ) := by
      exact_mod_cast dvd_trans (dvd_pow_self C two_ne_zero) hCE
    have hFm1 : (C : ℤ) ∣ (F : ℤ) - 1 := by
      have e : (F : ℤ) - 1 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 := by linear_combination hFz
      rw [e]; exact dvd_mul_of_dvd_right (dvd_pow hCEz two_ne_zero) _
    have hGC : G ≡ 1 [MOD C] := by
      apply Nat.modEq_iff_dvd.2
      have e : ((1 : ℕ) : ℤ) - (G : ℤ) = (C : ℤ) * (-(D : ℤ)) +
          (-((C : ℤ) * D + 1 - A)) * ((F : ℤ) - 1) := by
        push_cast; linear_combination (-1 : ℤ) * hGF
      rw [e]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hFm1 _)
    have hGA : G ≡ A [MOD F] := by
      apply Nat.modEq_iff_dvd.2
      exact ⟨-((C : ℤ) * D + 1 - A), by linear_combination (-1 : ℤ) * hGF⟩
    obtain ⟨j, hj0, hHj, -⟩ := exists_yn_eq_add_and_xn_eq_add hA hG1 hAG hB hGC hGA
    have hFH : (F : ℤ) ∣ (Pell.yn hG1 B : ℤ) - C := by
      have hmod : Pell.yn hG1 B ≡ C [MOD F] := by
        rw [← hC]; exact (Pell.xy_modEq_of_modEq hG1 hA hGA B).2
      have h := dvd_neg.2 (Nat.modEq_iff_dvd.1 hmod)
      rwa [neg_sub] at h
    refine ⟨i, j, D, E, F, G, Pell.yn hG1 B, Pell.xn hG1 B ^ 2, hi0, hj0, ?_, hFH, hDz, hEeq,
      hFz, hGF, hHj, ?_⟩
    · refine ⟨(Pell.xn hA B : ℤ) * Pell.xn hA q * Pell.xn hG1 B, ?_⟩
      rw [hDdef, hFdef]; push_cast; ring
    · push_cast; exact Pell.xn_sq_eq hG1 B
  · rintro ⟨i, j, D, E, F, G, H, I, hi, hj, hsq, hFH, hD, hE, hF, hG, hH, hI⟩
    have hDA : (A : ℤ) ^ 2 ≤ D := sq_le_stepDown_D hA hC0 hD
    have hDpos : 0 < D := by
      have : (0 : ℤ) < D := by
        have h2 : (0 : ℤ) < (A : ℤ) ^ 2 := pow_pos (by linarith) 2
        linarith
      exact_mod_cast this
    have hEpos : 0 < E := by
      rw [hE]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hi hJ) hDpos) (pow_pos hC0 2)
    have hA21 : (0 : ℤ) ≤ (A : ℤ) ^ 2 - 1 := by
      have : (1 : ℤ) ≤ (A : ℤ) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    have hFpos : 0 < F := by
      have : (0 : ℤ) < F := by
        have : (0 : ℤ) ≤ ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 :=
          mul_nonneg hA21 (by positivity)
        rw [hF]; linarith
      exact_mod_cast this
    obtain ⟨hAC2, hAC⟩ := le_mul_stepDown_D hA hC0 hD
    have hm : (1 : ℤ) ≤ (C : ℤ) * D + 1 - A := by linarith
    have hG1 : 1 < G := by
      have h1 : (1 : ℤ) ≤ F := by exact_mod_cast hFpos
      have h2 : (1 : ℤ) ≤ (F : ℤ) * ((C : ℤ) * D + 1 - A) := by
        have := mul_le_mul h1 hm zero_le_one (by linarith)
        linarith
      have : (1 : ℤ) < G := by rw [hG]; linarith
      exact_mod_cast this
    have hCE : C ^ 2 ∣ E := ⟨i * J * D, by rw [hE]; ring⟩
    have hCEz : (C : ℤ) ∣ (E : ℤ) := by
      exact_mod_cast dvd_trans (dvd_pow_self C two_ne_zero) hCE
    have hDE : D ∣ E := ⟨i * J * C ^ 2, by rw [hE]; ring⟩
    have hDEz : (D : ℤ) ∣ (E : ℤ) := by exact_mod_cast hDE
    have hFm1 : (C : ℤ) ∣ (F : ℤ) - 1 := by
      have e : (F : ℤ) - 1 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 := by linear_combination hF
      rw [e]; exact dvd_mul_of_dvd_right (dvd_pow hCEz two_ne_zero) _
    have hDF1 : (D : ℤ) ∣ (F : ℤ) - 1 := by
      have e : (F : ℤ) - 1 = ((A : ℤ) ^ 2 - 1) * (E : ℤ) ^ 2 := by linear_combination hF
      rw [e]; exact dvd_mul_of_dvd_right (dvd_pow hDEz two_ne_zero) _
    have hGm1 : (G : ℤ) - 1 = (C : ℤ) * D + ((F : ℤ) - 1) * ((C : ℤ) * D + 1 - A) := by
      linear_combination hG
    have hCG1 : (C : ℤ) ∣ (G : ℤ) - 1 := by
      rw [hGm1]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hFm1 _)
    have hDG1 : (D : ℤ) ∣ (G : ℤ) - 1 := by
      rw [hGm1]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left hDF1 _)
    have hDI1 : (D : ℤ) ∣ (I : ℤ) - 1 := by
      have e : (I : ℤ) - 1 = ((G : ℤ) - 1) * (((G : ℤ) + 1) * (H : ℤ) ^ 2) := by
        linear_combination hI
      rw [e]; exact dvd_mul_of_dvd_left hDG1 _
    have hcDF : Nat.Coprime D F :=
      coprime_of_int_dvd_sub (Nat.coprime_one_right D) (by push_cast; exact hDF1)
    have hcDI : Nat.Coprime D I :=
      coprime_of_int_dvd_sub (Nat.coprime_one_right D) (by push_cast; exact hDI1)
    have hFID : (F : ℤ) ∣ (I : ℤ) - D := by
      obtain ⟨a, ha⟩ := hFH
      have e1 : (G : ℤ) ^ 2 - (A : ℤ) ^ 2 = (F : ℤ) * ((C : ℤ) * D + 1 - A) * ((G : ℤ) + A) := by
        linear_combination ((G : ℤ) + A) * hG
      have e2 : (H : ℤ) ^ 2 - (C : ℤ) ^ 2 = (F : ℤ) * a * ((H : ℤ) + C) := by
        linear_combination ((H : ℤ) + C) * ha
      exact ⟨((C : ℤ) * D + 1 - A) * ((G : ℤ) + A) * (H : ℤ) ^ 2 +
        ((A : ℤ) ^ 2 - 1) * a * ((H : ℤ) + C), by
          linear_combination hI - hD + (H : ℤ) ^ 2 * e1 + ((A : ℤ) ^ 2 - 1) * e2⟩
    have hcFI : Nat.Coprime F I := coprime_of_int_dvd_sub hcDF.symm hFID
    have hGA : G ≡ A [MOD F] :=
      Nat.modEq_iff_dvd.2 ⟨-((C : ℤ) * D + 1 - A), by rw [hG]; ring⟩
    have hsqN : IsSquare (D * F * I) := by
      rw [← Int.isSquare_natCast_iff]; push_cast; exact hsq
    obtain ⟨hSD, hSF, hSI⟩ := isSquare_of_mul_three_coprime hcDF hcDI hcFI hsqN
    have hcGC : G ≡ 1 [MOD C] := by
      apply Nat.modEq_iff_dvd.2
      have h := dvd_neg.2 hCG1
      push_cast
      rwa [neg_sub] at h
    obtain ⟨d, hd⟩ := hSD
    obtain ⟨p, hp⟩ := Pell.exists_yn_eq_of_isSquare hA (y := C)
      ⟨(d : ℤ), by rw [← hD, hd, Nat.cast_mul]⟩
    subst hp
    obtain ⟨f, hf⟩ := hSF
    obtain ⟨q, hq⟩ := Pell.exists_yn_eq_of_isSquare hA (y := E)
      ⟨(f : ℤ), by rw [← hF, hf, Nat.cast_mul]⟩
    subst hq
    obtain ⟨s, hs⟩ := hSI
    obtain ⟨r, hr⟩ := Pell.exists_yn_eq_of_isSquare hG1 (y := H)
      ⟨(s : ℤ), by rw [← hI, hs, Nat.cast_mul]⟩
    subst hr
    have hq0 : 0 < q := Nat.pos_of_ne_zero (by
      rintro rfl
      rw [Pell.yn_zero] at hEpos
      exact lt_irrefl 0 hEpos)
    have hcq : Pell.yn hA p ∣ q := Pell.dvd_of_ysq_dvd hA (by rw [← sq]; exact hCE)
    have hFx : F = Pell.xn hA q ^ 2 := by
      have h1 : ((F : ℕ) : ℤ) = ((Pell.xn hA q : ℕ) : ℤ) ^ 2 := by
        rw [hF, Pell.xn_sq_eq hA q]
      exact_mod_cast h1
    have hxF : Pell.xn hA q ∣ F := ⟨Pell.xn hA q, by rw [hFx, sq]⟩
    have hxFz : ((Pell.xn hA q : ℕ) : ℤ) ∣ (F : ℤ) := by exact_mod_cast hxF
    have hga : G ≡ A [MOD Pell.xn hA q] := hGA.of_dvd hxF
    have hr' : Pell.yn hG1 r ≡ B [MOD Pell.yn hA p] :=
      Nat.modEq_iff_dvd.2 ⟨-(j : ℤ), by rw [hH]; push_cast; ring⟩
    have hy : Pell.yn hG1 r ≡ Pell.yn hA p [MOD Pell.xn hA q] := by
      have hFHx := dvd_trans hxFz hFH
      apply Nat.modEq_iff_dvd.2
      have h := dvd_neg.2 hFHx
      rwa [neg_sub] at h
    have hpB : p = B := Pell.eq_of_yn_modEq_of_modEq hA hG1 hB hBC hpar hq0 hcq hcGC hga hr' hy
    rw [hpB]

end Mrdp.Jones
