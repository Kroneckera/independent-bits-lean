/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.Cone

/-!
# Rational bounds for the exterior cone

The four role matrices are tested at the six vertices of the cone and at the two
symmetric endpoints. The tangent inequalities are checked with rational powers
cleared to integer powers.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

/-- Exact rational arithmetic for the `4 × 4` reference matrices `K_r` (`10⁻⁶ KInt`). -/
def KQ (r u v : Fin 4) : ℚ := (KInt r u v : ℚ) / 10 ^ 6

/-- Rational row-matrix multiplication `h * K_r` (computable without `Finset.sum`). -/
def mulMatQ (h : Fin 4 → ℚ) (H : Fin 4 → Fin 4 → ℚ) (v : Fin 4) : ℚ :=
  h 0 * H 0 v + h 1 * H 1 v + h 2 * H 2 v + h 3 * H 3 v

/-- Rational `LForm`, `hInner`, `GForm`. -/
def LFormQ (h : Fin 4 → ℚ) : ℚ := h 3 + (h 0 + h 1 + h 2) / 15

/-- Rational angular part `h i - mean3 h` for `i : Fin 3`. -/
def angPartQ (h : Fin 4 → ℚ) (i : Fin 3) : ℚ :=
  h i.castSucc - (h 0 + h 1 + h 2) / 3

/-- Rational inner product inducing `GFormQ` on `Fin 4 → ℚ`. -/
def hInnerQ (h k : Fin 4 → ℚ) : ℚ :=
  LFormQ h * LFormQ k +
    (angPartQ h 0 * angPartQ k 0 + angPartQ h 1 * angPartQ k 1 +
      angPartQ h 2 * angPartQ k 2) / 5

/-- Rational quadratic form `GFormQ h = hInnerQ h h` on `Fin 4 → ℚ`. -/
def GFormQ (h : Fin 4 → ℚ) : ℚ := hInnerQ h h

/-- Angular dispersion `D(H) = (1 / 2) ∑_{i=0}^2 G(H_{i,*} - H̄)` in `ℝ`. -/
noncomputable def dispMat (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  let mbar : Fin 4 → ℝ := fun v => (H 0 v + H 1 v + H 2 v) / 3
  (1 / 2 : ℝ) * ∑ i : Fin 3, GForm (fun v => H i.castSucc v - mbar v)

/-- Rational angular dispersion `D(H)` on `4 × 4` matrices over `ℚ`. -/
def dispMatQ (H : Fin 4 → Fin 4 → ℚ) : ℚ :=
  let mbar : Fin 4 → ℚ := fun v => (H 0 v + H 1 v + H 2 v) / 3
  (1 / 2 : ℚ) * (GFormQ (fun v => H 0 v - mbar v) + GFormQ (fun v => H 1 v - mbar v) +
    GFormQ (fun v => H 2 v - mbar v))

/-- Table (7) rational constant `A` per role `r ∈ {C, U₀, V₀, W₀}`. -/
def AQ : Fin 4 → ℚ := ![136 / 1000, 378 / 1000, 545 / 1000, 180 / 1000]
/-- Table (7) rational constant `B` per role `r`. -/
def BQ : Fin 4 → ℚ := ![135 / 1000, 214 / 1000, 328 / 1000, 117 / 1000]
/-- Table (7) rational constant `R` per role `r`. -/
def RQ : Fin 4 → ℚ := ![136 / 1000, 269 / 1000, 401 / 1000, 138 / 1000]
/-- Table (7) rational constant `D` per role `r`. -/
def DQ : Fin 4 → ℚ := ![57 / 100000, 265 / 10000, 487 / 10000, 37 / 10000]
/-- Table (7) rational constant `E` per role `r`. -/
def EQ : Fin 4 → ℚ := ![76 / 100000, 257 / 10000, 390 / 10000, 49 / 10000]

/-- Tangent table constant `Z` per role `r`. -/
def ZQ : Fin 4 → ℚ := ![1789193 / 10^8, 4537306 / 10^8, 10713737 / 10^8, 1335802 / 10^8]
/-- Tangent table constant `t₁` per role `r`. -/
def t1Q : Fin 4 → ℚ := ![1779512 / 10^8, 4553826 / 10^8, 10717558 / 10^8, 1327567 / 10^8]
/-- Tangent table constant `t₂` per role `r`. -/
def t2Q : Fin 4 → ℚ := ![1798267 / 10^8, 4520178 / 10^8, 10709308 / 10^8, 1343429 / 10^8]
/-- Tangent table constant `u₁` per role `r`. -/
def u1Q : Fin 4 → ℚ := ![4719 / 10^5, 9637 / 10^5, 18417 / 10^5, 3779 / 10^5]
/-- Tangent table constant `u₂` per role `r`. -/
def u2Q : Fin 4 → ℚ := ![4769 / 10^5, 9566 / 10^5, 18403 / 10^5, 3824 / 10^5]

/-- Tangent base point `w_r = ((s₁ + s₂) / 2) * K_r` in `ℚ`. -/
def wVecQ (r : Fin 4) : Fin 4 → ℚ :=
  mulMatQ (fun i => (symEndQ 0 i + symEndQ 1 i) / 2) (KQ r)

/-- Real cast of the tangent base point `wVecQ r`. -/
noncomputable def wVec (r : Fin 4) (i : Fin 4) : ℝ := (wVecQ r i : ℝ)

private theorem angular_rat_vert_r0 (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℚ) ≤ LFormQ (mulMatQ (coneVertQ k) (KQ 0)) ∧
      GFormQ (mulMatQ (coneVertQ k) (KQ 0)) ≤ (AQ 0 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ AQ 0 - 5 / 10 ^ 6 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, coneVertQ, LFormQ, angPartQ, hInnerQ, GFormQ, AQ]

private theorem angular_rat_vert_r1 (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℚ) ≤ LFormQ (mulMatQ (coneVertQ k) (KQ 1)) ∧
      GFormQ (mulMatQ (coneVertQ k) (KQ 1)) ≤ (AQ 1 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ AQ 1 - 5 / 10 ^ 6 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, coneVertQ, LFormQ, angPartQ, hInnerQ, GFormQ, AQ]

private theorem angular_rat_vert_r2 (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℚ) ≤ LFormQ (mulMatQ (coneVertQ k) (KQ 2)) ∧
      GFormQ (mulMatQ (coneVertQ k) (KQ 2)) ≤ (AQ 2 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ AQ 2 - 5 / 10 ^ 6 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, coneVertQ, LFormQ, angPartQ, hInnerQ, GFormQ, AQ]

private theorem angular_rat_vert_r3 (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℚ) ≤ LFormQ (mulMatQ (coneVertQ k) (KQ 3)) ∧
      GFormQ (mulMatQ (coneVertQ k) (KQ 3)) ≤ (AQ 3 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ AQ 3 - 5 / 10 ^ 6 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, coneVertQ, LFormQ, angPartQ, hInnerQ, GFormQ, AQ]

/-- Rational vertex checks for Table (7): `L(v K_r) ≥ 0.03 + 5e-6` and
`G(v K_r) ≤ (A_r - 5e-6)²`. -/
theorem angular_rat_vert (r : Fin 4) (k : Fin 6) :
    (3 / 100 + 5 / 10 ^ 6 : ℚ) ≤ LFormQ (mulMatQ (coneVertQ k) (KQ r)) ∧
      GFormQ (mulMatQ (coneVertQ k) (KQ r)) ≤ (AQ r - 5 / 10 ^ 6) ^ 2 ∧
      0 ≤ AQ r - 5 / 10 ^ 6 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  exacts [angular_rat_vert_r0 k, angular_rat_vert_r1 k, angular_rat_vert_r2 k,
    angular_rat_vert_r3 k]

private theorem angular_rat_sym_r0 (i : Fin 2) :
    GFormQ (mulMatQ (symEndQ i) (KQ 0)) ≤ (BQ 0 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ BQ 0 - 5 / 10 ^ 6 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, BQ]

private theorem angular_rat_sym_r1 (i : Fin 2) :
    GFormQ (mulMatQ (symEndQ i) (KQ 1)) ≤ (BQ 1 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ BQ 1 - 5 / 10 ^ 6 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, BQ]

private theorem angular_rat_sym_r2 (i : Fin 2) :
    GFormQ (mulMatQ (symEndQ i) (KQ 2)) ≤ (BQ 2 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ BQ 2 - 5 / 10 ^ 6 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, BQ]

private theorem angular_rat_sym_r3 (i : Fin 2) :
    GFormQ (mulMatQ (symEndQ i) (KQ 3)) ≤ (BQ 3 - 5 / 10 ^ 6) ^ 2 ∧ 0 ≤ BQ 3 - 5 / 10 ^ 6 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, BQ]

/-- Rational symmetric-endpoint checks for Table (7): `G(s_i K_r) ≤ (B_r - 5e-6)²`. -/
theorem angular_rat_sym (r : Fin 4) (i : Fin 2) :
    GFormQ (mulMatQ (symEndQ i) (KQ r)) ≤ (BQ r - 5 / 10 ^ 6) ^ 2 ∧
      0 ≤ BQ r - 5 / 10 ^ 6 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  exacts [angular_rat_sym_r0 i, angular_rat_sym_r1 i, angular_rat_sym_r2 i,
    angular_rat_sym_r3 i]

/-- Rational dispersion checks for Table (7): `D(K_r) ≥ D_r + 5e-6`, `R_r ≥ (2B_r + A_r)/3`,
and `E_r^33 R_r^16 ≤ ((q - 1) D_r)^33`. -/
theorem angular_rat_disp (r : Fin 4) :
    DQ r + 5 / 10 ^ 6 ≤ dispMatQ (KQ r) ∧
      (2 * BQ r + AQ r) / 3 ≤ RQ r ∧
      (EQ r) ^ 33 * (RQ r) ^ 16 ≤ (((50 / 33 : ℚ) - 1) * DQ r) ^ 33 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
    norm_num [KQ, KInt, dispMatQ, LFormQ, angPartQ, hInnerQ, GFormQ, AQ, BQ, RQ, DQ, EQ]

private theorem angular_rat_tan_r0 :
    let q : ℚ := 50 / 33
    let w := wVecQ 0
    0 < GFormQ w ∧ GFormQ w < ZQ 0 ∧ GFormQ w ≤ (33 / 100 : ℚ) ^ 2 ∧
      t1Q 0 ≤ q * (hInnerQ w (mulMatQ (symEndQ 0) (KQ 0)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      t2Q 0 ≤ q * (hInnerQ w (mulMatQ (symEndQ 1) (KQ 0)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      (u1Q 0) ^ 33 * (ZQ 0) ^ 8 ≤ (t1Q 0) ^ 33 ∧ (u2Q 0) ^ 33 * (ZQ 0) ^ 8 ≤ (t2Q 0) ^ 33 := by
  norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, wVecQ,
    ZQ, t1Q, t2Q, u1Q, u2Q]

private theorem angular_rat_tan_r1 :
    let q : ℚ := 50 / 33
    let w := wVecQ 1
    0 < GFormQ w ∧ GFormQ w < ZQ 1 ∧ GFormQ w ≤ (33 / 100 : ℚ) ^ 2 ∧
      t1Q 1 ≤ q * (hInnerQ w (mulMatQ (symEndQ 0) (KQ 1)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      t2Q 1 ≤ q * (hInnerQ w (mulMatQ (symEndQ 1) (KQ 1)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      (u1Q 1) ^ 33 * (ZQ 1) ^ 8 ≤ (t1Q 1) ^ 33 ∧ (u2Q 1) ^ 33 * (ZQ 1) ^ 8 ≤ (t2Q 1) ^ 33 := by
  norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, wVecQ,
    ZQ, t1Q, t2Q, u1Q, u2Q]

private theorem angular_rat_tan_r2 :
    let q : ℚ := 50 / 33
    let w := wVecQ 2
    0 < GFormQ w ∧ GFormQ w < ZQ 2 ∧ GFormQ w ≤ (33 / 100 : ℚ) ^ 2 ∧
      t1Q 2 ≤ q * (hInnerQ w (mulMatQ (symEndQ 0) (KQ 2)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      t2Q 2 ≤ q * (hInnerQ w (mulMatQ (symEndQ 1) (KQ 2)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      (u1Q 2) ^ 33 * (ZQ 2) ^ 8 ≤ (t1Q 2) ^ 33 ∧ (u2Q 2) ^ 33 * (ZQ 2) ^ 8 ≤ (t2Q 2) ^ 33 := by
  norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, wVecQ,
    ZQ, t1Q, t2Q, u1Q, u2Q]

private theorem angular_rat_tan_r3 :
    let q : ℚ := 50 / 33
    let w := wVecQ 3
    0 < GFormQ w ∧ GFormQ w < ZQ 3 ∧ GFormQ w ≤ (33 / 100 : ℚ) ^ 2 ∧
      t1Q 3 ≤ q * (hInnerQ w (mulMatQ (symEndQ 0) (KQ 3)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      t2Q 3 ≤ q * (hInnerQ w (mulMatQ (symEndQ 1) (KQ 3)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      (u1Q 3) ^ 33 * (ZQ 3) ^ 8 ≤ (t1Q 3) ^ 33 ∧ (u2Q 3) ^ 33 * (ZQ 3) ^ 8 ≤ (t2Q 3) ^ 33 := by
  norm_num [KQ, KInt, mulMatQ, symEndQ, LFormQ, angPartQ, hInnerQ, GFormQ, wVecQ,
    ZQ, t1Q, t2Q, u1Q, u2Q]

/-- Rational tangent checks for §3: `0 < G(w_r) < Z_r`, `G(w_r) ≤ 0.33²`, tangent value bounds
`t₁, t₂`, and power bounds `u_i^33 Z_r^8 ≤ t_i^33`. -/
theorem angular_rat_tan (r : Fin 4) :
    let q : ℚ := 50 / 33
    let w := wVecQ r
    0 < GFormQ w ∧ GFormQ w < ZQ r ∧ GFormQ w ≤ (33 / 100 : ℚ) ^ 2 ∧
      t1Q r ≤ q * (hInnerQ w (mulMatQ (symEndQ 0) (KQ r)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      t2Q r ≤ q * (hInnerQ w (mulMatQ (symEndQ 1) (KQ r)) - 2 / 10 ^ 6) - (q - 1) * GFormQ w ∧
      (u1Q r) ^ 33 * (ZQ r) ^ 8 ≤ (t1Q r) ^ 33 ∧
      (u2Q r) ^ 33 * (ZQ r) ^ 8 ≤ (t2Q r) ^ 33 := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  exacts [angular_rat_tan_r0, angular_rat_tan_r1, angular_rat_tan_r2, angular_rat_tan_r3]

/-- Real exponent `q = 50 / 33` and upgraded exponent `Q = 2500 / 1649`. -/
noncomputable def expQ0 : ℝ := 50 / 33
/-- Conjugate exponent `2500 / 1649` for the triangle recursion (`1 / (1 - 851 / 2500)`). -/
noncomputable def expQ1 : ℝ := 2500 / 1649

/-- Test the eight inequalities giving margin `1/200` to a vertex image. -/
def marginCheck (r : Fin 4) (k : Fin 6) : Bool :=
  let y := mulMatQ (coneVertQ k) (KQ r)
  let ε : ℚ := 1 / 200
  decide (ε ≤ y 0 ∧ ε ≤ y 1 ∧ ε ≤ y 2 ∧ y 0 + ε ≤ y 3 ∧ y 1 + ε ≤ y 3 ∧ y 2 + ε ≤ y 3 ∧
    y 3 + ε ≤ y 0 + y 1 + y 2 ∧ y 0 + y 1 + y 2 + ε ≤ 2 * y 3)

private theorem margin_row_0 (k : Fin 6) : marginCheck 0 k = true := by
  unfold marginCheck; rw [decide_eq_true_eq]
  fin_cases k <;> norm_num [KQ, KInt, mulMatQ, coneVertQ]

private theorem margin_row_1 (k : Fin 6) : marginCheck 1 k = true := by
  unfold marginCheck; rw [decide_eq_true_eq]
  fin_cases k <;> norm_num [KQ, KInt, mulMatQ, coneVertQ]

private theorem margin_row_2 (k : Fin 6) : marginCheck 2 k = true := by
  unfold marginCheck; rw [decide_eq_true_eq]
  fin_cases k <;> norm_num [KQ, KInt, mulMatQ, coneVertQ]

private theorem margin_row_3 (k : Fin 6) : marginCheck 3 k = true := by
  unfold marginCheck; rw [decide_eq_true_eq]
  fin_cases k <;> norm_num [KQ, KInt, mulMatQ, coneVertQ]

/-- All six vertices pass the margin test for each representative matrix. -/
theorem marginCheck_all (r : Fin 4) : (List.finRange 6).all (marginCheck r) = true := by
  fin_cases r
  · exact List.all_eq_true.2 fun k _ => margin_row_0 k
  · exact List.all_eq_true.2 fun k _ => margin_row_1 k
  · exact List.all_eq_true.2 fun k _ => margin_row_2 k
  · exact List.all_eq_true.2 fun k _ => margin_row_3 k

end Percolation.Influence.LowerBound
