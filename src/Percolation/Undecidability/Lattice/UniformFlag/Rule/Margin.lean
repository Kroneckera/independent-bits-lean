/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Constants

/-!
# Precision from the comparison margin

Outline: `GUIDE.md` §10.18. A lower bound on the second clock absorbs the kernel scale and the
arithmetic denominators. Taking logarithms separates the coefficient height from the powers of the
time and the reciprocal scale.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- The quantitative kernel bound at the full scale certified by the scale block. -/
noncomputable def ruleExpansionScale (d : ℕ) (p : unitInterval) : ℝ :=
  Real.exp (fullSubcriticalScale d p ^ expansionExponent d)

/-- The full kernel bound is at least one. -/
theorem one_le_ruleExpansionScale (d : ℕ) (p : unitInterval) : 1 ≤ ruleExpansionScale d p :=
  (one_le_expansionScale d p).trans (expansionScale_le_exp_fullSubcriticalScale d p)

/-- Lower bound on the second time enforced by the two clock comparisons. -/
def TimeLower (d b g C : ℕ) (w S : ℝ) : Prop :=
  (2 / w) ^ ((ruleMargin d b g C : ℝ) / (2 * (max C 1 : ℕ))) ≤ S

/-- The available exponential precision pays for kernel errors, polynomial perturbation
and two powers of the common denominator raised to the degree bound. -/
def Absorbs (d b g C : ℕ) (p : unitInterval) (P : PolyList ℕ) (w S : ℝ) : Prop :=
  10 ^ 6 * (d + 1 : ℝ) ^ 8 * (arithDeg d b g + 1 : ℝ) * ruleExpansionScale d p ^ 4 *
    (1 + subcriticalScale d p * S) ^ (arithDeg d b g + 10) *
    (arithHeight d b g P : ℝ) * (frameDenom d : ℝ) ^ (2 * arithDeg d b g) *
    w⁻¹ ^ 4 ≤ Real.exp (1 / (3 * (max C 1 : ℕ)) * S / 4)

/-- Elementary exponential growth: for `m : ℕ`, `(m : ℝ) ^ 2 + 1 ≤ 2 ^ (2 * m + 1)`. -/
private theorem sq_add_one_le_two_pow (m : ℕ) : (m : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * m + 1) := by
  have h : m ^ 2 + 1 ≤ 2 ^ (2 * m + 1) := by
    induction m with
    | zero => decide
    | succ n ih =>
      have h1 : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add]; ring
      rw [h1]
      nlinarith
  exact_mod_cast h

/-- Elementary lower bound on `S` from `ruleMargin`: splits `(2 / w) ^ M` into five symbolic
polynomial factors without evaluating any large powers. -/
private theorem time_lower_of_ruleMargin {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : 0 < p) {w S : ℝ}
    (hBw : fullSubcriticalScale d p ≤ 1 / w)
    (hS_low : TimeLower d b g C_cl w S) :
    let C : ℕ := max C_cl 1
    let B := fullSubcriticalScale d p
    let D0 := frameDenom d
    let k := arithDeg d b g
    let e := expansionExponent d
    10 ^ 9 * (C : ℝ) ^ 2 * ((2 / w) * B ^ e) *
      (((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1)) * ((d : ℝ) + 1) ≤ S := by
  intro C B D0 k e
  have hC1 : 1 ≤ C := le_max_right C_cl 1
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hB3 : 3 ≤ B := (three_le_subcriticalScale d hp).trans
    (subcriticalScale_le_fullSubcriticalScale d p)
  have hBpos : 0 < B := by linarith only [hB3]
  have h2w_ge_2B : 2 * B ≤ 2 / w := calc
    2 * B ≤ 2 * (1 / w) := by linarith only [hBw]
    _ = 2 / w := by ring
  have h2w6 : 6 ≤ 2 / w := by linarith only [hB3, h2w_ge_2B]
  have h2w_pos : 0 < 2 / w := by linarith only [h2w6]
  have h2w_ge2 : (2 : ℝ) ≤ 2 / w := by linarith only [h2w6]
  have hD0_ge1 : 1 ≤ D0 := one_le_frameDenom (by omega)
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast hD0_ge1
  have hd_two : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set M : ℕ := 50 * (C + e + k * (D0 + 1) + d + 20)
  have hN_eq : ruleMargin d b g C_cl = 2 * C * M := by
    rw [ruleMargin_def]; dsimp only [M, e, D0, k, C]; ring
  have hM_div : (ruleMargin d b g C_cl : ℝ) / (2 * (C : ℝ)) = (M : ℝ) := by
    rw [hN_eq]; push_cast; field_simp [hCpos.ne']
  have hS_pow : (2 / w) ^ M ≤ S := by
    unfold TimeLower at hS_low
    rwa [hM_div, Real.rpow_natCast] at hS_low
  have hM_ge : 50 * C + 50 * e + (50 * (k * (D0 + 1)) + 100) + 50 * d + 20 ≤ M := by
    unfold M; omega
  have hsplit : (2 / w) ^ (50 * C) * (2 / w) ^ (50 * e) *
      (2 / w) ^ (50 * (k * (D0 + 1)) + 100) * (2 / w) ^ (50 * d) * (2 / w) ^ 20 ≤ S := by
    calc (2 / w) ^ (50 * C) * (2 / w) ^ (50 * e) *
          (2 / w) ^ (50 * (k * (D0 + 1)) + 100) * (2 / w) ^ (50 * d) * (2 / w) ^ 20
        = (2 / w) ^ (50 * C + 50 * e + (50 * (k * (D0 + 1)) + 100) + 50 * d + 20) := by
            simp only [← pow_add]
      _ ≤ (2 / w) ^ M := pow_le_pow_right₀ (by linarith only [h2w_ge2]) hM_ge
      _ ≤ S := hS_pow
  have hthousand : (10 : ℝ) ^ 3 ≤ 2 ^ 10 := by norm_num
  have hP1 : 1000 * (C : ℝ) ^ 2 ≤ (2 / w) ^ (50 * C) := by
    have h1 : (C : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * C + 1) := sq_add_one_le_two_pow C
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by
      simpa only [show (10 : ℝ) ^ 3 = 1000 by norm_num] using hthousand
    have h3 : (2 : ℝ) ^ 10 * (2 : ℝ) ^ (2 * C + 1) ≤ (2 : ℝ) ^ (50 * C) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (2 : ℝ) ^ (50 * C) ≤ (2 / w) ^ (50 * C) := pow_le_pow_left₀ (by norm_num) h2w_ge2 _
    have h1' : (C : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * C + 1) := by linarith only [h1]
    have hmul : (1000 : ℝ) * (C : ℝ) ^ 2 ≤ (2 : ℝ) ^ 10 * (2 : ℝ) ^ (2 * C + 1) :=
      mul_le_mul h2 h1' (sq_nonneg _) (by positivity)
    linarith only [hmul, h3, h4]
  have hP2 : (2 / w) * B ^ e ≤ (2 / w) ^ (50 * e) := by
    have he1 : 1 ≤ e := by unfold e expansionExponent cutExponent; omega
    have hBe : B ^ e ≤ (2 / w) ^ e :=
      pow_le_pow_left₀ hBpos.le (by linarith only [hBpos, h2w_ge_2B]) e
    have hpow : (2 / w) ^ (1 + e) ≤ (2 / w) ^ (50 * e) :=
      pow_le_pow_right₀ (by linarith only [h2w_ge2]) (by omega)
    rw [pow_add, pow_one] at hpow
    exact (mul_le_mul_of_nonneg_left hBe h2w_pos.le).trans hpow
  have hP3 : ((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1) ≤ (2 / w) ^ (50 * (k * (D0 + 1)) + 100) := by
    have hk : (k : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * k + 1) := sq_add_one_le_two_pow k
    have hD : (D0 : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * D0 + 1) := sq_add_one_le_two_pow D0
    have h2k : ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + 1) := by
      nlinarith only [sq_nonneg ((k : ℝ) - 1)]
    have hD1 : (D0 : ℝ) + 1 ≤ (D0 : ℝ) ^ 2 + 1 := by nlinarith only [hD0_one]
    have hmul : ((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * k + 2 * D0 + 3) := by
      have h3 : (2 * ((k : ℝ) ^ 2 + 1)) * ((D0 : ℝ) ^ 2 + 1) ≤
          (2 : ℝ) * (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (2 * D0 + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk two_pos.le) hD (by positivity) (by positivity)
      calc ((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1)
          ≤ (2 * ((k : ℝ) ^ 2 + 1)) * ((D0 : ℝ) ^ 2 + 1) :=
            mul_le_mul h2k hD1 (by positivity) (by positivity)
        _ ≤ (2 : ℝ) * (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (2 * D0 + 1) := h3
        _ = (2 : ℝ) ^ (2 * k + 2 * D0 + 3) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
    have hle : 2 * k + 2 * D0 + 3 ≤ 50 * (k * (D0 + 1)) + 100 := by
      have hk1 : 1 ≤ k := by unfold k arithDeg intExp; omega
      nlinarith only [hk1, hD0_ge1]
    calc ((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1)
        ≤ (2 : ℝ) ^ (2 * k + 2 * D0 + 3) := hmul
      _ ≤ (2 : ℝ) ^ (50 * (k * (D0 + 1)) + 100) := pow_le_pow_right₀ (by norm_num) hle
      _ ≤ (2 / w) ^ (50 * (k * (D0 + 1)) + 100) := pow_le_pow_left₀ (by norm_num) h2w_ge2 _
  have hP4 : (d : ℝ) + 1 ≤ (2 / w) ^ (50 * d) := by
    have hd' : (d : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * d + 1) := sq_add_one_le_two_pow d
    have h1 : (d : ℝ) + 1 ≤ (d : ℝ) ^ 2 + 1 := by nlinarith only [hd_two]
    calc (d : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * d + 1) := h1.trans hd'
      _ ≤ (2 : ℝ) ^ (50 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (2 / w) ^ (50 * d) := pow_le_pow_left₀ (by norm_num) h2w_ge2 _
  have hP5 : (10 ^ 6 : ℝ) ≤ (2 / w) ^ 20 := by
    calc (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 := by
          rw [show 6 = 3 * 2 by decide, show 20 = 10 * 2 by decide, pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hthousand 2
      _ ≤ (2 / w) ^ 20 := pow_le_pow_left₀ (by norm_num) h2w_ge2 20
  have h12 := mul_le_mul hP1 hP2 (by positivity) (by positivity)
  have h123 := mul_le_mul h12 hP3 (by positivity) (by positivity)
  have h1234 := mul_le_mul h123 hP4 (by positivity) (by positivity)
  have hprod := (mul_le_mul h1234 hP5 (by positivity) (by positivity)).trans hsplit
  have hrew : 10 ^ 9 * (C : ℝ) ^ 2 * ((2 / w) * B ^ e) *
      (((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1)) * ((d : ℝ) + 1) =
      1000 * (C : ℝ) ^ 2 * ((2 / w) * B ^ e) *
      (((k : ℝ) + 1) ^ 2 * ((D0 : ℝ) + 1)) * ((d : ℝ) + 1) * 10 ^ 6 := by ring
  rw [hrew]
  exact hprod

private theorem mul_log_one_add_le {C k B S : ℝ} (hC : 0 < C) (hk : 0 ≤ k) (hB : 0 ≤ B)
    (hS : 2 ≤ S) (hBS : B ≤ S / 2) :
    (k + 10) * Real.log (1 + B * S) ≤ S / (50 * C) + 200 * C * (k + 10) ^ 2 := by
  have hS_pos : 0 < S := by linarith only [hS]
  have h1BS : 1 + B * S ≤ S ^ 2 := by nlinarith only [hBS, hS]
  have hlog1 : Real.log (1 + B * S) ≤ 2 * Real.log S := by
    calc Real.log (1 + B * S) ≤ Real.log (S ^ 2) := Real.log_le_log (by positivity) h1BS
      _ = 2 * Real.log S := by rw [Real.log_pow]; ring
  set r : ℝ := 1 / (100 * C * (k + 10))
  have hr_pos : 0 < r := by positivity
  have hlogS : Real.log S ≤ r * S + r⁻¹ := by
    have ha := Real.log_le_sub_one_of_pos (mul_pos hr_pos hS_pos)
    have hb' := Real.log_le_sub_one_of_pos (inv_pos.2 hr_pos)
    have hc : Real.log S = Real.log (r * S) + Real.log r⁻¹ := by
      rw [Real.log_mul hr_pos.ne' hS_pos.ne', Real.log_inv]; ring
    linarith only [ha, hb', hc]
  have hmul : 2 * (k + 10) * (r * S + r⁻¹) = S / (50 * C) + 200 * C * (k + 10) ^ 2 := by
    dsimp only [r]; have hk10 : k + 10 ≠ 0 := by positivity
    field_simp [hC.ne', hk10]; ring
  calc (k + 10) * Real.log (1 + B * S)
      ≤ (k + 10) * (2 * Real.log S) := mul_le_mul_of_nonneg_left hlog1 (by positivity)
    _ ≤ (k + 10) * (2 * (r * S + r⁻¹)) := by gcongr
    _ = 2 * (k + 10) * (r * S + r⁻¹) := by ring
    _ = S / (50 * C) + 200 * C * (k + 10) ^ 2 := hmul

private theorem log_cost_le {C d D T L U S : ℝ} {k : ℕ}
    (hCpos : 0 < C) (hd_nn : 0 ≤ d) (hD0_one : 1 ≤ D) (hBe1 : 1 ≤ T) (h2w6 : 6 ≤ U)
    (hP_pos : 0 < L) (hS : 10 ^ 9 * L ≤ S)
    (hP_ge_C2 : C ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ L) (hP_ge_Be : C * (U * T) ≤ L)
    (hP_ge_kD : C * (((k : ℝ) + 1) ^ 2 * (D + 1)) ≤ L) (hP_ge_d : C * (d + 1) ≤ L) :
    60 + 8 * d + (k : ℝ) + 4 * T + 200 * C * ((k : ℝ) + 10) ^ 2 +
      2 * (k : ℝ) * D + 2 * U ≤ S / (25 * C) := by
  rw [le_div_iff₀ (by positivity)]
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk10_sq : ((k : ℝ) + 10) ^ 2 ≤ 100 * ((k : ℝ) + 1) ^ 2 := by nlinarith only [hk_nn]
  have h1a : C * (60 + 8 * d) ≤ 60 * L := by
    have : 60 + 8 * d ≤ 60 * (d + 1) := by linarith only [hd_nn]
    nlinarith only [mul_le_mul_of_nonneg_left this hCpos.le, hP_ge_d]
  have h2a : C * ((k : ℝ) + 2 * (k : ℝ) * D) ≤ 3 * L := by
    have hk_sq : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith only [hk_nn]
    have hsub1 : (k : ℝ) + 2 * (k : ℝ) * D ≤ 2 * (k : ℝ) * (D + 1) := by linarith only [hk_nn]
    have : (k : ℝ) + 2 * (k : ℝ) * D ≤ 3 * (((k : ℝ) + 1) ^ 2 * (D + 1)) := by
      nlinarith only [hk_sq, hsub1, hD0_one]
    nlinarith only [mul_le_mul_of_nonneg_left this hCpos.le, hP_ge_kD]
  have h3a : C * (4 * T + 2 * U) ≤ 6 * L := by
    have : 4 * T + 2 * U ≤ 6 * (U * T) := by nlinarith only [hBe1, h2w6]
    nlinarith only [mul_le_mul_of_nonneg_left this hCpos.le, hP_ge_Be]
  have h4a : C * (200 * C * ((k : ℝ) + 10) ^ 2) ≤ 20000 * L := by
    have : 200 * C ^ 2 * ((k : ℝ) + 10) ^ 2 ≤ 20000 * (C ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      nlinarith only [sq_nonneg C, hk10_sq]
    linarith only [this, mul_le_mul_of_nonneg_left hP_ge_C2 (by norm_num : (0 : ℝ) ≤ 20000)]
  linarith only [h1a, h2a, h3a, h4a, hS, hP_pos]

/-- Lower bounds for the clock time from a single product bound. -/
private theorem clock_costs_le {C : ℝ} (hC1 : 1 ≤ C) {B e2w : ℝ} (hB3 : 3 ≤ B)
    (h2w6 : 6 ≤ e2w) (h2w_ge_2B : 2 * B ≤ e2w) {e k : ℕ} {D0 d : ℝ}
    (hD0_one : 1 ≤ D0) (hd_nn : 0 ≤ d) {S : ℝ}
    (hS_big : 10 ^ 9 * C ^ 2 * (e2w * B ^ e) * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) * (d + 1) ≤ S) :
    let P_all : ℝ := C ^ 2 * (e2w * B ^ e) * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) * (d + 1)
    0 < P_all ∧ 2 * d * B ≤ S / (6 * C) ∧ e2w ≤ S ∧
      60 + 8 * d + (k : ℝ) + 4 * B ^ e + 200 * C * ((k : ℝ) + 10) ^ 2 +
        2 * (k : ℝ) * D0 + 2 * e2w ≤ S / (25 * C) := by
  intro P_all
  have hCpos : 0 < C := by linarith only [hC1]
  have hBpos : 0 < B := by linarith only [hB3]
  have h2w_pos : 0 < e2w := by linarith only [h2w6]
  have hBe1 : 1 ≤ B ^ e := one_le_pow₀ (by linarith only [hB3])
  have hkd1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * (D0 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (by linarith only [hD0_one])
  have hd1' : 1 ≤ d + 1 := by linarith only [hd_nn]
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
  have hP_pos : 0 < P_all := by positivity
  have heB : 1 ≤ e2w * B ^ e :=
    one_le_mul_of_one_le_of_one_le (by linarith only [h2w6]) hBe1
  have hCC := le_self_pow₀ hC1 (by decide : (2 : ℕ) ≠ 0)
  have hP_ge_C2 : C ^ 2 * ((k : ℝ) + 1) ^ 2 ≤ P_all := by
    calc _ = C ^ 2 * 1 * (((k : ℝ) + 1) ^ 2 * 1) * 1 := by ring
      _ ≤ P_all := by dsimp only [P_all]; gcongr; linarith only [hD0_one]
  have hP_ge_Be : C * (e2w * B ^ e) ≤ P_all := by
    calc _ = C * (e2w * B ^ e) * 1 * 1 := by ring
      _ ≤ P_all := by dsimp only [P_all]; gcongr
  have hP_ge_kD : C * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) ≤ P_all := by
    calc _ = C * 1 * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) * 1 := by ring
      _ ≤ P_all := by dsimp only [P_all]; gcongr
  have hP_ge_d : C * (d + 1) ≤ P_all := by
    calc _ = C * 1 * 1 * (d + 1) := by ring
      _ ≤ P_all := by dsimp only [P_all]; gcongr
  have h1 : 2 * d * B ≤ S / (6 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have hC_le : C ≤ C ^ 2 := by nlinarith only [hC1]
    have hB_le : B ≤ e2w * B ^ e := by nlinarith only [hBpos, hBe1, h2w_ge_2B]
    have hsub : 12 * C * d * B ≤ 12 * C ^ 2 * (e2w * B ^ e) * (d + 1) := by
      calc 12 * C * d * B = 12 * C * B * d := by ring
        _ ≤ 12 * C ^ 2 * (e2w * B ^ e) * (d + 1) := by gcongr; linarith only [hd_nn]
    have hmul := mul_le_mul_of_nonneg_left hkd1
      (by positivity : 0 ≤ C ^ 2 * (e2w * B ^ e) * (d + 1))
    have hrew : C ^ 2 * (e2w * B ^ e) * (d + 1) * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) = P_all := by
      dsimp only [P_all]; ring
    linarith only [hsub, hmul, hrew, hS_big, hP_pos]
  have he2w_le : e2w ≤ S := by
    have h1' : 1 ≤ C ^ 2 * B ^ e * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) * (d + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC2 hBe1) hkd1) hd1'
    have h2' := mul_le_mul_of_nonneg_left h1' h2w_pos.le
    have hr : e2w * (C ^ 2 * B ^ e * (((k : ℝ) + 1) ^ 2 * (D0 + 1)) * (d + 1)) = P_all := by
      dsimp only [P_all]; ring
    linarith only [h2', hr, hS_big, hP_pos]
  have hS : 10 ^ 9 * P_all ≤ S := by
    dsimp only [P_all]; simpa only [mul_assoc] using hS_big
  exact ⟨hP_pos, h1, he2w_le, log_cost_le hCpos hd_nn hD0_one hBe1 h2w6 hP_pos hS
    hP_ge_C2 hP_ge_Be hP_ge_kD hP_ge_d⟩

/-- Full absorption bound from `time_lower_of_ruleMargin`: proves `2 d B ≤ S / (6 C)` and
`10^6 (d+1)^8 (k+1) E^4 (1 + B S)^{k+10} H D0^{2k} w^{-4} ≤ exp (S / (12 C))`. -/
private theorem ruleMargin_absorb_full {d b g C_cl : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hp : 0 < p) {P : PolyList ℕ} {w S : ℝ} (hw0 : 0 < w)
    (hBw : fullSubcriticalScale d p ≤ 1 / w)
    (hS_low : TimeLower d b g C_cl w S)
    (hH_le : (arithHeight d b g P : ℝ) ≤ Real.exp (S / (ruleMargin d b g C_cl : ℝ))) :
    let C : ℕ := max C_cl 1
    let c1 : ℝ := 1 / (3 * (C : ℝ))
    let E := ruleExpansionScale d p
    let B := fullSubcriticalScale d p
    let D0 := frameDenom d
    let k := arithDeg d b g
    let H := arithHeight d b g P
    (2 * (d : ℝ) * B ≤ S / (6 * (C : ℝ))) ∧
      (10 ^ 6 * (d + 1 : ℝ) ^ 8 * (k + 1 : ℝ) * E ^ 4 * (1 + B * S) ^ (k + 10) * (H : ℝ) *
        (D0 : ℝ) ^ (2 * k) * w⁻¹ ^ 4 ≤ Real.exp (c1 * S / 4)) := by
  intro C c1 E B D0 k H
  set e : ℕ := expansionExponent d
  have hS_big := time_lower_of_ruleMargin (b := b) (g := g) (C_cl := C_cl) hd hp hBw hS_low
  have hC_one : (1 : ℝ) ≤ C := by exact_mod_cast le_max_right C_cl 1
  have hCpos : (0 : ℝ) < C := by linarith only [hC_one]
  have hB3 : 3 ≤ B := (three_le_subcriticalScale d hp).trans
    (subcriticalScale_le_fullSubcriticalScale d p)
  have hBpos : 0 < B := by linarith only [hB3]
  have h2w_ge_2B : 2 * B ≤ 2 / w := calc
    2 * B ≤ 2 * (1 / w) := by linarith only [hBw]
    _ = 2 / w := by ring
  have h2w6 : 6 ≤ 2 / w := by linarith only [hB3, h2w_ge_2B]
  have hD0_one : (1 : ℝ) ≤ D0 := by exact_mod_cast one_le_frameDenom (by omega)
  have hD0_pos : (0 : ℝ) < D0 := by linarith only [hD0_one]
  have hH1 : (1 : ℝ) ≤ H := by
    have : 1 ≤ H := by unfold H arithHeight; omega
    exact_mod_cast this
  obtain ⟨hP_pos, h1, h2w_le_S, hrest⟩ := clock_costs_le hC_one hB3 h2w6 h2w_ge_2B
    hD0_one (Nat.cast_nonneg d) hS_big
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_big
  refine ⟨h1, ?_⟩
  have hEpos : 0 < E := zero_lt_one.trans_le (one_le_ruleExpansionScale d p)
  have hLHS_pos : 0 < 10 ^ 6 * (d + 1 : ℝ) ^ 8 * (k + 1 : ℝ) * E ^ 4 *
      (1 + B * S) ^ (k + 10) * (H : ℝ) * (D0 : ℝ) ^ (2 * k) * w⁻¹ ^ 4 := by positivity
  rw [← Real.log_le_iff_le_exp hLHS_pos]
  have hlog_lhs : Real.log (10 ^ 6 * (d + 1 : ℝ) ^ 8 * (k + 1 : ℝ) * E ^ 4 *
      (1 + B * S) ^ (k + 10) * (H : ℝ) * (D0 : ℝ) ^ (2 * k) * w⁻¹ ^ 4) =
      6 * Real.log 10 + 8 * Real.log (d + 1 : ℝ) + Real.log (k + 1 : ℝ) +
        4 * B ^ e + (k + 10 : ℝ) * Real.log (1 + B * S) + Real.log H +
        (2 * k : ℝ) * Real.log D0 + 4 * Real.log w⁻¹ := by
    have hE_log : Real.log E = B ^ e := by
      rw [show E = Real.exp (B ^ e) from rfl, Real.log_exp]
    repeat rw [Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, hE_log, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hlog_lhs]
  have hb1 : 6 * Real.log 10 ≤ 60 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hb2 : 8 * Real.log (d + 1 : ℝ) ≤ 8 * (d : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)]
  have hb3 : Real.log (k + 1 : ℝ) ≤ (k : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < k + 1)]
  have hb6 : Real.log H ≤ S / (100 * (C : ℝ)) := by
    have hHlog := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hH1)).2 hH_le
    have hN_ge : 100 * (C : ℝ) ≤ (ruleMargin d b g C_cl : ℝ) := by
      exact_mod_cast ruleMargin_ge d b g C_cl
    exact hHlog.trans (div_le_div_of_nonneg_left hS_pos.le (by positivity) hN_ge)
  have hb7 : (2 * k : ℝ) * Real.log D0 ≤ 2 * (k : ℝ) * (D0 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (by linarith only [Real.log_le_sub_one_of_pos hD0_pos]) (by positivity)
  have hb8 : 4 * Real.log w⁻¹ ≤ 2 * (2 / w) := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hw0)
    have h2 : 4 * w⁻¹ = 2 * (2 / w) := by ring
    linarith only [hlog, h2]
  have hb5 : (k + 10 : ℝ) * Real.log (1 + B * S) ≤
      S / (50 * (C : ℝ)) + 200 * (C : ℝ) * (k + 10 : ℝ) ^ 2 :=
    mul_log_one_add_le hCpos (Nat.cast_nonneg k) hBpos.le
      (by linarith only [h2w6, h2w_le_S]) (by linarith only [h2w_ge_2B, h2w_le_S])
  have hcomb : S / (50 * (C : ℝ)) + S / (100 * (C : ℝ)) + S / (25 * (C : ℝ)) ≤ c1 * S / 4 := by
    have heq : S / (50 * (C : ℝ)) + S / (100 * (C : ℝ)) + S / (25 * (C : ℝ)) =
        (7 / 100) * (S / (C : ℝ)) := by field_simp [hCpos.ne']; ring
    have heq2 : c1 * S / 4 = (1 / 12) * (S / (C : ℝ)) := by
      dsimp only [c1]; field_simp [hCpos.ne']; ring
    rw [heq, heq2]
    linarith only [div_nonneg hS_pos.le hCpos.le]
  linarith only [hb1, hb2, hb3, hb5, hb6, hb7, hb8, hrest, hcomb]


/-- The clock margin controls both the distance comparison and all arithmetic errors. -/
theorem ruleMargin_absorb {d b g C : ℕ} (hd : 2 ≤ d) {p : unitInterval} (hp : 0 < p)
    {P : PolyList ℕ} {w S : ℝ} (hw : 0 < w) (hBw : fullSubcriticalScale d p ≤ 1 / w)
    (hS : TimeLower d b g C w S)
    (hH : (arithHeight d b g P : ℝ) ≤ Real.exp (S / (ruleMargin d b g C : ℝ))) :
    2 * (d : ℝ) * subcriticalScale d p ≤ S / (6 * (max C 1 : ℕ)) ∧
      Absorbs d b g C p P w S := by
  obtain ⟨h₁, h₂⟩ := ruleMargin_absorb_full hd hp hw hBw hS hH
  have hle := subcriticalScale_le_fullSubcriticalScale d p
  have hS0 : 0 ≤ S := (Real.rpow_nonneg (div_nonneg zero_le_two hw.le) _).trans hS
  have hB := subcriticalScale_pos d p
  refine ⟨(mul_le_mul_of_nonneg_left hle (by positivity)).trans h₁, ?_⟩
  unfold Absorbs
  exact le_trans (by gcongr) h₂

end Percolation.Lattice.UniformFlag
