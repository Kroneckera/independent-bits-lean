/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.Polynomial

/-!
# Soundness of the polynomial test for hub networks

`solvable_of_eval_hubPolynomial_neg`: if the polynomial of an equation in `b` unknowns is negative
at a law of the closure of the laws of hub networks with `n ≥ 4 b` terminals, then the equation is
solvable in positive integers.

All residuals are less than `1`. So with `t = T ^ 4` the errors of the registers are at most `T ^ 3`
relative to the powers of `t`, and by `hubRegister_sound` every number `wᵢ = 1 / sᵢ` is within
`10 registerConst T wᵢ ^ 5` of an integer `kᵢ`. The scale test bounds `T` by a negative power of
`1 + ∑ wᵢ`, with a constant for which these distances change the value of `P` by less than `1 / 2`.
Since `|P(w)| < 1 / 2`, the integer `P(k)` vanishes.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-- A residual `ρ ^ 4 / t ^ 3` of absolute value less than one bounds the error `ρ` by `T ^ 3`,
where `t = T ^ 4`. -/
private theorem abs_le_of_errorResidual {ζ : List (ℕ × ℕ) → ℝ} {ρ : RatForm (List (ℕ × ℕ))} {T : ℝ}
    (hT : 0 < T) (ht : exposureForm.eval ζ = T ^ 4) (h : |(errorResidual ρ).eval ζ| < 1) :
    |ρ.eval ζ| ≤ T ^ 3 := by
  rw [errorResidual, RatForm.eval_div, RatForm.eval_pow, RatForm.eval_pow, ht, abs_div, abs_pow,
    abs_of_pos (pow_pos (pow_pos hT 4) 3), div_lt_one (by positivity)] at h
  refine (lt_of_pow_lt_pow_left₀ 4 (by positivity) (h.trans_eq ?_)).le
  rw [← pow_mul, ← pow_mul]

/-- A nonnegative covariance with an error below one forces `s ≤ 2`. -/
private theorem le_two_of_covError {C t s : ℝ} (hC : 0 ≤ C) (ht : 0 < t)
    (hres : |C / t ^ 5 - 8 * s ^ 3 * (1 - s)| < 1) : s ≤ 2 := by
  by_contra! hs
  have h8 : (2 : ℝ) ^ 3 < s ^ 3 := pow_lt_pow_left₀ hs (by norm_num) three_ne_zero
  have h5 : 8 * s ^ 3 * (1 - s) < 8 * s ^ 3 * (-1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have : 0 ≤ C / t ^ 5 := by positivity
  linarith [(abs_lt.1 hres).2]

/-- The consequences of the scale test: `h T U ^ (g + 5) < 1` for `h = hubScale g N` bounds the
errors `ε = 10 K T U ^ 5` of the numbers that are read. -/
private theorem error_small {g N K : ℕ} (hg : 1 ≤ g) (hN : 1 ≤ N) {T U : ℝ} (hT : 0 < T)
    (hU : 1 ≤ U) (h : (20 * g * 2 ^ g * N * K + 4) * T * U ^ (g + 5) < 1) :
    2 * g * N * (U + 1) ^ (g - 1) * (10 * K * T * U ^ 5) ≤ 1 ∧ 10 * K * T * U ^ 5 < 1 / 2 ∧
      4 * T ≤ 1 := by
  have hU₀ : 0 ≤ U := by linarith
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ U ^ (g + 5) := one_le_pow₀ hU
  have h₂ : 0 ≤ (20 * g * 2 ^ g * N * K : ℝ) * T * U ^ (g + 5) := by positivity
  have h₃ : 4 * T ≤ 4 * T * U ^ (g + 5) := le_mul_of_one_le_right (by positivity) h₁
  have h₄ : (20 * g * 2 ^ g * N * K : ℝ) * T * U ^ (g + 5) < 1 := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · refine le_trans ?_ h₄.le
    calc 2 * g * N * (U + 1) ^ (g - 1) * (10 * K * T * U ^ 5)
        ≤ 2 * g * N * (2 * U) ^ (g - 1) * (10 * K * T * U ^ 5) := by gcongr; linarith
      _ = 20 * g * 2 ^ (g - 1) * N * K * T * U ^ (g - 1 + 5) := by
          rw [mul_pow, pow_add]
          ring
      _ ≤ 20 * g * 2 ^ g * N * K * T * U ^ (g + 5) := by
          gcongr
          · exact one_le_two
          · exact Nat.sub_le g 1
          · exact Nat.sub_le g 1
  · have h₅ : 2 * (10 * K * T * U ^ 5) ≤ 20 * g * 2 ^ g * N * K * T * U ^ (g + 5) := by
      calc 2 * (10 * K * T * U ^ 5) = 20 * 1 * 1 * 1 * K * T * U ^ 5 := by ring
        _ ≤ 20 * g * 2 ^ g * N * K * T * U ^ (g + 5) := by
            gcongr
            · exact one_le_pow₀ one_le_two
            · omega
    linarith

/-- **The readings of an accepted point**: a scale `T`, with `t = T ^ 4`, and the parameters `sᵢ` of
the registers, such that all rows of `hubRegister` are small, the scale is small against the numbers
`1 / sᵢ`, and these numbers nearly solve the equation. -/
private theorem exists_readings {n b g : ℕ} {P : PolyList ℕ} (hb : 1 ≤ b)
    (hP : P.UsesOnly {i | i < b}) (hg : P.degree ≤ g) {ζ : List (ℕ × ℕ) → ℝ} (hζ : ∀ l, 0 ≤ ζ l)
    (hone : ζ [] = 1) (h : Accepts (hubResiduals n b g P) ζ) :
    ∃ (T : ℝ) (s : ℕ → ℝ), 0 < T ∧ (∀ i < b, 0 < s i) ∧ |P.eval fun i => (s i)⁻¹| < 1 / 2 ∧
      (20 * g * 2 ^ g * (P.coeffSum + 1 : ℕ) * registerConst + 4) * T *
        (1 + ∑ i ∈ range b, (s i)⁻¹) ^ (g + 5) < 1 ∧
      ∀ i < b, |((leakPairs n (4 * i) 4).map fun e => ζ [e]).sum| ≤ T ^ 20 * T ^ 3 ∧
        (|hubCovRow.value (s i) T fun l => ζ (shiftPairs (4 * i) l)| ≤ T ^ 20 * T ^ 3 ∧
          |(ζ (shiftPairs (4 * i) [(0, 1), (2, 3)]) - ζ (shiftPairs (4 * i) [(0, 1)]) *
            ζ (shiftPairs (4 * i) [(2, 3)])) / (T ^ 4) ^ 5 - 8 * s i ^ 3 * (1 - s i)| ≤ T ^ 3) ∧
        ∀ l ∈ hubBlocks, |(hubBlockRow l).value (s i) T fun l => ζ (shiftPairs (4 * i) l)| ≤
          (T ^ 4) ^ l.length * T ^ 3 := by
  have hdef : ∀ ρ ∈ hubResiduals n b g P, ρ.Defined ζ := fun ρ hρ => h.defined hρ
  have hlt : ∀ ρ ∈ hubResiduals n b g P, |ρ.eval ζ| < 1 := fun ρ hρ => h.abs_eval_lt_one hρ
  simp only [hubResiduals, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, List.forall_mem_flatMap, List.mem_range,
    List.forall_mem_map] at hdef hlt
  obtain ⟨⟨-, hdefP⟩, hdefR⟩ := hdef
  obtain ⟨⟨hscale, hvalue⟩, hreg⟩ := hlt
  -- all masses are positive
  have hcount : ∀ i < b, (countForm i).Defined ζ := by
    simpa using hdefP
  obtain ⟨hexp, ht₀⟩ : exposureForm.Defined ζ ∧ exposureForm.eval ζ ≠ 0 := by
    have h₁ := (hdefR 0 hb).1
    rw [errorResidual, RatForm.defined_div] at h₁
    exact ⟨(RatForm.defined_pow three_ne_zero).1 h₁.2.1, by simpa using h₁.2.2⟩
  set z : ℕ → ℝ := fun i => ζ (shiftPairs (4 * i) [(0, 1)])
  have hz (i : ℕ) : (massForm i).eval ζ = z i := RatForm.eval_var _
  have hzpos (i : ℕ) (hi : i < b) : 0 < z i := by
    have h₁ := hcount i hi
    rw [countForm, RatForm.defined_div, hz] at h₁
    exact (hζ _).lt_of_ne' h₁.2.2
  have ht : 0 < exposureForm.eval ζ := by
    refine lt_of_le_of_ne ?_ (Ne.symm ht₀)
    simp only [exposureForm, RatForm.eval_div, RatForm.eval_pow, RatForm.eval_var]
    exact div_nonneg (sq_nonneg _) (hζ _)
  -- the fourth root of the exposure
  obtain ⟨T, hT, hTt⟩ : ∃ T : ℝ, 0 < T ∧ exposureForm.eval ζ = T ^ 4 := by
    refine ⟨√(√(exposureForm.eval ζ)), Real.sqrt_pos.2 (Real.sqrt_pos.2 ht), ?_⟩
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt ht.le]
  have hT4 : 0 < T ^ 4 := pow_pos hT 4
  -- the numbers that are read
  set s : ℕ → ℝ := fun i => z i / (T ^ 4) ^ 2
  have hzs (i : ℕ) : z i = (T ^ 4) ^ 2 * s i := (mul_div_cancel₀ _ (by positivity)).symm
  have hs (i : ℕ) : (slopeForm i).eval ζ = s i := by
    rw [slopeForm, RatForm.eval_div, RatForm.eval_pow, hz, hTt]
  have hds (i : ℕ) : (slopeForm i).Defined ζ := by
    rw [slopeForm, RatForm.defined_div, RatForm.eval_pow]
    exact ⟨RatForm.defined_var _, (RatForm.defined_pow two_ne_zero).2 hexp, pow_ne_zero 2 ht₀⟩
  have hw (i : ℕ) : (countForm i).eval ζ = (s i)⁻¹ := by
    rw [countForm, RatForm.eval_div, RatForm.eval_pow, hz, hTt, inv_div]
  have hnil (i : ℕ) : ζ (shiftPairs (4 * i) []) = 1 := hone
  have hdiv {k : ℕ} (hk : k ≠ 0) {ρ : RatForm (List (ℕ × ℕ))} (hρ : ρ.Defined ζ) :
      (ρ / exposureForm ^ k).Defined ζ := by
    rw [RatForm.defined_div, RatForm.eval_pow]
    exact ⟨hρ, (RatForm.defined_pow hk).2 hexp, pow_ne_zero _ ht₀⟩
  refine ⟨T, s, hT, fun i hi => div_pos (hzpos i hi) (by positivity), ?_, ?_, fun i hi =>
    ⟨?_, ?_, fun l hl => ?_⟩⟩
  · rw [RatForm.eval_mul, RatForm.eval_const, PolyList.eval_comp hP hg hcount] at hvalue
    simp only [hw, Rat.cast_ofNat, abs_mul, abs_two] at hvalue
    linarith
  · -- the scale test
    have hsum : (1 + ((List.range b).map countForm).sum).eval ζ =
        1 + ∑ i ∈ range b, (s i)⁻¹ := by
      have hd : ((List.range b).map countForm).sum.Defined ζ :=
        RatForm.defined_list_sum.2 (by simpa using hcount)
      rw [RatForm.eval_add RatForm.defined_one hd, RatForm.eval_one, RatForm.eval_sum_range hcount]
      simp only [hw]
    have h₁ := (abs_lt.1 hscale).2
    rw [hubScaleResidual, RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_const, RatForm.eval_pow,
      hsum, hTt] at h₁
    refine lt_of_pow_lt_pow_left₀ 4 zero_le_one ?_
    rw [one_pow]
    refine lt_of_eq_of_lt ?_ h₁
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (g + 5) 4, hubScale]
    push_cast
    ring
  · -- the leak
    have h₁ := abs_le_of_errorResidual hT hTt (hreg i hi).1
    rw [leakError, RatForm.eval_div, RatForm.eval_pow, RatForm.eval_def, hTt] at h₁
    have h₂ : PolyList.eval ((leakPairs n (4 * i) 4).flatMap fun e => PolyList.var [e]) ζ =
        ((leakPairs n (4 * i) 4).map fun e => ζ [e]).sum := by
      simp [PolyList.eval_flatMap]
    rw [h₂, PolyList.eval_const, Int.cast_one, div_one, abs_div, abs_of_pos (pow_pos hT4 5),
      div_le_iff₀ (pow_pos hT4 5)] at h₁
    exact h₁.trans_eq (by ring)
  · -- the covariance
    have h₁ := abs_le_of_errorResidual hT hTt (hreg i hi).2.1
    have hd₁ : (.var (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
        massForm i * .var (shiftPairs (4 * i) [(2, 3)]) : RatForm (List (ℕ × ℕ))).Defined ζ := by
      simp [massForm]
    have hd₂ : (RatForm.const 8 * slopeForm i ^ 3 * (1 - slopeForm i)).Defined ζ := by
      simp only [RatForm.defined_mul, RatForm.defined_const, true_and, RatForm.defined_sub,
        RatForm.defined_one]
      exact ⟨(hds i).pow 3, hds i⟩
    rw [covError, RatForm.eval_sub (hdiv (by norm_num) hd₁) hd₂, RatForm.eval_div,
      RatForm.eval_pow, hTt, RatForm.eval_sub (RatForm.defined_var _) (by simp [massForm]),
      RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_mul, RatForm.eval_pow,
      RatForm.eval_sub RatForm.defined_one (hds i), RatForm.eval_const, RatForm.eval_one,
      RatForm.eval_var, RatForm.eval_var, hz, hs, Rat.cast_ofNat] at h₁
    refine ⟨?_, h₁⟩
    rw [value_hubCovRow (P := fun l => ζ (shiftPairs (4 * i) l)) (hnil i)]
    have e : ζ (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
        (T ^ 4) ^ 2 * s i * ζ (shiftPairs (4 * i) [(0, 1)]) -
        (T ^ 4) ^ 2 * s i * ζ (shiftPairs (4 * i) [(2, 3)]) + (T ^ 4) ^ 4 * s i ^ 2 -
          8 * (T ^ 4) ^ 5 * s i ^ 3 * (1 - s i) =
        (T ^ 4) ^ 5 * ((ζ (shiftPairs (4 * i) [(0, 1), (2, 3)]) -
          z i * ζ (shiftPairs (4 * i) [(2, 3)])) / (T ^ 4) ^ 5 - 8 * s i ^ 3 * (1 - s i)) := by
      have h₂ : ζ (shiftPairs (4 * i) [(0, 1)]) = (T ^ 4) ^ 2 * s i := hzs i
      rw [mul_sub ((T ^ 4) ^ 5), mul_div_cancel₀ _ (pow_pos hT4 5).ne', hzs, h₂]
      ring
    rw [e, abs_mul, abs_of_pos (pow_pos hT4 5)]
    exact (mul_le_mul_of_nonneg_left h₁ (pow_pos hT4 5).le).trans_eq (by ring)
  · -- the block probabilities
    have h₁ := abs_le_of_errorResidual hT hTt ((hreg i hi).2.2 l hl)
    have hlen : l.length ≠ 0 := by
      rcases (of_mem_hubBlocks l hl).1 with h | h | h <;> omega
    rw [blockError, RatForm.eval_sub (hdiv hlen (RatForm.defined_var _)) ((hds i).pow _),
      RatForm.eval_div, RatForm.eval_var, RatForm.eval_pow, RatForm.eval_pow, hs, hTt] at h₁
    rw [value_hubBlockRow (P := fun l => ζ (shiftPairs (4 * i) l)) (hnil i)]
    have htl : 0 < (T ^ 4) ^ l.length := pow_pos hT4 _
    have e : ζ (shiftPairs (4 * i) (starPairs l)) - (T ^ 4) ^ l.length * s i ^ (l.length - 1) =
        (T ^ 4) ^ l.length * (ζ (shiftPairs (4 * i) (starPairs l)) / (T ^ 4) ^ l.length -
          s i ^ (l.length - 1)) := by
      rw [mul_sub, mul_div_cancel₀ _ htl.ne']
    rw [e, abs_mul, abs_of_pos htl]
    exact mul_le_mul_of_nonneg_left h₁ htl.le

/-- **Soundness of the polynomial test**: if the polynomial of an equation in `b ≥ 1` unknowns is
negative at a law of the closure of the laws of hub networks with `n ≥ 4 b` terminals, then the
equation is solvable in positive integers. -/
theorem solvable_of_eval_hubPolynomial_neg {n b g : ℕ} {P : PolyList ℕ} (hn : 4 * b ≤ n)
    (hb : 1 ≤ b) (hP : P.UsesOnly {i | i < b}) (hg₁ : 1 ≤ g) (hg : P.degree ≤ g)
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ closure (hubLaws (Fin n)))
    (hneg : (hubPolynomial n b g P).eval (connReading μ) < 0) : P.HasPosRoot := by
  have hμ' : μ ∈ closure (finiteImageLaws (Setoid (Fin n))) :=
    closure_hubLaws_subset_closure_finiteImageLaws _ hμ
  have hone : connReading μ [] = 1 := by
    rw [connReading_def, connEvent_nil, lawProb_univ,
      PosetLaws.Laws.sum_eq_one_of_mem_closure hμ']
  obtain ⟨T, s, hT, hs, hv, hscale, hreg⟩ := exists_readings (ζ := connReading μ) hb hP hg
    (fun l => lawProb_nonneg_of_mem_closure hμ' _) hone (eval_testPoly_neg_iff.1 hneg)
  have hw (i : ℕ) (hi : i < b) : 0 < (s i)⁻¹ := inv_pos.2 (hs i hi)
  set U : ℝ := 1 + ∑ i ∈ range b, (s i)⁻¹
  have hU : 1 ≤ U := le_add_of_nonneg_right (sum_nonneg fun i hi => (hw i (mem_range.1 hi)).le)
  have hwU (i : ℕ) (hi : i < b) : (s i)⁻¹ ≤ U := by
    have := single_le_sum (f := fun i => (s i)⁻¹) (fun j hj => (hw j (mem_range.1 hj)).le)
      (mem_range.2 hi)
    linarith
  obtain ⟨hε, hε₂, hT₄⟩ := error_small hg₁ (Nat.succ_pos _) hT hU hscale
  have hT1 : T ≤ 1 := by linarith
  have hpow {i j : ℕ} (hij : j ≤ i) : T ^ i ≤ T ^ j := pow_le_pow_of_le_one hT.le hT1 hij
  -- the parameters are at most `2`, because the covariances are nonnegative
  have hs₂ (i : ℕ) (hi : i < b) : s i ≤ 2 := by
    have h₁ : connEvent n (shiftPairs (4 * i) [(0, 1), (2, 3)]) =
        connEvent n (shiftPairs (4 * i) [(0, 1)]) ∩ connEvent n (shiftPairs (4 * i) [(2, 3)]) :=
      connEvent_append (shiftPairs (4 * i) [(0, 1)]) (shiftPairs (4 * i) [(2, 3)])
    refine le_two_of_covError ?_ (pow_pos hT 4) ((hreg i hi).2.1.2.trans_lt ?_)
    · have h₂ := lawProb_mul_le_lawProb_inter hμ'
        (isUpperSet_connEvent (shiftPairs (4 * i) [(0, 1)]))
        (isUpperSet_connEvent (shiftPairs (4 * i) [(2, 3)]))
      rw [← h₁] at h₂
      exact sub_nonneg.2 h₂
    · calc T ^ 3 ≤ T := by simpa using hpow (show 1 ≤ 3 by norm_num)
        _ < 1 := by linarith
  -- the registers
  have hk (i : ℕ) (hi : i < b) :
      ∃ k : ℕ, |(s i)⁻¹ - k| ≤ 10 * registerConst * T * U ^ 5 := by
    obtain ⟨hleak, ⟨hcov, -⟩, hblock⟩ := hreg i hi
    obtain ⟨k, hk⟩ := hubRegister_sound (o := 4 * i) (by omega) hμ hT hT₄ (hs i hi) (hs₂ i hi)
      ((le_abs_self _).trans (hleak.trans (by
        rw [← pow_add]
        exact hpow (by norm_num)))) (fun l hl => (hblock l hl).trans (by
          rw [← pow_mul, ← pow_add]
          refine hpow ?_
          rcases (of_mem_hubBlocks l hl).1 with h | h | h <;> rw [h] <;> norm_num [hubOrder]))
      (hcov.trans (by
        rw [← pow_add]
        exact hpow (by norm_num)))
    refine ⟨k, hk.trans ?_⟩
    have := (hw i hi).le
    have := hwU i hi
    gcongr
  choose! k hk using hk
  -- rounding
  have h₀ := hP.eval_natCast_eq_zero (k := k) hg₁ hg (Nat.succ_pos _) (Nat.le_succ _) hU
    (fun i hi => (hw i hi).le) hwU hk hε hv
  refine (PolyList.hasPosRoot_iff ℝ).2 ⟨fun i => if i < b then k i else 1, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · -- `1 / sᵢ ≥ 1 / 2`, and the error is less than `1 / 2`
      have h₁ : 1 / 2 ≤ (s i)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (hs i hi) (hs₂ i hi)
      have h₂ := (abs_le.1 (hk i hi)).2
      have h₃ : (0 : ℝ) < k i := by linarith
      exact_mod_cast h₃
    · exact one_pos
  · rw [← h₀.1]
    exact hP.eval_congr fun i hi => by simp only [ite_eq_left (show i < b from hi)]

end Percolation
