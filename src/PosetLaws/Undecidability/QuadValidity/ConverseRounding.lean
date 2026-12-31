/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadValidity.Evaluation
public import PosetLaws.Undecidability.RegisterRounding
public import PosetLaws.Tools.Algebra.Sums

/-!
# Approximate readings with small errors give an integer solution

Outline: GUIDE.md §6.9.

Statement in words: suppose real readings `x, z, vᵢ, aᵢ, qᵢ` in `[0, 1]` and genuine laws `νᵢ`
on `B 12` satisfy, up to `η`: `z = x^65536`, `x z = 0`, `aᵢ (vᵢ + 8x) = 8x`, the comparison law
`νᵢ = qᵢ D₀³ w₁₂(aᵢ/8, x⁵¹²)` (as the explicit polynomial of the comparison coefficients), and
every equation of a small system multiplied by `x²` at `vᵢ = x uᵢ`. If `z > 0` and
`η ≤ ε z` with `ε ≤ 1/2`, then `0 < x ≤ ε` and `η ≤ x^65536`. For `x` small, the rounding of a
register (`Undecidability/RegisterRounding`) with `sᵢ = aᵢ/8` and `t = x⁵¹²` says that `vᵢ/x` is
within `O(x²⁵)` of a natural number `nᵢ`, and each equation at `n` is an integer of absolute value
`O(x²⁴) < 1`, hence `0`. The constants are explicit: `|vᵢ/x - nᵢ| ≤ 2⁷⁶ x²⁵`
(`exists_near_nat`), and `x ≤ 1/(2⁷⁹ (K + 1))` is small enough, with `K` the sum of the absolute
values of all coefficients of the system (`coeffSize`, `soluble_of_approxSol`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Tools PosetLaws.Laws

/-! ### Equations at real unknowns -/

/-- An equation multiplied by `x²`, at `vᵢ = x uᵢ`: `∑ c vᵢ vⱼ + ∑ c x vᵢ + c₀ x²`. -/
noncomputable def QuadEq.homog (e : QuadEq) (x : ℝ) (v : ℕ → ℝ) : ℝ :=
  (e.1.map fun t => (t.1 : ℝ) * v t.2.1 * v t.2.2).sum +
    (e.2.1.map fun t => (t.1 : ℝ) * x * v t.2).sum + e.2.2 * x ^ 2

/-- The sum of the absolute values of the coefficients of the unknowns of an equation. -/
noncomputable def QuadEq.coeffSum (e : QuadEq) : ℝ :=
  (e.1.map fun t => |(t.1 : ℝ)|).sum + (e.2.1.map fun t => |(t.1 : ℝ)|).sum

/-- The sum of the absolute values of all coefficients of a system. -/
noncomputable def coeffBound (S : QuadSystem) : ℝ :=
  (S.map fun e => e.coeffSum + |(e.2.2 : ℝ)|).sum

/-- The sum of the absolute values of all coefficients of a system, as a natural number. -/
def QuadSystem.coeffSize (S : QuadSystem) : ℕ :=
  (S.map fun q => (q.1.map fun t => t.1.natAbs).sum + (q.2.1.map fun t => t.1.natAbs).sum +
    q.2.2.natAbs).sum

theorem coeffBound_eq (S : QuadSystem) : coeffBound S = S.coeffSize := by
  simp only [coeffBound, QuadSystem.coeffSize, QuadEq.coeffSum, Nat.cast_list_sum, List.map_map,
    Function.comp_def, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]

/-- `homog` is `x²` times the value of the equation at the unknowns `vᵢ / x`. -/
theorem QuadEq.homog_eq (e : QuadEq) {x : ℝ} (hx : x ≠ 0) (v : ℕ → ℝ) :
    e.homog x v = x ^ 2 * e.evalR fun i => v i / x := by
  simp only [QuadEq.homog, QuadEq.evalR, mul_add, ← List.sum_map_mul_left]
  rw [mul_comm (x ^ 2) (e.2.2 : ℝ)]
  congr 2 <;> refine congrArg List.sum (List.map_congr_left fun t _ => ?_) <;> field_simp

/-- The coefficient sum of an equation is nonnegative. -/
theorem QuadEq.coeffSum_nonneg (e : QuadEq) : 0 ≤ e.coeffSum :=
  add_nonneg (List.sum_nonneg (List.forall_mem_map.2 fun _ _ => abs_nonneg _))
    (List.sum_nonneg (List.forall_mem_map.2 fun _ _ => abs_nonneg _))

/-- The total coefficient bound of a system is nonnegative. -/
theorem coeffBound_nonneg (S : QuadSystem) : 0 ≤ coeffBound S :=
  List.sum_nonneg (List.forall_mem_map.2 fun e _ => add_nonneg e.coeffSum_nonneg (abs_nonneg _))

/-- The coefficients of an equation of a system are bounded by the coefficient bound. -/
theorem coeffSum_le_coeffBound {S : QuadSystem} {e : QuadEq} (he : e ∈ S) :
    e.coeffSum + |(e.2.2 : ℝ)| ≤ coeffBound S :=
  List.single_le_sum (List.forall_mem_map.2 fun e _ => add_nonneg e.coeffSum_nonneg (abs_nonneg _))
    _ (List.mem_map_of_mem he)

/-- Changing the unknowns of an equation (all below `nReg`) by at most `d ≤ 1`, at unknowns
bounded by `U ≥ 1`, changes its value by at most `3 U d` times its coefficient sum. -/
theorem QuadEq.abs_evalR_sub_le (e : QuadEq) {u u' : ℕ → ℝ} {d U : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ 1) (hU : 1 ≤ U)
    (he : (∀ t ∈ e.1, t.2.1 < nReg ∧ t.2.2 < nReg) ∧ ∀ t ∈ e.2.1, t.2 < nReg)
    (h : ∀ i < nReg, |u i - u' i| ≤ d ∧ |u i| ≤ U) :
    |e.evalR u - e.evalR u'| ≤ e.coeffSum * (3 * U * d) := by
  have hprod : ∀ i < nReg, ∀ j < nReg, |u i * u j - u' i * u' j| ≤ 3 * U * d := by
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := h i hi
    obtain ⟨hj1, hj2⟩ := h j hj
    have hu'i : |u' i| ≤ U + d := by
      linarith [abs_sub_abs_le_abs_sub (u' i) (u i), abs_sub_comm (u' i) (u i)]
    calc |u i * u j - u' i * u' j| = |(u i - u' i) * u j + u' i * (u j - u' j)| := by
          congr 1; ring
      _ ≤ d * U + (U + d) * d := (abs_add_le _ _).trans <| by rw [abs_mul, abs_mul]; gcongr
      _ ≤ 3 * U * d := by linarith [mul_le_mul_of_nonneg_right (hd1.trans hU) hd0]
  have hq : ∀ t ∈ e.1, |(t.1 : ℝ) * u t.2.1 * u t.2.2 - (t.1 : ℝ) * u' t.2.1 * u' t.2.2| ≤
      |(t.1 : ℝ)| * (3 * U * d) := fun t ht => by
    rw [mul_assoc (t.1 : ℝ), mul_assoc (t.1 : ℝ), ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hprod _ (he.1 t ht).1 _ (he.1 t ht).2) (abs_nonneg _)
  have hl : ∀ t ∈ e.2.1, |(t.1 : ℝ) * u t.2 - (t.1 : ℝ) * u' t.2| ≤ |(t.1 : ℝ)| * (3 * U * d) :=
    fun t ht => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left ((h _ (he.2 t ht)).1.trans
        (le_mul_of_one_le_left hd0 (by linarith))) (abs_nonneg _)
  have h1 := abs_list_sum_map_sub_le _ _ _ _ hq
  have h2 := abs_list_sum_map_sub_le _ _ _ _ hl
  rw [List.sum_map_mul_right] at h1 h2
  unfold QuadEq.evalR QuadEq.coeffSum
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### Approximate readings -/

/-- **Approximate readings** at level `η`: the relations among the real readings that the
display residuals force on genuine laws. -/
structure ApproxSol (S : QuadSystem) (η x z : ℝ) (v a q : ℕ → ℝ) (ν : ℕ → Cube 12 → ℝ) :
    Prop where
  x_nonneg : 0 ≤ x
  z_near : |z - x ^ 65536| ≤ η
  force : |x * z| ≤ η
  v_nonneg : ∀ i < nReg, 0 ≤ v i
  v_le_one : ∀ i < nReg, v i ≤ 1
  a_nonneg : ∀ i < nReg, 0 ≤ a i
  a_le_one : ∀ i < nReg, a i ≤ 1
  recip : ∀ i < nReg, |a i * (v i + 8 * x) - 8 * x| ≤ η
  cmp_mem : ∀ i < nReg, ν i ∈ closure (finiteImageLaws (Cube 12))
  cmp : ∀ i < nReg, ∀ y, |ν i y - q i * ∑ b ∈ range 6, ∑ j ∈ range 10,
    (combCoeff y b j : ℝ) * (a i / 8) ^ b * (x ^ 512) ^ j / 720| ≤ η
  eq : ∀ e ∈ S, |e.homog x v| ≤ η

variable {S : QuadSystem} {η x z : ℝ} {v a q : ℕ → ℝ} {ν : ℕ → Cube 12 → ℝ}

/-- The scalars: `0 < x ≤ ε` and `η ≤ x^65536`. -/
theorem pos_le_of_approxSol (hA : ApproxSol S η x z v a q ν) (hz : 0 < z) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hη : η ≤ ε * z) : 0 < x ∧ x ≤ ε ∧ η ≤ x ^ 65536 := by
  have hεz : ε * z ≤ 1 / 2 * z := mul_le_mul_of_nonneg_right hε hz.le
  have hzX := (abs_le.mp hA.z_near).2
  refine ⟨hA.x_nonneg.lt_of_ne fun h => ?_, le_of_mul_le_mul_right ?_ hz, by linarith⟩
  · rw [← h, zero_pow (by norm_num)] at hzX
    linarith
  · exact (le_abs_self _).trans (hA.force.trans hη)

/-- The integer test at `t = x⁵¹²`: for `x ≤ 1/16`, each `vᵢ/x` is a natural number up to
`2⁷⁶ x²⁵`. -/
theorem exists_near_nat (hA : ApproxSol S η x z v a q ν) (hx : 0 < x) (hx16 : x ≤ 1 / 16)
    (hη : η ≤ x ^ 65536) {i : ℕ} (hi : i < nReg) : ∃ n : ℕ, |v i / x - n| ≤ 2 ^ 76 * x ^ 25 := by
  have hx1 : x ≤ 1 := hx16.trans (by norm_num)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hA.recip i hi)
  -- the reciprocal gate, with `g = (vᵢ + 8x)/9`, `p = x/9` and `s = aᵢ/8`
  have hg : |9 * ((v i + 8 * x) / 9) - v i - 8 * x| ≤ η := by
    rwa [show 9 * ((v i + 8 * x) / 9) - v i - 8 * x = 0 by ring, abs_zero]
  have hp : |9 * (x / 9) - x| ≤ η := by
    rwa [show 9 * (x / 9) - x = 0 by ring, abs_zero]
  have hps : |x / 9 - a i / 8 * ((v i + 8 * x) / 9)| ≤ η := by
    have h := abs_le.1 (hA.recip i hi)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hηx : η ≤ x / 100 := calc
    η ≤ x ^ 3 := hη.trans (pow_le_pow_of_le_one hx.le hx1 (by norm_num))
    _ = x * x ^ 2 := by ring
    _ ≤ x * (1 / 16) ^ 2 := by gcongr
    _ ≤ x / 100 := by linarith
  obtain ⟨hs4, hs6⟩ := Rounding.reciprocal_bounds hx hx16 hηx (hA.v_nonneg i hi)
    ((hA.v_le_one i hi).trans one_le_two) (div_nonneg (hA.a_nonneg i hi) (by norm_num)) hg hp hps
  have hinv := Rounding.abs_inv_sub_div_sub_eight_le hx hs4 hs6 hg hp hps
  -- the comparison law is within `t¹⁰⁰` of `w₁₂(sᵢ, t)`, `t = x⁵¹²`
  have hcmp : ∀ y, |720 * ν i y - ∑ b ∈ range 6, ∑ j ∈ range 10,
      (combCoeff y b j : ℝ) * (q i * (a i / 8) ^ b * (x ^ 512) ^ j)| ≤ 720 * η := fun y => by
    have e : ∑ b ∈ range 6, ∑ j ∈ range 10,
        (combCoeff y b j : ℝ) * (q i * (a i / 8) ^ b * (x ^ 512) ^ j) =
        720 * (q i * ∑ b ∈ range 6, ∑ j ∈ range 10,
          (combCoeff y b j : ℝ) * (a i / 8) ^ b * (x ^ 512) ^ j / 720) := by
      simp only [mul_sum]
      exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => by ring
    rw [e, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    exact mul_le_mul_of_nonneg_left (hA.cmp i hi y) (by norm_num)
  have hdist : ∑ y, |w12 (a i / 8) (x ^ 512) y - ν i y| ≤ (x ^ 512) ^ 100 := by
    have h720 : 0 ≤ 720 * η := by positivity
    refine (Rounding.sum_abs_w12_sub_le (δ' := 0) (by linarith) hs6 (by positivity)
      (fun _ _ _ _ => by rw [sub_self, abs_zero]) hcmp
      (by rwa [sum_eq_one_of_mem_closure (hA.cmp_mem i hi), sub_self, abs_zero])
      fun y => by rwa [sub_self, abs_zero]).trans ?_
    calc 4200 * (720 * η) + combCoeffMass * 0 ≤ 2 ^ 22 * x ^ 65536 := by linarith
      _ = (2 * x) ^ 22 * x ^ 65514 := by ring
      _ ≤ 1 * x ^ 51200 := mul_le_mul (pow_le_one₀ (by positivity) (by linarith))
          (pow_le_pow_of_le_one hx.le hx1 (by norm_num)) (by positivity) zero_le_one
      _ = (x ^ 512) ^ 100 := by ring
  obtain ⟨N, hN⟩ := Rounding.exists_int_abs_inv_sub_le hx hx16 hs4 hs6 (by positivity)
    (le_mul_of_one_le_left (by positivity) one_le_two) (hA.cmp_mem i hi) hdist
  obtain ⟨n, hn⟩ :=
    Rounding.exists_nat_abs_div_sub_le (div_nonneg (hA.v_nonneg i hi) hx.le) hinv hN
  have h44 : 44 * η / x ^ 2 ≤ 2 ^ 66 * x ^ 25 := by
    rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact mul_le_mul (by norm_num) (hη.trans (pow_le_pow_of_le_one hx.le hx1 (by norm_num))) hη0
      (by norm_num)
  refine ⟨n, hn.trans ((add_le_add_left h44 _).trans ?_)⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **Rounding**: approximate readings with `x ≤ 1/(2⁷⁹ (K + 1))`, `K` the sum of the absolute
values of the coefficients, and `η ≤ x^65536` give a solution. -/
theorem soluble_of_approxSol (hS : S.Small) (hA : ApproxSol S η x z v a q ν) (hx : 0 < x)
    (hxle : x ≤ 1 / (2 ^ 79 * (S.coeffSize + 1))) (hη : η ≤ x ^ 65536) : S.Soluble := by
  have hK := coeffBound_nonneg S
  rw [← coeffBound_eq, le_div_iff₀ (by positivity)] at hxle
  obtain ⟨B, hB⟩ : ∃ B : ℝ, (2 : ℝ) ^ 76 = B := ⟨_, rfl⟩
  have hB1 : 8 ≤ B := by rw [← hB]; norm_num
  -- the smallness of `x`: `B x + 3 K B x < 1/2`, `K` the coefficient bound
  have hBx : (3 * coeffBound S + 1) * B * x < 1 / 2 := by
    have h8 : x * (8 * B * (coeffBound S + 1)) ≤ 1 := by
      rw [← hB]
      exact le_trans (le_of_eq (by ring)) hxle
    have h0 : 0 ≤ B * x := by positivity
    linarith [mul_nonneg hK h0]
  have hx16 : x ≤ 1 / 16 := by
    linarith [mul_le_mul_of_nonneg_right hB1 hx.le,
      mul_nonneg (mul_nonneg hK (by linarith : 0 ≤ B)) hx.le]
  have hx1 : x ≤ 1 := by linarith
  replace hB1 : 0 ≤ B := by linarith
  have hx25 : B * x ^ 25 ≤ B * x :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx1 (by norm_num)) hB1
  choose n hn using fun i => show ∃ m : ℕ, i < nReg → |v i / x - m| ≤ B * x ^ 25 from
    if hi : i < nReg then (exists_near_nat hA hx hx16 hη hi).imp fun _ h _ => hB ▸ h
    else ⟨0, fun h => absurd h hi⟩
  refine ⟨n, fun e he => Int.abs_lt_one_iff.mp ?_⟩
  -- the equation at the readings `vᵢ / x` is at most `x^65534`
  have h1 : |e.evalR fun i => v i / x| ≤ x ^ 65534 := by
    have h := (hA.eq e he).trans hη
    rw [e.homog_eq hx.ne' v, abs_mul, abs_of_nonneg (sq_nonneg x),
      show x ^ 65536 = x ^ 2 * x ^ 65534 by ring] at h
    exact le_of_mul_le_mul_left h (by positivity)
  -- rounding the readings to `n` changes it by at most `3 K B x²⁴`
  have h2 : |(e.evalR fun i => v i / x) - e.evalR fun i => (n i : ℝ)| ≤
      e.coeffSum * (3 * (1 / x) * (B * x ^ 25)) :=
    e.abs_evalR_sub_le (by positivity) (by linarith [mul_nonneg (mul_nonneg hK hB1) hx.le])
      (one_le_one_div hx hx1) (hS.1 e he)
      fun i hi => ⟨hn i hi, by
        rw [abs_of_nonneg (div_nonneg (hA.v_nonneg i hi) hx.le)]
        exact div_le_div_of_nonneg_right (hA.v_le_one i hi) hx.le⟩
  have h3 : e.coeffSum * (3 * (1 / x) * (B * x ^ 25)) ≤ coeffBound S * (3 * B * x) := by
    rw [show 3 * (1 / x) * (B * x ^ 25) = 3 * B * x ^ 24 by field_simp]
    gcongr
    · linarith [coeffSum_le_coeffBound he, abs_nonneg (e.2.2 : ℝ)]
    · exact pow_le_of_le_one hx.le hx1 (by norm_num)
  have h4 : |((e.eval fun i => (n i : ℤ) : ℤ) : ℝ)| < 1 := by
    rw [← e.evalR_natCast n]
    linarith [abs_sub_abs_le_abs_sub (e.evalR fun i => (n i : ℝ)) (e.evalR fun i => v i / x),
      abs_sub_comm (e.evalR fun i => (n i : ℝ)) (e.evalR fun i => v i / x),
      pow_le_of_le_one hx.le hx1 (by norm_num : 65534 ≠ 0), mul_nonneg hB1 hx.le]
  exact_mod_cast h4

end PosetLaws.Undecidability
