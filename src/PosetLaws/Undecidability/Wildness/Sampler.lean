/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Main
public import PosetLaws.Undecidability.Wildness.Charge
public import PosetLaws.Undecidability.Wildness.Lipschitz
public import PosetLaws.Undecidability.Wildness.Objective
public import PosetLaws.Undecidability.Wildness.ReaderData
public import PosetLaws.Undecidability.Wildness.Records
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import PosetLaws.Tools.Analysis.MvPolynomial

/-!
# The dilated cap sampler

For a table `T` and a representation `E` of its tuples, the four-port price applied to the charged
representation `E.charge` gives a quadratic `Q(t, μ)` with the price bounds (`PriceBounds`). The
objective `f(μ) = μ_top + c Q(μ_top / τ, μ)` with `τ = 2^(-d-2)` and `c = τ / (2L)`, `L` the
Lipschitz constant of `Q` in `t`, satisfies: below the cap `τ t`, `f(μ) - τ t ≤ c Q(t, μ)` (the
Claim); `A_f(0) = 0`; `0 ≤ D ≤ K 2^(-τ/δ)` on `(0, τ]` (flatness); and at the caps `2^l q_e(y)`
the excess is bounded below and above by the price of the active record, whose least charged
height is `R = [N_e b (2S + 1)]⁴`. By the cap modulus the suprema over `F(B_m)` and the maxima over
`U(B_m)` agree. Together this is `ReaderData` (`exists_readerData`).

Outline: GUIDE.md §11.8, §11.9.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set MvPolynomial FourPortPrice GateMachine PosetLaws.Laws

/-- `τ = 2^(-d-2)` as a rational. -/
def samplerTau (d : ℕ) : ℚ :=
  2 ^ (-(d + 2 : ℤ))

/-- The constant `c = τ / (2 L)` with `L = 2 h² (2^d + 1)`. -/
def samplerConst (d h : ℕ) : ℚ :=
  samplerTau d / (2 * (2 * h ^ 2 * (2 ^ d + 1)))

/-- `τ = 2^(-d-2)` in `ℝ`. -/
theorem cast_samplerTau (d : ℕ) : (samplerTau d : ℝ) = 2 ^ (-(d + 2 : ℤ)) := by
  unfold samplerTau
  push_cast
  rfl

/-- `τ > 0`. -/
theorem samplerTau_pos (d : ℕ) : 0 < samplerTau d := by
  unfold samplerTau
  positivity

/-- `c > 0`. -/
theorem samplerConst_pos (d : ℕ) {h : ℕ} (hh : 0 < h) : 0 < samplerConst d h := by
  unfold samplerConst
  have hh' : (0 : ℚ) < h := by exact_mod_cast hh
  exact div_pos (samplerTau_pos d) (by positivity)

/-- `c L = τ / 2`. -/
theorem samplerConst_mul (d : ℕ) {h : ℕ} (hh : 0 < h) :
    (samplerConst d h : ℝ) * (2 * h ^ 2 * (2 ^ d + 1)) = 2 ^ (-(d + 2 : ℤ)) / 2 := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hd' : (2 : ℝ) ^ d + 1 ≠ 0 := by positivity
  unfold samplerConst
  rw [Rat.cast_div, cast_samplerTau]
  push_cast
  field_simp

variable {W : Set (Fin 4 → ℕ)} {E : Representation} {d : ℕ}
  {Q : MvPolynomial (Option (Cube (d + 15))) ℚ} {ξ : ℚ} {C : ℝ} {h : ℕ}

/-- At the exact cap `μ_top = τ t`: `f(μ) - τ t = c Q(t, μ)`. -/
theorem aeval_samplerObjective_sub_of_top_eq (c : ℚ) {μ : Cube (d + 15) → ℝ} {t : ℝ}
    (hμ : μ ⊤ = 2 ^ (-(d + 2 : ℤ)) * t) :
    aeval μ (samplerObjective Q (samplerTau d) c) - 2 ^ (-(d + 2 : ℤ)) * t =
      c * priceEval Q t μ := by
  have hτ : (2 : ℝ) ^ (-(d + 2 : ℤ)) ≠ 0 := by positivity
  have ht : μ ⊤ / (samplerTau d : ℝ) = t := by
    rw [cast_samplerTau, hμ]
    field_simp
  rw [aeval_samplerObjective, ht, hμ]
  ring

/-- **The Claim**: below the cap `τ t`, `f(μ) - τ t ≤ c Q(t, μ)` on `U(B_m)`. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.aeval_sub_le
    (hP : PriceBounds W E d Q ξ C h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {μ : Cube (d + 15) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) (hμt : μ ⊤ ≤ 2 ^ (-(d + 2 : ℤ)) * t) :
    aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) - 2 ^ (-(d + 2 : ℤ)) * t ≤
      samplerConst d h * priceEval Q t μ := by
  rw [aeval_samplerObjective, cast_samplerTau]
  have hτ : (0 : ℝ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hu0 : 0 ≤ μ ⊤ := (closure_finiteImageLaws_subset_simplex hμ).1 ⊤
  have hsimp : μ ∈ simplex (Cube (d + 15)) := closure_finiteImageLaws_subset_simplex hμ
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = μ ⊤ / 2 ^ (-(d + 2 : ℤ)) := ⟨_, rfl⟩
  rw [← hsdef]
  have hus : 2 ^ (-(d + 2 : ℤ)) * s = μ ⊤ := by
    rw [hsdef]
    field_simp
  have hs0 : 0 ≤ s := by
    rw [hsdef]
    exact div_nonneg hu0 hτ.le
  have hst : s ≤ t :=
    le_of_mul_le_mul_left (by rw [hus]; exact hμt) hτ
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.trans ht.2⟩
  have hL := hP.lipschitz s hs t ht μ hsimp
  have habs : |s - t| = t - s := by
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.2 hst)
  rw [habs] at hL
  have hlip := le_trans (le_abs_self _) hL
  have hcL := samplerConst_mul d hP.h_pos
  have hc0 : (0 : ℝ) ≤ (samplerConst d h : ℝ) :=
    Rat.cast_nonneg.2 (samplerConst_pos d hP.h_pos).le
  have h1 := mul_le_mul_of_nonneg_left hlip hc0
  have h2 : (samplerConst d h : ℝ) * (2 * h ^ 2 * (2 ^ d + 1) * (t - s)) =
      2 ^ (-(d + 2 : ℤ)) / 2 * (t - s) := by
    rw [← hcL]
    ring
  have h3 : 0 ≤ 2 ^ (-(d + 2 : ℤ)) * (t - s) := mul_nonneg hτ.le (sub_nonneg.2 hst)
  linarith

/-- Below the cap `τ t`, `f(μ) - τ t ≤ 0`, or some pair active at `t` bounds it by its price. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.aeval_sub_le_zero_or
    (hP : PriceBounds W E d Q ξ C h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {μ : Cube (d + 15) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) (hμt : μ ⊤ ≤ 2 ^ (-(d + 2 : ℤ)) * t) :
    aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) - 2 ^ (-(d + 2 : ℤ)) * t ≤ 0 ∨
      ∃ j ∈ W, ∃ l : Fin 2, 0 < ramp j l t ∧
        aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) -
            2 ^ (-(d + 2 : ℤ)) * t ≤
          samplerConst d h * ((1 + C / E.leastHeight j) * pricePi E j l t) := by
  have hc0 : (0 : ℝ) ≤ (samplerConst d h : ℝ) :=
    Rat.cast_nonneg.2 (samplerConst_pos d hP.h_pos).le
  have hA := hP.aeval_sub_le ht hμ hμt
  by_cases hpos : 0 < priceEval Q t μ
  · right
    obtain ⟨j, hj, l, hr, hle⟩ := hP.le_of_pos t ht μ hμ hpos
    exact ⟨j, hj, l, hr, hA.trans (mul_le_mul_of_nonneg_left hle hc0)⟩
  · left
    linarith [mul_nonpos_of_nonneg_of_nonpos hc0 (not_lt.1 hpos)]

/-- `A_f(0) = 0`. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.capMax_zero
    (hP : PriceBounds W E d Q ξ C h) (hW : ∀ j ∈ W, 1 ≤ j 0) :
    capMax (fun μ => aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h))) 0 = 0 := by
  have hc : (0 : ℝ) < samplerConst d h := by exact_mod_cast samplerConst_pos d hP.h_pos
  obtain ⟨μ₀, hμ₀, hμ₀top, hμ₀Q⟩ := hP.exists_nonneg 0 (Set.left_mem_Icc.2 zero_le_one)
  have hle : capMax (fun μ => aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h))) 0
      ≤ 0 := by
    refine capMax_le (by omega) le_rfl ?_
    intro μ hμ hμt
    have hμt' : μ ⊤ ≤ 2 ^ (-(d + 2 : ℤ)) * 0 := by
      rw [mul_zero]
      exact hμt
    rcases PriceBounds.aeval_sub_le_zero_or hP (Set.left_mem_Icc.2 zero_le_one) hμ hμt' with
      h1 | ⟨j, hj, l, hjt, -⟩
    · rw [mul_zero] at h1
      linarith
    · exact absurd (ramp_zero (hW j hj) l) hjt.ne'
  refine le_antisymm hle ?_
  unfold capMax
  have hval := aeval_samplerObjective_sub_of_top_eq (Q := Q) (samplerConst d h) hμ₀top
  rw [mul_zero, sub_zero] at hval
  have hnn : 0 ≤ aeval μ₀ (samplerObjective Q (samplerTau d) (samplerConst d h)) := by
    rw [hval]
    exact mul_nonneg hc.le hμ₀Q
  exact hnn.trans (le_capMax (continuous_aeval _).continuousOn (subset_closure hμ₀)
    (hμ₀top.le.trans_eq (mul_zero _)))

/-- `D ≥ 0` on `(0, τ]`. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.capExcess_nonneg
    (hP : PriceBounds W E d Q ξ C h) (hW : ∀ j ∈ W, 1 ≤ j 0)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 ((2 : ℝ) ^ (-(d + 2 : ℤ)))) :
    0 ≤ capExcess (samplerObjective Q (samplerTau d) (samplerConst d h)) δ := by
  obtain ⟨hδ0, hδτ⟩ := hδ
  have hτ : (0 : ℝ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hc : (0 : ℝ) < samplerConst d h := by exact_mod_cast samplerConst_pos d hP.h_pos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, δ = 2 ^ (-(d + 2 : ℤ)) * t :=
    ⟨δ / 2 ^ (-(d + 2 : ℤ)), by field_simp⟩
  have ht0 : 0 ≤ t := (pos_of_mul_pos_right (ht ▸ hδ0) hτ.le).le
  have ht1 : t ≤ 1 := (mul_le_iff_le_one_right hτ).1 (ht ▸ hδτ)
  obtain ⟨μ₀, hμ₀, hμ₀top, hμ₀Q⟩ := hP.exists_nonneg t ⟨ht0, ht1⟩
  have hμ₀δ : μ₀ ⊤ ≤ δ := hμ₀top.le.trans_eq ht.symm
  have hval := aeval_samplerObjective_sub_of_top_eq (Q := Q) (samplerConst d h) hμ₀top
  have hF : δ ≤ aeval μ₀ (samplerObjective Q (samplerTau d) (samplerConst d h)) := by
    have := mul_nonneg hc.le hμ₀Q
    linarith
  have hle : aeval μ₀ (samplerObjective Q (samplerTau d) (samplerConst d h)) ≤
      capMax (fun μ => aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h))) δ :=
    le_capMax (continuous_aeval _).continuousOn (subset_closure hμ₀) hμ₀δ
  have hz := hP.capMax_zero hW
  unfold capExcess
  rw [hz]
  linarith

/-- A pair active at `t > 0` whose quadruple has `j₀ ≥ 1`, `j₃ ≥ 2^(j₁)` and a certificate has
price at most `2^(-1/t)`. -/
theorem pricePi_le_two_rpow (hE : E.Represents W) (hW : ∀ j ∈ W, 1 ≤ j 0 ∧ 2 ^ j 1 ≤ j 3)
    {j : Fin 4 → ℕ} (hj : j ∈ W) {l : Fin 2} {t : ℝ} (ht : 0 < t) (hjt : 0 < ramp j l t) :
    pricePi E j l t ≤ 2 ^ (-1 / t) := by
  have hcert := hE.exists_isCertificate hj
  have h1 : 2 ^ j 1 ≤ j 3 := (hW j hj).2
  have h2 : j 3 ≤ E.leastHeight j := Representation.le_leastHeight hcert 3
  have hR : (2 : ℝ) ^ (j 1) ≤ (E.leastHeight j : ℝ) := by exact_mod_cast h1.trans h2
  have hB : 1 < (j 1 : ℝ) * t := one_lt_mul_of_ramp_pos (hW j hj).1 hjt
  have hinv : 1 / t ≤ (j 1 : ℝ) := by
    rw [div_le_iff₀ ht]
    exact hB.le
  have hexp : -(j 1 : ℝ) ≤ -1 / t := by
    rw [neg_div]
    exact neg_le_neg hinv
  calc pricePi E j l t ≤ (E.leastHeight j : ℝ)⁻¹ := pricePi_le_inv_leastHeight E hcert l t
    _ ≤ ((2 : ℝ) ^ (j 1))⁻¹ := inv_anti₀ (by positivity) hR
    _ = (2 : ℝ) ^ (-(j 1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (-1 / t) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- **Flatness**: `D(δ) ≤ K 2^(-τ/δ)` on `(0, τ]` with `K = max(1, c (1 + C))`. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.capExcess_le
    (hP : PriceBounds W E d Q ξ C h) (hE : E.Represents W)
    (hW : ∀ j ∈ W, 1 ≤ j 0 ∧ 2 ^ j 1 ≤ j 3) {δ : ℝ}
    (hδ : δ ∈ Ioc 0 ((2 : ℝ) ^ (-(d + 2 : ℤ)))) :
    capExcess (samplerObjective Q (samplerTau d) (samplerConst d h)) δ ≤
      max 1 (samplerConst d h * (1 + C)) * 2 ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by
  obtain ⟨hδ0, hδτ⟩ := hδ
  have hτ : (0 : ℝ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hc : (0 : ℝ) < samplerConst d h := by exact_mod_cast samplerConst_pos d hP.h_pos
  have hC0 : (0 : ℝ) ≤ C := by linarith [hP.one_le_C]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, δ = 2 ^ (-(d + 2 : ℤ)) * t :=
    ⟨δ / 2 ^ (-(d + 2 : ℤ)), by field_simp⟩
  have ht0 : 0 < t := pos_of_mul_pos_right (ht ▸ hδ0) hτ.le
  have ht1 : t ≤ 1 := (mul_le_iff_le_one_right hτ).1 (ht ▸ hδτ)
  have hexp' : -1 / t = -(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ := by
    rw [ht]
    field_simp
  have hexp : (2 : ℝ) ^ (-1 / t) = (2 : ℝ) ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by
    rw [hexp']
  have key : capMax (fun μ => aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h))) δ ≤
      δ + max 1 (samplerConst d h * (1 + C)) * 2 ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by
    refine capMax_le (by omega) hδ0.le ?_
    intro μ hμ hμδ
    have hμt : μ ⊤ ≤ 2 ^ (-(d + 2 : ℤ)) * t := hμδ.trans_eq ht
    rcases PriceBounds.aeval_sub_le_zero_or hP ⟨ht0.le, ht1⟩ hμ hμt with
      h1 | ⟨j, hj, l, hjt, h2⟩
    · have hK : 0 < max 1 (samplerConst d h * (1 + C)) *
          2 ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by
        have : (0 : ℝ) < 2 ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by positivity
        exact mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) this
      linarith
    · have hcert := hE.exists_isCertificate hj
      have hπ := pricePi_le_two_rpow hE hW hj ht0 hjt
      have hR1 : (1 : ℝ) ≤ (E.leastHeight j : ℝ) := by
        exact_mod_cast Representation.one_le_leastHeight hcert
      have hCR : C / (E.leastHeight j : ℝ) ≤ C := div_le_self hC0 hR1
      have hinner : (1 + C / (E.leastHeight j : ℝ)) * pricePi E j l t ≤
          (1 + C) * 2 ^ (-1 / t) :=
        mul_le_mul (by linarith) hπ (pricePi_nonneg E j l t) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hinner hc.le
      have h4 : (samplerConst d h : ℝ) * ((1 + C) * 2 ^ (-1 / t)) ≤
          max 1 (samplerConst d h * (1 + C)) * 2 ^ (-1 / t) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      rw [hexp] at h3 h4
      linarith
  unfold capExcess
  rw [hP.capMax_zero (fun j hj => (hW j hj).1)]
  linarith [key]

/-- The least charged height of the tuple of a record of the table is its charged height. -/
theorem leastHeight_charge_tuple {T : Set (ℕ × Record)} {E₀ : Representation}
    (hE₀ : E₀.Represents (tableTuples T)) {e : ℕ} {ρ : Record} (hρ : (e, ρ) ∈ T) :
    E₀.charge.leastHeight (ρ.tuple e) = chargedHeight E₀ e ρ := by
  have hcert : ∃ n, E₀.IsCertificate (ρ.tuple e) n := (hE₀ _).1 ⟨(e, ρ), hρ, rfl⟩
  rw [E₀.leastHeight_charge hcert (ρ.one_le_tuple e 1), chargedHeight, Record.tuple_one]

/-- The quadruples of a table satisfy `j₀ ≥ 1` and `j₃ ≥ 2^(j₁)`. -/
theorem one_le_and_le_of_mem_tableTuples {T : Set (ℕ × Record)} {j : Fin 4 → ℕ}
    (hj : j ∈ tableTuples T) : 1 ≤ j 0 ∧ 2 ^ j 1 ≤ j 3 := by
  obtain ⟨e, ρ, -, rfl⟩ := mem_tableTuples.1 hj
  refine ⟨ρ.one_le_tuple e 0, ?_⟩
  rw [Record.tuple_one, Record.tuple_three]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)

/-- The lower bound of the sampler. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.sampler_lower
    {T : Set (ℕ × Record)} {E₀ : Representation}
    (hE₀ : E₀.Represents (tableTuples T)) (hP : PriceBounds (tableTuples T) E₀.charge d Q ξ C h)
    (e : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) {ρ : Record} (hρ : (e, ρ) ∈ T) :
    ∃ μ ∈ finiteImageLaws (Cube (d + 15)),
      μ ⊤ = 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ∧
      samplerConst d h * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
          min (ξ : ℝ) (ρ.ramp y / chargedHeight E₀ e ρ) ^ priceExp ≤
        aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) -
          2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y := by
  have hj : ρ.tuple e ∈ tableTuples T := mem_tableTuples.2 ⟨e, ρ, hρ, rfl⟩
  obtain ⟨μ, hμF, hμtop, hineq⟩ :=
    hP.exists_le (sampleParam e l y) (sampleParam_mem_Icc e l hy) (ρ.tuple e) hj l
  rw [leastHeight_charge_tuple hE₀ hρ, Record.ramp_tuple_sampleParam] at hineq
  refine ⟨μ, hμF, ?_, ?_⟩
  · rw [two_pow_mul_sampleCap]
    exact hμtop
  · rw [two_pow_mul_sampleCap, ← Record.label_tuple ρ e l]
    have h1 := aeval_samplerObjective_sub_of_top_eq (Q := Q) (d := d) (samplerConst d h)
      (μ := μ) (t := sampleParam e l y) hμtop
    have hc : (0 : ℝ) ≤ (samplerConst d h : ℝ) := by
      exact_mod_cast (samplerConst_pos d hP.h_pos).le
    have key := mul_le_mul_of_nonneg_left hineq hc
    rw [h1]
    linarith [key]

/-- The upper bound of the sampler. -/
theorem _root_.PosetLaws.Undecidability.FourPortPrice.PriceBounds.sampler_upper
    {T : Set (ℕ × Record)} {E₀ : Representation}
    (hE₀ : E₀.Represents (tableTuples T)) (hP : PriceBounds (tableTuples T) E₀.charge d Q ξ C h)
    (e : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) {μ : Cube (d + 15) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15))))
    (hμy : μ ⊤ ≤ 2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) :
    aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) -
        2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ≤ 0 ∨
      ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y ∧
        aeval μ (samplerObjective Q (samplerTau d) (samplerConst d h)) -
            2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y ≤
          samplerConst d h * (1 + C / chargedHeight E₀ e ρ) *
            ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
              (ρ.ramp y / chargedHeight E₀ e ρ) ^ priceExp := by
  rw [two_pow_mul_sampleCap] at hμy ⊢
  rcases hP.aeval_sub_le_zero_or (sampleParam_mem_Icc e l hy) hμ hμy with
    h | ⟨j, hj, l', hpos, hbound⟩
  · exact Or.inl h
  · obtain ⟨e', ρ', hρ', rfl⟩ := mem_tableTuples.1 hj
    obtain ⟨he, hl⟩ := Record.eq_of_ramp_tuple_pos ρ' hy hpos
    rw [he] at hρ' hpos hbound
    rw [hl] at hpos hbound
    refine Or.inr ⟨ρ', hρ', ?_, ?_⟩
    · rw [← Record.ramp_tuple_sampleParam ρ' e l y]
      exact hpos
    · rw [pricePi, Record.label_tuple, Record.ramp_tuple_sampleParam,
        leastHeight_charge_tuple hE₀ hρ'] at hbound
      refine hbound.trans_eq ?_
      ring

/-- **The dilated cap sampler.** Let `E₀` represent the tuples of a table `T`, and let `d` be
admissible for the price program of the charged representation. Then some rational quadratic
objective on `B_(d+15)` samples the table, with the least witness sums `S_{e,ρ}` of `E₀`. -/
theorem exists_readerData {T : Set (ℕ × Record)} {E₀ : Representation}
    (hE₀ : E₀.Represents (tableTuples T)) {d : ℕ}
    (hd : AdmissibleDim d E₀.charge.priceDisplays) :
    ∃ (f : MvPolynomial (Cube (d + 15)) ℚ) (c ξ : ℚ) (C K : ℝ),
      ReaderData T d f c ξ C K fun e ρ => E₀.leastSum (ρ.tuple e) := by
  have hE := hE₀.charge
  have hW : ∀ j ∈ tableTuples T, ∀ i, 1 ≤ j i := by
    rintro j hj i
    obtain ⟨e, ρ, -, rfl⟩ := mem_tableTuples.1 hj
    exact ρ.one_le_tuple e i
  obtain ⟨Q, ξ, C, h, hQ⟩ := fourPortPrice hE hW hd
  have hW0 : ∀ j ∈ tableTuples T, 1 ≤ j 0 := fun j hj => hW j hj 0
  obtain ⟨B, -, hB⟩ :=
    exists_tvLipschitz_aeval (samplerObjective Q (samplerTau d) (samplerConst d h))
  exact ⟨samplerObjective Q (samplerTau d) (samplerConst d h), samplerConst d h, ξ, C,
    max 1 (samplerConst d h * (1 + C)),
    { totalDegree_le := totalDegree_samplerObjective_le hQ.totalDegree_le _ _
      pos := samplerConst_pos d hQ.h_pos
      xi_pos := hQ.xi_pos
      xi_lt_one := hQ.xi_le.trans_lt (by norm_num)
      one_le_C := hQ.one_le_C
      one_le_K := le_max_left _ _
      capMax_zero := hQ.capMax_zero hW0
      capSup_eq := fun δ hδ => capSup_eq_capMax (by omega) hB hδ
      excess_nonneg := fun δ hδ => hQ.capExcess_nonneg hW0 hδ
      excess_le := fun δ hδ =>
        hQ.capExcess_le hE (fun j hj => one_le_and_le_of_mem_tableTuples hj) hδ
      lower := fun e y hy l ρ hρ _ => hQ.sampler_lower hE₀ e hy l hρ
      upper := fun e y hy l μ hμ hμy => hQ.sampler_upper hE₀ e hy l hμ hμy }⟩

end PosetLaws.Undecidability.Wildness
