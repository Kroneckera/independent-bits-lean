/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.UpperStepsCore
public import PosetLaws.Undecidability.FourPortPrice.Objective
public import PosetLaws.Laws.Association

/-!
# The relative upper bound

Statement 3 of the four-port price: on the closure `U(B_{d+15})`, a law with positive objective
is charged to an active record `(j, l)` of `W`, with `Q ≤ (1 + C / R_j) π_jl(t)`. The machine
enters through its statements 1 (range and products) and 2 (rounding) for the price program,
taken as hypotheses; its constants `C`, `x₀` come first, then the bound `ε` on `ξ`, then the
constants `C_p` and `H` (a lower bound for `h`).

Step 0 is proved here at the level of laws: association on the up-sets `{O₁ = 1}`, `{O₂ = 1}`
gives `Z ≥ b₁ b₂` (`bitMass_mul_bitMass_le_bothMass`), hence `Q ≤ (b₁ b₂)² - h² η²` with `η` the
largest residual, linking residuals included (`priceObj_le_sq_sub_sq`). The machine statements
are read on the marginal `marg d μ`, and Steps 1–8 (`exists_charge_of_approx` in
`FourPortPrice/UpperStepsCore`) conclude.

Outline: GUIDE.md §11.6, "The upper bound".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open Finset GateMachine PosetLaws.Laws

variable {d : ℕ} {μ : Cube (d + 15) → ℝ}

/-! ### Step 0: errors on the product scale -/

/-- On the closure, the output masses `b_i` are nonnegative. -/
theorem bitMass_nonneg (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) (i : Fin 3) :
    0 ≤ bitMass d i μ :=
  sum_nonneg_of_mem_closure hμ _

/-- On the closure, the output masses `b_i` are at most `1`. -/
theorem bitMass_le_one (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) (i : Fin 3) :
    bitMass d i μ ≤ 1 :=
  sum_le_one_of_mem_closure hμ _

/-- On the closure, the joint mass `Z` is at most `1`. -/
theorem bothMass_le_one (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) :
    bothMass d μ ≤ 1 :=
  sum_le_one_of_mem_closure hμ _

/-- **Step 0, association**: on the closure, `Z = μ(O₁ = 0, O₂ = 0) ≥ b₁ b₂`, from the
nonnegative covariance of the up-sets `{O₁ = 1}` and `{O₂ = 1}`. -/
theorem bitMass_mul_bitMass_le_bothMass (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) :
    bitMass d 0 μ * bitMass d 1 μ ≤ bothMass d μ := by
  -- the up-sets `U i = {O_{i+1} = 1}`; `b_i` and `Z` are the masses of `(U i)ᶜ` and `(U 0 ∪ U 1)ᶜ`
  let U : Fin 3 → Finset (Cube (d + 15)) := fun i => {z | z (outBit d i) = true}
  have hU : ∀ i, IsUpperSet (U i : Set (Cube (d + 15))) := fun i z w hzw hz => by
    simp only [U, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
    exact Bool.le_iff_imp.1 (hzw (outBit d i)) hz
  have hcompl : ∀ A : Finset (Cube (d + 15)), ∑ z ∈ Aᶜ, μ z = 1 - ∑ z ∈ A, μ z := fun A => by
    rw [eq_sub_iff_add_eq, add_comm, sum_add_sum_compl, sum_eq_one_of_mem_closure hμ]
  have hb : ∀ i, bitMass d i μ = 1 - ∑ z ∈ U i, μ z := fun i => by
    rw [← hcompl, bitMass]
    congr 1
    ext z
    simp [U]
  have hZ : bothMass d μ = 1 - ∑ z ∈ U 0 ∪ U 1, μ z := by
    rw [← hcompl, bothMass]
    congr 1
    ext z
    simp [U]
  have hcov := isAssociated_of_mem_closure hμ (hU 0) (hU 1)
  have hunion := sum_union_inter (s₁ := U 0) (s₂ := U 1) (f := μ)
  rw [hb, hb, hZ]
  unfold setCov at hcov
  linarith

/-- **Step 0**: on the closure, the objective is at most `(b₁ b₂)² - h² η²`, where `η` is the
largest of the machine residuals and the two linking residuals. -/
theorem priceObj_le_sq_sub_sq (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15))))
    (sx sp : Finset (Cube (d + 12))) (R : List (ResForm (d + 12))) (h : ℕ) (t : ℝ) :
    priceObj d sx sp R h t μ ≤ (bitMass d 0 μ * bitMass d 1 μ) ^ 2 -
      (h : ℝ) ^ 2 * max (resMax R t (marg d μ)) (max |bitMass d 0 μ - reading d sx (marg d μ)|
        |bitMass d 1 μ - reading d sp (marg d μ)|) ^ 2 := by
  have hZ := bitMass_mul_bitMass_le_bothMass hμ
  have hZ1 := bothMass_le_one hμ
  have hb0 := bitMass_nonneg hμ 0
  have hb1 := bitMass_nonneg hμ 1
  have hb0' := bitMass_le_one hμ 0
  have hb1' := bitMass_le_one hμ 1
  have hβ0 : 0 ≤ bitMass d 0 μ * bitMass d 1 μ := mul_nonneg hb0 hb1
  have hβ1 : bitMass d 0 μ * bitMass d 1 μ ≤ 1 :=
    (mul_le_mul hb0' hb1' hb1 zero_le_one).trans_eq (one_mul 1)
  have hq : bothMass d μ ^ 2 - 2 * bothMass d μ + 2 * (bitMass d 0 μ * bitMass d 1 μ) ≤
      (bitMass d 0 μ * bitMass d 1 μ) ^ 2 := by
    linarith [mul_nonneg (sub_nonneg.2 hZ) (by linarith : (0 : ℝ) ≤ 2 - bothMass d μ -
      bitMass d 0 μ * bitMass d 1 μ)]
  -- the square of a maximum of nonnegative numbers is at most the sum of their squares
  have hmax : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      max u (max v w) ^ 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
    intro u v w hu hv hw
    simp only [max_def]
    split_ifs <;> linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]
  have hM := hmax (resMax R t (marg d μ)) |bitMass d 0 μ - reading d sx (marg d μ)|
    |bitMass d 1 μ - reading d sp (marg d μ)| (resMax_nonneg R t (marg d μ)) (abs_nonneg _)
    (abs_nonneg _)
  rw [sq_abs, sq_abs] at hM
  have hS : resMax R t (marg d μ) ^ 2 ≤ ∑ ρ ∈ R.toFinset, ρ.eval t (marg d μ) ^ 2 :=
    resMax_sq_le_sum R t (marg d μ)
  have hbr : max (resMax R t (marg d μ)) (max |bitMass d 0 μ - reading d sx (marg d μ)|
      |bitMass d 1 μ - reading d sp (marg d μ)|) ^ 2 ≤
      ∑ ρ ∈ R.toFinset, ρ.eval t (marg d μ) ^ 2 +
        (bitMass d 0 μ - reading d sx (marg d μ)) ^ 2 +
        (bitMass d 1 μ - reading d sp (marg d μ)) ^ 2 := by
    linarith
  have hh := mul_le_mul_of_nonneg_left hbr (sq_nonneg (h : ℝ))
  unfold priceObj
  linarith

/-! ### Statement 3 -/

/-- **Statement 3, the relative upper bound** (Steps 0–8). -/
theorem exists_upper_constants (W : Set (Fin 4 → ℕ)) (E : Representation) (hE : E.Represents W)
    (hW : ∀ j ∈ W, ∀ i, 1 ≤ j i) (d : ℕ) {C x₀ : ℝ} (hC : 1 ≤ C) (hx₀ : 0 < x₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ξ : ℚ, 0 < ξ → (ξ : ℝ) ≤ ε →
      ∃ Cp H : ℝ, 1 ≤ Cp ∧ ∀ h : ℕ, H ≤ h →
      ∀ (S : Slot E → Finset (Cube (d + 12))) (R : List (ResForm (d + 12))),
        (∀ a ∈ E.affs ξ, affForm d S a ∈ R) →
        (∀ (t : ℝ), ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))),
          (∀ v, 0 ≤ reading d (S v) μ ∧ reading d (S v) μ ≤ 1 + 2 ^ d * resMax R t μ) ∧
          ∀ p ∈ E.prods,
            |reading d (S p.2.2) μ - reading d (S p.1) μ * reading d (S p.2.1) μ| ≤
              C * resMax R t μ) →
        (∀ (t : ℝ), ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))),
          0 < reading d (S (Slot.v 0)) μ → reading d (S (Slot.v 0)) μ ≤ x₀ →
          resMax R t μ ≤ reading d (S (Slot.v 0)) μ ^ 51201 →
          ∃ n : Fin E.k → ℕ, ∀ i,
            |reading d (S (Slot.v i.succ)) μ - reading d (S (Slot.v 0)) μ * n i| ≤
              C * reading d (S (Slot.v 0)) μ ^ 26) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ closure (finiteImageLaws (Cube (d + 15))),
          0 < priceObj d (S (Slot.v 0)) (S (Slot.nm .pStar)) R h t μ →
          ∃ j ∈ W, ∃ l : Fin 2, 0 < ramp j l t ∧
            priceObj d (S (Slot.v 0)) (S (Slot.nm .pStar)) R h t μ ≤
              (1 + Cp / E.leastHeight j) * pricePi E j l t := by
  have hC0 : (0 : ℝ) ≤ C := by linarith
  refine ⟨upperEps E C x₀, upperEps_pos E hC0 hx₀, fun ξ hξ hξε => ⟨upperCp C, upperH d C ξ,
    one_le_upperCp hC0, fun h hh S R hR hM₁ hM₂ t ht μ hμ hpos => ?_⟩⟩
  have hν := marg_mem_closure hμ
  have hν1 : ∑ y, marg d μ y = 1 := sum_eq_one_of_mem_closure hν
  set η := max (resMax R t (marg d μ))
    (max |bitMass d 0 μ - reading d (S (Slot.v 0)) (marg d μ)|
      |bitMass d 1 μ - reading d (S (Slot.nm .pStar)) (marg d μ)|) with hη_def
  have hη' : resMax R t (marg d μ) ≤ η := le_max_left _ _
  have hη0 : 0 ≤ η := (resMax_nonneg _ _ _).trans hη'
  have hobj := priceObj_le_sq_sub_sq hμ (S (Slot.v 0)) (S (Slot.nm .pStar)) R h t
  have hβ0 : 0 ≤ bitMass d 0 μ * bitMass d 1 μ :=
    mul_nonneg (bitMass_nonneg hμ 0) (bitMass_nonneg hμ 1)
  have hβ : (h : ℝ) * η < bitMass d 0 μ * bitMass d 1 μ := by
    have h1 : ((h : ℝ) * η) ^ 2 < (bitMass d 0 μ * bitMass d 1 μ) ^ 2 := by
      rw [mul_pow]
      linarith
    exact (pow_lt_pow_iff_left₀ (by positivity) hβ0 two_ne_zero).1 h1
  obtain ⟨hM₁a, hM₁b⟩ := hM₁ t (marg d μ) hν
  have hd0 : (0 : ℝ) ≤ 2 ^ d := by positivity
  exact exists_charge_of_approx hE hW hC hξ hξε hh ht (ℓ := fun w => reading d (S w) (marg d μ))
    hη0 (fun w => ⟨(hM₁a w).1, (hM₁a w).2.trans (by gcongr)⟩)
    (fun p hp => (hM₁b p hp).trans (by gcongr))
    (fun a ha => by
      rw [← ResForm.eval_affForm d S a t hν1]
      exact (abs_le_resMax (hR a ha) t _).trans hη')
    (fun h0 h1 h2 => hM₂ t (marg d μ) hν h0 h1 (hη'.trans h2))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    (bitMass_nonneg hμ 0) (bitMass_nonneg hμ 1) (bitMass_le_one hμ 0) (bitMass_le_one hμ 1) hβ
    (hobj.trans (by linarith [sq_nonneg ((h : ℝ) * η)]))

end PosetLaws.Undecidability.FourPortPrice
