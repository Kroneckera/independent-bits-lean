/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.FourPortPrice.Basic
public import PosetLaws.Undecidability.GateMachine.Basic
public import PosetLaws.Laws.PushForward
public import PosetLaws.Undecidability.CubeLaws
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial

/-!
# The price objective

The quadratic `Q` of the four-port price on `B_{d+15}`. The machine
lives on the first `d + 12` coordinates and is read through the marginal (`marg`); the last three
coordinates are the bits `O₁, O₂, O₃` (`outBit`). With `b_i = μ(O_i = 0)` (`bitMass`),
`Z = μ(O₁ = 0, O₂ = 0)` (`bothMass`), the machine readings `ℓ_x`, `ℓ_{P_*}` of the events
`sx`, `sp` and the machine residuals `R`,
`Q = Z² - 2Z + 2 b₁ b₂ - h² (∑_{ρ ∈ R} ρ² + (b₁ - ℓ_x)² + (b₂ - ℓ_{P_*})²)`.

The residuals are summed over the distinct forms of `R` (`R.toFinset`), so that a repeated form
does not change `Q`. `priceQ` is `Q` as a rational polynomial in `t` and the atom masses, of total
degree at most two (`totalDegree_priceQ_le`), and `priceEval_priceQ` gives its value
`priceObj`. Statement 4 of the price (`abs_priceObj_sub_le`): when the only residual containing
`t` is `ℓ_{t'} - t`, the objective is `2 h² (2^d + 1)`-Lipschitz in `t ∈ [0,1]` on probability
vectors.

Outline: GUIDE.md §11.6, "The objective".
-/

@[expose] public section

namespace PosetLaws.Undecidability.FourPortPrice

open BernoulliCube Finset GateMachine MvPolynomial PosetLaws.Laws

variable {d : ℕ}

/-! ### Coordinates -/

/-- The marginal of a law of `B_{d+15}` on the first `d + 12` coordinates. -/
noncomputable def marg (d : ℕ) (μ : Cube (d + 15) → ℝ) : Cube (d + 12) → ℝ :=
  pushMass (Cube.proj (by omega)) μ

/-- The output bit `O_{i+1}`, the coordinate `d + 12 + i` of `B_{d+15}`. -/
def outBit (d : ℕ) (i : Fin 3) : Fin (d + 15) :=
  ⟨d + 12 + i, by omega⟩

/-- `b_{i+1} = μ(O_{i+1} = 0)`. -/
noncomputable def bitMass (d : ℕ) (i : Fin 3) (μ : Cube (d + 15) → ℝ) : ℝ :=
  ∑ z with z (outBit d i) = false, μ z

/-- `Z = μ(O₁ = 0, O₂ = 0)`. -/
noncomputable def bothMass (d : ℕ) (μ : Cube (d + 15) → ℝ) : ℝ :=
  ∑ z with z (outBit d 0) = false ∧ z (outBit d 1) = false, μ z

/-- The value of the price objective at `t` and `μ`. -/
noncomputable def priceObj (d : ℕ) (sx sp : Finset (Cube (d + 12)))
    (R : List (ResForm (d + 12))) (h : ℕ) (t : ℝ) (μ : Cube (d + 15) → ℝ) : ℝ :=
  bothMass d μ ^ 2 - 2 * bothMass d μ + 2 * (bitMass d 0 μ * bitMass d 1 μ) -
    (h : ℝ) ^ 2 * (∑ ρ ∈ R.toFinset, ρ.eval t (marg d μ) ^ 2 +
      (bitMass d 0 μ - reading d sx (marg d μ)) ^ 2 +
      (bitMass d 1 μ - reading d sp (marg d μ)) ^ 2)

/-- The marginal of a law of the closure lies in the closure. -/
theorem marg_mem_closure {μ : Cube (d + 15) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 15)))) :
    marg d μ ∈ closure (finiteImageLaws (Cube (d + 12))) :=
  pushMass_mem_closure (Cube.monotone_proj _) hμ

/-- The marginal has the same total mass. -/
theorem sum_marg (μ : Cube (d + 15) → ℝ) : ∑ y, marg d μ y = ∑ z, μ z := by
  unfold marg pushMass
  exact Finset.sum_fiberwise _ _ _

/-- Regrouping a sum of `f y · marg d μ y` over the fibres of the projection. -/
theorem sum_mul_marg (f : Cube (d + 12) → ℝ) (μ : Cube (d + 15) → ℝ) :
    ∑ y, f y * marg d μ y = ∑ z, f (Cube.proj (show d + 12 ≤ d + 15 by omega) z) * μ z := by
  unfold marg pushMass
  calc ∑ y, f y * ∑ z ∈ univ.filter (fun z => Cube.proj (show d + 12 ≤ d + 15 by omega) z = y),
        μ z
      = ∑ y, ∑ z ∈ univ.filter (fun z => Cube.proj (show d + 12 ≤ d + 15 by omega) z = y),
          f (Cube.proj (show d + 12 ≤ d + 15 by omega) z) * μ z := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [(Finset.mem_filter.1 hz).2]
    _ = ∑ z, f (Cube.proj (show d + 12 ≤ d + 15 by omega) z) * μ z :=
        Finset.sum_fiberwise univ (fun z => Cube.proj (show d + 12 ≤ d + 15 by omega) z)
          (fun z => f (Cube.proj (show d + 12 ≤ d + 15 by omega) z) * μ z)

/-- The marginal of a probability vector is a probability vector. -/
theorem marg_mem_simplex {μ : Cube (d + 15) → ℝ} (hμ : μ ∈ simplex (Cube (d + 15))) :
    marg d μ ∈ simplex (Cube (d + 12)) := by
  obtain ⟨h0, h1⟩ := hμ
  change (∀ v, 0 ≤ marg d μ v) ∧ ∑ v, marg d μ v = 1
  refine ⟨fun y => ?_, ?_⟩
  · unfold marg pushMass
    exact Finset.sum_nonneg fun a _ => h0 a
  · rw [sum_marg]
    exact h1

/-! ### The polynomial -/

/-- The linear polynomial `∑_y c_y μ_y + s t` (the parameter `t` is the variable `none`). -/
noncomputable def linPoly {m : ℕ} (c : Cube m → ℚ) (s : ℚ) : MvPolynomial (Option (Cube m)) ℚ :=
  ∑ y, C (c y) * X (some y) + C s * X none

/-- The value of a linear polynomial. -/
theorem priceEval_linPoly {m : ℕ} (c : Cube m → ℚ) (s : ℚ) (t : ℝ) (μ : Cube m → ℝ) :
    priceEval (linPoly c s) t μ = ∑ y, (c y : ℝ) * μ y + s * t := by
  simp [priceEval, linPoly, map_sum, MvPolynomial.aeval_X]

/-- A linear polynomial has total degree at most one. -/
theorem totalDegree_linPoly_le {m : ℕ} (c : Cube m → ℚ) (s : ℚ) :
    (linPoly c s).totalDegree ≤ 1 := by
  have hterm : ∀ (r : ℚ) (x : Option (Cube m)),
      (C r * X x : MvPolynomial (Option (Cube m)) ℚ).totalDegree ≤ 1 := fun r x =>
    totalDegree_mul_le_of_le (totalDegree_C_le (n := 0) r) (totalDegree_X_le_one x) le_rfl
  exact totalDegree_add_le_of_le (totalDegree_finsetSum_le fun y _ => hterm _ _) (hterm _ _)

/-- A machine residual read on the marginal, as a linear polynomial on `B_{d+15}`. -/
noncomputable def liftRes (ρ : ResForm (d + 12)) : MvPolynomial (Option (Cube (d + 15))) ℚ :=
  linPoly (fun z => ρ.lin (Cube.proj (by omega) z)) ρ.slope

/-- The machine reading of an event, read on the marginal. -/
noncomputable def readPoly (d : ℕ) (S : Finset (Cube (d + 12))) :
    MvPolynomial (Option (Cube (d + 15))) ℚ :=
  linPoly (fun z => if Cube.proj (by omega) z ∈ S then 2 ^ d else 0) 0

/-- `b_{i+1}` as a polynomial. -/
noncomputable def bitPoly (d : ℕ) (i : Fin 3) : MvPolynomial (Option (Cube (d + 15))) ℚ :=
  linPoly (fun z => if z (outBit d i) = false then 1 else 0) 0

/-- `Z` as a polynomial. -/
noncomputable def bothPoly (d : ℕ) : MvPolynomial (Option (Cube (d + 15))) ℚ :=
  linPoly (fun z => if z (outBit d 0) = false ∧ z (outBit d 1) = false then 1 else 0) 0

/-- The price polynomial `Q`. -/
noncomputable def priceQ (d : ℕ) (sx sp : Finset (Cube (d + 12))) (R : List (ResForm (d + 12)))
    (h : ℕ) : MvPolynomial (Option (Cube (d + 15))) ℚ :=
  bothPoly d ^ 2 - 2 * bothPoly d + 2 * (bitPoly d 0 * bitPoly d 1) -
    (h : MvPolynomial (Option (Cube (d + 15))) ℚ) ^ 2 * (∑ ρ ∈ R.toFinset, liftRes ρ ^ 2 +
      (bitPoly d 0 - readPoly d sx) ^ 2 + (bitPoly d 1 - readPoly d sp) ^ 2)

/-- The lifted residual reads the residual on the marginal. -/
theorem priceEval_liftRes (ρ : ResForm (d + 12)) (t : ℝ) (μ : Cube (d + 15) → ℝ) :
    priceEval (liftRes ρ) t μ = ρ.eval t (marg d μ) := by
  rw [liftRes, priceEval_linPoly, ResForm.eval, sum_mul_marg]

/-- The reading polynomial reads the event on the marginal. -/
theorem priceEval_readPoly (S : Finset (Cube (d + 12))) (t : ℝ) (μ : Cube (d + 15) → ℝ) :
    priceEval (readPoly d S) t μ = reading d S (marg d μ) := by
  have key : ∑ y, (if y ∈ S then (2 : ℝ) ^ d else 0) * marg d μ y =
      2 ^ d * ∑ y ∈ S, marg d μ y := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  rw [readPoly, priceEval_linPoly, reading, ← key, sum_mul_marg]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The value of `bitPoly d i` is `b_{i+1}`. -/
theorem priceEval_bitPoly (i : Fin 3) (t : ℝ) (μ : Cube (d + 15) → ℝ) :
    priceEval (bitPoly d i) t μ = bitMass d i μ := by
  rw [bitPoly, priceEval_linPoly, bitMass, Finset.sum_filter]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- The value of `bothPoly d` is `Z`. -/
theorem priceEval_bothPoly (t : ℝ) (μ : Cube (d + 15) → ℝ) :
    priceEval (bothPoly d) t μ = bothMass d μ := by
  rw [bothPoly, priceEval_linPoly, bothMass, Finset.sum_filter]
  simp only [Rat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

/-- `priceEval` respects sums. -/
theorem priceEval_add {m : ℕ} (P Q : MvPolynomial (Option (Cube m)) ℚ) (t : ℝ)
    (μ : Cube m → ℝ) : priceEval (P + Q) t μ = priceEval P t μ + priceEval Q t μ := by
  simp [priceEval]

/-- `priceEval` respects differences. -/
theorem priceEval_sub {m : ℕ} (P Q : MvPolynomial (Option (Cube m)) ℚ) (t : ℝ)
    (μ : Cube m → ℝ) : priceEval (P - Q) t μ = priceEval P t μ - priceEval Q t μ := by
  simp [priceEval]

/-- `priceEval` respects products. -/
theorem priceEval_mul {m : ℕ} (P Q : MvPolynomial (Option (Cube m)) ℚ) (t : ℝ)
    (μ : Cube m → ℝ) : priceEval (P * Q) t μ = priceEval P t μ * priceEval Q t μ := by
  simp [priceEval]

/-- `priceEval` respects powers. -/
theorem priceEval_pow {m : ℕ} (P : MvPolynomial (Option (Cube m)) ℚ) (n : ℕ) (t : ℝ)
    (μ : Cube m → ℝ) : priceEval (P ^ n) t μ = priceEval P t μ ^ n := by
  simp [priceEval]

/-- `priceEval` respects finite sums. -/
theorem priceEval_sum {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Option (Cube m)) ℚ) (t : ℝ) (μ : Cube m → ℝ) :
    priceEval (∑ i ∈ s, f i) t μ = ∑ i ∈ s, priceEval (f i) t μ := by
  simp [priceEval, map_sum]

/-- `priceEval` of a natural number is that number. -/
theorem priceEval_natCast {m : ℕ} (n : ℕ) (t : ℝ) (μ : Cube m → ℝ) :
    priceEval (n : MvPolynomial (Option (Cube m)) ℚ) t μ = n := by
  simp [priceEval]

/-- `priceEval` of the numeral `2` is `2`. -/
theorem priceEval_two {m : ℕ} (t : ℝ) (μ : Cube m → ℝ) :
    priceEval (2 : MvPolynomial (Option (Cube m)) ℚ) t μ = 2 := by
  simp [priceEval]

/-- The value of the price polynomial is the price objective. -/
theorem priceEval_priceQ (sx sp : Finset (Cube (d + 12))) (R : List (ResForm (d + 12))) (h : ℕ)
    (t : ℝ) (μ : Cube (d + 15) → ℝ) :
    priceEval (priceQ d sx sp R h) t μ = priceObj d sx sp R h t μ := by
  simp only [priceQ, priceObj, priceEval_sub, priceEval_add, priceEval_mul,
    priceEval_pow, priceEval_sum, priceEval_natCast, priceEval_two,
    priceEval_bothPoly, priceEval_bitPoly, priceEval_readPoly, priceEval_liftRes]

/-- The price polynomial is quadratic. -/
theorem totalDegree_priceQ_le (sx sp : Finset (Cube (d + 12))) (R : List (ResForm (d + 12)))
    (h : ℕ) : (priceQ d sx sp R h).totalDegree ≤ 2 := by
  -- every building block is a linear polynomial
  have hsq : ∀ P Q : MvPolynomial (Option (Cube (d + 15))) ℚ, P.totalDegree ≤ 1 →
      Q.totalDegree ≤ 1 → ((P - Q) ^ 2).totalDegree ≤ 2 := fun P Q hP hQ =>
    totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le hP hQ) le_rfl
  have hres : (∑ ρ ∈ R.toFinset, liftRes ρ ^ 2 + (bitPoly d 0 - readPoly d sx) ^ 2 +
      (bitPoly d 1 - readPoly d sp) ^ 2).totalDegree ≤ 2 :=
    totalDegree_add_le_of_le (totalDegree_add_le_of_le
      (totalDegree_sum_sq_le _ _ fun ρ _ => totalDegree_linPoly_le _ _)
      (hsq _ _ (totalDegree_linPoly_le _ _) (totalDegree_linPoly_le _ _)))
      (hsq _ _ (totalDegree_linPoly_le _ _) (totalDegree_linPoly_le _ _))
  unfold priceQ
  refine totalDegree_sub_le_of_le (totalDegree_add_le_of_le (totalDegree_sub_le_of_le ?_ ?_) ?_)
    (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le 2 (totalDegree_natCast_le (n := 0) h)
      le_rfl) hres le_rfl)
  · exact totalDegree_pow_le_of_le 2 (totalDegree_linPoly_le _ _) le_rfl
  · exact totalDegree_mul_le_of_le (totalDegree_ofNat_le (n := 0) 2) (totalDegree_linPoly_le _ _)
      (by norm_num)
  · exact totalDegree_mul_le_of_le (totalDegree_ofNat_le (n := 0) 2)
      (totalDegree_mul_le_of_le (totalDegree_linPoly_le _ _) (totalDegree_linPoly_le _ _) le_rfl)
      le_rfl

/-! ### Statement 4: the parameter -/

/-- The residual `ℓ_{t'} - t` of the copy `t'` of the parameter read on the event `st`. -/
noncomputable def tRes (d : ℕ) (st : Finset (Cube (d + 12))) : ResForm (d + 12) where
  lin y := if y ∈ st then 2 ^ d else 0
  slope := -1

/-- **Statement 4.** If `ℓ_{t'} - t` is the only residual containing `t`, the objective is
`2 h² (2^d + 1)`-Lipschitz in `t ∈ [0,1]` on probability vectors. -/
theorem abs_priceObj_sub_le {sx sp st : Finset (Cube (d + 12))} {R : List (ResForm (d + 12))}
    (hR : ∀ ρ ∈ R, ρ.slope ≠ 0 → ρ = tRes d st) (h : ℕ) {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht' : t' ∈ Set.Icc (0 : ℝ) 1) {μ : Cube (d + 15) → ℝ} (hμ : μ ∈ simplex (Cube (d + 15))) :
    |priceObj d sx sp R h t μ - priceObj d sx sp R h t' μ| ≤
      2 * (h : ℝ) ^ 2 * (2 ^ d + 1) * |t - t'| := by
  obtain ⟨hm0, hm1⟩ := marg_mem_simplex hμ
  have key1 : priceObj d sx sp R h t μ - priceObj d sx sp R h t' μ =
      -(h : ℝ) ^ 2 * ∑ ρ ∈ R.toFinset,
        (ρ.eval t (marg d μ) ^ 2 - ρ.eval t' (marg d μ) ^ 2) := by
    unfold priceObj
    rw [Finset.sum_sub_distrib]
    ring
  have hzero : ∀ ρ ∈ R.toFinset, ρ ≠ tRes d st →
      ρ.eval t (marg d μ) ^ 2 - ρ.eval t' (marg d μ) ^ 2 = 0 := by
    intro ρ hρ hne
    have hs : ρ.slope = 0 := by
      by_contra hs
      exact hne (hR ρ (List.mem_toFinset.1 hρ) hs)
    simp [ResForm.eval, hs]
  have hev : ∀ s : ℝ, (tRes d st).eval s (marg d μ) =
      2 ^ d * ∑ y ∈ st, marg d μ y - s := by
    intro s
    have e : ∑ y, (((if y ∈ st then (2 : ℚ) ^ d else 0 : ℚ)) : ℝ) * marg d μ y =
        2 ^ d * ∑ y ∈ st, marg d μ y := by
      have hpt : ∀ y, (((if y ∈ st then (2 : ℚ) ^ d else 0 : ℚ)) : ℝ) * marg d μ y =
          if y ∈ st then 2 ^ d * marg d μ y else 0 := by
        intro y
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun y _ => hpt y, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.mul_sum]
    simp only [ResForm.eval, tRes]
    rw [e]
    push_cast
    ring
  have hs0 : 0 ≤ ∑ y ∈ st, marg d μ y := Finset.sum_nonneg fun y _ => hm0 y
  have hs1 : ∑ y ∈ st, marg d μ y ≤ 1 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ st)
      (fun y _ _ => hm0 y)
    rw [hm1] at this
    exact this
  have hp : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hL0 : 0 ≤ 2 ^ d * ∑ y ∈ st, marg d μ y := mul_nonneg hp hs0
  have hL1 : 2 ^ d * ∑ y ∈ st, marg d μ y ≤ 2 ^ d := mul_le_of_le_one_right hp hs1
  have hS : |∑ ρ ∈ R.toFinset, (ρ.eval t (marg d μ) ^ 2 - ρ.eval t' (marg d μ) ^ 2)| ≤
      2 * (2 ^ d + 1) * |t - t'| := by
    by_cases hm : tRes d st ∈ R.toFinset
    · rw [Finset.sum_eq_single (tRes d st)]
      · rw [hev t, hev t']
        have e : (2 ^ d * ∑ y ∈ st, marg d μ y - t) ^ 2 -
            (2 ^ d * ∑ y ∈ st, marg d μ y - t') ^ 2 =
            (t' - t) * (2 * (2 ^ d * ∑ y ∈ st, marg d μ y) - t - t') := by ring
        have hX : |2 * (2 ^ d * ∑ y ∈ st, marg d μ y) - t - t'| ≤ 2 * (2 ^ d + 1) := by
          rw [abs_le]
          constructor
          · linarith [ht.1, ht.2, ht'.1, ht'.2]
          · linarith [ht.1, ht.2, ht'.1, ht'.2]
        rw [e, abs_mul, abs_sub_comm t' t]
        calc |t - t'| * |2 * (2 ^ d * ∑ y ∈ st, marg d μ y) - t - t'|
            ≤ |t - t'| * (2 * (2 ^ d + 1)) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
          _ = 2 * (2 ^ d + 1) * |t - t'| := by ring
      · intro b hb hne
        exact hzero b hb hne
      · intro h'
        exact absurd hm h'
    · rw [Finset.sum_eq_zero]
      · simp only [abs_zero]
        positivity
      · intro b hb
        exact hzero b hb fun e => hm (e ▸ hb)
  have hh : |-(h : ℝ) ^ 2| = (h : ℝ) ^ 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [key1, abs_mul, hh]
  calc (h : ℝ) ^ 2 * |∑ ρ ∈ R.toFinset, (ρ.eval t (marg d μ) ^ 2 - ρ.eval t' (marg d μ) ^ 2)|
      ≤ (h : ℝ) ^ 2 * (2 * (2 ^ d + 1) * |t - t'|) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * (h : ℝ) ^ 2 * (2 ^ d + 1) * |t - t'| := by ring

end PosetLaws.Undecidability.FourPortPrice
