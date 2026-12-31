/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Association
public import PosetLaws.Undecidability.Compactness.Statements
public import PosetLaws.Laws.BitCount
public import PosetLaws.Laws.TotalVariation

/-!
# Coordinate means and independent thinning of a coordinate

For a law `μ` on the Boolean cube `B_m` (`Cube m`), the mean of the coordinate `i` is the mass
`μ{y : y_i = 1}` (`coordMean`). On the closure `U(B_m)` of the finite image laws the product of
the coordinate means is at most the top mass `μ ⊤` (association: increasing events are positively
correlated), so for `m ≥ 1` some coordinate has mean at most `(μ ⊤)^(1/m)`.

The thinning of the coordinate `i` with retention `r ∈ [0, 1]` (`thinLaw`) is the law of `Y` with
`Y_i` replaced by `Y_i ∧ Z`, `Z` an independent bit with `P(Z = 1) = r`:
`thinLaw i r μ = r μ + (1 - r) (clearBit i)_* μ`. It is an increasing operation, so it maps
`F(B_m)` into `F(B_m)`, and it is continuous, so it maps `U(B_m)` into `U(B_m)`; it multiplies the
top mass by `r` and moves at most `(1 - r) μ{y_i = 1}` in total variation.

Outline: GUIDE.md §11.7.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open BernoulliCube Finset PosetLaws.Laws

variable {m : ℕ}

/-! ### Clearing a bit -/

/-- The word `y` with the bit `i` cleared. -/
def Cube.clearBit (i : Fin m) (y : Cube m) : Cube m :=
  Function.update y i false

/-- The cleared bit is `false`. -/
theorem Cube.clearBit_apply_self (i : Fin m) (y : Cube m) : Cube.clearBit i y i = false := by
  simp [Cube.clearBit]

/-- Clearing a bit is monotone. -/
theorem Cube.monotone_clearBit (i : Fin m) : Monotone (Cube.clearBit i) := by
  intro x y hxy j
  by_cases h : j = i
  · subst h
    simp [Cube.clearBit_apply_self]
  · simp only [Cube.clearBit, Function.update_of_ne h]
    exact hxy j

/-! ### Coordinate means and association -/

/-- The mean `μ{y : y_i = 1}` of the coordinate `i` under the mass vector `μ`. -/
noncomputable def coordMean (μ : Cube m → ℝ) (i : Fin m) : ℝ :=
  ∑ y with y i = true, μ y

/-- **Association**: on `U(B_m)` the product of the coordinate means is at most the top mass. -/
theorem prod_coordMean_le_top {μ : Cube m → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube m))) : ∏ i, coordMean μ i ≤ μ ⊤ := by
  have h := (isAssociated_of_mem_closure hμ).prod_sum_mul_le
    (closure_finiteImageLaws_subset_simplex hμ) univ (g := fun i y => if y i then (1 : ℝ) else 0)
    (fun i _ y => by dsimp only; split_ifs <;> norm_num)
    fun i _ => Monotone.ite_one_zero fun y z hyz hy => Bool.le_iff_imp.1 (hyz i) hy
  have htop : ∑ y, μ y * ∏ i, (if y i then (1 : ℝ) else 0) = μ ⊤ := by
    rw [Fintype.sum_eq_single ⊤ fun y hy => ?_]
    · simp
    · obtain ⟨i, hi⟩ : ∃ i, y i = false := by
        by_contra! h
        exact hy (funext fun i => by simpa using h i)
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), mul_zero]
  rw [htop] at h
  simpa only [coordMean, sum_filter, mul_boole] using h

/-- For `m ≥ 1`, a law of `U(B_m)` has a coordinate of mean at most `(μ ⊤)^(1/m)`. -/
theorem exists_coordMean_le_rpow (hm : 1 ≤ m) {μ : Cube m → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube m))) :
    ∃ i, coordMean μ i ≤ μ ⊤ ^ ((m : ℝ)⁻¹) := by
  by_contra h
  push Not at h
  have htop : 0 ≤ μ ⊤ := nonneg_of_mem_closure hμ ⊤
  have ha0 : 0 ≤ μ ⊤ ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg htop _
  have hpow : (μ ⊤ ^ ((m : ℝ)⁻¹)) ^ m = μ ⊤ := Real.rpow_inv_natCast_pow htop (by omega)
  have hprod := prod_coordMean_le_top hμ
  have hlt : (μ ⊤ ^ ((m : ℝ)⁻¹)) ^ m < ∏ i, coordMean μ i := by
    rcases ha0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow (by omega)]
      exact Finset.prod_pos fun i _ => lt_of_le_of_lt ha0 (h i)
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩
      have hc : (μ ⊤ ^ ((m : ℝ)⁻¹)) ^ m = ∏ _i : Fin m, μ ⊤ ^ ((m : ℝ)⁻¹) := by
        simp [Finset.prod_const]
      rw [hc]
      exact Finset.prod_lt_prod_of_nonempty₀ (fun i _ => hpos) (fun i _ => h i) hne
  linarith

/-! ### Thinning -/

/-- The independent thinning of the coordinate `i` with retention `r`:
`r μ + (1 - r) (clearBit i)_* μ`, the law of `Y` with `Y_i` replaced by `Y_i ∧ Z`. -/
noncomputable def thinLaw (i : Fin m) (r : ℝ) (μ : Cube m → ℝ) : Cube m → ℝ :=
  fun y => r * μ y + (1 - r) * pushMass (Cube.clearBit i) μ y

/-- The masses of the thinned law. -/
theorem thinLaw_apply (i : Fin m) (r : ℝ) (μ : Cube m → ℝ) (y : Cube m) :
    thinLaw i r μ y = r * μ y + (1 - r) * pushMass (Cube.clearBit i) μ y :=
  rfl

/-- The thinning is continuous in the law. -/
theorem continuous_thinLaw (i : Fin m) (r : ℝ) : Continuous (thinLaw i r) := by
  unfold thinLaw
  refine continuous_pi fun y => ?_
  exact (continuous_const.mul (continuous_apply y)).add
    (continuous_const.mul ((continuous_apply y).comp (continuous_pushMass (Cube.clearBit i))))

/-- The thinning multiplies the top mass by the retention: clearing a bit gives no word with every
bit set. -/
theorem thinLaw_top (i : Fin m) (r : ℝ) (μ : Cube m → ℝ) :
    thinLaw i r μ ⊤ = r * μ ⊤ := by
  have h : ∀ y, Cube.clearBit i y ≠ ⊤ := fun y h => by
    simpa [Cube.clearBit_apply_self] using congrFun h i
  rw [thinLaw_apply, pushMass, filter_false_of_mem fun y _ => h y, sum_empty, mul_zero, add_zero]

/-- Clearing a bit lowers a word. -/
theorem Cube.clearBit_le (i : Fin m) (y : Cube m) : Cube.clearBit i y ≤ y := by
  intro j
  by_cases h : j = i
  · subst h
    simp [Cube.clearBit_apply_self]
  · simp [Cube.clearBit, Function.update_of_ne h]

/-- The thinning of the law of a monotone reading is the law of a monotone reading with one more
input bit. -/
theorem thinLaw_mem_finiteImageLaws (i : Fin m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {μ : Cube m → ℝ} (hμ : μ ∈ finiteImageLaws (Cube m)) :
    thinLaw i r μ ∈ finiteImageLaws (Cube m) := by
  rw [finiteImageLaws_eq_iUnion, Set.mem_iUnion] at hμ
  obtain ⟨n, hn⟩ := hμ
  have h := mixture_pushMass_mem_finiteImageLawsDim_of_le hn (Cube.monotone_clearBit i)
    (Cube.clearBit_le i) ⟨hr0, hr1⟩
  simp only [add_comm ((1 - r) * _)] at h
  exact finiteImageLawsDim_subset _ h

/-- The thinning maps `U(B_m)` into `U(B_m)`. -/
theorem thinLaw_mem_closure (i : Fin m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {μ : Cube m → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube m))) :
    thinLaw i r μ ∈ closure (finiteImageLaws (Cube m)) :=
  map_mem_closure (continuous_thinLaw i r) hμ fun _ h => thinLaw_mem_finiteImageLaws i hr0 hr1 h

/-- The thinning moves at most `(1 - r) μ{y_i = 1}` in total variation. -/
theorem tvDist_thinLaw_le (i : Fin m) {r : ℝ} (hr1 : r ≤ 1) {μ : Cube m → ℝ}
    (hμ : ∀ y, 0 ≤ μ y) : tvDist (thinLaw i r μ) μ ≤ (1 - r) * coordMean μ i := by
  have hdiff : ∀ y, |thinLaw i r μ y - μ y| =
      (1 - r) * |pushMass (Cube.clearBit i) μ y - μ y| := fun y => by
    rw [thinLaw_apply, ← abs_of_nonneg (sub_nonneg.2 hr1), ← abs_mul, abs_of_nonneg
      (sub_nonneg.2 hr1)]
    congr 1
    ring
  have hset : ∀ y : Cube m, Cube.clearBit i y ≠ y ↔ y i = true := fun y => by
    rw [Cube.clearBit, ne_eq, Function.update_eq_self_iff, eq_comm, Bool.not_eq_false]
  have h := tvDist_pushMass_le hμ (Cube.clearBit i)
  simp only [hset] at h
  rw [tvDist, sum_congr rfl fun y _ => hdiff y, ← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 hr1)

end PosetLaws.Undecidability
