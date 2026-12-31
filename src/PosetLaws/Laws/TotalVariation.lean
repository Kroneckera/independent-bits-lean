/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Tools.Probability.PushForward
public import Mathlib.Analysis.Real.Sqrt

/-!
# The total variation distance

`tvDist x y = ½ ∑ₐ |x a - y a|` for two vectors `x`, `y` on a finite type.

* It is symmetric (`tvDist_comm`), satisfies the triangle inequality (`tvDist_triangle`), is
  continuous (`continuous_tvDist`) and invariant under a relabeling of the coordinates
  (`tvDist_comp_equiv`); the distance of two vectors that vanish outside of `S` is that of their
  restrictions (`tvDist_restrict`).
* The masses of a set differ by at most `2 tvDist` (`abs_sum_sub_sum_le_two_mul_tvDist`). The
  distance is bounded by the distances of `ℓ^∞` (`tvDist_le_card_mul_dist`) and `ℓ²`
  (`tvDist_le_sqrt_mul`), and a vector approached in total variation lies in the closure
  (`mem_closure_of_forall_tvDist_le`).
* **Coupling**: the laws of two maps `X`, `Y` of independent bits have distance at most `P(X ≠ Y)`
  (`tvDist_bernProb_le`), and a map `g` moves a mass vector by at most the mass of the points with
  `g a ≠ a` (`tvDist_pushMass_le`).
-/

@[expose] public section

open Finset BernoulliCube

namespace PosetLaws.Laws

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- The total variation distance `½ ∑ₐ |x a - y a|` of two vectors on a finite type. -/
noncomputable def tvDist (x y : P → ℝ) : ℝ :=
  (∑ a, |x a - y a|) / 2

/-- The total variation distance is symmetric. -/
theorem tvDist_comm (x y : P → ℝ) : tvDist x y = tvDist y x := by
  unfold tvDist
  rw [sum_congr rfl fun a _ => abs_sub_comm (x a) (y a)]

/-- The triangle inequality for the total variation distance. -/
theorem tvDist_triangle (x y z : P → ℝ) :
    tvDist x z ≤ tvDist x y + tvDist y z := by
  unfold tvDist
  have h : ∑ a, |x a - z a| ≤ ∑ a, (|x a - y a| + |y a - z a|) :=
    sum_le_sum fun a _ => abs_sub_le (x a) (y a) (z a)
  rw [sum_add_distrib] at h
  linarith

/-- The total variation distance is continuous. -/
theorem continuous_tvDist :
    Continuous fun x : (P → ℝ) × (P → ℝ) => tvDist x.1 x.2 :=
  (continuous_finsetSum _ fun a _ => (((continuous_apply a).comp continuous_fst).sub
    ((continuous_apply a).comp continuous_snd)).abs).div_const 2

/-- The total variation distance is invariant under a relabeling of the coordinates. -/
theorem tvDist_comp_equiv (e : P ≃ Q) (x y : Q → ℝ) :
    tvDist (x ∘ e) (y ∘ e) = tvDist x y := by
  unfold tvDist
  congr 1
  exact Equiv.sum_comp e fun b => |x b - y b|

/-- The total variation of two vectors vanishing off `S` is that of their restrictions. -/
theorem tvDist_restrict (S : Finset P) {x y : P → ℝ} (hx : ∀ a ∉ S, x a = 0)
    (hy : ∀ a ∉ S, y a = 0) :
    tvDist (fun a : S => x a) (fun a : S => y a) = tvDist x y := by
  unfold tvDist
  congr 1
  rw [sum_coe_sort S fun a => |x a - y a|]
  exact sum_subset (subset_univ S) fun a _ ha => by simp [hx a ha, hy a ha]

/-! ### Comparison with other distances -/

/-- The masses of a set differ by at most twice the total variation distance. -/
theorem abs_sum_sub_sum_le_two_mul_tvDist (x y : P → ℝ) (s : Finset P) :
    |∑ a ∈ s, x a - ∑ a ∈ s, y a| ≤ 2 * tvDist x y := by
  unfold tvDist
  rw [mul_div_cancel₀ _ two_ne_zero, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => abs_nonneg _)

/-- One coordinate bounds the total variation distance. -/
theorem abs_sub_le_two_mul_tvDist (x y : P → ℝ) (a : P) : |x a - y a| ≤ 2 * tvDist x y := by
  simpa using abs_sum_sub_sum_le_two_mul_tvDist x y {a}

/-- The total variation distance is at most the cardinality times the sup distance, over two. -/
theorem tvDist_le_card_mul_dist (x y : P → ℝ) :
    tvDist x y ≤ (Fintype.card P : ℝ) * dist x y / 2 := by
  unfold tvDist
  have hsum : ∑ a, |x a - y a| ≤ (Fintype.card P : ℝ) * dist x y := by
    calc ∑ a, |x a - y a| ≤ ∑ _a : P, dist x y :=
          sum_le_sum fun a _ => by rw [← Real.dist_eq]; exact dist_le_pi_dist x y a
      _ = (Fintype.card P : ℝ) * dist x y := by simp [sum_const, nsmul_eq_mul]
  linarith

/-- `d_TV(x, y) ≤ (√m / 2) ‖x - y‖` (Cauchy–Schwarz). -/
theorem tvDist_le_sqrt_mul (x y : P → ℝ) :
    tvDist x y ≤ √(Fintype.card P) / 2 * √(∑ a, (x a - y a) ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => (1 : ℝ)) fun a => |x a - y a|
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  unfold tvDist
  linarith

/-- A vector approached in total variation at every accuracy `1/(k+1)` by vectors of `F` lies in
the closure of `F`. -/
theorem mem_closure_of_forall_tvDist_le {F : Set (Q → ℝ)} {v : Q → ℝ}
    (h : ∀ k : ℕ, ∃ x ∈ F, tvDist x v ≤ 1 / (k + 1)) : v ∈ closure F := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨x, hx, hd⟩ := h k
  refine ⟨x, hx, ?_⟩
  rw [dist_comm, dist_pi_lt_iff hε]
  intro a
  rw [Real.dist_eq]
  have := abs_sub_le_two_mul_tvDist x v a
  linarith

/-! ### Coupling -/

/-- **Coupling inequality**: the laws of two readings of the cube are within total variation the
probability that the readings differ. -/
theorem tvDist_bernProb_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : IsBias p) (X Y : (ι → Bool) → P) :
    tvDist (fun a => bernProb p {x | X x = a}) (fun a => bernProb p {x | Y x = a}) ≤
      bernProb p {x | X x ≠ Y x} :=
  div_le_of_le_mul₀ zero_le_two (bernProb_nonneg hp _)
    ((sum_abs_bernProb_sub_le hp X Y).trans_eq (mul_comm _ _))

/-- A map `g` moves a mass vector by at most the mass of the points with `g a ≠ a`. -/
theorem tvDist_pushMass_le [DecidableEq P] {μ : P → ℝ} (hμ : ∀ a, 0 ≤ μ a) (g : P → P) :
    tvDist (pushMass g μ) μ ≤ ∑ a with g a ≠ a, μ a := by
  have h (a : P) : ∑ b, |(if g a = b then (1 : ℝ) else 0) - if a = b then 1 else 0| ≤
      if g a ≠ a then 2 else 0 := by
    by_cases ha : g a = a
    · simp [ha]
    · rw [ite_eq_left ha]
      calc _ ≤ ∑ b, ((if g a = b then (1 : ℝ) else 0) + if a = b then 1 else 0) :=
            sum_le_sum fun b _ => by split_ifs <;> norm_num
        _ = 2 := by rw [sum_add_distrib]; norm_num
  refine div_le_of_le_mul₀ zero_le_two (sum_nonneg fun a _ => hμ a) ?_
  calc ∑ b, |pushMass g μ b - μ b|
      = ∑ b, |∑ a, μ a * ((if g a = b then 1 else 0) - if a = b then 1 else 0)| := by
        simp [pushMass, mul_sub, sum_sub_distrib, sum_filter]
    _ ≤ ∑ b, ∑ a, μ a * |(if g a = b then 1 else 0) - if a = b then 1 else 0| :=
        sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hμ a)])
    _ = ∑ a, μ a * ∑ b, |(if g a = b then 1 else 0) - if a = b then 1 else 0| := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ a, μ a * if g a ≠ a then 2 else 0 :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hμ a)
    _ = (∑ a with g a ≠ a, μ a) * 2 := by
        rw [sum_filter, sum_mul]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp

end PosetLaws.Laws
