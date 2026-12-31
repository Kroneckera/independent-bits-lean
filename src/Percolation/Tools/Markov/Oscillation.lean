/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Contraction of the oscillation and the Poisson equation of a finite Markov kernel

Mathlib-only tool. Outline: `GUIDE.md` §1.4.

Let `T : Matrix X X ℝ` be a stochastic matrix on a finite type `X` (`T ∈ rowStochastic ℝ X`): its
entries are nonnegative and its rows have sum one. Then `(T ^ n *ᵥ f) x` is the mean of `f` after
`n` steps from `x`. Suppose that one state `z₀` is reached in one step with probability at least
`ε` from every state.

* One step contracts the oscillation by the factor `1 - ε` (`osc_le`), and `n` steps by the factor
  `(1 - ε) ^ n` (`abs_pow_mulVec_sub_le`). If `ε > 0`, the means `(T ^ n *ᵥ f) x` converge to a
  constant that does not depend on `x` (`exists_tendsto_pow_mulVec`).
* The potential `neumannPotential T z₀ f x = ∑' n, ((T ^ n *ᵥ f) x - (T ^ n *ᵥ f) z₀)` converges
  (`summable_neumannPotential`), vanishes at `z₀`, and solves the Poisson equation
  `h - T *ᵥ h = f - L` with `L` the limit of the means (`neumannPotential_sub_mulVec_of_tendsto`).
* If `π` has total mass one and is invariant, `π ᵥ* T = π`, then `L = π ⬝ᵥ f`
  (`neumannPotential_sub_mulVec`).
* If `T` maps monotone functions to monotone functions and `f` is monotone, then the potential is
  monotone (`neumannPotential_mono`), and it is nonnegative above `z₀` (`neumannPotential_nonneg`).
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace Percolation.Markov

variable {X : Type*} [Fintype X] {T : Matrix X X ℝ} {f g π : X → ℝ} {z₀ : X} {ε : ℝ}

/-! ### One step and several steps of a kernel -/

/-- A matrix that fixes the constant `1` commutes with the subtraction of a constant. -/
theorem mulVec_sub_const (h1 : T *ᵥ 1 = 1) (f : X → ℝ) (c : ℝ) (x : X) :
    (T *ᵥ fun y => f y - c) x = (T *ᵥ f) x - c := by
  have hf : (fun y => f y - c) = f - c • 1 := funext fun y => by simp
  simp [hf, mulVec_sub, mulVec_smul, h1]

variable [DecidableEq X]

/-- If one step maps monotone functions to monotone functions, then so do `n` steps. -/
theorem monotone_pow_mulVec [Preorder X]
    (hmono : ∀ ⦃g : X → ℝ⦄, Monotone g → Monotone (T *ᵥ g)) (hf : Monotone f) (n : ℕ) :
    Monotone (T ^ n *ᵥ f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', ← mulVec_mulVec]; exact hmono ih

/-- Weights that are invariant under one step are invariant under `n` steps. -/
theorem vecMul_pow_eq (hπ : π ᵥ* T = π) (n : ℕ) : π ᵥ* T ^ n = π := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]

/-! ### Contraction of the oscillation -/

/-- If `g ≤ M`, then the mean of `g` after one step stays below `M` by at least `ε` times the
distance from `g z₀` to `M`. -/
theorem mulVec_le_sub (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀) {M : ℝ}
    (hM : ∀ y, g y ≤ M) (x : X) : (T *ᵥ g) x ≤ M - ε * (M - g z₀) := by
  rw [le_sub_comm]
  calc ε * (M - g z₀) ≤ T x z₀ * (M - g z₀) :=
        mul_le_mul_of_nonneg_right (hz x) (sub_nonneg.2 (hM z₀))
    _ ≤ ∑ y, T x y * (M - g y) :=
        single_le_sum (f := fun y => T x y * (M - g y))
          (fun y _ => mul_nonneg (hT.1 x y) (sub_nonneg.2 (hM y))) (mem_univ z₀)
    _ = M - (T *ᵥ g) x := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_row_of_mem_rowStochastic hT, one_mul,
          mulVec, dotProduct]

/-- **Contraction of the oscillation.** If a stochastic matrix reaches `z₀` with probability at
least `ε` from every state, then one step contracts the oscillation by the factor `1 - ε`. -/
theorem osc_le (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀) {c : ℝ}
    (hg : ∀ x y, g x - g y ≤ c) (x y : X) : (T *ᵥ g) x - (T *ᵥ g) y ≤ (1 - ε) * c := by
  have : Nonempty X := ⟨z₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max g
  obtain ⟨b, hb⟩ := Finite.exists_min g
  have hx := mulVec_le_sub hT hz ha x
  have hy := mulVec_le_sub (g := -g) hT hz (fun w => neg_le_neg (hb w)) y
  rw [mulVec_neg] at hy
  calc (T *ᵥ g) x - (T *ᵥ g) y
      ≤ (g a - ε * (g a - g z₀)) + (-g b - ε * (-g b - -g z₀)) := by
        rw [sub_eq_add_neg]; exact add_le_add hx hy
    _ = (1 - ε) * (g a - g b) := by ring
    _ ≤ (1 - ε) * c := mul_le_mul_of_nonneg_left (hg a b)
        (sub_nonneg.2 ((hz z₀).trans (le_one_of_mem_rowStochastic hT)))

/-- After `n` steps the oscillation is contracted by the factor `(1 - ε) ^ n`. -/
theorem abs_pow_mulVec_sub_le (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀) {C : ℝ}
    (hf : ∀ x y, f x - f y ≤ C) (n : ℕ) (x y : X) :
    |(T ^ n *ᵥ f) x - (T ^ n *ᵥ f) y| ≤ (1 - ε) ^ n * C := by
  have key : ∀ x y, (T ^ n *ᵥ f) x - (T ^ n *ᵥ f) y ≤ (1 - ε) ^ n * C := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      intro x y
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact osc_le hT hz ih x y
  exact abs_sub_le_iff.2 ⟨key x y, key y x⟩

/-- **Convergence to a constant.** If `z₀` is reached with probability at least `ε > 0` from every
state, then the means of `f` after `n` steps converge, to the same limit from all states. -/
theorem exists_tendsto_pow_mulVec (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀)
    (hε : 0 < ε) (f : X → ℝ) : ∃ L, ∀ x, Tendsto (fun n => (T ^ n *ᵥ f) x) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun q : X × X => f q.1 - f q.2
  have hosc := abs_pow_mulVec_sub_le hT hz fun x y => hC (x, y)
  have hr0 : 0 ≤ 1 - ε := sub_nonneg.2 ((hz z₀).trans (le_one_of_mem_rowStochastic hT))
  have hr1 : 1 - ε < 1 := sub_lt_self 1 hε
  -- one more step moves the mean at `z₀` by at most the oscillation
  have hstep : ∀ n, dist ((T ^ n *ᵥ f) z₀) ((T ^ (n + 1) *ᵥ f) z₀) ≤ C * (1 - ε) ^ n := fun n => by
    rw [dist_comm, Real.dist_eq, pow_succ', ← mulVec_mulVec, ← mulVec_sub_const hT.2, mul_comm C]
    calc |(T *ᵥ fun y => (T ^ n *ᵥ f) y - (T ^ n *ᵥ f) z₀) z₀|
        ≤ ∑ y, |T z₀ y * ((T ^ n *ᵥ f) y - (T ^ n *ᵥ f) z₀)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, T z₀ y * ((1 - ε) ^ n * C) := sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hT.1 z₀ y)]
          exact mul_le_mul_of_nonneg_left (hosc n y z₀) (hT.1 z₀ y)
      _ = (1 - ε) ^ n * C := by rw [← sum_mul, sum_row_of_mem_rowStochastic hT, one_mul]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ C hr1 hstep)
  refine ⟨L, fun x => ?_⟩
  have hdiff : Tendsto (fun n => (T ^ n *ᵥ f) x - (T ^ n *ᵥ f) z₀) atTop (𝓝 0) :=
    squeeze_zero_norm (hosc · x z₀) <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
  simpa using hdiff.add hL

/-- The limit of the means is the mean of `f` under invariant weights, up to their total mass. -/
theorem sum_mul_eq_dotProduct_of_tendsto (hπ : π ᵥ* T = π) {L : ℝ}
    (hL : ∀ x, Tendsto (fun n => (T ^ n *ᵥ f) x) atTop (𝓝 L)) : (∑ x, π x) * L = π ⬝ᵥ f := by
  have h : Tendsto (fun n => π ⬝ᵥ (T ^ n *ᵥ f)) atTop (𝓝 (∑ x, π x * L)) :=
    tendsto_finsetSum _ fun x _ => (hL x).const_mul (π x)
  simp only [dotProduct_mulVec, vecMul_pow_eq hπ] at h
  rw [sum_mul]
  exact tendsto_nhds_unique h tendsto_const_nhds

/-! ### The Neumann potential -/

/-- The Neumann potential of `f` with base state `z₀`: the sum over all times `n` of the mean of
`f` after `n` steps from `x`, minus the same mean from `z₀`. -/
noncomputable def neumannPotential (T : Matrix X X ℝ) (z₀ : X) (f : X → ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, ((T ^ n *ᵥ f) x - (T ^ n *ᵥ f) z₀)

/-- The series of the Neumann potential converges. -/
theorem summable_neumannPotential (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀)
    (hε : 0 < ε) (f : X → ℝ) (x : X) :
    Summable fun n : ℕ => (T ^ n *ᵥ f) x - (T ^ n *ᵥ f) z₀ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun q : X × X => f q.1 - f q.2
  exact .of_norm_bounded ((summable_geometric_of_lt_one
    (sub_nonneg.2 ((hz z₀).trans (le_one_of_mem_rowStochastic hT))) (sub_lt_self 1 hε)).mul_right C)
    (abs_pow_mulVec_sub_le hT hz (fun x y => hC (x, y)) · x z₀)

/-- The Neumann potential vanishes at its base state. -/
@[simp]
theorem neumannPotential_self (T : Matrix X X ℝ) (z₀ : X) (f : X → ℝ) :
    neumannPotential T z₀ f z₀ = 0 := by
  simp [neumannPotential]

/-- **Poisson equation**, with the constant given as the limit of the means. -/
theorem neumannPotential_sub_mulVec_of_tendsto (hT : T ∈ rowStochastic ℝ X)
    (hz : ∀ x, ε ≤ T x z₀) (hε : 0 < ε) {L : ℝ} {x : X}
    (hL : Tendsto (fun n => (T ^ n *ᵥ f) x) atTop (𝓝 L)) :
    neumannPotential T z₀ f x - (T *ᵥ neumannPotential T z₀ f) x = f x - L := by
  -- the partial sums of the series
  let S : ℕ → X → ℝ := fun N => ∑ n ∈ range N, fun y => (T ^ n *ᵥ f) y - (T ^ n *ᵥ f) z₀
  have hS : ∀ y, Tendsto (S · y) atTop (𝓝 (neumannPotential T z₀ f y)) := fun y => by
    simpa only [S, Finset.sum_apply, neumannPotential] using
      (summable_neumannPotential hT hz hε f y).hasSum.tendsto_sum_nat
  have hTS : Tendsto (fun N => (T *ᵥ S N) x) atTop (𝓝 ((T *ᵥ neumannPotential T z₀ f) x)) :=
    tendsto_finsetSum _ fun y _ => (hS y).const_mul (T x y)
  -- the partial sums solve the equation with the error `(T ^ N *ᵥ f) x`
  have htel : ∀ N, S N x - (T *ᵥ S N) x = f x - (T ^ N *ᵥ f) x := fun N => by
    simp only [S, mulVec_sum, Finset.sum_apply, ← sum_sub_distrib]
    refine (sum_congr rfl fun n _ => ?_).trans
      ((sum_range_sub' (fun n => (T ^ n *ᵥ f) x) N).trans (by rw [pow_zero, one_mulVec]))
    rw [mulVec_sub_const hT.2, sub_sub_sub_cancel_right, pow_succ', mulVec_mulVec]
  refine tendsto_nhds_unique ((hS x).sub hTS) ?_
  simp only [htel]
  exact hL.const_sub (f x)

/-- **Poisson equation.** If the weights `π` have total mass one and are invariant under `T`, then
the Neumann potential `h` of `f` solves `h - T *ᵥ h = f - π ⬝ᵥ f`. -/
theorem neumannPotential_sub_mulVec (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀)
    (hε : 0 < ε) (hπ1 : ∑ x, π x = 1) (hπ : π ᵥ* T = π) (f : X → ℝ) (x : X) :
    neumannPotential T z₀ f x - (T *ᵥ neumannPotential T z₀ f) x = f x - π ⬝ᵥ f := by
  obtain ⟨L, hL⟩ := exists_tendsto_pow_mulVec hT hz hε f
  rw [neumannPotential_sub_mulVec_of_tendsto hT hz hε (hL x),
    ← sum_mul_eq_dotProduct_of_tendsto hπ hL, hπ1, one_mul]

/-- If `T` preserves monotone functions, then the Neumann potential of a monotone function is
monotone. -/
theorem neumannPotential_mono [Preorder X] (hT : T ∈ rowStochastic ℝ X) (hz : ∀ x, ε ≤ T x z₀)
    (hε : 0 < ε) (hmono : ∀ ⦃g : X → ℝ⦄, Monotone g → Monotone (T *ᵥ g)) (hf : Monotone f) :
    Monotone (neumannPotential T z₀ f) := fun x y hxy =>
  (summable_neumannPotential hT hz hε f x).tsum_le_tsum
    (fun n => sub_le_sub_right (monotone_pow_mulVec hmono hf n hxy) _)
    (summable_neumannPotential hT hz hε f y)

/-- If `T` preserves monotone functions, then the Neumann potential of a monotone function is
nonnegative at every state above the base state. -/
theorem neumannPotential_nonneg [Preorder X]
    (hmono : ∀ ⦃g : X → ℝ⦄, Monotone g → Monotone (T *ᵥ g)) (hf : Monotone f) {x : X}
    (hx : z₀ ≤ x) : 0 ≤ neumannPotential T z₀ f x :=
  tsum_nonneg fun n => sub_nonneg.2 (monotone_pow_mulVec hmono hf n hx)

end Percolation.Markov
