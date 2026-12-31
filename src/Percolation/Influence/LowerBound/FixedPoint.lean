/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.FixedBox

/-!
# A symmetric fixed point of the ten-copy law

A preconditioned Newton map contracts a closed ball of radius `10⁻⁹`.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset Metric

namespace Percolation.Influence.LowerBound

/-- The two-dimensional recursion map `F(a, -b) = (F_a(a, b), -F_b(a, b))`. -/
noncomputable def F2 (x : ℝ × ℝ) : ℝ × ℝ :=
  (tenCopyProb x.1 (-x.2) 4, -tenCopyProb x.1 (-x.2) 0)

/-- The center `x₀ = (a₀, -b₀)` in `ℝ × ℝ`. -/
noncomputable def center2 : ℝ × ℝ := (a0, -b0)

/-- The modified Newton contraction map `G(x) = x + (I - J_K)⁻¹ (F(x) - x)`. -/
noncomputable def newtonMap (x : ℝ × ℝ) : ℝ × ℝ :=
  let d0 := (F2 x).1 - x.1
  let d1 := (F2 x).2 - x.2
  (x.1 + MR 0 0 * d0 + MR 0 1 * d1, x.2 + MR 1 0 * d0 + MR 1 1 * d1)

/-- Membership in `closedBall center2 boxRadius` is equivalent to `FixedBox x.1 (-x.2)`. -/
theorem mem_closedBall_iff_fixedBox (x : ℝ × ℝ) :
    x ∈ closedBall center2 boxRadius ↔ FixedBox x.1 (-x.2) := by
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, max_le_iff, center2, FixedBox]
  have h : |-x.2 - b0| = |x.2 - -b0| := by
    rw [← abs_neg]; congr 1; ring
  rw [h]

/-- Linearity of `rowJac` in its row, for a sum of four rows. -/
private theorem f2_rowJac_sum (f : Fin 4 → Fin 4 → ℝ) (k : Fin 2) :
    rowJac (fun v => ∑ u : Fin 4, f u v) k = ∑ u : Fin 4, rowJac (fun v => f u v) k := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp only [rowJac, Fin.sum_univ_four]
    ring
  · simp only [rowJac, Fin.sum_univ_four]
    ring

/-- Five weights `(-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx)` applied to `C`. -/
private theorem f2_weight_sum (dx dy : ℝ) (C : Fin 5 → ℝ) :
    ∑ w : Fin 5, (![-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx] : Fin 5 → ℝ) w * C w =
      dx * rowJac (fun v : Fin 4 => C v.succ - C 0) 0 +
        dy * rowJac (fun v : Fin 4 => C v.succ - C 0) 1 := by
  have e0 : (Fin.succ (0 : Fin 4)) = (1 : Fin 5) := rfl
  have e1 : (Fin.succ (1 : Fin 4)) = (2 : Fin 5) := rfl
  have e2 : (Fin.succ (2 : Fin 4)) = (3 : Fin 5) := rfl
  have e3 : (Fin.succ (3 : Fin 4)) = (4 : Fin 5) := rfl
  simp only [Fin.sum_univ_five, rowJac, e0, e1, e2, e3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.tail_cons]
  ring

/-- Weighted sum over the ten copies of conditional probabilities of output row `u.succ`. -/
private theorem f2_sum_row (a b dx dy : ℝ) (u : Fin 4) :
    ∑ j : Fin 10, ∑ w : Fin 5,
        (![-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx] : Fin 5 → ℝ) w *
          tenCopyCondProb a b j u.succ w =
      dx * ∑ j : Fin 10, rowJac (fun v => tenCopyMat a b j u v) 0 +
        dy * ∑ j : Fin 10, rowJac (fun v => tenCopyMat a b j u v) 1 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun j _ => f2_weight_sum dx dy (tenCopyCondProb a b j u.succ)

/-- A sum over `Fin 10` invariant under `rot10` on non-central copies collapses to four roles. -/
private theorem f2_sum_fin10 (g : Fin 10 → ℝ) (hg : ∀ j : Fin 10, j ≠ 0 → g (rot10 j) = g j) :
    ∑ j : Fin 10, g j = g 0 + 3 * g 1 + 3 * g 4 + 3 * g 7 := by
  have h2 : g 2 = g 1 := by
    have h := hg 1 (by decide)
    rwa [show rot10 1 = 2 from rfl] at h
  have h3 : g 3 = g 1 := by
    have h := hg 2 (by decide)
    rwa [show rot10 2 = 3 from rfl, h2] at h
  have h5 : g 5 = g 4 := by
    have h := hg 4 (by decide)
    rwa [show rot10 4 = 5 from rfl] at h
  have h6 : g 6 = g 4 := by
    have h := hg 5 (by decide)
    rwa [show rot10 5 = 6 from rfl, h5] at h
  have h8 : g 8 = g 7 := by
    have h := hg 7 (by decide)
    rwa [show rot10 7 = 8 from rfl] at h
  have h9 : g 9 = g 7 := by
    have h := hg 8 (by decide)
    rwa [show rot10 8 = 9 from rfl, h8] at h
  have hexp : ∑ j : Fin 10, g j =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hexp, h2, h3, h5, h6, h8, h9]
  ring

/-- The first Jacobian row: summing row-`3` transfer matrices over `Fin 10` gives `jacMat a b 0`. -/
private theorem f2_sum_jac_zero (a b : ℝ) (k : Fin 2) :
    ∑ j : Fin 10, rowJac (fun v => tenCopyMat a b j 3 v) k = jacMat a b 0 k := by
  have hg : ∀ j : Fin 10, j ≠ 0 →
      rowJac (fun v => tenCopyMat a b (rot10 j) 3 v) k =
        rowJac (fun v => tenCopyMat a b j 3 v) k := by
    intro j hj
    have hfun : (fun v => tenCopyMat a b (rot10 j) 3 v) = fun v => tenCopyMat a b j 3 v :=
      funext fun v => by
        have h := tenCopyMat_rot_ne_zero a b hj 3 v
        rwa [show rot4 3 = 3 from rfl] at h
    rw [hfun]
  rw [f2_sum_fin10 (fun j => rowJac (fun v => tenCopyMat a b j 3 v) k) hg]
  simp only [jacMat, Fin.sum_univ_four, roleMult, roleIndex]
  push_cast
  ring

/-- The second Jacobian row: summing column sums of transfer matrices gives `jacMat a b 1`. -/
private theorem f2_sum_jac_one (a b : ℝ) (k : Fin 2) :
    ∑ j : Fin 10, rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b j u v) k = jacMat a b 1 k := by
  have hg : ∀ j : Fin 10, j ≠ 0 →
      rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b (rot10 j) u v) k =
        rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b j u v) k := by
    intro j hj
    have hfun : (fun v => ∑ u : Fin 4, tenCopyMat a b (rot10 j) u v) =
        fun v => ∑ u : Fin 4, tenCopyMat a b j u v :=
      funext fun v =>
        (Equiv.sum_comp rot4 (fun u => tenCopyMat a b (rot10 j) u v)).symm.trans
          (sum_congr rfl fun u _ => tenCopyMat_rot_ne_zero a b hj u v)
    rw [hfun]
  rw [f2_sum_fin10 (fun j => rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b j u v) k) hg]
  simp only [jacMat, Fin.sum_univ_four, roleMult, roleIndex]
  push_cast
  ring

/-- Exchanging the sums over the output row and the copies in the column-sum Jacobian. -/
private theorem f2_sum_sum_row (a b : ℝ) (k : Fin 2) :
    ∑ u : Fin 4, ∑ j : Fin 10, rowJac (fun v => tenCopyMat a b j u v) k =
      ∑ j : Fin 10, rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b j u v) k := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => (f2_rowJac_sum (fun u v => tenCopyMat a b j u v) k).symm

/-- Derivative of `tenCopyProb` along a line given the derivatives `W` of the weights. -/
private theorem f2_hasDerivAt_tenCopyProb (a b : ℝ → ℝ) (t : ℝ) (W : Fin 5 → ℝ)
    (hW : ∀ w : Fin 5, HasDerivAt (fun s => symThreeWeight (a s) (b s) w) (W w) t) (u : Fin 5) :
    HasDerivAt (fun s => tenCopyProb (a s) (b s) u)
      (∑ j : Fin 10, ∑ w : Fin 5, W w * tenCopyCondProb (a t) (b t) j u w) t := by
  have hterm : ∀ σ : Fin 10 → Fin 5, HasDerivAt
      (fun s => (∏ j, symThreeWeight (a s) (b s) (σ j)) * (if tenCopyOut σ = u then 1 else 0))
      ((∑ j : Fin 10, (∏ k ∈ univ.erase j, symThreeWeight (a t) (b t) (σ k)) * W (σ j)) *
        (if tenCopyOut σ = u then 1 else 0)) t := by
    intro σ
    have hp := HasDerivAt.fun_finsetProd (u := univ)
      (f := fun j s => symThreeWeight (a s) (b s) (σ j)) (f' := fun j => W (σ j)) (x := t)
      fun j _ => hW (σ j)
    simp only [smul_eq_mul] at hp
    exact hp.mul_const _
  have hsum := HasDerivAt.fun_sum (u := univ) (fun σ _ => hterm σ)
  unfold tenCopyProb
  convert hsum using 1
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_fiberwise univ (fun σ : Fin 10 → Fin 5 => σ j)]
  refine sum_congr rfl fun w _ => ?_
  rw [tenCopyCondProb, mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hσj : σ j = w := (mem_filter.1 hσ).2
  rw [hσj]
  ring

/-- Core directional derivative of `F2` along an affine line. -/
private theorem f2_line_core (x1 x2 dx dy t : ℝ) :
    HasDerivAt (fun s => tenCopyProb (x1 + s * dx) (-(x2 + s * dy)) 4)
      (jacMat (x1 + t * dx) (-(x2 + t * dy)) 0 0 * dx +
        jacMat (x1 + t * dx) (-(x2 + t * dy)) 0 1 * dy) t ∧
    HasDerivAt (fun s => -tenCopyProb (x1 + s * dx) (-(x2 + s * dy)) 0)
      (jacMat (x1 + t * dx) (-(x2 + t * dy)) 1 0 * dx +
        jacMat (x1 + t * dx) (-(x2 + t * dy)) 1 1 * dy) t := by
  have hA : HasDerivAt (fun s : ℝ => x1 + s * dx) dx t :=
    (((hasDerivAt_id' t).mul_const dx).const_add x1).congr_deriv (by ring)
  have hB : HasDerivAt (fun s : ℝ => -(x2 + s * dy)) (-dy) t :=
    ((((hasDerivAt_id' t).mul_const dy).const_add x2).neg).congr_deriv (by ring)
  have hC : HasDerivAt (fun s : ℝ => (1 - (x1 + s * dx) - -(x2 + s * dy)) / 3)
      ((0 - dx - -dy) / 3) t :=
    ((((hasDerivAt_const t (1 : ℝ)).sub hA).sub hB).div_const 3)
  have hW : ∀ w : Fin 5, HasDerivAt
      (fun s : ℝ => symThreeWeight (x1 + s * dx) (-(x2 + s * dy)) w)
      ((![-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx] : Fin 5 → ℝ) w) t := by
    intro w
    obtain rfl | rfl | rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    · exact hB
    · exact hC.congr_deriv (by change (0 - dx - -dy) / 3 = (dy - dx) / 3; ring)
    · exact hC.congr_deriv (by change (0 - dx - -dy) / 3 = (dy - dx) / 3; ring)
    · exact hC.congr_deriv (by change (0 - dx - -dy) / 3 = (dy - dx) / 3; ring)
    · exact hA
  have h1 := f2_hasDerivAt_tenCopyProb (fun s => x1 + s * dx) (fun s => -(x2 + s * dy)) t
    (![-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx] : Fin 5 → ℝ) hW 4
  have h2 := HasDerivAt.fun_sum (u := (univ : Finset (Fin 4))) fun u _ =>
    f2_hasDerivAt_tenCopyProb (fun s => x1 + s * dx) (fun s => -(x2 + s * dy)) t
      (![-dy, (dy - dx) / 3, (dy - dx) / 3, (dy - dx) / 3, dx] : Fin 5 → ℝ) hW u.succ
  refine ⟨h1.congr_deriv ?_, ?_⟩
  · refine (f2_sum_row (x1 + t * dx) (-(x2 + t * dy)) dx dy 3).trans ?_
    rw [f2_sum_jac_zero, f2_sum_jac_zero]
    ring
  · have hfun : (fun s => -tenCopyProb (x1 + s * dx) (-(x2 + s * dy)) 0) =
        fun s => (∑ u : Fin 4, tenCopyProb (x1 + s * dx) (-(x2 + s * dy)) u.succ) - 1 := by
      funext s
      have h := sum_tenCopyProb (x1 + s * dx) (-(x2 + s * dy))
      rw [Fin.sum_univ_succ] at h
      linarith
    rw [hfun]
    refine (h2.sub_const 1).congr_deriv ?_
    refine Eq.trans (sum_congr rfl fun u _ =>
      f2_sum_row (x1 + t * dx) (-(x2 + t * dy)) dx dy u) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, f2_sum_sum_row, f2_sum_sum_row, f2_sum_jac_one,
      f2_sum_jac_one]
    ring

/-- Directional derivative of `F2` along any affine segment in `ℝ × ℝ`. -/
theorem hasDerivAt_F2_line (x y : ℝ × ℝ) (t : ℝ) :
    let z : ℝ × ℝ := (x.1 + t * (y.1 - x.1), x.2 + t * (y.2 - x.2))
    HasDerivAt (fun s => (F2 (x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2))).1)
      (jacMat z.1 (-z.2) 0 0 * (y.1 - x.1) + jacMat z.1 (-z.2) 0 1 * (y.2 - x.2)) t ∧
    HasDerivAt (fun s => (F2 (x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2))).2)
      (jacMat z.1 (-z.2) 1 0 * (y.1 - x.1) + jacMat z.1 (-z.2) 1 1 * (y.2 - x.2)) t :=
  f2_line_core x.1 x.2 (y.1 - x.1) (y.2 - x.2) t

/-- Derivative of `A + m₀ * (F₁ - A₁) + m₁ * (F₂ - A₂)` along a real curve, parameterized over
abstract functions `F₁, F₂` so typeclass comparison never unfolds concrete sums. -/
private theorem hasDerivAt_newton_comb {A A₁ A₂ F₁ F₂ : ℝ → ℝ}
    {a' a₁' a₂' f₁' f₂' m₀ m₁ s d : ℝ}
    (hA : HasDerivAt A a' s) (hA₁ : HasDerivAt A₁ a₁' s) (hA₂ : HasDerivAt A₂ a₂' s)
    (hF₁ : HasDerivAt F₁ f₁' s) (hF₂ : HasDerivAt F₂ f₂' s)
    (hd : a' + m₀ * (f₁' - a₁') + m₁ * (f₂' - a₂') = d) :
    HasDerivAt (fun t => A t + m₀ * (F₁ t - A₁ t) + m₁ * (F₂ t - A₂ t)) d s := by
  have h := (hA.add ((hF₁.sub hA₁).const_mul m₀)).add ((hF₂.sub hA₂).const_mul m₁)
  rw [hd] at h
  exact h

/-- On `closedBall center2 boxRadius`, `newtonMap` is `1 / 100`-Lipschitz. -/
theorem dist_newtonMap_le {x y : ℝ × ℝ}
    (hx : x ∈ closedBall center2 boxRadius) (hy : y ∈ closedBall center2 boxRadius) :
    dist (newtonMap y) (newtonMap x) ≤ (1 / 100 : ℝ) * dist y x := by
  have hcoord : ∀ i : Fin 2,
      |(if i = 0 then (newtonMap y).1 else (newtonMap y).2) -
        (if i = 0 then (newtonMap x).1 else (newtonMap x).2)| ≤
        (1 / 100 : ℝ) * dist y x := by
    intro i
    let γ : ℝ → ℝ × ℝ := fun s => (x.1 + s * (y.1 - x.1), x.2 + s * (y.2 - x.2))
    let g : ℝ → ℝ := fun s => if i = 0 then (newtonMap (γ s)).1 else (newtonMap (γ s)).2
    have hg0 : g 0 = if i = 0 then (newtonMap x).1 else (newtonMap x).2 := by
      simp [g, γ]
    have hg1 : g 1 = if i = 0 then (newtonMap y).1 else (newtonMap y).2 := by
      simp [g, γ]
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∃ d : ℝ, HasDerivAt g d s ∧ |d| ≤ (1 / 100 : ℝ) * dist y x := by
      intro s hs
      have hbox : FixedBox (γ s).1 (-(γ s).2) := by
        rw [← mem_closedBall_iff_fixedBox]
        rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hx hy ⊢
        simp only [γ, Real.dist_eq, center2] at hx hy ⊢
        constructor
        · have : x.1 + s * (y.1 - x.1) - a0 = (1 - s) * (x.1 - a0) + s * (y.1 - a0) := by ring
          rw [this]
          calc |(1 - s) * (x.1 - a0) + s * (y.1 - a0)|
              ≤ |(1 - s) * (x.1 - a0)| + |s * (y.1 - a0)| := abs_add_le _ _
            _ = (1 - s) * |x.1 - a0| + s * |y.1 - a0| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
            _ ≤ (1 - s) * boxRadius + s * boxRadius := by nlinarith [hx.1, hy.1, hs.1, hs.2]
            _ = boxRadius := by ring
        · have : x.2 + s * (y.2 - x.2) - -b0 = (1 - s) * (x.2 - -b0) + s * (y.2 - -b0) := by ring
          rw [this]
          calc |(1 - s) * (x.2 - -b0) + s * (y.2 - -b0)|
              ≤ |(1 - s) * (x.2 - -b0)| + |s * (y.2 - -b0)| := abs_add_le _ _
            _ = (1 - s) * |x.2 - -b0| + s * |y.2 - -b0| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
            _ ≤ (1 - s) * boxRadius + s * boxRadius := by nlinarith [hx.2, hy.2, hs.1, hs.2]
            _ = boxRadius := by ring
      obtain ⟨hF1, hF2⟩ := hasDerivAt_F2_line x y s
      have hx1 : HasDerivAt (fun t => (γ t).1) (y.1 - x.1) s := by
        simpa only [γ, one_mul] using ((hasDerivAt_id' s).mul_const (y.1 - x.1)).const_add x.1
      have hx2 : HasDerivAt (fun t => (γ t).2) (y.2 - x.2) s := by
        simpa only [γ, one_mul] using ((hasDerivAt_id' s).mul_const (y.2 - x.2)).const_add x.2
      let e00 := jacMat (γ s).1 (-(γ s).2) 0 0 - JR 0 0
      let e01 := jacMat (γ s).1 (-(γ s).2) 0 1 - JR 0 1
      let e10 := jacMat (γ s).1 (-(γ s).2) 1 0 - JR 1 0
      let e11 := jacMat (γ s).1 (-(γ s).2) 1 1 - JR 1 1
      let d := (MR i 0 * e00 + MR i 1 * e10) * (y.1 - x.1) +
        (MR i 0 * e01 + MR i 1 * e11) * (y.2 - x.2)
      refine ⟨d, ?_, ?_⟩
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · have hid0 := MR_mul_sub_JR 0 0
          have hid1 := MR_mul_sub_JR 0 1
          have hdeq : (y.1 - x.1) + MR 0 0 * ((jacMat (γ s).1 (-(γ s).2) 0 0 * (y.1 - x.1) +
              jacMat (γ s).1 (-(γ s).2) 0 1 * (y.2 - x.2)) - (y.1 - x.1)) +
              MR 0 1 * ((jacMat (γ s).1 (-(γ s).2) 1 0 * (y.1 - x.1) +
              jacMat (γ s).1 (-(γ s).2) 1 1 * (y.2 - x.2)) - (y.2 - x.2)) = d := by
            simp only [ite_true, h01, h10, ite_false] at hid0 hid1
            dsimp only [d, e00, e01, e10, e11]
            linear_combination -hid0 * (y.1 - x.1) - hid1 * (y.2 - x.2)
          have hgeq : g = fun t => (γ t).1 + MR 0 0 * ((F2 (γ t)).1 - (γ t).1) +
              MR 0 1 * ((F2 (γ t)).2 - (γ t).2) := funext fun _ => ite_eq_left rfl
          rw [hgeq]
          exact hasDerivAt_newton_comb hx1 hx1 hx2 hF1 hF2 hdeq
        · have hid0 := MR_mul_sub_JR 1 0
          have hid1 := MR_mul_sub_JR 1 1
          have hdeq : (y.2 - x.2) + MR 1 0 * ((jacMat (γ s).1 (-(γ s).2) 0 0 * (y.1 - x.1) +
              jacMat (γ s).1 (-(γ s).2) 0 1 * (y.2 - x.2)) - (y.1 - x.1)) +
              MR 1 1 * ((jacMat (γ s).1 (-(γ s).2) 1 0 * (y.1 - x.1) +
              jacMat (γ s).1 (-(γ s).2) 1 1 * (y.2 - x.2)) - (y.2 - x.2)) = d := by
            simp only [ite_true, h01, h10, ite_false] at hid0 hid1
            dsimp only [d, e00, e01, e10, e11]
            linear_combination -hid0 * (y.1 - x.1) - hid1 * (y.2 - x.2)
          have hgeq : g = fun t => (γ t).2 + MR 1 0 * ((F2 (γ t)).1 - (γ t).1) +
              MR 1 1 * ((F2 (γ t)).2 - (γ t).2) := funext fun _ => ite_eq_right h10
          rw [hgeq]
          exact hasDerivAt_newton_comb hx2 hx1 hx2 hF1 hF2 hdeq
      · have he00 := abs_jacMat_sub_JR_le hbox 0 0
        have he01 := abs_jacMat_sub_JR_le hbox 0 1
        have he10 := abs_jacMat_sub_JR_le hbox 1 0
        have he11 := abs_jacMat_sub_JR_le hbox 1 1
        have hM := abs_MR_row_sum_le i
        have hdx : |y.1 - x.1| ≤ dist y x := by
          rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
        have hdy : |y.2 - x.2| ≤ dist y x := by
          rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
        have h1 : |MR i 0 * e00 + MR i 1 * e10| ≤ 16 / (10 ^ 5 : ℝ) := by
          calc |MR i 0 * e00 + MR i 1 * e10|
              ≤ |MR i 0 * e00| + |MR i 1 * e10| := abs_add_le _ _
            _ = |MR i 0| * |e00| + |MR i 1| * |e10| := by rw [abs_mul, abs_mul]
            _ ≤ (|MR i 0| + |MR i 1|) * (8 / (10 ^ 5 : ℝ)) := by
                nlinarith [he00, he10, abs_nonneg (MR i 0), abs_nonneg (MR i 1)]
            _ ≤ 2 * (8 / (10 ^ 5 : ℝ)) := by nlinarith [hM]
            _ = 16 / (10 ^ 5 : ℝ) := by norm_num
        have h2 : |MR i 0 * e01 + MR i 1 * e11| ≤ 16 / (10 ^ 5 : ℝ) := by
          calc |MR i 0 * e01 + MR i 1 * e11|
              ≤ |MR i 0 * e01| + |MR i 1 * e11| := abs_add_le _ _
            _ = |MR i 0| * |e01| + |MR i 1| * |e11| := by rw [abs_mul, abs_mul]
            _ ≤ (|MR i 0| + |MR i 1|) * (8 / (10 ^ 5 : ℝ)) := by
                nlinarith [he01, he11, abs_nonneg (MR i 0), abs_nonneg (MR i 1)]
            _ ≤ 2 * (8 / (10 ^ 5 : ℝ)) := by nlinarith [hM]
            _ = 16 / (10 ^ 5 : ℝ) := by norm_num
        calc |d|
            ≤ |(MR i 0 * e00 + MR i 1 * e10) * (y.1 - x.1)| +
                |(MR i 0 * e01 + MR i 1 * e11) * (y.2 - x.2)| := abs_add_le _ _
          _ = |MR i 0 * e00 + MR i 1 * e10| * |y.1 - x.1| +
                |MR i 0 * e01 + MR i 1 * e11| * |y.2 - x.2| := by rw [abs_mul, abs_mul]
          _ ≤ (16 / (10 ^ 5 : ℝ)) * dist y x + (16 / (10 ^ 5 : ℝ)) * dist y x := by
              gcongr
          _ ≤ (1 / 100 : ℝ) * dist y x := by
              nlinarith [dist_nonneg (x := y) (y := x)]
    have hcont : ContinuousOn g (Set.Icc 0 1) := fun s hs =>
      let ⟨_, hd, _⟩ := hderiv s hs; hd.continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ∃ d, HasDerivAt g d s ∧ |d| ≤ (1 / 100 : ℝ) * dist y x :=
      fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩
    have hdiffOn : DifferentiableOn ℝ g (Set.Ioo 0 1) := fun s hs =>
      let ⟨_, hd, _⟩ := hdiff s hs; hd.differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 1) hcont hdiffOn
    obtain ⟨d, hd, hdb⟩ := hdiff c hc
    have hceq : deriv g c = d := hd.deriv
    rw [sub_zero, div_one, hg1, hg0, hceq] at hslope
    rw [← hslope]
    exact hdb
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · simpa [Real.dist_eq] using hcoord 0
  · simpa [Real.dist_eq] using hcoord 1

/-- The Newton map moves `center2` by at most `2 · 10⁻¹¹`. -/
theorem dist_newtonMap_center2_le :
    dist (newtonMap center2) center2 ≤ 2 * (10 : ℝ) ^ (-11 : ℤ) := by
  have ha := abs_tenCopyProb_a0_sub_le
  have hb := abs_tenCopyProb_b0_sub_le
  have hd0 : |(F2 center2).1 - center2.1| ≤ (10 : ℝ) ^ (-11 : ℤ) := by
    simpa [F2, center2] using ha
  have hd1 : |(F2 center2).2 - center2.2| ≤ (10 : ℝ) ^ (-11 : ℤ) := by
    have : (F2 center2).2 - center2.2 = -(tenCopyProb a0 b0 0 - b0) := by
      simp [F2, center2]; ring
    rw [this, abs_neg]
    exact hb
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · have hM := abs_MR_row_sum_le 0
    have heq : (newtonMap center2).1 - center2.1 =
        MR 0 0 * ((F2 center2).1 - center2.1) + MR 0 1 * ((F2 center2).2 - center2.2) := by
      simp [newtonMap]; ring
    rw [Real.dist_eq, heq]
    calc |MR 0 0 * ((F2 center2).1 - center2.1) + MR 0 1 * ((F2 center2).2 - center2.2)|
        ≤ |MR 0 0 * ((F2 center2).1 - center2.1)| + |MR 0 1 * ((F2 center2).2 - center2.2)| :=
          abs_add_le _ _
      _ = |MR 0 0| * |(F2 center2).1 - center2.1| + |MR 0 1| * |(F2 center2).2 - center2.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|MR 0 0| + |MR 0 1|) * (10 : ℝ) ^ (-11 : ℤ) := by
          nlinarith [hd0, hd1, abs_nonneg (MR 0 0), abs_nonneg (MR 0 1)]
      _ ≤ 2 * (10 : ℝ) ^ (-11 : ℤ) := by
          have hp : (0 : ℝ) ≤ (10 : ℝ) ^ (-11 : ℤ) := by positivity
          nlinarith [hM, hp]
  · have hM := abs_MR_row_sum_le 1
    have heq : (newtonMap center2).2 - center2.2 =
        MR 1 0 * ((F2 center2).1 - center2.1) + MR 1 1 * ((F2 center2).2 - center2.2) := by
      simp [newtonMap]; ring
    rw [Real.dist_eq, heq]
    calc |MR 1 0 * ((F2 center2).1 - center2.1) + MR 1 1 * ((F2 center2).2 - center2.2)|
        ≤ |MR 1 0 * ((F2 center2).1 - center2.1)| + |MR 1 1 * ((F2 center2).2 - center2.2)| :=
          abs_add_le _ _
      _ = |MR 1 0| * |(F2 center2).1 - center2.1| + |MR 1 1| * |(F2 center2).2 - center2.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|MR 1 0| + |MR 1 1|) * (10 : ℝ) ^ (-11 : ℤ) := by
          nlinarith [hd0, hd1, abs_nonneg (MR 1 0), abs_nonneg (MR 1 1)]
      _ ≤ 2 * (10 : ℝ) ^ (-11 : ℤ) := by
          have hp : (0 : ℝ) ≤ (10 : ℝ) ^ (-11 : ℤ) := by positivity
          nlinarith [hM, hp]

/-- **Fixed point of the ten-copy substitution map**: there exists `(a_*, b_*)` in `FixedBox`
such that `tenCopyProb a_* b_* u = symThreeWeight a_* b_* u` for all `u : Fin 5`. -/
theorem exists_fixedPoint :
    ∃ a b : ℝ, FixedBox a b ∧ ∀ u : Fin 5, tenCopyProb a b u = symThreeWeight a b u := by
  let B := closedBall center2 boxRadius
  have hmaps : Set.MapsTo newtonMap B B := fun x hx => by
    rw [mem_closedBall] at hx ⊢
    calc dist (newtonMap x) center2
        ≤ dist (newtonMap x) (newtonMap center2) + dist (newtonMap center2) center2 :=
          dist_triangle _ _ _
      _ ≤ (1 / 100 : ℝ) * dist x center2 + 2 * (10 : ℝ) ^ (-11 : ℤ) := by
          gcongr
          · exact dist_newtonMap_le (mem_closedBall_self boxRadius_pos.le) hx
          · exact dist_newtonMap_center2_le
      _ ≤ (1 / 100 : ℝ) * boxRadius + 2 * (10 : ℝ) ^ (-11 : ℤ) := by gcongr
      _ ≤ boxRadius := by unfold boxRadius; norm_num
  have hK : ContractingWith (1 / 100 : NNReal) (hmaps.restrict newtonMap B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [Subtype.dist_eq] using dist_newtonMap_le y.property x.property
  obtain ⟨xStar, hxMem, hGx, -, -⟩ :=
    hK.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
      (mem_closedBall_self boxRadius_pos.le) (edist_ne_top _ _)
  have hdx : (F2 xStar).1 - xStar.1 = 0 ∧ (F2 xStar).2 - xStar.2 = 0 := by
    have h1 : MR 0 0 * ((F2 xStar).1 - xStar.1) +
        MR 0 1 * ((F2 xStar).2 - xStar.2) = 0 := by
      have := congrArg Prod.fst hGx
      simp only [newtonMap] at this
      linarith
    have h2 : MR 1 0 * ((F2 xStar).1 - xStar.1) +
        MR 1 1 * ((F2 xStar).2 - xStar.2) = 0 := by
      have := congrArg Prod.snd hGx
      simp only [newtonMap] at this
      linarith
    have hl00 := sub_JR_mul_MR 0 0
    have hl01 := sub_JR_mul_MR 0 1
    have hl10 := sub_JR_mul_MR 1 0
    have hl11 := sub_JR_mul_MR 1 1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [ite_true, h01, h10, ite_false] at hl00 hl01 hl10 hl11
    constructor
    · linear_combination (1 - JR 0 0) * h1 + (-JR 0 1) * h2 -
        hl00 * ((F2 xStar).1 - xStar.1) - hl01 * ((F2 xStar).2 - xStar.2)
    · linear_combination (-JR 1 0) * h1 + (1 - JR 1 1) * h2 -
        hl10 * ((F2 xStar).1 - xStar.1) - hl11 * ((F2 xStar).2 - xStar.2)
  refine ⟨xStar.1, -xStar.2, (mem_closedBall_iff_fixedBox xStar).1 hxMem, ?_⟩
  have hFa : tenCopyProb xStar.1 (-xStar.2) 4 = xStar.1 := by
    have := hdx.1; simp only [F2] at this; linarith
  have hFb : tenCopyProb xStar.1 (-xStar.2) 0 = -xStar.2 := by
    have := hdx.2; simp only [F2] at this; linarith
  have h12 : tenCopyProb xStar.1 (-xStar.2) 2 =
      tenCopyProb xStar.1 (-xStar.2) 1 := by
    simpa [rot5] using tenCopyProb_rot5 xStar.1 (-xStar.2) 1
  have h23 : tenCopyProb xStar.1 (-xStar.2) 3 =
      tenCopyProb xStar.1 (-xStar.2) 2 := by
    simpa [rot5] using tenCopyProb_rot5 xStar.1 (-xStar.2) 2
  have hsum := sum_tenCopyProb xStar.1 (-xStar.2)
  rw [Fin.sum_univ_five, hFb, hFa, h23, h12] at hsum
  have hFc : tenCopyProb xStar.1 (-xStar.2) 1 =
      (1 - xStar.1 - -xStar.2) / 3 := by linarith
  intro u
  have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact hFb
  · exact hFc
  · rw [h12, hFc]; rfl
  · rw [h23, h12, hFc]; rfl
  · exact hFa

end Percolation.Influence.LowerBound
