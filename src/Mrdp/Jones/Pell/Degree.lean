/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.Pell.Vars
public import Mrdp.NumberTheory.Dioph.DegreeBound

/-!
# Degrees of the Pell part of Jones's equations

The quantities of `Mrdp.Jones.PellVars`, evaluated on polynomials, have total degrees that are
affine in the degrees of `R`, `N` and `φ`. If `R ≤ r`, `N ≤ n`, `φ ≤ c` with `2, r ≤ c`, and
`b, h, i, j, s, w` have degree at most `1` (`Mrdp.Jones.PellVars.DegreeLE`), then with
`a = r + 4n + 2` one has `A ≤ a`, `C ≤ c`, `K ≤ 2r + 6n + 4`, and the numbers of the four conditions
have degrees `sq₁ ≤ 8r + 24n + 14`, `sq₂ ≤ 30a + 34c + 8`, `J F ≤ 9a + 8c + 2`,
dividend `≤ 8a + 9c + 4`; the stacked inequality is `Mrdp.Jones.PellVars.DegreeLE.totalDegree_gap`.
The degrees of the universal pairs with nine and with fourteen unknowns follow by inserting
`r, n, c`.
-/

@[expose] public section

open MvPolynomial

namespace Mrdp.Jones.PellVars

variable {σ : Type*} {p : PellVars (MvPolynomial σ ℤ)} {r n c : ℕ}

/-- Bounds for the total degrees of the arguments of the Pell part. -/
structure DegreeLE (p : PellVars (MvPolynomial σ ℤ)) (r n c : ℕ) : Prop where
  /-- `R` has degree at most `r`. -/
  R : p.R.totalDegree ≤ r
  /-- `N` has degree at most `n`. -/
  N : p.N.totalDegree ≤ n
  /-- `b` has degree at most `1`. -/
  b : p.b.totalDegree ≤ 1
  /-- `h` has degree at most `1`. -/
  h : p.h.totalDegree ≤ 1
  /-- `i` has degree at most `1`. -/
  i : p.i.totalDegree ≤ 1
  /-- `j` has degree at most `1`. -/
  j : p.j.totalDegree ≤ 1
  /-- `s` has degree at most `1`. -/
  s : p.s.totalDegree ≤ 1
  /-- `w` has degree at most `1`. -/
  w : p.w.totalDegree ≤ 1
  /-- `φ` has degree at most `c`. -/
  φ : p.φ.totalDegree ≤ c
  /-- `c` bounds the degree of `B′ = 2R + 1`. -/
  r_le : r ≤ c
  /-- `c` bounds the degree of `W = b w`. -/
  two_le : 2 ≤ c

namespace DegreeLE

variable (hp : p.DegreeLE r n c)
include hp

theorem totalDegree_U : p.U.totalDegree ≤ 2 * n + 1 := by
  have := hp.N
  have := hp.w
  apply Nat.le_trans
  · rewrite [PellVars.U]; total_degree_bound
  · omega

theorem totalDegree_Y : p.Y.totalDegree ≤ 2 * n + 1 := by
  have := hp.N
  have := hp.s
  apply Nat.le_trans
  · rewrite [PellVars.Y]; total_degree_bound
  · omega

theorem totalDegree_M : p.M.totalDegree ≤ r + 2 * n + 1 := by
  have := hp.R
  have := hp.totalDegree_Y
  apply Nat.le_trans
  · rewrite [PellVars.M]; total_degree_bound
  · omega

theorem totalDegree_P : p.P.totalDegree ≤ 2 * r + 6 * n + 3 := by
  have := hp.totalDegree_M
  have := hp.totalDegree_U
  apply Nat.le_trans
  · rewrite [PellVars.P]; total_degree_bound
  · omega

theorem totalDegree_A : p.A.totalDegree ≤ r + 4 * n + 2 := by
  have := hp.totalDegree_M
  have := hp.totalDegree_U
  apply Nat.le_trans
  · rewrite [PellVars.A]; total_degree_bound
  · omega

theorem totalDegree_B' : p.B'.totalDegree ≤ r := by
  have := hp.R
  apply Nat.le_trans
  · rewrite [PellVars.B']; total_degree_bound
  · omega

theorem totalDegree_W : p.W.totalDegree ≤ 2 := by
  rw [PellVars.W]
  exact totalDegree_mul_le_of_le hp.b hp.w le_rfl

theorem totalDegree_C : p.C.totalDegree ≤ c := by
  have := hp.totalDegree_B'
  have := hp.totalDegree_W
  have := hp.φ
  have := hp.r_le
  have := hp.two_le
  apply Nat.le_trans
  · rewrite [PellVars.C]; total_degree_bound
  · omega

theorem totalDegree_K : p.K.totalDegree ≤ 2 * r + 6 * n + 4 := by
  have := hp.R
  have := hp.h
  have := hp.totalDegree_P
  apply Nat.le_trans
  · rewrite [PellVars.K]; total_degree_bound
  · omega

theorem totalDegree_J : p.J.totalDegree ≤ r + 4 * n + 2 := by
  have := hp.totalDegree_A
  apply Nat.le_trans
  · rewrite [PellVars.J]; total_degree_bound
  · omega

theorem totalDegree_D : p.D.totalDegree ≤ 2 * (r + 4 * n + 2) + 2 * c := by
  have := hp.totalDegree_A
  have := hp.totalDegree_C
  apply Nat.le_trans
  · rewrite [PellVars.D]; total_degree_bound
  · omega

theorem totalDegree_E : p.E.totalDegree ≤ 3 * (r + 4 * n + 2) + 4 * c + 1 := by
  have := hp.i
  have := hp.totalDegree_J
  have := hp.totalDegree_D
  have := hp.totalDegree_C
  apply Nat.le_trans
  · rewrite [PellVars.E]; total_degree_bound
  · omega

theorem totalDegree_F : p.F.totalDegree ≤ 8 * (r + 4 * n + 2) + 8 * c + 2 := by
  have := hp.totalDegree_A
  have := hp.totalDegree_E
  apply Nat.le_trans
  · rewrite [PellVars.F]; total_degree_bound
  · omega

theorem totalDegree_G : p.G.totalDegree ≤ 10 * (r + 4 * n + 2) + 11 * c + 2 := by
  have := hp.totalDegree_A
  have := hp.totalDegree_F
  have := hp.totalDegree_C
  have := hp.totalDegree_D
  apply Nat.le_trans
  · rewrite [PellVars.G]; total_degree_bound
  · omega

theorem totalDegree_H : p.H.totalDegree ≤ c + 1 := by
  have := hp.j
  have := hp.totalDegree_B'
  have := hp.totalDegree_C
  have := hp.r_le
  apply Nat.le_trans
  · rewrite [PellVars.H]; total_degree_bound
  · omega

theorem totalDegree_I : p.I.totalDegree ≤ 20 * (r + 4 * n + 2) + 24 * c + 6 := by
  have := hp.totalDegree_G
  have := hp.totalDegree_H
  apply Nat.le_trans
  · rewrite [PellVars.I]; total_degree_bound
  · omega

theorem totalDegree_sq₁ : p.sq₁.totalDegree ≤ 8 * r + 24 * n + 14 := by
  have := hp.totalDegree_P
  have := hp.totalDegree_K
  apply Nat.le_trans
  · rewrite [PellVars.sq₁]; total_degree_bound
  · omega

theorem totalDegree_sq₂ : p.sq₂.totalDegree ≤ 30 * (r + 4 * n + 2) + 34 * c + 8 := by
  have := hp.totalDegree_D
  have := hp.totalDegree_F
  have := hp.totalDegree_I
  apply Nat.le_trans
  · rewrite [PellVars.sq₂]; total_degree_bound
  · omega

theorem totalDegree_divisor : p.divisor.totalDegree ≤ 9 * (r + 4 * n + 2) + 8 * c + 2 := by
  have := hp.totalDegree_J
  have := hp.totalDegree_F
  apply Nat.le_trans
  · rewrite [PellVars.divisor]; total_degree_bound
  · omega

theorem totalDegree_dividend : p.dividend.totalDegree ≤ 8 * (r + 4 * n + 2) + 9 * c + 4 := by
  have := hp.totalDegree_W
  have := hp.totalDegree_C
  have := hp.totalDegree_F
  have := hp.totalDegree_J
  have := hp.totalDegree_H
  have := hp.two_le
  apply Nat.le_trans
  · rewrite [PellVars.dividend]; total_degree_bound
  · omega

theorem totalDegree_gap {Z X : MvPolynomial σ ℤ} {z x : ℕ} (hZ : Z.totalDegree ≤ z)
    (hX : X.totalDegree ≤ x) :
    (p.gap Z X).totalDegree ≤
      max (x + 2 * (2 * r + 6 * n + 4)) (z + 2 * max c (2 * r + 8 * n + 5)) := by
  have := hp.totalDegree_C
  have := hp.totalDegree_K
  have := hp.totalDegree_Y
  apply Nat.le_trans
  · rewrite [PellVars.gap]; total_degree_bound
  · omega

end DegreeLE

end Mrdp.Jones.PellVars
