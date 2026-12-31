/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.FourteenUnknowns.Conditions
public import Mrdp.Jones.Pell.Degree
public import Mrdp.NumberTheory.Dioph.RelationCombiningDegree

/-!
# The universal pair with fourteen unknowns: the polynomial and its degree

The four conditions of `Mrdp.Jones.FourteenUnknowns.Holds` (two squares, a divisibility and a
positivity) are combined by the relation-combining theorem of Matijasevič and Robinson
(`Dioph.exists_eval_relationCombiningPoly_eq_zero_iff`, two squares) into one equation
`M₂(sq₁, sq₂, J F, dividend, gap, n) = 0` with one more unknown `n`. Evaluating the quantities of
`Mrdp.Jones.FourteenUnknowns.Vars` on variables (`Mrdp.Jones.FourteenUnknowns.varsX`, the positive
unknowns shifted by `1`) gives the polynomial `Mrdp.Jones.FourteenUnknowns.fourteenPoly` in `x` and
`14` unknowns.

Its total degree is at most `226572`
(`Mrdp.Jones.FourteenUnknowns.totalDegree_fourteenPoly_le`). The degrees of the quantities are
bounded structurally: `R ≤ 90`, `N ≤ 25` for the code and `C ≤ 193` give through
`Mrdp.Jones.PellVars.DegreeLE` the bounds `sq₂ ≤ 12330`, `J F ≤ 3274`, dividend `≤ 3277`,
gap `≤ 775`; moreover `sq₁ ≤ 4208`. Then `Dioph.totalDegree_aeval_relationCombiningPoly_le` gives
`4 · (2 · 3274 + 775 + 4 · 2 · 6165) = 226572`. These bounds are attained.

## Main statements

* `Mrdp.Jones.FourteenUnknowns.exists_eval_fourteenPoly_eq_zero_iff`: the zeros of the
  polynomial are the solutions of the four conditions.
* `Mrdp.Jones.FourteenUnknowns.totalDegree_fourteenPoly_le`: the degree bound.
-/

@[expose] public section

open MvPolynomial

namespace Mrdp.Jones.FourteenUnknowns

open UniversalPair

/-- The unknowns as the variables of `MvPolynomial (Fin 15) ℤ`: `x` is `X 0`, the unknowns
`ε, λ, g, t, m, h, s, w, φ, Δ, α, i, j` are `X 1, …, X 13`, the positive ones shifted by `1`; the
variable `X 14` is `n`. -/
noncomputable def varsX : Vars (MvPolynomial (Fin 15) ℤ) :=
  ⟨X 0, X 1 + 1, X 2 + 1, X 3, X 4, X 5, X 6 + 1, X 7 + 1, X 8 + 1, X 9 + 1, X 10, X 11,
    X 12 + 1, X 13 + 1⟩

variable (d : Setup)

/-- A variable shifted by `1` has degree at most `1`. -/
private theorem totalDegree_X_add_one_le (i : Fin 15) :
    (X i + 1 : MvPolynomial (Fin 15) ℤ).totalDegree ≤ 1 :=
  totalDegree_add_le_of_le (totalDegree_X_le_one i) (totalDegree_one.trans_le zero_le_one)

/-- The degree of `b` in the variables. -/
theorem totalDegree_b : (varsX.b).totalDegree ≤ 1 := by
  rw [Vars.b]
  exact totalDegree_add_le_of_le (totalDegree_X_add_one_le 1) (totalDegree_X_le_one 0)

/-- The degree of `B` in the variables. -/
theorem totalDegree_B : (varsX.B d).totalDegree ≤ 4 := by
  have := totalDegree_b
  apply Nat.le_trans
  · rewrite [Vars.B]; total_degree_bound
  · norm_num

/-- The degree of `Q` in the variables. -/
theorem totalDegree_Q : (varsX.Q d).totalDegree ≤ 5 := by
  have : varsX.lam.totalDegree ≤ 1 := totalDegree_X_add_one_le _
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Vars.Q]; total_degree_bound
  · norm_num

/-- The degree of `c` in the variables. -/
theorem totalDegree_c : (varsX.c d).totalDegree ≤ 5 := by
  have : varsX.x.totalDegree ≤ 1 := totalDegree_X_le_one _
  have : varsX.g.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Vars.c]; total_degree_bound
  · norm_num

/-- The degree of `l` in the variables. -/
theorem totalDegree_l : (varsX.l d).totalDegree ≤ 5 := by
  have : varsX.t.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Vars.l]; total_degree_bound
  · norm_num

/-- The degree of `e` in the variables. -/
theorem totalDegree_e : (varsX.e d).totalDegree ≤ 5 := by
  have : varsX.m.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Vars.e]; total_degree_bound
  · norm_num

/-- The degree of `M₁` in the variables. -/
theorem totalDegree_M₁ : (varsX.M₁ d).totalDegree ≤ 6 := by
  have := totalDegree_Q d
  have := totalDegree_b
  have := totalDegree_l d
  apply Nat.le_trans
  · rewrite [Vars.M₁]; total_degree_bound
  · norm_num

/-- The degree of `D₀` in the variables. -/
theorem totalDegree_D₀ : (varsX.D₀ d).totalDegree ≤ 5 := by
  have : varsX.lam.totalDegree ≤ 1 := totalDegree_X_add_one_le _
  have := totalDegree_Q d
  have := totalDegree_e d
  apply Nat.le_trans
  · rewrite [Vars.D₀]; total_degree_bound
  · norm_num

/-- The degree of `S₂` in the variables. -/
theorem totalDegree_S₂ : (varsX.S₂ d).totalDegree ≤ 10 := by
  have := totalDegree_l d
  have := totalDegree_e d
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.S₂]; total_degree_bound
  · norm_num

/-- The degree of `T₂` in the variables. -/
theorem totalDegree_T₂ : (varsX.T₂ d).totalDegree ≤ 10 := by
  have : varsX.lam.totalDegree ≤ 1 := totalDegree_X_add_one_le _
  have := totalDegree_B d
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.T₂]; total_degree_bound
  · norm_num

/-- The degree of `N₂` in the variables. -/
theorem totalDegree_N₂ : (varsX.N₂ d).totalDegree ≤ 10 := by
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.N₂]; total_degree_bound
  · norm_num

/-- The degree of `S₃` in the variables. -/
theorem totalDegree_S₃ : (varsX.S₃ d).totalDegree ≤ 25 := by
  have : varsX.lam.totalDegree ≤ 1 := totalDegree_X_add_one_le _
  have := totalDegree_c d
  have := totalDegree_D₀ d
  have := totalDegree_B d
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.S₃]; total_degree_bound
  · norm_num

/-- The degree of `T₃` in the variables. -/
theorem totalDegree_T₃ : (varsX.T₃ d).totalDegree ≤ 9 := by
  have := totalDegree_B d
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.T₃]; total_degree_bound
  · norm_num

/-- The degree of `N₃` in the variables. -/
theorem totalDegree_N₃ : (varsX.N₃ d).totalDegree ≤ 10 := by
  have := totalDegree_Q d
  apply Nat.le_trans
  · rewrite [Vars.N₃]; total_degree_bound
  · norm_num

/-- The degree of `S` in the variables. -/
theorem totalDegree_S : (varsX.S d).totalDegree ≤ 40 := by
  have : varsX.g.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_S₂ d
  have := totalDegree_Q d
  have := totalDegree_S₃ d
  have := totalDegree_N₂ d
  apply Nat.le_trans
  · rewrite [Vars.S]; total_degree_bound
  · norm_num

/-- The degree of `T` in the variables. -/
theorem totalDegree_T : (varsX.T d).totalDegree ≤ 24 := by
  have := totalDegree_M₁ d
  have := totalDegree_T₂ d
  have := totalDegree_Q d
  have := totalDegree_T₃ d
  have := totalDegree_N₂ d
  apply Nat.le_trans
  · rewrite [Vars.T]; total_degree_bound
  · norm_num

/-- The degree of `N` in the variables. -/
theorem totalDegree_N : (varsX.N d).totalDegree ≤ 25 := by
  have := totalDegree_Q d
  have := totalDegree_N₂ d
  have := totalDegree_N₃ d
  apply Nat.le_trans
  · rewrite [Vars.N]; total_degree_bound
  · norm_num

/-- The degree of `R` in the variables. -/
theorem totalDegree_R : (varsX.R d).totalDegree ≤ 90 := by
  have := totalDegree_S d
  have := totalDegree_N d
  have := totalDegree_T d
  apply Nat.le_trans
  · rewrite [Vars.R]; total_degree_bound
  · norm_num

/-- The degree of `A` in the variables. -/
theorem totalDegree_A : (varsX.A d).totalDegree ≤ 192 := by
  have h : (varsX.pell₀ d).DegreeLE 90 25 90 :=
    { R := totalDegree_R d, N := totalDegree_N d, b := totalDegree_b
      h := totalDegree_X_add_one_le _, i := totalDegree_X_add_one_le _
      j := totalDegree_X_add_one_le _, s := totalDegree_X_add_one_le _
      w := totalDegree_X_add_one_le _, φ := (totalDegree_X_add_one_le _).trans (by norm_num)
      r_le := le_rfl, two_le := by norm_num }
  exact h.totalDegree_A.trans (by norm_num)

/-- The degree of `C₁` in the variables. -/
theorem totalDegree_C₁ : (varsX.C₁ d).totalDegree ≤ 193 := by
  have : varsX.Δ.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_A d
  apply Nat.le_trans
  · rewrite [Vars.C₁]; total_degree_bound
  · norm_num

/-- The degrees of the arguments of the Pell part. -/
theorem degreeLE_pell : (varsX.pell d).DegreeLE 90 25 193 where
  R := totalDegree_R d
  N := totalDegree_N d
  b := totalDegree_b
  h := totalDegree_X_add_one_le _
  i := totalDegree_X_add_one_le _
  j := totalDegree_X_add_one_le _
  s := totalDegree_X_add_one_le _
  w := totalDegree_X_add_one_le _
  φ := totalDegree_add_le_of_le (totalDegree_C₁ d)
    ((totalDegree_X_add_one_le _).trans (by norm_num))
  r_le := by norm_num
  two_le := by norm_num

/-- The degree of `D₁` in the variables. -/
theorem totalDegree_D₁ : (varsX.D₁ d).totalDegree ≤ 385 := by
  have : varsX.α.totalDegree ≤ 1 := totalDegree_X_le_one _
  have := totalDegree_Q d
  have := totalDegree_C₁ d
  have := totalDegree_A d
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Vars.D₁]; total_degree_bound
  · norm_num

/-- The degree of `E₄` in the variables. -/
theorem totalDegree_E₄ : (varsX.E₄ d).totalDegree ≤ 770 := by
  have := totalDegree_D₁ d
  have := totalDegree_A d
  have := totalDegree_C₁ d
  apply Nat.le_trans
  · rewrite [Vars.E₄]; total_degree_bound
  · norm_num

/-- The degree of `sq₁` in the variables. -/
theorem totalDegree_sq₁ : (varsX.sq₁ d).totalDegree ≤ 4208 := by
  have : (varsX.pell d).sq₁.totalDegree ≤ 1334 :=
    (degreeLE_pell d).totalDegree_sq₁.trans (by norm_num)
  have := totalDegree_E₄ d
  apply Nat.le_trans
  · rewrite [Vars.sq₁]; total_degree_bound
  · norm_num

/-- The degree of `X₁` in the variables. -/
theorem totalDegree_X₁ : (varsX.X₁ d).totalDegree ≤ 24 := by
  have := totalDegree_e d
  have := totalDegree_b
  have := totalDegree_l d
  have := totalDegree_B d
  have := totalDegree_c d
  apply Nat.le_trans
  · rewrite [Vars.X₁]; total_degree_bound
  · norm_num

/-- The degree of `gap` in the variables. -/
theorem totalDegree_gap : (varsX.gap d).totalDegree ≤ 775 := by
  have hZ : (2 * d.z * varsX.Q d).totalDegree ≤ 5 := by
    have := totalDegree_Q d
    apply Nat.le_trans
    · total_degree_bound
    · norm_num
  exact ((degreeLE_pell d).totalDegree_gap hZ (totalDegree_X₁ d)).trans (by norm_num)

/-- The substitution into `M₂(A₀, A₁, S, T, R, n)`: the two squares, the divisor and dividend of
(M18), the stacked inequality and `n`. -/
noncomputable def substRC : Fin 6 → MvPolynomial (Fin 15) ℤ :=
  ![varsX.sq₁ d, (varsX.pell d).sq₂, (varsX.pell d).divisor, (varsX.pell d).dividend, varsX.gap d,
    X 14]

/-- The polynomial of the universal pair with fourteen unknowns: `M₂` with the conditions of
`Mrdp.Jones.FourteenUnknowns.Holds` substituted. -/
noncomputable def fourteenPoly : MvPolynomial (Fin 15) ℤ :=
  aeval (substRC d) (Dioph.relationCombiningPoly 2)

/-- **The degree of the fourteen-unknown polynomial**: at most `226572`. -/
theorem totalDegree_fourteenPoly_le : (fourteenPoly d).totalDegree ≤ 226572 := by
  have hp := degreeLE_pell d
  refine (Dioph.totalDegree_aeval_relationCombiningPoly_le (q := 2) (substRC d) (a := 6165)
    (s := 3274) (t := 3277) (r := 775) (e := 1) (fun i => ?_)
    (hp.totalDegree_divisor.trans (by norm_num)) (hp.totalDegree_dividend.trans (by norm_num))
    (totalDegree_gap d) (totalDegree_X _).le).trans (by norm_num)
  fin_cases i
  · exact (totalDegree_sq₁ d).trans (by norm_num)
  · exact hp.totalDegree_sq₂.trans (by norm_num)

/-- The point `(x, u)` of `ℕ × ℕ¹⁴` as unknowns: the positive unknowns are `u k + 1`. -/
def Vars.ofFn (x : ℕ) (u : Fin 14 → ℕ) : Vars ℕ :=
  ⟨x, u 0 + 1, u 1 + 1, u 2, u 3, u 4, u 5 + 1, u 6 + 1, u 7 + 1, u 8 + 1, u 9, u 10, u 11 + 1,
    u 12 + 1⟩

/-- The unknowns of a point are positive where they have to be. -/
theorem Vars.ofFn_pos (x : ℕ) (u : Fin 14 → ℕ) : (Vars.ofFn x u).Pos := by
  simp [Vars.ofFn, Vars.Pos]

/-- Evaluating the variables at `(x, u)` gives the unknowns `Vars.ofFn x u`. -/
theorem map_eval_varsX (x : ℕ) (u : Fin 14 → ℕ) :
    varsX.map (eval (Fin.cons (x : ℤ) fun i => (u i : ℤ) : Fin 15 → ℤ)) =
      (Vars.ofFn x u).map ((↑) : ℕ → ℤ) := by
  simp only [varsX, Vars.map, Vars.ofFn, eval_X, map_add, map_one, Nat.cast_add, Nat.cast_one]
  rfl

/-- Evaluating the fourteen-unknown polynomial is evaluating `M₂` at the four conditions. -/
theorem eval_fourteenPoly (x : ℕ) (u : Fin 14 → ℕ) :
    eval (Fin.cons (x : ℤ) fun i => (u i : ℤ)) (fourteenPoly d) =
      eval (Fin.append ![((Vars.ofFn x u).map ((↑) : ℕ → ℤ)).sq₁ d,
          (((Vars.ofFn x u).map ((↑) : ℕ → ℤ)).pell d).sq₂]
        ![(((Vars.ofFn x u).map ((↑) : ℕ → ℤ)).pell d).divisor,
          (((Vars.ofFn x u).map ((↑) : ℕ → ℤ)).pell d).dividend,
          ((Vars.ofFn x u).map ((↑) : ℕ → ℤ)).gap d, (u 13 : ℤ)])
        (Dioph.relationCombiningPoly 2) := by
  have hid : (eval (Fin.cons (x : ℤ) fun i => (u i : ℤ) : Fin 15 → ℤ)).comp
      (algebraMap ℤ (MvPolynomial (Fin 15) ℤ)) = RingHom.id ℤ := Subsingleton.elim _ _
  rw [fourteenPoly, map_aeval, hid, ← map_eval_varsX x u]
  refine congrArg (fun g => eval g (Dioph.relationCombiningPoly 2)) (funext fun i => ?_)
  fin_cases i <;> simp [substRC]
  all_goals rfl

/-- **The zeros of the fourteen-unknown polynomial** are the solutions of the four conditions. -/
theorem exists_eval_fourteenPoly_eq_zero_iff (x : ℕ) :
    (∃ u : Fin 14 → ℕ, eval (Fin.cons (x : ℤ) fun i => (u i : ℤ)) (fourteenPoly d) = 0) ↔
      ∃ v : Vars ℕ, v.x = x ∧ v.Pos ∧ Holds d (v.map ((↑) : ℕ → ℤ)) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [eval_fourteenPoly] at hu
    set vz := (Vars.ofFn x u).map ((↑) : ℕ → ℤ)
    obtain ⟨hdvd, hgap, hsq⟩ := (Dioph.exists_eval_relationCombiningPoly_eq_zero_iff
      ![vz.sq₁ d, (vz.pell d).sq₂] _ (vz.pell d).dividend (vz.gap d)
      (vz.pell d).divisor_ne_zero).1 ⟨u 13, hu⟩
    exact ⟨Vars.ofFn x u, rfl, Vars.ofFn_pos x u, hsq 0, hsq 1, hdvd, hgap⟩
  · rintro ⟨v, rfl, hv, hsq₁, hsq₂, hdvd, hgap⟩
    set vz := v.map ((↑) : ℕ → ℤ)
    obtain ⟨n, hn⟩ := (Dioph.exists_eval_relationCombiningPoly_eq_zero_iff
      ![vz.sq₁ d, (vz.pell d).sq₂] _ (vz.pell d).dividend (vz.gap d)
      (vz.pell d).divisor_ne_zero).2 ⟨hdvd, hgap, fun i => by fin_cases i <;> assumption⟩
    obtain ⟨hε, hlam, hh, hs, hw, hφ, hi, hj⟩ := hv
    refine ⟨![v.ε - 1, v.lam - 1, v.g, v.t, v.m, v.h - 1, v.s - 1, v.w - 1, v.φ - 1, v.Δ, v.α,
      v.i - 1, v.j - 1, n], ?_⟩
    have hv' : Vars.ofFn v.x ![v.ε - 1, v.lam - 1, v.g, v.t, v.m, v.h - 1, v.s - 1, v.w - 1,
        v.φ - 1, v.Δ, v.α, v.i - 1, v.j - 1, n] = v := by
      cases v
      simp only [Vars.ofFn, Vars.mk.injEq] at *
      simp
      omega
    rw [eval_fourteenPoly, hv']
    exact hn

end Mrdp.Jones.FourteenUnknowns
