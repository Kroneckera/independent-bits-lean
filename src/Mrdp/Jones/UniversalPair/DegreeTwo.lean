/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.Basic
public import Mrdp.NumberTheory.Dioph.PolyMvPolynomial
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.LinearCombination

/-!
# Jones's universal pair: the system of degree `2` in `58` unknowns

For a `Mrdp.Jones.UniversalPair.Setup`, this file writes Jones's system (D1)–(D37) of §5
(Jones (1982), p. 570) as `46` polynomial equations of total degree at most `2` in the parameter
`x` and `58` unknowns (`Mrdp.Jones.UniversalPair.Var`): the `36` unknowns that remain after
Jones's `17` substitutions, of which `12` are positive and enter shifted by `1`, and `22`
auxiliary unknowns that lower the degree (`19` products, the root `sq` of (D20) and the slacks
`lt1`, `lt2` of the strict inequalities (D8), (D21)).

* `Setup.eqns` is the list of the `46` polynomials, each of total degree at most `2`
  (`Setup.totalDegree_le_two_of_mem_eqns`);
* `Setup.Eqs` is the same system written as equations of integers;
* `Setup.jonesPoly` is the sum of the squares of `Setup.eqns`; it has total degree at most `4`
  (`Setup.totalDegree_jonesPoly_le`) and vanishes exactly at the solutions of `Setup.Eqs`
  (`Setup.eval_jonesPoly_eq_zero_iff`).
-/

@[expose] public section

open MvPolynomial

namespace Mrdp.Jones.UniversalPair

/-- The `58` unknowns of Jones's degree-`2` system: the `36` unknowns of `Sol` (the positive ones
`ε, λ, h, s, w, φ, Δ, α, γ, i, j, o` stand for their value minus `1`), the `19` products
`λB, b², c², c⁴, Q², Q³, Q⁴, c⁴Q³, N², MU, 2AB - B² - 1, AC₁, PK, YK, AC, C², AE, F², GH`, the
slacks `lt1`, `lt2` and the root `sq`. -/
inductive Var where
  | B | C₁ | D | D₁ | E | F | G | H | I | K | M | N | P | R | S | T | U | Y
  | c | e | g | h | i | j | l | m | o | s | t | w | α | Δ | γ | lam | φ | ε
  | lamB | b2 | c2 | c4 | Q2 | Q3 | Q4 | c4Q3 | NN | MU | X3
  | AC₁ | PK | YK | AC | C2 | AE | F2 | GH | lt1 | lt2 | sq
  deriving DecidableEq, Fintype

namespace Var

/-- The degree-`2` system has `58` unknowns. -/
theorem card : Fintype.card Var = 58 := rfl

end Var

/-! ### Polynomials of degree at most `2` -/

/-- The unknown `k` as a polynomial in the parameter (`none`) and the unknowns. -/
noncomputable def V (k : Var) : MvPolynomial (Option Var) ℤ := X (some k)

/-- A positive unknown `k`, stored as `k - 1`: the polynomial `X k + 1`. -/
noncomputable def Vp (k : Var) : MvPolynomial (Option Var) ℤ := X (some k) + 1

/-- The parameter `x`. -/
noncomputable def Vx : MvPolynomial (Option Var) ℤ := X none

/-- (D1): `b = ε + x`. -/
noncomputable def bP : MvPolynomial (Option Var) ℤ := Vp .ε + Vx

/-- (D7): `Q = 1 + λB - λ`. -/
noncomputable def QP : MvPolynomial (Option Var) ℤ := 1 + V .lamB - Vp .lam

/-- (D24): `A = MU + M`. -/
noncomputable def AP : MvPolynomial (Option Var) ℤ := V .MU + V .M

/-- (B7), (D25): `C = 2R + 1 + C₁ + φ`. -/
noncomputable def CP : MvPolynomial (Option Var) ℤ := C 2 * V .R + 1 + V .C₁ + Vp .φ

namespace Deg

variable {p q : MvPolynomial (Option Var) ℤ} {n : ℕ}

/-- A constant factor does not raise the degree. -/
theorem C_mul {a : ℤ} (hp : p.totalDegree ≤ n) : (C a * p).totalDegree ≤ n :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hp)

/-- A product of two polynomials of degree at most `1` has degree at most `2`. -/
theorem mul (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) : (p * q).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by omega)

/-- The constant `1` has degree at most any `n`. -/
theorem one : (1 : MvPolynomial (Option Var) ℤ).totalDegree ≤ n := by simp

end Deg

/-- Proves `p.totalDegree ≤ n` for `p` built from `+`, `-`, `1`, constants `C a`, products
`C a * _`, unknowns, and products of two polynomials of degree at most `1`. -/
macro (name := degLe) "deg_le" : tactic => `(tactic| (
  simp only [V, Vp, Vx, bP, QP, AP, CP]
  repeat' first
    | with_reducible apply Deg.C_mul
    | with_reducible apply Deg.mul
    | with_reducible_and_instances apply MvPolynomial.totalDegree_add_le_of_le
    | with_reducible_and_instances apply MvPolynomial.totalDegree_sub_le_of_le
    | with_reducible apply Deg.one
    | with_reducible_and_instances apply MvPolynomial.totalDegree_C_le
    | (with_reducible_and_instances apply MvPolynomial.totalDegree_X_le; norm_num)))

/-! ### Values -/

/-- The point `(x, a)`: the parameter is `x`, the unknown `k` is `a k`. -/
def val (x : ℕ) (a : Var → ℕ) : Option Var → ℤ := fun o => o.elim (x : ℤ) fun k => (a k : ℤ)

/-- The value of `b = ε + x` at `(x, a)`. -/
def bZ (x : ℕ) (a : Var → ℕ) : ℤ := (a .ε : ℤ) + 1 + x

/-- The value of `Q = 1 + λB - λ` at `a`. -/
def QZ (a : Var → ℕ) : ℤ := 1 + (a .lamB : ℤ) - ((a .lam : ℤ) + 1)

/-- The value of `A = MU + M` at `a`. -/
def AZ (a : Var → ℕ) : ℤ := (a .MU : ℤ) + a .M

/-- The value of `C = 2R + 1 + C₁ + φ` at `a`. -/
def CZ (a : Var → ℕ) : ℤ := 2 * (a .R : ℤ) + 1 + a .C₁ + ((a .φ : ℤ) + 1)

section eval

variable (x : ℕ) (a : Var → ℕ)

/-- The value of an unknown at `(x, a)`. -/
theorem eval_V (k : Var) : eval (val x a) (V k) = a k := by simp [V, val]

private theorem eval_Vp (k : Var) : eval (val x a) (Vp k) = (a k : ℤ) + 1 := by simp [Vp, val]

private theorem eval_Vx : eval (val x a) Vx = x := by simp [Vx, val]

/-- The value of `b = ε + x` at `(x, a)` is `bZ x a`. -/
theorem eval_bP : eval (val x a) bP = bZ x a := by simp [bP, bZ, eval_Vp, eval_Vx]

private theorem eval_QP : eval (val x a) QP = QZ a := by simp [QP, QZ, eval_V, eval_Vp]

private theorem eval_AP : eval (val x a) AP = AZ a := by simp [AP, AZ, eval_V]

private theorem eval_CP : eval (val x a) CP = CZ a := by simp [CP, CZ, eval_V, eval_Vp]

end eval

/-- A sum of squares of integers vanishes only if every term does. -/
theorem sum_map_sq_eq_zero_iff : ∀ l : List ℤ, (l.map (· ^ 2)).sum = 0 ↔ ∀ r ∈ l, r = 0
  | [] => by simp
  | r :: l => by
    have h0 : 0 ≤ (l.map (· ^ 2)).sum := List.sum_nonneg (by simp [sq_nonneg])
    rw [List.map_cons, List.sum_cons, add_eq_zero_iff_of_nonneg (sq_nonneg r) h0,
      sum_map_sq_eq_zero_iff l, List.forall_mem_cons, sq_eq_zero_iff]

/-- A sum of squares of polynomials of degree at most `2` has degree at most `4`. -/
theorem totalDegree_sum_map_sq_le :
    ∀ l : List (MvPolynomial (Option Var) ℤ), (∀ q ∈ l, q.totalDegree ≤ 2) →
      (l.map (· ^ 2)).sum.totalDegree ≤ 4
  | [] => by simp
  | q :: l => fun h => by
    rw [List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_sum_map_sq_le l
      fun q' hq' => h q' (List.mem_cons_of_mem _ hq')))
    exact (totalDegree_pow _ _).trans (by have := h q List.mem_cons_self; omega)

namespace Setup

variable (d : Setup)

/-- Jones's system (D1)–(D37) as `46` polynomials of degree at most `2`, each of the form
`lhs - rhs`: first the `19` definitions of the auxiliary products, then the equations of §5. -/
noncomputable def eqns : List (MvPolynomial (Option Var) ℤ) :=
  [(V .lamB) - (Vp .lam * V .B),
    (V .b2) - (bP * bP),
    (V .c2) - (V .c * V .c),
    (V .c4) - (V .c2 * V .c2),
    (V .Q2) - (QP * QP),
    (V .Q3) - (V .Q2 * QP),
    (V .Q4) - (V .Q3 * QP),
    (V .c4Q3) - (V .c4 * V .Q3),
    (V .NN) - (V .N * V .N),
    (V .MU) - (V .M * V .U),
    (V .X3) - (C 2 * AP * V .B - V .B * V .B - 1),
    (V .AC₁) - (AP * V .C₁),
    (V .PK) - (V .P * V .K),
    (V .YK) - (V .Y * V .K),
    (V .AC) - (AP * CP),
    (V .C2) - (CP * CP),
    (V .AE) - (AP * V .E),
    (V .F2) - (V .F * V .F),
    (V .GH) - (V .G * V .H),
    (V .B) - (C (2 * (2 * (d.z : ℤ)) ^ (d.B₁ + 1)) * V .b2 * V .b2),
    (V .c) - (1 + Vx * V .B + V .g),
    (C (2 * (d.z : ℤ)) * QP) - (V .e + C (2 * (d.z : ℤ)) * bP * V .l + C (2 * (d.z : ℤ)) * V .B *
      V .c4 + 1 + V .lt1),
    (V .l) - (C (d.u : ℤ) + V .t * (V .B - C (2 * (d.z : ℤ)))),
    (V .e) - (C (d.y : ℤ) + V .m * (V .B - C (2 * (d.z : ℤ)))),
    (V .S) - (V .g + V .l * QP + V .e * V .Q2 + C (2 * (d.z : ℤ)) * (C (-2) * V .c4Q3 *
      (C (d.z : ℤ) * Vp .lam + C (d.z : ℤ) * QP - V .e) + V .lamB * V .Q3 + V .lamB * V .Q4)),
    (V .T) - (QP - 1 - (bP - 1) * V .l + (V .lamB - C (2 * (d.z : ℤ)) * Vp .lam) * (QP + V .Q2) +
      C (2 * (d.z : ℤ)) * ((V .B - C 2) * V .Q4)),
    (V .N) - (C (16 * (d.z : ℤ)) * V .Q4 * QP),
    (V .R) - (V .S * V .NN - V .S * V .N + (V .T + 1) * (V .NN - 1)),
    (V .D₁) - (QP + V .AC₁ - V .C₁ * V .B + Vp .α * V .X3),
    (V .AC₁ * V .AC₁ - V .C₁ * V .C₁ + 1) - (V .D₁ * V .D₁),
    (V .C₁) - (C (d.B₁ : ℤ) + Vp .Δ * (AP - 1)),
    (V .P) - (C 2 * V .M * V .MU),
    (V .sq * V .sq) - (V .PK * V .PK - V .K * V .K + 1),
    (V .K * V .K) - (C 4 * (CP - V .YK) * (CP - V .YK) + 1 + V .lt2),
    (V .K) - (V .R + 1 + Vp .h * (V .P - 1)),
    (V .M) - (V .R * V .Y),
    (V .U) - (V .NN * Vp .w),
    (V .Y) - (V .NN * Vp .s),
    (V .D) - (bP * Vp .w + V .AC - C 2 * CP + Vp .γ * (C 4 * AP - C 5)),
    (V .I) - (V .D + Vp .o * V .F),
    (V .D * V .D) - (V .AC * V .AC - V .C2 + 1),
    (V .E) - (Vp .i * V .C2),
    (V .F * V .F) - (V .AE * V .AE - V .E * V .E + 1),
    (V .G) - (AP + V .F2 * V .F2 - V .F2 * AP),
    (V .H) - (C 2 * V .R + 1 + Vp .j * CP),
    (V .I * V .I) - (V .GH * V .GH - V .H * V .H + 1)]

/-- Jones's system (D1)–(D37) at the point `(x, a)`, as equations of integers (in the order of
`Setup.eqns`). -/
structure Eqs (x : ℕ) (a : Var → ℕ) : Prop where
  /-- `λB = λ B` (aux). -/
  lamB : (a .lamB : ℤ) = ((a .lam : ℤ) + 1) * (a .B : ℤ)
  /-- `b² = b b` (aux). -/
  b2 : (a .b2 : ℤ) = (bZ x a) * (bZ x a)
  /-- `c² = c c` (aux). -/
  c2 : (a .c2 : ℤ) = (a .c : ℤ) * (a .c : ℤ)
  /-- `c⁴ = c² c²` (aux). -/
  c4 : (a .c4 : ℤ) = (a .c2 : ℤ) * (a .c2 : ℤ)
  /-- `Q² = Q Q` (aux). -/
  Q2 : (a .Q2 : ℤ) = (QZ a) * (QZ a)
  /-- `Q³ = Q² Q` (aux). -/
  Q3 : (a .Q3 : ℤ) = (a .Q2 : ℤ) * (QZ a)
  /-- `Q⁴ = Q³ Q` (aux). -/
  Q4 : (a .Q4 : ℤ) = (a .Q3 : ℤ) * (QZ a)
  /-- `c⁴Q³ = c⁴ Q³` (aux). -/
  c4Q3 : (a .c4Q3 : ℤ) = (a .c4 : ℤ) * (a .Q3 : ℤ)
  /-- `N² = N N` (aux). -/
  NN : (a .NN : ℤ) = (a .N : ℤ) * (a .N : ℤ)
  /-- `MU = M U` (aux). -/
  MU : (a .MU : ℤ) = (a .M : ℤ) * (a .U : ℤ)
  /-- `X₃ = 2AB - B² - 1` (aux). -/
  X3 : (a .X3 : ℤ) = 2 * (AZ a) * (a .B : ℤ) - (a .B : ℤ) * (a .B : ℤ) - 1
  /-- `AC₁ = A C₁` (aux). -/
  AC₁ : (a .AC₁ : ℤ) = (AZ a) * (a .C₁ : ℤ)
  /-- `PK = P K` (aux). -/
  PK : (a .PK : ℤ) = (a .P : ℤ) * (a .K : ℤ)
  /-- `YK = Y K` (aux). -/
  YK : (a .YK : ℤ) = (a .Y : ℤ) * (a .K : ℤ)
  /-- `AC = A C` (aux). -/
  AC : (a .AC : ℤ) = (AZ a) * (CZ a)
  /-- `C² = C C` (aux). -/
  C2 : (a .C2 : ℤ) = (CZ a) * (CZ a)
  /-- `AE = A E` (aux). -/
  AE : (a .AE : ℤ) = (AZ a) * (a .E : ℤ)
  /-- `F² = F F` (aux). -/
  F2 : (a .F2 : ℤ) = (a .F : ℤ) * (a .F : ℤ)
  /-- `GH = G H` (aux). -/
  GH : (a .GH : ℤ) = (a .G : ℤ) * (a .H : ℤ)
  /-- (D2). -/
  D2 : (a .B : ℤ) = (2 * (2 * (d.z : ℤ)) ^ (d.B₁ + 1)) * (a .b2 : ℤ) * (a .b2 : ℤ)
  /-- (D6). -/
  D6 : (a .c : ℤ) = 1 + (x : ℤ) * (a .B : ℤ) + (a .g : ℤ)
  /-- (D8) with the slack `lt1`. -/
  D8 : (2 * (d.z : ℤ)) * (QZ a) = (a .e : ℤ) + (2 * (d.z : ℤ)) * (bZ x a) * (a .l : ℤ) + (2 *
      (d.z : ℤ)) * (a .B : ℤ) * (a .c4 : ℤ) + 1 + (a .lt1 : ℤ)
  /-- (D9). -/
  D9 : (a .l : ℤ) = (d.u : ℤ) + (a .t : ℤ) * ((a .B : ℤ) - (2 * (d.z : ℤ)))
  /-- (D10). -/
  D10 : (a .e : ℤ) = (d.y : ℤ) + (a .m : ℤ) * ((a .B : ℤ) - (2 * (d.z : ℤ)))
  /-- (D16) for `S`. -/
  D16S : (a .S : ℤ) = (a .g : ℤ) + (a .l : ℤ) * (QZ a) + (a .e : ℤ) * (a .Q2 : ℤ) + (2 *
      (d.z : ℤ)) * (-2 * (a .c4Q3 : ℤ) * ((d.z : ℤ) * ((a .lam : ℤ) + 1) + (d.z : ℤ) * (QZ a) -
      (a .e : ℤ)) + (a .lamB : ℤ) * (a .Q3 : ℤ) + (a .lamB : ℤ) * (a .Q4 : ℤ))
  /-- (D16) for `T`. -/
  D16T : (a .T : ℤ) = (QZ a) - 1 - ((bZ x a) - 1) * (a .l : ℤ) + ((a .lamB : ℤ) - (2 * (d.z : ℤ)) *
      ((a .lam : ℤ) + 1)) * ((QZ a) + (a .Q2 : ℤ)) + (2 * (d.z : ℤ)) * (((a .B : ℤ) - 2) *
      (a .Q4 : ℤ))
  /-- (D17). -/
  D17 : (a .N : ℤ) = (16 * (d.z : ℤ)) * (a .Q4 : ℤ) * (QZ a)
  /-- (D18). -/
  D18 : (a .R : ℤ) = (a .S : ℤ) * (a .NN : ℤ) - (a .S : ℤ) * (a .N : ℤ) + ((a .T : ℤ) + 1) *
      ((a .NN : ℤ) - 1)
  /-- (D3). -/
  D3 : (a .D₁ : ℤ) = (QZ a) + (a .AC₁ : ℤ) - (a .C₁ : ℤ) * (a .B : ℤ) + ((a .α : ℤ) + 1) *
      (a .X3 : ℤ)
  /-- (D4). -/
  D4 : (a .AC₁ : ℤ) * (a .AC₁ : ℤ) - (a .C₁ : ℤ) * (a .C₁ : ℤ) + 1 = (a .D₁ : ℤ) * (a .D₁ : ℤ)
  /-- (D5). -/
  D5 : (a .C₁ : ℤ) = (d.B₁ : ℤ) + ((a .Δ : ℤ) + 1) * ((AZ a) - 1)
  /-- (D19). -/
  D19 : (a .P : ℤ) = 2 * (a .M : ℤ) * (a .MU : ℤ)
  /-- (D20) with the root `sq`. -/
  D20 : (a .sq : ℤ) * (a .sq : ℤ) = (a .PK : ℤ) * (a .PK : ℤ) - (a .K : ℤ) * (a .K : ℤ) + 1
  /-- (D21) with the slack `lt2`. -/
  D21 : (a .K : ℤ) * (a .K : ℤ) = 4 * ((CZ a) - (a .YK : ℤ)) * ((CZ a) - (a .YK : ℤ)) + 1 +
      (a .lt2 : ℤ)
  /-- (D22). -/
  D22 : (a .K : ℤ) = (a .R : ℤ) + 1 + ((a .h : ℤ) + 1) * ((a .P : ℤ) - 1)
  /-- (D23). -/
  D23 : (a .M : ℤ) = (a .R : ℤ) * (a .Y : ℤ)
  /-- (D26). -/
  D26 : (a .U : ℤ) = (a .NN : ℤ) * ((a .w : ℤ) + 1)
  /-- (D27). -/
  D27 : (a .Y : ℤ) = (a .NN : ℤ) * ((a .s : ℤ) + 1)
  /-- (D30). -/
  D30 : (a .D : ℤ) = (bZ x a) * ((a .w : ℤ) + 1) + (a .AC : ℤ) - 2 * (CZ a) + ((a .γ : ℤ) + 1) *
      (4 * (AZ a) - 5)
  /-- (D31). -/
  D31 : (a .I : ℤ) = (a .D : ℤ) + ((a .o : ℤ) + 1) * (a .F : ℤ)
  /-- (D32). -/
  D32 : (a .D : ℤ) * (a .D : ℤ) = (a .AC : ℤ) * (a .AC : ℤ) - (a .C2 : ℤ) + 1
  /-- (D33). -/
  D33 : (a .E : ℤ) = ((a .i : ℤ) + 1) * (a .C2 : ℤ)
  /-- (D34). -/
  D34 : (a .F : ℤ) * (a .F : ℤ) = (a .AE : ℤ) * (a .AE : ℤ) - (a .E : ℤ) * (a .E : ℤ) + 1
  /-- (D35). -/
  D35 : (a .G : ℤ) = (AZ a) + (a .F2 : ℤ) * (a .F2 : ℤ) - (a .F2 : ℤ) * (AZ a)
  /-- (D36). -/
  D36 : (a .H : ℤ) = 2 * (a .R : ℤ) + 1 + ((a .j : ℤ) + 1) * (CZ a)
  /-- (D37). -/
  D37 : (a .I : ℤ) * (a .I : ℤ) = (a .GH : ℤ) * (a .GH : ℤ) - (a .H : ℤ) * (a .H : ℤ) + 1

private theorem totalDegree_le_two_of_mem_eqns : ∀ q ∈ d.eqns, q.totalDegree ≤ 2 := by
  simp only [eqns, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals deg_le

private theorem eval_eqns_iff (x : ℕ) (a : Var → ℕ) :
    (∀ q ∈ d.eqns, eval (val x a) q = 0) ↔ d.Eqs x a := by
  simp only [eqns, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, map_sub, map_add,
    map_mul, map_one, eval_C, eval_V, eval_Vp, eval_Vx, eval_bP, eval_QP, eval_AP, eval_CP,
    sub_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41, h42, h43, h44, h45, h46⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41, h42, h43, h44, h45, h46⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41, h42, h43, h44, h45, h46⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41, h42, h43, h44, h45, h46⟩

/-- **Jones's polynomial**: the sum of the squares of the `46` equations. -/
noncomputable def jonesPoly : MvPolynomial (Option Var) ℤ := (d.eqns.map (· ^ 2)).sum

/-- **Jones's polynomial has degree at most `4`.** -/
theorem totalDegree_jonesPoly_le : d.jonesPoly.totalDegree ≤ 4 :=
  totalDegree_sum_map_sq_le _ d.totalDegree_le_two_of_mem_eqns

/-- **Jones's polynomial vanishes exactly at the solutions of the degree-`2` system.** -/
theorem eval_jonesPoly_eq_zero_iff (x : ℕ) (a : Var → ℕ) :
    eval (val x a) d.jonesPoly = 0 ↔ d.Eqs x a := by
  rw [← d.eval_eqns_iff, jonesPoly, map_list_sum, List.map_map]
  have : (eval (val x a)) ∘ (· ^ 2) = (· ^ 2) ∘ eval (val x a) := by
    funext q; simp
  rw [this, ← List.map_map, sum_map_sq_eq_zero_iff, List.forall_mem_map]

end Setup

end Mrdp.Jones.UniversalPair
