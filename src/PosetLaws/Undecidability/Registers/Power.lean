/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.QuadSystem
public import Mathlib.NumberTheory.PellMatiyasevic
public import Mathlib.Tactic.IntervalCases

/-!
# The power gadget

The power gadget (GUIDE.md §6.3): `a ^ k = m` with `a, k ≥ 1` as a system of quadratic equations
in `42` natural unknowns with `29` quadratic term occurrences.

The local unknowns `0, 1, 2` are `a, k, m`. The certificate is Matiyasevich's: `a ^ k = m` iff
the Pell solution `(x, y)` of index `k` at a base `A > a` satisfies a congruence modulo a large
`t` (`Pell.eq_pow_of_pell`), and `(x, y)` has index `k` iff a system of Pell equations and
congruences in further unknowns has a solution (`Pell.matiyasevic`). Each congruence becomes one
linear equation in two quotients, each Pell equation `x² - (A² - 1) y² = 1` the quadratic
equation `x x + Y = A₂ Y + 1` with the squares `Y = y y` and `A₂ = A A` as unknowns, and each
strict or weak inequality a slack.

Statement: `powSys_holdsAt`.
-/

@[expose] public section

open Finset

namespace PosetLaws.Undecidability

/-- The power gadget. Local unknowns: `0 a` (base), `1 k` (exponent), `2 m` (value),
`3 a'` (`a = a' + 1`), `4 k'` (`k = k' + 1`), `5 w`, `6 A` (the Pell base), `7 A'` (`A = a + A'`),
`8 A₂ = A A`, `9 t` (modulus), `10 z`, `11 x`, `12 y` (the Pell pair of index `k` at `A`),
`13 Y = y y`, `14, 15` quotients, `16` slack of `m < t`, `17, 18` slacks of `a ≤ w`, `k ≤ w`,
`19 W = w w`, `20 P = w z`, `21 P₂ = P P`, `22` slack of `2 ≤ A`, `23` slack of `k ≤ y`,
`24 u`, `25 v`, `26 V = v v`, `27 s`, `28 τ`, `29 β` (the second base), `30 β₂ = β β`,
`31 T = τ τ`, `32` slack of `2 ≤ β`, `33–35` quotients, `36 v'` (`v = v' + 1`),
`37–41` quotients. -/
def powSys : QuadSystem :=
  [ -- a = a' + 1
    ([], [(1, 0), (-1, 3)], -1),
    -- k = k' + 1
    ([], [(1, 1), (-1, 4)], -1),
    -- A = a + A'
    ([], [(1, 6), (-1, 0), (-1, 7)], 0),
    -- A₂ = A A
    ([(-1, 6, 6)], [(1, 8)], 0),
    -- Y = y y
    ([(-1, 12, 12)], [(1, 13)], 0),
    -- x + t q₁₄ = y A' + m + t q₁₅
    ([(1, 9, 14), (-1, 12, 7), (-1, 9, 15)], [(1, 11), (-1, 2)], 0),
    -- 2 A a = t + a a + 1
    ([(2, 6, 0), (-1, 0, 0)], [(-1, 9)], -1),
    -- m + s₁₆ + 1 = t
    ([], [(1, 2), (1, 16), (-1, 9)], 1),
    -- a + s₁₇ = w
    ([], [(1, 0), (1, 17), (-1, 5)], 0),
    -- k + s₁₈ = w
    ([], [(1, 1), (1, 18), (-1, 5)], 0),
    -- W = w w
    ([(-1, 5, 5)], [(1, 19)], 0),
    -- P = w z
    ([(-1, 5, 10)], [(1, 20)], 0),
    -- P₂ = P P
    ([(-1, 20, 20)], [(1, 21)], 0),
    -- A₂ = W P₂ + 2 w P₂ + 1
    ([(-1, 19, 21), (-2, 5, 21)], [(1, 8)], -1),
    -- A = s₂₂ + 2
    ([], [(1, 6), (-1, 22)], -2),
    -- k + s₂₃ = y
    ([], [(1, 1), (1, 23), (-1, 12)], 0),
    -- x x + Y = A₂ Y + 1
    ([(1, 11, 11), (-1, 8, 13)], [(1, 13)], -1),
    -- V = v v
    ([(-1, 25, 25)], [(1, 26)], 0),
    -- u u + V = A₂ V + 1
    ([(1, 24, 24), (-1, 8, 26)], [(1, 26)], -1),
    -- β₂ = β β
    ([(-1, 29, 29)], [(1, 30)], 0),
    -- T = τ τ
    ([(-1, 28, 28)], [(1, 31)], 0),
    -- s s + T = β₂ T + 1
    ([(1, 27, 27), (-1, 30, 31)], [(1, 31)], -1),
    -- β = s₃₂ + 2
    ([], [(1, 29), (-1, 32)], -2),
    -- β = 1 + 4 y q₃₃
    ([(-4, 12, 33)], [(1, 29)], -1),
    -- β + u q₃₄ = A + u q₃₅
    ([(1, 24, 34), (-1, 24, 35)], [(1, 29), (-1, 6)], 0),
    -- v = v' + 1
    ([], [(1, 25), (-1, 36)], -1),
    -- v = Y q₃₇
    ([(-1, 13, 37)], [(1, 25)], 0),
    -- s + u q₃₈ = x + u q₃₉
    ([(1, 24, 38), (-1, 24, 39)], [(1, 27), (-1, 11)], 0),
    -- τ + 4 y q₄₀ = k + 4 y q₄₁
    ([(4, 12, 40), (-4, 12, 41)], [(1, 28), (-1, 1)], 0) ]

/-- The equations of the power gadget at `v`, in natural numbers. -/
@[mk_iff] structure PowEqs (v : ℕ → ℕ) : Prop where
  base : v 0 = v 3 + 1
  exp : v 1 = v 4 + 1
  shift : v 6 = v 0 + v 7
  sqA : v 8 = v 6 * v 6
  sqY : v 13 = v 12 * v 12
  cong : v 11 + v 9 * v 14 = v 12 * v 7 + v 2 + v 9 * v 15
  modulus : 2 * v 6 * v 0 = v 9 + v 0 * v 0 + 1
  lt_mod : v 2 + v 16 + 1 = v 9
  base_le : v 0 + v 17 = v 5
  exp_le : v 1 + v 18 = v 5
  sqW : v 19 = v 5 * v 5
  prodP : v 20 = v 5 * v 10
  sqP : v 21 = v 20 * v 20
  pellA : v 8 = v 19 * v 21 + 2 * v 5 * v 21 + 1
  two_le_A : v 6 = v 22 + 2
  exp_le_y : v 1 + v 23 = v 12
  pellX : v 11 * v 11 + v 13 = v 8 * v 13 + 1
  sqV : v 26 = v 25 * v 25
  pellU : v 24 * v 24 + v 26 = v 8 * v 26 + 1
  sqB : v 30 = v 29 * v 29
  sqT : v 31 = v 28 * v 28
  pellS : v 27 * v 27 + v 31 = v 30 * v 31 + 1
  two_le_B : v 29 = v 32 + 2
  congB1 : v 29 = 1 + 4 * v 12 * v 33
  congBA : v 29 + v 24 * v 34 = v 6 + v 24 * v 35
  pos_v : v 25 = v 36 + 1
  dvd_v : v 25 = v 13 * v 37
  congSX : v 27 + v 24 * v 38 = v 11 + v 24 * v 39
  congTK : v 28 + 4 * v 12 * v 40 = v 1 + 4 * v 12 * v 41

theorem powSys_varsLT : powSys.VarsLT 42 := by
  decide

theorem powSys_products : powSys.products = 29 := by
  rfl

theorem holds_powSys_iff (v : ℕ → ℕ) : powSys.Holds v ↔ PowEqs v := by
  rw [powEqs_iff]
  simp only [QuadSystem.Holds, powSys, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, QuadEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  repeat' refine and_congr ?_ ?_
  all_goals exact eq_zero_iff_of_eq_natCast_sub (by push_cast; ring)

/-- A congruence from `a + n q = a' + n q'`: `a ≡ a' [MOD n]`. -/
theorem powEqs_modEq {a a' n q q' : ℕ} (h : a + n * q = a' + n * q') : a ≡ a' [MOD n] := by
  unfold Nat.ModEq
  rw [← Nat.add_mul_mod_self_left a n q, h, Nat.add_mul_mod_self_left]

/-- A congruence with explicit quotients: `x + n (x' / n) = x' + n (x / n)`. -/
theorem powEqs_quot {x x' n : ℕ} (h : x ≡ x' [MOD n]) :
    x + n * (x' / n) = x' + n * (x / n) := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.div_add_mod x' n
  unfold Nat.ModEq at h
  omega

/-- The Pell equation `X X - (A2 - 1) Y Y = 1`, written as `X X + Y Y = A2 (Y Y) + 1`. -/
theorem powEqs_pell_iff {X A2 Y : ℕ} (hA2 : 1 ≤ A2) :
    X * X - (A2 - 1) * Y * Y = 1 ↔ X * X + Y * Y = A2 * (Y * Y) + 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, A2 = p + 1 := ⟨A2 - 1, by omega⟩
  have e : (p + 1) * (Y * Y) = p * Y * Y + Y * Y := by ring
  rw [Nat.add_sub_cancel, e]
  omega

/-- Soundness of the power gadget. -/
theorem pow_of_powEqs {v : ℕ → ℕ} (h : PowEqs v) :
    0 < v 0 ∧ 0 < v 1 ∧ v 0 ^ v 1 = v 2 := by
  have hb := h.base
  have he := h.exp
  have hA : 1 < v 6 := by have := h.two_le_A; omega
  have hky : v 1 ≤ v 12 := by have := h.exp_le_y; omega
  have hB : 1 < v 29 := by have := h.two_le_B; omega
  have hAA : 1 ≤ v 6 * v 6 := Nat.mul_pos (by omega) (by omega)
  have hBB : 1 ≤ v 29 * v 29 := Nat.mul_pos (by omega) (by omega)
  have hX : v 11 * v 11 - (v 6 * v 6 - 1) * v 12 * v 12 = 1 :=
    (powEqs_pell_iff hAA).2 (by rw [← h.sqY, ← h.sqA]; exact h.pellX)
  have hU : v 24 * v 24 - (v 6 * v 6 - 1) * v 25 * v 25 = 1 :=
    (powEqs_pell_iff hAA).2 (by rw [← h.sqV, ← h.sqA]; exact h.pellU)
  have hS : v 27 * v 27 - (v 29 * v 29 - 1) * v 28 * v 28 = 1 :=
    (powEqs_pell_iff hBB).2 (by rw [← h.sqT, ← h.sqB]; exact h.pellS)
  have hcongB : v 29 ≡ 1 [MOD 4 * v 12] := by
    unfold Nat.ModEq
    rw [h.congB1, Nat.add_mul_mod_self_left]
  have hpe : ∃ a1 : 1 < v 6, Pell.xn a1 (v 1) = v 11 ∧ Pell.yn a1 (v 1) = v 12 :=
    Pell.matiyasevic.2 ⟨hA, hky, Or.inr ⟨v 24, v 25, v 27, v 28, v 29, hX, hU, hS, hB, hcongB,
      powEqs_modEq h.congBA, by have := h.pos_v; omega, ⟨v 37, by rw [h.dvd_v, h.sqY]⟩,
      powEqs_modEq h.congSX, powEqs_modEq h.congTK⟩⟩
  obtain ⟨a1, hx, hy⟩ := hpe
  have hAa : v 6 - v 0 = v 7 := by have := h.shift; omega
  have hcong : v 11 ≡ v 12 * (v 6 - v 0) + v 2 [MOD v 9] := by
    rw [hAa]
    exact powEqs_modEq h.cong
  have key : v 6 * v 6 = 1 + (v 5 * v 5 + 2 * v 5) * (v 5 * v 10) * (v 5 * v 10) := by
    rw [← h.sqA, h.pellA, h.sqW, h.sqP, h.prodP]
    ring
  have e : (v 5 + 1) * (v 5 + 1) - 1 = v 5 * v 5 + 2 * v 5 :=
    Nat.sub_eq_of_eq_add (by ring)
  refine ⟨by omega, by omega, ?_⟩
  refine Pell.eq_pow_of_pell.2 (Or.inr ⟨by omega, Or.inr ⟨by omega, v 5, v 6, v 9, v 10, a1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩)
  · rw [hx, hy]
    exact hcong
  · exact h.modulus.trans (by ring)
  · have := h.lt_mod
    omega
  · have := h.base_le
    omega
  · have := h.exp_le
    omega
  · rw [e]
    exact Nat.sub_eq_of_eq_add key

/-- Completeness of the power gadget. -/
theorem exists_powEqs {a k m : ℕ} (ha : 0 < a) (hk : 0 < k) (hm : a ^ k = m) :
    ∃ v : ℕ → ℕ, v 0 = a ∧ v 1 = k ∧ v 2 = m ∧ PowEqs v := by
  rcases Pell.eq_pow_of_pell.1 hm with h | ⟨_, h | ⟨_, w, A, t, z, a1, hcong, h2, hmt, haw, hkw,
    hpell⟩⟩
  · exact absurd h.1 hk.ne'
  · exact absurd h.1 ha.ne'
  obtain ⟨hA1, hky, hdisj⟩ := (Pell.matiyasevic (a := A) (k := k)
    (x := Pell.xn a1 k) (y := Pell.yn a1 k)).1 ⟨a1, rfl, rfl⟩
  generalize Pell.xn a1 k = x at hcong hdisj
  generalize Pell.yn a1 k = y at hcong hdisj hky
  rcases hdisj with ⟨_, hy0⟩ | ⟨u, vv, s, tau, beta, e1, e2, e3, hβ, hcβ, hcβA, hv0,
    hdv, hsx, hTK⟩
  · omega
  have hq : (w + 1) * (w + 1) - 1 = w * w + 2 * w := Nat.sub_eq_of_eq_add (by ring)
  rw [hq] at hpell
  have hpell' : A * A = (w * w + 2 * w) * (w * z) * (w * z) + 1 := by omega
  have hzw : 0 < w * z := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h4 : 2 * 2 ≤ A * A := Nat.mul_le_mul hA1 hA1
    rw [h0] at hpell'
    omega
  have haA : a ≤ A := by
    by_contra! hlt
    have hR : w * w + 2 * w ≤ (w * w + 2 * w) * (w * z) * (w * z) :=
      le_trans (Nat.le_mul_of_pos_right _ hzw) (Nat.le_mul_of_pos_right _ hzw)
    have h6 : A * A ≤ a * a := Nat.mul_le_mul hlt.le hlt.le
    have h7 : a * a ≤ w * w := Nat.mul_le_mul haw haw
    omega
  have hAA1 : 1 ≤ A * A := Nat.mul_pos (by omega) (by omega)
  have hbb1 : 1 ≤ beta * beta := Nat.mul_pos (by omega) (by omega)
  refine ⟨fun i => [a, k, m, a - 1, k - 1, w, A, A - a, A * A, t, z, x, y, y * y,
    (y * (A - a) + m) / t, x / t, t - m - 1, w - a, w - k, w * w, w * z, w * z * (w * z),
    A - 2, y - k, u, vv, vv * vv, s, tau, beta, beta * beta, tau * tau, beta - 2,
    beta / (4 * y), A / u, beta / u, vv - 1, vv / (y * y), x / u, s / u, k / (4 * y),
    tau / (4 * y)].getD i 0, rfl, rfl, rfl, ?_⟩
  constructor
  all_goals simp only [List.getD_cons_succ, List.getD_cons_zero]
  all_goals try omega
  · exact powEqs_quot hcong
  · rw [hpell']
    ring
  · exact (powEqs_pell_iff hAA1).1 e1
  · exact (powEqs_pell_iff hAA1).1 e2
  · exact (powEqs_pell_iff hbb1).1 e3
  · have h4 : 1 < 4 * y := by omega
    unfold Nat.ModEq at hcβ
    rw [Nat.mod_eq_of_lt h4] at hcβ
    have := Nat.mod_add_div beta (4 * y)
    omega
  · exact powEqs_quot hcβA
  · exact (Nat.mul_div_cancel' hdv).symm
  · exact powEqs_quot hsx
  · exact powEqs_quot hTK

/-- **The power gadget**: it holds at `(a, k, m)` exactly when `a, k ≥ 1` and `a ^ k = m`. -/
theorem powSys_holdsAt (a k m : ℕ) :
    powSys.HoldsAt [a, k, m] ↔ 0 < a ∧ 0 < k ∧ a ^ k = m := by
  constructor
  · rintro ⟨y, hy⟩
    simpa [QuadSystem.localVal] using pow_of_powEqs ((holds_powSys_iff _).1 hy)
  · rintro ⟨ha, hk, hm⟩
    obtain ⟨v, h0, h1, h2, hv⟩ := exists_powEqs ha hk hm
    have hloc : QuadSystem.localVal [a, k, m] v = v := by
      funext i
      unfold QuadSystem.localVal
      split_ifs with hi
      · have hi' : i < 3 := hi
        interval_cases i <;> simp [h0, h1, h2]
      · rfl
    refine ⟨v, (holds_powSys_iff _).2 ?_⟩
    rwa [hloc]

end PosetLaws.Undecidability
