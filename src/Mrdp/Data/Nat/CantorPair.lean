/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Init
public import Mathlib.Computability.Primrec.List
public import Mathlib.NumberTheory.Dioph

/-!
# Cantor's pairing function

`Nat.cantorPair a b = (a + b) * (a + b + 1) / 2 + b` is Cantor's pairing function, the bijection
`ℕ × ℕ → ℕ` that enumerates the pairs diagonal by diagonal. Mathlib's `Nat.pair` is a different
pairing (Szudzik's: `Nat.pair 0 1 = 1`, while `Nat.cantorPair 0 1 = 2`). Cantor's pairing is the
one used by J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), 549–571;
unlike `Nat.pair`, its graph is given by one polynomial equation,
`2 * cantorPair a b = (a + b) * (a + b + 1) + 2 * b`.

## Main declarations

* `Nat.cantorUnpair`: the inverse, through the diagonal index `⌊(√(8n+1) - 1) / 2⌋`;
* `Nat.cantorPairEquiv : ℕ × ℕ ≃ ℕ`;
* `Nat.two_mul_cantorPair`, `Nat.eq_cantorPair_iff`: the polynomial equation of the graph;
* `Nat.left_le_cantorPair`, `Nat.right_le_cantorPair`, `Nat.cantorPair_le_cantorPair`,
  `Nat.cantorPair_lt_cantorPair_left`, `Nat.cantorPair_lt_cantorPair_right`;
* `Primrec₂.cantorPair`, `Primrec.cantorUnpair`;
* `Dioph.cantorPair_dioph`: the graph is Diophantine.
-/

@[expose] public section

namespace Nat

/-- **Cantor's pairing function**, `⟨a, b⟩ = (a + b) * (a + b + 1) / 2 + b`. -/
def cantorPair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

/-- The polynomial identity of Cantor's pairing: `2 ⟨a, b⟩ = (a + b)(a + b + 1) + 2b`. -/
theorem two_mul_cantorPair (a b : ℕ) :
    2 * cantorPair a b = (a + b) * (a + b + 1) + 2 * b := by
  have h := Nat.div_mul_cancel (Nat.even_mul_succ_self (a + b)).two_dvd
  rw [cantorPair]
  omega

/-- The graph of Cantor's pairing is the solution set of one polynomial equation. -/
theorem eq_cantorPair_iff {n a b : ℕ} :
    n = cantorPair a b ↔ 2 * n = (a + b) * (a + b + 1) + 2 * b := by
  rw [← two_mul_cantorPair]
  omega

/-- `8 · s(s+1)/2 + 1 = (2s + 1)²`. -/
private theorem eight_mul_tri_add_one (s : ℕ) : 8 * (s * (s + 1) / 2) + 1 = (2 * s + 1) ^ 2 := by
  have h := Nat.div_mul_cancel (Nat.even_mul_succ_self s).two_dvd
  have : (2 * s + 1) ^ 2 = 4 * (s * (s + 1)) + 1 := by ring
  omega

/-- The diagonal of `n` in Cantor's enumeration: the largest `s` with `s(s+1)/2 ≤ n`. -/
private theorem tri_le_and_lt (n : ℕ) :
    (sqrt (8 * n + 1) - 1) / 2 * ((sqrt (8 * n + 1) - 1) / 2 + 1) / 2 ≤ n ∧
      n < (sqrt (8 * n + 1) - 1) / 2 * ((sqrt (8 * n + 1) - 1) / 2 + 1) / 2 +
        (sqrt (8 * n + 1) - 1) / 2 + 1 := by
  set r := sqrt (8 * n + 1)
  set s := (r - 1) / 2
  have h1 : r * r ≤ 8 * n + 1 := Nat.sqrt_le _
  have h2 : 8 * n + 1 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hr : 1 ≤ r := Nat.le_sqrt.2 (by omega)
  have hs1 : 2 * s + 1 ≤ r := by omega
  have hs2 : r ≤ 2 * s + 2 := by omega
  have e := eight_mul_tri_add_one s
  constructor
  · have : (2 * s + 1) * (2 * s + 1) ≤ r * r := Nat.mul_le_mul hs1 hs1
    nlinarith
  · have : (r + 1) * (r + 1) ≤ (2 * s + 3) * (2 * s + 3) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- The diagonal index is determined by the bounds `s(s+1)/2 ≤ n < s(s+1)/2 + s + 1`. -/
private theorem diag_eq {n s : ℕ} (h1 : s * (s + 1) / 2 ≤ n)
    (h2 : n < s * (s + 1) / 2 + s + 1) :
    (sqrt (8 * n + 1) - 1) / 2 = s := by
  have e := eight_mul_tri_add_one s
  have hl : 2 * s + 1 ≤ sqrt (8 * n + 1) := Nat.le_sqrt.2 (by nlinarith)
  have hu : sqrt (8 * n + 1) < 2 * s + 3 := Nat.sqrt_lt.2 (by nlinarith)
  omega

/-- The inverse of Cantor's pairing: `n` lies on the diagonal `s = ⌊(√(8n+1) - 1) / 2⌋`, at
position `b = n - s(s+1)/2`, and `n = ⟨s - b, b⟩`. -/
def cantorUnpair (n : ℕ) : ℕ × ℕ :=
  let s := (sqrt (8 * n + 1) - 1) / 2
  (s - (n - s * (s + 1) / 2), n - s * (s + 1) / 2)

/-- `cantorUnpair` is a left inverse of Cantor's pairing. -/
@[simp]
theorem cantorUnpair_cantorPair (a b : ℕ) : cantorUnpair (cantorPair a b) = (a, b) := by
  have hs : (sqrt (8 * cantorPair a b + 1) - 1) / 2 = a + b :=
    diag_eq (by rw [cantorPair]; omega) (by rw [cantorPair]; omega)
  simp only [cantorUnpair, hs, Prod.mk.injEq]
  rw [cantorPair]
  omega

/-- `cantorUnpair` is a right inverse of Cantor's pairing. -/
@[simp]
theorem cantorPair_cantorUnpair (n : ℕ) :
    cantorPair (cantorUnpair n).1 (cantorUnpair n).2 = n := by
  obtain ⟨h1, h2⟩ := tri_le_and_lt n
  simp only [cantorUnpair, cantorPair]
  set s := (sqrt (8 * n + 1) - 1) / 2
  have : s - (n - s * (s + 1) / 2) + (n - s * (s + 1) / 2) = s := by omega
  rw [this]
  omega

/-- Cantor's pairing as an equivalence `ℕ × ℕ ≃ ℕ`. -/
@[simps]
def cantorPairEquiv : ℕ × ℕ ≃ ℕ where
  toFun p := cantorPair p.1 p.2
  invFun := cantorUnpair
  left_inv p := cantorUnpair_cantorPair p.1 p.2
  right_inv := cantorPair_cantorUnpair

/-- Cantor's pairing is injective, as an `iff`. -/
theorem cantorPair_eq_cantorPair {a b c d : ℕ} :
    cantorPair a b = cantorPair c d ↔ a = c ∧ b = d :=
  ⟨fun h => by simpa using congrArg cantorUnpair h, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

/-- Cantor's pairing is injective in both arguments jointly. -/
theorem cantorPair_injective : Function.Injective2 cantorPair := fun _ _ _ _ h =>
  cantorPair_eq_cantorPair.1 h

/-- The first component is at most the pair. -/
theorem left_le_cantorPair (a b : ℕ) : a ≤ cantorPair a b := by
  have := two_mul_cantorPair a b
  nlinarith

/-- The second component is at most the pair. -/
theorem right_le_cantorPair (a b : ℕ) : b ≤ cantorPair a b := by
  rw [cantorPair]
  omega

/-- Cantor's pairing is monotone in both arguments. -/
theorem cantorPair_le_cantorPair {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    cantorPair a₁ b₁ ≤ cantorPair a₂ b₂ := by
  have h₁ := two_mul_cantorPair a₁ b₁
  have h₂ := two_mul_cantorPair a₂ b₂
  have : (a₁ + b₁) * (a₁ + b₁ + 1) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Cantor's pairing is strictly increasing in its first argument. -/
theorem cantorPair_lt_cantorPair_left {a₁ a₂ : ℕ} (b : ℕ) (h : a₁ < a₂) :
    cantorPair a₁ b < cantorPair a₂ b := by
  have h₁ := two_mul_cantorPair a₁ b
  have h₂ := two_mul_cantorPair a₂ b
  have : (a₁ + b) * (a₁ + b + 1) < (a₂ + b) * (a₂ + b + 1) :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Cantor's pairing is strictly increasing in its second argument. -/
theorem cantorPair_lt_cantorPair_right (a : ℕ) {b₁ b₂ : ℕ} (h : b₁ < b₂) :
    cantorPair a b₁ < cantorPair a b₂ := by
  have h₁ := two_mul_cantorPair a b₁
  have h₂ := two_mul_cantorPair a b₂
  have : (a + b₁) * (a + b₁ + 1) ≤ (a + b₂) * (a + b₂ + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `⟨0, 0⟩ = 0`. -/
@[simp]
theorem cantorPair_zero_zero : cantorPair 0 0 = 0 := rfl

end Nat

namespace Primrec₂

/-- Cantor's pairing function is primitive recursive. -/
theorem cantorPair : Primrec₂ Nat.cantorPair := by
  unfold Nat.cantorPair
  have hs : Primrec₂ fun a b : ℕ => a + b := Primrec.nat_add
  exact Primrec.nat_add.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp hs
    (Primrec.nat_add.comp hs (const 1))) (const 2)) Primrec.snd

end Primrec₂

namespace Primrec

/-- The inverse of Cantor's pairing function is primitive recursive. -/
theorem cantorUnpair : Primrec Nat.cantorUnpair := by
  unfold Nat.cantorUnpair
  have hs : Primrec fun n : ℕ => (Nat.sqrt (8 * n + 1) - 1) / 2 :=
    nat_div.comp (nat_sub.comp (nat_sqrt.comp (nat_add.comp (nat_mul.comp (const 8) .id)
      (const 1))) (const 1)) (const 2)
  have hb : Primrec fun n : ℕ =>
      n - (Nat.sqrt (8 * n + 1) - 1) / 2 * ((Nat.sqrt (8 * n + 1) - 1) / 2 + 1) / 2 :=
    nat_sub.comp .id (nat_div.comp (nat_mul.comp hs (nat_add.comp hs (const 1))) (const 2))
  exact Primrec.pair (nat_sub.comp hs hb) hb

end Primrec

namespace Dioph

variable {α : Type} {f g : (α → ℕ) → ℕ}

/-- Cantor's pairing of two Diophantine functions is Diophantine. In particular (with
`f`, `g` projections) the graph `{(n, a, b) | n = ⟨a, b⟩}` of Cantor's pairing is Diophantine. -/
theorem cantorPair_dioph (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.cantorPair (f v) (g v) :=
  add_dioph (div_dioph (mul_dioph (add_dioph df dg) (add_dioph (add_dioph df dg)
    (const_dioph 1))) (const_dioph 2)) dg

end Dioph
