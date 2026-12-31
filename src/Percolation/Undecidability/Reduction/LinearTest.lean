/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.LinForm
public import Percolation.Undecidability.Reduction.LinearLayout
public import Percolation.Undecidability.Reduction.RegisterCore

/-!
# Equations as inequalities `∑ L² ≥ Z²`, for a class of laws with a register

Let `r` be a register for a class `V` of laws (`RegisterData.IsFor`), let `S` be sizes of squaring
chains (`ChainSizes`), and let `P` be an equation of degree at most `g` in `b` unknowns. The pair
`r.linearTest S n₀ b g P = (L, Z)` consists of a list `L` of linear forms and a linear form `Z` in
the probabilities of connection events. It uses `b` registers, a root and the leaves of the chains,
and all products are read as probabilities of joint events. With `T = x ^ a`, `a = r.scaleExp g`,
the signal `Z` is the reading of `x ^ (a M)`, where `M` is the order of the register, and the forms
of `L` are multiples `h F` of the following forms `F` (`linearForms`):

* the conditions that make the leaves of the chains independent of each other and of the connection
  events of the registers (`meanForm`, `complForm`, `gateForm`, `gateRegForm`), and the condition
  that a position of a chain has the square of the probability of the position before it
  (`squareForm`);
* `N (x + u) - 1` and `x + v - ∏ sᵢ` for two slack leaves `u`, `v` (`scaleForm`, `prodForm`);
* the polynomial `(∏ sᵢ) ^ g P(1 / s₀, …)` (`equationForm`);
* for every register its leak and its rows, a row of the order `m` with the factor `T ^ (M - m)`
  (`leakForm`, `rowForm`).

The multiplier `h` and the number `N` are explicit natural numbers (`penalty`, `scaleFactor`). The
function is executable and primitive recursive (`primrec_linearTest`).
-/

@[expose] public section

open Finset
open PosetLaws

namespace Percolation.RegisterData

variable (r : RegisterData) (S : ChainSizes)

/-! ### Constants -/

/-- The connection events that occur in the rows of the register. -/
def events : List (List (ℕ × ℕ)) :=
  r.rows.flatMap fun q => q.1.map Prod.snd

/-- The sum of the absolute values of all coefficients of the rows of the register. -/
def rowConst : ℕ :=
  (r.rows.map fun q => q.1.coeffSum).sum

/-- The accuracy of the readings of `N` leaves: the number `calibrationConst N`. -/
def _root_.Percolation.ChainSizes.bitConst (N : ℕ) : ℕ :=
  3 * 2 ^ N * (N + 1) ^ 2 + 2 * N

/-- The accuracy of the readings of monomials. -/
def _root_.Percolation.ChainSizes.readConst (S : ChainSizes) (b : ℕ) : ℕ :=
  ChainSizes.bitConst (S.bits b).length +
    (S.bits b).length * (2 ^ (S.Lx + S.Ls) * (1 + ChainSizes.bitConst (S.bits b).length))

/-- The multiplier `h` of the forms. -/
def penalty (b : ℕ) : ℕ :=
  4 * ((1 + S.readConst b) * (1 + r.rowConst))

/-! ### Forms -/

/-- The event that all leaves of the list `J` are joined to the root. -/
def leafEvent (b : ℕ) (J : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  leafPairs r.size b (J.map S.index)

/-- The leaf `(c, p, a)` has the same probability as the first leaf of its position. -/
def meanForm (b : ℕ) (q : ℕ × ℕ × ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [q], 1), (r.leafEvent S b [(q.1, q.2.1, 1)], -1)]

/-- The probability of the companion is complementary. -/
def complForm (b : ℕ) (q : ℕ × ℕ × ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [(q.1, q.2.1, 1)], 1), (r.leafEvent S b [(q.1, q.2.1, 0)], 1), ([], -1)]

/-- The leaf and its companion are complementary jointly with the event `l`. -/
def gateForm (b : ℕ) (q : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ)) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [q] ++ l, 1), (r.leafEvent S b [(q.1, q.2.1, 0)] ++ l, 1), (l, -1)]

/-- The next position of a chain has the square of the probability. -/
def squareForm (b c p : ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [(c, p + 1, 1)], 1), (r.leafEvent S b [(c, p, 1), (c, p, 2)], -1)]

/-- The form `N (x + u) - 1`. -/
def scaleForm (b N : ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [(0, 0, 1)], (N : ℤ)), (r.leafEvent S b [(b + 1, 0, 0)], (N : ℤ)), ([], -1)]

/-- The form `x + v - ∏ sᵢ`. -/
def prodForm (b : ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b [(0, 0, 1)], 1), (r.leafEvent S b [(b + 1, 0, 1)], 1),
    (r.leafEvent S b (S.monoBits b 0 fun _ => 1), -1)]

/-- The reading of the polynomial `(∏ sᵢ) ^ g P(1 / s₀, …, 1 / s_{b - 1})`. -/
def equationForm (b g : ℕ) (P : PolyList ℕ) : LinForm (List (ℕ × ℕ)) :=
  P.map fun m => (r.leafEvent S b (S.monoBits b 0 fun i => g - m.2.count i), m.1)

/-- The leak of the register `i`. -/
def leakForm (n₀ i : ℕ) : LinForm (List (ℕ × ℕ)) :=
  (leakPairs n₀ (r.size * i) r.size).map fun e => ([e], 1)

/-- The reading of a row `q` of the order `q.2` at the register `i`, with the factor
`T ^ (M - q.2)`. -/
def rowForm (b g i : ℕ) (q : RegisterRow × ℕ) : LinForm (List (ℕ × ℕ)) :=
  q.1.map fun m => (r.leafEvent S b (S.monoBits b
    (r.scaleExp g * (r.order - q.2) + r.scaleExp g * m.1.2.2)
      fun j => if j = i then m.1.2.1 else 0) ++ shiftPairs (r.size * i) m.2, m.1.1)

/-- The forms that make the leaves independent. -/
def calibrationForms (b : ℕ) : List (LinForm (List (ℕ × ℕ))) :=
  (S.bits b).flatMap (fun q => [r.meanForm S b q, r.complForm S b q]) ++
    (S.bits b).flatMap (fun q => (S.bits b).flatMap fun q' =>
      if q = q' then [] else [r.gateForm S b q (r.leafEvent S b [q'])]) ++
    (S.bits b).flatMap (fun q => (List.range b).flatMap fun i =>
      r.events.map fun l => r.gateForm S b q (shiftPairs (r.size * i) l)) ++
    (List.range (b + 1)).flatMap fun c => (List.range (S.last c)).map (r.squareForm S b c)

/-- All forms of the test, before the multiplication by the penalty. -/
def linearForms (n₀ b g : ℕ) (P : PolyList ℕ) : List (LinForm (List (ℕ × ℕ))) :=
  r.calibrationForms S b ++
    [r.scaleForm S b (r.scaleFactor g (P.coeffSum + 1)), r.prodForm S b, r.equationForm S b g P] ++
    (List.range b).flatMap fun i => r.leakForm n₀ i :: r.rows.map (r.rowForm S b g i)

/-- The signal, the reading of `x ^ (a M)`. -/
def signalForm (b g : ℕ) : LinForm (List (ℕ × ℕ)) :=
  [(r.leafEvent S b (S.monoBits b (r.scaleExp g * r.order) fun _ => 0), 1)]

/-- **The pair `(L, Z)` of the equation `P = 0`**, in the probabilities of connection events. -/
def linearTest (n₀ b g : ℕ) (P : PolyList ℕ) :
    List (LinForm (List (ℕ × ℕ))) × LinForm (List (ℕ × ℕ)) :=
  ((r.linearForms S n₀ b g P).map (LinForm.smul (r.penalty S b)), r.signalForm S b g)

/-! ### Computability -/

section Primrec

variable {α : Type*} [Primcodable α]

/-- Multiples of linear forms are primitive recursive. -/
@[fun_prop]
theorem _root_.PosetLaws.LinForm.primrec_smul {X : Type*} [Primcodable X] {c : α → ℤ}
    {L : α → LinForm X} (hc : Primrec c) (hL : Primrec L) : Primrec fun x => (L x).smul (c x) :=
  LinForm.primrec₂_smul.comp hc hL

variable {S : α → ChainSizes}

/-- The events of the leaves are primitive recursive. -/
@[fun_prop]
theorem primrec_leafEvent {b : α → ℕ} {J : α → List (ℕ × ℕ × ℕ)} (hS : Primrec S)
    (hb : Primrec b) (hJ : Primrec J) : Primrec fun x => r.leafEvent (S x) (b x) (J x) := by
  unfold leafEvent
  primrec

/-- The forms that make the leaves independent are primitive recursive. -/
@[fun_prop]
theorem primrec_calibrationForms {b : α → ℕ} (hS : Primrec S) (hb : Primrec b) :
    Primrec fun x => r.calibrationForms (S x) (b x) := by
  unfold calibrationForms meanForm complForm gateForm squareForm
  primrec

/-- The forms of a register are primitive recursive. -/
@[fun_prop]
theorem primrec_rowForm {b g i : α → ℕ} {q : α → RegisterRow × ℕ} (hS : Primrec S)
    (hb : Primrec b) (hg : Primrec g) (hi : Primrec i) (hq : Primrec q) :
    Primrec fun x => r.rowForm (S x) (b x) (g x) (i x) (q x) := by
  unfold rowForm scaleExp
  primrec

/-- **The pair of an equation is primitive recursive** in all data. -/
@[fun_prop]
theorem primrec_linearTest {n₀ b g : α → ℕ} {P : α → PolyList ℕ} (hS : Primrec S)
    (hn₀ : Primrec n₀) (hb : Primrec b) (hg : Primrec g) (hP : Primrec P) :
    Primrec fun x => r.linearTest (S x) (n₀ x) (b x) (g x) (P x) := by
  unfold linearTest linearForms scaleForm prodForm equationForm leakForm signalForm scaleFactor
    zeroConst errorConst scaleExp penalty ChainSizes.readConst ChainSizes.bitConst
  primrec

end Primrec

end Percolation.RegisterData
