/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.WeakOrders
public import Mathlib.Data.ZMod.Defs
public import Percolation.Undecidability.Defs

/-!
# The register of 156 ports for site percolation: definitions

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

**Ports.** A port is a pair of terminals. There are `156` ports `x = (g, c, r)` (`Port`): four
groups `g : Fin 4`, three chunks `c : Fin 3` in every group, and thirteen ports `r : ZMod 13` in
every chunk; so the register has `312` terminals (`RegTerminal`). The chunk `c` belongs to a cyclic
order of the four groups in which `opposite c g` is the group opposite to `g`; the two other groups
are the *opponents* of a port of the chunk `c` of `g` (`Opponent`).

**Tests.** `guard x` is the event that the two terminals of `x` are joined, `link x y` that the
first terminals of `x` and `y` are joined. For a port `x`, an opponent `g` and a sign `a`
(`0`, `1`, `2` for `<`, `=`, `>`) there is one designated port `mate x g a` of `g`, in the chunk of
`x`; `signBit x g a` is the link of `x` to it. `matching g g' a` is the event that all designated
links of sign `a` of `g` against `g'` are present, and `collapse g` the event that in every chunk
of `g` some port is linked to a port of another chunk of `g`. All these events are increasing.

**Patterns.** `activePattern A` is the event that exactly the ports of `A` have their guards on. The
*local tests* (`LocalTest`) are the increasing events that are read on patterns of one or two full
groups, or of a full group and one port.

**Conditions.** `IsRegisterLaw` collects the conditions on a law with
the parameters `s`, `t`: a small error `τ` for the guards and the insensitivity of the local tests,
and an error `η`, relative to the probability of the pattern, for the tables of reports. The
targets of the tables are the probabilities `orderWeight₃ s o` of the weak orders of three
independent uniform names when `s` is the reciprocal of the number of names
(`PosetLaws.Tools.Combinatorics.WeakOrders`).

**The register.** A law in the closure of the laws of increasing readings that satisfies the
conditions with the errors `t ^ precision` and `√t` has `1 / s` near a positive integer
(`exists_nat_of_isRegisterLaw`; the modules in `Site/Fields`, `Site/Tables`, `Site/Ties` and
`Site/Classes` prove it). For every positive integer `k` the law of a site network satisfies the
conditions at `s = 1 / k` (`exists_mem_siteLaws_isRegisterLaw`; the modules in `Site/Network`).
-/

@[expose] public section

open PosetLaws.Tools (rankSign revSign pairWeight IsRanking orderWeight₃ doubleReports doubleWeight)
open Finset
open scoped Percolation.Partitions

namespace Percolation

namespace SiteRegister

/-! ### Ports -/

/-- The `156` ports of a register: the port `(g, c, r)` is the port `r` of the chunk `c` of the
group `g`. -/
abbrev Port : Type :=
  Fin 4 × Fin 3 × ZMod 13

/-- The `312` terminals of a register: two terminals for every port. -/
abbrev RegTerminal : Type :=
  Port × Bool

/-- The group opposite to `g` in the cyclic order of the four groups that belongs to the chunk
`c`. The three cyclic orders are `0123`, `0132` and `0213`. -/
def opposite (c : Fin 3) (g : Fin 4) : Fin 4 :=
  ![![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]] c g

/-- The group `g'` is adjacent to `g` in the cyclic order of the chunk `c`: it is neither `g` nor
opposite to `g`. -/
def Adjacent (c : Fin 3) (g g' : Fin 4) : Prop :=
  g' ≠ g ∧ g' ≠ opposite c g

instance (c : Fin 3) (g g' : Fin 4) : Decidable (Adjacent c g g') := by
  unfold Adjacent; infer_instance

/-- The group `g` is an opponent of the port `x`: it is adjacent to the group of `x` in the cyclic
order of the chunk of `x`. -/
def Opponent (x : Port) (g : Fin 4) : Prop :=
  Adjacent x.2.1 x.1 g

instance (x : Port) (g : Fin 4) : Decidable (Opponent x g) := by
  unfold Opponent; infer_instance

/-- The shift of the designated links of sign `a` between two groups that are adjacent in the
chunk `c`. The four edges of the cyclic order carry alternately the shifts `1, 0, 4` and `2, 0, 7`
of the signs `<`, `=`, `>`. All differences of two shifts of one list, and of two shifts of the
other list, are distinct modulo `13`. -/
def shift (c : Fin 3) (g g' : Fin 4) (a : Fin 3) : ZMod 13 :=
  if g' = opposite (![2, 2, 0] c) g then ![1, 0, 4] a else ![2, 0, 7] a

/-- The port of the group `g` that is designated for the sign `a` of the port `x` against `g`. It
lies in the chunk of `x`. For `x.1 < g` its index is the index of `x` plus the shift of `a`; the
other direction is the reversed designation. -/
def mate (x : Port) (g : Fin 4) (a : Fin 3) : Port :=
  if x.1 < g then (g, x.2.1, x.2.2 + shift x.2.1 x.1 g a)
  else (g, x.2.1, x.2.2 - shift x.2.1 g x.1 (revSign a))

/-- The ports of the groups in `S`. -/
def groupPorts (S : Finset (Fin 4)) : Finset Port :=
  univ.filter fun x => x.1 ∈ S

/-- A port belongs to the ports of `S` if its group belongs to `S`. -/
@[simp]
theorem mem_groupPorts {S : Finset (Fin 4)} {x : Port} : x ∈ groupPorts S ↔ x.1 ∈ S := by
  simp [groupPorts]

/-! ### Tests on partitions of the terminals -/

/-- The guard of the port `x`: its two terminals are joined. -/
def guard (x : Port) : Set (Setoid RegTerminal) :=
  {π | π (x, false) (x, true)}

/-- The link of the ports `x` and `y`: their first terminals are joined. -/
def link (x y : Port) : Set (Setoid RegTerminal) :=
  {π | π (x, false) (y, false)}

/-- The sign bit `a` of the port `x` against the group `g`: `x` is linked to the designated port. -/
def signBit (x : Port) (g : Fin 4) (a : Fin 3) : Set (Setoid RegTerminal) :=
  link x (mate x g a)

/-- The matching bit `a` of the group `g` against the group `g'`: all designated links of sign `a`
are present, in the two chunks in which the groups are adjacent. -/
def matching (g g' : Fin 4) (a : Fin 3) : Set (Setoid RegTerminal) :=
  {π | ∀ x : Port, x.1 = g → Opponent x g' → π ∈ signBit x g' a}

/-- The collapse of the group `g`: in every chunk of `g` some port is linked to a port of another
chunk of `g`. The complement of this event is the *display* of `g`. -/
def collapse (g : Fin 4) : Set (Setoid RegTerminal) :=
  {π | ∀ c : Fin 3, ∃ x y : Port, x.1 = g ∧ x.2.1 = c ∧ y.1 = g ∧ y.2.1 ≠ c ∧ π ∈ link x y}

/-- Exactly the ports of `A` have their guards on. -/
def activePattern (A : Finset Port) : Set (Setoid RegTerminal) :=
  {π | ∀ x : Port, π ∈ guard x ↔ x ∈ A}

/-! ### Reports -/

/-- The designated links of the port `x` to the group `g` report the sign `a` and no other sign. -/
def reports (x : Port) (g : Fin 4) (a : Fin 3) : Set (Setoid RegTerminal) :=
  {π | ∀ b : Fin 3, π ∈ signBit x g b ↔ b = a}

/-- Every designated link of the group `g` to the group `g'` is present exactly when its sign is
`a`. -/
def groupReports (g g' : Fin 4) (a : Fin 3) : Set (Setoid RegTerminal) :=
  {π | ∀ x : Port, x.1 = g → Opponent x g' → π ∈ reports x g' a}

/-- The matching bits of the group `g` against the group `g'` are those of the sign `a`. -/
def matchingReports (g g' : Fin 4) (a : Fin 3) : Set (Setoid RegTerminal) :=
  {π | ∀ b : Fin 3, π ∈ matching g g' b ↔ b = a}

/-- The display of all groups in `S`. -/
def display (S : Finset (Fin 4)) : Set (Setoid RegTerminal) :=
  {π | ∀ g ∈ S, π ∉ collapse g}

/-! ### Local tests -/

/-- The local tests: an active set of ports together with an increasing event that is read on it.

* `collapse₁ g`: the collapse of `g`, on the full group `g`;
* `collapse₂ g g'`: the collapse of `g` or of `g'`, on two full groups;
* `matched g g' a`: the collapse of `g` or of `g'`, or the matching bit `a`, on two full groups;
* `centered x g`: the collapse of `g`, on the full group `g` and the port `x`;
* `signed x g a`: the collapse of `g` or the sign bit `a` of `x`, on the group `g` and `x`. -/
inductive LocalTest
  | collapse₁ (g : Fin 4)
  | collapse₂ (g g' : Fin 4)
  | matched (g g' : Fin 4) (a : Fin 3)
  | centered (x : Port) (g : Fin 4)
  | signed (x : Port) (g : Fin 4) (a : Fin 3)

namespace LocalTest

/-- The tests that are used: two different groups, and a port with one of its opponents. -/
def Admissible : LocalTest → Prop
  | collapse₁ _ => True
  | collapse₂ g g' => g ≠ g'
  | matched g g' _ => g ≠ g'
  | centered x g => Opponent x g
  | signed x g _ => Opponent x g

/-- The active ports of a local test. -/
def active : LocalTest → Finset Port
  | collapse₁ g => groupPorts {g}
  | collapse₂ g g' => groupPorts {g, g'}
  | matched g g' _ => groupPorts {g, g'}
  | centered x g => insert x (groupPorts {g})
  | signed x g _ => insert x (groupPorts {g})

/-- The increasing event of a local test. -/
def event : LocalTest → Set (Setoid RegTerminal)
  | collapse₁ g => collapse g
  | collapse₂ g g' => collapse g ∪ collapse g'
  | matched g g' a => collapse g ∪ collapse g' ∪ matching g g' a
  | centered _ g => collapse g
  | signed x g a => collapse g ∪ signBit x g a

end LocalTest

/-! ### Conditions on a law -/

/-- The conditions on a law `μ` of the partitions of the terminals of a register, with parameters
`s` and `t`, an absolute error `τ` and a relative error `η`.

* `guard_one`, `guard_two`: the guards have probability `t` and pairwise probability `t²`;
* `insensitive`: the local tests do not feel the activation of one further port;
* `one_group`, `one_of_two`, `two_display`: the display of a full group has probability `s ^ 38`,
  alone and beside a second full group, and the displays of two full groups are uncorrelated;
* `two_groups`, `three_groups`, `four_groups`: on the display of full groups the reports are those
  of one uniform name in every group; for four groups only the equality of the names is read;
* `port_one`, `port_two`: the same for one further port and one or both of its opponents;
* `double`: the ten double reports of a port, of the smaller order `t ^ 80`. -/
structure IsRegisterLaw (μ : Setoid RegTerminal → ℝ) (s t τ η : ℝ) : Prop where
  guard_one : ∀ x, |lawProb μ (guard x) - t| ≤ τ
  guard_two : ∀ x y, x ≠ y → |lawProb μ (guard x ∩ guard y) - t ^ 2| ≤ τ
  insensitive : ∀ J : LocalTest, J.Admissible → ∀ y ∉ J.active,
    |t * lawProb μ (activePattern J.active ∩ J.event) -
      (1 - t) * lawProb μ (activePattern (insert y J.active) ∩ J.event)| ≤ τ
  one_group : ∀ g, |lawProb μ (activePattern (groupPorts {g}) ∩ display {g}) -
    t ^ 39 * s ^ 38| ≤ η * t ^ 39
  one_of_two : ∀ g g', g ≠ g' →
    |lawProb μ (activePattern (groupPorts {g, g'}) ∩ display {g}) - t ^ 78 * s ^ 38| ≤ η * t ^ 78
  two_display : ∀ g g', g ≠ g' →
    |lawProb μ (activePattern (groupPorts {g, g'}) ∩ display {g, g'}) - t ^ 78 * s ^ 76| ≤
      η * t ^ 78
  two_groups : ∀ g g', g ≠ g' → ∀ a,
    |lawProb μ (activePattern (groupPorts {g, g'}) ∩ display {g, g'} ∩ groupReports g g' a) -
      t ^ 78 * s ^ 76 * pairWeight s a| ≤ η * t ^ 78
  three_groups : ∀ g : Fin 3 → Fin 4, g.Injective → ∀ o, IsRanking o →
    |lawProb μ (activePattern (groupPorts (univ.image g)) ∩ display (univ.image g) ∩
        {π | ∀ i j, i ≠ j → π ∈ groupReports (g i) (g j) (rankSign (o i) (o j))}) -
      t ^ 117 * s ^ 114 * orderWeight₃ s o| ≤ η * t ^ 117
  four_groups : |lawProb μ (activePattern univ ∩ display univ ∩
      {π | ∀ g g', g ≠ g' → π ∈ groupReports g g' 1}) - t ^ 156 * s ^ 155| ≤ η * t ^ 156
  port_one : ∀ x g, Opponent x g → ∀ a,
    |lawProb μ (activePattern (insert x (groupPorts {g})) ∩ display {g} ∩ reports x g a) -
      t ^ 40 * s ^ 38 * pairWeight s a| ≤ η * t ^ 40
  port_two : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' → ∀ o, IsRanking o →
    |lawProb μ (activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩
        reports x g (rankSign (o 0) (o 1)) ∩ reports x g' (rankSign (o 0) (o 2)) ∩
        matchingReports g g' (rankSign (o 1) (o 2))) -
      t ^ 79 * s ^ 76 * orderWeight₃ s o| ≤ η * t ^ 79
  double : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    |(doubleReports.map fun q =>
        lawProb μ (activePattern (insert x (groupPorts {g, g'})) ∩ display {g, g'} ∩
          matching g g' q.1 ∩ signBit x g q.2.1 ∩ signBit x g' q.2.2)).sum -
      t ^ 80 * s ^ 76 * doubleWeight s| ≤ η * t ^ 80

/-- The exponent of the precise conditions. -/
abbrev precision : ℕ := 2 ^ 20

end SiteRegister

end Percolation
