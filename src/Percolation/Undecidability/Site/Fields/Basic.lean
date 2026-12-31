/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Fields.CondExp
public import Percolation.Undecidability.Site.Fields.Tests

/-!
# Localized tests, their averages, and the tables on them

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

`Setup.Fields` lists the properties of the localized tests `loc J` of a setup and of their averages
`avg`, `avg₀` over one port; `Setup.exists_fields` (`Site/Fields/Average`) constructs them. The
local test `J` is replaced by an increasing function on the inputs that is close to `J` on the exact
pattern of its active ports, lies below their guards and hardly feels the other guards. It depends
only on the active ports and the event of `J`, monotonically in the event (`Fields.loc_mono`), so
the matching bits of two groups against each other agree on the fields (`Fields.m_comm`).

`Fields.m`, `Fields.b` and `Fields.w` are the matching bits, the sign bits and the averaged sign
bits on the display, and `Fields.Facts` the tables of the register read on these fields.
-/

@[expose] public section

open PosetLaws.Tools (rankSign revSign pairWeight IsRanking orderWeight₃ doubleReports doubleWeight)
open BernoulliCube Finset

namespace Percolation.SiteRegister.Setup

/-- `U` is an average of `B` over the port `x`: `B` lives on the guard of `x`, `U` hardly feels it,
and against an increasing function `V` the mean of `B V` is that of `U V` times the probability of
the guard, up to an error that vanishes when `V` does not feel the guard. -/
structure IsAverage (σ : Setup) (x : Port) (B U : (Fin σ.n → Bool) → ℝ) : Prop where
  monotone_left : Monotone B
  left_mem_Icc : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1
  left_le : ∀ ω, B ω ≤ σ.ev (guard x) ω
  monotone : Monotone U
  mem_Icc : ∀ ω, U ω ∈ Set.Icc (0 : ℝ) 1
  cov_le : bernCov σ.p U (σ.ev (guard x)) ≤ σ.t ^ 390
  mul_le : ∀ V, Monotone V →
    bernExp σ.p (σ.ev (guard x)) * bernExp σ.p (fun ω => U ω * V ω) ≤
      bernExp σ.p fun ω => B ω * V ω
  le_mul : ∀ V, Monotone V → bernExp σ.p (fun ω => B ω * V ω) ≤
    bernExp σ.p (σ.ev (guard x)) * bernExp σ.p (fun ω => U ω * V ω) +
      (σ.t ^ 400)⁻¹ * bernCov σ.p V (σ.ev (guard x))

/-- **The localized tests and their averages**. `loc J` replaces the test `J` on its
active ports by an increasing function that does not feel the other guards; `avg x g a` averages the
port `x` out of `loc (signed x g a)`, and `avg₀ x g` out of `loc (centered x g)`. -/
structure Fields (σ : Setup) where
  /-- The localized test. -/
  loc : LocalTest → (Fin σ.n → Bool) → ℝ
  /-- The average of `loc (signed x g a)` over the port `x`. -/
  avg : Port → Fin 4 → Fin 3 → (Fin σ.n → Bool) → ℝ
  /-- The average of `loc (centered x g)` over the port `x`. -/
  avg₀ : Port → Fin 4 → (Fin σ.n → Bool) → ℝ
  loc_isTest : ∀ J, J.Admissible → σ.IsTest J.active (σ.t ^ 900) (loc J)
  loc_le : ∀ J, J.Admissible → ∀ ω, loc J ω ≤ σ.guards J.active ω
  loc_close : ∀ J, J.Admissible → bernExp σ.p (fun ω =>
    σ.ev (activePattern J.active) ω * |loc J ω - σ.ev J.event ω|) ≤ σ.t ^ 900
  loc_mono : ∀ J J', J.active = J'.active → J.event ⊆ J'.event → ∀ ω, loc J ω ≤ loc J' ω
  avg_isTest : ∀ x g a, Opponent x g → σ.IsTest (groupPorts {g}) (σ.t ^ 390) (avg x g a)
  avg₀_isTest : ∀ x g, Opponent x g → σ.IsTest (groupPorts {g}) (σ.t ^ 390) (avg₀ x g)
  avg₀_le_avg : ∀ x g a, Opponent x g → ∀ ω, avg₀ x g ω ≤ avg x g a ω
  avg_isAverage : ∀ x g a, Opponent x g → σ.IsAverage x (loc (.signed x g a)) (avg x g a)
  avg₀_isAverage : ∀ x g, Opponent x g → σ.IsAverage x (loc (.centered x g)) (avg₀ x g)

namespace Fields

variable {σ : Setup} (F : σ.Fields)

/-! ### Matching bits and sign bits on the display -/

/-- `m g g' a`: both groups are displayed and `g` has the sign `a` against `g'`. -/
def m (g g' : Fin 4) (a : Fin 3) (ω : Fin σ.n → Bool) : ℝ :=
  F.loc (.matched g g' a) ω - F.loc (.collapse₂ g g') ω

/-- `b x g a`: the group `g` is displayed and the port `x` has the sign bit `a` against it. -/
def b (x : Port) (g : Fin 4) (a : Fin 3) (ω : Fin σ.n → Bool) : ℝ :=
  F.loc (.signed x g a) ω - F.loc (.centered x g) ω

/-- `w x g a`: the group `g` is displayed, times the chance of the sign bit `a` of `x`. -/
def w (x : Port) (g : Fin 4) (a : Fin 3) (ω : Fin σ.n → Bool) : ℝ :=
  F.avg x g a ω - F.avg₀ x g ω

/-- The product of the ties of all pairs of groups in `T`. -/
def ties (T : Finset (Fin 4)) (ω : Fin σ.n → Bool) : ℝ :=
  ∏ q ∈ (T ×ˢ T).filter (fun q => q.1 < q.2), F.m q.1 q.2 1 ω

variable {J J' : LocalTest} {x : Port} {g g' : Fin 4}

/-- Localized tests have values in `[0, 1]`. -/
theorem loc_mem_Icc (hJ : J.Admissible) (ω : Fin σ.n → Bool) : F.loc J ω ∈ Set.Icc (0 : ℝ) 1 :=
  (F.loc_isTest J hJ).mem_Icc ω

/-- A localized test depends only on its active ports and its event. -/
theorem loc_congr (h : J.active = J'.active) (h' : J.event = J'.event) : F.loc J = F.loc J' :=
  funext fun ω => (F.loc_mono J J' h h'.le ω).antisymm (F.loc_mono J' J h.symm h'.ge ω)

/-- The localized collapse of two groups lies below the localized matching bits. -/
theorem loc_matched (g g' : Fin 4) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.loc (.collapse₂ g g') ω ≤ F.loc (.matched g g' a) ω :=
  F.loc_mono (.collapse₂ g g') (.matched g g' a) rfl Set.subset_union_left ω

/-- The localized centered test lies below the localized sign bits. -/
theorem loc_signed (x : Port) (g : Fin 4) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.loc (.centered x g) ω ≤ F.loc (.signed x g a) ω :=
  F.loc_mono (.centered x g) (.signed x g a) rfl Set.subset_union_left ω

/-- **The matching bits of two groups against each other** agree, with reversed signs. -/
theorem m_comm (h : g ≠ g') (a : Fin 3) : F.m g g' a = F.m g' g (revSign a) := by
  have h₁ : F.loc (.matched g g' a) = F.loc (.matched g' g (revSign a)) := F.loc_congr
    (congrArg groupPorts (pair_comm g g'))
      (congrArg₂ (· ∪ ·) (Set.union_comm (collapse g) (collapse g')) (matching_comm h a))
  have h₂ : F.loc (.collapse₂ g g') = F.loc (.collapse₂ g' g) := F.loc_congr
    (congrArg groupPorts (pair_comm g g')) (Set.union_comm (collapse g) (collapse g'))
  funext ω
  rw [m, m, h₁, h₂]

/-- The matching bits on the display have values in `[0, 1]`. -/
theorem m_mem_Icc (h : g ≠ g') (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.m g g' a ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (F.loc_matched g g' a ω), (sub_le_self _ (F.loc_mem_Icc (J := .collapse₂ g g')
    h ω).1).trans (F.loc_mem_Icc (J := .matched g g' a) h ω).2⟩

/-- The sign bits on the display have values in `[0, 1]`. -/
theorem b_mem_Icc (h : Opponent x g) (a : Fin 3) (ω : Fin σ.n → Bool) :
    F.b x g a ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (F.loc_signed x g a ω), (sub_le_self _ (F.loc_mem_Icc (J := .centered x g)
    h ω).1).trans (F.loc_mem_Icc (J := .signed x g a) h ω).2⟩

/-- A localized test is a test on every pattern that contains its ports. -/
theorem isTest_loc (hJ : J.Admissible) {A : Finset Port} (hA : J.active ⊆ A) :
    σ.IsTest A (σ.t ^ 900) (F.loc J) :=
  (F.loc_isTest J hJ).mono hA le_rfl

/-- The matching bits are Lipschitz tests on every pattern that contains the two groups. -/
theorem isLipTest_m (h : g ≠ g') {A : Finset Port} (hA : groupPorts {g, g'} ⊆ A) (a : Fin 3) :
    σ.IsLipTest A (σ.t ^ 900) 2 (F.m g g' a) :=
  (F.isTest_loc (J := .matched g g' a) h hA).sub (F.isTest_loc (J := .collapse₂ g g') h hA)

/-- The sign bits are Lipschitz tests on every pattern that contains the port and the group. -/
theorem isLipTest_b (h : Opponent x g) {A : Finset Port} (hA : insert x (groupPorts {g}) ⊆ A)
    (a : Fin 3) : σ.IsLipTest A (σ.t ^ 900) 2 (F.b x g a) :=
  (F.isTest_loc (J := .signed x g a) h hA).sub (F.isTest_loc (J := .centered x g) h hA)

/-! ### The tables -/

/-- **The tables on the fields**, with error `e`. -/
structure Facts (e : ℝ) : Prop where
  cov_collapse : ∀ g g', g ≠ g' →
    |σ.covH (F.loc (.collapse₁ g)) (F.loc (.collapse₁ g'))| ≤ e
  collapse_pair : ∀ g g', g ≠ g' → σ.EH (fun ω => |F.loc (.collapse₂ g g') ω -
    (1 - (1 - F.loc (.collapse₁ g) ω) * (1 - F.loc (.collapse₁ g') ω))|) ≤ e
  sum_m : ∀ g g', g ≠ g' →
    σ.EH (fun ω => |∑ a, F.m g g' a ω - (1 - F.loc (.collapse₂ g g') ω)|) ≤ e
  centered_eq : ∀ x g, Opponent x g →
    σ.EH (fun ω => |F.loc (.centered x g) ω - F.loc (.collapse₁ g) ω|) ≤ e
  sum_b : ∀ x g, Opponent x g →
    σ.EH (fun ω => |∑ a, F.b x g a ω - (1 - F.loc (.collapse₁ g) ω)|) ≤ e
  b_mean : ∀ x g a, Opponent x g → |σ.EH (F.b x g a) - σ.s ^ 38 * pairWeight σ.s a| ≤ e
  m_b_left : ∀ x g g' a u, g ≠ g' → Opponent x g → Opponent x g' →
    |σ.EH (fun ω => F.m g g' a ω * F.b x g u ω) - σ.s ^ 76 * ∑ o ∈ univ.filter (fun o =>
      IsRanking o ∧ rankSign (o 1) (o 2) = a ∧ rankSign (o 0) (o 1) = u),
        orderWeight₃ σ.s o| ≤ e
  inconsistent : ∀ x g g' a u v, g ≠ g' → Opponent x g → Opponent x g' →
    (∀ o, IsRanking o → ¬(rankSign (o 1) (o 2) = a ∧ rankSign (o 0) (o 1) = u ∧
      rankSign (o 0) (o 2) = v)) →
    σ.EH (fun ω => F.m g g' a ω * F.b x g u ω * F.b x g' v ω) ≤ e
  double : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    (doubleReports.map fun q => σ.EH fun ω => F.m g g' q.1 ω *
      F.loc (.signed x g q.2.1) ω * F.loc (.signed x g' q.2.2) ω).sum ≤
        σ.t * (σ.s ^ 76 * doubleWeight σ.s + e)
  tie_trans : ∀ g g' g'', g ≠ g' → g' ≠ g'' → g ≠ g'' →
    σ.EH (fun ω => F.m g g' 1 ω * F.m g' g'' 1 ω * (1 - F.m g g'' 1 ω)) ≤ e
  tie_three : ∀ g g' g'', g ≠ g' → g' ≠ g'' → g ≠ g'' →
    |σ.EH (fun ω => F.m g g' 1 ω * F.m g' g'' 1 ω * F.m g g'' 1 ω) - σ.s ^ 116| ≤ e
  clique_le : σ.s ^ 155 - e ≤ σ.EH (F.ties univ)
  tie_port : ∀ x g g', g ≠ g' → Opponent x g → Opponent x g' →
    σ.EH (fun ω => F.m x.1 g 1 ω * F.m x.1 g' 1 ω * F.m g g' 1 ω * (1 - F.b x g 1 ω)) ≤ e

end Fields

end Percolation.SiteRegister.Setup
