/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import PosetLaws.Syntax.LinForm
public import Mrdp.Jones.FourteenUnknowns
public import Mrdp.Jones.UniversalPair
public import Mrdp.NumberTheory.Dioph.Representation
public import Percolation.Undecidability.Defs

/-!
# From equations to undecidability

An *equation* is an integer polynomial `P` in the unknowns `0, …, b - 1`, given as syntax. It is
solvable, `PolyList.HasPosRoot P`, if `P` has a zero in positive integers. This file contains the
last step of all undecidability theorems of the form "here is an algorithm that turns an equation
into an instance, and the instance is bad exactly if the equation is solvable".

* `exists_equationsUniversal_nine`: for some number `g`, every computably enumerable set is
  described by a computable family of equations of degree at most `g` in nine unknowns.
* `equationsUniversal_of_isUniversalPair`: the same for every universal pair, for instance for the
  degree `4` and `58` unknowns (`equationsUniversal_fiftyEight`) and for the degree `226572` and
  fourteen unknowns (`equationsUniversal_fourteen`).
* `EquationsUniversal.exists_program`: every program as an equation.
* `IsEquationReduction b g F S V`: the instance `F P` of an equation `P` of degree at most `g` in
  `b` unknowns has the property `S` (the bounds of the class of instances), and it has the property
  `V` ("violated") exactly if `P` is solvable.
* `IsEquationReduction.exists_reduction`, `IsEquationReduction.complete`: if these equations
  describe all computably enumerable sets, then every computably enumerable set reduces to the
  violated instances, the instances that are not violated are not computably enumerable, and no
  algorithm recognizes them.
* `IsEquationReduction.exists_program`: every program `c` becomes an instance that is violated
  exactly if `c` halts.
* `EquationsUniversal.exists_quadratic_reduction`: the form of a reduction to pairs `(L, Z)` of
  linear forms that `quadratic_of_reduction` needs.
-/

@[expose] public section

open Nat.Partrec (Code)
open PosetLaws

namespace Percolation

/-! ### Equations for computably enumerable sets -/

/-- The equations of degree at most `g` in `b` unknowns describe all computably enumerable sets: for
every such set `W` of numbers there is a computable family of these equations, such that the
equation number `j` is solvable exactly if `j ∈ W`. -/
def EquationsUniversal (b g : ℕ) : Prop :=
  ∀ W : ℕ → Prop, REPred W → ∃ P : ℕ → PolyList ℕ, Computable P ∧
    (∀ j, (P j).UsesOnly {i | i < b} ∧ (P j).degree ≤ g) ∧ ∀ j, W j ↔ (P j).HasPosRoot

/-- A larger degree is enough, too. -/
theorem EquationsUniversal.mono {b g g' : ℕ} (h : EquationsUniversal b g) (hg : g ≤ g') :
    EquationsUniversal b g' := fun W hW => by
  obtain ⟨P, hP, hPj, hW⟩ := h W hW
  exact ⟨P, hP, fun j => (hPj j).imp_right hg.trans', hW⟩

/-- **Nine unknowns** (Jones): for some degree `g` the equations of degree at most `g` in nine
unknowns describe all computably enumerable sets. -/
theorem exists_equationsUniversal_nine : ∃ g : ℕ, EquationsUniversal 9 g := by
  obtain ⟨Q, hQ, ⟨g, hg⟩, h⟩ := exists_primrec_haltSet_iff_hasPosRoot
  refine ⟨g, fun W hW => ?_⟩
  obtain ⟨f, hf, hfW⟩ := hW.manyOneReducible_haltSet
  exact ⟨fun j => Q (f j), hQ.to_comp.comp hf, fun j => hg _, fun j => (hfW j).trans (h _)⟩

/-- **Universal pairs**: if every computably enumerable set is described by an equation of degree at
most `D` with a parameter and `ν` unknowns with values in the natural numbers, then the equations of
degree at most `D` in `ν` positive unknowns describe all computably enumerable sets. -/
theorem equationsUniversal_of_isUniversalPair {ν D : ℕ} (hU : Mrdp.IsUniversalPair ν D) :
    EquationsUniversal ν D := by
  intro W hW
  obtain ⟨M, hdeg, hM⟩ := Mrdp.isUniversalPair_iff_forall.1 hU {j | W j} hW
  -- `zᵢ - 1` stands for the unknown
  obtain ⟨P, hP, hPx, hPe⟩ := PolyList.exists_primrec_hasPosRoot_iff M (-1)
  refine ⟨P, hP.to_comp, fun x => (hPx x).imp_right hdeg.trans', fun x =>
    (hM x).trans (Iff.trans ?_ (hPe x).symm)⟩
  constructor
  · exact fun ⟨u, h⟩ => ⟨fun i => u i + 1, fun i => Nat.succ_pos _, by simpa using h⟩
  · exact fun ⟨u, hu, h⟩ => ⟨fun i => u i - 1, by
      simpa [Nat.cast_sub (Nat.succ_le_of_lt (hu _)), sub_eq_add_neg] using h⟩

/-- **Degree four** (Jones): the equations of degree at most `4` in `58` unknowns describe all
computably enumerable sets. -/
theorem equationsUniversal_fiftyEight : EquationsUniversal 58 4 :=
  equationsUniversal_of_isUniversalPair Mrdp.Jones.jonesUniversalPair

/-- **Fourteen unknowns** (Jones): the equations of degree at most `226572` in fourteen unknowns
describe all computably enumerable sets. -/
theorem equationsUniversal_fourteen : EquationsUniversal 14 226572 :=
  equationsUniversal_of_isUniversalPair Mrdp.Jones.fourteenUnknownsPair

/-- **Every program as an equation**: if the equations of degree at most `g` in `b` unknowns
describe all computably enumerable sets, then one algorithm turns a program `c` into such an
equation that is solvable exactly if `c` halts on the input `0`. -/
theorem EquationsUniversal.exists_program {b g : ℕ} (hU : EquationsUniversal b g) :
    ∃ P : Code → PolyList ℕ, Computable P ∧
      (∀ c, (P c).UsesOnly {i | i < b} ∧ (P c).degree ≤ g) ∧
        ∀ c, (P c).HasPosRoot ↔ (c.eval 0).Dom := by
  obtain ⟨P, hP, hPj, hW⟩ := hU _ Code.rePred_haltSet
  refine ⟨fun c => P (Encodable.encode c), hP.comp Computable.encode, fun c => hPj _, fun c => ?_⟩
  rw [← hW, Code.haltSet, Denumerable.ofNat_encode]

/-! ### Reductions from equations -/

/-- **A reduction from equations.** For every equation `P` of degree at most `g` in the unknowns
`0, …, b - 1` the instance `F P` has the property `S`, and it has the property `V` exactly if `P` is
solvable. -/
def IsEquationReduction {Y : Type*} (b g : ℕ) (F : PolyList ℕ → Y) (S V : Y → Prop) : Prop :=
  ∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g → S (F P) ∧ (V (F P) ↔ P.HasPosRoot)

namespace IsEquationReduction

variable {Y : Type*} [Primcodable Y] {b g : ℕ} {F : PolyList ℕ → Y} {S V : Y → Prop}

/-- Every computably enumerable set reduces to the violated instances, by a computable function with
values in the instances with the property `S`. -/
theorem exists_reduction (h : IsEquationReduction b g F S V) (hF : Computable F)
    (hU : EquationsUniversal b g) (W : ℕ → Prop) (hW : REPred W) :
    ∃ f : ℕ → Y, Computable f ∧ ∀ j, S (f j) ∧ (W j ↔ V (f j)) := by
  obtain ⟨P, hP, hPj, hW⟩ := hU W hW
  exact ⟨fun j => F (P j), hF.comp hP, fun j => ⟨(h _ (hPj j).1 (hPj j).2).1,
    (hW j).trans (h _ (hPj j).1 (hPj j).2).2.symm⟩⟩

/-- **The corollaries of a reduction from equations.** Every computably enumerable set reduces to
the violated instances with the property `S`; the instances with the property `S` that are not
violated do not form a computably enumerable set; and no algorithm decides whether an instance is
violated, also if only instances with the property `S` are given. -/
theorem complete (h : IsEquationReduction b g F S V) (hF : Computable F)
    (hU : EquationsUniversal b g) :
    (∀ W : ℕ → Prop, REPred W → W ≤₀ fun y => S y ∧ V y) ∧
      (¬REPred fun y => S y ∧ ¬V y) ∧ (¬ComputablePred fun y => S y ∧ ¬V y) ∧
        ¬ComputablePred fun y => ¬V y := by
  obtain ⟨f, hf, hfj⟩ := h.exists_reduction hF hU _ Code.rePred_haltSet
  have hre : ¬REPred fun y => S y ∧ ¬V y := Code.not_rePred_of_manyOneReducible
    ⟨f, hf, fun j => (not_congr (hfj j).2).trans (and_iff_right (hfj j).1).symm⟩
  refine ⟨fun W hW => ?_, hre, fun hc => hre hc.to_re, fun hc => ?_⟩
  · obtain ⟨f, hf, hfj⟩ := h.exists_reduction hF hU W hW
    exact ⟨f, hf, fun j => (hfj j).2.trans (and_iff_right (hfj j).1).symm⟩
  · exact Code.not_computablePred_of_manyOneReducible
      ⟨f, hf, fun j => (hfj j).2.trans not_not.symm⟩ hc.not

/-- **Every program as an instance**: one algorithm turns a program `c` into an instance with the
property `S` that is violated exactly if `c` halts on the input `0`. -/
theorem exists_program (h : IsEquationReduction b g F S V) (hF : Computable F)
    (hU : EquationsUniversal b g) :
    ∃ G : Code → Y, Computable G ∧ ∀ c, S (G c) ∧ (V (G c) ↔ (c.eval 0).Dom) := by
  obtain ⟨P, hP, hPc, hc⟩ := hU.exists_program
  exact ⟨fun c => F (P c), hF.comp hP, fun c => (h _ (hPc c).1 (hPc c).2).imp_right
    fun hV => hV.trans (hc c)⟩

end IsEquationReduction

/-- **A reduction from equations to pairs of forms**: let `F P` be a pair `(L, Z)` of linear forms,
`Z` with nonnegative coefficients, such that for every set `V` between `V₀` and its closure the
equation `P` is solvable exactly if `∑ⱼ Lⱼ² < Z²` somewhere on `V`, and exactly if `Z > 0` and
`|Lⱼ| ≤ Z` for all `j` somewhere on `V`. Then every computably enumerable set reduces to these
pairs, as `quadratic_of_reduction` needs it. -/
theorem EquationsUniversal.exists_quadratic_reduction {T : Type*} [Primcodable T]
    {V₀ : Set (T → ℝ)} {b g : ℕ} (hU : EquationsUniversal b g)
    {F : PolyList ℕ → List (LinForm T) × LinForm T} (hF : Computable F)
    (hF₀ : ∀ P, ∀ t ∈ (F P).2, 0 ≤ t.2)
    (h : ∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
      ∀ V : Set (T → ℝ), V₀ ⊆ V → V ⊆ closure V₀ →
        [P.HasPosRoot, ∃ μ ∈ V, oneNegSquare (F P) μ < 0,
          ∃ μ ∈ V, 0 < (F P).2.eval μ ∧ ∀ L ∈ (F P).1, |L.eval μ| ≤ (F P).2.eval μ].TFAE)
    (W : ℕ → Prop) (hW : REPred W) :
    ∃ f : ℕ → List (LinForm T) × LinForm T, Computable f ∧ ∀ j, (∀ t ∈ (f j).2, 0 ≤ t.2) ∧
      (W j → ∃ μ ∈ V₀, ((f j).1.map fun L => L.eval μ ^ 2).sum < (f j).2.eval μ ^ 2) ∧
      ((∃ μ ∈ closure V₀, 0 < (f j).2.eval μ ∧ ∀ L ∈ (f j).1, |L.eval μ| ≤ (f j).2.eval μ) →
        W j) := by
  obtain ⟨P, hP, hPj, hW⟩ := hU W hW
  refine ⟨fun j => F (P j), hF.comp hP, fun j => ⟨hF₀ _, fun hj => ?_, fun hfeas => ?_⟩⟩
  · obtain ⟨μ, hμ, hlt⟩ := ((h _ (hPj j).1 (hPj j).2 _ subset_rfl subset_closure).out 1 2).1
      ((hW j).1 hj)
    exact ⟨μ, hμ, sub_neg.1 hlt⟩
  · exact (hW j).2 (((h _ (hPj j).1 (hPj j).2 _ subset_closure subset_rfl).out 1 3).2 hfeas)

end Percolation
