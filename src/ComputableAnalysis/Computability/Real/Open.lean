/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.PartrecCode.Enum
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Effectively open subsets of the unit interval

A *name* of a set `O ⊆ [0, 1]` is an algorithm enumerating rational open intervals
`I₀, I₁, …` (finitely or infinitely many) with `O = [0, 1] ∩ ⋃ₙ Iₙ`; the set `O` is
*effectively open* if it has a name. Here an algorithm is a code `c : Nat.Partrec.Code`, a
rational open interval is a pair `I : ℚ × ℚ` read as `(I.1, I.2)` (empty when `I.2 ≤ I.1`), and
the intervals listed by `c` form the set `c.enum` (the decodings of the outputs `c.eval n`).

These are the effectively open (c.e. open) subsets of `[0, 1]` of computable analysis, in the form
used by the setting of the fifty-five-bit reader: a name is an index of an enumeration, not an
infinite sequence of balls, so that finitely many intervals need no padding.

## Main definitions

* `ratIoo I`: the open interval `(I.1, I.2)` of `ℝ` with rational endpoints.
* `IsUnitOpenName c O`: the code `c` is a name of `O ⊆ [0, 1]`.
* `EffectivelyOpenUnit O`: `O ⊆ [0, 1]` has a name.

## Main statements

* `IsUnitOpenName.mem_iff`: membership in a set given by a name.
* `exists_computable_isUnitOpenName`: a computably enumerable family of rational intervals has
  names computable from the parameter.
* `effectivelyOpenUnit_iff`: `O` is effectively open iff it is the trace on `[0, 1]` of a
  computably enumerable union of rational open intervals.

## References

* V. Brattka, G. Gherardi, A. Pauly, *Weihrauch complexity in computable analysis*,
  arXiv:1707.03202, Definition 2.8 and Proposition 2.9.
* K. Weihrauch, *Computable Analysis*, Springer, 2000 (the representation of open sets).
-/

@[expose] public section

open Set

/-- The open interval `(I.1, I.2)` of `ℝ` with rational endpoints; it is empty when
`I.2 ≤ I.1`. -/
def ratIoo (I : ℚ × ℚ) : Set ℝ :=
  Ioo (I.1 : ℝ) I.2

/-- The code `c` is a name of `O ⊆ [0, 1]`: it enumerates rational open intervals whose union
meets `[0, 1]` exactly in `O`. -/
def IsUnitOpenName (c : Nat.Partrec.Code) (O : Set ℝ) : Prop :=
  O = Icc 0 1 ∩ ⋃ I ∈ c.enum, ratIoo I

/-- The set `O ⊆ [0, 1]` is effectively open: it has a name. -/
def EffectivelyOpenUnit (O : Set ℝ) : Prop :=
  ∃ c, IsUnitOpenName c O

open Nat.Partrec (Code)

section Open

variable {α : Type*} [Primcodable α]

/-- Membership in a rational open interval. -/
@[simp]
theorem mem_ratIoo {I : ℚ × ℚ} {x : ℝ} : x ∈ ratIoo I ↔ (I.1 : ℝ) < x ∧ x < I.2 :=
  Iff.rfl

/-- A rational open interval is open. -/
theorem isOpen_ratIoo (I : ℚ × ℚ) : IsOpen (ratIoo I) :=
  isOpen_Ioo

namespace IsUnitOpenName

variable {c : Code} {O : Set ℝ}

/-- A set with a name lies in `[0, 1]`. -/
theorem subset_Icc (h : IsUnitOpenName c O) : O ⊆ Icc 0 1 :=
  h ▸ inter_subset_left

/-- Membership in a set given by a name. -/
theorem mem_iff (h : IsUnitOpenName c O) {y : ℝ} :
    y ∈ O ↔ y ∈ Icc 0 1 ∧ ∃ (n : ℕ) (I : ℚ × ℚ), I ∈ c.evalDecode n ∧ y ∈ ratIoo I := by
  rw [h, Set.mem_inter_iff]
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion₂, Nat.Partrec.Code.mem_enum]
  exact ⟨fun ⟨I, ⟨n, hn⟩, hy⟩ => ⟨n, I, hn, hy⟩, fun ⟨n, I, hn, hy⟩ => ⟨I, ⟨n, hn⟩, hy⟩⟩

end IsUnitOpenName

/-- An effectively open subset of the unit interval lies in `[0, 1]`. -/
theorem EffectivelyOpenUnit.subset_Icc {O : Set ℝ} (h : EffectivelyOpenUnit O) :
    O ⊆ Icc 0 1 :=
  let ⟨_, hc⟩ := h
  hc.subset_Icc

/-- A computably enumerable family of rational intervals has names computable from the
parameter. -/
theorem exists_computable_isUnitOpenName {p : α → ℚ × ℚ → Prop}
    (h : REPred fun x : α × (ℚ × ℚ) => p x.1 x.2) :
    ∃ g : α → Code, Computable g ∧
      ∀ a, IsUnitOpenName (g a) (Icc 0 1 ∩ ⋃ I ∈ {I | p a I}, ratIoo I) := by
  obtain ⟨g, hg, hge⟩ := Nat.Partrec.Code.exists_computable_enum_eq h
  exact ⟨g, hg, fun a => by rw [IsUnitOpenName, hge a]⟩

/-- A subset of `[0, 1]` is effectively open iff it is the trace on `[0, 1]` of a computably
enumerable union of rational open intervals. -/
theorem effectivelyOpenUnit_iff {O : Set ℝ} :
    EffectivelyOpenUnit O ↔
      ∃ p : ℚ × ℚ → Prop, REPred p ∧ O = Icc 0 1 ∩ ⋃ I ∈ {I | p I}, ratIoo I := by
  constructor
  · rintro ⟨c, hc⟩
    have hp : REPred fun I : ℚ × ℚ => I ∈ c.enum :=
      (Nat.Partrec.Code.rePred_mem_enum (α := ℚ × ℚ)).preimage
        (f := fun I : ℚ × ℚ => (c, I)) ((Computable.const c).pair Computable.id)
    exact ⟨fun I => I ∈ c.enum, hp, hc⟩
  · rintro ⟨p, hp, hO⟩
    have hp' : REPred fun x : Unit × (ℚ × ℚ) => (fun (_ : Unit) (I : ℚ × ℚ) => p I) x.1 x.2 :=
      hp.preimage (f := fun x : Unit × (ℚ × ℚ) => x.2) Computable.snd
    obtain ⟨g, -, hg⟩ :=
      exists_computable_isUnitOpenName (p := fun (_ : Unit) (I : ℚ × ℚ) => p I) hp'
    subst hO
    exact ⟨g (), hg ()⟩

end Open
