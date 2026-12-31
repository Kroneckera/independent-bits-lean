/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.StrictTriples

/-!
# Strict triples can be sent into receivers along arrows

Let `f` be an increasing map from the subsets of a finite set to the star `Mₖ`. An *arrow*
(`IsArrow`) from a triple of sets `(X, Y, Z)` passes some of the elements of `X \ Y` from the first
set to the second one, and then some elements of the new second set that are not in `Z` to the
third one. An arrow does not change the profile, that is, how many of the three sets contain an
element (`IsArrow.card_eq`).

Statement in words (`exists_injective_isArrow`): there is an injective map along arrows from the
strict triples, `rowIndex (f Z) < rowIndex (f X) < rowIndex (f Y)`, to the receivers, the triples
with `f X = ⊥` and `f Z = ⊤`. In particular on every profile there are at most as many strict
triples as receivers.

This is `linearIndependent_arrow` for all profiles together, with Hall's theorem.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset PosetLaws.Tools

variable {k : ℕ} {C : Type*} [DecidableEq C]

/-- An arrow between triples of sets: pass a part `P` of `X \ Y` from the first set to the second
one, and then a part `Q` of `(Y ∪ P) \ Z` from the second set to the third one. -/
def IsArrow (s t : Finset C × Finset C × Finset C) : Prop :=
  ∃ P ⊆ s.1 \ s.2.1, ∃ Q ⊆ (s.2.1 ∪ P) \ s.2.2,
    t = (s.1 \ P, (s.2.1 ∪ P) \ Q, s.2.2 ∪ Q)

/-- The number of the three sets of a triple that contain `c`. -/
def multiplicity (s : Finset C × Finset C × Finset C) (c : C) : ℕ :=
  (if c ∈ s.1 then 1 else 0) + (if c ∈ s.2.1 then 1 else 0) + if c ∈ s.2.2 then 1 else 0

/-- An arrow does not change the profile. -/
theorem IsArrow.multiplicity_eq {s t : Finset C × Finset C × Finset C} (h : IsArrow s t) (c : C) :
    multiplicity t c = multiplicity s c := by
  obtain ⟨P, hP, Q, hQ, rfl⟩ := h
  have h1 := @hP c
  have h2 := @hQ c
  simp only [mem_sdiff, mem_union] at h1 h2
  by_cases hX : c ∈ s.1 <;> by_cases hY : c ∈ s.2.1 <;> by_cases hZ : c ∈ s.2.2 <;>
    by_cases hP' : c ∈ P <;> by_cases hQ' : c ∈ Q <;>
    simp [multiplicity, hX, hY, hZ, hP', hQ'] at h1 h2 ⊢

/-! ### The state of a triple -/

/-- The number of the three sets that contain a bit, from its three memberships. -/
def bitMult (x y z : Bool) : Fin 4 :=
  (if x then 1 else 0) + (if y then 1 else 0) + if z then 1 else 0

/-- The state of a bit with the given memberships: the place where it lies if it lies in one set,
the place where it is missing if it lies in two sets, and `0` otherwise. -/
def bitSite : Bool → Bool → Bool → Fin 3
  | false, true, false => 1
  | false, false, true => 2
  | true, false, true => 1
  | true, true, false => 2
  | _, _, _ => 0

/-- The state of a bit tells in which sets it lies. -/
theorem inPlace_bitMult_bitSite : ∀ x y z : Bool, inPlace (bitMult x y z) (bitSite x y z) 0 = x ∧
    inPlace (bitMult x y z) (bitSite x y z) 1 = y ∧
      inPlace (bitMult x y z) (bitSite x y z) 2 = z := by
  decide

private theorem bitMult_inPlace : ∀ (n : Fin 4) (i : Fin 3),
    bitMult (inPlace n i 0) (inPlace n i 1) (inPlace n i 2) = n := by
  decide

/-- One bit in an arrow, with the memberships before and after. -/
private theorem inPlace_arrowSite {n : Fin 4} {i m : Fin 3} (h : arrowSite n i m ≠ 0) :
    (inPlace n m 0 → inPlace n i 0) ∧ (inPlace n i 0 ∧ ¬ inPlace n m 0 → ¬ inPlace n i 1) ∧
      (inPlace n i 2 → inPlace n m 2) ∧
      (inPlace n m 2 ∧ ¬ inPlace n i 2 → inPlace n i 1 ∨ inPlace n i 0 ∧ ¬ inPlace n m 0) ∧
      (inPlace n m 1 ↔ (inPlace n i 1 ∨ inPlace n i 0 ∧ ¬ inPlace n m 0) ∧
        ¬ (inPlace n m 2 ∧ ¬ inPlace n i 2)) := by
  revert m
  fin_cases n <;> fin_cases i <;> decide

/-- The end of an arrow determines the state of a bit, if the arrow begins at a state of a
triple. -/
private theorem eq_of_arrowSite_ne_zero {x y z x' y' z' : Bool} {m m' : Fin 3}
    (hn : bitMult x y z = bitMult x' y' z') (h : arrowSite (bitMult x y z) (bitSite x y z) m ≠ 0)
    (h' : arrowSite (bitMult x' y' z') (bitSite x' y' z') m' ≠ 0)
    (h0 : inPlace (bitMult x y z) m 0 = inPlace (bitMult x' y' z') m' 0)
    (h1 : inPlace (bitMult x y z) m 1 = inPlace (bitMult x' y' z') m' 1)
    (h2 : inPlace (bitMult x y z) m 2 = inPlace (bitMult x' y' z') m' 2) : m = m' := by
  revert hn h h' h0 h1 h2
  revert m m'
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;> decide

variable [Fintype C]

/-- The profile of a triple. -/
def profileOf (s : Finset C × Finset C × Finset C) (c : C) : Fin 4 :=
  bitMult (decide (c ∈ s.1)) (decide (c ∈ s.2.1)) (decide (c ∈ s.2.2))

/-- The state of a triple. -/
def siteOf (s : Finset C × Finset C × Finset C) (c : C) : Fin 3 :=
  bitSite (decide (c ∈ s.1)) (decide (c ∈ s.2.1)) (decide (c ∈ s.2.2))

/-- A triple consists of the three sets of its state. -/
theorem placed_siteOf (s : Finset C × Finset C × Finset C) :
    placed (profileOf s) (siteOf s) 0 = s.1 ∧ placed (profileOf s) (siteOf s) 1 = s.2.1 ∧
      placed (profileOf s) (siteOf s) 2 = s.2.2 := by
  have h := fun c => inPlace_bitMult_bitSite (decide (c ∈ s.1)) (decide (c ∈ s.2.1))
    (decide (c ∈ s.2.2))
  refine ⟨?_, ?_, ?_⟩ <;> ext c <;> rw [mem_placed, profileOf, siteOf]
  · rw [(h c).1, decide_eq_true_iff]
  · rw [(h c).2.1, decide_eq_true_iff]
  · rw [(h c).2.2, decide_eq_true_iff]

/-- The triple of a state. -/
def tripleOf (γ : C → Fin 4) (τ : C → Fin 3) : Finset C × Finset C × Finset C :=
  (placed γ τ 0, placed γ τ 1, placed γ τ 2)

/-- The triple of a state has the given profile. -/
theorem profileOf_tripleOf (γ : C → Fin 4) (τ : C → Fin 3) : profileOf (tripleOf γ τ) = γ :=
  funext fun c => by simp [profileOf, tripleOf, bitMult_inPlace]

/-- The arrow matrix is nonzero only between the states of two triples with an arrow. -/
theorem isArrow_tripleOf {s : Finset C × Finset C × Finset C} {τ : C → Fin 3}
    (h : arrow (profileOf s) (siteOf s) τ ≠ 0) : IsArrow s (tripleOf (profileOf s) τ) := by
  have h := fun c => inPlace_arrowSite (prod_ne_zero_iff.1 h c (mem_univ c))
  obtain ⟨h0, h1, h2⟩ := placed_siteOf s
  -- the memberships of the triple `s` in terms of its state
  have m0 : ∀ c, c ∈ s.1 ↔ inPlace (profileOf s c) (siteOf s c) 0 := fun c => by
    rw [← mem_placed, h0]
  have m1 : ∀ c, c ∈ s.2.1 ↔ inPlace (profileOf s c) (siteOf s c) 1 := fun c => by
    rw [← mem_placed, h1]
  have m2 : ∀ c, c ∈ s.2.2 ↔ inPlace (profileOf s c) (siteOf s c) 2 := fun c => by
    rw [← mem_placed, h2]
  simp only [← m0, ← m1, ← m2, ← mem_placed] at h
  refine ⟨s.1 \ placed (profileOf s) τ 0, fun c hc => ?_, placed (profileOf s) τ 2 \ s.2.2,
    fun c hc => ?_, Prod.ext (Finset.ext fun c => ?_)
      (Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun c => ?_))⟩ <;>
    simp only [tripleOf, mem_sdiff, mem_union] at * <;> obtain ⟨k1, k2, k3, k4, k5⟩ := h c
  · exact ⟨hc.1, k2 hc⟩
  · exact ⟨k4 hc, hc.2⟩
  · exact ⟨fun h => ⟨k1 h, fun h' => h'.2 h⟩, fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩⟩
  · exact k5
  · exact ⟨fun h => or_iff_not_imp_left.2 fun h' => ⟨h, h'⟩, fun h => h.elim k3 And.left⟩

omit [Fintype C] in
/-- **Strict triples fit into the receivers.** Let `f` be increasing from the subsets of a finite
set to `Mₖ`. The strict triples `(X, Y, Z)`, for which the values of `Z`, `X`, `Y` stand in this
order in the row `⊤, 1, …, k, ⊥`, can be sent one to one along arrows to triples with `f X = ⊥` and
`f Z = ⊤`. -/
theorem exists_injective_isArrow [Finite C] {f : Finset C → Mk k} (hf : Monotone f) :
    ∃ α : {s : Finset C × Finset C × Finset C //
          rowIndex (f s.2.2) < rowIndex (f s.1) ∧ rowIndex (f s.1) < rowIndex (f s.2.1)} →
        {t : Finset C × Finset C × Finset C // f t.1 = .bot ∧ f t.2.2 = .top},
      Function.Injective α ∧ ∀ s, IsArrow s.val (α s).val := by
  have := Fintype.ofFinite C
  choose a ha har using fun γ =>
    BernoulliCube.exists_injective_apply_ne_zero (linearIndependent_arrow hf γ)
  have hst : ∀ s : {s : Finset C × Finset C × Finset C //
      rowIndex (f s.2.2) < rowIndex (f s.1) ∧ rowIndex (f s.1) < rowIndex (f s.2.1)},
      IsStrict f (profileOf s.val) (siteOf s.val) := fun s => by
    obtain ⟨h0, h1, h2⟩ := placed_siteOf s.val
    rw [IsStrict, h0, h1, h2]
    exact s.property
  refine ⟨fun s => ⟨tripleOf (profileOf s.val) (a _ ⟨_, hst s⟩).val, (a _ ⟨_, hst s⟩).property⟩,
    fun s s' h => ?_, fun s => isArrow_tripleOf (har _ ⟨_, hst s⟩)⟩
  have h : tripleOf (profileOf s.val) (a _ ⟨_, hst s⟩).val =
      tripleOf (profileOf s'.val) (a _ ⟨_, hst s'⟩).val := congrArg Subtype.val h
  -- the two triples have the same profile
  have hp : profileOf s.val = profileOf s'.val := by
    rw [← profileOf_tripleOf (profileOf s.val), h, profileOf_tripleOf]
  have key : ∀ (γ γ' : C → Fin 4) (σ σ' : C → Fin 3) (hσ : IsStrict f γ σ)
      (hσ' : IsStrict f γ' σ'), γ = γ' → (a γ ⟨σ, hσ⟩).val = (a γ' ⟨σ', hσ'⟩).val → σ = σ' := by
    rintro γ _ σ σ' hσ hσ' rfl h
    exact congrArg Subtype.val (ha γ (Subtype.ext h))
  have hs := key _ _ _ _ (hst s) (hst s') hp (funext fun c => ?_)
  · obtain ⟨h0, h1, h2⟩ := placed_siteOf s.val
    obtain ⟨h0', h1', h2'⟩ := placed_siteOf s'.val
    rw [hp, hs] at h0 h1 h2
    exact Subtype.ext (Prod.ext (h0.symm.trans h0') (Prod.ext (h1.symm.trans h1')
      (h2.symm.trans h2')))
  · have hc : ∀ j, inPlace (profileOf s.val c) ((a _ ⟨_, hst s⟩).val c) j =
        inPlace (profileOf s'.val c) ((a _ ⟨_, hst s'⟩).val c) j := fun j => by
      have hj : placed (profileOf s.val) (a _ ⟨_, hst s⟩).val j =
          placed (profileOf s'.val) (a _ ⟨_, hst s'⟩).val j := by
        fin_cases j
        exacts [congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h]
      rw [Bool.eq_iff_iff, ← mem_placed, ← mem_placed, hj]
    exact eq_of_arrowSite_ne_zero (congrFun hp c)
      (prod_ne_zero_iff.1 (har _ ⟨_, hst s⟩) c (mem_univ c))
      (prod_ne_zero_iff.1 (har _ ⟨_, hst s'⟩) c (mem_univ c)) (hc 0) (hc 1) (hc 2)

end PosetLaws.Mk
