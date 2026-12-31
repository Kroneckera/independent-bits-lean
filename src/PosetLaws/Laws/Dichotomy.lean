/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.CommonVariable
public import PosetLaws.Laws.DoubleDiamondLaw
public import PosetLaws.Mk.Association
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Tactic.TFAE

/-!
# When positive correlation is enough

For which finite posets `P` is association the only trace that independence leaves? The answer
(`tfae_associated_isImageLaw`): the following are equivalent.

1. Every associated law on `P` is the law of an increasing map of independent bits.
2. Every associated law on `P` is a limit of such laws.
3. `P` contains neither the star `M₃` nor the double diamond.
4. Every interval of `P` has two rows.

In this case an associated law whose support has `r` points comes from `r - 1` independent bits
(`mem_finiteImageLawsDim_of_isEmpty_orderEmbedding`), and image laws, their limits and associated
laws are the same (`finiteImageLaws_eq_setOf_isAssociated`,
`closure_finiteImageLaws_eq_setOf_isAssociated`). If one of the two patterns is present, then some
associated law is not even a limit of image laws. For a finite lattice the double diamond can be
replaced by the tower of two diamonds (`forall_isAssociated_mem_iff_of_lattice`).

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P] [MeasurableSpace P]

/-! ### With a star -/

omit [Fintype P] [DecidableEq P] [MeasurableSpace P] in
/-- A copy of the star `M₃` in a finite poset is an increasing retract: count the colors below a
point. -/
theorem exists_monotone_leftInverse_star (φ : Mk 3 ↪o P) :
    ∃ ρ : P → Mk 3, Monotone ρ ∧ ∀ v, ρ (φ v) = v := by
  classical
  -- the value is the top if two colors lie below, the color if exactly one does
  let ρ : P → Mk 3 := fun q =>
    if ∃ i j, i ≠ j ∧ φ (.atom i) ≤ q ∧ φ (.atom j) ≤ q then .top
    else if h : ∃ i, φ (.atom i) ≤ q then .atom h.choose else .bot
  refine ⟨ρ, fun q q' hq => ?_, fun v => ?_⟩
  · by_cases h2 : ∃ i j, i ≠ j ∧ φ (.atom i) ≤ q' ∧ φ (.atom j) ≤ q'
    · have : ρ q' = .top := ite_eq_left h2
      rw [this]
      exact Or.inr (Or.inl rfl)
    have h2' : ¬∃ i j, i ≠ j ∧ φ (.atom i) ≤ q ∧ φ (.atom j) ≤ q := fun ⟨i, j, hij, hi, hj⟩ =>
      h2 ⟨i, j, hij, hi.trans hq, hj.trans hq⟩
    by_cases h1 : ∃ i, φ (.atom i) ≤ q
    · have h1' : ∃ i, φ (.atom i) ≤ q' := h1.imp fun i hi => hi.trans hq
      have he : h1.choose = h1'.choose := by
        by_contra hne
        exact h2 ⟨_, _, hne, h1.choose_spec.trans hq, h1'.choose_spec⟩
      have e1 : ρ q = .atom h1.choose := by simp only [ρ, h2', h1, ite_false, dite_true]
      have e2 : ρ q' = .atom h1'.choose := by simp only [ρ, h2, h1', ite_false, dite_true]
      rw [e1, e2, he]
    · have : ρ q = .bot := by simp only [ρ, h2', h1, ite_false, dite_false]
      rw [this]
      exact Or.inl rfl
  · simp only [ρ, φ.le_iff_le]
    rcases v with _ | i | _
    · have h : ∀ i, ¬(Mk.atom i : Mk 3) ≤ .bot := by decide
      simp [h]
    · have h : ¬∃ a b, a ≠ b ∧ (Mk.atom a : Mk 3) ≤ .atom i ∧ (Mk.atom b : Mk 3) ≤ .atom i := by
        simp only [Mk.atom_le_atom_iff]
        rintro ⟨a, b, hab, rfl, rfl⟩
        exact hab rfl
      have h' : ∃ a, (Mk.atom a : Mk 3) ≤ .atom i := ⟨i, le_rfl⟩
      rw [ite_eq_right h, dite_eq_left h']
      exact congrArg _ ((Mk.atom_le_atom_iff _ _).1 h'.choose_spec)
    · have h : ∃ a b, a ≠ b ∧ (Mk.atom a : Mk 3) ≤ .top ∧ (Mk.atom b : Mk 3) ≤ .top := by decide
      rw [ite_eq_left h]

/-- **No coins for the star**: along a copy of the star `M₃` in a finite poset the permutation law
gives a law that is not a limit of laws of increasing maps of independent bits. -/
theorem pushMass_permutationLaw_notMem_closure (φ : Mk 3 ↪o P) :
    pushMass φ permutationLaw ∉ closure (finiteImageLaws P) := fun h => by
  obtain ⟨ρ, hρ, hinv⟩ := exists_monotone_leftInverse_star φ
  have := pushMass_mem_closure hρ h
  rw [pushMass_pushMass, show ρ ∘ φ = id from funext hinv, pushMass_id] at this
  exact permutationLaw_notMem_closure this

/-! ### Without the patterns -/

/-- An associated law whose support has two rows comes from one bit less than the number of points
of its support. -/
theorem mem_finiteImageLawsDim_of_hasTwoRows_support {ν : P → ℝ} (hν : ν ∈ simplex P)
    (ha : IsAssociated ν) (hrows : HasTwoRows {v // v ∈ univ.filter (ν · ≠ 0)}) :
    ν ∈ finiteImageLawsDim P (#{v | ν v ≠ 0} - 1) := by
  set S : Finset P := {v | ν v ≠ 0} with hS
  have h0 : ∀ v ∉ S, ν v = 0 := fun v hv => not_not.1 fun h => hv (by simpa [hS] using h)
  have hsimp : (fun a : S => ν a) ∈ simplex S := ⟨fun a => hν.1 a, by
    rw [sum_coe_sort S ν, ← hν.2]
    exact sum_subset (subset_univ S) fun v _ hv => h0 v hv⟩
  have h := mem_finiteImageLawsDim_of_hasTwoRows hrows hsimp ((isAssociated_subtype_iff h0).2 ha)
  rw [Fintype.card_coe] at h
  rw [← pushMass_subtype_val S h0]
  exact pushMass_mem_finiteImageLawsDim (Subtype.val_monotone _) h

/-- If every interval of `P` has two rows, then an associated law on `P` comes from one bit less
than the number of points of its support. -/
theorem mem_finiteImageLawsDim_of_forall_hasTwoRows (hP : ∀ u v : P, HasTwoRows (Set.Icc u v))
    {ν : P → ℝ} (hν : ν ∈ simplex P) (ha : IsAssociated ν) :
    ν ∈ finiteImageLawsDim P (#{v | ν v ≠ 0} - 1) := by
  obtain ⟨u, -, hu⟩ := ha.exists_isLeast_support hν
  obtain ⟨w, -, hw⟩ := ha.exists_isGreatest_support hν
  have hmem : ∀ v, v ∈ univ.filter (ν · ≠ 0) → ν v ≠ 0 := fun v hv => (mem_filter.1 hv).2
  -- the support lies in an interval, so it has two rows
  exact mem_finiteImageLawsDim_of_hasTwoRows_support hν ha ((hP u w).of_orderEmbedding
    (OrderEmbedding.ofMapLEIff
      (fun v => (⟨v, hu v (hmem v v.2), hw v (hmem v v.2)⟩ : Set.Icc u w)) fun _ _ => Iff.rfl))

omit [Fintype P] [DecidableEq P] [MeasurableSpace P] in
/-- If `P` contains neither the star `M₃` nor the double diamond, then every interval of `P` has
two rows. -/
theorem hasTwoRows_Icc_of_isEmpty_orderEmbedding [Finite P] (hM : IsEmpty (Mk 3 ↪o P))
    (hD : IsEmpty (DoubleDiamond ↪o P)) (u v : P) : HasTwoRows (Set.Icc u v) := by
  by_cases huv : u ≤ v
  · have : Fact (u ≤ v) := ⟨huv⟩
    exact hasTwoRows_of_isEmpty_orderEmbedding
      ⟨fun φ => hM.elim (φ.trans (OrderEmbedding.subtype _))⟩
      ⟨fun φ => hD.elim (φ.trans (OrderEmbedding.subtype _))⟩
  · have : IsEmpty (Set.Icc u v) := ⟨fun x => huv (x.2.1.trans x.2.2)⟩
    exact ⟨∅, isUpperSet_empty, IsChain.empty, fun x => isEmptyElim x⟩

/-- **Few bits are enough**: if `P` contains neither the star `M₃` nor the double diamond, then an
associated law on `P` whose support has `r` points is the law of an increasing map of `r - 1`
independent bits. -/
theorem mem_finiteImageLawsDim_of_isEmpty_orderEmbedding (hM : IsEmpty (Mk 3 ↪o P))
    (hD : IsEmpty (DoubleDiamond ↪o P)) {ν : P → ℝ} (hν : ν ∈ simplex P) (ha : IsAssociated ν) :
    ν ∈ finiteImageLawsDim P (#{v | ν v ≠ 0} - 1) :=
  mem_finiteImageLawsDim_of_forall_hasTwoRows (hasTwoRows_Icc_of_isEmpty_orderEmbedding hM hD) hν ha

/-! ### The criterion -/

variable (P) in
/-- **When association is enough.** For a finite poset `P` the following are equivalent: every
associated law on `P` is the law of an increasing map of independent bits; every associated law on
`P` is a limit of such laws; `P` contains neither the star `M₃` nor the double diamond; every
interval of `P` has two rows. -/
theorem tfae_associated_isImageLaw : List.TFAE [
    ∀ ν ∈ simplex P, IsAssociated ν → ν ∈ finiteImageLaws P,
    ∀ ν ∈ simplex P, IsAssociated ν → ν ∈ closure (finiteImageLaws P),
    IsEmpty (Mk 3 ↪o P) ∧ IsEmpty (DoubleDiamond ↪o P),
    ∀ u v : P, HasTwoRows (Set.Icc u v)] := by
  tfae_have 1 → 2 := fun h ν hν ha => subset_closure (h ν hν ha)
  tfae_have 2 → 3 := fun h =>
    ⟨⟨fun φ => pushMass_permutationLaw_notMem_closure φ (h _
      (pushMass_mem_simplex permutationLaw_mem_simplex φ)
      (isAssociated_permutationLaw.pushMass φ.monotone))⟩,
    ⟨fun φ => pushMass_diamondLaw_notMem_closure φ (h _
      (pushMass_mem_simplex diamondLaw_mem_simplex φ)
      (isAssociated_diamondLaw.pushMass φ.monotone))⟩⟩
  tfae_have 3 → 4 := fun h => hasTwoRows_Icc_of_isEmpty_orderEmbedding h.1 h.2
  tfae_have 4 → 1 := fun h ν hν ha =>
    finiteImageLawsDim_subset _ (mem_finiteImageLawsDim_of_forall_hasTwoRows h hν ha)
  tfae_finish

/-- Without the two patterns the image laws are exactly the associated laws. -/
theorem finiteImageLaws_eq_setOf_isAssociated (hM : IsEmpty (Mk 3 ↪o P))
    (hD : IsEmpty (DoubleDiamond ↪o P)) :
    finiteImageLaws P = {ν | ν ∈ simplex P ∧ IsAssociated ν} := by
  refine Set.Subset.antisymm (fun ν hν => ⟨finiteImageLaws_subset_simplex P hν,
    isAssociated_of_mem_closure (subset_closure hν)⟩) fun ν hν => ?_
  have h : _ ↔ ∀ ν ∈ simplex P, IsAssociated ν → ν ∈ finiteImageLaws P :=
    (tfae_associated_isImageLaw P).out 3 1
  exact h.1 ⟨hM, hD⟩ ν hν.1 hν.2

/-- Without the two patterns the limits of image laws are exactly the associated laws, too. -/
theorem closure_finiteImageLaws_eq_setOf_isAssociated (hM : IsEmpty (Mk 3 ↪o P))
    (hD : IsEmpty (DoubleDiamond ↪o P)) :
    closure (finiteImageLaws P) = {ν | ν ∈ simplex P ∧ IsAssociated ν} := by
  refine Set.Subset.antisymm (fun ν hν => ⟨closure_finiteImageLaws_subset_simplex hν,
    isAssociated_of_mem_closure hν⟩) ?_
  rw [← finiteImageLaws_eq_setOf_isAssociated hM hD]
  exact subset_closure

/-! ### Lattices -/

/-- The tower of two diamonds contains the double diamond. -/
def doubleDiamondToTower : DoubleDiamond ↪o Tower 2 :=
  DoubleDiamond.orderEmbedding (u := .node 0) (v := .node 2) (a := .side 0) (b := .side 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In a lattice every copy of the double diamond extends to a copy of the tower of two diamonds:
put the least upper bound of the two lower points between the diamonds. -/
theorem nonempty_tower_of_doubleDiamond {L : Type*} [Lattice L] (φ : DoubleDiamond ↪o L) :
    Nonempty (Tower 2 ↪o L) := by
  have hab : ∀ i j, φ (.lower i) ≤ φ (.upper j) := fun i j =>
    φ.monotone (DoubleDiamond.le_iff.2 (Or.inr one_lt_two))
  have ha : ∀ i j, φ (.lower i) ≤ φ (.lower j) → i = j := fun i j h => by
    revert h
    rw [φ.le_iff_le]
    revert i j
    decide
  have hb : ∀ i j, φ (.upper i) ≤ φ (.upper j) → i = j := fun i j h => by
    revert h
    rw [φ.le_iff_le]
    revert i j
    decide
  set z := φ (.lower false) ⊔ φ (.lower true) with hz
  have haz : ∀ i, φ (.lower i) < z := by
    refine Bool.forall_bool.2 ⟨left_lt_sup.2 fun h => ?_, right_lt_sup.2 fun h => ?_⟩
    · exact Bool.noConfusion (ha _ _ h)
    · exact Bool.noConfusion (ha _ _ h)
  have hzb' : ∀ j, z ≤ φ (.upper j) := fun j => sup_le (hab _ _) (hab _ _)
  have hzb : ∀ j, z < φ (.upper j) := by
    refine Bool.forall_bool.2 ⟨lt_of_le_of_ne (hzb' _) fun h => ?_,
      lt_of_le_of_ne (hzb' _) fun h => ?_⟩
    · exact Bool.noConfusion (hb _ _ (h ▸ hzb' true))
    · exact Bool.noConfusion (hb _ _ (h ▸ hzb' false))
  have hbot : ∀ i, φ .bot < φ (.lower i) := fun i =>
    φ.strictMono (lt_of_le_of_ne (DoubleDiamond.le_iff.2 (Or.inr one_pos)) (by simp))
  have htop : ∀ j, φ (.upper j) < φ .top := fun j =>
    φ.strictMono (lt_of_le_of_ne (DoubleDiamond.le_iff.2 (Or.inr (Nat.lt_succ_self 2))) (by simp))
  exact ⟨Tower.orderEmbedding ![φ .bot, z, φ .top]
    ![fun e => φ (.lower e), fun e => φ (.upper e)]
    (Fin.forall_fin_two.2 ⟨hbot, hzb⟩) (Fin.forall_fin_two.2 ⟨haz, htop⟩)
    (Fin.forall_fin_two.2 ⟨ha, hb⟩)⟩

/-- **Lattices**: every associated law on a finite lattice is the law of an increasing map of
independent bits if and only if the lattice contains neither the star `M₃` nor the tower of two
diamonds. -/
theorem forall_isAssociated_mem_iff_of_lattice (L : Type*) [Fintype L] [DecidableEq L] [Lattice L]
    [MeasurableSpace L] : (∀ ν ∈ simplex L, IsAssociated ν → ν ∈ finiteImageLaws L) ↔
      IsEmpty (Mk 3 ↪o L) ∧ IsEmpty (Tower 2 ↪o L) := by
  refine ((tfae_associated_isImageLaw L).out 1 3).trans (and_congr_right fun _ => ?_)
  refine ⟨fun h => ⟨fun φ => h.elim (doubleDiamondToTower.trans φ)⟩, fun h => ⟨fun φ => ?_⟩⟩
  exact h.elim (nonempty_tower_of_doubleDiamond φ).some

end PosetLaws.Laws
