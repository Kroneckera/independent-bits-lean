/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Explicit.Cube
public import PosetLaws.Undecidability.Moments.IncidenceTwo
public import PosetLaws.Undecidability.Moments.Partition
public import PosetLaws.Undecidability.Moments.Violation

/-!
# Equations as inequalities for moments of increasing functions

The inequality `cubeInequality` for image laws on a cube is translated into inequalities for the
moments `k_S = E ∏_{i ∈ S} fᵢ` of increasing functions by the maps of `Moments`:

* `momentInequality hn P`: a homogeneous quadratic polynomial in the moments of `n ≥ 34` functions
  with values in `[0, 1]`;
* `incidenceInequality n P`: a polynomial in the moments of `n ≥ 68` nonnegative functions, in which
  every function occurs in two factors of every monomial;
* `partitionInequality m P`: a partition polynomial in the moments of `m ≥ 136` nonnegative
  functions.

Each of them takes a negative value for some functions of its class exactly if the integer
polynomial `P` has a zero in positive integers (`valid_momentInequality_iff`,
`valid_incidenceInequality_iff`, `valid_partitionInequality_iff`). All three are programs without
choice and primitive recursive in `P`.
-/

@[expose] public section

open Nat.Partrec (Code)
namespace PosetLaws.Undecidability

/-! ### The inequalities -/

/-- **The quadratic inequality of the equation `P = 0`** for the moments of `n ≥ 34` increasing
functions with values in `[0, 1]`. -/
def momentInequality {n : ℕ} (hn : 34 ≤ n) (P : PolyList ℕ) : MomentPoly n :=
  quadPoly (cubeInequality hn P)

/-- **The inequality of incidence degree two of the equation `P = 0`** for the moments of `n ≥ 68`
increasing nonnegative functions. -/
def incidenceInequality (n : ℕ) (P : PolyList ℕ) : MomentPoly n :=
  incidenceReduction n (momentInequality le_rfl P)

/-- **The partition inequality of the equation `P = 0`** for the moments of `m ≥ 136` increasing
nonnegative functions. -/
def partitionInequality (m : ℕ) (P : PolyList ℕ) : MomentPoly m :=
  partitionReduction m (momentInequality le_rfl P)

theorem isHomogeneous_momentInequality {n : ℕ} (hn : 34 ≤ n) (P : PolyList ℕ) :
    (momentInequality hn P).IsHomogeneous 2 :=
  isHomogeneous_quadPoly _

theorem hasIncidenceDegree_incidenceInequality {n : ℕ} (hn : 68 ≤ n) (P : PolyList ℕ) :
    (incidenceInequality n P).HasIncidenceDegree 2 :=
  hasIncidenceDegree_incidenceReduction hn _

theorem isPartition_partitionInequality {m : ℕ} (hm : 136 ≤ m) (P : PolyList ℕ) :
    (partitionInequality m P).IsPartition :=
  isPartition_partitionReduction hm _

theorem valid_momentInequality_iff {n : ℕ} (hn : 34 ≤ n) (P : PolyList ℕ) :
    (momentInequality hn P).Valid (boundedMomentSet n) ↔ ¬P.HasPosRoot := by
  rw [momentInequality, ← quadValid_iff_valid_quadPoly, quadValid_cubeInequality_iff]

theorem valid_incidenceInequality_iff {n : ℕ} (hn : 68 ≤ n) (P : PolyList ℕ) :
    (incidenceInequality n P).Valid (momentSet n) ↔ ¬P.HasPosRoot := by
  rw [incidenceInequality, valid_incidenceReduction_iff hn (isHomogeneous_momentInequality _ P),
    valid_momentInequality_iff]

theorem valid_partitionInequality_iff {m : ℕ} (hm : 136 ≤ m) (P : PolyList ℕ) :
    (partitionInequality m P).Valid (momentSet m) ↔ ¬P.HasPosRoot := by
  rw [partitionInequality, valid_partitionReduction_iff hm (isHomogeneous_momentInequality _ P),
    valid_momentInequality_iff]

/-! ### The algorithms -/

theorem primrec_momentInequality {n : ℕ} (hn : 34 ≤ n) : Primrec (momentInequality hn) :=
  primrec_quadPoly.comp (primrec_cubeInequality hn)

theorem primrec_incidenceInequality (n : ℕ) : Primrec (incidenceInequality n) :=
  (primrec_incidenceReduction n).comp (primrec_momentInequality le_rfl)

theorem primrec_partitionInequality (m : ℕ) : Primrec (partitionInequality m) :=
  (primrec_partitionReduction m).comp (primrec_momentInequality le_rfl)

/-- The polynomials that take a negative value at the moments of functions with values in `[0, 1]`
form a computably enumerable set. -/
theorem rePred_not_valid_boundedMomentSet (n : ℕ) :
    REPred fun P : MomentPoly n => ¬P.Valid (boundedMomentSet n) := by
  have h := rePred_exists_mem_closure_finiteImageLaws (P := Cube n)
    (U := fun a : MomentPoly n × ℕ => {ν | a.1.eval (scaledUpperMass a.2 ν) < 0})
    (fun a => isOpen_eval_scaledUpperMass_neg a.1 a.2) computablePred_violatesAt
    fun a t ht => violatesAt_iff_eval_neg a.1 a.2 ht
  refine (h.preimage (Primrec.pair Primrec.id (Primrec.const 1)).to_comp).of_eq fun P => ?_
  have h1 : ∀ ν : Cube n → ℝ, scaledUpperMass 1 ν = Cube.upperMass ν := fun ν => by
    funext S
    simp [scaledUpperMass]
  simp only [PolyList.Valid, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨ν, hν, hlt⟩
    obtain ⟨ν', hν'U, hν'⟩ := mem_closure_iff.1 hν _ (isOpen_eval_scaledUpperMass_neg P 1) hlt
    exact ⟨_, indicatorMomentSet_subset_boundedMomentSet (upperMass_mem_indicatorMomentSet hν'),
      h1 ν' ▸ hν'U⟩
  · rintro ⟨k, hk, hlt⟩
    obtain ⟨ν, hν, rfl⟩ := exists_upperMass_eq_of_mem_boundedMomentSet hk
    refine ⟨ν, subset_closure hν, ?_⟩
    change P.eval (scaledUpperMass 1 ν) < 0
    rwa [h1]

/-! ### The statements -/

/-- **Equations become quadratic inequalities for moments** of `n ≥ 34` functions. -/
theorem momentEquationReduction : MomentEquationReduction := by
  refine fun n hn => ⟨momentInequality hn, (primrec_momentInequality hn).to_comp, fun P =>
    ⟨isHomogeneous_momentInequality hn P, ?_⟩⟩
  have h : P.HasPosRoot ↔ ¬(momentInequality hn P).Valid (boundedMomentSet n) := by
    rw [valid_momentInequality_iff, not_not]
  tfae_have 1 ↔ 2 := h
  tfae_have 2 ↔ 3 := by rw [boundedMomentSet_eq_indicatorMomentSet]
  tfae_have 2 ↔ 4 := by rw [PolyList.valid_closure_iff]
  tfae_finish

/-- **Equations become inequalities of incidence degree two** for the moments of `n ≥ 68`
functions. -/
theorem incidenceTwoEquationReduction : IncidenceTwoEquationReduction := fun n hn =>
  ⟨incidenceInequality n, (primrec_incidenceInequality n).to_comp, fun P =>
    ⟨hasIncidenceDegree_incidenceInequality hn P, by
      rw [valid_incidenceInequality_iff hn, not_not]⟩⟩

/-- **Equations become partition inequalities** for the moments of `m ≥ 136` functions. -/
theorem partitionEquationReduction : PartitionEquationReduction := fun m hm =>
  ⟨partitionInequality m, (primrec_partitionInequality m).to_comp, fun P =>
    ⟨isPartition_partitionInequality hm P, by rw [valid_partitionInequality_iff hm, not_not]⟩⟩

/-- **The violated quadratic inequalities for moments are complete**, for every `n ≥ 34`. -/
theorem momentViolationComplete : MomentViolationComplete := fun n hn =>
  ⟨REPred.and ((PolyList.primrecPred_isHomogeneous 2).computablePred).to_re
    (rePred_not_valid_boundedMomentSet n), fun _ _ _ hp =>
      hp.manyOneReducible_hasPosRoot.trans ⟨momentInequality hn,
        (primrec_momentInequality hn).to_comp, fun P => by
          simp only [isHomogeneous_momentInequality, valid_momentInequality_iff, not_not,
            true_and]⟩⟩

/-- **The violated inequalities of incidence degree two are complete**, for every `n ≥ 68`. -/
theorem incidenceTwoViolationComplete : IncidenceTwoViolationComplete := fun n hn =>
  ⟨REPred.and (PolyList.primrecPred_hasIncidenceDegree n 2).computablePred.to_re (momentViolationRE n),
    fun _ _ _ hp => hp.manyOneReducible_hasPosRoot.trans ⟨incidenceInequality n,
      (primrec_incidenceInequality n).to_comp, fun P => by
        simp only [hasIncidenceDegree_incidenceInequality hn, valid_incidenceInequality_iff hn,
          not_not, true_and]⟩⟩

/-- **The violated partition inequalities are complete**, for every `m ≥ 136`. -/
theorem partitionViolationComplete : PartitionViolationComplete := fun m hm =>
  ⟨REPred.and (PolyList.computablePred_isPartition m).to_re (momentViolationRE m),
    fun _ _ _ hp => hp.manyOneReducible_hasPosRoot.trans ⟨partitionInequality m,
      (primrec_partitionInequality m).to_comp, fun P => by
        simp only [isPartition_partitionInequality hm, valid_partitionInequality_iff hm, not_not,
          true_and]⟩⟩

/-- **Every program as a partition inequality** for the moments of `m ≥ 136` functions. -/
theorem partitionInequalityOfProgram : PartitionInequalityOfProgram := by
  intro m hm
  obtain ⟨Q, hQ, -, h⟩ := exists_primrec_haltSet_iff_hasPosRoot
  refine ⟨fun c => partitionInequality m (Q (Encodable.encode c)),
    ((primrec_partitionInequality m).comp (hQ.comp Primrec.encode)).to_comp, fun c =>
      ⟨isPartition_partitionInequality hm _, ?_⟩⟩
  rw [valid_partitionInequality_iff hm, ← h, Code.haltSet, Denumerable.ofNat_encode]

end PosetLaws.Undecidability
