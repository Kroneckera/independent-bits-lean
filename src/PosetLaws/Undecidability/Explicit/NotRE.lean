/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Explicit.Moments

/-!
# The valid inequalities are not computably enumerable

For each class of laws and of functions there is an algorithm that turns an integer polynomial into
an inequality, which is valid exactly if the polynomial has no zero in positive integers
(`Explicit/Cube`, `Explicit/Moments`). Hence the valid inequalities are not computably enumerable
(`not_rePred_of_iff_not_hasPosRoot`), and validity is not decidable. The statements are in
`Undecidability/Statements` and `Moments/Statements`:

* `quadraticValidityNotRE`, `quadraticValidityUndecidable`: inequalities `∑ Lⱼ(μ)² ≥ Z(μ)²` for the
  image laws on `m ≥ 34` bits (GUIDE.md §6);
* `momentQuadraticValidityNotRE`: homogeneous quadratic inequalities for the moments of `n ≥ 34`
  increasing functions with values in `[0, 1]` (GUIDE.md §10);
* `incidenceTwoValidityNotRE`: inequalities of incidence degree two for `n ≥ 68` functions;
* `partitionValidityNotRE`, `partitionValidityUndecidable`: partition inequalities for `m ≥ 136`
  functions; no sound computably enumerable certificate system proves all the valid ones
  (`partitionNoCompleteCertificates`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-! ### Image laws on cubes -/

/-- **For every `m ≥ 34`, the valid instances on `U(B m)` whose form `Z` has nonnegative
coefficients are not computably enumerable.** -/
theorem quadraticValidityNotRE : QuadraticValidityNotRE := fun _ hm =>
  not_rePred_of_iff_not_hasPosRoot (primrec_cubeInequality hm).to_comp fun P => by
    rw [and_iff_right (cubeInequality_snd_nonneg hm P), quadValid_cubeInequality_iff]

/-- **Quadratic validity on `U(B m)` is undecidable for every `m ≥ 34`**: it is not decidable,
its valid instances are not computably enumerable, and it is not decidable among the instances
whose form `Z` has nonnegative coefficients. -/
theorem quadraticValidityUndecidable : QuadraticValidityUndecidable := fun m hm =>
  have hre : ¬REPred (QuadValid m) := not_rePred_of_iff_not_hasPosRoot
    (primrec_cubeInequality hm).to_comp (quadValid_cubeInequality_iff hm)
  ⟨fun h => hre h.to_re, hre, fun h => quadraticValidityNotRE m hm h.to_re⟩

/-! ### Moments of increasing functions -/

/-- For every `n ≥ 34` the homogeneous quadratic inequalities valid for the moments of `n`
increasing functions with values in `[0, 1]` are not computably enumerable. -/
theorem momentQuadraticValidityNotRE : MomentQuadraticValidityNotRE := fun _ hn =>
  not_rePred_of_iff_not_hasPosRoot (primrec_momentInequality hn).to_comp fun P => by
    rw [and_iff_right (isHomogeneous_momentInequality hn P), valid_momentInequality_iff]

/-- For every `n ≥ 68` the valid inequalities of incidence degree two are not computably
enumerable. -/
theorem incidenceTwoValidityNotRE : IncidenceTwoValidityNotRE := fun n hn =>
  not_rePred_of_iff_not_hasPosRoot (primrec_incidenceInequality n).to_comp fun P => by
    rw [and_iff_right (hasIncidenceDegree_incidenceInequality hn P),
      valid_incidenceInequality_iff hn]

/-- **For every `m ≥ 136` the valid partition inequalities are not computably enumerable.** -/
theorem partitionValidityNotRE : PartitionValidityNotRE := fun m hm =>
  not_rePred_of_iff_not_hasPosRoot (primrec_partitionInequality m).to_comp fun P => by
    rw [and_iff_right (isPartition_partitionInequality hm P), valid_partitionInequality_iff hm]

/-- **Validity for the moments of `m ≥ 136` functions is undecidable**, also among partition
polynomials. -/
theorem partitionValidityUndecidable : PartitionValidityUndecidable := fun m hm =>
  have hre : ¬REPred fun P : MomentPoly m => P.Valid (momentSet m) :=
    not_rePred_of_iff_not_hasPosRoot (primrec_partitionInequality m).to_comp
      (valid_partitionInequality_iff hm)
  ⟨fun h => hre h.to_re, hre, fun h => partitionValidityNotRE m hm h.to_re⟩

/-- **No complete certificates**: no sound computably enumerable certificate relation proves
all valid partition inequalities, for `m ≥ 136`. -/
theorem partitionNoCompleteCertificates : PartitionNoCompleteCertificates := by
  intro m hm C _ proves hre hsound
  by_contra! hcon
  exact partitionValidityNotRE m hm
    ((REPred.and (PolyList.computablePred_isPartition m).to_re (REPred.exists hre)).of_eq
      fun P => ⟨fun ⟨hP, c, hc⟩ => ⟨hP, hsound P c hP hc⟩, fun ⟨hP, hv⟩ => ⟨hP, hcon P hP hv⟩⟩)

end PosetLaws.Undecidability
