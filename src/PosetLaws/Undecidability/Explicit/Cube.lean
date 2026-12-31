/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Equation
public import PosetLaws.Undecidability.Explicit.Equation
public import PosetLaws.Undecidability.Explicit.Statements
public import PosetLaws.Undecidability.QuadValidity.Computability
public import PosetLaws.Undecidability.QuadValidity.Converse
public import PosetLaws.Undecidability.QuadValidity.Violation
public import PosetLaws.Undecidability.QuadValidity.Witness

/-!
# Equations as inequalities for image laws on a cube

`cubeInequality hm P` is the inequality `∑ Lⱼ(μ)² ≥ Z(μ)²` for laws `μ` on `m ≥ 34` bits that
belongs to an integer polynomial `P`: it fails for some image law of independent bits exactly if `P`
has a zero in positive integers (`tfae_cubeInequality`). It is a program without choice, and it is
primitive recursive (`primrec_cubeInequality`).

The program works in three steps. The equation becomes a quadratic system `S` of bounded size
(`equationSystem`). The display construction gives linear forms `r` and `z` in the masses of a law
on `34` bits, such that `S` is soluble exactly if `h² ∑ r² < z²` for some law; here `h` is any
number with `h ≥ penalty S = (2⁹⁸ (K + 1))³`, and `K` is the sum of the absolute values of the
coefficients of `S`. So one takes the forms `Lⱼ = h rⱼ` with `h = penalty S` (`systemInequality`).
At last, a law on `m` bits is read through its first `34` bits.
-/

@[expose] public section

open Nat.Partrec (Code)
namespace PosetLaws.Undecidability

/-! ### The inequality of a system -/

/-- **The display construction**: for `h ≥ penalty S` the instance `(S, h)` is valid on `B 34`
exactly if the small system `S` has no solution. -/
theorem quadValid_instanceOf_iff_not_soluble {S : QuadSystem} (hS : S.Small) {h : ℕ}
    (hh : penalty S ≤ h) : QuadValid 34 (instanceOf S h) ↔ ¬S.Soluble :=
  ⟨fun hv hsol => not_quadValid_instanceOf hS hsol h hv, fun hns =>
    not_not.1 fun hv => hns (soluble_of_not_quadValid hS hh hv)⟩

/-- The inequality `∑ (h r)² ≥ z²` of a quadratic system, with the penalty `h = penalty S`. -/
def systemInequality (S : QuadSystem) : List (LinForm (Cube 34)) × LinForm (Cube 34) :=
  instanceOf S (penalty S)

/-! ### The inequality of an equation -/

/-- **The inequality of the equation `P = 0`** for laws on `m ≥ 34` bits. -/
def cubeInequality {m : ℕ} (hm : 34 ≤ m) (P : PolyList ℕ) : List (LinForm (Cube m)) × LinForm (Cube m) :=
  liftInstance hm (systemInequality (equationSystem P))

variable {m : ℕ} (hm : 34 ≤ m)

/-- The form `Z` of the inequality does not depend on the equation. -/
theorem cubeInequality_snd (P : PolyList ℕ) : (cubeInequality hm P).2 = zForm.lift hm := by
  simp only [cubeInequality, liftInstance, systemInequality, instanceOf]

/-- The form `Z` of the inequality has nonnegative coefficients. -/
theorem cubeInequality_snd_nonneg (P : PolyList ℕ) : ∀ t ∈ (cubeInequality hm P).2, 0 ≤ t.2 := by
  rw [cubeInequality_snd]
  exact (LinForm.forall_lift_nonneg_iff hm _).2 zForm_nonneg

theorem quadValid_cubeInequality_iff (P : PolyList ℕ) :
    QuadValid m (cubeInequality hm P) ↔ ¬P.HasPosRoot := by
  rw [cubeInequality, quadValid_liftInstance_iff,
    systemInequality, quadValid_instanceOf_iff_not_soluble (small_equationSystem P) le_rfl,
    soluble_equationSystem_iff]

/-- **Equations become inequalities.** An integer polynomial `P` has a zero in positive integers
exactly if its inequality fails for some image law, and exactly if it fails for some law in the
closure of the image laws. -/
theorem tfae_cubeInequality (P : PolyList ℕ) :
    [P.HasPosRoot,
      ∃ μ ∈ finiteImageLaws (Cube m), oneNegSquare (cubeInequality hm P) μ < 0,
      ∃ μ ∈ closure (finiteImageLaws (Cube m)),
        oneNegSquare (cubeInequality hm P) μ < 0].TFAE := by
  have h := quadValid_cubeInequality_iff hm P
  have h13 : P.HasPosRoot ↔ ∃ μ ∈ closure (finiteImageLaws (Cube m)),
      oneNegSquare (cubeInequality hm P) μ < 0 := by
    rw [← not_iff_not, ← h]
    simp [QuadValid]
  have h12 : P.HasPosRoot ↔ ∃ μ ∈ finiteImageLaws (Cube m),
      oneNegSquare (cubeInequality hm P) μ < 0 := by
    rw [← not_iff_not, ← h, quadraticValidityFinite]
    simp
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-! ### The algorithm -/

theorem primrec_coeffSize : Primrec QuadSystem.coeffSize := by
  have hnat {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
      Primrec fun a => (f a).natAbs := Primrec.int_natAbs.comp hf
  exact Primrec.list_sum (Primrec.list_map Primrec.id (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.list_sum (Primrec.list_map (Primrec.fst.comp Primrec.snd)
      (hnat (Primrec.fst.comp Primrec.snd)).to₂))
    (Primrec.list_sum (Primrec.list_map (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (hnat (Primrec.fst.comp Primrec.snd)).to₂)))
    (hnat (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)

theorem primrec_penalty : Primrec penalty :=
  Primrec.nat_pow.comp (Primrec.nat_mul.comp (Primrec.const _)
    (Primrec.succ.comp primrec_coeffSize)) (Primrec.const 3)

theorem primrec_systemInequality : Primrec systemInequality :=
  primrec_instanceOf.comp Primrec.id primrec_penalty

/-- The inequality of an equation is a primitive recursive function of the equation. -/
theorem primrec_cubeInequality : Primrec (cubeInequality hm) :=
  (primrec_liftInstance hm).comp (primrec_systemInequality.comp primrec_equationSystem)

/-! ### The statements -/

/-- **Equations become inequalities for image laws** on `m ≥ 34` bits. -/
theorem cubeEquationReduction : CubeEquationReduction := fun _ hm =>
  ⟨cubeInequality hm, (primrec_cubeInequality hm).to_comp, fun P =>
    ⟨cubeInequality_snd_nonneg hm P, tfae_cubeInequality hm P⟩⟩

/-- **The violated inequalities for image laws are complete** among the computably enumerable
sets, for every `m ≥ 34`. -/
theorem cubeViolationComplete : CubeViolationComplete := by
  intro m hm
  refine ⟨REPred.and computablePred_snd_nonneg.to_re (quadraticViolationRE m),
    fun α _ p hp => ?_⟩
  exact hp.manyOneReducible_hasPosRoot.trans
    ⟨cubeInequality hm, (primrec_cubeInequality hm).to_comp, fun P => by
      change _ ↔ (∀ t ∈ (cubeInequality hm P).2, 0 ≤ t.2) ∧ ¬QuadValid m (cubeInequality hm P)
      rw [and_iff_right (cubeInequality_snd_nonneg hm P), quadValid_cubeInequality_iff, not_not]⟩

/-- **Every program as an inequality for image laws** on `m ≥ 34` bits. -/
theorem cubeInequalityOfProgram : CubeInequalityOfProgram := by
  intro m hm
  obtain ⟨Q, hQ, -, h⟩ := exists_primrec_haltSet_iff_hasPosRoot
  refine ⟨fun c => cubeInequality hm (Q (Encodable.encode c)),
    ((primrec_cubeInequality hm).comp (hQ.comp Primrec.encode)).to_comp, fun c =>
      ⟨cubeInequality_snd_nonneg hm _, ?_⟩⟩
  rw [quadValid_cubeInequality_iff, ← h, Code.haltSet, Denumerable.ofNat_encode]

end PosetLaws.Undecidability
