/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.NineUnknowns.Degree
public import Mrdp.Jones.UniversalPair

/-!
# The universal pair `(9, 306000 · 5⁵⁸ + 29196)`

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), Theorem 4, announces
the universal pair `(9, 1.6 · 10⁴⁵)`: his polynomial `M₂` of (3.14) has degree `47216 · 5^ν + 9728`
for a representation with `ν = 58` unknowns of degree `4` (p. 563). This file proves the pair
`(9, 306000 · 5⁵⁸ + 29196)` (`Mrdp.JonesNineUnknownsPair`), about `1.06 · 10⁴⁶`, for the polynomial
of (3.14) as built in `Mrdp.Jones.NineUnknowns`.

Every recursively enumerable set has a representation of degree `4` with `58` unknowns that is at
least `1` when the unknowns vanish (`Mrdp.Jones.UniversalPair.exists_rep_fiftyEight`, from the pair
`(58, 4)`). The polynomial of (3.14) built from it (`Mrdp.Jones.NineUnknowns.nineUnknownsPoly`) has
a zero in positive integers exactly for the members of the set
(`Mrdp.Jones.NineUnknowns.Setup.rep_iff_exists_eval_nineUnknownsPoly`) and degree at most
`306000 · 5⁵⁸ + 29196` (`Mrdp.Jones.NineUnknowns.totalDegree_nineUnknownsPoly_le`); shifting the
nine unknowns by `1` (`MvPolynomial.totalDegree_aeval_X_add_C_le`) gives natural unknowns.

The degree bound is kept symbolic: no proof evaluates `5 ^ 58`.

## Main statements

* `Mrdp.Jones.jonesNineUnknownsPair`: the pair `(9, 306000 · 5⁵⁸ + 29196)` is universal.
-/

@[expose] public section

open Finset MvPolynomial

namespace Mrdp.Jones

open NineUnknowns

/-- **Nine unknowns with a degree bound** (Jones (1982), Theorem 4 announces `(9, 1.6 · 10⁴⁵)`):
every recursively enumerable set is the set of positive `x` for which a fixed polynomial of degree
at most `306000 · 5⁵⁸ + 29196` in `x` and `9` unknowns has a zero in natural numbers. -/
theorem jonesNineUnknownsPair : JonesNineUnknownsPair := by
  intro W hW
  obtain ⟨P, hdeg, hone, hrep⟩ := UniversalPair.exists_rep_fiftyEight W hW
  let d := Setup.ofPoly P hdeg hone
  -- the shift `u = z + 1` of the nine unknowns
  let c : Fin 10 → ℤ := Fin.cons 0 fun _ => 1
  refine ⟨aeval (fun i => X i + C (c i)) (nineUnknownsPoly d),
    (totalDegree_aeval_X_add_C_le c _).trans (totalDegree_nineUnknownsPoly_le d), fun x _ => ?_⟩
  have hshift : ∀ z : Fin 9 → ℕ,
      (fun i => (Fin.cons (x : ℤ) (fun i => (z i : ℤ)) : Fin 10 → ℤ) i + c i) =
        Fin.cons (x : ℤ) fun i => ((z i + 1 : ℕ) : ℤ) := by
    intro z
    funext i
    cases i using Fin.cases <;> simp [c]
  rw [hrep x]
  change d.Rep x ↔ _
  rw [d.rep_iff_exists_eval_nineUnknownsPoly x]
  simp only [eval_aeval_X_add_C, hshift]
  constructor
  · rintro ⟨u, hu, h0⟩
    refine ⟨fun i => u i - 1, ?_⟩
    have hu' : (fun i => ((u i - 1 + 1 : ℕ) : ℤ)) = fun i => (u i : ℤ) :=
      funext fun i => by rw [Nat.sub_add_cancel (hu i)]
    rw [hu']
    exact h0
  · rintro ⟨z, hz⟩
    exact ⟨fun i => z i + 1, fun i => Nat.succ_pos _, hz⟩

end Mrdp.Jones
