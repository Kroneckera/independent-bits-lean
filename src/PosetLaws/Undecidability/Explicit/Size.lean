/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Explicit.Cube

/-!
# The number of squares in the inequality of an equation

The inequality `∑ Lⱼ(μ)² ≥ Z(μ)²` that belongs to an integer polynomial `P` has the same number of
squares for every `P`, namely `6 510 389` (`length_cubeInequality`), and the form `Z` does not
depend on `P` (`cubeInequality_snd`). So only the coefficients of the forms `Lⱼ` carry the equation.

The quadratic system of an equation has `324` equations with `308` products
(`length_equationSystem`, `products_equationSystem`), and every equation and every product of a
system adds a fixed number of squares to the squares that do not depend on the system
(`length_dispRes`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

/-! ### The size of the system -/

theorem QuadSystem.length_assemble : ∀ (gs : List (QuadSystem × ℕ × List ℕ)) (base : ℕ),
    (QuadSystem.assemble base gs).length = (gs.map fun g => g.1.length).sum
  | [], _ => rfl
  | g :: gs, base => by
    rw [QuadSystem.assemble, List.length_append, QuadSystem.length_assemble gs, List.map_cons,
      List.sum_cons, QuadSystem.rename, List.length_map]

/-- The system of every equation consists of `324` equations. -/
theorem length_equationSystem (P : PolyList ℕ) : (equationSystem P).length = 324 := by
  have h1 : Packing.mainSys.length = 54 := by rfl
  have h2 : powSys.length = 29 := by rfl
  simp [equationSystem, Packing.pack, Packing.regSystem, Packing.pins, Packing.packParams,
    QuadSystem.length_assemble, Packing.gadgets, h1, h2]

/-- The system of every equation has `308` products. -/
theorem products_equationSystem (P : PolyList ℕ) : (equationSystem P).products = 308 := by
  rw [equationSystem, Packing.pack, Packing.regSystem, QuadSystem.products_append_assemble,
    QuadSystem.products_append, Packing.mainSys_products, Packing.pins_products]
  simp [Packing.gadgets, powSys_products]

/-! ### The number of squares -/

theorem length_gateRes (γ : ℕ) (a b : List Term) (β : ℤ) : (gateRes γ a b β).length = 4 := rfl

/-- The number of display residuals of a system. -/
theorem length_dispRes (S : QuadSystem) :
    (dispRes S).length = 1981889 + 4 * S.products + S.length := by
  have htab : ∀ i, (tabResOf i).length = 70 := fun i => by
    simp [tabResOf, List.length_flatMap]
    rfl
  have hcmp : ∀ i, (cmpResOf i).length = 4096 := fun i => by
    rw [cmpResOf, List.length_map, payList, length_cubeList]
    norm_num
  have hfix : fixedRes.length = 1981889 := by
    simp only [fixedRes, regRes, chainRes, pairRes, forceRes, recRes, tabRes, cmpRes, nReg,
      List.length_append, List.length_flatMap, List.length_map, List.length_range, length_gateRes,
      htab, hcmp, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      smul_eq_mul]
  have hocc : (occs S).length = S.products := by
    rw [occs, List.length_flatMap, QuadSystem.products]
  simp only [dispRes, prodRes, eqRes, List.length_append, List.length_flatMap, List.length_map,
    List.length_range, length_gateRes, hfix, hocc, List.map_const', List.sum_replicate,
    smul_eq_mul]
  ring

/-- **The number of squares** in the inequality of an equation is the same for all equations. -/
theorem length_cubeInequality {m : ℕ} (hm : 34 ≤ m) (P : PolyList ℕ) :
    (cubeInequality hm P).1.length = 6510389 := by
  have htag : tagRes.length = 2 ^ 22 := by rw [tagRes, List.length_map, tagList, length_cubeList]
  have hnb : nbRes.length = 332640 := by
    simp only [nbRes, numDisplays, List.length_flatMap, List.length_map, List.length_range,
      List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [cubeInequality, liftInstance, systemInequality, instanceOf, residuals, List.length_map,
    List.length_append, htag, hnb, length_dispRes, products_equationSystem, length_equationSystem]
  norm_num

end PosetLaws.Undecidability
