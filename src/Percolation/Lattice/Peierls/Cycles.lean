/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Percolation.Lattice.Basic
public import Percolation.Tools.Combinatorics.MinimalCutset

/-!
# The unit squares generate the cycles of `ℤ^d`

Outline: `GUIDE.md` §12.9.

* `Lattice.exists_potential`: a function on the bonds of `ℤ^d` with values in an abelian group that
  is closed, that is, has equal sums along the two halves of every unit square, is the gradient of a
  function on the sites.
* `Lattice.unitSquare`: the unit squares as closed walks;
  `Lattice.cyclesSpannedBy_unitSquare`: they generate all cycles modulo 2.
* `Lattice.reflTransGen_of_minimal_edges`, `Lattice.reflTransGen_of_minimal_vertices`: a minimal
  set of bonds, or of sites, that separates two sites of `ℤ^d` is connected by steps inside unit
  squares.

These statements are not needed for the bound of the critical bias: the Peierls argument of
`Percolation.Lattice.Peierls.Main` runs in a square through two sites and uses chains of bad sites
there (`Percolation.Lattice.Peierls.Square`).
-/

@[expose] public section

namespace Percolation.Lattice

open SimpleGraph

variable {d : ℕ}

/-- A subgroup that contains the coordinate steps is everything. -/
theorem mem_of_forall_step_mem {Q : AddSubgroup (Site d)} (h : ∀ i, step i ∈ Q) (x : Site d) :
    x ∈ Q := by
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => ?_
  have : Pi.single i (x i) = x i • step i := by
    rw [step, ← Pi.single_smul, smul_eq_mul, mul_one]
  exact this ▸ Q.zsmul_mem (h i) _

/-- **Closed functions on the bonds of `ℤ^d` are gradients.** Let `h i z` be the value at the bond
from `z` to `z + eᵢ`, in an abelian group. If the sums along the two halves of every unit square
agree, then `h` is the gradient of a function `g` on the sites.

The proof lets `ℤ^d` act on `ℤ^d × A` by the commuting permutations
`(z, a) ↦ (z + eᵢ, a + h i z)`; the orbit of `(0, 0)` is the graph of `g`. -/
theorem exists_potential {A : Type*} [AddCommGroup A] (h : Fin d → Site d → A)
    (hh : ∀ i j, i ≠ j → ∀ z, h i z + h j (z + step i) = h j z + h i (z + step j)) :
    ∃ g : Site d → A, ∀ i z, g (z + step i) = g z + h i z := by
  let T : Fin d → Equiv.Perm (Site d × A) := fun i =>
    { toFun := fun q => (q.1 + step i, q.2 + h i q.1)
      invFun := fun q => (q.1 - step i, q.2 - h i (q.1 - step i))
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hT : Pairwise fun i j => ∀ m n : Multiplicative ℤ,
      Commute (zpowersHom _ (T i) m) (zpowersHom _ (T j) n) := fun i j hij m n => by
    refine Commute.zpow_zpow (Equiv.ext fun q => Prod.ext (add_right_comm _ _ _) ?_) _ _
    change q.2 + h j q.1 + h i (q.1 + step j) = q.2 + h i q.1 + h j (q.1 + step i)
    rw [add_assoc, add_assoc, hh i j hij]
  let Φ : Multiplicative (Site d) →* Equiv.Perm (Site d × A) :=
    (MonoidHom.noncommPiCoprod (fun i => zpowersHom _ (T i)) hT).comp
      (MulEquiv.funMultiplicative (Fin d) ℤ).toMonoidHom
  have hΦ : ∀ i, Φ (.ofAdd (step i)) = T i := fun i => by
    have : MulEquiv.funMultiplicative (Fin d) ℤ (.ofAdd (step i)) =
        Pi.mulSingle i (.ofAdd (1 : ℤ)) := funext fun j => by
      rcases eq_or_ne j i with rfl | hji
      · simp [step]
      · simp [step, hji]
    refine (congrArg (MonoidHom.noncommPiCoprod _ hT) this).trans ?_
    rw [MonoidHom.noncommPiCoprod_mulSingle, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  let Q : AddSubgroup (Site d) :=
    { carrier := {x | ∀ q, (Φ (.ofAdd x) q).1 = q.1 + x}
      zero_mem' := fun q => by simp
      add_mem' := fun {x y} hx hy q => by
        rw [ofAdd_add, map_mul, Equiv.Perm.mul_apply, hx, hy, add_assoc, add_comm y]
      neg_mem' := fun {x} hx q => by
        have := hx (Φ (.ofAdd (-x)) q)
        rw [← Equiv.Perm.mul_apply, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one,
          Equiv.Perm.one_apply] at this
        rw [this, add_neg_cancel_right] }
  have hQ : ∀ x, (Φ (.ofAdd x) (0, 0)).1 = x := fun x =>
    (mem_of_forall_step_mem (Q := Q) (fun i q => by rw [hΦ]; rfl) x (0, 0)).trans (zero_add x)
  refine ⟨fun x => (Φ (.ofAdd x) (0, 0)).2, fun i z => ?_⟩
  change (Φ (.ofAdd (z + step i)) (0, 0)).2 = _
  rw [add_comm, ofAdd_add, map_mul, Equiv.Perm.mul_apply, hΦ]
  exact congrArg (fun w => _ + h i w) (hQ z)

/-- The unit square with the corner `z` in the directions `i ≠ j`, as a closed walk
`z, z + eᵢ, z + eᵢ + eⱼ, z + eⱼ, z`. -/
def unitSquare (q : Site d × {p : Fin d × Fin d // p.1 ≠ p.2}) : (graph d).Walk q.1 q.1 :=
  .cons (adj_add_step q.1 q.2.val.1) <| .cons (adj_add_step _ q.2.val.2) <|
    .cons (v := q.1 + step q.2.val.2)
      (by rw [add_right_comm]; exact (adj_add_step _ q.2.val.1).symm) <|
    .cons (adj_add_step q.1 q.2.val.2).symm .nil

/-- **The unit squares generate the cycles of `ℤ^d` modulo 2.** -/
theorem cyclesSpannedBy_unitSquare : CyclesSpannedBy (unitSquare (d := d)) := by
  refine cyclesSpannedBy_iff.2 fun f hf x w => ?_
  obtain ⟨g, hg⟩ := exists_potential (fun i z => f s(z, z + step i)) fun i j hij z => by
    have := hf (z, ⟨(i, j), hij⟩)
    simp only [unitSquare, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at this
    rw [← add_assoc, CharTwo.add_eq_zero] at this
    rw [this, add_comm, Sym2.eq_swap, add_right_comm z, Sym2.eq_swap (a := z + step j + step i)]
  rw [w.sum_map_edges (g := g), CharTwo.add_self_eq_zero]
  intro u v huv
  obtain ⟨i, rfl | rfl⟩ := graph_adj.1 huv
  · rw [hg, CharTwo.add_cancel_left]
  · rw [hg, add_right_comm, CharTwo.add_self_eq_zero, zero_add, Sym2.eq_swap]

/-- **Minimal sets of bonds that separate two sites of `ℤ^d` are connected** by steps between bonds
of a common unit square. -/
theorem reflTransGen_of_minimal_edges {x y : Site d} {S : Set (Sym2 (Site d))}
    (hS : Minimal (fun S => ∀ w : (graph d).Walk x y, ∃ e ∈ w.edges, e ∈ S) S)
    {e e' : Sym2 (Site d)} (he : e ∈ S) (he' : e' ∈ S) :
    Relation.ReflTransGen (fun e e' => e ∈ S ∧ e' ∈ S ∧
      ∃ q, e ∈ (unitSquare q).edges ∧ e' ∈ (unitSquare q).edges) e e' :=
  cyclesSpannedBy_unitSquare.reflTransGen_of_minimal_edges hS he he'

/-- **Minimal sets of sites that separate two sites of `ℤ^d` are connected** by steps between
corners of a common unit square. -/
theorem reflTransGen_of_minimal_vertices {x y : Site d} {S : Set (Site d)}
    (hS : Minimal (fun S => ∀ w : (graph d).Walk x y, ∃ v ∈ w.support, v ∈ S) S) {v v' : Site d}
    (hv : v ∈ S) (hv' : v' ∈ S) :
    Relation.ReflTransGen (fun v v' => v ∈ S ∧ v' ∈ S ∧
      ∃ q, v ∈ (unitSquare q).support ∧ v' ∈ (unitSquare q).support) v v' :=
  cyclesSpannedBy_unitSquare.reflTransGen_of_minimal_vertices hS hv hv'

end Percolation.Lattice
