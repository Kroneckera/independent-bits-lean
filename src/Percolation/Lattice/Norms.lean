/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Finset
public import Percolation.Lattice.Defs

/-!
# Norms, boxes and spheres of the lattice `ℤ^d`

Outline: `GUIDE.md` §12.1.

* `Lattice.supNorm` and `Lattice.oneNorm` are integer-valued norms of a site: they vanish only at
  `0`, are subadditive, and are homogeneous for integer multiples. They satisfy
  `supNorm x ≤ oneNorm x ≤ d * supNorm x` (`supNorm_le_oneNorm`, `oneNorm_le_mul_supNorm`).
* `Lattice.exists_oneNorm_add_one`: a site `x ≠ 0` has a neighbour with a smaller `ℓ¹` norm, so
  `oneNorm x` is the least number of steps from `0` to `x`.
* `Lattice.mem_box`, `Lattice.mem_sphere`: the box and the sphere of radius `n` of the sup norm;
  `Lattice.card_box`: the box has `(2 n + 1) ^ d` sites; `Lattice.card_sphere_succ`,
  `Lattice.card_sphere_le`, `Lattice.card_sphere_le_mul`: the number of sites of a sphere.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Coordinate steps -/

/-- The coordinates of a step. -/
theorem step_apply (i j : Fin d) : step i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

/-- The step `eᵢ` has the coordinate `1` in the direction `i`. -/
@[simp]
theorem step_self (i : Fin d) : step i i = 1 :=
  Pi.single_eq_same i 1

/-- The step `eᵢ` has the coordinate `0` in the other directions. -/
theorem step_of_ne {i j : Fin d} (h : j ≠ i) : step i j = 0 :=
  Pi.single_eq_of_ne h 1

/-- A step is not `0`. -/
@[simp]
theorem step_ne_zero (i : Fin d) : step i ≠ 0 :=
  Pi.single_ne_zero_iff.2 one_ne_zero

/-- Steps in different directions are different. -/
theorem step_injective : Function.Injective (step : Fin d → Site d) := fun i j h => by
  by_contra hij
  simpa [step_of_ne hij] using congrFun h i

/-- A signed step is not `0`. -/
theorem units_smul_step_ne_zero (i : Fin d) (σ : ℤˣ) : (σ : ℤ) • step i ≠ 0 :=
  smul_ne_zero σ.ne_zero (step_ne_zero i)

/-! ### The sup norm -/

/-- The absolute value of a coordinate is at most the sup norm. -/
theorem natAbs_le_supNorm (x : Site d) (i : Fin d) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

/-- The sup norm is at most `n` when all coordinates are. -/
theorem supNorm_le_iff {x : Site d} {n : ℕ} : supNorm x ≤ n ↔ ∀ i, (x i).natAbs ≤ n := by
  simp [supNorm]

/-- In a positive dimension the sup norm is the absolute value of a coordinate. -/
theorem exists_natAbs_eq_supNorm (hd : 0 < d) (x : Site d) : ∃ i, (x i).natAbs = supNorm x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => (x i).natAbs
  exact ⟨i, hi.symm⟩

/-- The sup norm of `0`. -/
@[simp]
theorem supNorm_zero : supNorm (0 : Site d) = 0 :=
  Nat.le_zero.1 (supNorm_le_iff.2 fun i => by simp)

/-- The sup norm vanishes only at `0`. -/
@[simp]
theorem supNorm_eq_zero {x : Site d} : supNorm x = 0 ↔ x = 0 :=
  ⟨fun h => funext fun i => Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h ▸ natAbs_le_supNorm x i)),
    fun h => h ▸ supNorm_zero⟩

/-- The sup norm of `-x`. -/
@[simp]
theorem supNorm_neg (x : Site d) : supNorm (-x) = supNorm x := by
  simp [supNorm]

/-- The sup norm is subadditive. -/
theorem supNorm_add_le (x y : Site d) : supNorm (x + y) ≤ supNorm x + supNorm y :=
  supNorm_le_iff.2 fun i => (Int.natAbs_add_le _ _).trans
    (add_le_add (natAbs_le_supNorm x i) (natAbs_le_supNorm y i))

/-- The sup norm of a difference. -/
theorem supNorm_sub_le (x y : Site d) : supNorm (x - y) ≤ supNorm x + supNorm y := by
  simpa [sub_eq_add_neg] using supNorm_add_le x (-y)

/-- The sup norm is homogeneous for integer multiples. -/
theorem supNorm_zsmul (m : ℤ) (x : Site d) : supNorm (m • x) = m.natAbs * supNorm x := by
  simp only [supNorm, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul]
  exact (Finset.mul_sup₀ _ _ _).symm

/-- The sup norm is homogeneous for natural multiples. -/
theorem supNorm_nsmul (n : ℕ) (x : Site d) : supNorm (n • x) = n * supNorm x := by
  simpa using supNorm_zsmul (n : ℤ) x

/-- A step has the sup norm `1`. -/
@[simp]
theorem supNorm_step (i : Fin d) : supNorm (step i) = 1 := by
  refine le_antisymm (supNorm_le_iff.2 fun j => ?_) (by simpa using natAbs_le_supNorm (step i) i)
  rw [step_apply]
  split_ifs <;> simp

/-- The sup norm of a multiple of a step. -/
theorem supNorm_nsmul_step (n : ℕ) (i : Fin d) : supNorm (n • step i) = n := by
  rw [supNorm_nsmul, supNorm_step, mul_one]

/-! ### The `ℓ¹` norm -/

/-- The `ℓ¹` norm of `0`. -/
@[simp]
theorem oneNorm_zero : oneNorm (0 : Site d) = 0 := by
  simp [oneNorm]

/-- The `ℓ¹` norm vanishes only at `0`. -/
@[simp]
theorem oneNorm_eq_zero {x : Site d} : oneNorm x = 0 ↔ x = 0 := by
  simp [oneNorm, funext_iff]

/-- The `ℓ¹` norm of `-x`. -/
@[simp]
theorem oneNorm_neg (x : Site d) : oneNorm (-x) = oneNorm x := by
  simp [oneNorm]

/-- The `ℓ¹` norm is subadditive. -/
theorem oneNorm_add_le (x y : Site d) : oneNorm (x + y) ≤ oneNorm x + oneNorm y := by
  rw [oneNorm, oneNorm, oneNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

/-- The `ℓ¹` norm of a difference. -/
theorem oneNorm_sub_le (x y : Site d) : oneNorm (x - y) ≤ oneNorm x + oneNorm y := by
  simpa [sub_eq_add_neg] using oneNorm_add_le x (-y)

/-- The `ℓ¹` norm is homogeneous for integer multiples. -/
theorem oneNorm_zsmul (m : ℤ) (x : Site d) : oneNorm (m • x) = m.natAbs * oneNorm x := by
  simp [oneNorm, Int.natAbs_mul, Finset.mul_sum]

/-- The `ℓ¹` norm is homogeneous for natural multiples. -/
theorem oneNorm_nsmul (n : ℕ) (x : Site d) : oneNorm (n • x) = n * oneNorm x := by
  simpa using oneNorm_zsmul (n : ℤ) x

/-- A step has the `ℓ¹` norm `1`. -/
@[simp]
theorem oneNorm_step (i : Fin d) : oneNorm (step i) = 1 := by
  simp [oneNorm, step_apply, apply_ite Int.natAbs]

/-- The `ℓ¹` norm of a combination of two different steps. -/
theorem oneNorm_zsmul_step_add_zsmul_step {i j : Fin d} (hij : i ≠ j) (a b : ℤ) :
    oneNorm (a • step i + b • step j) = a.natAbs + b.natAbs := by
  have h : ∀ k, ((a • step i + b • step j) k).natAbs =
      (if k = i then a.natAbs else 0) + if k = j then b.natAbs else 0 := fun k => by
    rcases eq_or_ne k i with rfl | hi
    · simp [step_of_ne hij, hij]
    · rcases eq_or_ne k j with rfl | hj <;> simp [step_of_ne, *]
  simp only [oneNorm, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The sup norm is at most the `ℓ¹` norm. -/
theorem supNorm_le_oneNorm (x : Site d) : supNorm x ≤ oneNorm x :=
  supNorm_le_iff.2 fun i =>
    Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The `ℓ¹` norm is at most `d` times the sup norm. -/
theorem oneNorm_le_mul_supNorm (x : Site d) : oneNorm x ≤ d * supNorm x := by
  simpa [oneNorm] using Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).natAbs) (supNorm x)
    fun i _ => natAbs_le_supNorm x i

/-- A site `x ≠ 0` has a neighbour whose `ℓ¹` norm is smaller by one. -/
theorem exists_oneNorm_add_one {x : Site d} (hx : x ≠ 0) :
    ∃ y : Site d, ∃ i, oneNorm y + 1 = oneNorm x ∧ (x = y + step i ∨ y = x + step i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [Pi.zero_apply] at hi
  -- the coordinate `i` moves towards `0`, the others stay
  have key : ∀ s : ℤ, (x i + s).natAbs + 1 = (x i).natAbs →
      oneNorm (x + s • step i) + 1 = oneNorm x := fun s hs => by
    rw [oneNorm, oneNorm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_right_comm]
    refine congrArg₂ (· + ·) (by simpa using hs) (Finset.sum_congr rfl fun j hj => ?_)
    simp [step_of_ne (Finset.ne_of_mem_erase hj)]
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨x + (1 : ℤ) • step i, i, key 1 (by omega), .inr (by simp)⟩
  · exact ⟨x + (-1 : ℤ) • step i, i, key (-1) (by omega), .inl (by simp)⟩

/-! ### Boxes -/

/-- The box of radius `n` consists of the sites of sup norm at most `n`. -/
@[simp]
theorem mem_box {n : ℕ} {x : Site d} : x ∈ box d n ↔ supNorm x ≤ n := by
  simp only [box, Finset.mem_Icc, Pi.le_def, supNorm_le_iff, ← forall_and]
  exact forall_congr' fun i => by omega

/-- Boxes increase with the radius. -/
theorem box_mono (d : ℕ) : Monotone (box d) := fun _ _ h _ hx =>
  mem_box.2 ((mem_box.1 hx).trans h)

/-- The box of radius `n` has `(2 n + 1) ^ d` sites. -/
theorem card_box (d n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- Every finite set of sites lies in a box. -/
theorem exists_subset_box (S : Finset (Site d)) : ∃ L, S ⊆ box d L :=
  ⟨S.sup supNorm, fun _ hx => mem_box.2 (Finset.le_sup hx)⟩

/-! ### Spheres -/

/-- The sphere of radius `n` consists of the sites of sup norm `n`. -/
@[simp]
theorem mem_sphere {n : ℕ} {x : Site d} : x ∈ sphere d n ↔ supNorm x = n := by
  rw [sphere, Finset.mem_filter, mem_box, and_iff_right_of_imp Eq.le]

/-- A sphere lies in the box of the same radius. -/
theorem sphere_subset_box (d n : ℕ) : sphere d n ⊆ box d n :=
  Finset.filter_subset _ _

/-- The sphere of radius `0` is the site `0`. -/
@[simp]
theorem sphere_zero (d : ℕ) : sphere d 0 = {0} := by
  ext x
  simp

/-- The sphere of radius `n + 1` is the difference of two boxes. -/
theorem sphere_succ (d n : ℕ) : sphere d (n + 1) = box d (n + 1) \ box d n := by
  ext x
  simp only [mem_sphere, Finset.mem_sdiff, mem_box]
  omega

/-- The number of sites of the sphere of radius `n + 1`. -/
theorem card_sphere_succ (d n : ℕ) :
    (sphere d (n + 1)).card = (2 * n + 3) ^ d - (2 * n + 1) ^ d := by
  rw [sphere_succ, Finset.card_sdiff_of_subset (box_mono d n.le_succ), card_box, card_box,
    show 2 * (n + 1) + 1 = 2 * n + 3 by ring]

/-- The sphere of radius `n` has at most `(2 n + 1) ^ d` sites. -/
theorem card_sphere_le (d n : ℕ) : (sphere d n).card ≤ (2 * n + 1) ^ d :=
  (Finset.card_le_card (sphere_subset_box d n)).trans_eq (card_box d n)

/-- The sphere of radius `n` has at most `2 d (2 n + 1) ^ (d - 1)` sites, in every dimension
`d ≥ 1`. -/
theorem card_sphere_le_mul (hd : 0 < d) (n : ℕ) :
    (sphere d n).card ≤ 2 * d * (2 * n + 1) ^ (d - 1) := by
  cases n with
  | zero => simp; omega
  | succ n =>
    have h := abs_pow_sub_pow_le (2 * n + 3 : ℤ) (2 * n + 1) d
    rw [show (2 * n + 3 : ℤ) - (2 * n + 1) = 2 by ring, max_eq_left (by gcongr; omega),
      abs_two, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * n + 3)] at h
    rw [card_sphere_succ, show 2 * (n + 1) + 1 = 2 * n + 3 by ring, tsub_le_iff_right]
    zify
    linarith [le_of_abs_le h]

/-! ### The ends of a bond -/

/-- The ends of a bond. -/
theorem members_network (e : Bond d) : (network d).members e = {e.1, e.1 + step e.2} :=
  rfl

/-- The lattice is a bond network. -/
theorem isBond_network (d : ℕ) : (network d).IsBond :=
  Network.isBond_cayley step

/-- Every signed step from a site is a bond. -/
theorem exists_members_eq (y : Site d) (i : Fin d) (σ : ℤˣ) :
    ∃ e : Bond d, (network d).members e = {y, y + (σ : ℤ) • step i} := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact ⟨(y, i), by simp [members_network]⟩
  · exact ⟨(y - step i, i), by simp [members_network, Finset.pair_comm, sub_eq_add_neg]⟩

/-- The other end of a bond at `z` is a neighbour `z ± eᵢ`. -/
theorem erase_members_network {e : Bond d} {z : Site d} (hz : z ∈ (network d).members e) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((network d).members e).erase z = {z + s • step e.2} := by
  rw [members_network, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | hz
  · refine ⟨1, .inl rfl, ?_⟩
    rw [members_network, Finset.erase_insert (by simp), one_smul]
  · refine ⟨-1, .inr rfl, ?_⟩
    rw [members_network, ← hz, Finset.pair_comm, Finset.erase_insert (by simp [hz]), hz]
    simp

/-- Two ends of a bond are equal or differ by a step. -/
theorem sub_eq_of_mem_members {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : y - x = 0 ∨ y - x = step e.2 ∨ y - x = -step e.2 := by
  simp only [members_network, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Two ends of a bond differ by at most one in the sup norm. -/
theorem supNorm_sub_le_one_of_mem {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : supNorm (y - x) ≤ 1 := by
  rcases sub_eq_of_mem_members hx hy with h | h | h <;> simp [h]

/-- The sup norms of two ends of a bond differ by at most one. -/
theorem supNorm_le_add_one_of_mem {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : supNorm y ≤ supNorm x + 1 := by
  simpa using (supNorm_add_le x (y - x)).trans
    (Nat.add_le_add_left (supNorm_sub_le_one_of_mem hx hy) _)

/-- Two ends of a bond differ by at most one in the `ℓ¹` norm. -/
theorem oneNorm_sub_le_one_of_mem {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : oneNorm (y - x) ≤ 1 := by
  rcases sub_eq_of_mem_members hx hy with h | h | h <;> simp [h]

/-- The `ℓ¹` norms of two ends of a bond differ by at most one. -/
theorem oneNorm_le_add_one_of_mem {e : Bond d} {x y : Site d} (hx : x ∈ (network d).members e)
    (hy : y ∈ (network d).members e) : oneNorm y ≤ oneNorm x + 1 := by
  simpa using (oneNorm_add_le x (y - x)).trans
    (Nat.add_le_add_left (oneNorm_sub_le_one_of_mem hx hy) _)

end Percolation.Lattice
