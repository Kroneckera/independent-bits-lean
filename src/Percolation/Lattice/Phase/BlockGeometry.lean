/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Lattice.Phase.PathStep

/-!
# Adjoining blocks

Outline: `GUIDE.md` §12.15.

A block is a cube `cuboid z (5 g + 2)` of the odd side `5 h`, `h = 2 g + 1`, and its core is the
cube of radius `ρ = h + (d + 5) R` around the same centre. Two blocks are adjoining if their centres
differ by `5 h` in one coordinate.

`Lattice.bernProb_core_sdiff_core_le`: if `o` is joined to the core of a block, it is joined to the
core of an adjoining block, except with a probability at most `(d + 5) c`, where `c` bounds the
probability of failure of one step (`Lattice.FaceBound.bernProb_hitEvent_sdiff_le`).

The proof moves the core of the first block to the core of the second one in `d + 5` steps. The
first `d` steps shrink the coordinates one after another, and the last five steps move the box by
`h` each. In every step the half-widths grow by `R`, the distance from the box in which the starting
points of the step are taken.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-- The radius `h + (d + 5) R` of the core of a block, where `h = 2 g + 1`. -/
def coreRadius (d g R : ℕ) : ℕ := 2 * g + 1 + (d + 5) * R

/-- Unfolding of `Lattice.coreRadius`. -/
theorem coreRadius_def (d g R : ℕ) : coreRadius d g R = 2 * g + 1 + (d + 5) * R :=
  rfl

/-! ### One coordinate -/

/-- The sign that points from `a` towards `0`. -/
private def inward (a : ℤ) : ℤˣ := if 0 ≤ a then -1 else 1

/-- A move of length at most `h` towards `0` stays in every interval of radius `W ≥ h`. -/
private theorem natAbs_add_le_of_inward {a y : ℤ} {W h : ℕ} (ha : a.natAbs ≤ W) (hW : h ≤ W)
    (h0 : 0 ≤ (inward a : ℤ) * y) (h1 : (inward a : ℤ) * y ≤ h) : (a + y).natAbs ≤ W := by
  unfold inward at h0 h1
  split_ifs at h0 h1 <;> simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h0 h1 <;>
    omega

/-- A move of length `h` towards `0` leads from the interval of radius `W + h` to the interval of
radius `W ≥ h`. -/
private theorem natAbs_add_le_of_inward_eq {a y : ℤ} {W h : ℕ} (ha : a.natAbs ≤ W + h)
    (hW : h ≤ W) (h0 : (inward a : ℤ) * y = h) : (a + y).natAbs ≤ W := by
  unfold inward at h0
  split_ifs at h0 <;> simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at h0 <;> omega

/-- The intervals of radius `5 g + 2` around `0` and `5 (2 g + 1) σ` cover the interval of this
radius around `m (2 g + 1) σ`, `m ≤ 4`. -/
private theorem natAbs_le_or_natAbs_sub_le {g m : ℕ} (hm : m ≤ 4) (σ : ℤˣ) {a : ℤ}
    (ha : (a - σ * ((m * (2 * g + 1) : ℕ) : ℤ)).natAbs ≤ 5 * g + 2) :
    a.natAbs ≤ 5 * g + 2 ∨ (a - σ * (5 * (2 * g + 1))).natAbs ≤ 5 * g + 2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at ha ⊢ <;>
    interval_cases m <;> omega

/-! ### The chain of boxes -/

/-- The centre of the `k`-th box of the chain: it is `z` for `k ≤ d`, and then it moves by `σ h eᵢ`
in every step. -/
private def chainCenter (z : Site d) (i : Fin d) (σ : ℤˣ) (h k : ℕ) : Site d :=
  z + ((σ : ℤ) * (((k - d) * h : ℕ) : ℤ)) • step i

/-- The half-widths of the `k`-th box of the chain: `h + k R` in the first `k` coordinates and
`h + (d + 5) R + k R` in the others. -/
private def chainWidth (d h R k : ℕ) (j : Fin d) : ℕ :=
  if j.val < k then h + k * R else h + (d + 5) * R + k * R

/-- The `k`-th box of the chain. The first one is the core of the block with the centre `z`, and the
one with the number `d + 5` is the core of the block with the centre `z + 5 h σ eᵢ`. -/
private def chainBox (z : Site d) (i : Fin d) (σ : ℤˣ) (h R k : ℕ) : Finset (Site d) :=
  cuboid (chainCenter z i σ h k) (chainWidth d h R k)

section Chain

variable {z x : Site d} {i : Fin d} {σ : ℤˣ} {h R k : ℕ}

private theorem chainCenter_of_le (hk : k ≤ d) : chainCenter z i σ h k = z := by
  simp [chainCenter, Nat.sub_eq_zero_of_le hk]

private theorem chainCenter_succ (hk : d ≤ k) :
    chainCenter z i σ h (k + 1) = chainCenter z i σ h k + ((σ : ℤ) * h) • step i := by
  rw [chainCenter, chainCenter, Nat.succ_sub hk, add_assoc, ← add_smul]
  push_cast
  ring_nf

private theorem chainCenter_apply_self :
    chainCenter z i σ h k i = z i + σ * (((k - d) * h : ℕ) : ℤ) := by
  simp [chainCenter]

private theorem chainCenter_apply_of_ne {j : Fin d} (hj : j ≠ i) :
    chainCenter z i σ h k j = z j := by
  simp [chainCenter, step_of_ne hj]

private theorem chainBox_zero {g : ℕ} :
    chainBox z i σ (2 * g + 1) R 0 = cuboid z fun _ => coreRadius d g R := by
  have hw : chainWidth d (2 * g + 1) R 0 = fun _ => coreRadius d g R :=
    funext fun j => by simp [chainWidth, coreRadius]
  rw [chainBox, chainCenter_of_le (Nat.zero_le d), hw]

private theorem chainBox_add_five {g : ℕ} : chainBox z i σ (2 * g + 1) R (d + 5) =
    cuboid (z + ((σ : ℤ) * (5 * (2 * g + 1))) • step i) fun _ => coreRadius d g R := by
  have hw : chainWidth d (2 * g + 1) R (d + 5) = fun _ => coreRadius d g R :=
    funext fun j => by rw [chainWidth, ite_eq_left (by omega), coreRadius]
  rw [chainBox, hw, chainCenter, Nat.add_sub_cancel_left]
  push_cast
  rfl

/-- For `k < d` every site near the `k`-th box has a quarter-face in the next box: the normal is the
coordinate `k`, and all signs point towards the centre. -/
private theorem exists_face_of_lt (hR : (d + 5) * R ≤ h) (hk : k < d)
    (hx : ∀ j, (x j - z j).natAbs ≤ chainWidth d h R k j + R) :
    ∃ φ, ∀ y ∈ face h φ, x + y ∈ chainBox z i σ h R (k + 1) := by
  rw [chainBox, chainCenter_of_le hk]
  refine ⟨(⟨k, hk⟩, fun j => inward (x j - z j)), fun y hy => mem_cuboid.2 fun j => ?_⟩
  obtain ⟨hn, hy⟩ := mem_face.1 hy
  have hx := hx j
  rw [Pi.add_apply, add_sub_right_comm]
  rcases lt_trichotomy j.val k with hj | hj | hj
  · rw [chainWidth, ite_eq_left hj] at hx
    rw [chainWidth, ite_eq_left (by omega), add_mul, one_mul]
    exact natAbs_add_le_of_inward (by omega) (by omega) (hy j).1 (hy j).2
  · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj
    rw [chainWidth, ite_eq_right (by simp)] at hx
    rw [chainWidth, ite_eq_left (by simp), add_mul, one_mul]
    exact natAbs_add_le_of_inward_eq (by omega) (by omega) hn
  · rw [chainWidth, ite_eq_right (by omega)] at hx
    rw [chainWidth, ite_eq_right (by omega), add_mul k, one_mul]
    exact natAbs_add_le_of_inward (by omega) (by omega) (hy j).1 (hy j).2

/-- For `d ≤ k` every site near the `k`-th box has a quarter-face in the next box: the normal is the
direction `σ eᵢ` of the motion, and the other signs point towards the centre. -/
private theorem exists_face_of_le (hk : d ≤ k)
    (hx : ∀ j, (x j - chainCenter z i σ h k j).natAbs ≤ chainWidth d h R k j + R) :
    ∃ φ, ∀ y ∈ face h φ, x + y ∈ chainBox z i σ h R (k + 1) := by
  refine ⟨(i, Function.update (fun j => inward (x j - chainCenter z i σ h k j)) i σ),
    fun y hy => mem_cuboid.2 fun j => ?_⟩
  obtain ⟨hn, hy⟩ := mem_face.1 hy
  have hx := hx j
  rw [chainWidth, ite_eq_left (by omega)] at hx
  rw [chainWidth, ite_eq_left (by omega), add_mul, one_mul, chainCenter_succ hk]
  rcases eq_or_ne j i with rfl | hj
  · have hy : y j = σ * h := by
      simp only [Function.update_self] at hn
      rw [← hn, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, step_self, smul_eq_mul, mul_one, hy,
      add_sub_add_right_eq_sub]
    omega
  · have hy := hy j
    simp only [Function.update_of_ne hj] at hy
    simp only [Pi.add_apply, Pi.smul_apply, step_of_ne hj, smul_zero, add_zero]
    rw [add_sub_right_comm]
    exact natAbs_add_le_of_inward (by omega) (by omega) hy.1 hy.2

/-- Every site near a box of the chain has a quarter-face in the next box. -/
private theorem exists_face (hR : (d + 5) * R ≤ h)
    (hx : ∀ j, (x j - chainCenter z i σ h k j).natAbs ≤ chainWidth d h R k j + R) :
    ∃ φ, ∀ y ∈ face h φ, x + y ∈ chainBox z i σ h R (k + 1) := by
  rcases lt_or_ge k d with hk | hk
  · rw [chainCenter_of_le hk.le] at hx
    exact exists_face_of_lt hR hk hx
  · exact exists_face_of_le hk hx

private theorem chainWidth_add_le (hk : k < d + 5) (j : Fin d) :
    chainWidth d h R k j + R ≤ h + 2 * ((d + 5) * R) := by
  have h₁ : (k + 1) * R ≤ (d + 5) * R := Nat.mul_le_mul_right R hk
  rw [add_mul, one_mul] at h₁
  unfold chainWidth
  split_ifs <;> omega

/-- The centre of the first block is far from the last boxes of the chain. -/
private theorem chainWidth_add_le_natAbs (hR : 2 * ((d + 5) * R) ≤ h) (hk : d + 2 ≤ k)
    (hk' : k < d + 5) :
    chainWidth d h R k i + R ≤ (z i - chainCenter z i σ h k i).natAbs := by
  have h₁ := chainWidth_add_le (h := h) (R := R) hk' i
  have h₂ : 2 * h ≤ (k - d) * h := Nat.mul_le_mul_right h (by omega)
  rw [chainCenter_apply_self, sub_add_cancel_left, Int.natAbs_neg, Int.natAbs_mul,
    Int.units_natAbs, one_mul, Int.natAbs_natCast]
  omega

/-- The cubes of radius `h = 2 g + 1` around the sites near a box of the chain lie in the union of
the two blocks. -/
private theorem cuboid_subset_union {g : ℕ} {z' : Site d}
    (hz' : z' = z + ((σ : ℤ) * (5 * (2 * g + 1))) • step i) (hR : 2 * ((d + 5) * R) ≤ g)
    (hk : k < d + 5)
    (hx : ∀ j, (x j - chainCenter z i σ (2 * g + 1) k j).natAbs ≤
      chainWidth d (2 * g + 1) R k j + R) :
    (cuboid x fun _ => 2 * g + 1 : Set (Site d)) ⊆
      ((cuboid z fun _ => 5 * g + 2) ∪ (cuboid z' fun _ => 5 * g + 2) : Finset (Site d)) := by
  intro y hy
  rw [Finset.mem_coe] at hy
  rw [Finset.mem_coe, Finset.mem_union]
  have hy' : ∀ j, (y j - chainCenter z i σ (2 * g + 1) k j).natAbs ≤ 5 * g + 2 := fun j => by
    have h₁ := mem_cuboid.1 hy j
    have h₂ := (hx j).trans (chainWidth_add_le hk j)
    omega
  have hne : ∀ j ≠ i, (y j - z j).natAbs ≤ 5 * g + 2 := fun j hj => by
    simpa only [chainCenter_apply_of_ne hj] using hy' j
  have hi := hy' i
  rw [chainCenter_apply_self, ← sub_sub] at hi
  refine (natAbs_le_or_natAbs_sub_le (by omega) σ hi).imp (fun h => mem_cuboid.2 fun j => ?_)
    fun h => mem_cuboid.2 fun j => ?_
  · rcases eq_or_ne j i with rfl | hj
    exacts [h, hne j hj]
  · rcases eq_or_ne j i with rfl | hj
    · simpa [hz', sub_sub] using h
    · simpa [hz', step_of_ne hj] using hne j hj

end Chain

/-! ### The axis of the first block -/

variable {F : Finset (Bond d)} {q : F → ℝ} {p : unitInterval} {g R : ℕ} {c : ℝ}

/-- If all bonds inside a cube are open, the centre is joined to the sites of the cube on the
axes. -/
private theorem conn_add_smul_step {ω : F → Bool} {z : Site d} {r : ℕ}
    (hω : ∀ e, ((network d).members e : Set (Site d)) ⊆ (cuboid z fun _ => r : Finset (Site d)) →
      ∃ he : e ∈ F, ω ⟨e, he⟩ = true) (i : Fin d) (σ : ℤˣ) {n : ℕ} (hn : n ≤ r) :
    (bondNetwork F).conn ω z (z + ((σ : ℤ) * n) • step i) := by
  have hmem : ∀ m ≤ r, z + ((σ : ℤ) * m) • step i ∈ cuboid z fun _ => r := fun m hm =>
    mem_cuboid.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa [Int.natAbs_mul] using hm
      · simp [step_of_ne hj]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨e, he⟩ := exists_members_eq (z + ((σ : ℤ) * n) • step i) i σ
    have hs : z + ((σ : ℤ) * n) • step i + (σ : ℤ) • step i =
        z + ((σ : ℤ) * (n + 1 : ℕ)) • step i := by
      rw [add_assoc, ← add_smul]
      push_cast
      ring_nf
    rw [hs] at he
    obtain ⟨heF, hopen⟩ := hω e (by
      rw [he, Finset.coe_pair]
      exact Set.pair_subset (hmem n (by omega)) (hmem (n + 1) hn))
    refine ((bondNetwork F).conn ω).trans' (ih (by omega))
      (Network.conn_of_mem_members hopen ?_ ?_) <;> simp [he]

/-- If all bonds inside the first block are open, its centre is joined to the box with the number
`d + 2`, which contains the site `z + 2 h σ eᵢ`. -/
private theorem mem_hitEvent_chainBox {ω : F → Bool} {z : Site d}
    (hω : ∀ e, ((network d).members e : Set (Site d)) ⊆
      (cuboid z fun _ => 5 * g + 2 : Finset (Site d)) → ∃ he : e ∈ F, ω ⟨e, he⟩ = true)
    (i : Fin d) (σ : ℤˣ) :
    ω ∈ (bondNetwork F).hitEvent (chainBox z i σ (2 * g + 1) R (d + 2)) z := by
  refine ⟨chainCenter z i σ (2 * g + 1) (d + 2), mem_cuboid.2 fun j => by simp, ?_⟩
  rw [chainCenter, Nat.add_sub_cancel_left]
  exact conn_add_smul_step hω i σ (by omega)

/-! ### Adjoining blocks -/

/-- **Adjoining blocks.** Let `h = 2 g + 1` and `4 (d + 5) R ≤ 2 g`, and let `D` be the union of the
blocks with the centres `z` and `z + 5 h σ eᵢ`. Let every bond inside `D` belong to `F` and have a
bias at least `p`. Let the site `o` lie outside `D`, or let `o` be the centre `z` and all bonds
inside the first block have the bias `1`. Then `o` is joined to the core of the first block and not
to the core of the second block with probability at most `(d + 5) c`. -/
theorem bernProb_core_sdiff_core_le (hq : IsBias q) (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (z : Site d) (i : Fin d) (σ : ℤˣ) {z' : Site d}
    (hz' : z' = z + ((σ : ℤ) * (5 * (2 * g + 1))) • step i) {D : Set (Site d)}
    (hD : D = (cuboid z fun _ => 5 * g + 2) ∪ (cuboid z' fun _ => 5 * g + 2))
    (hF : ∀ e, ((network d).members e : Set (Site d)) ⊆ D → e ∈ F)
    (hpq : ∀ e : F, ((network d).members e : Set (Site d)) ⊆ D → (p : ℝ) ≤ q e) {o : Site d}
    (ho : o ∉ D ∨ o = z ∧ ∀ e : F,
      ((network d).members e : Set (Site d)) ⊆ (cuboid z fun _ => 5 * g + 2 : Finset (Site d)) →
        q e = 1) :
    bernProb q ((bondNetwork F).hitEvent (cuboid z fun _ => coreRadius d g R) o \
      (bondNetwork F).hitEvent (cuboid z' fun _ => coreRadius d g R) o) ≤ (d + 5) * c := by
  rw [mul_assoc] at hR
  -- the chain of events
  set K : ℕ → Set (F → Bool) := fun k =>
    (bondNetwork F).hitEvent (chainBox z i σ (2 * g + 1) R k) o with hK
  have hsub : ∀ k < d + 5, ∀ x : Site d, (∀ j, (x j - chainCenter z i σ (2 * g + 1) k j).natAbs ≤
      chainWidth d (2 * g + 1) R k j + R) → (cuboid x fun _ => 2 * g + 1 : Set (Site d)) ⊆ D :=
    fun k hk x hx => hD ▸ cuboid_subset_union hz' (by omega) hk hx
  have hstep : ∀ k < d + 5, (∃ j, chainWidth d (2 * g + 1) R k j + R ≤
      (o j - chainCenter z i σ (2 * g + 1) k j).natAbs) → bernProb q (K k \ K (k + 1)) ≤ c :=
    fun k hk ⟨j, hj⟩ => hface.bernProb_hitEvent_sdiff_le hq hc hF hpq
      (fun x ⟨y, hy, hxy⟩ =>
        have hx := fun j => (natAbs_sub_le_add_supNorm hy x j).trans (Nat.add_le_add_left hxy _)
        (exists_face (R := R) (by omega) hx).imp fun _ hφ => ⟨hφ, hsub k hk x hx⟩)
      fun _ hy => Nat.le_of_add_le_add_left (hj.trans (natAbs_sub_le_add_supNorm hy o j))
  have hends : (bondNetwork F).hitEvent (cuboid z fun _ => coreRadius d g R) o \
      (bondNetwork F).hitEvent (cuboid z' fun _ => coreRadius d g R) o = K 0 \ K (d + 5) := by
    simp only [hK, chainBox_zero, chainBox_add_five, hz']
  rw [hends]
  rcases ho with ho | ⟨rfl, hq1⟩
  · -- the starting point lies outside the blocks, so it is far from every box
    have h := bernProb_sdiff_le_of_forall_lt hq 0 (d + 5) (K := K) (c := c) fun k _ hk =>
      hstep k (by omega) <| by
        by_contra! hlt
        exact ho (hsub k (by omega) o (fun j => (hlt j).le) (mem_cuboid.2 fun j => by simp))
    simpa using h
  · -- the starting point is the centre of the first block, whose bonds are open
    have hopen : ∀ ω : F → Bool, (∀ e, q e = 1 → ω e = true) → ω ∈ K (d + 2) := fun ω hω =>
      mem_hitEvent_chainBox (fun e he =>
        have heF := hF e (he.trans (hD ▸ Finset.coe_subset.2 Finset.subset_union_left))
        ⟨heF, hω _ (hq1 ⟨e, heF⟩ he)⟩) i σ
    calc bernProb q (K 0 \ K (d + 5)) = bernProb q ((K 0 ∩ K (d + 2)) \ K (d + 5)) :=
          bernProb_congr_of_pinned fun ω _ hω => by simp [hopen ω hω]
      _ ≤ bernProb q (K (d + 2) \ K (d + 5)) :=
          bernProb_mono hq (Set.sdiff_subset_sdiff_left Set.inter_subset_right)
      _ ≤ (3 : ℕ) * c := bernProb_sdiff_le_of_forall_lt hq (d + 2) 3 fun k hk hk' =>
          hstep k (by omega) ⟨i, chainWidth_add_le_natAbs (by omega) hk (by omega)⟩
      _ ≤ (d + 5) * c := by
          gcongr
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) d]

end Percolation.Lattice
