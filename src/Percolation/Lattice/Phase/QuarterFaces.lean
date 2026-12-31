/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Replicas
public import Percolation.Lattice.ArmEvent
public import Percolation.Lattice.Phase.Constants
public import Percolation.Tools.Analysis.FlatScale

/-!
# Many starting points reach prescribed quarter-faces

Outline: `GUIDE.md` §12.15.

The surface of the cube of radius `h` around `0` is covered by its `d 2 ^ d` *quarter-faces*: one
coordinate has the absolute value `h`, and all coordinates have prescribed signs. An arm of length
`h` from a site `x` ends in some quarter-face of the cube around `x`, but one cannot say in which
one. This file shows that among many separated sites `x 0, …, x (N - 1)`, with an arbitrary
quarter-face prescribed for each of them, at least one is joined to its own quarter-face, except
with a small probability (`Lattice.FaceBound`), provided the length `h` is suitable.

* `Lattice.cuboid c w`: the box of the sites `x` with `|x j - c j| ≤ w j` for all `j`.
* `Lattice.face h φ`: the quarter-face with the label `φ` of the cube of radius `h` around `0`.
* `Lattice.FaceBound d p h N κ`: for all `N` separated sites and all prescribed quarter-faces the
  probability that no site is joined to its quarter-face inside its cube is at most `κ`.
* `Lattice.faceBound_of_sum_le`: if the number of the arms of length `h` has a small relative
  variance `v`, then `FaceBound` holds with `κ ^ (d 2 ^ d) = d 2 ^ d √v`. This is an application of
  `BernoulliCube.measureReal_pow_le_of_replicas`. The event `D` that no site reaches its
  quarter-face is decreasing. Its replicas for the site `x i` are its images under the symmetries
  of the cube around `x i` that carry the prescribed quarter-face to the others; if `x i` has an
  arm, one of the replicas fails.
* `Lattice.exists_faceBound`: the second moment is small at a flat scale
  (`exists_flat_scale`, `sum_sum_le_of_flat`), so for every large `L` with a
  one-arm probability at `4 ^ L` that is not too small there is a suitable length between
  `2 ^ L - 1` and `4 ^ L - 1`.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Boxes and quarter-faces -/

/-- The box with the centre `c` and the half-widths `w`. -/
def cuboid (c : Site d) (w : Fin d → ℕ) : Finset (Site d) :=
  Finset.Icc (fun j => c j - w j) fun j => c j + w j

/-- The points of a box. -/
@[simp]
theorem mem_cuboid {c x : Site d} {w : Fin d → ℕ} :
    x ∈ cuboid c w ↔ ∀ j, (x j - c j).natAbs ≤ w j := by
  simp only [cuboid, Finset.mem_Icc, Pi.le_def, ← forall_and]
  exact forall_congr' fun j => by omega

/-- The coordinates of a site `x` differ from those of the centre of a box by at most the
half-widths plus the distance of `x` from a site of the box. -/
theorem natAbs_sub_le_add_supNorm {c y : Site d} {w : Fin d → ℕ} (hy : y ∈ cuboid c w)
    (x : Site d) (j : Fin d) : (x j - c j).natAbs ≤ w j + supNorm (x - y) := by
  have h₁ := mem_cuboid.1 hy j
  have h₂ := natAbs_le_supNorm (x - y) j
  rw [Pi.sub_apply] at h₂
  omega

/-- The points of a cube. -/
theorem mem_cuboid_const {c x : Site d} {n : ℕ} :
    x ∈ cuboid c (fun _ => n) ↔ supNorm (x - c) ≤ n := by
  rw [mem_cuboid, supNorm_le_iff]
  rfl

/-- The set of the points of a cube. -/
theorem coe_cuboid_const (c : Site d) (n : ℕ) :
    ((cuboid c fun _ => n : Finset (Site d)) : Set (Site d)) = {x | supNorm (x - c) ≤ n} :=
  Set.ext fun _ => mem_cuboid_const

/-- The labels of the quarter-faces of a cube: the direction of the normal, and the signs of the
coordinates. -/
abbrev FaceLabel (d : ℕ) := Fin d × (Fin d → ℤˣ)

/-- The quarter-face with the label `φ` of the cube of radius `h` around `0`: the coordinate in the
direction of the normal has the absolute value `h`, and all coordinates have the prescribed
signs. -/
def face (h : ℕ) (φ : FaceLabel d) : Set (Site d) :=
  {y | (φ.2 φ.1 : ℤ) * y φ.1 = h ∧ ∀ j, 0 ≤ (φ.2 j : ℤ) * y j ∧ (φ.2 j : ℤ) * y j ≤ h}

/-- Unfolding of `Lattice.face`. -/
@[simp]
theorem mem_face {h : ℕ} {φ : FaceLabel d} {y : Site d} : y ∈ face h φ ↔
    (φ.2 φ.1 : ℤ) * y φ.1 = h ∧ ∀ j, 0 ≤ (φ.2 j : ℤ) * y j ∧ (φ.2 j : ℤ) * y j ≤ h :=
  Iff.rfl

/-- The number of the quarter-faces. -/
theorem card_faceLabel (d : ℕ) : Fintype.card (FaceLabel d) = faceCount d := by
  simp [faceCount]

/-- Every point of the sphere of radius `h` lies in a quarter-face. -/
theorem exists_mem_face (hd : 0 < d) (y : Site d) : ∃ φ : FaceLabel d, y ∈ face (supNorm y) φ := by
  obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm hd y
  have h : ∀ j, ((if 0 ≤ y j then 1 else -1 : ℤˣ) : ℤ) * y j = (y j).natAbs := fun j => by
    rw [Int.natCast_natAbs]
    split_ifs with hj
    · simp [abs_of_nonneg hj]
    · simp [abs_of_neg (not_le.1 hj)]
  refine ⟨(i, fun j => if 0 ≤ y j then 1 else -1), by rw [h, hi], fun j => ?_⟩
  rw [h]
  exact ⟨by positivity, Nat.cast_le.2 (natAbs_le_supNorm y j)⟩

/-- The signed permutation with the transposition `(φ.1 ψ.1)` and these signs carries the
quarter-face `φ` to the quarter-face `ψ`. -/
private def faceSign (φ ψ : FaceLabel d) (j : Fin d) : ℤˣ :=
  ψ.2 j * φ.2 (Equiv.swap φ.1 ψ.1 j)

private theorem signedPerm_mem_face {h : ℕ} {φ ψ : FaceLabel d} {y : Site d} :
    signedPerm (Equiv.swap φ.1 ψ.1) (faceSign φ ψ) y ∈ face h ψ ↔ y ∈ face h φ := by
  have key : ∀ j, (ψ.2 j : ℤ) * signedPerm (Equiv.swap φ.1 ψ.1) (faceSign φ ψ) y j =
      φ.2 (Equiv.swap φ.1 ψ.1 j) * y (Equiv.swap φ.1 ψ.1 j) := fun j => by
    rw [signedPerm_apply, Equiv.symm_swap, faceSign, ← mul_assoc, ← Units.val_mul, ← mul_assoc,
      Int.units_mul_self, one_mul]
  simp only [mem_face, key, Equiv.swap_apply_right]
  exact and_congr_right fun _ => (Equiv.swap φ.1 ψ.1).forall_congr_right
    (q := fun j => 0 ≤ (φ.2 j : ℤ) * y j ∧ (φ.2 j : ℤ) * y j ≤ h)

/-! ### Symmetries of a cube -/

section Center

variable (c : Site d) (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ)

/-- The signed permutation about the centre `c`. -/
private def permAt : Site d ≃ Site d :=
  (Equiv.subRight c).trans ((signedPerm σ ε).toEquiv.trans (Equiv.addLeft c))

/-- The action of `permAt` on the bonds. -/
private def permBondAt : Bond d ≃ Bond d :=
  ((Equiv.subRight c).prodCongr (.refl _)).trans
    ((signedPermBond σ ε).trans ((Equiv.addLeft c).prodCongr (.refl _)))

private theorem permAt_apply (x : Site d) : permAt c σ ε x = c + signedPerm σ ε (x - c) :=
  rfl

private theorem permAt_self : permAt c σ ε c = c := by
  simp [permAt_apply]

private theorem supNorm_permAt_sub (x : Site d) :
    supNorm (permAt c σ ε x - c) = supNorm (x - c) := by
  rw [permAt_apply, add_sub_cancel_left, supNorm_signedPerm]

omit σ ε in
private theorem add_mem_members (x : Site d) (e : Bond d) :
    c + x ∈ (network d).members (c + e.1, e.2) ↔ x ∈ (network d).members e := by
  simp [members_network, add_assoc]

private theorem permAt_mem_members (e : Bond d) (x : Site d) :
    permAt c σ ε x ∈ (network d).members (permBondAt c σ ε e) ↔ x ∈ (network d).members e := by
  have h := add_mem_members c (x - c) (e.1 - c, e.2)
  rw [add_sub_cancel, add_sub_cancel] at h
  exact (add_mem_members c _ _).trans ((signedPerm_mem_members σ ε _ _).trans h.symm)

private theorem image_permAt_cuboid (n : ℕ) :
    permAt c σ ε '' (cuboid c fun _ => n : Finset (Site d)) =
      (cuboid c fun _ => n : Finset (Site d)) := by
  ext x
  obtain ⟨y, rfl⟩ := (permAt c σ ε).surjective x
  rw [(permAt c σ ε).injective.mem_set_image, Finset.mem_coe, Finset.mem_coe, mem_cuboid_const,
    mem_cuboid_const, supNorm_permAt_sub]

end Center

/-- The bound `κ` for the probability that none of `N` separated sites is joined to its prescribed
quarter-face of radius `h`: for all sites `x 0, …, x (N - 1)` with `‖x i - x j‖ ≥ |i - j|` and all
labels `φ i`, with probability at most `κ` no `x i` is joined to `x i + face h (φ i)` inside the
cube of radius `h` around `x i`. -/
def FaceBound (d : ℕ) (p : unitInterval) (h N : ℕ) (κ : ℝ) : Prop :=
  ∀ (x : ℕ → Site d) (φ : ℕ → FaceLabel d), (∀ i < N, ∀ j < i, i - j ≤ supNorm (x i - x j)) →
    (law d p).real {ω | ∀ i < N, ∀ y ∈ face h (φ i),
      ¬(network d).conn ((network d).inside (cuboid (x i) fun _ => h) ω) (x i) (x i + y)} ≤ κ

/-! ### The number of arms and the quarter-faces -/

/-- The symmetries of the cube around `x` preserve the event of an arm from `x`. -/
private theorem preimage_armEvent (x : Site d) (n : ℕ) (σ : Equiv.Perm (Fin d))
    (ε : Fin d → ℤˣ) : (fun ω : Bond d → Bool => ω ∘ permBondAt x σ ε) ⁻¹' armEvent x n =
      armEvent x n := by
  ext ω
  refine (exists_congr fun y => ?_).trans (permAt x σ ε).surjective.exists.symm
  rw [supNorm_permAt_sub, ← Network.conn_relabel (permAt x σ ε) (permBondAt x σ ε)
    (permAt_mem_members x σ ε), permAt_self]

/-- If `x` has an arm of length `h`, then after some symmetry of the cube around `x` it is joined
to a prescribed quarter-face inside the cube. -/
private theorem exists_conn_face (hd : 0 < d) {x : Site d} {h : ℕ} {ω : Bond d → Bool}
    (hω : ω ∈ armEvent x h) (φ : FaceLabel d) : ∃ ψ : FaceLabel d, ∃ y ∈ face h φ,
      (network d).conn ((network d).inside (cuboid x fun _ => h)
        (ω ∘ permBondAt x (Equiv.swap φ.1 ψ.1) (faceSign φ ψ))) x (x + y) := by
  obtain ⟨z, hz, hconn⟩ := exists_conn_inside_of_mem_armEvent le_rfl hω
  rw [← coe_cuboid_const] at hconn
  obtain ⟨ψ, hψ⟩ := exists_mem_face hd (z - x)
  set A := signedPerm (Equiv.swap φ.1 ψ.1) (faceSign φ ψ)
  refine ⟨ψ, A.symm (z - x), ?_, ?_⟩
  · rwa [← signedPerm_mem_face (ψ := ψ), A.apply_symm_apply, ← hz]
  · rw [← Network.conn_inside_relabel (permAt x _ _) _ (permAt_mem_members x _ _),
      image_permAt_cuboid, permAt_self, permAt_apply, add_sub_cancel_left, A.apply_symm_apply,
      add_sub_cancel]
    exact hconn

/-- **From the second moment to the quarter-faces.** If for all separated sites `x i` the number of
the arms of length `h` from `x 0, …, x (N - 1)` has a relative variance at most `v`, and `v` is
small in comparison with `κ`, then `Lattice.FaceBound d p h N κ` holds. -/
theorem faceBound_of_sum_le (hd : 0 < d) {p : unitInterval} {h N : ℕ} (hN : N ≠ 0)
    (hπ : 0 < armProb d p h) {v κ : ℝ} (hκ : 0 ≤ κ)
    (hv : ∀ x : ℕ → Site d, (∀ i < N, ∀ j < i, i - j ≤ supNorm (x i - x j)) →
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        (law d p).real (armEvent (x i) h ∩ armEvent (x j) h) ≤ (1 + v) * (N * armProb d p h) ^ 2)
    (hvκ : (faceCount d : ℝ) * √v ≤ κ ^ faceCount d) : FaceBound d p h N κ := by
  intro x φ hx
  set D := {ω | ∀ i < N, ∀ y ∈ face h (φ i),
    ¬(network d).conn ((network d).inside (cuboid (x i) fun _ => h) ω) (x i) (x i + y)} with hD
  have hlow : IsLowerSet D := fun ω ω' hle hω i hi y hy hconn =>
    hω i hi y hy ((network d).conn_mono ((network d).inside_mono _ hle) hconn)
  have hmeas : MeasurableSet D := by
    have : D = ⋂ i, ⋂ _ : i < N, ⋂ y ∈ face h (φ i), {ω | (network d).conn
        ((network d).inside (cuboid (x i) fun _ => h) ω) (x i) (x i + y)}ᶜ := by
      ext ω
      simp only [hD, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    rw [this]
    exact .iInter fun i => .iInter fun _ => .iInter fun y => .iInter fun _ =>
      ((network d).measurableSet_setOf_conn_inside _ _ _).compl
  have key := measureReal_pow_le_of_replicas (fun _ => p) (s := Finset.range N)
    (Finset.nonempty_range_iff.2 hN) (W := fun i => armEvent (x i) h)
    (fun i _ => isUpperSet_armEvent (x i) h) (fun i _ => measurableSet_armEvent (x i) h) hlow hmeas
    (T := fun i (ψ : FaceLabel d) ω =>
      ω ∘ permBondAt (x i) (Equiv.swap (φ i).1 ψ.1) (faceSign (φ i) ψ))
    (fun i _ ψ => measurePreserving_bernMeasure_comp (fun _ => p) (Equiv.injective _))
    (fun i _ ψ ω ω' hle e => hle _) (fun i _ ψ => preimage_armEvent (x i) h _ _)
    (fun i hi ω hω => by
      obtain ⟨ψ, y, hy, hconn⟩ := exists_conn_face hd hω (φ i)
      exact ⟨ψ, fun hωD => hωD i (Finset.mem_range.1 hi) y hy hconn⟩)
    hπ (fun i _ => measureReal_armEvent p (x i) h) (by simpa [law_def] using hv x hx)
  rw [card_faceLabel] at key
  refine le_of_pow_le_pow_left₀ (n := faceCount d) ?_ hκ (key.trans hvκ)
  exact (Nat.mul_pos hd (by positivity)).ne'

/-- **Quarter-faces at a flat scale.** If the one-arm probability at the distance `4 ^ L`,
`L ≥ flatStart d`, is at least `(1 + 1 / flatBase d) ^ (-L / 2)`, then for some `m` between `L` and
`2 L` the bound `Lattice.FaceBound` holds with the radius `2 ^ m - 1`, `2 ^ (m - (d + 5))` starting
points, and the cube of `2 ^ (-(d + 16))`. -/
theorem exists_faceBound (hd : 0 < d) {p : unitInterval} {L : ℕ} (hL : flatStart d ≤ L)
    (h : 1 ≤ armProb d p (4 ^ L) ^ 2 * (1 + 1 / flatBase d : ℝ) ^ L) :
    ∃ m, L ≤ m ∧ m ≤ 2 * L ∧
      FaceBound d p (2 ^ m - 1) (2 ^ (m - (d + 5))) (((1 / 2) ^ (d + 16)) ^ 3) := by
  have hθ := one_lt_one_add_div_flatBase d
  have hθ₂ := (lt_self_pow₀ hθ one_lt_two).trans_le (one_add_div_flatBase_sq_le d)
  have hgrow := one_add_div_flatBase_pow_div_le d
  have hmany := ten_mul_pow_le d hL
  set θ : ℝ := 1 + 1 / flatBase d
  have hanti := armProb_antitone d p
  have h0 := armProb_nonneg d p
  obtain ⟨m, hLm, hm, hflat, hlow⟩ := exists_flat_scale hanti h0 (armProb_le_one d p) hθ h
  have hsm : d + 5 ≤ m := by
    rw [flatStart] at hL
    omega
  have hpos : 0 < armProb d p (2 ^ m) := (h0 _).lt_of_ne fun h => by
    rw [← h] at hlow
    norm_num at hlow
  have hP : armProb d p (2 ^ m) ≤ armProb d p (2 ^ m - 1) := hanti (Nat.sub_le _ _)
  -- the number of the starting points beats the decay of the one-arm probability
  set P := armProb d p (2 ^ m - 1)
  have hN : 10 ≤ (1 / 2) ^ flatExp d * (2 ^ (m - (d + 5)) * P) := by
    have hP₀ : 0 ≤ P := h0 _
    have h1 : 1 ≤ P * θ ^ L := hlow.trans <| by
      gcongr
      exact (pow_le_of_le_one (h0 _) (armProb_le_one d p _) two_ne_zero).trans hP
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (d + 5))
    calc 10 * 2 ^ flatExp d * 2 ^ (d + 5)
        ≤ 10 * 2 ^ flatExp d * 2 ^ (d + 5) * (P * θ ^ L) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = P * (10 * 2 ^ flatExp d * 2 ^ (d + 5) * θ ^ L) := by ring
      _ ≤ P * 2 ^ m := by
          gcongr
          exact hmany.trans (pow_le_pow_right₀ one_le_two hLm)
      _ = 2 ^ (m - (d + 5)) * P * 2 ^ (d + 5) := by
          rw [← pow_sub_mul_pow 2 hsm]
          ring
  refine ⟨m, hLm, hm, faceBound_of_sum_le hd (by positivity) (hpos.trans_le hP) (by positivity)
    (fun x hx => ?_) (faceCount_mul_sqrt_le d)⟩
  have hsum := sum_sum_le_of_flat hanti h0 hθ hθ₂ hsm hflat hP hgrow hN
    (f := fun i j => (law d p).real (armEvent (x i) (2 ^ m - 1) ∩ armEvent (x j) (2 ^ m - 1)))
    (fun i j => by rw [Set.inter_comm]) (fun i _ j _ => ?_) fun i hi j hij => ?_
  · simpa using hsum
  · exact (measureReal_mono Set.inter_subset_left).trans_eq (measureReal_armEvent p _ _)
  · have hsep := hx i hi j (by omega)
    have hN : 2 ^ (m - (d + 5)) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
    exact measureReal_armEvent_inter_le p (by omega) (by omega)

end Percolation.Lattice
