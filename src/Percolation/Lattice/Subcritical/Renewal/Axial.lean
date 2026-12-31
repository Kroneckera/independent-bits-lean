/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Renewal.Slabs

/-!
# Moving along the axis of a height

Outline: `GUIDE.md` §12.12.

A height `r` on `ℤ^d` has the axis step `s = σ eᵢ` when `r s = 1`. A step `s` moves a site exactly
one layer up, where the layer of `x` is `⌊r x⌋`; a step in another direction changes the layer by at
most one.

* `Height.HasAxis.apply_add`, `Height.HasAxis.floor_add`: heights and layers along the axis.
* `Height.HasAxis.supNorm_sub_le`: two sites are close when their coordinates outside the axis and
  their heights are close.
* `Height.thickLayer`, `Height.HasAxis.rel_of_mem_thickLayer`: the sites of two neighbouring layers
  that are close to the line `y + ℤ s` are connected by the bonds between them. One layer would not
  be enough: for the height `r x = x₁ + x₂` on `ℤ²` a layer contains no bonds at all.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-! ### Bonds with given ends -/

/-- A signed coordinate step leads along a bond. -/
theorem exists_mem_members_add (x : Site d) (j : Fin d) (τ : ℤˣ) :
    ∃ e, x ∈ (network d).members e ∧ x + (τ : ℤ) • step j ∈ (network d).members e := by
  obtain ⟨e, he⟩ := exists_members_eq x j τ
  exact ⟨e, by simp [he], by simp [he]⟩

namespace Height

variable {r : Height d} {L : ℕ} {i₀ : Fin d} {σ : ℤˣ} {x y : Site d}

/-! ### Moving along the axis -/

/-- `k` steps along the axis raise the height by `k`. -/
theorem HasAxis.apply_add (hr : r.HasAxis i₀ σ) (x : Site d) (k : ℤ) :
    r (x + k • (σ : ℤ) • step i₀) = r x + k := by
  rw [map_add, map_zsmul, show r ((σ : ℤ) • step i₀) = 1 from hr, zsmul_one]

/-- `k` steps along the axis raise the layer by `k`. -/
theorem HasAxis.floor_add (hr : r.HasAxis i₀ σ) (x : Site d) (k : ℤ) :
    ⌊r (x + k • (σ : ℤ) • step i₀)⌋ = ⌊r x⌋ + k := by
  rw [hr.apply_add, Int.floor_add_intCast]

/-- Steps along the axis do not change the other coordinates. -/
theorem add_axis_apply {j : Fin d} (hj : j ≠ i₀) (x : Site d) (k : ℤ) :
    (x + k • (σ : ℤ) • step i₀) j = x j := by
  simp [step_of_ne hj]

/-- One step along the axis, up or down, leads along a bond. -/
theorem exists_mem_members_add_axis (x : Site d) (i₀ : Fin d) (σ : ℤˣ) {δ : ℤ}
    (hδ : δ = 1 ∨ δ = -1) : ∃ e, x ∈ (network d).members e ∧
      x + δ • (σ : ℤ) • step i₀ ∈ (network d).members e := by
  rcases hδ with rfl | rfl
  · rw [one_smul]
    exact exists_mem_members_add x i₀ σ
  · rw [neg_one_smul, ← neg_smul, ← Units.val_neg]
    exact exists_mem_members_add x i₀ (-σ)

/-- If the coordinates of `x` and `y` outside the axis differ by at most `K`, and the heights by at
most `L`, the coordinates on the axis differ by at most `L + d K`. -/
theorem HasAxis.supNorm_sub_le (hr : r.HasAxis i₀ σ) {K : ℕ}
    (h : ∀ j ≠ i₀, (x j - y j).natAbs ≤ K) (hxy : |r x - r y| ≤ L) :
    supNorm (x - y) ≤ L + d * K := by
  have hK : K ≤ d * K := Nat.le_mul_of_pos_left K (Fin.pos i₀)
  have haxis : |r (step i₀)| = 1 := by
    have h1 : r ((σ : ℤ) • step i₀) = 1 := hr
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [Units.val_one, one_zsmul] at h1
      rw [h1, abs_one]
    · rw [Units.val_neg, Units.val_one, neg_one_zsmul, map_neg] at h1
      rw [← abs_neg, h1, abs_one]
  -- the part `z` of `x - y` outside the axis
  let a : ℤ := x i₀ - y i₀
  let z : Site d := x - y - a • step i₀
  have hz : oneNorm z ≤ d * K := by
    refine (Finset.sum_le_card_nsmul _ _ K fun j _ => ?_).trans_eq (by simp)
    rcases eq_or_ne j i₀ with rfl | hj
    · simp [z, a]
    · simpa [z, step_of_ne hj] using h j hj
  have ha : |(a : ℝ)| ≤ L + d * K := calc
    |(a : ℝ)| = |r x - r y - r z| := by
      rw [← mul_one |(a : ℝ)|, ← haxis, ← abs_mul, map_sub, map_sub, map_zsmul, zsmul_eq_mul,
        sub_sub_cancel]
    _ ≤ |r x - r y| + |r z| := abs_sub _ _
    _ ≤ L + d * K := add_le_add hxy ((r.abs_le_oneNorm z).trans (by exact_mod_cast hz))
  refine supNorm_le_iff.2 fun j => ?_
  rcases eq_or_ne j i₀ with rfl | hj
  · have : ((x j - y j).natAbs : ℝ) ≤ L + d * K := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact ha
    exact_mod_cast this
  · exact (h j hj).trans (hK.trans (Nat.le_add_left _ _))

/-! ### Two neighbouring layers are connected -/

/-- The sites in the layers `c` and `c + 1` whose coordinates outside the axis `i₀` differ from
those of `y` by at most `K`. -/
def thickLayer (r : Height d) (i₀ : Fin d) (c : ℤ) (K : ℕ) (y : Site d) : Set (Site d) :=
  {x | (c ≤ ⌊r x⌋ ∧ ⌊r x⌋ ≤ c + 1) ∧ ∀ j ≠ i₀, (x j - y j).natAbs ≤ K}

/-- Two sites that agree outside the axis differ by a multiple of the axis step. -/
theorem eq_add_axis_of_forall_ne (σ : ℤˣ) (h : ∀ j ≠ i₀, x j = y j) :
    y = x + ((σ : ℤ) * (y i₀ - x i₀)) • (σ : ℤ) • step i₀ := by
  ext j
  rcases eq_or_ne j i₀ with rfl | hj
  · have hσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, step_self]
    linear_combination (x j - y j) * hσ
  · rw [add_axis_apply hj, h j hj]

/-- One step along the axis that does not leave the two layers stays in the thick layer, and leads
to an equivalent site. -/
private theorem HasAxis.add_axis_mem_thickLayer (hr : r.HasAxis i₀ σ) {R : Setoid (Site d)} {c : ℤ}
    {K : ℕ} (hR : ∀ e, ∀ x ∈ (network d).members e, ∀ x' ∈ (network d).members e,
      x ∈ r.thickLayer i₀ c K y → x' ∈ r.thickLayer i₀ c K y → R x x')
    (hx : x ∈ r.thickLayer i₀ c K y) {δ : ℤ} (hδ : δ = 0 ∨ δ = 1 ∨ δ = -1)
    (hc : c ≤ ⌊r x⌋ + δ ∧ ⌊r x⌋ + δ ≤ c + 1) :
    x + δ • (σ : ℤ) • step i₀ ∈ r.thickLayer i₀ c K y ∧ R x (x + δ • (σ : ℤ) • step i₀) := by
  have hmem : x + δ • (σ : ℤ) • step i₀ ∈ r.thickLayer i₀ c K y :=
    ⟨by rwa [hr.floor_add], fun j hj => by rw [add_axis_apply hj]; exact hx.2 j hj⟩
  refine ⟨hmem, ?_⟩
  rcases hδ with rfl | hδ
  · rw [zero_smul, add_zero]
  · obtain ⟨e, he, he'⟩ := exists_mem_members_add_axis x i₀ σ hδ
    exact hR e _ he _ he' hx hmem

/-- **A thick layer is connected.** An equivalence relation that contains the bonds inside a thick
layer around `y` joins all its sites to every site `y₁` of the two layers above or below `y`. One
layer would not be enough: a step outside the axis may change the layer, and is then preceded by a
step along the axis. -/
theorem HasAxis.rel_of_mem_thickLayer (hr : r.HasAxis i₀ σ) {R : Setoid (Site d)} {c : ℤ} {K : ℕ}
    {y y₁ : Site d} (hR : ∀ e, ∀ x ∈ (network d).members e, ∀ x' ∈ (network d).members e,
      x ∈ r.thickLayer i₀ c K y → x' ∈ r.thickLayer i₀ c K y → R x x')
    (hy₁ : c ≤ ⌊r y₁⌋ ∧ ⌊r y₁⌋ ≤ c + 1) (hy : ∀ j ≠ i₀, y₁ j = y j)
    (hx : x ∈ r.thickLayer i₀ c K y) : R x y₁ := by
  -- induction on the distance outside the axis
  obtain ⟨n, hn⟩ : ∃ n, ∑ j ∈ Finset.univ.erase i₀, (x j - y j).natAbs = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    have hxj : ∀ j ≠ i₀, x j = y₁ j := fun j hj => by
      have := Finset.sum_eq_zero_iff.1 hn j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      rw [hy j hj]
      omega
    have hk := eq_add_axis_of_forall_ne σ hxj
    have hfl := hr.floor_add x ((σ : ℤ) * (y₁ i₀ - x i₀))
    rw [← hk] at hfl
    have := hx.1
    rw [hk]
    exact (hr.add_axis_mem_thickLayer hR hx (by omega) (by omega)).2
  | succ n ih =>
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ Finset.univ.erase i₀, (x j - y j).natAbs ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    have hj₀ := Finset.ne_of_mem_erase hj
    -- a step `τ eⱼ` towards `y`
    obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, (x j + τ - y j).natAbs + 1 = (x j - y j).natAbs := by
      rcases lt_or_gt_of_ne (show x j ≠ y j by omega) with h | h
      · exact ⟨1, by rw [Units.val_one]; omega⟩
      · exact ⟨-1, by rw [Units.val_neg, Units.val_one]; omega⟩
    let x' := x + (τ : ℤ) • step j
    have hx'j : x' j = x j + τ := by simp [x']
    have hx'k : ∀ k ≠ j, x' k = x k := fun k hk => by simp [x', step_of_ne hk]
    obtain ⟨e, he, he'⟩ := exists_mem_members_add x j τ
    have hfl : -1 ≤ ⌊r x'⌋ - ⌊r x⌋ ∧ ⌊r x'⌋ - ⌊r x⌋ ≤ 1 := abs_le.1 (r.abs_floor_sub_le_one he he')
    have hxc := hx.1
    -- if necessary, first a step `δ` along the axis
    obtain ⟨δ, hδ, h1, h2⟩ : ∃ δ : ℤ, (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧
        (c ≤ ⌊r x⌋ + δ ∧ ⌊r x⌋ + δ ≤ c + 1) ∧ (c ≤ ⌊r x'⌋ + δ ∧ ⌊r x'⌋ + δ ≤ c + 1) := by
      rcases lt_or_ge ⌊r x'⌋ c with h | h
      · exact ⟨1, by omega, by omega, by omega⟩
      · rcases lt_or_ge (c + 1) ⌊r x'⌋ with h' | h'
        · exact ⟨-1, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, by omega, by omega⟩
    obtain ⟨hmem, hrel⟩ := hr.add_axis_mem_thickLayer hR hx hδ h1
    have hmem' : x' + δ • (σ : ℤ) • step i₀ ∈ r.thickLayer i₀ c K y := by
      refine ⟨by rwa [hr.floor_add], fun k hk => ?_⟩
      rw [add_axis_apply hk]
      rcases eq_or_ne k j with rfl | hkj
      · have := hx.2 k hk
        rw [hx'j]
        omega
      · rw [hx'k k hkj]
        exact hx.2 k hk
    have hstep : R (x + δ • (σ : ℤ) • step i₀) (x' + δ • (σ : ℤ) • step i₀) := by
      obtain ⟨e', h, h'⟩ := exists_mem_members_add (x + δ • (σ : ℤ) • step i₀) j τ
      rw [add_right_comm] at h'
      exact hR e' _ h _ h' hmem hmem'
    refine R.trans' hrel (R.trans' hstep (ih hmem' ?_))
    rw [← Finset.add_sum_erase _ _ hj] at hn ⊢
    rw [add_axis_apply hj₀, hx'j, Finset.sum_congr rfl fun k hk => by
      rw [add_axis_apply (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
        hx'k k (Finset.ne_of_mem_erase hk)]]
    omega

end Height

end Percolation.Lattice
