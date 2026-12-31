/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Sharpness

/-!
# The derivative of the one-arm probability

`Lattice.mul_one_sub_armProb_le_deriv`: for bond percolation on `ℤ^d` and the one-arm probability
`θ_n`, `n ≥ 1`, the differential inequality `p (1 - p) θ_n'(p) ≥ m (1 - θ_n(p))` holds, where
`m ≤ φ_p(S)` for all sets `S` with `0 ∈ S ⊆ Λ_{n-1}`. It is the case of the lattice of
`Network.exists_hasDerivAt_measureReal_hitEvent_compl`.

Source: the chapter on percolation on lattices of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Lattice

variable {d n : ℕ}

/-- For `n ≥ 1` the site `0` has an arm of length `n` exactly when it is joined to the outside of
the box of radius `n - 1`. -/
theorem setOf_arm_eq_hitEvent_compl (d : ℕ) (hn : 1 ≤ n) :
    {ω : Bond d → Bool | ∃ x ∈ sphere d n, (network d).conn ω 0 x} =
      (network d).hitEvent (box d (n - 1) : Set (Site d))ᶜ 0 := by
  ext ω
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, ?_, h⟩
    rw [Set.mem_compl_iff, mem_coe, mem_box, mem_sphere.1 hx]
    omega
  · rintro ⟨x, hx, h⟩
    rw [Set.mem_compl_iff, mem_coe, mem_box] at hx
    exact exists_mem_sphere_of_conn h (by omega)

/-- **The differential inequality for the one-arm probability** `θ_n` on `ℤ^d`: if `n ≥ 1`,
`0 < p < 1`, and `m ≤ φ_p(S)` for all sets `S` with `0 ∈ S ⊆ Λ_{n-1}`, then
`m (1 - θ_n(p)) ≤ p (1 - p) θ_n'(p)`. -/
theorem mul_one_sub_armProb_le_deriv (hn : 1 ≤ n) {p : unitInterval} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℝ} (hm : ∀ S ⊆ box d (n - 1), 0 ∈ S → m ≤ exitMean p S) :
    DifferentiableAt ℝ (fun t : ℝ => armProb d (Set.projIcc 0 1 zero_le_one t) n) p ∧
      m * (1 - armProb d p n) ≤
        p * (1 - p) * deriv (fun t : ℝ => armProb d (Set.projIcc 0 1 zero_le_one t) n) p := by
  obtain ⟨F, hF⟩ := Network.exists_finset_forall_not_disjoint (step (d := d)) (box d (n - 1))
  obtain ⟨D, hD, hle⟩ := (network d).exists_hasDerivAt_measureReal_hitEvent_compl
    (by simp [mem_box] : (0 : Site d) ∈ box d (n - 1)) hF hp0 hp1 fun S hS h0 =>
      (hm S hS h0).trans (Network.exitMean_le_sum_boundaryEvent _ p fun e he =>
        hF e fun hd => he (hd.mono_right hS))
  simp only [← setOf_arm_eq_hitEvent_compl d hn] at hD hle
  change HasDerivAt (fun t : ℝ => armProb d (Set.projIcc 0 1 zero_le_one t) n) D p at hD
  exact ⟨hD.differentiableAt, by rw [hD.deriv]; exact hle⟩

end Percolation.Lattice
