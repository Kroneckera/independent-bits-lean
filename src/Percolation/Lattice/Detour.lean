/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.PathCounting
public import Percolation.Network.Detour

/-!
# The detour inequality: a strict form of Harris' inequality

Outline: `GUIDE.md` §12.10.

By Harris' inequality `τ(x, z) τ(z, y) ≤ τ(x, y)`. The inequality is strict, with an explicit
surplus, if any two neighbours of `z` can be connected by a detour that avoids `z`
(`Network.add_mul_connProb_mul_connProb_le`).

* `Lattice.pow_four_le_connProbIn_compl`: on `ℤ^d`, `d ≥ 2`, two neighbours of a site `z` are
  connected without `z` with probability at least `p ^ 4`.
* `Lattice.one_add_mul_twoPoint_mul_twoPoint_le`: the **detour inequality**
  `(1 + p² (1 - p) ^ (2 d) / (4 d²)) τ(x, z) τ(z, y) ≤ τ(x, y)` on `ℤ^d`, `d ≥ 2`, for `z ≠ x, y`.
* `Lattice.pow_mul_twoPoint_step_pow_le`: along a coordinate step `e` every stop costs at least this
  factor `ρ`, so `τ(0, n e) ≥ ρ ^ (n - 1) τ(0, e) ^ n`.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-- Two neighbours `x` and `x ± eᵢ`, both different from `z`, are connected without `z` with
probability at least `p`. -/
theorem le_connProbIn_compl (p : unitInterval) {x z : Site d} (i : Fin d) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hx : x ≠ z) (hy : x + s • step i ≠ z) :
    (p : ℝ) ≤ (network d).connProbIn (fun _ => p) {z}ᶜ x (x + s • step i) := by
  obtain ⟨e, he⟩ : ∃ e : Bond d, (network d).members e = {x, x + s • step i} := by
    rcases hs with rfl | rfl
    exacts [exists_members_eq x i 1, exists_members_eq x i (-1)]
  rw [Network.connProbIn_def, ← bernMeasure_eq_true (fun _ => p) e]
  refine measureReal_mono fun ω hω => Network.conn_of_mem_members (e := e)
    (Network.inside_eq_true.2 ⟨hω, ?_⟩) (by simp [he]) (by simp [he])
  simpa [he] using ⟨hx.symm, hy.symm⟩

/-- Two neighbours of `z` in different directions are connected without `z` with probability at
least `p ^ 2`, along the other two sides of a square. -/
theorem sq_le_connProbIn_compl (p : unitInterval) (z : Site d) {i j : Fin d} (hij : i ≠ j)
    {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (p : ℝ) ^ 2 ≤ (network d).connProbIn (fun _ => p) {z}ᶜ (z + s • step i) (z + t • step j) := by
  have hne : ∀ {r : ℤ} (k : Fin d), r = 1 ∨ r = -1 → z + r • step k ≠ z := by
    rintro r k (rfl | rfl) <;> simp
  have hw : z + s • step i + t • step j ≠ z := fun h => by
    have := congrFun h j
    rcases ht with rfl | rfl <;> simp [step_of_ne hij.symm] at this
  have h₁ := le_connProbIn_compl p j ht (hne i hs) hw
  have h₂ := le_connProbIn_compl p i hs (hne j ht) (by rwa [add_right_comm] at hw)
  rw [add_right_comm, Network.connProbIn_comm] at h₂
  rw [sq]
  exact (mul_le_mul h₁ h₂ (unitInterval.nonneg p) ((network d).connProbIn_nonneg ..)).trans
    ((network d).connProbIn_mul_connProbIn_le _ _ _ _ _)

/-- **Detours.** On `ℤ^d`, `d ≥ 2`, two neighbours of `z` are connected without `z` with probability
at least `p ^ 4`. -/
theorem pow_four_le_connProbIn_compl (hd : 2 ≤ d) (p : unitInterval) (z : Site d)
    (i j : Fin d) {s t : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    (p : ℝ) ^ 4 ≤ (network d).connProbIn (fun _ => p) {z}ᶜ (z + s • step i) (z + t • step j) := by
  rcases ne_or_eq i j with hij | rfl
  · exact (pow_le_pow_of_le_one (unitInterval.nonneg p) (unitInterval.le_one p)
      (by norm_num)).trans (sq_le_connProbIn_compl p z hij hs ht)
  · have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    obtain ⟨k, hk⟩ := exists_ne i
    rw [show (p : ℝ) ^ 4 = p ^ 2 * p ^ 2 by ring]
    exact (mul_le_mul (sq_le_connProbIn_compl p z hk.symm hs (.inl rfl))
      (sq_le_connProbIn_compl p z hk (.inl rfl) ht) (by positivity)
        ((network d).connProbIn_nonneg ..)).trans
      ((network d).connProbIn_mul_connProbIn_le _ _ _ _ _)

/-- **The detour inequality.** On `ℤ^d`, `d ≥ 2`, let `z` be a site different from `x` and `y`. Then
Harris' inequality `τ(x, z) τ(z, y) ≤ τ(x, y)` holds with the surplus
`p² (1 - p) ^ (2 d) / (4 d²)`: with a probability of this order a detour around `z` replaces a
connection through `z`, and `z` is isolated. -/
theorem one_add_mul_twoPoint_mul_twoPoint_le (hd : 2 ≤ d) (p : unitInterval) {x y z : Site d}
    (hx : x ≠ z) (hy : z ≠ y) :
    (1 + p ^ 2 * (1 - p) ^ (2 * d) / (4 * d ^ 2) : ℝ) * (twoPoint p x z * twoPoint p z y) ≤
      twoPoint p x y := by
  have h := Network.add_mul_connProb_mul_connProb_le (G := network d) (p := fun _ => p)
    (S := incidentBonds z) (κ := p ^ 2) (fun e => mem_incidentBonds) (by positivity) ?_ hx hy
  · have hcard : ∑ e ∈ incidentBonds z, #(((network d).members e).erase z) = 2 * d := by
      rw [sum_congr rfl fun e he => by
        obtain ⟨s, -, h⟩ := erase_members_network (mem_incidentBonds.1 he)
        rw [h, card_singleton]]
      simp
    rw [hcard, prod_const, card_incidentBonds] at h
    have hd' : (0 : ℝ) < 4 * d ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hd'
    calc _ = (((2 * d : ℕ) : ℝ) ^ 2 + p ^ 2 * (1 - p : ℝ) ^ (2 * d)) *
          (twoPoint p x z * twoPoint p z y) := by push_cast; field_simp; ring
      _ ≤ _ := h
      _ = _ := by push_cast; rw [twoPoint]; ring
  · intro e he u hu f hf v hv
    obtain ⟨s, hs, hes⟩ := erase_members_network (mem_incidentBonds.1 he)
    obtain ⟨t, ht, hft⟩ := erase_members_network (mem_incidentBonds.1 hf)
    rw [hes, mem_singleton] at hu
    rw [hft, mem_singleton] at hv
    rcases eq_or_ne e f with rfl | hef
    · obtain rfl : u = v := by rw [hu, hv, singleton_injective (hes.symm.trans hft)]
      rw [Network.connProbIn_self]
      exact (mul_le_of_le_one_left measureReal_nonneg
        (pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p))).trans measureReal_le_one
    · have hprob : (bernMeasure fun _ : Bond d => p).real {ω | ω e = true ∧ ω f = true} =
          p ^ 2 := by
        simpa [hef, sq] using bernMeasure_forall_mem (fun _ : Bond d => p) {e, f}
      rw [hprob, ← pow_add, hu, hv]
      exact pow_four_le_connProbIn_compl hd p z _ _ hs ht

/-- **Along an axis** the two-point function exceeds the product of its values on the steps by a
fixed factor for every stop: `ρ ^ n τ_p(0, e) ^ (n + 1) ≤ τ_p(0, (n + 1) e)` for a coordinate step
`e`, with `ρ = 1 + p ² (1 - p) ^ (2 d) / (4 d ²)`. -/
theorem pow_mul_twoPoint_step_pow_le (hd : 2 ≤ d) (p : unitInterval) (i : Fin d) (n : ℕ) :
    (1 + p ^ 2 * (1 - p) ^ (2 * d) / (4 * d ^ 2) : ℝ) ^ n * twoPoint p 0 (step i) ^ (n + 1) ≤
      twoPoint p 0 ((n + 1) • step i) := by
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hp1 : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.property.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (0 : Site d) ≠ (n + 1) • step i := fun h => by
      have := congrFun h i
      simp at this
      omega
    have h2 : (n + 1) • step i ≠ (n + 1 + 1) • step i := fun h => by
      have := congrFun h i
      simp at this
    have h := one_add_mul_twoPoint_mul_twoPoint_le hd p h1 h2
    rw [twoPoint_eq_zero_sub p ((n + 1) • step i), succ_nsmul _ (n + 1), add_sub_cancel_left] at h
    have h0 := twoPoint_nonneg p 0 (step i)
    have hc : (0 : ℝ) ≤ 1 + p ^ 2 * (1 - p) ^ (2 * d) / (4 * d ^ 2) := by positivity
    rw [succ_nsmul _ (n + 1)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ih h0) hc).trans h)
    ring

end Percolation.Lattice
