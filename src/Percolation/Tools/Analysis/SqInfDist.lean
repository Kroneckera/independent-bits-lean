/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The least squared Euclidean distance to a set of vectors

Outline: `GUIDE.md` §10.3, the removal of one random hyperedge and the approximation by few random
hyperedges. On `P → ℝ`, `P` finite, the squared Euclidean distance `∑ a, (ν a - z a) ^ 2` (not
Mathlib's `dist`, which is the sup distance) and its infimum over a set.

* `sqInfDist Q z`: the least squared Euclidean distance from `z` to `Q`; `exists_sqInfDist_eq`: a
  nonempty compact set has a nearest point.
* `exists_sum_sq_lt_of_mem_closure`: a point of the closure is arbitrarily near the set.
* `sum_sq_eq_of_isMinOn_segment`: the squared distance along a segment with an inner minimum.
* `sqInfDist_le_of_segment`: if a nearest point of `Q` divides a segment of `Q` whose end points lie
  in `Q'` in the ratio `s : 1 - s`, the least squared distance to `Q'` exceeds it by at most the
  square of `min s (1 - s)` times the length of the segment.
-/

@[expose] public section

open Finset

namespace Percolation

variable {P : Type*} [Fintype P]

/-- The least squared Euclidean distance `∑ a, (ν a - z a) ^ 2` from `z` to a vector `ν` of `Q`
(`0` for empty `Q`). -/
noncomputable def sqInfDist (Q : Set (P → ℝ)) (z : P → ℝ) : ℝ :=
  sInf ((fun ν => ∑ a, (ν a - z a) ^ 2) '' Q)

/-- Unfolding of `sqInfDist`. -/
theorem sqInfDist_def (Q : Set (P → ℝ)) (z : P → ℝ) :
    sqInfDist Q z = sInf ((fun ν => ∑ a, (ν a - z a) ^ 2) '' Q) :=
  rfl

/-- The least squared distance is nonnegative. -/
theorem sqInfDist_nonneg (Q : Set (P → ℝ)) (z : P → ℝ) : 0 ≤ sqInfDist Q z :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ sum_nonneg fun _ _ => sq_nonneg _

/-- The least squared distance is at most the squared distance to a point of the set. -/
theorem sqInfDist_le {Q : Set (P → ℝ)} {ν : P → ℝ} (hν : ν ∈ Q) (z : P → ℝ) :
    sqInfDist Q z ≤ ∑ a, (ν a - z a) ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, hx⟩ => hx ▸ sum_nonneg fun _ _ => sq_nonneg _⟩ ⟨ν, hν, rfl⟩

/-- A larger nonempty set is closer. -/
theorem sqInfDist_anti {Q Q' : Set (P → ℝ)} (h : Q ⊆ Q') (hQ : Q.Nonempty) (z : P → ℝ) :
    sqInfDist Q' z ≤ sqInfDist Q z :=
  le_csInf (hQ.image _) fun _ ⟨_, hν, hb⟩ => hb ▸ sqInfDist_le (h hν) z

/-- A nonempty compact set has a nearest point. -/
theorem exists_sqInfDist_eq {Q : Set (P → ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty)
    (z : P → ℝ) : ∃ ν ∈ Q, ∑ a, (ν a - z a) ^ 2 = sqInfDist Q z :=
  (hQ.image (f := fun ν : P → ℝ => ∑ a, (ν a - z a) ^ 2) (by fun_prop)).sInf_mem (hne.image _)

/-- A point of the closure of a set is arbitrarily near the set: for `μ ∈ closure Q` and `ε > 0`
some `ν ∈ Q` has `∑ a, (ν a - μ a) ^ 2 < ε`. -/
theorem exists_sum_sq_lt_of_mem_closure {Q : Set (P → ℝ)} {μ : P → ℝ} (hμ : μ ∈ closure Q)
    {ε : ℝ} (hε : 0 < ε) : ∃ ν ∈ Q, ∑ a, (ν a - μ a) ^ 2 < ε := by
  obtain ⟨ν, hνε, hνQ⟩ := mem_closure_iff.1 hμ {ν | ∑ a, (ν a - μ a) ^ 2 < ε}
    (isOpen_lt (by fun_prop) continuous_const) (by simpa using hε)
  exact ⟨ν, hνQ, hνε⟩

/-- **The squared distance along a segment with an inner minimum.** If `x + s d`, `0 < s < 1`, is
nearest to `z` among the points `x + τ d`, `τ ∈ [0, 1]`, then
`|x + τ d - z|² = |x + s d - z|² + (τ - s)² |d|²` for every `τ`: the derivative vanishes at `s`. -/
theorem sum_sq_eq_of_isMinOn_segment {x d z : P → ℝ} {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hmin : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∑ a, (x a + s * d a - z a) ^ 2 ≤ ∑ a, (x a + τ * d a - z a) ^ 2) (τ : ℝ) :
    ∑ a, (x a + τ * d a - z a) ^ 2 =
      ∑ a, (x a + s * d a - z a) ^ 2 + (τ - s) ^ 2 * ∑ a, d a ^ 2 := by
  set A := ∑ a, (x a + s * d a - z a) * d a
  have hexp (τ : ℝ) : ∑ a, (x a + τ * d a - z a) ^ 2 = ∑ a, (x a + s * d a - z a) ^ 2 +
      2 * (τ - s) * A + (τ - s) ^ 2 * ∑ a, d a ^ 2 := by
    simp only [A, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hA : A = 0 := by
    have hder : HasDerivAt (fun τ => ∑ a, (x a + s * d a - z a) ^ 2 + 2 * (τ - s) * A +
        (τ - s) ^ 2 * ∑ a, d a ^ 2) (2 * A) s := by
      have h1 : HasDerivAt (fun τ : ℝ => τ - s) 1 s := (hasDerivAt_id s).sub_const s
      convert ((h1.const_mul 2).mul_const A).const_add _ |>.add
        ((h1.pow 2).mul_const (∑ a, d a ^ 2)) using 1
      simp
    rw [← funext hexp] at hder
    have hloc : IsLocalMin (fun τ => ∑ a, (x a + τ * d a - z a) ^ 2) s :=
      Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) hmin
    linarith [hloc.hasDerivAt_eq_zero hder]
  rw [hexp τ, hA]
  ring

/-- **The squared distance after a move inside a segment.** If `x + s d`, `0 < s < 1`, is at least
as near to `z` as every point of `Q`, the segment `x + τ d`, `τ ∈ [0, 1]`, lies in `Q` and its ends
lie in `Q'`, then the least squared distance to `Q'` exceeds that to `x + s d` by at most
`(min (s, 1 - s) |d|) ²`. -/
theorem sqInfDist_le_of_segment {Q Q' : Set (P → ℝ)} {x d z : P → ℝ} {s : ℝ}
    (hs : s ∈ Set.Ioo 0 1)
    (hmin : ∀ μ ∈ Q, ∑ a, ((x + s • d) a - z a) ^ 2 ≤ ∑ a, (μ a - z a) ^ 2)
    (hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • d ∈ Q) (h0 : x ∈ Q') (h1 : x + d ∈ Q') :
    sqInfDist Q' z ≤
      ∑ a, ((x + s • d) a - z a) ^ 2 + min s (1 - s) ^ 2 * ∑ a, d a ^ 2 := by
  have hpy := sum_sq_eq_of_isMinOn_segment hs (x := x) (d := d) (z := z) fun τ hτ => by
    simpa using hmin _ (hseg τ hτ)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_total s (1 - s) with h | h
  · calc sqInfDist Q' z ≤ ∑ a, (x a - z a) ^ 2 := sqInfDist_le h0 z
      _ = _ := by rw [min_eq_left h, ← neg_sq s, ← zero_sub, ← hpy 0]; simp
  · calc sqInfDist Q' z ≤ ∑ a, ((x + d) a - z a) ^ 2 := sqInfDist_le h1 z
      _ = _ := by rw [min_eq_right h, ← hpy 1]; simp

end Percolation
