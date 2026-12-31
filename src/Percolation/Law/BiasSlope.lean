/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.Law.Basic

/-!
# The law of a network as an affine function of one bias

Outline: `GUIDE.md` §3.1; used in §7.8 (the closure gap) and §10.3 (removal of one random
hyperedge).

The law of a network is affine in the probability of each hyperedge `i`. Its slope
`Network.lawDiff G t p i` is, at a partition `π`, the influence of `i` on the event that the
terminal partition is `π`; it does not depend on `p i`.

* `Network.termLaw_update_eq_add_smul_lawDiff`, `Network.termLaw_update_eq_add_sub_smul_lawDiff`:
  the law is affine in the probability of `i`, with the slope `lawDiff`.
* `Network.lawDiff_eq_sub`, `Network.lawDiff_apply_eq_sub`: the slope is the law with `i` open
  minus the law with `i` closed.
* `Network.sum_abs_lawDiff_le_two`: for probabilities in `[0, 1]` the slope has `ℓ¹` norm at most
  `2`, by the coupling inequality (`BernoulliCube.sum_abs_bernProb_sub_le`).
* `Network.bernProb_termPartition_update_ne_le`, `Network.sum_sq_lawDiff_le`: the terminal
  partition depends on the state of `i` only if `i` is pivotal for the connection of some pair of
  terminals, so the Euclidean norm of the slope is at most `√2` times the sum of the influences of
  `i` on these connections.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V T E : Type*} [Fintype E] [DecidableEq E]

/-- The slope of the law in the probability of the hyperedge `i`: at `π`, the influence of `i` on
the event that the terminal partition is `π`. It does not depend on `p i`. -/
noncomputable def lawDiff (G : Network V E) (t : T → V) (p : E → ℝ) (i : E) (π : Setoid T) : ℝ :=
  influence p ({ω | G.termPartition t ω = π}.indicator 1) i

/-- Unfolding of `Network.lawDiff`. -/
theorem lawDiff_apply (G : Network V E) (t : T → V) (p : E → ℝ) (i : E) (π : Setoid T) :
    G.lawDiff t p i π = influence p ({ω | G.termPartition t ω = π}.indicator 1) i :=
  rfl

/-- **The law is affine in the probability of one hyperedge**, with the slope `lawDiff`. -/
theorem termLaw_update_eq_add_smul_lawDiff (G : Network V E) (t : T → V) (p : E → ℝ) (i : E)
    (s : ℝ) :
    G.termLaw t (Function.update p i s) =
      G.termLaw t (Function.update p i 0) + s • G.lawDiff t p i := by
  funext π
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, termLaw_apply, bernProb_def, lawDiff_apply,
    bernExp_update_bias_eq, zero_mul, add_zero]

/-- Changing the probability of `i` from `p i` to `s` moves the law by `s - p i` times the
slope. -/
theorem termLaw_update_eq_add_sub_smul_lawDiff (G : Network V E) (t : T → V) (p : E → ℝ)
    (i : E) (s : ℝ) :
    G.termLaw t (Function.update p i s) = G.termLaw t p + (s - p i) • G.lawDiff t p i := by
  have h := G.termLaw_update_eq_add_smul_lawDiff t p i (p i)
  rw [Function.update_eq_self] at h
  rw [termLaw_update_eq_add_smul_lawDiff, h, sub_smul, add_add_sub_cancel]

/-- The slope is the law with `i` open minus the law with `i` closed. -/
theorem lawDiff_eq_sub (G : Network V E) (t : T → V) (p : E → ℝ) (i : E) :
    G.lawDiff t p i =
      G.termLaw t (Function.update p i 1) - G.termLaw t (Function.update p i 0) := by
  rw [termLaw_update_eq_add_smul_lawDiff G t p i 1, one_smul, add_sub_cancel_left]

/-- The slope at `π` is the probability that the terminal partition is `π` with `i` open, minus
that with `i` closed. -/
theorem lawDiff_apply_eq_sub (G : Network V E) (t : T → V) (p : E → ℝ) (i : E) (π : Setoid T) :
    G.lawDiff t p i π = bernProb p {ω | G.termPartition t (Function.update ω i true) = π} -
      bernProb p {ω | G.termPartition t (Function.update ω i false) = π} := by
  simp only [lawDiff_apply, influence_eq_sub, bernProb_def]
  rfl

/-- For probabilities in `[0, 1]` the slope has total mass at most `2`. -/
theorem sum_abs_lawDiff_le_two [Finite T] (G : Network V E) (t : T → V) {p : E → ℝ}
    (hp : IsBias p) (i : E) : ∑ π, |G.lawDiff t p i π| ≤ 2 := by
  simp only [lawDiff_apply_eq_sub]
  exact (sum_abs_bernProb_sub_le hp _ _).trans
    (mul_le_of_le_one_right zero_le_two (bernProb_le_one hp _))

/-- **The terminal partition changes only at a pivotal hyperedge**: the probability that it depends
on the state of `i` is at most the sum of the influences of `i` on the connections of the unordered
pairs of terminals, since then `i` is pivotal for some pair, in both orders. -/
theorem bernProb_termPartition_update_ne_le [Fintype T] (G : Network V E) (t : T → V) {p : E → ℝ}
    (hp : IsBias p) (i : E) :
    bernProb p {ω | G.termPartition t (Function.update ω i true) ≠
      G.termPartition t (Function.update ω i false)} ≤
      1 / 2 * ∑ x ∈ (univ : Finset T).offDiag,
        influence p ({ω | G.conn ω (t x.1) (t x.2)}.indicator 1) i := by
  classical
  set D : T × T → (E → Bool) → ℝ := fun x =>
    coordDeriv ({ω | G.conn ω (t x.1) (t x.2)}.indicator 1) i
  have hD (x : T × T) (ω : E → Bool) : 0 ≤ D x ω :=
    coordDeriv_nonneg (G.isUpperSet_setOf_conn _ _).monotone_indicator_one i ω
  simp only [bernProb_def, influence, ← bernExp_finset_sum, ← bernExp_const_mul]
  refine bernExp_mono hp fun ω => ?_
  set X := G.termPartition t (Function.update ω i true) with hX
  set Y := G.termPartition t (Function.update ω i false) with hY
  by_cases hP : X = Y
  · simpa [← hX, ← hY, hP] using sum_nonneg fun x (_ : x ∈ (univ : Finset T).offDiag) => hD x ω
  obtain ⟨x, y, hxy1, hxy0⟩ : ∃ x y, X x y ∧ ¬Y x y := by
    by_contra! h
    exact hP (le_antisymm (fun x y hxy => h x y hxy)
      (G.monotone_termPartition t (Function.update_mono (Bool.false_le true))))
  have hne : x ≠ y := fun h => hxy0 (h ▸ Y.refl' x)
  have hD1 {x y : T} (h1 : X x y) (h0 : ¬Y x y) : D (x, y) ω = 1 := by
    have h1 : G.conn (Function.update ω i true) (t x) (t y) := h1
    have h0 : ¬G.conn (Function.update ω i false) (t x) (t y) := h0
    simp [D, coordDeriv_apply, h1, h0]
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun x => D x ω)
    (show {(x, y), (y, x)} ⊆ (univ : Finset T).offDiag by
      simp [insert_subset_iff, hne, hne.symm]) fun x _ _ => hD x ω
  rw [sum_pair (by simp [hne]), hD1 hxy1 hxy0, hD1 (X.symm' hxy1) fun h => hxy0 (Y.symm' h)] at hle
  rw [Set.indicator_of_mem hP, Pi.one_apply]
  linarith

/-- **The Euclidean norm of the slope** is at most `√2` times the sum of the influences of `i` on
the connections of the unordered pairs of terminals: if the terminal partition depends on the state
of `i` with probability `q`, every coordinate of the slope is at most `q`, and their absolute values
sum to at most `2 q`. -/
theorem sum_sq_lawDiff_le [Fintype T] (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (i : E) :
    ∑ π, G.lawDiff t p i π ^ 2 ≤
      2 * (1 / 2 * ∑ x ∈ (univ : Finset T).offDiag,
        influence p ({ω | G.conn ω (t x.1) (t x.2)}.indicator 1) i) ^ 2 := by
  simp only [lawDiff_apply_eq_sub]
  refine (sum_sq_bernProb_sub_le hp _ _).trans ?_
  have h := bernProb_nonneg hp {ω | G.termPartition t (Function.update ω i true) ≠
    G.termPartition t (Function.update ω i false)}
  gcongr
  exact G.bernProb_termPartition_update_ne_le t hp i

end Network

end Percolation
