/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Arm

/-!
# Arms from arbitrary sites

Outline: `GUIDE.md` §12.15.

`Lattice.armEvent x n` is the event that the site `x` of `ℤ^d` is connected to a site at the
distance `n` from it, in the sup norm.

* The event is measurable, increasing, and decreasing in `n` (`measurableSet_armEvent`,
  `isUpperSet_armEvent`, `armEvent_antitone`). An arm stays in the cube of radius `n` around `x`
  until it reaches the distance `n` (`exists_conn_inside_of_mem_armEvent`), so the event depends
  only on the bonds inside this cube (`dependsOn_armEvent`).
* Its probability is the one-arm probability `Lattice.armProb` (`measureReal_armEvent`).
* Two arms from distant sites occur together with probability at most `π(q) ^ 2`, where `q` is less
  than half the distance (`measureReal_armEvent_inter_le`).
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ}

/-- The event that the site `x` is connected to a site at the distance `n`. -/
def armEvent (x : Site d) (n : ℕ) : Set (Bond d → Bool) :=
  {ω | ∃ y, supNorm (y - x) = n ∧ (network d).conn ω x y}

/-- Unfolding of `Lattice.armEvent`. -/
@[simp]
theorem mem_armEvent {x : Site d} {n : ℕ} {ω : Bond d → Bool} :
    ω ∈ armEvent x n ↔ ∃ y, supNorm (y - x) = n ∧ (network d).conn ω x y :=
  Iff.rfl

/-- An arm from `x` is an arm from `0` in the translated configuration. -/
private theorem armEvent_eq_preimage (x : Site d) (n : ℕ) :
    armEvent x n = (fun (ω : Bond d → Bool) (e : Bond d) => ω (x + e.1, e.2)) ⁻¹'
      {ω | ∃ y ∈ sphere d n, (network d).conn ω 0 y} := by
  ext ω
  simp only [mem_armEvent, Set.mem_preimage, Set.mem_ofPred_eq, mem_sphere, ← conn_add_left,
    add_zero]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨y - x, hy, by rwa [add_sub_cancel]⟩,
    fun ⟨y, hy, h⟩ => ⟨x + y, by rwa [add_sub_cancel_left], h⟩⟩

/-- An arm event is measurable. -/
theorem measurableSet_armEvent (x : Site d) (n : ℕ) : MeasurableSet (armEvent x n) := by
  rw [armEvent_eq_preimage]
  exact measurableSet_preimage (by fun_prop) (measurableSet_setOf_arm d n)

/-- An arm event is increasing. -/
theorem isUpperSet_armEvent (x : Site d) (n : ℕ) : IsUpperSet (armEvent x n) :=
  fun _ _ h ⟨y, hy, hω⟩ => ⟨y, hy, (network d).conn_mono h hω⟩

/-- An arm of length `n ≥ m` from `x` stays in the cube of radius `m` around `x` until it reaches
the distance `m`. -/
theorem exists_conn_inside_of_mem_armEvent {x : Site d} {m n : ℕ} (hmn : m ≤ n)
    {ω : Bond d → Bool} (h : ω ∈ armEvent x n) : ∃ y, supNorm (y - x) = m ∧
      (network d).conn ((network d).inside {v | supNorm (v - x) ≤ m} ω) x y :=
  let ⟨_, hy, h⟩ := h
  exists_conn_inside_of_le_supNorm h (hmn.trans_eq hy.symm)

/-- A long arm contains a short arm. -/
theorem armEvent_antitone (x : Site d) : Antitone (armEvent x) := fun _ _ hmn _ h =>
  let ⟨y, hy, h⟩ := exists_conn_inside_of_mem_armEvent hmn h
  ⟨y, hy, Network.conn_of_conn_inside _ h⟩

/-- Whether `x` has an arm of length `n` depends only on the bonds inside the cube of radius `n`
around `x`. -/
theorem dependsOn_armEvent (x : Site d) (n : ℕ) : DependsOn (· ∈ armEvent x n)
    {e | ((network d).members e : Set (Site d)) ⊆ {v | supNorm (v - x) ≤ n}} := by
  have h : ∀ ω : Bond d → Bool, (ω ∈ armEvent x n) = ∃ y, supNorm (y - x) = n ∧
      (network d).conn ((network d).inside {v | supNorm (v - x) ≤ n} ω) x y := fun ω =>
    propext ⟨exists_conn_inside_of_mem_armEvent le_rfl,
      fun ⟨y, hy, h⟩ => ⟨y, hy, Network.conn_of_conn_inside _ h⟩⟩
  exact fun ω ω' hω => (h ω).trans ((congrArg (fun ω : Bond d → Bool => ∃ y, supNorm (y - x) = n ∧
    (network d).conn ω x y) ((network d).dependsOn_inside _ hω)).trans (h ω').symm)

/-- The probability of an arm of length `n` does not depend on its starting point. -/
theorem measureReal_armEvent (p : unitInterval) (x : Site d) (n : ℕ) :
    (law d p).real (armEvent x n) = armProb d p n := by
  rw [armEvent_eq_preimage, (measurePreserving_add_left p x).measureReal_preimage
    (measurableSet_setOf_arm d n).nullMeasurableSet, armProb]

/-- Two arms of length `n` whose starting points have a distance larger than `2 q`, `q ≤ n`, occur
together with probability at most `π(q) ^ 2`: up to the length `q` they use disjoint sets of
bonds. -/
theorem measureReal_armEvent_inter_le (p : unitInterval) {x y : Site d} {n q : ℕ} (hq : q ≤ n)
    (hxy : 2 * q < supNorm (x - y)) :
    (law d p).real (armEvent x n ∩ armEvent y n) ≤ armProb d p q ^ 2 := by
  have hdisj : Disjoint
      {e | ((network d).members e : Set (Site d)) ⊆ {v | supNorm (v - x) ≤ q}}
      {e | ((network d).members e : Set (Site d)) ⊆ {v | supNorm (v - y) ≤ q}} := by
    refine Set.disjoint_left.2 fun e hx hy => hxy.not_ge ?_
    have he : e.1 ∈ ((network d).members e : Set (Site d)) := by simp [members_network]
    have h := supNorm_sub_le (e.1 - y) (e.1 - x)
    rw [sub_sub_sub_cancel_left] at h
    have h1 : supNorm (e.1 - x) ≤ q := hx he
    have h2 : supNorm (e.1 - y) ≤ q := hy he
    omega
  calc (law d p).real (armEvent x n ∩ armEvent y n)
      ≤ (law d p).real (armEvent x q ∩ armEvent y q) := measureReal_mono
        (Set.inter_subset_inter (armEvent_antitone x hq) (armEvent_antitone y hq))
    _ = armProb d p q ^ 2 := by
      rw [law_def, bernMeasure_inter_eq_mul_of_dependsOn _ (measurableSet_armEvent x q)
        (measurableSet_armEvent y q) (dependsOn_armEvent x q) (dependsOn_armEvent y q) hdisj,
        ← law_def, measureReal_armEvent, measureReal_armEvent, sq]

end Percolation.Lattice
