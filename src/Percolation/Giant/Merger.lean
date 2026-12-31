/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.PartitionMass
public import Percolation.Tools.Order.ClassSum

/-!
# Mergers of classes, sums over the classes, and the penalized mass

Outline: `GUIDE.md` §8.1. Source: the deterministic rank identities and merger caps of the bound
for the variance of the `k` largest clusters (§3 of its proof).

Let `r` be a partition of a finite set `V` with nonnegative weights `w`.

* The merger of the classes of `x` and `y` is the join `r ⊔ Setoid.block {x, y}`
  (`Setoid.sup_block_pair_iff` in `Tools/Order/SetoidLattice`). It raises `S_k` by at most
  `min {w(K_x), w(K_y), L_{k+1}}` (`Setoid.topMass_sup_block_le`).
* `Setoid.classSum r w h` of `Tools/Order/ClassSum` is the sum `∑_C h(w(C))` over the classes. A sum
  over the vertices
  `∑_v w(v) h(w(K_v))` is the sum `∑_C w(C) h(w(C))` over the classes
  (`Setoid.sum_mul_mass_eq_classSum`), and a merger changes `∑_C h(w(C))` by
  `h(x + y) - h(x) - h(y)` (`Setoid.classSum_sup_block`).
* `Setoid.sum_sum_ite_mul_eq`: a double sum over the pairs of one class is the average, with the
  weights `w z / w(K_z)`, of the double sums over the single classes `K_z`.
* `Setoid.penalizedMass r w k a = max_U [w(K_U) - a (|U| - k)₊]` replaces the restricted minimum
  `T_{k,a}` of the source. It lies between `S_k` and `∑ w`, it equals `S_k` when `L_{k+1} ≤ a`
  (`Setoid.penalizedMass_eq_topMass`), it decreases in `a`, and a merger raises it by at most
  `min {w(K_x), w(K_y), a}` (`Setoid.penalizedMass_sup_block_le`).
-/

@[expose] public section

open Finset

namespace Setoid

variable {V : Type*} [Fintype V] {r : Setoid V} {w : V → ℝ}

/-! ### Mergers -/

/-- If the roots `U` meet the class of `x`, then after the merger of the classes of `x` and `y`
they meet the same classes as the roots `U ∪ {y}` before. -/
theorem mass_sup_block_of_rel [DecidableEq V] {x y : V} {U : Finset V} {u : V} (hu : u ∈ U)
    (hux : r u x) : (r ⊔ block {x, y}).mass w U = r.mass w (insert y U) := by
  refine mass_congr fun v => ⟨fun ⟨z, hz, hzv⟩ => ?_, fun ⟨z, hz, hzv⟩ => ?_⟩
  · rcases sup_block_pair_iff.1 hzv with h | ⟨-, hv | hv⟩
    · exact ⟨z, mem_insert_of_mem hz, h⟩
    · exact ⟨u, mem_insert_of_mem hu, r.trans' hux (r.symm' hv)⟩
    · exact ⟨y, mem_insert_self y U, r.symm' hv⟩
  · rcases mem_insert.1 hz with rfl | hz
    · exact ⟨u, hu, sup_block_pair_iff.2 (.inr ⟨.inl hux, .inr (r.symm' hzv)⟩)⟩
    · exact ⟨z, hz, (le_sup_left : r ≤ r ⊔ block {x, y}) hzv⟩

/-- Roots that meet neither the class of `x` nor that of `y` keep their mass after the merger. -/
theorem mass_sup_block_of_forall {x y : V} {U : Finset V} (h : ∀ u ∈ U, ¬r u x ∧ ¬r u y) :
    (r ⊔ block {x, y}).mass w U = r.mass w U := by
  refine mass_congr fun v => ⟨fun ⟨z, hz, hzv⟩ => ?_, fun ⟨z, hz, hzv⟩ =>
    ⟨z, hz, (le_sup_left : r ≤ r ⊔ block {x, y}) hzv⟩⟩
  rcases sup_block_pair_iff.1 hzv with h' | ⟨hz' | hz', -⟩
  · exact ⟨z, hz, h'⟩
  · exact ((h z hz).1 hz').elim
  · exact ((h z hz).2 hz').elim

omit [Fintype V] in
/-- Replacing a root by another vertex does not increase the number of roots. -/
private theorem card_insert_erase_le [DecidableEq V] {U : Finset V} {u : V} (y : V) (hu : u ∈ U) :
    #(insert y (U.erase u)) ≤ #U :=
  (card_insert_le _ _).trans (card_erase_add_one hu).le

/-- If the roots `U`, at most `k` of them, meet the class of `x`, then after the merger their mass
is at most `S_k + min {w(K_x), w(K_y), L_{k+1}}`. -/
theorem mass_sup_block_le_of_rel (hw : ∀ v, 0 ≤ w v) {x y : V} {U : Finset V} {u : V}
    (hu : u ∈ U) (hux : r u x) {k : ℕ} (hU : #U ≤ k) :
    (r ⊔ block {x, y}).mass w U ≤
      r.topMass w k + min (min (r.mass w {x}) (r.mass w {y})) (r.nthMass w (k + 1)) := by
  classical
  rw [mass_sup_block_of_rel hu hux, ← min_add_add_left, ← min_add_add_left]
  refine le_min (le_min ?_ ?_) ?_
  · -- replace the root `u` of the class of `x` by `y`
    have h1 := mass_insert_le r w hw (insert y (U.erase u)) u
    rw [insert_comm, insert_erase hu, mass_singleton_congr hux] at h1
    have h2 : r.mass w (insert y (U.erase u)) ≤ r.topMass w k :=
      mass_le_topMass ((card_insert_erase_le y hu).trans hU)
    linarith
  · linarith [mass_insert_le r w hw U y, mass_le_topMass (r := r) (w := w) hU]
  · rw [nthMass_succ]
    linarith [mass_le_topMass (r := r) (w := w) (U := insert y U) (k := k + 1)
      ((card_insert_le _ _).trans (by omega))]

/-- A merger of the classes of `x` and `y` raises `S_k` by at most `min {x, y, L_{k+1}}`. -/
theorem topMass_sup_block_le (hw : ∀ v, 0 ≤ w v) {x y : V} (k : ℕ) :
    (r ⊔ block {x, y}).topMass w k ≤
      r.topMass w k + min (min (r.mass w {x}) (r.mass w {y})) (r.nthMass w (k + 1)) := by
  refine topMass_le_iff.2 fun U hU => ?_
  by_cases hx : ∃ u ∈ U, r u x
  · obtain ⟨u, hu, hux⟩ := hx
    exact mass_sup_block_le_of_rel hw hu hux hU
  by_cases hy : ∃ u ∈ U, r u y
  · obtain ⟨u, hu, huy⟩ := hy
    rw [Set.pair_comm, min_comm (r.mass w {x})]
    exact mass_sup_block_le_of_rel hw hu huy hU
  push Not at hx hy
  rw [mass_sup_block_of_forall fun u hu => ⟨hx u hu, hy u hu⟩]
  have := le_min (le_min (mass_nonneg (r := r) hw {x}) (mass_nonneg (r := r) hw {y}))
    (nthMass_nonneg (r := r) hw (k + 1))
  linarith [mass_le_topMass (r := r) (w := w) hU]

/-! ### Sums over the classes -/

/-- A sum over the vertices of `w v h(w(K_v))` is the sum over the classes of `m h(m)`. -/
theorem sum_mul_mass_eq_classSum (h : ℝ → ℝ) :
    ∑ v, w v * h (r.mass w {v}) = r.classSum w fun m => m * h m := by
  classical
  rw [classSum, ← sum_fiberwise univ (Quotient.mk r)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  obtain rfl := (mem_filter.1 hv).2
  rw [mass_singleton_eq_sum_quotient]

/-- A merger of the classes of `x` and `y` changes `∑_C h(w(C))` by `h(x + y) - h(x) - h(y)`. -/
theorem classSum_sup_block {x y : V} (hxy : ¬r x y) (h : ℝ → ℝ) :
    (r ⊔ block {x, y}).classSum w h =
      r.classSum w h + (h (r.mass w {x} + r.mass w {y}) - h (r.mass w {x}) - h (r.mass w {y})) := by
  classical
  rw [classSum_sup_block_pair hxy, mass_singleton, mass_singleton]

/-- The masses of the classes add up to the total weight. -/
theorem classSum_id : (r.classSum w fun m => m) = ∑ v, w v := by
  have h := sum_mul_mass_eq_classSum (r := r) (w := w) fun _ => (1 : ℝ)
  simp only [mul_one] at h
  exact h.symm

/-! ### Averaging over the classes -/

variable (r) in
open Classical in
/-- **Averaging over the classes**: a double sum over the pairs of one class is the average, with
the weights `w z / w(K_z)`, of the double sums over the single classes `K_z`. -/
theorem sum_sum_ite_mul_eq (hw : ∀ v, 0 ≤ w v) (Φ : V → V → ℝ) :
    ∑ x, ∑ y, w x * w y * (if r x y then 1 else 0) * Φ x y =
      ∑ z, w z / r.mass w {z} * ∑ x with r z x, ∑ y with r z y, w x * w y * Φ x y := by
  -- the coefficient identity, for a vertex of positive weight
  have key : ∀ x y, 0 < w x →
      ∑ z, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
        (if r z y then (1 : ℝ) else 0)) = if r x y then 1 else 0 := by
    intro x y hx
    have hmpos : 0 < r.mass w {x} := lt_of_lt_of_le hx (r.le_mass_singleton hw x)
    by_cases hxy : r x y
    · simp only [hxy, ↓reduceIte]
      have hterm : ∀ z, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
          (if r z y then (1 : ℝ) else 0)) = (if r z x then w z else 0) / r.mass w {x} := by
        intro z
        by_cases h1 : r z x
        · have h2 : r z y := r.trans' h1 hxy
          simp [h1, h2, mass_singleton_congr h1]
        · simp [h1]
      simp only [hterm, ← Finset.sum_div]
      simp only [r.comm' (y := x)]
      rw [← mass_singleton_eq_sum_ite, div_self hmpos.ne']
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : r z x
      · by_cases h2 : r z y
        · exact absurd (r.trans' (r.symm' h1) h2) hxy
        · simp [h2]
      · simp [h1]
  -- expand the right side into a triple sum, with `z` innermost after the swap
  have e1 : ∀ z, w z / r.mass w {z} * ∑ x with r z x, ∑ y with r z y, w x * w y * Φ x y =
      ∑ x, ∑ y, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
        (if r z y then (1 : ℝ) else 0)) * (w x * w y * Φ x y) := by
    intro z
    simp only [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : r z x
    · simp [h, Finset.mul_sum, mul_ite]
    · simp [h]
  calc ∑ x, ∑ y, w x * w y * (if r x y then 1 else 0) * Φ x y
      = ∑ x, ∑ y, ∑ z, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
          (if r z y then (1 : ℝ) else 0)) * (w x * w y * Φ x y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : 0 < w x
        · rw [← Finset.sum_mul, key x y hx]
          ring
        · have hx0 : w x = 0 := le_antisymm (not_lt.1 hx) (hw x)
          simp [hx0]
    _ = ∑ x, ∑ z, ∑ y, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
          (if r z y then (1 : ℝ) else 0)) * (w x * w y * Φ x y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, w z / r.mass w {z} * (((if r z x then (1 : ℝ) else 0)) *
          (if r z y then (1 : ℝ) else 0)) * (w x * w y * Φ x y) := Finset.sum_comm
    _ = ∑ z, w z / r.mass w {z} * ∑ x with r z x, ∑ y with r z y, w x * w y * Φ x y :=
        Finset.sum_congr rfl fun z _ => (e1 z).symm

/-! ### The penalized mass -/

/-- `T_{k,a} = max over U of (mass U - a (#U - k)₊)`. -/
noncomputable def penalizedMass (r : Setoid V) (w : V → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun U : Finset V => r.mass w U - a * (#U - k : ℕ)

variable {k : ℕ} {a : ℝ}

/-- Every set of roots gives a lower bound for `T_{k,a}`. -/
theorem le_penalizedMass (U : Finset V) :
    r.mass w U - a * (#U - k : ℕ) ≤ r.penalizedMass w k a :=
  le_sup' (fun U : Finset V => r.mass w U - a * (#U - k : ℕ)) (mem_univ U)

/-- The defining property of `Setoid.penalizedMass`. -/
theorem penalizedMass_le_iff {c : ℝ} :
    r.penalizedMass w k a ≤ c ↔ ∀ U : Finset V, r.mass w U - a * (#U - k : ℕ) ≤ c := by
  rw [penalizedMass, sup'_le_iff]
  exact ⟨fun h U => h U (mem_univ U), fun h U _ => h U⟩

/-- `S_k ≤ T_{k,a}`. -/
theorem topMass_le_penalizedMass : r.topMass w k ≤ r.penalizedMass w k a := by
  obtain ⟨U, hU, hUS⟩ := r.exists_mass_eq_topMass w k
  have := le_penalizedMass (r := r) (w := w) (k := k) (a := a) U
  rw [Nat.sub_eq_zero_of_le hU] at this
  simpa [hUS] using this

/-- `T_{k,a} ≤ ∑ w` for `a ≥ 0`. -/
theorem penalizedMass_le_sum (hw : ∀ v, 0 ≤ w v) (ha : 0 ≤ a) :
    r.penalizedMass w k a ≤ ∑ v, w v :=
  penalizedMass_le_iff.2 fun U => by
    have := mass_le_sum (r := r) hw U
    have : 0 ≤ a * (#U - k : ℕ) := by positivity
    linarith

/-- `T_{k,a}` grows with the partition. -/
theorem penalizedMass_mono (hw : ∀ v, 0 ≤ w v) {s : Setoid V} (h : r ≤ s) :
    r.penalizedMass w k a ≤ s.penalizedMass w k a :=
  penalizedMass_le_iff.2 fun U =>
    (sub_le_sub_right (mass_mono hw h subset_rfl) _).trans (le_penalizedMass U)

/-- `T_{k,a}` decreases in `a`. -/
theorem penalizedMass_anti {a' : ℝ} (h : a ≤ a') :
    r.penalizedMass w k a' ≤ r.penalizedMass w k a :=
  penalizedMass_le_iff.2 fun U =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) _).trans
      (le_penalizedMass U)

/-- `T_{k,a} = S_k` when `L_{k+1} ≤ a`. -/
theorem penalizedMass_eq_topMass (hw : ∀ v, 0 ≤ w v) {k : ℕ} {a : ℝ}
    (h : r.nthMass w (k + 1) ≤ a) : r.penalizedMass w k a = r.topMass w k := by
  refine le_antisymm (penalizedMass_le_iff.2 fun U => ?_) topMass_le_penalizedMass
  have h1 := topMass_add_le (r := r) hw k (#U - k)
  have h2 : r.mass w U ≤ r.topMass w (k + (#U - k)) := mass_le_topMass (by omega)
  have h3 : ((#U - k : ℕ) : ℝ) * r.nthMass w (k + 1) ≤ a * (#U - k : ℕ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  linarith

/-- If the roots `U` meet the class of `x`, then after the merger their penalized mass is at most
`T_{k,a} + min {w(K_x), w(K_y), a}`. -/
theorem penalizedMass_sup_block_le_of_rel (hw : ∀ v, 0 ≤ w v) {x y : V} {U : Finset V} {u : V}
    (hu : u ∈ U) (hux : r u x) (ha : 0 ≤ a) :
    (r ⊔ block {x, y}).mass w U - a * (#U - k : ℕ) ≤
      r.penalizedMass w k a + min (min (r.mass w {x}) (r.mass w {y})) a := by
  classical
  rw [mass_sup_block_of_rel hu hux, ← min_add_add_left, ← min_add_add_left]
  refine le_min (le_min ?_ ?_) ?_
  · -- replace the root `u` of the class of `x` by `y`
    have h1 := mass_insert_le r w hw (insert y (U.erase u)) u
    rw [insert_comm, insert_erase hu, mass_singleton_congr hux] at h1
    have h2 := le_penalizedMass (r := r) (w := w) (k := k) (a := a) (insert y (U.erase u))
    have h3 : ((#(insert y (U.erase u)) - k : ℕ) : ℝ) ≤ (#U - k : ℕ) := by
      exact_mod_cast Nat.sub_le_sub_right (card_insert_erase_le y hu) k
    nlinarith
  · have h1 := mass_insert_le r w hw U y
    have h2 := le_penalizedMass (r := r) (w := w) (k := k) (a := a) U
    linarith
  · have h2 := le_penalizedMass (r := r) (w := w) (k := k) (a := a) (insert y U)
    have h3 : ((#(insert y U) - k : ℕ) : ℝ) ≤ (#U - k : ℕ) + 1 := by
      have := card_insert_le y U
      have : #(insert y U) - k ≤ #U - k + 1 := by omega
      exact_mod_cast this
    nlinarith

/-- A merger of the classes of `x` and `y` raises `T_{k,a}` by at most `min {x, y, a}`. -/
theorem penalizedMass_sup_block_le (hw : ∀ v, 0 ≤ w v) {x y : V} (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (r ⊔ block {x, y}).penalizedMass w k a ≤
      r.penalizedMass w k a + min (min (r.mass w {x}) (r.mass w {y})) a := by
  refine penalizedMass_le_iff.2 fun U => ?_
  by_cases hx : ∃ u ∈ U, r u x
  · obtain ⟨u, hu, hux⟩ := hx
    exact penalizedMass_sup_block_le_of_rel hw hu hux ha
  by_cases hy : ∃ u ∈ U, r u y
  · obtain ⟨u, hu, huy⟩ := hy
    rw [Set.pair_comm, min_comm (r.mass w {x})]
    exact penalizedMass_sup_block_le_of_rel hw hu huy ha
  push Not at hx hy
  rw [mass_sup_block_of_forall fun u hu => ⟨hx u hu, hy u hu⟩]
  have := le_min (le_min (mass_nonneg (r := r) hw {x}) (mass_nonneg (r := r) hw {y})) ha
  linarith [le_penalizedMass (r := r) (w := w) (k := k) (a := a) U]

end Setoid
