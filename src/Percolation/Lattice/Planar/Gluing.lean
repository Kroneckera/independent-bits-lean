/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.ArmEvent
public import Percolation.Lattice.Planar.CrossingBound

/-!
# Gluing of two arms in the plane

Outline: `GUIDE.md` §12.15a.

Below the correlation length two arms in the plane can be joined at a bounded cost: open circuits
around the two starting points catch the arms, and two long open crossings join the circuits. All
these events are increasing, so Harris' inequality applies.

* `Lattice.planeCircuit`: four crossings that form a circuit around a site.
  `Lattice.exists_conn_of_mem_planeCircuit`: all connections across the circuit lie in one cluster.
* `Lattice.pow_ten_mul_armProb_sq_le_twoPoint`: the two-point function is at least a constant times
  the square of an arm probability.
* `Lattice.pow_ten_mul_min_twoPoint_le`: `τ_p(0, x + y) ≥ c min (τ_p(0, x), τ_p(0, y))` below the
  correlation length, at large distances.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {p : unitInterval} {ω : Bond 2 → Bool} {c u v x y : Site 2} {j m n : ℕ}

/-- The event of four open crossings of `8 j × 2 j` rectangles that form a circuit around `c`
between the boxes of radius `2 j` and `4 j`. -/
def planeCircuit (c : Site 2) (j : ℕ) : Set (Bond 2 → Bool) :=
  (planeHorizCross (c 0 - 4 * j) (c 1 + 2 * j) (8 * j) (2 * j) ∩
    planeHorizCross (c 0 - 4 * j) (c 1 - 4 * j) (8 * j) (2 * j)) ∩
    (planeVertCross (c 0 + 2 * j) (c 1 - 4 * j) (2 * j) (8 * j) ∩
      planeVertCross (c 0 - 4 * j) (c 1 - 4 * j) (2 * j) (8 * j))

/-- Circuits are increasing events. -/
theorem isUpperSet_planeCircuit (c : Site 2) (j : ℕ) : IsUpperSet (planeCircuit c j) :=
  ((isUpperSet_crossEvent ..).inter (isUpperSet_crossEvent ..)).inter
    ((isUpperSet_crossEvent ..).inter (isUpperSet_crossEvent ..))

/-- Circuits are measurable events. -/
theorem measurableSet_planeCircuit (c : Site 2) (j : ℕ) : MeasurableSet (planeCircuit c j) :=
  ((measurableSet_crossEvent ..).inter (measurableSet_crossEvent ..)).inter
    ((measurableSet_crossEvent ..).inter (measurableSet_crossEvent ..))

/-- Harris' inequality for two increasing events of the plane. -/
private theorem mul_le_measureReal_inter_plane (p : unitInterval) {A B : Set (Bond 2 → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (law 2 p).real A * (law 2 p).real B ≤ (law 2 p).real (A ∩ B) := by
  rw [law_def]
  exact mul_le_bernMeasure_inter _ hA hB hmA hmB

/-- Harris' inequality for four increasing events of the same probability `H`. -/
private theorem pow_four_le_of_harris (p : unitInterval) {A B C D : Set (Bond 2 → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) (hD : IsUpperSet D)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) (hmC : MeasurableSet C)
    (hmD : MeasurableSet D) {H : ℝ} (hH : 0 ≤ H) (hA' : (law 2 p).real A = H)
    (hB' : (law 2 p).real B = H) (hC' : (law 2 p).real C = H) (hD' : (law 2 p).real D = H) :
    H ^ 4 ≤ (law 2 p).real ((A ∩ B) ∩ (C ∩ D)) := by
  have h1 := mul_le_measureReal_inter_plane p hA hB hmA hmB
  have h2 := mul_le_measureReal_inter_plane p hC hD hmC hmD
  have h3 := mul_le_measureReal_inter_plane p (hA.inter hB) (hC.inter hD)
    (hmA.inter hmB) (hmC.inter hmD)
  rw [hA', hB'] at h1
  rw [hC', hD'] at h2
  calc H ^ 4 = (H * H) * (H * H) := by ring
    _ ≤ (law 2 p).real (A ∩ B) * (law 2 p).real (C ∩ D) :=
      mul_le_mul h1 h2 (mul_nonneg hH hH) measureReal_nonneg
    _ ≤ _ := h3

/-- Harris' inequality for the four crossings of a circuit. -/
theorem pow_four_le_measureReal_planeCircuit (p : unitInterval) (c : Site 2) (j : ℕ) :
    rectCrossProb p (8 * j) (2 * j) ^ 4 ≤ (law 2 p).real (planeCircuit c j) :=
  pow_four_le_of_harris p (isUpperSet_crossEvent ..) (isUpperSet_crossEvent ..)
    (isUpperSet_crossEvent ..) (isUpperSet_crossEvent ..) (measurableSet_crossEvent ..)
    (measurableSet_crossEvent ..) (measurableSet_crossEvent ..) (measurableSet_crossEvent ..)
    (rectCrossProb_nonneg p _ _) (measureReal_planeHorizCross p _ _ _ _)
    (measureReal_planeHorizCross p _ _ _ _) (measureReal_planeVertCross p _ _ _ _)
    (measureReal_planeVertCross p _ _ _ _)

/-- Adjacent sites of `ℤ²` differ by at most one in the first coordinate. -/
private theorem adj_zero_le {u v : Site 2} (h : (graph 2).Adj u v) : v 0 ≤ u 0 + 1 := by
  rw [graph_two_adj_iff] at h; omega

/-- Adjacent sites of `ℤ²` differ by at most one in the second coordinate. -/
private theorem adj_one_le {u v : Site 2} (h : (graph 2).Adj u v) : v 1 ≤ u 1 + 1 := by
  rw [graph_two_adj_iff] at h; omega

/-- An open walk that leads from below the strip `[c, d]` to above it, inside the columns
`[a, b]`, meets an open horizontal crossing of the strip. -/
private theorem conn_of_exit_up {u z p q : Site 2} {a b c d : ℤ} {γ : (graph 2).Walk u z}
    (hγ : IsOpenWalk ω γ) (hγx : ∀ t ∈ γ.support, a ≤ t 0 ∧ t 0 ≤ b) (hcd : c ≤ d)
    (hu : u 1 ≤ c) (hz : d ≤ z 1) {w : (graph 2).Walk p q} (hw : IsOpenWalk ω w)
    (hp : p 0 ≤ a) (hq : b ≤ q 0) (hwy : ∀ t ∈ w.support, c ≤ t 1 ∧ t 1 ≤ d) :
    (network 2).conn ω u p := by
  obtain ⟨u', v', w', hu', hv', hsup, hedge, -⟩ :=
    SimpleGraph.Walk.exists_subwalk_between (f := fun t : Site 2 => t 1)
      (fun _ _ h => adj_one_le h) hcd γ hu hz
  have hw' : IsOpenWalk ω w' := hγ.of_edges_subset hedge
  have hx : ∀ t ∈ w'.support, a ≤ t 0 ∧ t 0 ≤ b := fun t ht => hγx t (hsup t ht).1
  have h1 : (network 2).conn ω p u' :=
    IsOpenWalk.conn_of_horiz_vert hw hw' hp hq hwy hu'.le hv'.ge hx
  have h2 : (network 2).conn ω u u' := hγ.conn_of_mem (hsup u' w'.start_mem_support).1
  exact ((network 2).conn ω).trans' h2 (((network 2).conn ω).symm' h1)

/-- An open walk that leads from the left of the strip `[a, b]` to its right, inside the rows
`[c, d]`, meets an open vertical crossing of the strip. -/
private theorem conn_of_exit_right {u z p q : Site 2} {a b c d : ℤ} {γ : (graph 2).Walk u z}
    (hγ : IsOpenWalk ω γ) (hγy : ∀ t ∈ γ.support, c ≤ t 1 ∧ t 1 ≤ d) (hab : a ≤ b)
    (hu : u 0 ≤ a) (hz : b ≤ z 0) {w : (graph 2).Walk p q} (hw : IsOpenWalk ω w)
    (hp : p 1 ≤ c) (hq : d ≤ q 1) (hwx : ∀ t ∈ w.support, a ≤ t 0 ∧ t 0 ≤ b) :
    (network 2).conn ω u p := by
  obtain ⟨u', v', w', hu', hv', hsup, hedge, -⟩ :=
    SimpleGraph.Walk.exists_subwalk_between (f := fun t : Site 2 => t 0)
      (fun _ _ h => adj_zero_le h) hab γ hu hz
  have hw' : IsOpenWalk ω w' := hγ.of_edges_subset hedge
  have hy : ∀ t ∈ w'.support, c ≤ t 1 ∧ t 1 ≤ d := fun t ht => hγy t (hsup t ht).1
  have h1 : (network 2).conn ω u' p :=
    IsOpenWalk.conn_of_horiz_vert hw' hw hu'.le hv'.ge hy hp hq hwx
  have h2 : (network 2).conn ω u u' := hγ.conn_of_mem (hsup u' w'.start_mem_support).1
  exact ((network 2).conn ω).trans' h2 h1

/-- **A circuit catches all connections across it**: they are joined to one common site. -/
theorem exists_conn_of_mem_planeCircuit (h : ω ∈ planeCircuit c j) :
    ∃ s, ∀ u v, (network 2).conn ω u v → supNorm (u - c) ≤ 2 * j → 4 * j ≤ supNorm (v - c) →
      (network 2).conn ω u s := by
  obtain ⟨uT, vT, wT, hT0, hT1, hTw, hTo⟩ := mem_planeHorizCross_iff.1 h.1.1
  obtain ⟨uB, vB, wB, hB0, hB1, hBw, hBo⟩ := mem_planeHorizCross_iff.1 h.1.2
  obtain ⟨uR, vR, wR, hR0, hR1, hRw, hRo⟩ := mem_planeVertCross_iff.1 h.2.1
  obtain ⟨uL, vL, wL, hL0, hL1, hLw, hLo⟩ := mem_planeVertCross_iff.1 h.2.2
  have hTy : ∀ t ∈ wT.support, c 1 + 2 * j ≤ t 1 ∧ t 1 ≤ c 1 + 4 * j := fun t ht => by
    have := mem_planeRect.1 (hTw t ht); push_cast at this; omega
  have hBy : ∀ t ∈ wB.support, c 1 - 4 * j ≤ t 1 ∧ t 1 ≤ c 1 - 2 * j := fun t ht => by
    have := mem_planeRect.1 (hBw t ht); push_cast at this; omega
  have hRx : ∀ t ∈ wR.support, c 0 + 2 * j ≤ t 0 ∧ t 0 ≤ c 0 + 4 * j := fun t ht => by
    have := mem_planeRect.1 (hRw t ht); push_cast at this; omega
  have hLx : ∀ t ∈ wL.support, c 0 - 4 * j ≤ t 0 ∧ t 0 ≤ c 0 - 2 * j := fun t ht => by
    have := mem_planeRect.1 (hLw t ht); push_cast at this; omega
  have hK1 : (network 2).conn ω uT uR :=
    IsOpenWalk.conn_of_horiz_vert (a := c 0 + 2 * j) (b := c 0 + 4 * j) (c := c 1 + 2 * j)
      (d := c 1 + 4 * j) hTo hRo (by omega) (by omega) hTy (by omega) (by omega)
      (fun t ht => hRx t ht)
  have hK2 : (network 2).conn ω uB uR :=
    IsOpenWalk.conn_of_horiz_vert (a := c 0 + 2 * j) (b := c 0 + 4 * j) (c := c 1 - 4 * j)
      (d := c 1 - 2 * j) hBo hRo (by omega) (by omega) hBy (by omega) (by omega)
      (fun t ht => hRx t ht)
  have hK3 : (network 2).conn ω uT uL :=
    IsOpenWalk.conn_of_horiz_vert (a := c 0 - 4 * j) (b := c 0 - 2 * j) (c := c 1 + 2 * j)
      (d := c 1 + 4 * j) hTo hLo (by omega) (by omega) hTy (by omega) (by omega)
      (fun t ht => hLx t ht)
  have hRT : (network 2).conn ω uR uT := ((network 2).conn ω).symm' hK1
  have hBT : (network 2).conn ω uB uT := ((network 2).conn ω).trans' hK2 hRT
  have hLT : (network 2).conn ω uL uT := ((network 2).conn ω).symm' hK3
  refine ⟨uT, fun u v hc hu hv => ?_⟩
  obtain ⟨z, w, hw, hbox, hz⟩ :=
    exists_isOpenWalk_box hc (hu.trans (by omega : 2 * j ≤ 4 * j)) hv
  have hu' : c 0 - 2 * j ≤ u 0 ∧ u 0 ≤ c 0 + 2 * j ∧
      c 1 - 2 * j ≤ u 1 ∧ u 1 ≤ c 1 + 2 * j := by
    have := coord_bounds_of_supNorm_le hu
    push_cast at this
    omega
  have hbox' : ∀ t ∈ w.support, c 0 - 4 * j ≤ t 0 ∧ t 0 ≤ c 0 + 4 * j ∧
      c 1 - 4 * j ≤ t 1 ∧ t 1 ≤ c 1 + 4 * j := fun t ht => by
    have := coord_bounds_of_supNorm_le (hbox t ht)
    push_cast at this
    omega
  have huz : (network 2).conn ω u z := hw.conn_of_mem w.end_mem_support
  rcases hz with h1 | h2 | h3 | h4
  · have hr : (network 2).conn ω u uR :=
      conn_of_exit_right (a := c 0 + 2 * j) (b := c 0 + 4 * j) (c := c 1 - 4 * j)
        (d := c 1 + 4 * j) hw (fun t ht => ⟨(hbox' t ht).2.2.1, (hbox' t ht).2.2.2⟩)
        (by omega) (by omega) (by omega) hRo (by omega) (by omega) hRx
    exact ((network 2).conn ω).trans' hr hRT
  · have hl : (network 2).conn ω z uL :=
      conn_of_exit_right (a := c 0 - 4 * j) (b := c 0 - 2 * j) (c := c 1 - 4 * j)
        (d := c 1 + 4 * j) hw.reverse
        (fun t ht => by
          have := hbox' t (by simpa using ht)
          exact ⟨this.2.2.1, this.2.2.2⟩)
        (by omega) (by omega) (by omega) hLo (by omega) (by omega) hLx
    exact ((network 2).conn ω).trans' (((network 2).conn ω).trans' huz hl) hLT
  · exact conn_of_exit_up (a := c 0 - 4 * j) (b := c 0 + 4 * j) (c := c 1 + 2 * j)
      (d := c 1 + 4 * j) hw (fun t ht => ⟨(hbox' t ht).1, (hbox' t ht).2.1⟩)
      (by omega) (by omega) (by omega) hTo (by omega) (by omega) hTy
  · have hb : (network 2).conn ω z uB :=
      conn_of_exit_up (a := c 0 - 4 * j) (b := c 0 + 4 * j) (c := c 1 - 4 * j)
        (d := c 1 - 2 * j) hw.reverse
        (fun t ht => by
          have := hbox' t (by simpa using ht)
          exact ⟨this.1, this.2.1⟩)
        (by omega) (by omega) (by omega) hBo (by omega) (by omega) hBy
    exact ((network 2).conn ω).trans' (((network 2).conn ω).trans' huz hb) hBT

/-- Two arms of radius `r`, from `0` and from a site `z` at distance more than `2 r`, bound the
two-point function between `0` and `z`. -/
private theorem twoPoint_le_armProb_sq_of_lt {r : ℕ} {z : Site 2} (h : 2 * r < supNorm z) :
    twoPoint p 0 z ≤ armProb 2 p r ^ 2 := by
  have hsub : {ω : Bond 2 → Bool | (network 2).conn ω 0 z} ⊆ armEvent 0 r ∩ armEvent z r := by
    intro ω hω
    obtain ⟨y, hy, hcy⟩ := exists_conn_inside_of_le_supNorm hω (n := r) (by rw [sub_zero]; omega)
    obtain ⟨y', hy', hcy'⟩ := exists_conn_inside_of_le_supNorm
      (((network 2).conn ω).symm' hω) (n := r) (by rw [zero_sub, supNorm_neg]; omega)
    exact ⟨mem_armEvent.2 ⟨y, hy, Network.conn_of_conn_inside _ hcy⟩,
      mem_armEvent.2 ⟨y', hy', Network.conn_of_conn_inside _ hcy'⟩⟩
  calc twoPoint p 0 z = (law 2 p).real {ω | (network 2).conn ω 0 z} := twoPoint_def p 0 z
    _ ≤ (law 2 p).real (armEvent 0 r ∩ armEvent z r) := measureReal_mono hsub
    _ ≤ armProb 2 p r ^ 2 :=
      measureReal_armEvent_inter_le p le_rfl (by rw [zero_sub, supNorm_neg]; exact h)

/-- A connection over a long distance has an arm at each of its ends. -/
theorem min_twoPoint_le_armProb_sq {r : ℕ} (h : 2 * r < max (supNorm x) (supNorm y)) :
    min (twoPoint p 0 x) (twoPoint p 0 y) ≤ armProb 2 p r ^ 2 := by
  rcases le_total (supNorm y) (supNorm x) with hxy | hxy
  · rw [max_eq_left hxy] at h
    exact (min_le_left _ _).trans (twoPoint_le_armProb_sq_of_lt h)
  · rw [max_eq_right hxy] at h
    exact (min_le_right _ _).trans (twoPoint_le_armProb_sq_of_lt h)

/-- A walk from a site at distance `4 j` from `c` that meets the ball of radius `2 j` around `c`
is joined to the common site of a circuit around `c`. -/
private theorem conn_of_walk_meets_ball {s a t b : Site 2} {w : (graph 2).Walk a b}
    (hs : ∀ u v, (network 2).conn ω u v → supNorm (u - c) ≤ 2 * j → 4 * j ≤ supNorm (v - c) →
      (network 2).conn ω u s) (hw : IsOpenWalk ω w) (ht : t ∈ w.support)
    (ht' : supNorm (t - c) ≤ 2 * j) (ha : 4 * j ≤ supNorm (a - c)) :
    (network 2).conn ω a s := by
  have hat : (network 2).conn ω a t := hw.conn_of_mem ht
  exact ((network 2).conn ω).trans' hat (hs t a (((network 2).conn ω).symm' hat) ht' ha)

/-- Two arms, two circuits and two long crossings join `0` to `u`. -/
theorem conn_of_mem_arms_inter_circuits (hj : 1 ≤ j) (hu : supNorm u < 256 * j)
    (h₁ : ω ∈ armEvent 0 (8 * j)) (h₂ : ω ∈ armEvent u (8 * j)) (h₃ : ω ∈ planeCircuit 0 j)
    (h₄ : ω ∈ planeCircuit u j) (h₅ : ω ∈ planeHorizCross (-(300 * j)) (-j) (600 * j) (2 * j))
    (h₆ : ω ∈ planeVertCross (u 0 - j) (u 1 - 300 * j) (2 * j) (600 * j)) :
    (network 2).conn ω 0 u := by
  obtain ⟨s₀, hs₀⟩ := exists_conn_of_mem_planeCircuit h₃
  obtain ⟨s₁, hs₁⟩ := exists_conn_of_mem_planeCircuit h₄
  obtain ⟨a₀, b₀, wh, ha₀, hb₀, hwh, hoh⟩ := mem_planeHorizCross_iff.1 h₅
  obtain ⟨a₁, b₁, wv, ha₁, hb₁, hwv, hov⟩ := mem_planeVertCross_iff.1 h₆
  obtain ⟨y, hy, hcy⟩ := mem_armEvent.1 h₁
  obtain ⟨y', hy', hcy'⟩ := mem_armEvent.1 h₂
  have hu0 := natAbs_le_supNorm u 0
  have hu1 := natAbs_le_supNorm u 1
  push_cast at ha₀ hb₀ ha₁ hb₁
  have hwy : ∀ z ∈ wh.support, -(j : ℤ) ≤ z 1 ∧ z 1 ≤ j := fun z hz => by
    have := mem_planeRect.1 (hwh z hz); push_cast at this; omega
  have hwv' : ∀ z ∈ wv.support, u 0 - j ≤ z 0 ∧ z 0 ≤ u 0 + j := fun z hz => by
    have := mem_planeRect.1 (hwv z hz); push_cast at this; omega
  have hs0 : (network 2).conn ω 0 s₀ :=
    hs₀ 0 y hcy (by rw [sub_self, supNorm_zero]; omega) (by omega)
  have hs1 : (network 2).conn ω u s₁ :=
    hs₁ u y' hcy' (by rw [sub_self, supNorm_zero]; omega) (by omega)
  -- the horizontal crossing meets the axis `z 0 = 0` inside the ball of radius `2 j`
  obtain ⟨t, t', w', ht, -, hsupt, -, -⟩ := SimpleGraph.Walk.exists_subwalk_between
    (f := fun t : Site 2 => t 0) (fun _ _ h => adj_zero_le h) le_rfl wh
    (show a₀ 0 ≤ 0 by omega) (show (0 : ℤ) ≤ b₀ 0 by omega)
  have ht0 : t 0 = 0 := ht
  have htw : t ∈ wh.support := (hsupt t w'.start_mem_support).1
  have htn : supNorm (t - 0) ≤ 2 * j := by
    have := hwy t htw
    rw [sub_zero]
    exact supNorm_le_iff.2 (Fin.forall_fin_two.2 ⟨by omega, by omega⟩)
  have han : 4 * j ≤ supNorm (a₀ - 0) := by
    have := natAbs_le_supNorm a₀ 0
    rw [sub_zero]
    omega
  have hA0 : (network 2).conn ω a₀ s₀ := conn_of_walk_meets_ball hs₀ hoh htw htn han
  -- the vertical crossing meets the row `z 1 = u 1` inside the ball of radius `2 j` around `u`
  obtain ⟨t₁, t₁', w₁', ht₁, -, hsupt₁, -, -⟩ := SimpleGraph.Walk.exists_subwalk_between
    (f := fun t : Site 2 => t 1) (fun _ _ h => adj_one_le h) le_rfl wv
    (show a₁ 1 ≤ u 1 by omega) (show u 1 ≤ b₁ 1 by omega)
  have ht₁1 : t₁ 1 = u 1 := ht₁
  have htw₁ : t₁ ∈ wv.support := (hsupt₁ t₁ w₁'.start_mem_support).1
  have htn₁ : supNorm (t₁ - u) ≤ 2 * j := by
    have := hwv' t₁ htw₁
    refine supNorm_le_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp only [Pi.sub_apply] <;> omega
  have han₁ : 4 * j ≤ supNorm (a₁ - u) := by
    have := natAbs_le_supNorm (a₁ - u) 1
    simp only [Pi.sub_apply] at this
    omega
  have hA1 : (network 2).conn ω a₁ s₁ := conn_of_walk_meets_ball hs₁ hov htw₁ htn₁ han₁
  -- the two crossings meet
  have hjoin : (network 2).conn ω a₀ a₁ :=
    IsOpenWalk.conn_of_horiz_vert (a := u 0 - j) (b := u 0 + j) (c := -(j : ℤ)) (d := j)
      hoh hov (by omega) (by omega) hwy (by omega) (by omega) hwv'
  have h0 : (network 2).conn ω 0 a₀ := ((network 2).conn ω).trans' hs0
    (((network 2).conn ω).symm' hA0)
  have h1 : (network 2).conn ω 0 a₁ := ((network 2).conn ω).trans' h0 hjoin
  exact ((network 2).conn ω).trans' (((network 2).conn ω).trans' h1 hA1)
    (((network 2).conn ω).symm' hs1)

/-- **Gluing of two arms**: a lower bound `c₀` for the crossing probabilities of long rectangles
gives `τ_p(0, u) ≥ c₀ ^ 10 π_p(8 j) ^ 2`. -/
theorem pow_ten_mul_armProb_sq_le_twoPoint {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hj : 1 ≤ j)
    (hu : supNorm u < 256 * j) (h : c₀ ≤ rectCrossProb p (600 * j) (2 * j)) :
    c₀ ^ 10 * armProb 2 p (8 * j) ^ 2 ≤ twoPoint p 0 u := by
  have hcs : c₀ ≤ rectCrossProb p (8 * j) (2 * j) :=
    h.trans (rectCrossProb_le_rectCrossProb p (by omega) le_rfl)
  set E : Fin 6 → Set (Bond 2 → Bool) := ![armEvent 0 (8 * j), armEvent u (8 * j),
    planeCircuit 0 j, planeCircuit u j, planeHorizCross (-(300 * j)) (-j) (600 * j) (2 * j),
    planeVertCross (u 0 - j) (u 1 - 300 * j) (2 * j) (600 * j)] with hE
  have hup : ∀ i ∈ (univ : Finset (Fin 6)), IsUpperSet (E i) := by
    intro i _
    fin_cases i
    exacts [isUpperSet_armEvent _ _, isUpperSet_armEvent _ _, isUpperSet_planeCircuit _ _,
      isUpperSet_planeCircuit _ _, isUpperSet_crossEvent ..,
      (isUpperSet_crossEvent ..)]
  have hm : ∀ i ∈ (univ : Finset (Fin 6)), MeasurableSet (E i) := by
    intro i _
    fin_cases i
    exacts [measurableSet_armEvent _ _, measurableSet_armEvent _ _,
      measurableSet_planeCircuit _ _, measurableSet_planeCircuit _ _,
      measurableSet_crossEvent .., measurableSet_crossEvent ..]
  have hH := prod_le_bernMeasure_biInter (fun _ : Bond 2 => p) univ hup hm
  rw [← law_def 2 p] at hH
  have hint : (⋂ i ∈ (univ : Finset (Fin 6)), E i) ⊆ {ω | (network 2).conn ω 0 u} := by
    intro ω hω
    have hω' := fun i => Set.mem_iInter₂.1 hω i (mem_univ i)
    exact conn_of_mem_arms_inter_circuits hj hu (hω' 0) (hω' 1) (hω' 2) (hω' 3) (hω' 4)
      (hω' 5)
  have e0 : armProb 2 p (8 * j) ≤ (law 2 p).real (E 0) :=
    (measureReal_armEvent p 0 (8 * j)).ge
  have e1 : armProb 2 p (8 * j) ≤ (law 2 p).real (E 1) :=
    (measureReal_armEvent p u (8 * j)).ge
  have e2 : c₀ ^ 4 ≤ (law 2 p).real (E 2) :=
    (pow_le_pow_left₀ hc₀ hcs 4).trans (pow_four_le_measureReal_planeCircuit p 0 j)
  have e3 : c₀ ^ 4 ≤ (law 2 p).real (E 3) :=
    (pow_le_pow_left₀ hc₀ hcs 4).trans (pow_four_le_measureReal_planeCircuit p u j)
  have e4 : c₀ ≤ (law 2 p).real (E 4) :=
    (measureReal_planeHorizCross p _ _ _ _).symm ▸ h
  have e5 : c₀ ≤ (law 2 p).real (E 5) :=
    (measureReal_planeVertCross p _ _ _ _).symm ▸ h
  have hlow : c₀ ^ 10 * armProb 2 p (8 * j) ^ 2 ≤ ∏ i, (law 2 p).real (E i) := by
    rw [Fin.prod_univ_six]
    calc c₀ ^ 10 * armProb 2 p (8 * j) ^ 2
        = armProb 2 p (8 * j) * armProb 2 p (8 * j) * c₀ ^ 4 * c₀ ^ 4 * c₀ * c₀ := by ring
      _ ≤ (law 2 p).real (E 0) * (law 2 p).real (E 1) * (law 2 p).real (E 2) *
          (law 2 p).real (E 3) * (law 2 p).real (E 4) * (law 2 p).real (E 5) := by
        gcongr
        exact armProb_nonneg 2 p (8 * j)
  calc c₀ ^ 10 * armProb 2 p (8 * j) ^ 2 ≤ ∏ i, (law 2 p).real (E i) := hlow
    _ ≤ (law 2 p).real (⋂ i ∈ (univ : Finset (Fin 6)), E i) := hH
    _ ≤ (law 2 p).real {ω | (network 2).conn ω 0 u} := measureReal_mono hint
    _ = twoPoint p 0 u := (twoPoint_def p 0 u).symm

/-- **Comparison of two-point functions below the correlation length**, at large distances. -/
theorem pow_ten_mul_min_twoPoint_le (hp : 0 < p) (hn : 64 ≤ max (supNorm x) (supNorm y))
    (hlam : invCorrLength 2 p * max (supNorm x) (supNorm y) ≤ 1) :
    (planeCrossConst : ℝ) ^ 10 * min (twoPoint p 0 x) (twoPoint p 0 y) ≤ twoPoint p 0 (x + y) := by
  set n := max (supNorm x) (supNorm y) with hn_def
  have hx : supNorm x ≤ n := le_max_left _ _
  have hy : supNorm y ≤ n := le_max_right _ _
  set j := n / 64 with hj_def
  have hj : 1 ≤ j := by omega
  have hsum : supNorm (x + y) < 256 * j := by
    have := supNorm_add_le x y
    omega
  have hnj : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
  have hlam' : invCorrLength 2 p * j ≤ 1 :=
    (mul_le_mul_of_nonneg_left hnj (invCorrLength_nonneg 2 p)).trans hlam
  have hc₀ : (0 : ℝ) ≤ planeCrossConst := by exact_mod_cast planeCrossConst_pos.le
  have hmin := min_twoPoint_le_armProb_sq (p := p) (r := 8 * j) (x := x) (y := y) (by omega)
  have hbig := pow_ten_mul_armProb_sq_le_twoPoint (u := x + y) hc₀ hj hsum
    (planeCrossConst_le_rectCrossProb hp hj hlam')
  calc (planeCrossConst : ℝ) ^ 10 * min (twoPoint p 0 x) (twoPoint p 0 y)
      ≤ (planeCrossConst : ℝ) ^ 10 * armProb 2 p (8 * j) ^ 2 :=
        mul_le_mul_of_nonneg_left hmin (pow_nonneg hc₀ _)
    _ ≤ twoPoint p 0 (x + y) := hbig

end Percolation.Lattice
