/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Percolation.Law.TwoPiece
public import Percolation.ThreePoint.ClosureGap.EdgePair
public import Percolation.ThreePoint.Entropy.FanPath
public import Percolation.Undecidability.Pair.Bond.EntropyBound
public import Percolation.Undecidability.Reduction.Monitor.Entropy

/-!
# Calibrated fans on a two-dimensional slice

Thin the two ends of a fan, then join two copies along the root and the first end.
The trace on either copy sees the other copy as a single random bond. This fixes three
connection probabilities while preserving a lower bound on covariance per unit defect.
The two-piece equality then controls the excess between the remaining ends.
See `GUIDE.md` §10, pair probabilities of bond laws.
-/

@[expose] public section

open Set Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-! ### The contribution of the opposite piece -/

private theorem connProb_eq_isolation {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    connProb μ i j = 1 - isolProb μ i - isolProb μ j + μ ⊥ := by
  rw [connProb_fin_three μ hij hik hjk, isolProb_fin_three, isolProb_fin_three,
    ← hμ, sum_setoid_fin_three_of_ne μ hij hik hjk]
  ring

private theorem rootBond_connections {μ : Setoid (Fin 3) → ℝ} (hμ : ∑ π, μ π = 1) (q : ℝ) :
    let ν := lawJoin μ (hyperedgeLaw {0, 1} q)
    connProb ν 0 1 = connProb μ 0 1 + q * (1 - connProb μ 0 1) ∧
      connProb ν 0 2 = connProb μ 0 2 + q * μ (alone 0) := by
  intro ν
  have hν : ∑ π, ν π = 1 := by rw [sum_lawJoin, hμ, sum_hyperedgeLaw, one_mul]
  have h₀₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₀₂ : (0 : Fin 3) ≠ 2 := by decide
  have h₁₂ : (1 : Fin 3) ≠ 2 := by decide
  have hcard : 1 < ({0, 1} : Finset (Fin 3)).card := by decide
  rw [connProb_eq_isolation hν h₀₁ h₀₂ h₁₂, connProb_eq_isolation hμ h₀₁ h₀₂ h₁₂,
    connProb_eq_isolation hν h₀₂ h₀₁ h₁₂.symm, connProb_eq_isolation hμ h₀₂ h₀₁ h₁₂.symm]
  simp only [ν, isolProb_lawJoin, lawJoin_apply_bot, hyperedgeLaw_bot hcard,
    isolProb_hyperedgeLaw_of_mem hcard (i := 0) (by decide),
    isolProb_hyperedgeLaw_of_mem hcard (i := 1) (by decide),
    isolProb_hyperedgeLaw_of_notMem (S := {0, 1}) (i := (2 : Fin 3)) (by decide),
    isolProb_fin_three μ 0]
  constructor <;> ring

private theorem opposite_trace {T : Type*} [Finite T] {f g : Fin 3 → T}
    (hf : Function.Injective f) (hg : Function.Injective g) (h₀ : f 0 = g 0) (h₁ : f 1 = g 1)
    (h₂ : f 2 ∉ range g) {ν : Setoid (Fin 3) → ℝ} (hs : ∑ σ, ν σ = 1) :
    lawComap f (lawMap g ν) = hyperedgeLaw {0, 1} (connProb ν 0 1) := by
  classical
  have test (φ : Setoid (Fin 3) → ℝ) :
      ∑ π, lawComap f (lawMap g ν) π * φ π =
        ∑ π, hyperedgeLaw {0, 1} (connProb ν 0 1) π * φ π := by
    rw [sum_lawComap_mul, sum_lawMap_mul, sum_hyperedgeLaw_mul, Finset.coe_pair,
      block_pair_fin_three (k := 2) (by decide) (by decide) (by decide)]
    let A : Set (Setoid (Fin 3)) := {σ | σ 0 1}
    have point (σ : Setoid (Fin 3)) : φ ((σ.map g).comap f) =
        φ ⊥ + A.indicator 1 σ * (φ (alone 2) - φ ⊥) := by
      have h (i : Fin 3) (hi : 2 ≠ i) : ¬(σ.map g).comap f 2 i :=
        fun h => hi (hf ((Setoid.map_rel_iff_eq_of_notMem_range σ h₂).mp h))
      have h01 : (σ.map g).comap f 0 1 ↔ σ 0 1 := by
        rw [Setoid.comap_rel, h₀, h₁, Setoid.map_rel_map_iff σ hg]
      by_cases ha : σ ∈ A
      · have he := (setoid_fin_three_eq_alone_iff (i := 2) (j := 0) (k := 1)
          (by decide) (by decide) (by decide)).mpr ⟨h01.mpr ha, h 0 (by decide)⟩
        rw [he, indicator_of_mem ha, Pi.one_apply, one_mul, add_sub_cancel]
      · have he := (setoid_fin_three_eq_bot_iff (i := 2) (j := 0) (k := 1)
          (by decide) (by decide) (by decide)).mpr
          ⟨h 0 (by decide), h 1 (by decide), mt h01.mp ha⟩
        rw [he, indicator_of_notMem ha, zero_mul, add_zero]
    simp only [point, mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hs,
      ← lawProb_eq_sum_mul]
    change 1 * φ ⊥ + connProb ν 0 1 * (φ (alone 2) - φ ⊥) = _
    ring
  funext π
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using test fun σ => if σ = π then 1 else 0

/-! ### Calibration -/

/-- Retention probability of the first end: it must reach the root with probability `1 / 4`. -/
noncomputable def sliceSb (L : ℕ) (u : ℝ) : ℝ := (1 / 4) / connProb (interpFan L u) 0 1

/-- The fan after calibrating the first end. -/
noncomputable def sliceMid (L : ℕ) (u : ℝ) : Setoid (Fin 3) → ℝ :=
  lawThin 1 (sliceSb L u) (interpFan L u)

/-- Retention probability of the second end, accounting for the bond from the opposite piece. -/
noncomputable def sliceSe (L : ℕ) (u : ℝ) : ℝ :=
  (1 / 4) / connProb (lawJoin (sliceMid L u) (hyperedgeLaw {0, 1} (1 / 4))) 0 2

/-- One piece, with both ends thinned. -/
noncomputable def slicePiece (L : ℕ) (u : ℝ) : Setoid (Fin 3) → ℝ :=
  lawThin 2 (sliceSe L u) (sliceMid L u)

/-- The four-terminal law obtained by joining two independent calibrated fans at `0, 1`. -/
noncomputable def fanSliceLaw (L : ℕ) (u : ℝ) : Setoid (Fin 4) → ℝ :=
  lawJoin (lawMap ![0, 1, 2] (slicePiece L u)) (lawMap ![0, 1, 3] (slicePiece L u))

/-- The first calibration divides the target by the original probability. -/
theorem sliceSb_def (L : ℕ) (u : ℝ) :
    sliceSb L u = (1 / 4) / connProb (interpFan L u) 0 1 := rfl

/-- The intermediate law is obtained by thinning the first end. -/
theorem sliceMid_def (L : ℕ) (u : ℝ) : sliceMid L u = lawThin 1 (sliceSb L u) (interpFan L u) := rfl

/-- The second calibration uses the intermediate law with a root bond. -/
theorem sliceSe_def (L : ℕ) (u : ℝ) :
    sliceSe L u = (1 / 4) / connProb (lawJoin (sliceMid L u) (hyperedgeLaw {0, 1} (1 / 4))) 0 2 :=
  rfl

/-- The second thinning produces the law put into each side of the join. -/
theorem slicePiece_def (L : ℕ) (u : ℝ) :
    slicePiece L u = lawThin 2 (sliceSe L u) (sliceMid L u) := rfl

/-- The two embeddings used to form the symmetric join. -/
theorem fanSliceLaw_def (L : ℕ) (u : ℝ) :
    fanSliceLaw L u = lawJoin (lawMap ![0, 1, 2] (slicePiece L u))
      (lawMap ![0, 1, 3] (slicePiece L u)) := rfl

/-- The intermediate law has mass one. -/
@[simp] theorem sum_sliceMid (L : ℕ) (u : ℝ) : ∑ π, sliceMid L u π = 1 := by
  rw [sliceMid_def, sum_lawThin, sum_interpFan]

/-- Each piece has mass one. -/
@[simp] theorem sum_slicePiece (L : ℕ) (u : ℝ) : ∑ π, slicePiece L u π = 1 := by
  rw [slicePiece_def, sum_lawThin, sum_sliceMid]

/-- The symmetric join has mass one. -/
@[simp] theorem sum_fanSliceLaw (L : ℕ) (u : ℝ) : ∑ π, fanSliceLaw L u π = 1 := by
  rw [fanSliceLaw_def, sum_lawJoin, sum_lawMap, sum_lawMap, sum_slicePiece, one_mul]

private theorem quarter_div_mem {p : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 1) :
    (1 / 4) / p ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  have h₀ : 0 < p := lt_of_lt_of_le (by norm_num) hp
  exact ⟨(le_div_iff₀ h₀).mpr (mul_le_of_le_one_right (by norm_num) hp'),
    (div_le_iff₀ h₀).mpr (by linarith only [hp])⟩

private theorem bias_of_quarter {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (1 / 2)) : p ∈ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (by norm_num) (by norm_num) hp

/-- The first thinning keeps between one quarter and one half of the original connections. -/
theorem sliceSb_mem (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sliceSb L u ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
  quarter_div_mem (interpFan_bounds L hu).2.2.2.1 (connProb_mem_Icc_of_mem_bondClosure
    (bondLaws_subset_bondClosure _ (interpFan_mem_bondLaws L hu)) 0 1).2

private theorem sliceMid_mem (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sliceMid L u ∈ bondLaws (Fin 3) :=
  lawThin_mem_bondLaws 1 (bias_of_quarter (sliceSb_mem L hu)) (interpFan_mem_bondLaws L hu)

private theorem quarterBond_mem {ν : Setoid (Fin 3) → ℝ} (hν : ν ∈ bondLaws (Fin 3)) :
    lawJoin ν (hyperedgeLaw {0, 1} (1 / 4)) ∈ bondLaws (Fin 3) :=
  lawJoin_mem_bondLaws hν (hyperedgeLaw_mem_bondLaws _ (by norm_num) (by decide))

private theorem half_le_second (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ connProb (lawJoin (sliceMid L u) (hyperedgeLaw {0, 1} (1 / 4))) 0 2 := by
  have hd := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ (sliceMid_mem L hu)) (alone 0)
  rw [(rootBond_connections (sum_sliceMid L u) (1 / 4)).2]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hd))
  rw [sliceMid_def, connProb_lawThin_of_ne (by decide) (by decide)]
  exact (interpFan_bounds L hu).2.2.2.2

/-- The second retention probability also lies between one quarter and one half. -/
theorem sliceSe_mem (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sliceSe L u ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
  quarter_div_mem (half_le_second L hu) (connProb_mem_Icc_of_mem_bondClosure
    (bondLaws_subset_bondClosure _ (quarterBond_mem (sliceMid_mem L hu))) 0 2).2

/-- The calibrated three-terminal law is a bond law. -/
theorem slicePiece_mem_bondLaws (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    slicePiece L u ∈ bondLaws (Fin 3) :=
  lawThin_mem_bondLaws 2 (bias_of_quarter (sliceSe_mem L hu)) (sliceMid_mem L hu)

/-- Realizability of the four-terminal law throughout the interpolation. -/
theorem fanSliceLaw_mem_bondLaws (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    fanSliceLaw L u ∈ bondLaws (Fin 4) := by
  have h := slicePiece_mem_bondLaws L hu
  exact lawJoin_mem_bondLaws (lawMap_mem_bondLaws _ h) (lawMap_mem_bondLaws _ h)

/-- The connection between the shared labels has probability one quarter in each piece. -/
theorem connProb_slicePiece (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    connProb (slicePiece L u) 0 1 = 1 / 4 := by
  have h := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (interpFan_bounds L hu).2.2.2.1
  rw [slicePiece_def, connProb_lawThin_of_ne (by decide) (by decide), sliceMid_def,
    connProb_lawThin_right (by decide), sliceSb_def, div_mul_cancel₀ _ h.ne']

/-- Both traces are the same three-terminal law, with one extra bond of bias `1 / 4`. -/
theorem fanSliceLaw_traces (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let ρ := lawJoin (slicePiece L u) (hyperedgeLaw {0, 1} (1 / 4))
    lawComap ![0, 1, 2] (fanSliceLaw L u) = ρ ∧ lawComap ![0, 1, 3] (fanSliceLaw L u) = ρ := by
  dsimp only
  rw [fanSliceLaw_def]
  constructor
  · rw [lawComap_lawJoin_lawMap (by decide),
      opposite_trace (T := Fin 4) (f := ![0, 1, 2]) (g := ![0, 1, 3]) (by decide)
        (by decide) rfl rfl (by decide) (sum_slicePiece L u),
      connProb_slicePiece L hu]
  · rw [lawJoin_comm, lawComap_lawJoin_lawMap (by decide),
      opposite_trace (T := Fin 4) (f := ![0, 1, 3]) (g := ![0, 1, 2]) (by decide)
        (by decide) rfl rfl (by decide) (sum_slicePiece L u),
      connProb_slicePiece L hu]

private theorem calibrated_trace (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let ρ := lawJoin (slicePiece L u) (hyperedgeLaw {0, 1} (1 / 4))
    connProb ρ 0 1 = 7 / 16 ∧ connProb ρ 0 2 = 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := rootBond_connections (sum_slicePiece L u) (1 / 4)
  refine ⟨h₁.trans ?_, h₂.trans ?_⟩
  · rw [connProb_slicePiece L hu]
    norm_num
  · have h := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (half_le_second L hu)
    rw [slicePiece_def, connProb_lawThin_right (by decide), lawThin_fin_three_alone (by decide),
      mul_left_comm (1 / 4 : ℝ), ← mul_add, ← (rootBond_connections (sum_sliceMid L u) (1 / 4)).2,
      sliceSe_def, div_mul_cancel₀ _ h.ne']

private theorem continuousOn_sliceMid (L : ℕ) : ContinuousOn (sliceMid L) (Icc 0 1) := by
  have hp := (continuous_connProb (T := Fin 3) 0 1).comp (continuous_interpFan L)
  have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : connProb (interpFan L u) 0 1 ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (interpFan_bounds L hu).2.2.2.1).ne'
  have hb : ContinuousOn (sliceSb L) (Icc 0 1) :=
    (continuousOn_const (c := (1 / 4 : ℝ))).div hp.continuousOn hn
  have hm := (continuous_lawThin (T := Fin 3) 1).comp_continuousOn
    (hb.prodMk (continuous_interpFan L).continuousOn)
  exact hm

private theorem continuousOn_slicePiece (L : ℕ) : ContinuousOn (slicePiece L) (Icc 0 1) := by
  have hm := continuousOn_sliceMid L
  have hc : ContinuousOn (fun _ : ℝ => hyperedgeLaw ({0, 1} : Finset (Fin 3)) (1 / 4))
      (Icc 0 1) := continuousOn_const
  have hρ := continuous_lawJoin.comp_continuousOn (hm.prodMk hc)
  have hq := (continuous_connProb (T := Fin 3) 0 2).comp_continuousOn hρ
  have he : ContinuousOn (sliceSe L) (Icc 0 1) :=
    (continuousOn_const (c := (1 / 4 : ℝ))).div hq fun _ hu =>
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (half_le_second L hu)).ne'
  have hp := (continuous_lawThin (T := Fin 3) 2).comp_continuousOn (he.prodMk hm)
  exact hp

private theorem continuous_twinJoin (f g : Fin 3 → Fin 4) :
    Continuous fun ν : Setoid (Fin 3) → ℝ => lawJoin (lawMap f ν) (lawMap g ν) := by
  have h := continuous_lawJoin.comp ((continuous_lawMap f).prodMk (continuous_lawMap g))
  exact h

/-- The entire four-terminal law, not just its pair readings, is continuous along the path. -/
theorem continuousOn_fanSliceLaw (L : ℕ) : ContinuousOn (fanSliceLaw L) (Icc 0 1) := by
  have h := (continuous_twinJoin ![0, 1, 2] ![0, 1, 3]).comp_continuousOn
    (continuousOn_slicePiece L)
  simpa only [Function.comp_def, ← fanSliceLaw_def] using h

/-- Continuity of the horizontal coordinate on each path segment. -/
theorem continuousOn_fanSliceLaw_x (L : ℕ) :
    ContinuousOn (fun u => twoAnchorX (fanSliceLaw L u) 1 0 2) (Icc 0 1) :=
  (continuous_twoAnchorX 1 0 2).comp_continuousOn (continuousOn_fanSliceLaw L)

/-- Calibration respects the common endpoint of successive paths. -/
theorem fanSliceLaw_one_eq_next_zero (L : ℕ) :
    fanSliceLaw L 1 = fanSliceLaw (L + 1) 0 := by
  simp only [fanSliceLaw_def, slicePiece_def, sliceSe_def, sliceMid_def, sliceSb_def,
    interpFan_one_eq_next_zero]

/-! ### Readings on the slice -/

private theorem trace_readings {μ : Setoid (Fin 4) → ℝ} {ρ : Setoid (Fin 3) → ℝ} {j : Fin 4}
    (h : lawComap ![0, 1, j] μ = ρ) :
    connProb μ 1 0 = connProb ρ 0 1 ∧ connProb μ j 0 = connProb ρ 0 2 ∧
    twoAnchorDelta μ 1 0 j = ρ (alone 0) ∧
    twoAnchorX μ 1 0 j = rootCov ρ 0 1 2 + ρ (alone 0) := by
  rw [← h, connProb_lawComap, connProb_lawComap, twoAnchorX_eq_cov_add, alone_zero_lawComap]
  exact ⟨connProb_comm μ 1 0, connProb_comm μ j 0, rfl, rfl⟩

private theorem slice_coordinates (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let μ := fanSliceLaw L u
    connProb μ 1 0 = 7 / 16 ∧ connProb μ 2 0 = 1 / 4 ∧ connProb μ 3 0 = 1 / 4 ∧
    twoAnchorX μ 1 0 2 = twoAnchorX μ 1 0 3 ∧ twoAnchorDelta μ 1 0 2 = twoAnchorDelta μ 1 0 3 := by
  obtain ⟨h₂, h₃⟩ := fanSliceLaw_traces L hu
  obtain ⟨ht, hq⟩ := calibrated_trace L hu
  obtain ⟨ht₂, hq₂, hd₂, hx₂⟩ := trace_readings h₂
  obtain ⟨-, hq₃, hd₃, hx₃⟩ := trace_readings h₃
  exact ⟨ht₂.trans ht, hq₂.trans hq, hq₃.trans hq, hx₂.trans hx₃.symm, hd₂.trans hd₃.symm⟩

private theorem trace_defect_cov (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let μ := fanSliceLaw L u
    let d := twoAnchorDelta μ 1 0 2
    let a := 3 / 4 * sliceSe L u * sliceSb L u
    d = a * interpFan L u (alone 0) ∧
      a * rootCov (interpFan L u) 0 1 2 + d ≤ twoAnchorX μ 1 0 2 := by
  obtain ⟨-, -, hd, hx⟩ := trace_readings (fanSliceLaw_traces L hu).1
  obtain ⟨hδ, hc⟩ := lawJoin_rootBond_rootCov (sum_slicePiece L u) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) (1 / 4)
  have h₀ := nonneg_of_mem_bondClosure
    (bondLaws_subset_bondClosure _ (slicePiece_mem_bondLaws L hu)) (alone 0)
  dsimp only
  rw [hd, hx, hδ, hc, connProb_slicePiece L hu]
  constructor
  · rw [slicePiece_def, lawThin_fin_three_alone (by decide), sliceMid_def,
      lawThin_fin_three_alone (by decide)]
    ring
  · apply add_le_add_left
    have hm : 3 / 4 * sliceSe L u * sliceSb L u * rootCov (interpFan L u) 0 1 2 =
        (1 - 1 / 4) * rootCov (slicePiece L u) 0 1 2 := by
      rw [slicePiece_def, rootCov_lawThin_two, sliceMid_def, rootCov_lawThin_one]
      ring
    rw [hm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) h₀) (by norm_num))) (by norm_num)

private theorem slice_defect_bounds (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let μ := fanSliceLaw L u
    let d := twoAnchorDelta μ 1 0 2
    1 / 4 ^ (L + 5) ≤ d ∧ d ≤ 1 / 4 ^ (L + 2) ∧
      (2 * (L : ℝ) + 15) / 8 * d ≤ twoAnchorX μ 1 0 2 := by
  obtain ⟨hlo, hhi, hc, -, -⟩ := interpFan_bounds L hu
  obtain ⟨hd, hx⟩ := trace_defect_cov L hu
  let a := 3 / 4 * sliceSe L u * sliceSb L u
  obtain ⟨hb, hb'⟩ := sliceSb_mem L hu
  obtain ⟨he, he'⟩ := sliceSe_mem L hu
  have ha : 1 / 32 ≤ a := by
    calc (1 / 32 : ℝ) ≤ 3 / 4 * (1 / 4) * (1 / 4) := by norm_num
      _ ≤ a := mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hb (by norm_num)
        (mul_nonneg (by norm_num) (bias_of_quarter (sliceSe_mem L hu)).1)
  have ha' : a ≤ 1 / 2 := by
    calc a ≤ 3 / 4 * (1 / 2) * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he' (by norm_num)) hb'
            (bias_of_quarter (sliceSb_mem L hu)).1 (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have ha₀ := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 32) ha
  have hd₀ : 0 ≤ interpFan L u (alone 0) := le_trans (by positivity) hlo
  dsimp only
  rw [hd] at hx ⊢
  refine ⟨?_, ?_, ?_⟩
  · calc (1 : ℝ) / 4 ^ (L + 5) = 1 / 32 * ((1 / 2) / 4 ^ (L + 2)) := by ring
      _ ≤ _ := mul_le_mul ha hlo (by positivity) ha₀
  · exact (mul_le_mul ha' hhi hd₀ (by norm_num)).trans_eq (by ring)
  · have ht := mul_le_mul_of_nonneg_left hc ha₀
    dsimp only [a] at ht
    exact le_trans (by linarith only [ht]) hx

private theorem slice_log_le (L : ℕ) {z : ℝ} (hz : 1 / 4 ^ (L + 5) ≤ z) :
    Real.log (1 / z) ≤ 2 * ((L : ℝ) + 5) := by
  have hz₀ : 0 < z := lt_of_lt_of_le (by positivity) hz
  have h := Real.log_le_log (one_div_pos.mpr hz₀)
    (one_div_le_one_div_of_le (by positivity) hz)
  rw [one_div_one_div, Real.log_pow] at h
  have h₄ : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm]
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))

private theorem slice_x_lower (L : ℕ) {d x : ℝ} (hd : 1 / 4 ^ (L + 5) ≤ d)
    (hr : (2 * (L : ℝ) + 15) / 8 * d ≤ x) :
    (3 / 65536 : ℝ) * ((L : ℝ) + 1) / 4 ^ L ≤ x := by
  calc (3 / 65536 : ℝ) * ((L : ℝ) + 1) / 4 ^ L
      ≤ (1 / 4096) * ((L : ℝ) + 1) / 4 ^ L := by
        gcongr ?_ * _ / _
        norm_num
    _ = (((L : ℝ) + 1) / 4) * (1 / 4 ^ (L + 5)) := by ring
    _ ≤ (2 * (L : ℝ) + 15) / 8 * d :=
      mul_le_mul (by linarith only) hd (by positivity) (by positivity)
    _ ≤ x := hr

private theorem slice_x_half {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondLaws (Fin 4))
    (hq : connProb μ 2 0 = 1 / 4) (hd : twoAnchorDelta μ 1 0 2 ≤ 1 / 16) :
    twoAnchorX μ 1 0 2 ≤ 1 / 2 := by
  have hcl := bondLaws_subset_bondClosure _ hμ
  have h := (lawProb_hitAnchor_identities μ 1 0 2).2.2
  have hn := (lawProb_mem_Icc_of_mem_bondClosure hcl {π | ¬π 1 0 ∧ π 2 0}).1
  rw [h] at hn
  change 0 ≤ connProb μ 2 0 - connProb μ 2 1 + twoAnchorDelta μ 1 0 2 at hn
  have ht := (connProb_mem_Icc_of_mem_bondClosure hcl 1 0).1
  rw [twoAnchorX_def, hq]
  linarith only [ht, hq, hn, hd]

private theorem slice_y_comparison (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let μ := fanSliceLaw L u
    twoAnchorY μ 0 2 3 ≤ 4 * twoAnchorDelta μ 1 0 2 * twoAnchorX μ 1 0 2 := by
  obtain ⟨ht, -, -, hx, hd⟩ := slice_coordinates L hu
  have h := (twoAnchor_twoPiece_eq (sum_slicePiece L u) (sum_slicePiece L u)).2.1
  rw [← fanSliceLaw_def, ht, ← hx, ← hd] at h
  have hf := bondLaws_subset_finiteImageLaws _ (fanSliceLaw_mem_bondLaws L hu)
  have hy := twoAnchorY_nonneg (subset_closure hf) 0 2 3
  dsimp only
  linarith only [h, hy, sq_nonneg (twoAnchorDelta (fanSliceLaw L u) 1 0 2)]

private theorem slice_y_log (L : ℕ) {x y d : ℝ} (hd : 1 / 4 ^ (L + 5) ≤ d)
    (hr : (2 * (L : ℝ) + 15) / 8 * d ≤ x) (hx : x ≤ 1 / 2) (hy : y ≤ 4 * d * x) :
    y ≤ 200 * x ^ 2 / (1 + Real.log (1 / x)) := by
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdx : d ≤ x := (le_mul_of_one_le_left hd₀.le
    (by linarith only [Nat.cast_nonneg (α := ℝ) L])).trans hr
  have hx₀ := hd₀.trans_le hdx
  have hl := Real.log_nonneg ((one_le_div hx₀).2 (hx.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have h : d * (1 + Real.log (1 / x)) ≤ 8 * x := by
    have hlog := slice_log_le L (hd.trans hdx)
    linarith only [mul_le_mul_of_nonneg_left hlog hd₀.le, hd₀, hr]
  rw [le_div_iff₀ (by positivity)]
  calc y * (1 + Real.log (1 / x)) ≤ 4 * d * x * (1 + Real.log (1 / x)) := by gcongr
    _ = 4 * (d * (1 + Real.log (1 / x))) * x := by ring
    _ ≤ 4 * (8 * x) * x := by gcongr
    _ ≤ 200 * x ^ 2 := by linarith only [sq_nonneg x]

/-- **The calibrated slice.** The shared connection is `7 / 16`, both exterior root
connections are `1 / 4`, and the equal horizontal residuals `x` are positive. The vertical
excess is at most `200 x² / (1 + log (1 / x))`. -/
theorem fanSliceLaw_spec (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let μ := fanSliceLaw L u
    μ ∈ bondLaws (Fin 4) ∧ connProb μ 1 0 = 7 / 16 ∧
    connProb μ 2 0 = 1 / 4 ∧ connProb μ 3 0 = 1 / 4 ∧
    twoAnchorX μ 1 0 2 = twoAnchorX μ 1 0 3 ∧
    (3 / 65536 : ℝ) * ((L : ℝ) + 1) / 4 ^ L ≤ twoAnchorX μ 1 0 2 ∧
    twoAnchorX μ 1 0 2 ≤ 1 / 2 ∧
    twoAnchorY μ 0 2 3 ≤
      200 * twoAnchorX μ 1 0 2 ^ 2 / (1 + Real.log (1 / twoAnchorX μ 1 0 2)) := by
  have hμ := fanSliceLaw_mem_bondLaws L hu
  obtain ⟨ht, h₂, h₃, hx, -⟩ := slice_coordinates L hu
  obtain ⟨hd, hd', hr⟩ := slice_defect_bounds L hu
  have hpow : (16 : ℝ) ≤ 4 ^ (L + 2) := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  have hhalf := slice_x_half hμ h₂ (hd'.trans (one_div_le_one_div_of_le (by norm_num) hpow))
  exact ⟨hμ, ht, h₂, h₃, hx, slice_x_lower L hd hr, hhalf,
    slice_y_log L hd hr hhalf (slice_y_comparison L hu)⟩

/-- The horizontal residual is positive on each path segment. -/
theorem fanSliceLaw_x_pos (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < twoAnchorX (fanSliceLaw L u) 1 0 2 := by
  obtain ⟨-, -, -, -, -, hx, -, -⟩ := fanSliceLaw_spec L hu
  exact lt_of_lt_of_le (by positivity) hx

/-- The horizontal residual decays geometrically up to a linear factor, uniformly in `u`. -/
theorem fanSliceLaw_x_le (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    twoAnchorX (fanSliceLaw L u) 1 0 2 ≤ 16 * ((L : ℝ) + 4) / 4 ^ L := by
  obtain ⟨hd, hd', -⟩ := slice_defect_bounds L hu
  let μ := fanSliceLaw L u
  let d := twoAnchorDelta μ 1 0 2
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hcl := bondLaws_subset_bondClosure _ (fanSliceLaw_mem_bondLaws L hu)
  have he := rootCov_le_four_negMulLog (lawComap_mem_bondClosure ![0, 1, 2] hcl)
    (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [alone_zero_lawComap, Real.negMulLog] at he
  have hl := slice_log_le L hd
  rw [one_div, Real.log_inv] at hl
  calc twoAnchorX μ 1 0 2 ≤ (1 + 8 * ((L : ℝ) + 5)) * d := by
        rw [twoAnchorX_eq_cov_add]
        linarith only [he, mul_le_mul_of_nonneg_left hl hd₀.le]
    _ ≤ (1 + 8 * ((L : ℝ) + 5)) * (1 / 4 ^ (L + 2)) :=
      mul_le_mul_of_nonneg_left hd' (by positivity)
    _ = ((1 + 8 * ((L : ℝ) + 5)) / 16) / 4 ^ L := by ring
    _ ≤ 16 * ((L : ℝ) + 4) / 4 ^ L := by
      gcongr
      linarith only [Nat.cast_nonneg (α := ℝ) L]

/-- The horizontal coordinates at the starts of the path segments converge to zero. -/
theorem tendsto_fanSliceLaw_x :
    Tendsto (fun L => twoAnchorX (fanSliceLaw L 0) 1 0 2) atTop (𝓝 0) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine squeeze_zero (fun L => (fanSliceLaw_x_pos L h₀).le) (fun L => fanSliceLaw_x_le L h₀) ?_
  have h (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 4)
  simpa only [pow_one, pow_zero, ← mul_div_assoc, mul_one, ← add_div, mul_zero, add_zero]
    using ((h 1).add ((h 0).const_mul 4)).const_mul 16

/-- **Small pair-monitor ratios.** Finite four-terminal bond laws realize positive products
of residuals with arbitrarily small excess relative to that product. -/
theorem exists_bondLaws_pairMonitor_ratio_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ μ ∈ bondLaws (Fin 4),
      0 < twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 ∧
      twoAnchorY μ 0 2 3 < ε * (twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (16 / ε)
  have hu : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, -, hx, -⟩ := slice_coordinates L hu
  obtain ⟨hd, -, hr⟩ := slice_defect_bounds L hu
  have hx₀ := fanSliceLaw_x_pos L hu
  have hd₀ : 0 < twoAnchorDelta (fanSliceLaw L 0) 1 0 2 := lt_of_lt_of_le (by positivity) hd
  refine ⟨_, fanSliceLaw_mem_bondLaws L hu, ?_⟩
  rw [← hx, ← mul_assoc ε]
  refine ⟨mul_pos hx₀ hx₀, (slice_y_comparison L hu).trans_lt (mul_lt_mul_of_pos_right ?_ hx₀)⟩
  have h : 4 < ε * ((2 * (L : ℝ) + 15) / 8) := by
    linarith only [(div_lt_iff₀ hε).mp hL, hε]
  have ht := mul_lt_mul_of_pos_right h hd₀
  rw [mul_assoc ε] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_left hr hε.le)

end Percolation.BondPair
