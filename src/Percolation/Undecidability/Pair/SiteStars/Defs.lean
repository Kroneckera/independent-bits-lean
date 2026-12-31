/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.PairTests

/-!
# Two tagged stars with shared endpoints

We specify the terminals, arm rates, monitor tolerances, pair tests and the reading that probes
a partition of the old terminals. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

/-- One arm of a two-star probe: side (`false` = left root `c`, `true` = right root `d`),
old endpoint `endpt`, and nominal half-rates `rateX` (root side) and `rateY` (endpoint side). -/
structure StarArm (T : Type*) where
  /-- `false` for left root `c`, `true` for right root `d`. -/
  side : Bool
  /-- Old terminal endpoint in `V`. -/
  endpt : T
  /-- Root-half nominal opening rate `x`. -/
  rateX : ℝ
  /-- Endpoint-half nominal opening rate `y`. -/
  rateY : ℝ

/-- Disjoint new terminal slots added by a two-star probe with `h` arms, `lL` left subsets,
and `lR` right subsets (total cardinality `4 + 9 * h + 2 * (lL + lR)`). -/
inductive StarSlot (h lL lR : ℕ) : Type
  | rootC
  | rootD
  | switchU
  | switchW
  | mid (j : Fin h)
  | markM (j : Fin h)
  | sockM (j : Fin h)
  | witM (j : Fin h)
  | monM (j : Fin h)
  | markH (j : Fin h)
  | sockH (j : Fin h)
  | witH (j : Fin h)
  | monH (j : Fin h)
  | tagL (a : Fin lL)
  | monL (a : Fin lL)
  | tagR (b : Fin lR)
  | monR (b : Fin lR)
deriving DecidableEq

/-- Full terminal layout for a two-star probe on an old terminal set `V ⊆ T`. -/
structure StarData (h lL lR : ℕ) (T : Type*) where
  /-- Old terminal set `V`. -/
  V : Finset T
  /-- The `h` arms. -/
  arm : Fin h → StarArm T
  /-- Every arm endpoint lies in `V`. -/
  arm_endpt_mem : ∀ j, (arm j).endpt ∈ V
  /-- Listed subsets of left arms. -/
  setL : Fin lL → Finset (Fin h)
  /-- Listed subsets of right arms. -/
  setR : Fin lR → Finset (Fin h)
  /-- Every arm in a left subset has `side = false`. -/
  setL_side : ∀ a, ∀ j ∈ setL a, (arm j).side = false
  /-- Every arm in a right subset has `side = true`. -/
  setR_side : ∀ b, ∀ j ∈ setR b, (arm j).side = true
  /-- Index of the full left-arm subset. -/
  fullL : Fin lL
  /-- Index of the full right-arm subset. -/
  fullR : Fin lR
  /-- `setL fullL` is the set of all left arms. -/
  setL_fullL : setL fullL = univ.filter fun j => (arm j).side = false
  /-- `setR fullR` is the set of all right arms. -/
  setR_fullR : setR fullR = univ.filter fun j => (arm j).side = true
  /-- Placement of the fresh star slots into `T`. -/
  loc : StarSlot h lL lR → T
  /-- Distinct slots occupy distinct terminals. -/
  loc_injective : loc.Injective
  /-- Every fresh slot is disjoint from `V`. -/
  loc_notMem_V : ∀ s, loc s ∉ V

namespace StarData

variable {h lL lR : ℕ} {T : Type*} (sd : StarData h lL lR T)

/-- Left star root `c`. -/
def c : T := sd.loc .rootC
/-- Right star root `d`. -/
def d : T := sd.loc .rootD
/-- Common switch mark `U`. -/
def U : T := sd.loc .switchU
/-- Common switch monitor `w`. -/
def w : T := sd.loc .switchW
/-- Midpoint `u_j` of arm `j`. -/
def u (j : Fin h) : T := sd.loc (.mid j)
/-- Root-half mark `M_j`. -/
def BM (j : Fin h) : T := sd.loc (.markM j)
/-- Root-half socket. -/
def AM (j : Fin h) : T := sd.loc (.sockM j)
/-- Root-half witness. -/
def CM (j : Fin h) : T := sd.loc (.witM j)
/-- Root-half monitor. -/
def zM (j : Fin h) : T := sd.loc (.monM j)
/-- Endpoint-half mark `H_j`. -/
def BH (j : Fin h) : T := sd.loc (.markH j)
/-- Endpoint-half socket. -/
def AH (j : Fin h) : T := sd.loc (.sockH j)
/-- Endpoint-half witness. -/
def CH (j : Fin h) : T := sd.loc (.witH j)
/-- Endpoint-half monitor. -/
def zH (j : Fin h) : T := sd.loc (.monH j)
/-- Left tag `T_{c, I}`. -/
def tagL (a : Fin lL) : T := sd.loc (.tagL a)
/-- Monitor for left tag `a`. -/
def monL (a : Fin lL) : T := sd.loc (.monL a)
/-- Right tag `T_{d, J}`. -/
def tagR (b : Fin lR) : T := sd.loc (.tagR b)
/-- Monitor for right tag `b`. -/
def monR (b : Fin lR) : T := sd.loc (.monR b)

/-- Root (`c` or `d`) of arm `j`. -/
def armRoot (j : Fin h) : T := if (sd.arm j).side then sd.d else sd.c

/-- Mark of half-port `i : Fin (2 * h)` (`i < h` is `M_i`, `h ≤ i` is `H_{i - h}`). -/
def halfB (i : Fin (2 * h)) : T :=
  if hi : i.val < h then sd.BM ⟨i.val, hi⟩ else sd.BH ⟨i.val - h, by omega⟩

/-- Socket of half-port `i : Fin (2 * h)`. -/
def halfA (i : Fin (2 * h)) : T :=
  if hi : i.val < h then sd.AM ⟨i.val, hi⟩ else sd.AH ⟨i.val - h, by omega⟩

/-- Witness of half-port `i : Fin (2 * h)`. -/
def halfC (i : Fin (2 * h)) : T :=
  if hi : i.val < h then sd.CM ⟨i.val, hi⟩ else sd.CH ⟨i.val - h, by omega⟩

/-- Monitor of half-port `i : Fin (2 * h)`. -/
def halfZ (i : Fin (2 * h)) : T :=
  if hi : i.val < h then sd.zM ⟨i.val, hi⟩ else sd.zH ⟨i.val - h, by omega⟩

/-- Nominal opening rate `s_i` of half-port `i : Fin (2 * h)`. -/
def halfRate (i : Fin (2 * h)) : ℝ :=
  if hi : i.val < h then (sd.arm ⟨i.val, hi⟩).rateX else (sd.arm ⟨i.val - h, by omega⟩).rateY

/-- Index of root-half port `M_j` in `Fin (2 * h)`. -/
def idxM (_sd : StarData h lL lR T) (j : Fin h) : Fin (2 * h) := ⟨j.val, by omega⟩

/-- Index of endpoint-half port `H_j` in `Fin (2 * h)`. -/
def idxH (_sd : StarData h lL lR T) (j : Fin h) : Fin (2 * h) := ⟨h + j.val, by omega⟩

/-- The mark at a root half is the designated root-side mark. -/
@[simp] theorem halfB_idxM (j : Fin h) : sd.halfB (sd.idxM j) = sd.BM j := by
  simp [halfB, idxM, j.isLt]

/-- The socket at a root half is the designated root-side socket. -/
@[simp] theorem halfA_idxM (j : Fin h) : sd.halfA (sd.idxM j) = sd.AM j := by
  simp [halfA, idxM, j.isLt]

/-- The witness at a root half is the designated root-side witness. -/
@[simp] theorem halfC_idxM (j : Fin h) : sd.halfC (sd.idxM j) = sd.CM j := by
  simp [halfC, idxM, j.isLt]

/-- The monitor at a root half is the designated root-side monitor. -/
@[simp] theorem halfZ_idxM (j : Fin h) : sd.halfZ (sd.idxM j) = sd.zM j := by
  simp [halfZ, idxM, j.isLt]

/-- The rate at a root half is the designated root-side rate. -/
@[simp] theorem halfRate_idxM (j : Fin h) : sd.halfRate (sd.idxM j) = (sd.arm j).rateX := by
  simp [halfRate, idxM, j.isLt]

/-- The mark at a endpoint half is the designated endpoint-side mark. -/
@[simp] theorem halfB_idxH (j : Fin h) : sd.halfB (sd.idxH j) = sd.BH j := by
  have hnot : ¬(h + j.val < h) := by omega
  simp [halfB, idxH, hnot]

/-- The socket at a endpoint half is the designated endpoint-side socket. -/
@[simp] theorem halfA_idxH (j : Fin h) : sd.halfA (sd.idxH j) = sd.AH j := by
  have hnot : ¬(h + j.val < h) := by omega
  simp [halfA, idxH, hnot]

/-- The witness at a endpoint half is the designated endpoint-side witness. -/
@[simp] theorem halfC_idxH (j : Fin h) : sd.halfC (sd.idxH j) = sd.CH j := by
  have hnot : ¬(h + j.val < h) := by omega
  simp [halfC, idxH, hnot]

/-- The monitor at a endpoint half is the designated endpoint-side monitor. -/
@[simp] theorem halfZ_idxH (j : Fin h) : sd.halfZ (sd.idxH j) = sd.zH j := by
  have hnot : ¬(h + j.val < h) := by omega
  simp [halfZ, idxH, hnot]

/-- The rate at a endpoint half is the designated endpoint-side rate. -/
@[simp] theorem halfRate_idxH (j : Fin h) : sd.halfRate (sd.idxH j) = (sd.arm j).rateY := by
  have hnot : ¬(h + j.val < h) := by omega
  simp [halfRate, idxH, hnot]

/-- Exterior terminals `V ∪ {c, d}`. -/
def extSet [DecidableEq T] : Finset T := sd.V ∪ {sd.c, sd.d}

/-- Trigger-exploration exterior set `L = V ∪ {c, d} ∪ {u_j}`. -/
def probeL [DecidableEq T] : Finset T := sd.extSet ∪ univ.image sd.u

/-- All non-monitor terminals of the two-star probe. -/
def nonMonSet [DecidableEq T] : Finset T :=
  sd.probeL ∪ {sd.U} ∪
    univ.image sd.BM ∪ univ.image sd.AM ∪ univ.image sd.CM ∪
    univ.image sd.BH ∪ univ.image sd.AH ∪ univ.image sd.CH ∪
    univ.image sd.tagL ∪ univ.image sd.tagR

/-- A slot other than a root or midpoint lies outside the observed exterior. -/
theorem loc_notMem_probeL [DecidableEq T] {s : StarSlot h lL lR}
    (hc : s ≠ .rootC) (hd : s ≠ .rootD) (hu : ∀ j, s ≠ .mid j) :
    sd.loc s ∉ sd.probeL := by
  simp only [probeL, extSet, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and,
    not_or, not_exists]
  refine ⟨⟨sd.loc_notMem_V s, fun h => hc (sd.loc_injective h),
    fun h => hd (sd.loc_injective h)⟩, fun j h => hu j (sd.loc_injective h.symm)⟩

/-- Embed the `2 * h` half-ports and common switch into `PortMonitorData (2 * h) T`. -/
def toPortMonitorData [DecidableEq T] : PortMonitorData (2 * h) T where
  B := sd.halfB
  A := sd.halfA
  C := sd.halfC
  L := sd.probeL
  z := sd.halfZ
  U := sd.U
  w := sd.w
  injective_B := fun i j hEq => by
    unfold halfB at hEq
    split_ifs at hEq with hi hj hj
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      have h3 := congrArg Fin.val h2; exact Fin.ext (by dsimp at h3; omega)
  injective_A := fun i j hEq => by
    unfold halfA at hEq
    split_ifs at hEq with hi hj hj
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      have h3 := congrArg Fin.val h2; exact Fin.ext (by dsimp at h3; omega)
  injective_C := fun i j hEq => by
    unfold halfC at hEq
    split_ifs at hEq with hi hj hj
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      have h3 := congrArg Fin.val h2; exact Fin.ext (by dsimp at h3; omega)
  injective_z := fun i j hEq => by
    unfold halfZ at hEq
    split_ifs at hEq with hi hj hj
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · exact absurd (sd.loc_injective hEq) (by simp)
    · have h1 := sd.loc_injective hEq; injection h1 with h2
      have h3 := congrArg Fin.val h2; exact Fin.ext (by dsimp at h3; omega)
  disjoint_BA := fun i j hEq => by
    unfold halfB halfA at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  disjoint_BC := fun i j hEq => by
    unfold halfB halfC at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  disjoint_AC := fun i j hEq => by
    unfold halfA halfC at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  notMem_L_B := fun i => by
    unfold halfB; split_ifs <;> exact sd.loc_notMem_probeL (by simp) (by simp) (fun _ => by simp)
  disjoint_zB := fun i j hEq => by
    unfold halfZ halfB at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  disjoint_zA := fun i j hEq => by
    unfold halfZ halfA at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  disjoint_zC := fun i j hEq => by
    unfold halfZ halfC at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  notMem_L_z := fun i => by
    unfold halfZ; split_ifs <;> exact sd.loc_notMem_probeL (by simp) (by simp) (fun _ => by simp)
  ne_zU := fun i hEq => by
    unfold halfZ U at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_zw := fun i hEq => by
    unfold halfZ w at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_UB := fun i hEq => by
    unfold halfB U at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_UA := fun i hEq => by
    unfold halfA U at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_UC := fun i hEq => by
    unfold halfC U at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  notMem_L_U := sd.loc_notMem_probeL (by simp) (by simp) (fun _ => by simp)
  ne_wB := fun i hEq => by
    unfold halfB w at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_wA := fun i hEq => by
    unfold halfA w at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  ne_wC := fun i hEq => by
    unfold halfC w at hEq; split_ifs at hEq <;> exact absurd (sd.loc_injective hEq) (by simp)
  notMem_L_w := sd.loc_notMem_probeL (by simp) (by simp) (fun _ => by simp)
  ne_Uw := fun hEq => absurd (sd.loc_injective hEq) (by simp)

/-- Parameter constraints of the tagged-star construction. -/
structure StarParams (sd : StarData h lL lR T) (N : ℕ) (r ε : ℝ) : Prop where
  h_pos : 0 < h
  N_ge : 100 + sd.V.card + 9 * h + 2 * (lL + lR) + 4 ≤ N
  r_pos : 0 < r
  r_le : r ≤ ((1000000 : ℝ) * (N : ℝ) ^ 4)⁻¹
  rates_mem : ∀ j : Fin h,
    (sd.arm j).rateX ∈ Set.Icc (r ^ 2) ((N : ℝ) * r) ∧
    (sd.arm j).rateY ∈ Set.Icc (r ^ 2) ((N : ℝ) * r)
  eps_pos : 0 < ε
  eps_le : ε ≤ r ^ 10

/-- Monitor residual predicate at tolerance `tol` for monitor `z` of `(B, A)` with rate `σ`
across a set `S` of non-monitor terminals. -/
def MonitorResAt [Finite T] (μ : Setoid T → ℝ) (B A z : T) (σ tol : ℝ) (S : Finset T) : Prop :=
  |connProb μ z B - σ| ≤ tol ∧
  |connProb μ z A - σ| ≤ tol ∧
  ∀ v ∈ S, v ≠ A → v ≠ B → |connProb μ z v - σ * connProb μ A v| ≤ tol

/-- Parameterized pair-probability tests of the tagged-star construction with explicit tolerances
`(tolMon, tolCal, tolArm)` (nominally `(ε ^ 120, ε ^ 40, ε ^ 6)`). -/
structure StarPairTestsAt [Finite T] [DecidableEq T] (hh : 0 < h)
    (sd : StarData h lL lR T) (μ : Setoid T → ℝ) (ε tolMon tolCal tolArm : ℝ) : Prop where
  /-- Half-port monitors `z_i` for `(B_i, A_i)`. -/
  mon_half : ∀ i : Fin (2 * h),
    MonitorResAt μ (sd.halfB i) (sd.halfA i) (sd.halfZ i) (ε ^ 60) tolMon sd.nonMonSet
  /-- Common switch monitor `w` for `(U, A_1)`. -/
  mon_switch : MonitorResAt μ sd.U (sd.AM ⟨0, hh⟩) sd.w (ε ^ 60) tolMon sd.nonMonSet
  /-- Left tag monitors. -/
  mon_tagL : ∀ a : Fin lL, MonitorResAt μ (sd.tagL a) sd.c (sd.monL a) (ε ^ 60) tolMon sd.nonMonSet
  /-- Right tag monitors. -/
  mon_tagR : ∀ b : Fin lR, MonitorResAt μ (sd.tagR b) sd.d (sd.monR b) (ε ^ 60) tolMon sd.nonMonSet
  /-- Half-port triple and switch calibrations. -/
  cal_triple : ∀ i : Fin (2 * h),
    |connProb μ (sd.halfB i) (sd.halfA i) - sd.halfRate i| ≤ tolCal ∧
    |connProb μ (sd.halfB i) (sd.halfC i) - sd.halfRate i| ≤ tolCal ∧
    |connProb μ (sd.halfA i) (sd.halfC i) - sd.halfRate i| ≤ tolCal ∧
    |connProb μ sd.U (sd.halfA i) - ε ^ 10| ≤ tolCal ∧
    |connProb μ sd.U (sd.halfB i) - ε ^ 10 * sd.halfRate i| ≤ tolCal
  /-- Pairwise alternating-sum tests `(4)`. -/
  cal_alt : ∀ i j : Fin (2 * h), i < j →
    |connProb μ (sd.halfA i) (sd.halfA j) - connProb μ (sd.halfA i) (sd.halfB j) -
      connProb μ (sd.halfB i) (sd.halfA j) + connProb μ (sd.halfB i) (sd.halfB j) -
      ε ^ 10 * (1 - sd.halfRate i) * (1 - sd.halfRate j)| ≤ tolCal
  /-- Arm mark-to-endpoint / midpoint calibrations and `(1)` in both directions. -/
  arm_tests : ∀ j : Fin h,
    |connProb μ (sd.BM j) (sd.armRoot j) - (sd.arm j).rateX| ≤ tolArm ∧
    |connProb μ (sd.BM j) (sd.u j) - (sd.arm j).rateX| ≤ tolArm ∧
    |connProb μ (sd.BH j) (sd.arm j).endpt - (sd.arm j).rateY| ≤ tolArm ∧
    |connProb μ (sd.BH j) (sd.u j) - (sd.arm j).rateY| ≤ tolArm ∧
    (∀ v ∈ sd.extSet,
      |(1 - (sd.arm j).rateX) * (connProb μ (sd.u j) v - connProb μ (sd.BH j) v) -
        (sd.arm j).rateX * (1 - (sd.arm j).rateY) *
          (connProb μ (sd.armRoot j) v - connProb μ (sd.BM j) v)| ≤ tolArm ∧
      |(1 - (sd.arm j).rateY) * (connProb μ (sd.u j) v - connProb μ (sd.BM j) v) -
        (sd.arm j).rateY * (1 - (sd.arm j).rateX) *
          (connProb μ (sd.arm j).endpt v - connProb μ (sd.BH j) v)| ≤ tolArm)
  /-- Left tag calibrations. -/
  tagL_tests : ∀ a : Fin lL,
    |connProb μ (sd.tagL a) sd.c - (1 - ∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX))| ≤ tolArm ∧
    ∀ j ∈ sd.setL a, |connProb μ (sd.tagL a) (sd.BM j) - (sd.arm j).rateX| ≤ tolArm
  /-- Right tag calibrations. -/
  tagR_tests : ∀ b : Fin lR,
    |connProb μ (sd.tagR b) sd.d - (1 - ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX))| ≤ tolArm ∧
    ∀ j ∈ sd.setR b, |connProb μ (sd.tagR b) (sd.BM j) - (sd.arm j).rateX| ≤ tolArm
  /-- Full-tag root isolation tests. -/
  full_tag_L : ∀ v ∈ sd.extSet, v ≠ sd.c →
    |connProb μ sd.c v - connProb μ (sd.tagL sd.fullL) v| ≤ tolArm
  full_tag_R : ∀ v ∈ sd.extSet, v ≠ sd.d →
    |connProb μ sd.d v - connProb μ (sd.tagR sd.fullR) v| ≤ tolArm

/-- Standard pair-probability tests of the tagged-star construction at `(ε^120, ε^40, ε^6)`. -/
abbrev StarPairTests [Finite T] [DecidableEq T] (hh : 0 < h)
    (sd : StarData h lL lR T) (μ : Setoid T → ℝ) (ε : ℝ) : Prop :=
  StarPairTestsAt hh sd μ ε (ε ^ 120) (ε ^ 40) (ε ^ 6)

/-- Reading formula `R(I, J)` (`(2)` of the tagged-star construction). -/
noncomputable def starReading [Finite T] (sd : StarData h lL lR T) (μ : Setoid T → ℝ)
    (a : Fin lL) (b : Fin lR) : ℝ :=
  1 - (connProb μ sd.c sd.d - connProb μ (sd.tagL a) sd.d -
        connProb μ sd.c (sd.tagR b) + connProb μ (sd.tagL a) (sd.tagR b)) /
      ((∏ j ∈ sd.setL a, (1 - (sd.arm j).rateX)) *
        ∏ j ∈ sd.setR b, (1 - (sd.arm j).rateX))

/-- The event that an independent arm selection `sel : Fin h → Bool` produces NO connection in
background partition `π : Setoid sd.V` between a selected non-disabled left arm and a selected
non-disabled right arm. -/
def starNoConnEvent (sd : StarData h lL lR T) (π : Setoid sd.V)
    (a : Fin lL) (b : Fin lR) (sel : Fin h → Bool) : Prop :=
  ∀ j₁ j₂ : Fin h, (sd.arm j₁).side = false → (sd.arm j₂).side = true →
    j₁ ∉ sd.setL a → j₂ ∉ sd.setR b → sel j₁ = true → sel j₂ = true →
    ¬π ⟨(sd.arm j₁).endpt, sd.arm_endpt_mem j₁⟩ ⟨(sd.arm j₂).endpt, sd.arm_endpt_mem j₂⟩

/-- Exact probability of no left-to-right connection in background `π` under independent arm
selection with probabilities `x_j y_j` after disabling `setL a ∪ setR b`. -/
noncomputable def starNoConnProb (sd : StarData h lL lR T) (π : Setoid sd.V)
    (a : Fin lL) (b : Fin lR) : ℝ :=
  bernProb (fun j : Fin h => (sd.arm j).rateX * (sd.arm j).rateY)
    {sel | sd.starNoConnEvent π a b sel}

end StarData

end Percolation.SiteStars
