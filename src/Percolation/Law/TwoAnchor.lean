/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Separation

/-!
# The two-anchor inequality and its slack

The exact identity separates the contributions of association and repulsion. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

variable {T : Type*} [Finite T]

/-- The event that `{i, j}` is joined while separated from both anchors `b` and `c`. -/
def diagBlockEvent (b c i j : T) : Set (Setoid T) :=
  {π | π i j ∧ ¬π i b ∧ ¬π i c}

/-- The event that `v` connects to `b` while `b` is separated from `c`. -/
def anchorOnlyEvent (b c v : T) : Set (Setoid T) :=
  {π | π v b ∧ ¬π b c}

/-- The event that `v` connects to at least one of the anchors `b, c`. -/
def hitAnchorEvent (b c v : T) : Set (Setoid T) :=
  {π | π v b ∨ π v c}

omit [Finite T] in
private theorem isUpperSet_hitAnchorEvent (b c v : T) : IsUpperSet (hitAnchorEvent b c v) :=
  fun _ _ h hπ => hπ.imp (fun h1 => h h1) (fun h2 => h h2)
/-- The anchor-shifted excess `x_r = P_{rb} - P_{bc} P_{rc}`. -/
noncomputable def twoAnchorX (μ : Setoid T → ℝ) (b c r : T) : ℝ :=
  connProb μ r b - connProb μ b c * connProb μ r c

/-- The exterior excess `y = P_{ij} - P_{ic} P_{jc}`. -/
noncomputable def twoAnchorY (μ : Setoid T → ℝ) (c i j : T) : ℝ :=
  connProb μ i j - connProb μ i c * connProb μ j c

/-- The separated-anchor hit probability `δ_r = P(r ∼ b, b ≁ c)`. -/
noncomputable def twoAnchorDelta (μ : Setoid T → ℝ) (b c r : T) : ℝ :=
  lawProb μ (anchorOnlyEvent b c r)

/-- The two-anchor residual `U_r = x_r - (1 + P_{bc}) δ_r`. -/
noncomputable def twoAnchorU (μ : Setoid T → ℝ) (b c r : T) : ℝ :=
  twoAnchorX μ b c r - (1 + connProb μ b c) * twoAnchorDelta μ b c r

/-- The exact diagonal block probability `F_{ij} = P(i ∼ j, i ≁ b, i ≁ c)`. -/
noncomputable def twoAnchorDiagBlock (μ : Setoid T → ℝ) (b c i j : T) : ℝ :=
  lawProb μ (diagBlockEvent b c i j)

/-- Unfolding of `twoAnchorX`. -/
theorem twoAnchorX_def (μ : Setoid T → ℝ) (b c r : T) :
    twoAnchorX μ b c r = connProb μ r b - connProb μ b c * connProb μ r c :=
  rfl

/-- Unfolding of `twoAnchorY`. -/
theorem twoAnchorY_def (μ : Setoid T → ℝ) (c i j : T) :
    twoAnchorY μ c i j = connProb μ i j - connProb μ i c * connProb μ j c :=
  rfl

/-- Unfolding of `twoAnchorDelta`. -/
theorem twoAnchorDelta_def (μ : Setoid T → ℝ) (b c r : T) :
    twoAnchorDelta μ b c r = lawProb μ {π | π r b ∧ ¬π b c} :=
  rfl

/-- Unfolding of `twoAnchorU`. -/
theorem twoAnchorU_def (μ : Setoid T → ℝ) (b c r : T) :
    twoAnchorU μ b c r = twoAnchorX μ b c r - (1 + connProb μ b c) * twoAnchorDelta μ b c r :=
  rfl

/-- Unfolding of `twoAnchorDiagBlock`. -/
theorem twoAnchorDiagBlock_def (μ : Setoid T → ℝ) (b c i j : T) :
    twoAnchorDiagBlock μ b c i j = lawProb μ {π | π i j ∧ ¬π i b ∧ ¬π i c} :=
  rfl

/-- Symmetry of `twoAnchorY` in `i, j`. -/
theorem twoAnchorY_comm (μ : Setoid T → ℝ) (c i j : T) :
    twoAnchorY μ c i j = twoAnchorY μ c j i := by
  simp only [twoAnchorY_def, connProb_comm μ i j, mul_comm]

/-- `twoAnchorX` is continuous in the law. -/
theorem continuous_twoAnchorX (b c r : T) :
    Continuous fun μ : Setoid T → ℝ => twoAnchorX μ b c r :=
  (continuous_connProb r b).sub ((continuous_connProb b c).mul (continuous_connProb r c))

/-- `twoAnchorY` is continuous in the law. -/
theorem continuous_twoAnchorY (c i j : T) :
    Continuous fun μ : Setoid T → ℝ => twoAnchorY μ c i j :=
  (continuous_connProb i j).sub ((continuous_connProb i c).mul (continuous_connProb j c))

/-- Harris's inequality gives `P_{ij} ≥ P_{ic} P_{jc}`, i.e. `twoAnchorY ≥ 0`. -/
theorem twoAnchorY_nonneg {μ : Setoid T → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (c i j : T) : 0 ≤ twoAnchorY μ c i j := by
  have h := lawProb_mul_le_lawProb_inter hμ (Setoid.isUpperSet_setOf_rel i c)
    (Setoid.isUpperSet_setOf_rel j c)
  have hsub : {π : Setoid T | π i c} ∩ {π | π j c} ⊆ {π | π i j} := fun π ⟨h1, h2⟩ =>
    π.trans' h1 (π.symm' h2)
  have hle := lawProb_mono (PosetLaws.Laws.nonneg_of_mem_closure hμ) hsub
  simp only [twoAnchorY_def, connProb_def]
  linarith

/-- Harris's inequality gives `P_{rb} ≥ P_{bc} P_{rc}`, i.e. `twoAnchorX ≥ 0`. -/
theorem twoAnchorX_nonneg {μ : Setoid T → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (b c r : T) : 0 ≤ twoAnchorX μ b c r := by
  have h := twoAnchorY_nonneg hμ c r b
  rw [twoAnchorY_def, connProb_comm μ b c, mul_comm] at h
  rw [twoAnchorX_def, connProb_comm μ b c]
  exact h

/-- `twoAnchorDelta` is nonnegative on `closure (finiteImageLaws (Setoid T))`. -/
theorem twoAnchorDelta_nonneg {μ : Setoid T → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (b c r : T) : 0 ≤ twoAnchorDelta μ b c r :=
  lawProb_nonneg_of_mem_closure hμ _

/-- `twoAnchorDiagBlock` is nonnegative on `closure (finiteImageLaws (Setoid T))`. -/
theorem twoAnchorDiagBlock_nonneg {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (b c i j : T) :
    0 ≤ twoAnchorDiagBlock μ b c i j :=
  lawProb_nonneg_of_mem_closure hμ _

/-- Basic identities relating `hitAnchorEvent`, `anchorOnlyEvent`, and `connProb`. -/
theorem lawProb_hitAnchor_identities (μ : Setoid T → ℝ) (b c v : T) :
    lawProb μ (hitAnchorEvent b c v) = connProb μ v c + lawProb μ (anchorOnlyEvent b c v) ∧
    lawProb μ (hitAnchorEvent b c v ∩ {π | π b c}) =
      connProb μ v b - lawProb μ (anchorOnlyEvent b c v) ∧
    lawProb μ {π | ¬π b c ∧ π v c} =
      connProb μ v c - connProb μ v b + lawProb μ (anchorOnlyEvent b c v) := by
  have h1 : hitAnchorEvent b c v = {π | π v c} ∪ anchorOnlyEvent b c v := by
    ext π
    simp only [hitAnchorEvent, anchorOnlyEvent, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h => by
      by_cases hvc : π v c
      · exact .inl hvc
      · rcases h with hvb | hvc'
        · exact .inr ⟨hvb, fun hbc => hvc (π.trans' hvb hbc)⟩
        · exact absurd hvc' hvc,
      fun h => h.elim .inr fun h' => .inl h'.1⟩
  have hd1 : Disjoint ({π : Setoid T | π v c}) (anchorOnlyEvent b c v) :=
    Set.disjoint_left.2 fun π hvc ⟨hvb, hbc⟩ => hbc (π.trans' (π.symm' hvb) hvc)
  have h2 : {π : Setoid T | π v b} =
      (hitAnchorEvent b c v ∩ {π | π b c}) ∪ anchorOnlyEvent b c v := by
    ext π
    simp only [hitAnchorEvent, anchorOnlyEvent, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff]
    exact ⟨fun hvb => by
      by_cases hbc : π b c
      · exact .inl ⟨.inl hvb, hbc⟩
      · exact .inr ⟨hvb, hbc⟩,
      fun h => h.elim (fun ⟨hv, hbc⟩ => hv.elim id fun hvc => π.trans' hvc (π.symm' hbc))
        fun h' => h'.1⟩
  have hd2 : Disjoint (hitAnchorEvent b c v ∩ {π | π b c}) (anchorOnlyEvent b c v) :=
    Set.disjoint_left.2 fun π ⟨_, hbc⟩ ⟨_, hnbc⟩ => hnbc hbc
  have h3 : {π : Setoid T | π v c} =
      (hitAnchorEvent b c v ∩ {π | π b c}) ∪ {π | ¬π b c ∧ π v c} := by
    ext π
    simp only [hitAnchorEvent, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hvc => by
      by_cases hbc : π b c
      · exact .inl ⟨.inr hvc, hbc⟩
      · exact .inr ⟨hbc, hvc⟩,
      fun h => h.elim (fun ⟨hv, hbc⟩ => hv.elim (fun hvb => π.trans' hvb hbc) id) fun h' => h'.2⟩
  have hd3 : Disjoint (hitAnchorEvent b c v ∩ {π | π b c}) {π | ¬π b c ∧ π v c} :=
    Set.disjoint_left.2 fun π ⟨_, hbc⟩ ⟨hnbc, _⟩ => hnbc hbc
  have e1 := congrArg (lawProb μ) h1
  rw [lawProb_union μ hd1] at e1
  have e2 := congrArg (lawProb μ) h2
  rw [lawProb_union μ hd2] at e2
  have e3 := congrArg (lawProb μ) h3
  rw [lawProb_union μ hd3] at e3
  refine ⟨e1, by rw [connProb_def]; linarith, by rw [connProb_def, connProb_def]; linarith⟩

/-- Exact decomposition of `hitAnchorEvent b c i ∩ hitAnchorEvent b c j` into the joined part
(excluding `diagBlockEvent`) and the two opposite-anchor parts. -/
private theorem lawProb_hitAnchor_inter (μ : Setoid T → ℝ) (b c i j : T) :
    lawProb μ (hitAnchorEvent b c i ∩ hitAnchorEvent b c j) =
      (connProb μ i j - lawProb μ (diagBlockEvent b c i j)) +
        lawProb μ {π | ¬π b c ∧ π b i ∧ π c j} +
        lawProb μ {π | ¬π b c ∧ π b j ∧ π c i} := by
  set J := hitAnchorEvent b c i ∩ hitAnchorEvent b c j ∩ {π | π i j}
  set O₁ := {π : Setoid T | ¬π b c ∧ π b i ∧ π c j}
  set O₂ := {π : Setoid T | ¬π b c ∧ π b j ∧ π c i}
  have hPij : {π : Setoid T | π i j} = J ∪ diagBlockEvent b c i j := by
    ext π
    simp only [J, hitAnchorEvent, diagBlockEvent, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff]
    constructor
    · intro hij
      by_cases hb : π i b
      · exact .inl ⟨⟨.inl hb, .inl (π.trans' (π.symm' hij) hb)⟩, hij⟩
      · by_cases hc : π i c
        · exact .inl ⟨⟨.inr hc, .inr (π.trans' (π.symm' hij) hc)⟩, hij⟩
        · exact .inr ⟨hij, hb, hc⟩
    · rintro (⟨_, hij⟩ | ⟨hij, _, _⟩) <;> exact hij
  have hdPij : Disjoint J (diagBlockEvent b c i j) :=
    Set.disjoint_left.2 fun π ⟨⟨hi, _⟩, _⟩ ⟨_, hnb, hnc⟩ => hi.elim hnb hnc
  have hU : hitAnchorEvent b c i ∩ hitAnchorEvent b c j = (J ∪ O₁) ∪ O₂ := by
    ext π
    simp only [J, O₁, O₂, hitAnchorEvent, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨hi, hj⟩
      by_cases hij : π i j
      · exact .inl (.inl ⟨⟨hi, hj⟩, hij⟩)
      · rcases hi with hib | hic <;> rcases hj with hjb | hjc
        · exact absurd (π.trans' hib (π.symm' hjb)) hij
        · exact .inl (.inr ⟨fun hbc => hij (π.trans' (π.trans' hib hbc) (π.symm' hjc)),
            π.symm' hib, π.symm' hjc⟩)
        · exact .inr ⟨fun hbc => hij (π.trans' (π.trans' hic (π.symm' hbc)) (π.symm' hjb)),
            π.symm' hjb, π.symm' hic⟩
        · exact absurd (π.trans' hic (π.symm' hjc)) hij
    · rintro ((⟨⟨hi, hj⟩, _⟩ | ⟨_, hbi, hcj⟩) | ⟨_, hbj, hci⟩)
      · exact ⟨hi, hj⟩
      · exact ⟨.inl (π.symm' hbi), .inr (π.symm' hcj)⟩
      · exact ⟨.inr (π.symm' hci), .inl (π.symm' hbj)⟩
  have hdJO1 : Disjoint J O₁ :=
    Set.disjoint_left.2 fun π ⟨_, hij⟩ ⟨hnbc, hbi, hcj⟩ =>
      hnbc (π.trans' (π.trans' hbi hij) (π.symm' hcj))
  have hdJO2 : Disjoint (J ∪ O₁) O₂ :=
    Set.disjoint_left.2 fun π h ⟨hnbc, hbj, hci⟩ => by
      rcases h with ⟨_, hij⟩ | ⟨_, hbi, hcj⟩
      · exact hnbc (π.trans' (π.trans' hbj (π.symm' hij)) (π.symm' hci))
      · exact hnbc (π.trans' hbi (π.symm' hci))
  have ePij := congrArg (lawProb μ) hPij
  rw [lawProb_union μ hdPij] at ePij
  have eU := congrArg (lawProb μ) hU
  rw [lawProb_union μ hdJO2, lawProb_union μ hdJO1] at eU
  rw [connProb_def]
  linarith

/-- **Residual nonnegativity (`U_r ≥ 0`)**: `(1 + t) δ_r ≤ x_r` on
`closure (finiteImageLaws (Setoid T))`. -/
theorem twoAnchorU_nonneg {μ : Setoid T → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (b c r : T) : 0 ≤ twoAnchorU μ b c r := by
  have h := lawProb_mul_le_lawProb_inter hμ (isUpperSet_hitAnchorEvent b c r)
    (Setoid.isUpperSet_setOf_rel b c)
  obtain ⟨h₁, h₂, -⟩ := lawProb_hitAnchor_identities μ b c r
  rw [h₁, h₂, ← connProb_def] at h
  change 0 ≤ connProb μ r b - connProb μ b c * connProb μ r c -
    (1 + connProb μ b c) * lawProb μ (anchorOnlyEvent b c r)
  linarith only [h]

/-- **Two-anchor slack identity and inequalities** on
`closure (hyperLaws T)`. Stated without division so `d = 0` is included directly. -/
theorem twoAnchor_slack {μ : Setoid T → ℝ} (hμ : μ ∈ closure (hyperLaws T)) (b c i j : T) :
    let t := connProb μ b c
    let d := 1 - t
    let y := connProb μ i j - connProb μ i c * connProb μ j c
    let x_i := connProb μ i b - t * connProb μ i c
    let x_j := connProb μ j b - t * connProb μ j c
    let δ_i := lawProb μ (anchorOnlyEvent b c i)
    let δ_j := lawProb μ (anchorOnlyEvent b c j)
    let U_i := x_i - (1 + t) * δ_i
    let U_j := x_j - (1 + t) * δ_j
    let F_ij := lawProb μ (diagBlockEvent b c i j)
    let S_ij :=
      d * (lawProb μ (hitAnchorEvent b c i ∩ hitAnchorEvent b c j) -
          lawProb μ (hitAnchorEvent b c i) * lawProb μ (hitAnchorEvent b c j)) +
        (δ_i * lawProb μ {π | ¬π b c ∧ π j c} - d * lawProb μ {π | ¬π b c ∧ π b i ∧ π c j}) +
        (δ_j * lawProb μ {π | ¬π b c ∧ π i c} - d * lawProb μ {π | ¬π b c ∧ π b j ∧ π c i})
    0 ≤ U_i ∧ 0 ≤ U_j ∧ 0 ≤ S_ij ∧
      d * (lawProb μ (hitAnchorEvent b c i ∩ hitAnchorEvent b c j) -
        lawProb μ (hitAnchorEvent b c i) * lawProb μ (hitAnchorEvent b c j)) ≥ 0 ∧
      δ_i * lawProb μ {π | ¬π b c ∧ π j c} - d * lawProb μ {π | ¬π b c ∧ π b i ∧ π c j} ≥ 0 ∧
      δ_j * lawProb μ {π | ¬π b c ∧ π i c} - d * lawProb μ {π | ¬π b c ∧ π b j ∧ π c i} ≥ 0 ∧
      d * y = d * F_ij + S_ij + δ_i * x_j + δ_j * x_i - (1 + t) * δ_i * δ_j ∧
      (1 + t) * (d * F_ij + S_ij) = (1 - t ^ 2) * y - x_i * x_j + U_i * U_j := by
  have hfi : μ ∈ closure (finiteImageLaws (Setoid T)) :=
    closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have hsum : ∑ π, μ π = 1 := PosetLaws.Laws.sum_eq_one_of_mem_closure hfi
  have hnn : ∀ π, 0 ≤ μ π := PosetLaws.Laws.nonneg_of_mem_closure hfi
  have hd_eq : lawProb μ {π | ¬π b c} = 1 - connProb μ b c := by
    have hu : ({π : Setoid T | π b c}) ∪ {π | ¬π b c} = Set.univ := by
      ext π; simp [em]
    have hdisj : Disjoint ({π : Setoid T | π b c}) {π | ¬π b c} :=
      Set.disjoint_left.2 fun _ h1 h2 => h2 h1
    have h := congrArg (lawProb μ) hu
    rw [lawProb_union μ hdisj, lawProb_univ, hsum] at h
    rw [connProb_def]
    linarith
  have hd_nn : 0 ≤ 1 - connProb μ b c := hd_eq ▸ lawProb_nonneg hnn _
  have hU : ∀ v : T, 0 ≤ (connProb μ v b - connProb μ b c * connProb μ v c) -
      (1 + connProb μ b c) * lawProb μ (anchorOnlyEvent b c v) := fun v => by
    obtain ⟨h1, h2, -⟩ := lawProb_hitAnchor_identities μ b c v
    have hcov := lawProb_mul_le_lawProb_inter hfi (isUpperSet_hitAnchorEvent b c v)
      (Setoid.isUpperSet_setOf_rel b c)
    rw [h1, h2] at hcov
    simp only [connProb_def] at hcov ⊢
    linarith
  have hcovA : 0 ≤ lawProb μ (hitAnchorEvent b c i ∩ hitAnchorEvent b c j) -
      lawProb μ (hitAnchorEvent b c i) * lawProb μ (hitAnchorEvent b c j) :=
    sub_nonneg.2 (lawProb_mul_le_lawProb_inter hfi (isUpperSet_hitAnchorEvent b c i)
      (isUpperSet_hitAnchorEvent b c j))
  have hrep : ∀ u v : T, 0 ≤ lawProb μ (anchorOnlyEvent b c u) * lawProb μ {π | ¬π b c ∧ π v c} -
      (1 - connProb μ b c) * lawProb μ {π | ¬π b c ∧ π b u ∧ π c v} := fun u v => by
    have h := lawProb_not_rel_mul_le hμ b u c v
    have e1 : {π : Setoid T | ¬π b c ∧ π b u} = anchorOnlyEvent b c u := by
      ext π; simp [anchorOnlyEvent, Setoid.comm', and_comm]
    have e2 : {π : Setoid T | ¬π b c ∧ π c v} = {π : Setoid T | ¬π b c ∧ π v c} := by
      ext π; simp [Setoid.comm']
    rw [hd_eq, e1, e2] at h
    linarith
  have hrep1 := hrep i j
  have hrep2 := hrep j i
  have hcovd : 0 ≤ (1 - connProb μ b c) *
      (lawProb μ (hitAnchorEvent b c i ∩ hitAnchorEvent b c j) -
        lawProb μ (hitAnchorEvent b c i) * lawProb μ (hitAnchorEvent b c j)) :=
    mul_nonneg hd_nn hcovA
  obtain ⟨hi1, -, hi3⟩ := lawProb_hitAnchor_identities μ b c i
  obtain ⟨hj1, -, hj3⟩ := lawProb_hitAnchor_identities μ b c j
  have hinter := lawProb_hitAnchor_inter μ b c i j
  refine ⟨hU i, hU j, by linarith, hcovd, hrep1, hrep2, ?_, ?_⟩
  · rw [hinter, hi1, hj1, hi3, hj3]
    ring
  · rw [hinter, hi1, hj1, hi3, hj3]
    ring
/-- **Two-anchor exact-block defect inequality**: on `closure (hyperLaws T)` (in particular on
`bondClosure T`),
`(1 - t) y ≥ δ_i x_j + δ_j x_i - (1 + t) δ_i δ_j + (1 - t) F_{ij}`. -/
theorem twoAnchor_defect_ineq {μ : Setoid T → ℝ} (hμ : μ ∈ closure (hyperLaws T)) (b c i j : T) :
    twoAnchorDelta μ b c i * twoAnchorX μ b c j + twoAnchorDelta μ b c j * twoAnchorX μ b c i -
      (1 + connProb μ b c) * twoAnchorDelta μ b c i * twoAnchorDelta μ b c j +
      (1 - connProb μ b c) * twoAnchorDiagBlock μ b c i j ≤
      (1 - connProb μ b c) * twoAnchorY μ c i j := by
  obtain ⟨-, -, hs, -, -, -, heq, -⟩ := twoAnchor_slack hμ b c i j
  unfold twoAnchorY twoAnchorX twoAnchorDelta twoAnchorDiagBlock
  linarith only [hs, heq]

/-- The right-hand side of `twoAnchor_defect_ineq` dominates `max (δ_i x_j) (δ_j x_i)`. -/
theorem max_le_twoAnchor_rhs {μ : Setoid T → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Setoid T)))
    (b c i j : T) :
    max (twoAnchorDelta μ b c i * twoAnchorX μ b c j)
        (twoAnchorDelta μ b c j * twoAnchorX μ b c i) ≤
      twoAnchorDelta μ b c i * twoAnchorX μ b c j + twoAnchorDelta μ b c j * twoAnchorX μ b c i -
        (1 + connProb μ b c) * twoAnchorDelta μ b c i * twoAnchorDelta μ b c j := by
  have hUi := twoAnchorU_nonneg hμ b c i
  have hUj := twoAnchorU_nonneg hμ b c j
  have hdi := twoAnchorDelta_nonneg hμ b c i
  have hdj := twoAnchorDelta_nonneg hμ b c j
  rw [twoAnchorU_def] at hUi hUj
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg hdj hUi]
  · nlinarith [mul_nonneg hdi hUj]

/-- **Two-anchor exact-block comparison**: on `closure (hyperLaws T)`,
`(1 - t^2) F_{ij} ≤ (1 - t^2) y - x_i x_j + U_i U_j`. -/
theorem twoAnchor_exactBlock_ineq {μ : Setoid T → ℝ} (hμ : μ ∈ closure (hyperLaws T))
    (b c i j : T) :
    (1 - connProb μ b c ^ 2) * twoAnchorDiagBlock μ b c i j ≤
      (1 - connProb μ b c ^ 2) * twoAnchorY μ c i j -
        twoAnchorX μ b c i * twoAnchorX μ b c j +
        twoAnchorU μ b c i * twoAnchorU μ b c j := by
  have hcl := closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have ht0 : 0 ≤ connProb μ b c := (lawProb_mem_Icc_of_mem_closure hcl _).1
  have hdef := twoAnchor_defect_ineq hμ b c i j
  have hmul := mul_le_mul_of_nonneg_left hdef (by linarith : 0 ≤ 1 + connProb μ b c)
  rw [twoAnchorU_def, twoAnchorU_def]
  nlinarith [hmul]

end Percolation
