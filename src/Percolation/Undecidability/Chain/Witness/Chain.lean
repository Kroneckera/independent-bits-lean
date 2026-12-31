/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Stages
public import Percolation.Undecidability.Chain.WeakRows.Defs

/-!
# Alternating chain of junctions and bonds

The independent stage edges are the independent path edges and an extra family of
deterministic junction bonds. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- Stage `s` of the explicit `(2 * k + 1)`-stage `SerialChain (Fin 6)`. -/
noncomputable def witnessStage {k : ℕ} (r q : ℝ) (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (s : Fin (2 * k + 1)) : SerialStage (Fin 6) :=
  if h : s.val % 2 = 0 then
    junctionStage (fun p => spokeOnlyBias r q cfg (p, ⟨s.val / 2, by omega⟩))
      (witness_spoke_isBias hp ⟨s.val / 2, by omega⟩)
  else
    spineStage r ⟨hr.1.le, hr.2.le⟩

/-- Prove a stage property by checking every junction and the common spine bond. -/
theorem witnessStage_rec {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    {P : SerialStage (Fin 6) → Prop} (s : Fin (2 * k + 1))
    (heven : ∀ w : Fin (k + 1),
      P (junctionStage (fun p => spokeOnlyBias r q cfg (p, w))
        (witness_spoke_isBias hp w)))
    (hodd : P (spineStage r ⟨hr.1.le, hr.2.le⟩)) :
    P (witnessStage r q cfg hr hp s) := by
  unfold witnessStage
  split_ifs with h
  · exact heven ⟨s.val / 2, by omega⟩
  · exact hodd

/-- The explicit `(2 * k + 1)`-stage `SerialChain (Fin 6)` representing `spokePathNetwork k`. -/
noncomputable def witnessChain {k : ℕ} (r q : ℝ) (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) :
    SerialChain (Fin 6) where
  len := 2 * k + 1
  len_pos := by omega
  stages := witnessStage r q cfg hr hp
  stage_kind s := witnessStage_rec (P := fun st => st.IsParallel ∨ st.IsExceptional) s
    (fun _ => Or.inl (junctionStage_isParallel _ _))
    (Or.inl (spineStage_isParallel _ _))
  no_freePair_of_intact s := witnessStage_rec (P := fun st =>
      ∀ ω i j, ¬ω ∈ st.breakEvent → ¬st.isFreePair i j ω) s
    (fun _ ω i j _ => junctionStage_not_isFreePair _ _ ω i j)
    (fun ω i j _ => spineStage_not_isFreePair _ _ ω i j)
  intactNoHits_pos s := witnessStage_rec (P := fun st =>
      0 < bernProb st.bias {ω | st.intactNoHits ω}) s
    (fun w => junctionStage_intactNoHits_pos _ _ (fun p => (hp p w).2))
    (by rw [spineStage_intactNoHits_prob]; exact sub_pos.mpr hr.2)
  breakNoHits_pos s := witnessStage_rec (P := fun st =>
      0 < st.breakProb → 0 < st.breakNoHitsProb) s
    (fun _ hpos => by rw [junctionStage_breakProb_eq_zero] at hpos; exact absurd hpos (lt_irrefl _))
    (fun _ => by rw [spineStage_breakNoHitsProb]; exact hr.1)

/-- At even positions the chain carries the junction spokes. -/
theorem witnessStage_even {k : ℕ} {r q : ℝ} {cfg : SpokeParams k} {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    {s : Fin (2 * k + 1)} (h : s.val % 2 = 0) :
    witnessStage r q cfg hr hp s =
      junctionStage (fun p => spokeOnlyBias r q cfg (p, ⟨s.val / 2, by omega⟩))
        (witness_spoke_isBias hp ⟨s.val / 2, by omega⟩) := by
  unfold witnessStage; simp [h]

/-- At odd positions the chain carries a spine bond. -/
theorem witnessStage_odd {k : ℕ} {r q : ℝ} {cfg : SpokeParams k} {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    {s : Fin (2 * k + 1)} (h : s.val % 2 ≠ 0) :
    witnessStage r q cfg hr hp s = spineStage r ⟨hr.1.le, hr.2.le⟩ := by
  unfold witnessStage; simp [h]

private theorem witnessStage_numEdges_even {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    {s : Fin (2 * k + 1)} (h : s.val % 2 = 0) :
    (witnessStage r q cfg hr hp s).numEdges = 7 := by
  rw [witnessStage_even h]; rfl

private theorem witnessStage_numEdges_odd {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    {s : Fin (2 * k + 1)} (h : s.val % 2 ≠ 0) :
    (witnessStage r q cfg hr hp s).numEdges = 1 := by
  rw [witnessStage_odd h]; rfl

/-- The alternating chain uses no hidden stage vertices. -/
theorem witnessStage_numHidden_eq_zero {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    (s : Fin (2 * k + 1)) :
    (witnessStage r q cfg hr hp s).numHidden = 0 :=
  witnessStage_rec (P := fun st => st.numHidden = 0) s (fun _ => rfl) rfl

/-- Separate the random path edges from the wired junction bonds. -/
noncomputable def witnessEdgeEquiv {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1} :
    (witnessChain r q cfg hr hp).Edge ≃
      (Fin k ⊕ (Fin 6 × Fin (k + 1))) ⊕ Fin (k + 1) where
  toFun se :=
    if h : se.1.val % 2 = 0 then
      if h6 : se.2.val < 6 then
        .inl (.inr (⟨se.2.val, h6⟩,
          ⟨se.1.val / 2, by have hlt : se.1.val < 2 * k + 1 := se.1.isLt; omega⟩))
      else
        .inr ⟨se.1.val / 2, by have hlt : se.1.val < 2 * k + 1 := se.1.isLt; omega⟩
    else
      .inl (.inl ⟨se.1.val / 2, by have hlt : se.1.val < 2 * k + 1 := se.1.isLt; omega⟩)
  invFun
    | .inl (.inl z) =>
        ⟨⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 1; omega⟩,
          ⟨0, by
            change 0 < (witnessStage r q cfg hr hp ⟨2 * z.val +
                1, by omega⟩).numEdges
            rw [witnessStage_numEdges_odd (by dsimp only; omega)]; decide⟩⟩
    | .inl (.inr (p, w)) =>
        ⟨⟨2 * w.val, by change 2 * w.val < 2 * k + 1; omega⟩,
          ⟨p.val, by
            change p.val <
              (witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩).numEdges
            rw [witnessStage_numEdges_even (by dsimp only; omega)]; omega⟩⟩
    | .inr w =>
        ⟨⟨2 * w.val, by change 2 * w.val < 2 * k + 1; omega⟩,
          ⟨6, by
            change 6 < (witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩).numEdges
            rw [witnessStage_numEdges_even (by dsimp only; omega)]; decide⟩⟩
  left_inv se := by
    rcases se with ⟨s, e⟩
    have hslt : s.val < 2 * k + 1 := s.isLt
    dsimp only
    split_ifs with h h6
    · have hs : (⟨2 * (s.val / 2), by change 2 * (s.val / 2) < 2 * k + 1; omega⟩ :
          Fin (witnessChain r q cfg hr hp).len) = s := Fin.ext (by dsimp only; omega)
      refine Sigma.ext hs ?_
      exact (Fin.heq_ext_iff
        (congrArg (fun x => ((witnessChain r q cfg hr hp).stages x).numEdges) hs)).mpr rfl
    · have hs : (⟨2 * (s.val / 2), by change 2 * (s.val / 2) < 2 * k + 1; omega⟩ :
          Fin (witnessChain r q cfg hr hp).len) = s := Fin.ext (by dsimp only; omega)
      have he7 : e.val < 7 := by
        have hlt := e.isLt
        change e.val < (witnessStage r q cfg hr hp ⟨s.val, hslt⟩).numEdges at hlt
        rwa [witnessStage_numEdges_even (by dsimp only; omega)] at hlt
      refine Sigma.ext hs ?_
      exact (Fin.heq_ext_iff
        (congrArg (fun x => ((witnessChain r q cfg hr hp).stages x).numEdges) hs)).mpr
        (by dsimp only; omega)
    · have hs : (⟨2 * (s.val / 2) + 1, by change 2 * (s.val / 2) + 1 < 2 * k + 1; omega⟩ :
          Fin (witnessChain r q cfg hr hp).len) = s := Fin.ext (by dsimp only; omega)
      have he1 : e.val < 1 := by
        have hlt := e.isLt
        change e.val < (witnessStage r q cfg hr hp ⟨s.val, hslt⟩).numEdges at hlt
        rwa [witnessStage_numEdges_odd (by dsimp only; omega)] at hlt
      refine Sigma.ext hs ?_
      exact (Fin.heq_ext_iff
        (congrArg (fun x => ((witnessChain r q cfg hr hp).stages x).numEdges) hs)).mpr
        (by dsimp only; omega)
  right_inv e := by
    rcases e with ((z | ⟨p, w⟩) | w)
    · have hodd : ¬ (2 * z.val + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp only; omega))
    · have heven : (2 * w.val) % 2 = 0 := by omega
      have hp6 : p.val < 6 := p.isLt
      simp only [heven, hp6, ↓reduceDIte]
      exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
    · have heven : (2 * w.val) % 2 = 0 := by omega
      have h6 : ¬ (6 < 6) := by decide
      simp only [heven, h6, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

/-- The splitting carries the bias to the path bias and unit weights for the extra bonds. -/
theorem witnessChain_toBias_symm {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    (e : (Fin k ⊕ (Fin 6 × Fin (k + 1))) ⊕ Fin (k + 1)) :
    (witnessChain r q cfg hr hp).toBias
        (witnessEdgeEquiv.symm e) =
      Sum.elim (spokePathBias r q cfg) (fun _ => (1 : ℝ)) e := by
  rcases e with ((z | ⟨p, w⟩) | w)
  · change (witnessStage r q cfg hr hp ⟨2 * z.val + 1, by omega⟩).bias _ = 1 - r
    have hst : witnessStage r q cfg hr hp ⟨2 * z.val + 1, by omega⟩ =
        spineStage r ⟨hr.1.le, hr.2.le⟩ := witnessStage_odd (by dsimp only; omega)
    have hgen : ∀ (st : SerialStage (Fin 6)) (h : st = spineStage r ⟨hr.1.le, hr.2.le⟩)
        (a : Fin st.numEdges), st.bias a = 1 - r := by
      rintro _ rfl _; rfl
    exact hgen _ hst _
  · change (witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩).bias _ =
      spokePathBias r q cfg (.inr (p, w))
    have hst : witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩ =
        junctionStage (fun p' => spokeOnlyBias r q cfg (p', w))
          (witness_spoke_isBias hp w) := by
      rw [witnessStage_even (by dsimp only; omega)]
      have hw : (⟨(2 * w.val) / 2, by omega⟩ : Fin (k + 1)) = w := Fin.ext (by dsimp only; omega)
      simp only [hw]
    have hgen : ∀ (st : SerialStage (Fin 6))
        (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg (p', w))
          (witness_spoke_isBias hp w))
        (a : Fin st.numEdges), a.val = p.val →
        st.bias a = spokeOnlyBias r q cfg (p, w) := by
      rintro _ rfl a ha
      change (if hlt : a.val < 6 then
        spokeOnlyBias r q cfg (⟨a.val, hlt⟩, w) else 1) = _
      have hlt : a.val < 6 := by omega
      simp only [hlt, ↓reduceDIte]
      have : (⟨a.val, hlt⟩ : Fin 6) = p := Fin.ext ha
      rw [this]
    exact hgen _ hst _ rfl
  · change (witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩).bias _ = 1
    have hst : witnessStage r q cfg hr hp ⟨2 * w.val, by omega⟩ =
        junctionStage (fun p' => spokeOnlyBias r q cfg (p', w))
          (witness_spoke_isBias hp w) := by
      rw [witnessStage_even (by dsimp only; omega)]
      have hw : (⟨(2 * w.val) / 2, by omega⟩ : Fin (k + 1)) = w := Fin.ext (by dsimp only; omega)
      simp only [hw]
    have hgen : ∀ (st : SerialStage (Fin 6))
        (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg (p', w))
          (witness_spoke_isBias hp w))
        (a : Fin st.numEdges), a.val = 6 → st.bias a = 1 := by
      rintro _ rfl a ha
      change (if hlt : a.val < 6 then _ else 1) = 1
      simp [ha]
    exact hgen _ hst _ rfl

end Percolation.BondChain.Spokes
