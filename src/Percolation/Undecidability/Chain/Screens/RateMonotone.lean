/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Permission
public import Percolation.Elimination.Transfer

/-!
# Increasing the set of permitted screens

See `GUIDE.md` §10. The opposite cluster controls conditional association in a stage with
only two incident probes. This and the parallel-stage product rule give antitonicity of the
remaining increment on the reverse triangle.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

private theorem exceptional_coupled_pos_corr (S : SerialStage (Fin 6))
    (vL vR vJ vS : Bool ⊕ Fin 6 ⊕ Fin S.numHidden) :
    bernProb S.bias
        ({ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS} ∩ {ω | S.net.conn ω vJ vR}) *
      bernProb S.bias
        ({ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS} ∩ {ω | S.net.conn ω vS vR}) ≤
      bernProb S.bias {ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS} *
        bernProb S.bias
          ({ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS} ∩ {ω | S.net.conn ω vJ vR} ∩
            {ω | S.net.conn ω vS vR}) := by
  classical
  set A₁ : Set (Fin S.numEdges → Bool) := {ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS}
  set W : Set (Fin S.numEdges → Bool) := {ω | S.net.conn ω vJ vR}
  set Csc : Set (Fin S.numEdges → Bool) := {ω | S.net.conn ω vS vR}
  set G := S.net
  set p := S.bias
  have hp : IsBias p := S.isBias
  set U : Finset (Bool ⊕ Fin 6 ⊕ Fin S.numHidden) := {vL}
  set B : Finset (Bool ⊕ Fin 6 ⊕ Fin S.numHidden) := {vR, vS}
  have hA₁_iff : ∀ ω, Disjoint U (G.cluster ω B) ↔ ω ∈ A₁ := fun ω =>
    G.disjoint_singleton_cluster_pair_iff
  have hAvoid : G.avoidProb p U B = bernProb p A₁ := by
    rw [Network.avoidProb_apply, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    by_cases h : ω ∈ A₁
    · rw [ite_eq_left ((hA₁_iff ω).2 h)]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right (mt (hA₁_iff ω).1 h)]
      exact (ite_eq_right h).symm
  have hcl_eq : ∀ ω, Disjoint U (G.cluster ω B) →
      G.cluster (G.avoid (G.cluster ω U) ω) {vR} = G.cluster ω {vR} := by
    intro ω hd
    have hdR : Disjoint {vR} (G.cluster ω U) :=
      (G.disjoint_cluster_comm.1 hd).mono_left (Finset.singleton_subset_iff.2 (by simp [B]))
    exact G.cluster_avoid_cluster {vR} U ω hdR
  let indMem (x : Bool ⊕ Fin 6 ⊕ Fin S.numHidden) (C : Finset _) : ℝ :=
    if x ∈ C then 1 else 0
  have hindMem_mono (x : Bool ⊕ Fin 6 ⊕ Fin S.numHidden) : Monotone (indMem x) := by
    intro C₁ C₂ hC
    dsimp only [indMem]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hC h1) h2
    · exact zero_le_one
    · exact le_rfl
  let fJ (K : Finset _) : ℝ := G.response p {vR} (indMem vJ) K
  let fS (K : Finset _) : ℝ := G.response p {vR} (indMem vS) K
  let fJS (K : Finset _) : ℝ :=
    bernExp p fun ω' =>
      indMem vJ (G.cluster (G.avoid K ω') {vR}) * indMem vS (G.cluster (G.avoid K ω') {vR})
  have hW_eq : G.rootedWeight p U B fJ = bernProb p (A₁ ∩ W) := by
    have hfresh := G.rootedWeight_mul_fresh p U B (fun _ => 1)
      (fun _ ω' => indMem vJ (G.cluster ω' {vR}))
    simp only [one_mul] at hfresh
    change G.rootedWeight p U B (fun K => bernExp p fun ω' =>
        indMem vJ (G.cluster (G.avoid K ω') {vR})) = _
    rw [hfresh, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    by_cases hd : Disjoint U (G.cluster ω B)
    · rw [ite_eq_left hd, hcl_eq ω hd]
      have h1 : ω ∈ A₁ := (hA₁_iff ω).1 hd
      have h2 : vJ ∈ G.cluster ω {vR} ↔ ω ∈ W := Network.mem_cluster_singleton_comm
      dsimp only [indMem]
      by_cases hW : ω ∈ W <;> simp [h1, hW, h2]
    · have h1 : ω ∉ A₁ := fun h => hd ((hA₁_iff ω).2 h)
      simp [hd, h1]
  have hC_eq : G.rootedWeight p U B fS = bernProb p (A₁ ∩ Csc) := by
    have hfresh := G.rootedWeight_mul_fresh p U B (fun _ => 1)
      (fun _ ω' => indMem vS (G.cluster ω' {vR}))
    simp only [one_mul] at hfresh
    change G.rootedWeight p U B (fun K => bernExp p fun ω' =>
        indMem vS (G.cluster (G.avoid K ω') {vR})) = _
    rw [hfresh, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    by_cases hd : Disjoint U (G.cluster ω B)
    · rw [ite_eq_left hd, hcl_eq ω hd]
      have h1 : ω ∈ A₁ := (hA₁_iff ω).1 hd
      have h2 : vS ∈ G.cluster ω {vR} ↔ ω ∈ Csc := Network.mem_cluster_singleton_comm
      dsimp only [indMem]
      by_cases hC : ω ∈ Csc <;> simp [h1, hC, h2]
    · have h1 : ω ∉ A₁ := fun h => hd ((hA₁_iff ω).2 h)
      simp [hd, h1]
  have hWC_eq : G.rootedWeight p U B fJS = bernProb p (A₁ ∩ W ∩ Csc) := by
    have hfresh := G.rootedWeight_mul_fresh p U B (fun _ => 1)
      (fun _ ω' => indMem vJ (G.cluster ω' {vR}) * indMem vS (G.cluster ω' {vR}))
    simp only [one_mul] at hfresh
    change G.rootedWeight p U B fJS = _
    rw [hfresh, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    by_cases hd : Disjoint U (G.cluster ω B)
    · rw [ite_eq_left hd, hcl_eq ω hd]
      have h1 : ω ∈ A₁ := (hA₁_iff ω).1 hd
      have h2 : vJ ∈ G.cluster ω {vR} ↔ ω ∈ W := Network.mem_cluster_singleton_comm
      have h3 : vS ∈ G.cluster ω {vR} ↔ ω ∈ Csc := Network.mem_cluster_singleton_comm
      dsimp only [indMem]
      by_cases hW : ω ∈ W <;> by_cases hC : ω ∈ Csc <;> simp [h1, hW, hC, h2, h3]
    · have h1 : ω ∉ A₁ := fun h => hd ((hA₁_iff ω).2 h)
      simp [hd, h1]
  have hpt_harris : ∀ K, fJ K * fS K ≤ fJS K := fun K =>
    bernExp_mul_bernExp_le_bernExp_mul hp
      (fun _ _ h => hindMem_mono vJ (G.cluster_mono (G.avoid_mono K h) {vR}))
      (fun _ _ h => hindMem_mono vS (G.cluster_mono (G.avoid_mono K h) {vR}))
  have hstep1 : G.rootedWeight p U B (fun K => fJ K * fS K) ≤ G.rootedWeight p U B fJS :=
    G.rootedWeight_mono hp U B hpt_harris
  have hfJ_anti : Antitone fJ := G.response_antitone hp {vR} (hindMem_mono vJ)
  have hfS_anti : Antitone fS := G.response_antitone hp {vR} (hindMem_mono vS)
  have hneg : G.rootedWeight p U B (fun K => -fJ K) * G.rootedWeight p U B (fun K => -fS K) ≤
      G.avoidProb p U B * G.rootedWeight p U B (fun K => (-fJ K) * (-fS K)) :=
    G.rootedWeight_mul_le hp U B (fun _ _ h => neg_le_neg (hfJ_anti h))
      (fun _ _ h => neg_le_neg (hfS_anti h))
  have hrw_neg (F : Finset _ → ℝ) :
      G.rootedWeight p U B (fun K => -F K) = -G.rootedWeight p U B F := by
    have h1 : (fun K => -F K) = fun K => (-1 : ℝ) * F K := by funext K; ring
    rw [h1, G.rootedWeight_const_mul]; ring
  rw [hrw_neg fJ, hrw_neg fS, neg_mul_neg] at hneg
  have hneg_mul : (fun K => (-fJ K) * (-fS K)) = fun K => fJ K * fS K := by funext K; ring
  rw [hneg_mul] at hneg
  rw [← hW_eq, ← hC_eq, ← hAvoid, ← hWC_eq]
  exact hneg.trans (mul_le_mul_of_nonneg_left hstep1 (G.avoidProb_nonneg hp U B))

private theorem screen_perm_rate_mono_active (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (j : Fin 4)
    (T : Finset (Fin 2)) {sc₀ : Fin 2} (hsc₀ : sc₀ ∉ T)
    (hother_no_edge : ∀ sc₁ : Fin 2, sc₁ ≠ sc₀ →
      ∀ e, Sum.inr (Sum.inl (screenProbe sc₁)) ∉ (C.stages s).net.members e) :
    bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
        ω ∈ (C.stages s).hitEvent side (weakProbe j)} / breakScreenPermProb C s side T ≤
      bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side (insert sc₀ T) ω ∧
          ω ∈ (C.stages s).hitEvent side (weakProbe j)} /
        breakScreenPermProb C s side (insert sc₀ T) := by
  set S := C.stages s
  set T₁ := insert sc₀ T
  let vL : Bool ⊕ Fin 6 ⊕ Fin S.numHidden := .inl (!side)
  let vR : Bool ⊕ Fin 6 ⊕ Fin S.numHidden := .inl side
  let vJ : Bool ⊕ Fin 6 ⊕ Fin S.numHidden := .inr (.inl (weakProbe j))
  let vS : Bool ⊕ Fin 6 ⊕ Fin S.numHidden := .inr (.inl (screenProbe sc₀))
  let A₁ : Set (Fin S.numEdges → Bool) :=
    {ω | ¬S.net.conn ω vL vR ∧ ¬S.net.conn ω vL vS}
  let W : Set (Fin S.numEdges → Bool) := {ω | S.net.conn ω vJ vR}
  let Csc : Set (Fin S.numEdges → Bool) := {ω | S.net.conn ω vS vR}
  have hA₁_eq : {ω | stagePerm (C.stages s) side T₁ ω} = A₁ := by
    ext ω
    simp only [Set.mem_ofPred_eq, stagePerm, A₁, vL, vR, vS, T₁]
    constructor
    · rintro ⟨hF, hsc⟩
      have h0 := hsc sc₀
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h0 ⊢
        exact ⟨fun hc => hF ((S.net.conn ω).symm' hc),
          fun hc => h0.1 ((S.net.conn ω).symm' hc)⟩
      · simp only [↓reduceIte, Bool.not_true] at h0 ⊢
        exact ⟨hF, fun hc => h0.1 ((S.net.conn ω).symm' hc)⟩
    · rintro ⟨hbrk, hmiss⟩
      have hF : ω ∈ S.breakEvent := by
        cases side
        · exact fun hc => hbrk ((S.net.conn ω).symm' hc)
        · exact hbrk
      refine ⟨hF, fun sc => ?_⟩
      by_cases hsc : sc = sc₀
      · subst hsc
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert_self,
            not_true_eq_false, false_implies, and_true]
          exact fun hc => hmiss ((S.net.conn ω).symm' hc)
        · simp only [↓reduceIte, Finset.mem_insert_self, not_true_eq_false,
            false_implies, and_true]
          exact fun hc => hmiss ((S.net.conn ω).symm' hc)
      · have hno := hother_no_edge sc hsc
        cases side
        · exact ⟨not_hit_of_no_edges S true hno ω,
            fun _ => not_hit_of_no_edges S false hno ω⟩
        · exact ⟨not_hit_of_no_edges S false hno ω,
            fun _ => not_hit_of_no_edges S true hno ω⟩
  have hW_eq : ∀ ω, ω ∈ S.hitEvent side (weakProbe j) ↔ ω ∈ W := fun ω => by
    cases side <;> rfl
  have hT_eq : {ω | stagePerm (C.stages s) side T ω} = A₁ ∩ Cscᶜ := by
    ext ω
    have hmem1 := Set.ext_iff.1 hA₁_eq ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff] at hmem1 ⊢
    rw [← hmem1]
    simp only [stagePerm, Csc, vS, vR, T₁, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hF, hsc⟩
      refine ⟨⟨hF, fun sc => ?_⟩, ?_⟩
      · have h1 := hsc sc
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact ⟨h1.1, fun h => h1.2 h.2⟩
        · simp only [↓reduceIte] at h1 ⊢
          exact ⟨h1.1, fun h => h1.2 h.2⟩
      · have h0 := hsc sc₀
        cases side
        · simp only [Bool.false_eq_true, ↓reduceIte] at h0
          exact h0.2 hsc₀
        · simp only [↓reduceIte] at h0
          exact h0.2 hsc₀
    · rintro ⟨⟨hF, hsc⟩, hnotC⟩
      refine ⟨hF, fun sc => ?_⟩
      have h1 := hsc sc
      cases side
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        refine ⟨h1.1, fun hnotT => ?_⟩
        by_cases hsc' : sc = sc₀
        · subst hsc'; exact hnotC
        · exact h1.2 ⟨hsc', hnotT⟩
      · simp only [↓reduceIte] at h1 ⊢
        refine ⟨h1.1, fun hnotT => ?_⟩
        by_cases hsc' : sc = sc₀
        · subst hsc'; exact hnotC
        · exact h1.2 ⟨hsc', hnotT⟩
  have hposT : 0 < bernProb S.bias (A₁ ∩ Cscᶜ) := by
    rw [← hT_eq]; exact stagePerm_pos hs side T
  have hposT₁ : 0 < bernProb S.bias A₁ := by
    rw [← hA₁_eq]; exact stagePerm_pos hs side T₁
  have hsplitA : bernProb S.bias A₁ =
      bernProb S.bias (A₁ ∩ Cscᶜ) + bernProb S.bias (A₁ ∩ Csc) := by
    have hd : Disjoint (A₁ ∩ Cscᶜ) (A₁ ∩ Csc) :=
      Set.disjoint_left.2 fun ω h1 h2 => h1.2 h2.2
    rw [← bernProb_union_disjoint S.bias hd]
    congr 1; ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hsplitAW : bernProb S.bias (A₁ ∩ W) =
      bernProb S.bias (A₁ ∩ Cscᶜ ∩ W) + bernProb S.bias (A₁ ∩ W ∩ Csc) := by
    have hd : Disjoint (A₁ ∩ Cscᶜ ∩ W) (A₁ ∩ W ∩ Csc) :=
      Set.disjoint_left.2 fun ω h1 h2 => h1.1.2 h2.2
    rw [← bernProb_union_disjoint S.bias hd]
    congr 1; ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hcorr : bernProb S.bias (A₁ ∩ W) * bernProb S.bias (A₁ ∩ Csc) ≤
      bernProb S.bias A₁ * bernProb S.bias (A₁ ∩ W ∩ Csc) :=
    exceptional_coupled_pos_corr S vL vR vJ vS
  have hnumT : {ω | stagePerm (C.stages s) side T ω ∧
      ω ∈ S.hitEvent side (weakProbe j)} = A₁ ∩ Cscᶜ ∩ W := by
    ext ω
    have h1 := Set.ext_iff.1 hT_eq ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff] at h1 ⊢
    rw [h1, hW_eq]
  have hnumT₁ : {ω | stagePerm (C.stages s) side T₁ ω ∧
      ω ∈ S.hitEvent side (weakProbe j)} = A₁ ∩ W := by
    ext ω
    have h1 := Set.ext_iff.1 hA₁_eq ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff] at h1 ⊢
    rw [h1, hW_eq]
  change bernProb S.bias {ω | stagePerm (C.stages s) side T ω ∧
      ω ∈ S.hitEvent side (weakProbe j)} /
      bernProb S.bias {ω | stagePerm (C.stages s) side T ω} ≤
    bernProb S.bias {ω | stagePerm (C.stages s) side T₁ ω ∧
      ω ∈ S.hitEvent side (weakProbe j)} /
      bernProb S.bias {ω | stagePerm (C.stages s) side T₁ ω}
  rw [hnumT, hT_eq, hnumT₁, hA₁_eq, div_le_div_iff₀ hposT hposT₁]
  have hstep : bernProb S.bias (A₁ ∩ Cscᶜ ∩ W) * bernProb S.bias A₁ =
      bernProb S.bias (A₁ ∩ W) * bernProb S.bias A₁ -
        bernProb S.bias A₁ * bernProb S.bias (A₁ ∩ W ∩ Csc) := by
    rw [hsplitAW]; ring
  have hstep2 : bernProb S.bias (A₁ ∩ W) * bernProb S.bias (A₁ ∩ Cscᶜ) =
      bernProb S.bias (A₁ ∩ W) * bernProb S.bias A₁ -
        bernProb S.bias (A₁ ∩ W) * bernProb S.bias (A₁ ∩ Csc) := by
    rw [hsplitA]; ring
  linarith only [hcorr, hstep, hstep2]

private theorem screen_perm_rate_mono_step (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (j : Fin 4)
    (T : Finset (Fin 2)) {sc₀ : Fin 2} (hsc₀ : sc₀ ∉ T) :
    bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
        ω ∈ (C.stages s).hitEvent side (weakProbe j)} / breakScreenPermProb C s side T ≤
      bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side (insert sc₀ T) ω ∧
          ω ∈ (C.stages s).hitEvent side (weakProbe j)} /
        breakScreenPermProb C s side (insert sc₀ T) := by
  set S := C.stages s
  set T₁ := insert sc₀ T
  rcases C.stage_kind s with hPar | ⟨i₀, j₀, _, hExc⟩
  · rw [isParallel_screenPerm_hit_eq C hPar hs side T j side,
      isParallel_screenPerm_hit_eq C hPar hs side T₁ j side]
  · by_cases hj_act : weakProbe j = i₀ ∨ weakProbe j = j₀
    · by_cases hsc_act : screenProbe sc₀ = i₀ ∨ screenProbe sc₀ = j₀
      · have hother_no_edge : ∀ sc₁ : Fin 2, sc₁ ≠ sc₀ →
            ∀ e, Sum.inr (Sum.inl (screenProbe sc₁)) ∉ S.net.members e := by
          intro sc₁ hne
          refine hExc (screenProbe sc₁) ?_ ?_
          · intro h1
            rcases hj_act with hj | hj <;> rcases hsc_act with hsc | hsc
            · exact weakProbe_ne_screenProbe j sc₀ (hj.trans hsc.symm)
            · exact weakProbe_ne_screenProbe j sc₁ (hj.trans h1.symm)
            · exact hne (screenProbe_injective (h1.trans hsc.symm))
            · exact weakProbe_ne_screenProbe j sc₀ (hj.trans hsc.symm)
          · intro h2
            rcases hj_act with hj | hj <;> rcases hsc_act with hsc | hsc
            · exact weakProbe_ne_screenProbe j sc₀ (hj.trans hsc.symm)
            · exact hne (screenProbe_injective (h2.trans hsc.symm))
            · exact weakProbe_ne_screenProbe j sc₁ (hj.trans h2.symm)
            · exact weakProbe_ne_screenProbe j sc₀ (hj.trans hsc.symm)
        exact screen_perm_rate_mono_active C hs side j T hsc₀ hother_no_edge
      · push Not at hsc_act
        have hno := hExc (screenProbe sc₀) hsc_act.1 hsc_act.2
        have heq_pred : ∀ ω, stagePerm (C.stages s) side T ω ↔
            stagePerm (C.stages s) side T₁ ω := by
          intro ω
          simp only [stagePerm, T₁, Finset.mem_insert, not_or]
          refine and_congr_right fun _ => forall_congr' fun sc => ?_
          by_cases hsc : sc = sc₀
          · subst hsc
            have hL0 : ω ∉ (C.stages s).hitEvent false (screenProbe sc) :=
              not_hit_of_no_edges S false hno ω
            have hR0 : ω ∉ (C.stages s).hitEvent true (screenProbe sc) :=
              not_hit_of_no_edges S true hno ω
            cases side
            · exact ⟨fun _ => ⟨hR0, fun _ => hL0⟩, fun _ => ⟨hR0, fun _ => hL0⟩⟩
            · exact ⟨fun _ => ⟨hL0, fun _ => hR0⟩, fun _ => ⟨hL0, fun _ => hR0⟩⟩
          · cases side <;> simp [hsc]
        have heq_den : breakScreenPermProb C s side T = breakScreenPermProb C s side T₁ := by
          unfold breakScreenPermProb; congr 1; ext ω; exact heq_pred ω
        have heq_num : {ω | stagePerm (C.stages s) side T ω ∧
            ω ∈ S.hitEvent side (weakProbe j)} =
            {ω | stagePerm (C.stages s) side T₁ ω ∧
              ω ∈ S.hitEvent side (weakProbe j)} := by
          ext ω; simp [heq_pred ω]
        rw [heq_den, heq_num]
    · push Not at hj_act
      have hno := hExc (weakProbe j) hj_act.1 hj_act.2
      have hfalse : ∀ ω, ω ∉ S.hitEvent side (weakProbe j) := fun ω => by
        cases side
        · exact not_hit_of_no_edges S false hno ω
        · exact not_hit_of_no_edges S true hno ω
      have h0 : ∀ T' : Finset (Fin 2),
          {ω | stagePerm (C.stages s) side T' ω ∧
            ω ∈ S.hitEvent side (weakProbe j)} = ∅ :=
        fun T' => Set.eq_empty_iff_forall_notMem.2 fun ω hω => hfalse ω hω.2
      rw [h0 T, h0 T₁, bernProb_empty, zero_div, zero_div]

private theorem screen_perm_rate_mono (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (j : Fin 4)
    {T T' : Finset (Fin 2)} (hTT' : T ⊆ T') :
    bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
        ω ∈ (C.stages s).hitEvent side (weakProbe j)} / breakScreenPermProb C s side T ≤
      bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T' ω ∧
          ω ∈ (C.stages s).hitEvent side (weakProbe j)} / breakScreenPermProb C s side T' := by
  classical
  have haux : ∀ D : Finset (Fin 2), Disjoint T D →
      bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
          ω ∈ (C.stages s).hitEvent side (weakProbe j)} / breakScreenPermProb C s side T ≤
        bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side (T ∪ D) ω ∧
            ω ∈ (C.stages s).hitEvent side (weakProbe j)} /
          breakScreenPermProb C s side (T ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | insert a D ha ih =>
      intro hdisj
      have haT : a ∉ T := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self a D)
      have haU : a ∉ T ∪ D := by simp [haT, ha]
      have hunion : T ∪ insert a D = insert a (T ∪ D) := by ext x; simp
      rw [hunion]
      exact (ih (hdisj.mono_right (Finset.subset_insert a D))).trans
        (screen_perm_rate_mono_step C hs side j (T ∪ D) haU)
  simpa only [Finset.union_sdiff_of_subset hTT'] using haux (T' \ T) Finset.disjoint_sdiff

private theorem permRate_mono (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (j : Fin 4)
    {T T' : Finset (Fin 2)} (hTT' : T ⊆ T') :
    permRate C h s side T j side ≤ permRate C h s side T' j side := by
  rw [permRate, permRate, ← div_div, ← div_div]
  exact div_le_div_of_nonneg_right (screen_perm_rate_mono C hs side j hTT') hh.le

variable (C : SerialChain (Fin 6))

/-- On the reverse triangle more permissions reduce the remaining increment towards zero. -/
theorem screenIncD_bounds {h : ℝ} (hh : 0 < h) {s t : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb)
    (j : Fin 4) (T T' : Finset (Fin 2)) (hTT' : T ⊆ T') :
    cumYScreenR C h j s T ≤ cumYScreenR C h j s T' ∧
    cumXScreenL C h j t T ≤ cumXScreenL C h j t T' ∧
    (t < s →
      0 ≤ screenIncD C h j T' s t ∧
      screenIncD C h j T' s t ≤ screenIncD C h j T s t ∧
      screenIncD C h j T s t ≤ cumX C h j s - cumX C h j t + deficitE C h j s) := by
  have hY : cumYScreenR C h j s T ≤ cumYScreenR C h j s T' :=
    add_le_add le_rfl (permRate_mono C hh hs true j hTT')
  have hX : cumXScreenL C h j t T ≤ cumXScreenL C h j t T' :=
    add_le_add le_rfl (permRate_mono C hh ht false j hTT')
  refine ⟨hY, hX, fun hts => ?_⟩
  have hD_anti : screenIncD C h j T' s t ≤ screenIncD C h j T s t :=
    sub_le_sub (sub_le_sub_left hY _) hX
  have hD_le : screenIncD C h j T s t ≤ cumX C h j s - cumX C h j t + deficitE C h j s := by
    have hY0 : cumYScreenR C h j s ∅ ≤ cumYScreenR C h j s T :=
      add_le_add le_rfl (permRate_mono C hh hs true j (empty_subset T))
    have hX0 : cumXScreenL C h j t ∅ ≤ cumXScreenL C h j t T :=
      add_le_add le_rfl (permRate_mono C hh ht false j (empty_subset T))
    rw [cumYScreenR_empty] at hY0
    rw [cumXScreenL_empty] at hX0
    rw [deficitE_eq_lambda_sub, screenIncD]
    linarith only [hY0, hX0]
  have hD_nn : 0 ≤ screenIncD C h j T' s t := by
    have hRs := permRate_le C hh hs true T' j true
    have hLt := permRate_le C hh ht false T' j false
    have hdisj : Disjoint (Finset.univ.filter (· ≤ t)) (Finset.univ.filter (s ≤ ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      exact not_le_of_gt hts (hz2.trans hz1)
    have hsum_le : (∑ z ∈ Finset.univ.filter (· ≤ t), stageRateM C h z j) +
        (∑ z ∈ Finset.univ.filter (s ≤ ·), stageRateM C h z j) ≤ chainLambda C h j := by
      rw [← Finset.sum_union hdisj, chainLambda]
      exact Finset.sum_le_univ_sum_of_nonneg fun z =>
        div_nonneg (bernProb_nonneg (C.stages z).isBias _) hh.le
    have hle_t : (∑ z ∈ Finset.univ.filter (· ≤ t), stageRateM C h z j) =
        (∑ z ∈ Finset.univ.filter (· < t), stageRateM C h z j) + stageRateM C h t j := by
      have hset : Finset.univ.filter (· ≤ t) = insert t (Finset.univ.filter (· < t)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      rw [hset, Finset.sum_insert (by simp), add_comm]
    have hge_s : (∑ z ∈ Finset.univ.filter (s ≤ ·), stageRateM C h z j) =
        (∑ z ∈ Finset.univ.filter (s < ·), stageRateM C h z j) + stageRateM C h s j := by
      have hset : Finset.univ.filter (s ≤ ·) = insert s (Finset.univ.filter (s < ·)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
      rw [hset, Finset.sum_insert (by simp), add_comm]
    rw [screenIncD, cumYScreenR, cumXScreenL]
    linarith only [hRs, hLt, hsum_le, hle_t, hge_s]
  exact ⟨hD_nn, hD_anti, hD_le⟩

end Percolation.BondChain.Screens
