/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.ZeroFace.Restrict
public import Percolation.Network.Serial.Append

/-!
# Removing a part attached at one end

Translate reduced networks into stage coordinates. An end region with at most one probe
colour detaches as a wired parallel stage.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.ZeroFace

open SerialChain

/-- Equivalence separating `{left, right}`, probes `I`, and internal hidden vertices of
an `ReducedNet`. -/
noncomputable def ReducedNet.stageEquiv {I : Type*} (N : ReducedNet I) :
    Fin N.numV ⊕ I ≃
      Bool ⊕ I ⊕ Fin (Fintype.card {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}) :=
  let eH := Fintype.equivFin {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}
  { toFun := fun x => match x with
      | .inl v =>
        if hL : v = N.left then .inl false
        else if hR : v = N.right then .inl true
        else .inr (.inr (eH ⟨v, hL, hR⟩))
      | .inr i => .inr (.inl i)
    invFun := fun y => match y with
      | .inl false => .inl N.left
      | .inl true => .inl N.right
      | .inr (.inl i) => .inr i
      | .inr (.inr u) => .inl (eH.symm u).val
    left_inv := by
      rintro (v | i)
      · by_cases hL : v = N.left
        · simp [hL]
        · by_cases hR : v = N.right
          · simp [hR, N.ne_ends.symm]
          · simp [hL, hR]
      · rfl
    right_inv := by
      rintro ((false | true) | i | u)
      · simp
      · simp [N.ne_ends.symm]
      · rfl
      · simp [(eH.symm u).property.1, (eH.symm u).property.2] }

/-- Convert an `ReducedNet` into a `SerialStage I` by placing `left ↦ false`, `right ↦ true`, and
internal vertices into `Fin numHidden`. -/
noncomputable def ReducedNet.toStage {I : Type*} [DecidableEq I] (N : ReducedNet I) :
    SerialStage I where
  numHidden := Fintype.card {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}
  numEdges := N.numE
  net := N.net.map N.stageEquiv
  bias := N.bias
  isBond := Network.isBond_map N.isBond N.stageEquiv
  isBias := N.fullSupp.isBias

private theorem ReducedNet.stageEquiv_comp_termMap {I : Type*} (N : ReducedNet I) :
    N.stageEquiv ∘ N.termMap = Sum.map id Sum.inl := by
  funext s
  rcases s with (false | true) | i
  · simp [ReducedNet.stageEquiv, ReducedNet.termMap]
  · simp [ReducedNet.stageEquiv, ReducedNet.termMap, N.ne_ends.symm]
  · rfl

/-- Probe incidence in stage coordinates. -/
theorem ReducedNet.toStage_mem_probe_iff {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (e : Fin N.numE) (i : I) :
    Sum.inr (Sum.inl i) ∈ N.toStage.net.members e ↔ Sum.inr i ∈ N.net.members e := by
  change Sum.inr (Sum.inl i) ∈ (N.net.members e).image N.stageEquiv ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v | j, ha, h⟩
    · by_cases hL : v = N.left
      · simp [ReducedNet.stageEquiv, hL] at h
      · by_cases hR : v = N.right
        · simp [ReducedNet.stageEquiv, hR, N.ne_ends.symm] at h
        · simp [ReducedNet.stageEquiv, hL, hR] at h
    · change Sum.inr (Sum.inl j) = Sum.inr (Sum.inl i) at h
      exact (Sum.inl.inj (Sum.inr.inj h)) ▸ ha
  · intro hi
    exact ⟨.inr i, hi, rfl⟩

/-- Hidden incidence in stage coordinates. -/
theorem ReducedNet.toStage_mem_hidden_iff {I : Type*} [DecidableEq I] (N : ReducedNet I)
    (e : Fin N.numE) (u : Fin (Fintype.card {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right})) :
    Sum.inr (Sum.inr u) ∈ N.toStage.net.members e ↔
      Sum.inl ((Fintype.equivFin {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}).symm u).val ∈
        N.net.members e := by
  let eH := Fintype.equivFin {v : Fin N.numV // v ≠ N.left ∧ v ≠ N.right}
  change Sum.inr (Sum.inr u) ∈ (N.net.members e).image N.stageEquiv ↔
    Sum.inl (eH.symm u).val ∈ N.net.members e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v | j, ha, h⟩
    · by_cases hL : v = N.left
      · simp [ReducedNet.stageEquiv, hL] at h
      · by_cases hR : v = N.right
        · simp [ReducedNet.stageEquiv, hR, N.ne_ends.symm] at h
        · change (if hL' : v = N.left then Sum.inl false
            else if hR' : v = N.right then Sum.inl true
            else Sum.inr (Sum.inr (eH ⟨v, hL', hR'⟩))) = Sum.inr (Sum.inr u) at h
          simp only [hL, hR, ↓reduceDIte, Sum.inr.injEq] at h
          have hval : (eH.symm u).val = v := by rw [← h, eH.symm_apply_apply]
          exact hval ▸ ha
    · change Sum.inr (Sum.inl j) = Sum.inr (Sum.inr u) at h
      simp at h
  · intro hu
    refine ⟨.inl (eH.symm u).val, hu, ?_⟩
    change (if hL : (eH.symm u).val = N.left then Sum.inl false
      else if hR : (eH.symm u).val = N.right then Sum.inl true
      else Sum.inr (Sum.inr (eH ⟨(eH.symm u).val, hL, hR⟩))) = Sum.inr (Sum.inr u)
    simp [(eH.symm u).property.1, (eH.symm u).property.2]

/-- If `N.toStage` is parallel or exceptional, it forms a valid 1-stage `SerialChain I` realizing
`N.law`. -/
theorem ReducedNet.toSingleChain {I : Type*} [Fintype I] [DecidableEq I] (N : ReducedNet I)
    (hreach : N.graph.Reachable N.left N.right) (hforb : N.NoForb)
    (hkind : N.toStage.IsParallel ∨ N.toStage.IsExceptional) :
    ∃ C : SerialChain I, C.chainLaw = N.law := by
  classical
  let S := N.toStage
  have hpart_eq : ∀ ω : Fin N.numE → Bool,
      S.net.termPartition (Sum.map id Sum.inl) ω = N.net.termPartition N.termMap ω := fun ω => by
    change ((N.net.map N.stageEquiv).conn ω).comap (Sum.map id Sum.inl) =
      (N.net.conn ω).comap N.termMap
    rw [← N.stageEquiv_comp_termMap, Network.conn_map, Setoid.comap_comp,
      Setoid.comap_map_eq _ _ N.stageEquiv.injective]
  have hnfp : ∀ (ω : Fin S.numEdges → Bool) (i j : I), ω ∉ S.breakEvent → ¬S.isFreePair i j ω := by
    intro ω i j hnb hfp
    rcases hkind with hP | ⟨i₀, j₀, hij₀, honly⟩
    · exact SerialStage.IsParallel.no_freePair S hP i j ω hfp
    · rcases hfp with ⟨hij, hconn_ij, hnoEnd_i, hnoEnd_j⟩
      have hhasEdge : ∀ k : I, (∃ x, x ≠ .inr (.inl k) ∧ S.net.conn ω (.inr (.inl k)) x) →
          ∃ e, Sum.inr (Sum.inl k) ∈ S.net.members e := by
        intro k ⟨x, hxk, hcx⟩
        by_contra hnone
        push Not at hnone
        have heq : x = .inr (.inl k) := Network.mem_of_conn (W := {v | v = .inr (.inl k)})
          (fun e _ a ha haW _ _ => absurd (haW ▸ ha) (hnone e)) hcx rfl
        exact hxk heq
      have hi_mem : i = i₀ ∨ i = j₀ := by
        by_contra hni
        push Not at hni
        obtain ⟨e, he⟩ := hhasEdge i ⟨.inr (.inl j), by simp [hij.symm], hconn_ij⟩
        exact honly i hni.1 hni.2 e he
      have hj_mem : j = i₀ ∨ j = j₀ := by
        by_contra hnj
        push Not at hnj
        obtain ⟨e, he⟩ := hhasEdge j ⟨.inr (.inl i), by simp [hij], (S.net.conn ω).symm' hconn_ij⟩
        exact honly j hnj.1 hnj.2 e he
      have hno_other : ∀ k : I, k ≠ i → k ≠ j → ∀ e, Sum.inr (Sum.inl k) ∉ S.net.members e := by
        intro k hki hkj
        have hki₀ : k ≠ i₀ := fun h => by
          rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
          · exact hij rfl
          · exact hki h
          · exact hkj h
          · exact hij rfl
        have hkj₀ : k ≠ j₀ := fun h => by
          rcases hi_mem with rfl | rfl <;> rcases hj_mem with rfl | rfl
          · exact hij rfl
          · exact hkj h
          · exact hki h
          · exact hij rfl
        exact honly k hki₀ hkj₀
      have hforbS : S.net.termPartition (Sum.map id Sum.inl) ω ∈
        anchorForbiddenEvent (.inl false) (.inl true) := by
        refine ⟨not_not.1 hnb, fun s hs => ?_,
          .inr i, .inr j, by simp, by simp, by simp [hij], hconn_ij⟩
        rcases s with (false | true) | k
        · exact .inl rfl
        · exact .inr rfl
        · exfalso
          by_cases hki : k = i
          · exact hnoEnd_i (.inl (hki ▸ (S.net.conn ω).symm' hs))
          · by_cases hkj : k = j
            · exact hnoEnd_j (.inl (hkj ▸ (S.net.conn ω).symm' hs))
            · obtain ⟨e, he⟩ := hhasEdge k ⟨.inl false, by simp, (S.net.conn ω).symm' hs⟩
              exact hno_other k hki hkj e he
      exact hforb ω (hpart_eq ω ▸ hforbS)
  have hintact : 0 < bernProb S.bias {ω | S.intactNoHits ω} := by
    let ω₀ : Fin N.numE → Bool := fun e => decide (∀ i : I, Sum.inr i ∉ N.net.members e)
    refine bernProb_pos_of_mem S.isBias (x := ω₀) ?_ (bernWeight_pos N.fullSupp ω₀)
    have hconn_ab : N.net.conn ω₀ (.inl N.left) (.inl N.right) := by
      obtain ⟨l, _, hch, hlast⟩ :=
        exists_nodup_isChain_of_reflTransGen ((N.graph.reachable_iff_reflTransGen _ _).1 hreach)
      refine N.conn_of_isChain_subset (S := Finset.univ.image Sum.inl) (fun e he => ?_) hch hlast
        (fun z _ => Finset.mem_image_of_mem Sum.inl (Finset.mem_univ z))
      refine decide_eq_true fun i hi => ?_
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 (he hi)
      simp at h
    refine ⟨?_, fun i hi => ?_⟩
    · intro hbrk
      have : S.net.termPartition (Sum.map id Sum.inl) ω₀ (.inl false) (.inl true) := by
        rw [hpart_eq]; exact hconn_ab
      exact hbrk this
    · have hrel : N.net.conn ω₀ (.inr i) (.inl N.left) ∨ N.net.conn ω₀ (.inr i) (.inl N.right) := by
        rcases hi with hL | hR
        · have : S.net.termPartition (Sum.map id Sum.inl) ω₀ (.inr i) (.inl false) := hL
          rw [hpart_eq] at this; exact .inl this
        · have : S.net.termPartition (Sum.map id Sum.inl) ω₀ (.inr i) (.inl true) := hR
          rw [hpart_eq] at this; exact .inr this
      have hisol : ∀ x, N.net.conn ω₀ (.inr i) x → x = .inr i := fun x hx =>
        Network.mem_of_conn (W := {v | v = .inr i}) (fun e he a ha haW _ _ => by
          have hno := of_decide_eq_true he i
          exact absurd (haW ▸ ha) hno) hx rfl
      rcases hrel with h | h <;> exact absurd (hisol _ h) (by simp)
  have hbrk : 0 < S.breakProb → 0 < S.breakNoHitsProb := fun _ => by
    refine bernProb_pos_of_mem S.isBias (x := fun _ => false) ?_ (bernWeight_pos N.fullSupp _)
    have hbot : S.net.conn (fun _ => false) = ⊥ := Network.conn_false S.net
    refine ⟨?_, fun i hi => ?_⟩
    · change ¬(S.net.conn (fun _ => false)) (.inl false) (.inl true)
      rw [hbot]; intro h; cases h
    · rcases hi with h | h
      · change (S.net.conn (fun _ => false)) (.inr (.inl i)) (.inl false) at h
        rw [hbot] at h; cases h
      · change (S.net.conn (fun _ => false)) (.inr (.inl i)) (.inl true) at h
        rw [hbot] at h; cases h
  refine ⟨single S hkind hnfp hintact hbrk, ?_⟩
  rw [single_chainLaw]
  change (N.net.map N.stageEquiv).termLaw (Sum.map id Sum.inl) N.bias = N.law
  rw [← N.stageEquiv_comp_termMap]
  exact N.net.termLaw_map N.stageEquiv.injective N.termMap N.bias

private theorem ReducedNet.peel_side_glue_law {I : Type*} [Finite I] [DecidableEq I]
    (N : ReducedNet I)
    (hforb : N.NoForb) (side : Bool)
    (C : Fin N.numV → Prop) (hCL : ¬C N.left) (hCR : ¬C N.right)
    (PE_peel : Fin N.numE → Prop)
    (hpeel_closed : ∀ e, PE_peel e → ∀ v, Sum.inl v ∈ N.net.members e →
      v = (if side then N.right else N.left) ∨ C v)
    (hrem_closed : ∀ e, ¬PE_peel e → ∀ v, Sum.inl v ∈ N.net.members e → ¬C v)
    {nC nP nV_rem nE_rem : ℕ}
    (eC : {v : Fin N.numV // C v} ≃ Fin nC)
    (eP : {e : Fin N.numE // PE_peel e} ≃ Fin nP)
    (eV_rem : {v : Fin N.numV // ¬C v} ≃ Fin nV_rem)
    (eE_rem : {e : Fin N.numE // ¬PE_peel e} ≃ Fin nE_rem)
    (G_peel : Network (Bool ⊕ I ⊕ Fin nC) (Fin nP))
    (hG_peel_inr : ∀ k i, Sum.inr (Sum.inl i) ∈ G_peel.members k ↔
      Sum.inr i ∈ N.net.members (eP.symm k).val)
    (hG_peel_hid : ∀ k u, Sum.inr (Sum.inr u) ∈ G_peel.members k ↔
      Sum.inl (eC.symm u).val ∈ N.net.members (eP.symm k).val)
    (hG_peel_end : ∀ k (b : Bool), Sum.inl b ∈ G_peel.members k ↔
      b = side ∧ Sum.inl (if side then N.right else N.left) ∈ N.net.members (eP.symm k).val) :
    lawJoin (G_peel.termLaw (Sum.map id Sum.inl) (fun k => N.bias (eP.symm k).val))
      (N.restrict eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends).law =
      N.law ∧
      (N.restrict eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends).NoForb := by
  classical
  let N_rem := N.restrict eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends
  let p_peel : Fin nP → ℝ := fun k => N.bias (eP.symm k).val
  let A_rem := {v : Fin N.numV // ¬C v ∧ v ≠ N.left ∧ v ≠ N.right}
  let eRemV : (Bool ⊕ I) ⊕ A_rem ≃ Fin N_rem.numV ⊕ I :=
    { toFun := Sum.elim N_rem.termMap (fun v => .inl (eV_rem ⟨v.val, v.property.1⟩))
      invFun := fun x => match x with
        | .inr i => .inl (.inr i)
        | .inl v =>
          if hL : (eV_rem.symm v).val = N.left then .inl (.inl false)
          else if hR : (eV_rem.symm v).val = N.right then .inl (.inl true)
          else .inr ⟨(eV_rem.symm v).val, (eV_rem.symm v).property, hL, hR⟩
      left_inv := by
        rintro (((false | true) | i) | ⟨v, hCv, hL, hR⟩)
        · simp [ReducedNet.termMap, N_rem, ReducedNet.restrict]
        · simp [ReducedNet.termMap, N_rem, ReducedNet.restrict, N.ne_ends.symm]
        · rfl
        · simp [hL, hR]
      right_inv := by
        rintro (v | i)
        · by_cases hL : (eV_rem.symm v).val = N.left
          · simp only [hL, ↓reduceDIte, Sum.elim_inl]
            change Sum.inl (eV_rem ⟨N.left, hCL⟩) = Sum.inl v
            have hsub : (⟨N.left, hCL⟩ : {v // ¬C v}) = eV_rem.symm v := Subtype.ext hL.symm
            rw [hsub]; exact congrArg Sum.inl (eV_rem.apply_symm_apply v)
          · by_cases hR : (eV_rem.symm v).val = N.right
            · simp only [hR, N.ne_ends.symm, ↓reduceDIte, Sum.elim_inl]
              change Sum.inl (eV_rem ⟨N.right, hCR⟩) = Sum.inl v
              have hsub : (⟨N.right, hCR⟩ : {v // ¬C v}) = eV_rem.symm v := Subtype.ext hR.symm
              rw [hsub]; exact congrArg Sum.inl (eV_rem.apply_symm_apply v)
            · simp only [hL, hR, ↓reduceDIte, Sum.elim_inr]
              exact congrArg Sum.inl (eV_rem.apply_symm_apply v)
        · rfl }
  let ePeelV : (Bool ⊕ I) ⊕ Fin nC ≃ Bool ⊕ I ⊕ Fin nC := Equiv.sumAssoc Bool I (Fin nC)
  let G₁ : Network ((Bool ⊕ I) ⊕ Fin nC) (Fin nP) := G_peel.map ePeelV.symm
  let G₂ : Network ((Bool ⊕ I) ⊕ A_rem) (Fin N_rem.numE) := N_rem.net.map eRemV.symm
  have hG₁_law : G₁.termLaw Sum.inl p_peel = G_peel.termLaw (Sum.map id Sum.inl) p_peel := by
    have hcomp : Sum.inl = ePeelV.symm ∘ Sum.map id Sum.inl := by
      funext s; rcases s with (false | true) | i <;> rfl
    rw [hcomp]; exact G_peel.termLaw_map ePeelV.symm.injective (Sum.map id Sum.inl) p_peel
  have hG₂_law : G₂.termLaw Sum.inl N_rem.bias = N_rem.law := by
    have hcomp : Sum.inl = eRemV.symm ∘ N_rem.termMap := by
      funext s; exact (eRemV.symm_apply_apply (.inl s)).symm
    rw [hcomp]; exact N_rem.net.termLaw_map eRemV.symm.injective N_rem.termMap N_rem.bias
  let eAllV : (Bool ⊕ I) ⊕ (Fin nC ⊕ A_rem) ≃ Fin N.numV ⊕ I :=
    { toFun := Sum.elim N.termMap (Sum.elim (fun u => .inl (eC.symm u).val) (fun v => .inl v.val))
      invFun := fun x => match x with
        | .inr i => .inl (.inr i)
        | .inl v =>
          if hL : v = N.left then .inl (.inl false)
          else if hR : v = N.right then .inl (.inl true)
          else if hCv : C v then .inr (.inl (eC ⟨v, hCv⟩))
          else .inr (.inr ⟨v, hCv, hL, hR⟩)
      left_inv := by
        rintro (((false | true) | i) | (u | ⟨v, hCv, hL, hR⟩))
        · simp [ReducedNet.termMap]
        · simp [ReducedNet.termMap, N.ne_ends.symm]
        · rfl
        · have hneL : (eC.symm u).val ≠ N.left := fun h => hCL (h ▸ (eC.symm u).property)
          have hneR : (eC.symm u).val ≠ N.right := fun h => hCR (h ▸ (eC.symm u).property)
          simp [hneL, hneR, (eC.symm u).property]
        · simp [hCv, hL, hR]
      right_inv := by
        rintro (v | i)
        · by_cases hL : v = N.left
          · simp [hL, ReducedNet.termMap]
          · by_cases hR : v = N.right
            · simp [hR, N.ne_ends.symm, ReducedNet.termMap]
            · by_cases hCv : C v <;> simp [hL, hR, hCv]
        · rfl }
  let eAllE : Fin nP ⊕ Fin N_rem.numE ≃ Fin N.numE :=
    { toFun := Sum.elim (fun k => (eP.symm k).val) (fun k => (eE_rem.symm k).val)
      invFun := fun e => if h : PE_peel e then .inl (eP ⟨e, h⟩) else .inr (eE_rem ⟨e, h⟩)
      left_inv := by
        rintro (k | k)
        · simp [(eP.symm k).property]
        · have hk : ¬PE_peel (eE_rem.symm k).val := (eE_rem.symm k).property
          simp only [Sum.elim_inr, hk, ↓reduceDIte]
          exact congrArg Sum.inr (eE_rem.apply_symm_apply k)
      right_inv := fun e => by
        by_cases h : PE_peel e
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact congrArg Subtype.val (eE_rem.symm_apply_apply ⟨e, h⟩) }
  have hglue_net : (G₁.glue G₂).map eAllV = N.net.comp eAllE := by
    refine Network.ext (funext fun e => Finset.ext fun x => ?_)
    rcases e with k | k
    · change x ∈ ((G₁.members k).image (Sum.map id Sum.inl)).image eAllV ↔
        x ∈ N.net.members (eP.symm k).val
      rw [Finset.image_image, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_image.1 ha with ⟨b, hb, rfl⟩
        rcases b with b | i | u
        · obtain ⟨hb_eq, hanc⟩ := (hG_peel_end k b).1 hb
          rw [hb_eq]
          cases side <;> simpa [eAllV, ePeelV, ReducedNet.termMap] using hanc
        · exact (hG_peel_inr k i).1 hb
        · exact (hG_peel_hid k u).1 hb
      · intro hx
        rcases x with v | i
        · by_cases hCv : C v
          · refine ⟨.inr (eC ⟨v, hCv⟩), Finset.mem_image.2 ⟨.inr (.inr (eC ⟨v, hCv⟩)),
              (hG_peel_hid k _).2 (by simpa using hx), rfl⟩, by simp [eAllV]⟩
          · have hv_anc : v = (if side then N.right else N.left) :=
              (hpeel_closed _ (eP.symm k).property v hx).resolve_right hCv
            refine ⟨.inl (.inl side), Finset.mem_image.2 ⟨.inl side,
              (hG_peel_end k side).2 ⟨rfl, hv_anc ▸ hx⟩, rfl⟩, ?_⟩
            cases side <;> simp [eAllV, ReducedNet.termMap, hv_anc]
        · exact ⟨.inl (.inr i), Finset.mem_image.2 ⟨.inr (.inl i),
            (hG_peel_inr k i).2 hx, rfl⟩, rfl⟩
    · change x ∈ ((G₂.members k).image (Sum.map id Sum.inr)).image eAllV ↔
        x ∈ N.net.members (eE_rem.symm k).val
      rw [Finset.image_image]
      have hmap_comp : (eAllV ∘ Sum.map id Sum.inr) ∘ eRemV.symm =
          Sum.map (fun v => (eV_rem.symm v).val) id := by
        funext y; rcases y with v | i
        · change eAllV (Sum.map id Sum.inr (eRemV.symm (.inl v))) = Sum.inl (eV_rem.symm v).val
          dsimp only [eRemV, Equiv.coe_fn_symm_mk]
          by_cases hL : (eV_rem.symm v).val = N.left
          · simp [hL, eAllV, ReducedNet.termMap]
          · by_cases hR : (eV_rem.symm v).val = N.right
            · simp [hR, N.ne_ends.symm, eAllV, ReducedNet.termMap]
            · simp [hL, hR, eAllV]
        · rfl
      have heq_img : ((G₂.members k).image (eAllV ∘ Sum.map id Sum.inr)) =
          (N_rem.net.members k).image (Sum.map (fun v => (eV_rem.symm v).val) id) := by
        change ((N_rem.net.members k).image eRemV.symm).image (eAllV ∘ Sum.map id Sum.inr) = _
        rw [Finset.image_image, hmap_comp]; rfl
      rw [heq_img]
      have hrm := congrArg (fun net => net.members k)
        (N.restrict_map_eq eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends)
      exact Finset.ext_iff.1 hrm x
  have hglue_bias : N.bias ∘ eAllE = Sum.elim p_peel N_rem.bias := by
    funext e; rcases e with k | k <;> rfl
  have hglue_term : eAllV ∘ Sum.inl = N.termMap := by funext s; rfl
  refine ⟨?_, ?_⟩
  · rw [← hG₁_law, ← hG₂_law, ← Network.termLaw_glue,
      ← (G₁.glue G₂).termLaw_map eAllV.injective Sum.inl, hglue_net, hglue_term, ← hglue_bias,
      N.net.termLaw_comp eAllE N.termMap N.bias]
    rfl
  · intro ω₂ hmem
    let ω_all : Fin N.numE → Bool := Sum.elim (fun _ => false) ω₂ ∘ eAllE.symm
    have hpart1 : (G₁.glue G₂).termPartition Sum.inl (Sum.elim (fun _ => false) ω₂) =
        N_rem.net.termPartition N_rem.termMap ω₂ := by
      rw [Network.termPartition_glue]; simp only [Sum.elim_inl, Sum.elim_inr]
      have hbot : G₁.termPartition Sum.inl (fun _ => false) = ⊥ := by
        rw [Network.termPartition, Network.conn_false]
        exact le_antisymm (fun _ _ h => Sum.inl.inj h) bot_le
      have hG₂_part : G₂.termPartition Sum.inl ω₂ = N_rem.net.termPartition N_rem.termMap ω₂ := by
        have hcomp : Sum.inl = eRemV.symm ∘ N_rem.termMap := by
          funext s; exact (eRemV.symm_apply_apply (.inl s)).symm
        rw [Network.termPartition, Network.termPartition, Network.conn_map, hcomp,
          Setoid.comap_comp, Setoid.comap_map_eq _ _ eRemV.symm.injective]
      rw [hbot, bot_sup_eq, hG₂_part]
    have hpart2 : N.net.termPartition N.termMap ω_all =
        (G₁.glue G₂).termPartition Sum.inl (Sum.elim (fun _ => false) ω₂) := by
      have hcomp_ω : ω_all ∘ eAllE = Sum.elim (fun _ => false) ω₂ := by
        funext e; simp [ω_all]
      rw [← hglue_term, Network.termPartition, Network.termPartition,
        ← N.net.conn_comp eAllE ω_all, hcomp_ω, ← hglue_net, Network.conn_map,
        Setoid.comap_comp, Setoid.comap_map_eq _ _ eAllV.injective]
    exact hforb ω_all ((hpart2.trans hpart1).symm ▸ hmem)

/-- Peel a parallel one-end piece `(C, PE_peel)` off `N` at `N.left` (`side = false`) or `N.right`
(`side = true`), producing a 1-stage deterministic-edge parallel `SerialChain` and a strictly
smaller `ReducedNet` whose `law` composes in series to `N.law`. -/
theorem ReducedNet.peel_side {I : Type*} [Fintype I] [DecidableEq I] (N : ReducedNet I)
    (hforb : N.NoForb) (side : Bool)
    (C : Fin N.numV → Prop) (hCL : ¬C N.left) (hCR : ¬C N.right)
    (PE_peel : Fin N.numE → Prop) (hPE_ne : ∃ e, PE_peel e)
    (hpeel_closed : ∀ e, PE_peel e → ∀ v, Sum.inl v ∈ N.net.members e →
      v = (if side then N.right else N.left) ∨ C v)
    (hrem_closed : ∀ e, ¬PE_peel e → ∀ v, Sum.inl v ∈ N.net.members e → ¬C v)
    (hpar : ∃ (eO : {e // PE_peel e} → Option I) (vO : {v // C v} → Option I),
      (∀ e i, Sum.inr i ∈ N.net.members e.val → eO e = some i) ∧
      ∀ e v, Sum.inl v.val ∈ N.net.members e.val → vO v = eO e)
    (hconn_rem : ∀ x : Fin N.numV, ¬C x →
      Relation.ReflTransGen (fun a b => ¬C a ∧ ¬C b ∧ a ≠ b ∧
        ∃ e, ¬PE_peel e ∧ Sum.inl a ∈ N.net.members e ∧ Sum.inl b ∈ N.net.members e) N.left x) :
    ∃ (C_peel : SerialChain I) (N_rem : ReducedNet I),
      N_rem.numE < N.numE ∧ N_rem.graph.Connected ∧ N_rem.NoForb ∧
      (if side then seriesLaw N_rem.law C_peel.chainLaw
       else seriesLaw C_peel.chainLaw N_rem.law) = N.law := by
  classical
  let eC := Fintype.equivFin {v : Fin N.numV // C v}
  let eP := Fintype.equivFin {e : Fin N.numE // PE_peel e}
  let eV_rem := Fintype.equivFin {v : Fin N.numV // ¬C v}
  let eE_rem := Fintype.equivFin {e : Fin N.numE // ¬PE_peel e}
  let N_rem := N.restrict eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends
  have hlt : N_rem.numE < N.numE := by
    change Fintype.card {e : Fin N.numE // ¬PE_peel e} < N.numE
    obtain ⟨e₀, he₀⟩ := hPE_ne
    have hcard := Fintype.card_subtype_lt (p := fun e : Fin N.numE => ¬PE_peel e) (x := e₀)
      (by simp [he₀])
    simpa [Fintype.card_fin] using hcard
  let nC := Fintype.card {v : Fin N.numV // C v}
  let nP := Fintype.card {e : Fin N.numE // PE_peel e}
  let G_peel : Network (Bool ⊕ I ⊕ Fin nC) (Fin nP) :=
    { members := fun k =>
        (N.net.members (eP.symm k).val).attach.image fun y =>
          match h : y.val with
          | .inr i => .inr (.inl i)
          | .inl v => if hCv : C v then .inr (.inr (eC ⟨v, hCv⟩)) else .inl side }
  let p_peel : Fin nP → ℝ := fun k => N.bias (eP.symm k).val
  have hp_peel : FullSupport p_peel := fun k => N.fullSupp (eP.symm k).val
  have hbond_peel : G_peel.IsBond := fun k =>
    (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact (N.card_two _).le))
  have hG_peel_par : ∃ (eO : Fin nP → Option I) (vO : Fin nC → Option I),
      (∀ k i, Sum.inr (Sum.inl i) ∈ G_peel.members k → eO k = some i) ∧
      ∀ k v, Sum.inr (Sum.inr v) ∈ G_peel.members k → vO v = eO k := by
    rcases hpar with ⟨eO, vO, heO, hvO⟩
    refine ⟨fun k => eO (eP.symm k), fun v => vO (eC.symm v), ?_, ?_⟩
    · intro k i hi
      rcases Finset.mem_image.1 hi with ⟨⟨a | j, ha⟩, _, h⟩
      · dsimp only at h; by_cases hCa : C a <;> simp [hCa] at h
      · simp only [Sum.inr.injEq, Sum.inl.injEq] at h; exact heO (eP.symm k) i (h ▸ ha)
    · intro k v hv
      rcases Finset.mem_image.1 hv with ⟨⟨a | j, ha⟩, _, h⟩
      · dsimp only at h
        by_cases hCa : C a
        · simp only [hCa, ↓reduceDIte, Sum.inr.injEq] at h
          have heq : eC.symm v = ⟨a, hCa⟩ := by rw [← h, eC.symm_apply_apply]
          dsimp only; rw [heq]; exact hvO (eP.symm k) ⟨a, hCa⟩ ha
        · simp [hCa] at h
      · simp at h
  obtain ⟨C_peel, hC_left, hC_right⟩ :=
    wiredStage_toChain G_peel p_peel hbond_peel hp_peel hG_peel_par
  have hno_opp : ∀ k : Fin nP, Sum.inl (!side) ∉ G_peel.members k := by
    intro k hk
    rcases Finset.mem_image.1 hk with ⟨⟨a | j, _⟩, _, h⟩
    · dsimp only at h
      by_cases hCa : C a
      · simp [hCa] at h
      · simp only [hCa, ↓reduceDIte, Sum.inl.injEq] at h; cases side <;> simp at h
    · simp at h
  have hG_peel_inr : ∀ k i, Sum.inr (Sum.inl i) ∈ G_peel.members k ↔
      Sum.inr i ∈ N.net.members (eP.symm k).val := fun k i => by
    constructor
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨v | j, hv⟩, _, heq⟩
      · dsimp only at heq; by_cases hCv : C v <;> simp [hCv] at heq
      · simp only [Sum.inr.injEq, Sum.inl.injEq] at heq; exact heq ▸ hv
    · intro h
      exact Finset.mem_image.2 ⟨⟨.inr i, h⟩, Finset.mem_attach _ _, rfl⟩
  have hG_peel_hid : ∀ k u, Sum.inr (Sum.inr u) ∈ G_peel.members k ↔
      Sum.inl (eC.symm u).val ∈ N.net.members (eP.symm k).val := fun k u => by
    constructor
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨v | j, hv⟩, _, heq⟩
      · dsimp only at heq
        by_cases hCv : C v
        · simp only [hCv, ↓reduceDIte, Sum.inr.injEq] at heq
          have hv' : (eC.symm u).val = v := by rw [← heq, eC.symm_apply_apply]
          rwa [hv']
        · simp [hCv] at heq
      · simp at heq
    · intro h
      refine Finset.mem_image.2 ⟨⟨.inl (eC.symm u).val, h⟩, Finset.mem_attach _ _, ?_⟩
      simp [(eC.symm u).property]
  have hG_peel_end : ∀ k (b : Bool), Sum.inl b ∈ G_peel.members k ↔
      b = side ∧ Sum.inl (if side then N.right else N.left) ∈ N.net.members (eP.symm k).val := by
    intro k b
    constructor
    · intro h
      rcases Finset.mem_image.1 h with ⟨⟨v | j, hv⟩, _, heq⟩
      · dsimp only at heq
        by_cases hCv : C v
        · simp [hCv] at heq
        · simp only [hCv, ↓reduceDIte, Sum.inl.injEq] at heq
          have hv_anc : v = (if side then N.right else N.left) :=
            (hpeel_closed _ (eP.symm k).property v hv).resolve_right hCv
          exact ⟨heq.symm, hv_anc ▸ hv⟩
      · simp at heq
    · rintro ⟨hb_eq, hv⟩
      rw [hb_eq]
      have hnotC : ¬C (if side then N.right else N.left) := by cases side <;> assumption
      refine Finset.mem_image.2 ⟨⟨.inl (if side then N.right else N.left), hv⟩,
        Finset.mem_attach _ _, ?_⟩
      simp [hnotC]
  obtain ⟨hlaw_join, hforb_rem⟩ :=
    N.peel_side_glue_law hforb side C hCL hCR PE_peel hpeel_closed hrem_closed
      eC eP eV_rem eE_rem G_peel hG_peel_inr hG_peel_hid hG_peel_end
  have hconn_Nrem : N_rem.graph.Connected := by
    have : Nonempty (Fin N_rem.numV) := ⟨N_rem.left⟩
    refine ⟨fun a b => ?_⟩
    suffices hL : ∀ x : Fin N_rem.numV, N_rem.graph.Reachable N_rem.left x from
      (hL a).symm.trans (hL b)
    intro x
    have hrt := hconn_rem (eV_rem.symm x).val (eV_rem.symm x).property
    rw [N_rem.graph.reachable_iff_reflTransGen]
    have haux : ∀ (y : Fin N.numV) (hy : ¬C y),
        Relation.ReflTransGen (fun a b => ¬C a ∧ ¬C b ∧ a ≠ b ∧
          ∃ e, ¬PE_peel e ∧ Sum.inl a ∈ N.net.members e ∧ Sum.inl b ∈ N.net.members e) N.left y →
        Relation.ReflTransGen N_rem.graph.Adj N_rem.left (eV_rem ⟨y, hy⟩) := by
      intro y hy h
      induction h with
      | refl => exact .refl
      | @tail c d _ hcd ih =>
        rcases hcd with ⟨hc, hd, hne, e, he, hac, hbd⟩
        refine (ih hc).tail ⟨fun heq => hne (congrArg Subtype.val (eV_rem.injective heq)),
          eE_rem ⟨e, he⟩, ?_, ?_⟩
        · exact (N.restrict_mem_inl_iff eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends
            _ _).2 (by simpa using hac)
        · exact (N.restrict_mem_inl_iff eV_rem eE_rem hrem_closed N.left N.right hCL hCR N.ne_ends
            _ _).2 (by simpa using hbd)
    have hx_eq : eV_rem ⟨(eV_rem.symm x).val, (eV_rem.symm x).property⟩ = x :=
      eV_rem.apply_symm_apply x
    rw [← hx_eq]; exact haux _ _ hrt
  refine ⟨C_peel, N_rem, hlt, hconn_Nrem, hforb_rem, ?_⟩
  cases side
  · exact (hC_left N_rem.law hno_opp).trans hlaw_join
  · exact (hC_right N_rem.law hno_opp).trans ((lawJoin_comm _ _).trans hlaw_join)

end Percolation.ZeroFace
