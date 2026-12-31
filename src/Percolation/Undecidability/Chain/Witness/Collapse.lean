/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Chain
public import Percolation.Undecidability.Chain.Witness.Connection

/-!
# Contracting the deterministic junction bonds

Contracting each wired junction preserves terminal connectivity and the edge biases.
The alternating chain therefore realizes the path law. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private def witnessCollapseVert {k : ℕ} {r q : ℝ} {cfg : SpokeParams k} {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1} :
    (witnessChain r q cfg hr hp).Vert → Fin (k + 1) ⊕ Fin 6
  | .inl v => .inl ⟨v.val / 2, by have hv : v.val < 2 * k + 2 := v.isLt; omega⟩
  | .inr (.inl p) => .inr p
  | .inr (.inr ⟨s, h⟩) =>
      False.elim (by
        have hlt := h.isLt
        have hslt : s.val < 2 * k + 1 := s.isLt
        change h.val < (witnessStage r q cfg hr hp ⟨s.val, hslt⟩).numHidden at hlt
        rw [witnessStage_numHidden_eq_zero] at hlt
        omega)

private def witnessLiftVert {k : ℕ} {r q : ℝ} {cfg : SpokeParams k} {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1} :
    Fin (k + 1) ⊕ Fin 6 → (witnessChain r q cfg hr hp).Vert
  | .inl w => .inl ⟨2 * w.val, by change 2 * w.val < 2 * k + 2; omega⟩
  | .inr p => .inr (.inl p)

private theorem witnessChain_bridge_conn {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    (ω_sp : Fin k ⊕ (Fin 6 × Fin (k + 1)) → Bool) (w : Fin (k + 1)) :
    let C := witnessChain r q cfg hr hp
    let ω : C.Edge → Bool := fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e)
    C.toNetwork.conn ω
      (.inl ⟨2 * w.val, by change 2 * w.val < 2 * k + 2; omega⟩)
      (.inl ⟨2 * w.val + 1, by change 2 * w.val + 1 < 2 * k + 2; omega⟩) := by
  intro C ω
  let e : C.Edge := witnessEdgeEquiv.symm (.inr w)
  have he : ω e = true := by simp [ω, e]
  have hst := witnessStage_even (cfg := cfg) (hr := hr) (hp := hp)
      (s := ⟨2 * w.val, by omega⟩) (by dsimp only; omega)
  refine Relation.EqvGen.rel _ _ ⟨e, he, ?_, ?_⟩
  · rw [SerialChain.toNetwork, Finset.mem_image]
    refine ⟨.inl false, ?_, rfl⟩
    have hgen : ∀ (st : SerialStage (Fin 6))
        (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
          (p', ⟨(2 * w.val) / 2, by omega⟩))
          (witness_spoke_isBias hp ⟨(2 * w.val) / 2, by omega⟩))
        (a : Fin st.numEdges), a.val = 6 → Sum.inl false ∈ st.net.members a := by
      rintro _ rfl a ha
      change Sum.inl false ∈ (if h6 : a.val <
          6 then _ else ({Sum.inl false, Sum.inl true} : Finset _))
      have h6 : ¬a.val < 6 := by omega
      rw [dite_eq_right h6]
      exact Finset.mem_insert_self _ _
    exact hgen (C.stages e.1) hst e.2 rfl
  · rw [SerialChain.toNetwork, Finset.mem_image]
    refine ⟨.inl true, ?_, rfl⟩
    have hgen : ∀ (st : SerialStage (Fin 6))
        (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
          (p', ⟨(2 * w.val) / 2, by omega⟩))
          (witness_spoke_isBias hp ⟨(2 * w.val) / 2, by omega⟩))
        (a : Fin st.numEdges), a.val = 6 → Sum.inl true ∈ st.net.members a := by
      rintro _ rfl a ha
      change Sum.inl true ∈ (if h6 : a.val <
          6 then _ else ({Sum.inl false, Sum.inl true} : Finset _))
      have h6 : ¬a.val < 6 := by omega
      rw [dite_eq_right h6]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hgen (C.stages e.1) hst e.2 rfl

private theorem witnessChain_conn_forward {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    (ω_sp : Fin k ⊕ (Fin 6 × Fin (k + 1)) → Bool)
    {u v : (witnessChain r q cfg hr hp).Vert}
    (huv : (witnessChain r q cfg hr hp).toNetwork.conn
      (fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e)) u v) :
    (spokePathNetwork k).conn ω_sp (witnessCollapseVert u) (witnessCollapseVert v) := by
  induction huv with
  | rel u v hstep =>
    rcases hstep with ⟨⟨s, e⟩, he, hu, hv⟩
    have hslt : s.val < 2 * k + 1 := s.isLt
    let s' : Fin (2 * k + 1) := ⟨s.val, hslt⟩
    rw [SerialChain.toNetwork, Finset.mem_image] at hu hv
    rcases hu with ⟨u₀, hu₀, rfl⟩
    rcases hv with ⟨v₀, hv₀, rfl⟩
    by_cases hpar : s.val % 2 = 0
    · have hst := witnessStage_even (cfg := cfg) (hr := hr) (hp := hp)
          (s := s') (by dsimp only [s']; exact hpar)
      by_cases h6 : e.val < 6
      · have he' : ω_sp (.inr (⟨e.val, h6⟩, ⟨s.val / 2, by omega⟩)) = true := by
          simpa only [witnessEdgeEquiv, Equiv.coe_fn_mk, hpar, h6, ↓reduceDIte,
              Sum.elim_inl] using he
        have hmem : ∀ (st : SerialStage (Fin 6))
            (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
              (p', ⟨s.val / 2, by omega⟩))
              (witness_spoke_isBias hp ⟨s.val / 2, by omega⟩))
            (a : Fin st.numEdges) (ha : a.val < 6) (x : Bool ⊕ Fin 6 ⊕ Fin st.numHidden),
            x ∈ st.net.members a →
              x = .inr (.inl ⟨a.val, ha⟩) ∨ x = .inl false := by
          rintro _ rfl a ha x hx
          change x ∈ (if hlt : a.val < 6 then
            ({Sum.inr (Sum.inl ⟨a.val, hlt⟩), Sum.inl false} : Finset _) else _) at hx
          simp only [ha, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx
        have hu' := hmem _ hst e h6 u₀ hu₀
        have hv' := hmem _ hst e h6 v₀ hv₀
        have hcu : witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s u₀)
          ∈
            (spokePathNetwork k).members (.inr (⟨e.val, h6⟩, ⟨s.val / 2, by omega⟩)) := by
          rcases hu' with rfl | rfl <;>
            simp [SerialChain.embedVert, witnessCollapseVert, spokePathNetwork]
        have hcv : witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s v₀)
          ∈
            (spokePathNetwork k).members (.inr (⟨e.val, h6⟩, ⟨s.val / 2, by omega⟩)) := by
          rcases hv' with rfl | rfl <;>
            simp [SerialChain.embedVert, witnessCollapseVert, spokePathNetwork]
        exact Relation.EqvGen.rel _ _ ⟨.inr (⟨e.val, h6⟩, ⟨s.val / 2, by omega⟩), he', hcu, hcv⟩
      · have hmem : ∀ (st : SerialStage (Fin 6))
            (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
              (p', ⟨s.val / 2, by omega⟩))
              (witness_spoke_isBias hp ⟨s.val / 2, by omega⟩))
            (a : Fin st.numEdges) (ha : ¬a.val < 6) (x : Bool ⊕ Fin 6 ⊕ Fin st.numHidden),
            x ∈ st.net.members a → x = .inl false ∨ x = .inl true := by
          rintro _ rfl a ha x hx
          have hmem' : x ∈ (if hlt : a.val < 6 then
              ({Sum.inr (Sum.inl (⟨a.val, hlt⟩ : Fin 6)), Sum.inl false} :
                Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
            else {Sum.inl false, Sum.inl true}) := hx
          rw [dite_eq_right ha] at hmem'
          rcases Finset.mem_insert.1 hmem' with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_singleton.1 h)
        have hu' := hmem _ hst e h6 u₀ hu₀
        have hv' := hmem _ hst e h6 v₀ hv₀
        have hcol :
            witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s u₀) =
            witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s v₀) := by
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · rfl
          · simp only [SerialChain.embedVert, witnessCollapseVert, Fin.val_castSucc, Fin.val_succ,
              Sum.inl.injEq, Fin.mk.injEq]; omega
          · simp only [SerialChain.embedVert, witnessCollapseVert, Fin.val_castSucc, Fin.val_succ,
              Sum.inl.injEq, Fin.mk.injEq]; omega
          · rfl
        rw [hcol]
    · have hst := witnessStage_odd (cfg := cfg) (hr := hr) (hp := hp)
          (s := s') (by dsimp only [s']; exact hpar)
      have he' : ω_sp (.inl ⟨s.val / 2, by omega⟩) = true := by
        simpa only [witnessEdgeEquiv, Equiv.coe_fn_mk, hpar, ↓reduceDIte, Sum.elim_inl] using he
      have hmem : ∀ (st : SerialStage (Fin 6)) (h : st = spineStage r ⟨hr.1.le, hr.2.le⟩)
          (a : Fin st.numEdges) (x : Bool ⊕ Fin 6 ⊕ Fin st.numHidden),
          x ∈ st.net.members a → x = .inl false ∨ x = .inl true := by
        rintro _ rfl a x hx
        change x ∈ ({Sum.inl false, Sum.inl true} : Finset _) at hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inl h
        · exact Or.inr (Finset.mem_singleton.1 h)
      have hu' := hmem _ hst e u₀ hu₀
      have hv' := hmem _ hst e v₀ hv₀
      have hcu : witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s u₀) ∈
          (spokePathNetwork k).members (.inl ⟨s.val / 2, by omega⟩) := by
        rcases hu' with rfl | rfl
        · simp [SerialChain.embedVert, witnessCollapseVert, spokePathNetwork]
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)
          simp only [SerialChain.embedVert, witnessCollapseVert, Sum.inl.injEq, Fin.ext_iff,
            Fin.val_succ]
          omega
      have hcv : witnessCollapseVert ((witnessChain r q cfg hr hp).embedVert s v₀) ∈
          (spokePathNetwork k).members (.inl ⟨s.val / 2, by omega⟩) := by
        rcases hv' with rfl | rfl
        · simp [SerialChain.embedVert, witnessCollapseVert, spokePathNetwork]
        · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2 ?_)
          simp only [SerialChain.embedVert, witnessCollapseVert, Sum.inl.injEq, Fin.ext_iff,
            Fin.val_succ]
          omega
      exact Relation.EqvGen.rel _ _ ⟨.inl ⟨s.val / 2, by omega⟩, he', hcu, hcv⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem witnessChain_conn_backward {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1}
    (ω_sp : Fin k ⊕ (Fin 6 × Fin (k + 1)) → Bool)
    {u v : Fin (k + 1) ⊕ Fin 6}
    (huv : (spokePathNetwork k).conn ω_sp u v) :
    (witnessChain r q cfg hr hp).toNetwork.conn
      (fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e))
      (witnessLiftVert u) (witnessLiftVert v) := by
  let C := witnessChain r q cfg hr hp
  let ω : C.Edge → Bool := fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e)
  induction huv with
  | rel u v hstep =>
    rcases hstep with ⟨e_sp, he_sp, hu, hv⟩
    rcases e_sp with (z | ⟨p, w⟩)
    · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hstep1 : C.toNetwork.conn ω
          (.inl ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 2; omega⟩)
          (.inl ⟨2 * z.val + 2, by change 2 * z.val + 2 < 2 * k + 2; omega⟩) := by
        let e : C.Edge := witnessEdgeEquiv.symm (.inl (.inl z))
        have he : ω e = true := by simp [ω, e, he_sp]
        have hst := witnessStage_odd (cfg := cfg) (hr := hr) (hp := hp)
            (s := ⟨2 * z.val + 1, by omega⟩)
          (by dsimp only; omega)
        refine Relation.EqvGen.rel _ _ ⟨e, he, ?_, ?_⟩
        · rw [SerialChain.toNetwork, Finset.mem_image]
          refine ⟨.inl false, ?_, rfl⟩
          have hgen : ∀ (st : SerialStage (Fin 6)) (h : st = spineStage r ⟨hr.1.le, hr.2.le⟩)
              (a : Fin st.numEdges), Sum.inl false ∈ st.net.members a := by
            rintro _ rfl _
            exact Finset.mem_insert_self _ _
          exact hgen (C.stages e.1) hst e.2
        · rw [SerialChain.toNetwork, Finset.mem_image]
          refine ⟨.inl true, ?_, ?_⟩
          · have hgen : ∀ (st : SerialStage (Fin 6)) (h : st = spineStage r ⟨hr.1.le, hr.2.le⟩)
                (a : Fin st.numEdges), Sum.inl true ∈ st.net.members a := by
              rintro _ rfl _
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact hgen (C.stages e.1) hst e.2
          · simp [SerialChain.embedVert, e, witnessEdgeEquiv]
      have hbr : C.toNetwork.conn ω
          (.inl ⟨2 * z.val, by change 2 * z.val < 2 * k + 2; omega⟩)
          (.inl ⟨2 * z.val + 1, by change 2 * z.val + 1 < 2 * k + 2; omega⟩) :=
        witnessChain_bridge_conn ω_sp z.castSucc
      have hfull : C.toNetwork.conn ω (witnessLiftVert (.inl z.castSucc))
          (witnessLiftVert (.inl z.succ)) := by
        have htr := Relation.EqvGen.trans _ _ _ hbr hstep1
        have hv1 : witnessLiftVert (cfg := cfg) (hr := hr) (hp := hp) (.inl z.castSucc) =
            .inl ⟨2 * z.val, by change 2 * z.val < 2 * k + 2; omega⟩ := rfl
        have hv2 : witnessLiftVert (cfg := cfg) (hr := hr) (hp := hp) (.inl z.succ) =
            .inl ⟨2 * z.val + 2, by change 2 * z.val + 2 < 2 * k + 2; omega⟩ := by
          simp only [witnessLiftVert, Sum.inl.injEq, Fin.ext_iff, Fin.val_succ]; omega
        rw [hv1, hv2]; exact htr
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact hfull
      · exact Relation.EqvGen.symm _ _ hfull
      · exact Relation.EqvGen.refl _
    · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hspoke : C.toNetwork.conn ω (witnessLiftVert (.inr p)) (witnessLiftVert (.inl w)) := by
        let e : C.Edge := witnessEdgeEquiv.symm (.inl (.inr (p, w)))
        have he : ω e = true := by simp [ω, e, he_sp]
        have hst := witnessStage_even (cfg := cfg) (hr := hr) (hp := hp)
            (s := ⟨2 * w.val, by omega⟩) (by dsimp only; omega)
        refine Relation.EqvGen.rel _ _ ⟨e, he, ?_, ?_⟩
        · rw [SerialChain.toNetwork, Finset.mem_image]
          refine ⟨.inr (.inl p), ?_, rfl⟩
          have hgen : ∀ (st : SerialStage (Fin 6))
              (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
                (p', ⟨(2 * w.val) / 2, by omega⟩))
                (witness_spoke_isBias hp ⟨(2 * w.val) / 2, by omega⟩))
              (a : Fin st.numEdges), a.val = p.val →
              Sum.inr (Sum.inl p) ∈ st.net.members a := by
            rintro _ rfl a ha
            change Sum.inr (Sum.inl p) ∈
              (if hlt : a.val < 6 then
                ({Sum.inr (Sum.inl (⟨a.val, hlt⟩ : Fin 6)), Sum.inl false} :
                  Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
               else _)
            have hlt : a.val < 6 := by omega
            rw [dite_eq_left hlt]
            have hp_eq : (⟨a.val, hlt⟩ : Fin 6) = p := Fin.ext ha
            rw [hp_eq]
            exact Finset.mem_insert_self _ _
          exact hgen (C.stages e.1) hst e.2 rfl
        · rw [SerialChain.toNetwork, Finset.mem_image]
          refine ⟨.inl false, ?_, rfl⟩
          have hgen : ∀ (st : SerialStage (Fin 6))
              (h : st = junctionStage (fun p' => spokeOnlyBias r q cfg
                (p', ⟨(2 * w.val) / 2, by omega⟩))
                (witness_spoke_isBias hp ⟨(2 * w.val) / 2, by omega⟩))
              (a : Fin st.numEdges), a.val = p.val →
              Sum.inl false ∈ st.net.members a := by
            rintro _ rfl a ha
            change Sum.inl false ∈
              (if hlt : a.val < 6 then
                ({Sum.inr (Sum.inl (⟨a.val, hlt⟩ : Fin 6)), Sum.inl false} :
                  Finset (Bool ⊕ Fin 6 ⊕ Fin 0))
               else _)
            have hlt : a.val < 6 := by omega
            rw [dite_eq_left hlt]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact hgen (C.stages e.1) hst e.2 rfl
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Relation.EqvGen.refl _
      · exact hspoke
      · exact Relation.EqvGen.symm _ _ hspoke
      · exact Relation.EqvGen.refl _
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Contracting the wired bonds identifies the chain law with the path law. -/
theorem witnessChain_chainLawEight {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    {hr : r ∈ Set.Ioo (0 : ℝ) 1}
    {hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1} :
    chainLawEight (witnessChain r q cfg hr hp) =
      spokePathLaw r q cfg := by
  let C := witnessChain r q cfg hr hp
  funext π
  rw [chainLawEight, lawMap_apply, spokePathLaw, Network.termLaw]
  have hmap_eq : ∑ σ : Setoid (Bool ⊕ Fin 6),
      (if σ.map terminalEquiv = π then C.chainLaw σ else 0) =
      bernProb C.toBias
        {ω : C.Edge → Bool | (C.toNetwork.termPartition C.termMap ω).map terminalEquiv = π} := by
    rw [bernProb, bernExp, ← Finset.sum_filter]
    have hsum : ∀ σ : Setoid (Bool ⊕ Fin 6),
        C.chainLaw σ = bernExp C.toBias (Set.indicator
          {ω : C.Edge → Bool | C.toNetwork.termPartition C.termMap ω = σ} 1) := fun _ => rfl
    simp_rw [hsum, bernExp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hπ : (C.toNetwork.termPartition C.termMap ω).map terminalEquiv = π
    · rw [Set.indicator_of_mem hπ, Pi.one_apply, mul_one]
      rw [Finset.sum_eq_single (C.toNetwork.termPartition C.termMap ω)]
      · simp
      · intro σ _ hne
        have : ω ∉ {ω' : C.Edge → Bool | C.toNetwork.termPartition C.termMap ω' = σ} :=
          fun h => hne h.symm
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (C.toNetwork.termPartition C.termMap ω),
            hπ⟩) hnot
    · rw [Set.indicator_of_notMem hπ, mul_zero]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hσπ : σ.map terminalEquiv = π := (Finset.mem_filter.1 hσ).2
      have hne : C.toNetwork.termPartition C.termMap ω ≠ σ := fun h => hπ (by rw [h, hσπ])
      simp [hne]
  rw [hmap_eq, bernProb, bernProb]
  have hre : bernExp C.toBias
      (Set.indicator {ω : C.Edge →
          Bool | (C.toNetwork.termPartition C.termMap ω).map terminalEquiv = π} 1) =
      bernExp (Sum.elim (spokePathBias r q cfg) (fun _ => (1 : ℝ)))
        (fun ω' => Set.indicator
          {ω : C.Edge → Bool | (C.toNetwork.termPartition C.termMap ω).map terminalEquiv = π} 1
          (ω' ∘ witnessEdgeEquiv)) := by
    have hbias : (fun a => C.toBias (witnessEdgeEquiv.symm a)) =
        Sum.elim (spokePathBias r q cfg) (fun _ => (1 : ℝ)) :=
      funext witnessChain_toBias_symm
    rw [← hbias]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using
      bernExp_comp_equiv witnessEdgeEquiv.symm C.toBias
        (fun ω' => Set.indicator
          {ω : C.Edge → Bool | (C.toNetwork.termPartition C.termMap ω).map terminalEquiv = π} 1
          (ω' ∘ witnessEdgeEquiv))
  rw [hre, bernExp_sumElim]
  refine bernExp_congr (spokePathBias r q cfg) fun ω_sp => ?_
  rw [bernExp_one]
  have hpart : (C.toNetwork.termPartition C.termMap
      (fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e))).map terminalEquiv =
      (spokePathNetwork k).termPartition (spokePathTerm k) ω_sp := by
    ext x y
    rw [Setoid.map_equiv_eq_comap_symm, Setoid.comap_rel]
    change C.toNetwork.conn (fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e))
        (C.termMap (terminalEquiv.symm x)) (C.termMap (terminalEquiv.symm y)) ↔
      (spokePathNetwork k).conn ω_sp (spokePathTerm k x) (spokePathTerm k y)
    have hcol : ∀ z : Fin 8,
        witnessCollapseVert (C.termMap (terminalEquiv.symm z)) = spokePathTerm k z := fun z => by
      unfold spokePathTerm
      cases h : terminalEquiv.symm z with
      | inl b =>
        cases b
        · simp [SerialChain.termMap, witnessCollapseVert]
        · simp only [SerialChain.termMap, witnessCollapseVert, Sum.inl.injEq, Fin.ext_iff,
            Fin.val_last]
          change (2 * k + 1) / 2 = k
          omega
      | inr p => simp [SerialChain.termMap, witnessCollapseVert]
    have hlift : ∀ z : Fin 8,
        C.toNetwork.conn (fun e => Sum.elim ω_sp (fun _ => true) (witnessEdgeEquiv e))
          (C.termMap (terminalEquiv.symm z)) (witnessLiftVert (spokePathTerm k z)) := fun z => by
      unfold spokePathTerm
      cases h : terminalEquiv.symm z with
      | inl b =>
        cases b
        · exact Relation.EqvGen.refl _
        · have hbr := witnessChain_bridge_conn (cfg := cfg) (hr := hr) (hp := hp) ω_sp (Fin.last k)
          have h1 : (⟨2 * (Fin.last k).val, by change 2 * (Fin.last k).val < 2 * k + 2; omega⟩ :
              Fin (C.len + 1)) = ⟨2 * k, by change 2 * k < 2 * k + 2; omega⟩ :=
            Fin.ext (by simp)
          have h2 : (⟨2 * (Fin.last k).val + 1,
              by change 2 * (Fin.last k).val + 1 < 2 * k + 2; omega⟩ :
              Fin (C.len + 1)) = Fin.last C.len :=
            Fin.ext (by simp [C, witnessChain])
          dsimp only at hbr
          rw [h1, h2] at hbr
          exact Relation.EqvGen.symm _ _ hbr
      | inr p => exact Relation.EqvGen.refl _
    constructor
    · intro hconn
      have hf := witnessChain_conn_forward ω_sp hconn
      rwa [hcol x, hcol y] at hf
    · intro hconn
      have hb := witnessChain_conn_backward (cfg := cfg) (hr := hr) (hp := hp) ω_sp hconn
      exact Relation.EqvGen.trans _ _ _ (hlift x)
        (Relation.EqvGen.trans _ _ _ hb (Relation.EqvGen.symm _ _ (hlift y)))
  simp [Set.indicator_apply, Function.comp_def, hpart]

end Percolation.BondChain.Spokes
