/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Monitors
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Assignments
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.Indicator

/-!
# The clean base network realizes the ruler experiment

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact correspondence with `rulerContactExp` under `baseBiasClean` -/

open scoped Classical in
private noncomputable def representative {n K : ℕ} (b : ℕ) (ω : BaseE K → Bool) :
    BaseV n K → Option ((Fin b ⊕ Fin 18) ⊕ Σ _ : Fin 18, Fin K) := fun v =>
  match v with
  | .inl m =>
      if h18 : m.val < 18 then some (.inl (.inr ⟨m.val, h18⟩))
      else if h36 : m.val < 36 then some (.inl (.inr ⟨m.val - 18, by omega⟩))
      else if h54 : m.val < 54 then some (.inl (.inr ⟨m.val - 36, by omega⟩))
      else if hout : siteMainOverhead ≤ m.val ∧ m.val - siteMainOverhead < b then
        some (.inl (.inl ⟨m.val - siteMainOverhead, hout.2⟩))
      else none
  | .inr s2 =>
      if h : ∃ u : (Σ _ : Fin 18, Fin K), u ∈ s2 ∧ ω (.site u) =
        true then some (.inr h.choose) else none

private lemma representative_of_mem {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (hK : 0 < K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω : BaseE K → Bool}
    (u : Σ _ : Fin 18, Fin K) (hσu : ω (.site u) = true) :
    let G₀ := baseNet hn thresh
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh t ht0 ht1
    let σ : ce.SiteIdx () → Bool := fun u => ω (.site u)
    let fullConn : Setoid ((Fin b ⊕ Fin 18) ⊕ ce.SiteIdx ()) :=
      siteConn (ce.fullGraph ()) (Sum.elim (fun _ => true) σ)
    ∀ v ∈ G₀.members (.site u), ∃ w, representative b ω v = some w ∧ fullConn w (.inr u) := by
  classical
  intro G₀ ce σ fullConn v hv
  let RG := rulerGraph K outPortX0 outPortY0 thresh
  have hstep : ∀ w, (ce.fullGraph ()).Adj w (.inr u) →
      Sum.elim (fun _ => true) σ w = true → fullConn w (.inr u) := fun w hadj hw =>
    Relation.EqvGen.rel w (.inr u) ⟨hadj, hw, hσu⟩
  have hport_adj : (ce.fullGraph ()).Adj (.inl (.inr u.1)) (.inr u) := by
    have hne : (Sum.inl (Sum.inr u.1) : (Fin b ⊕ Fin 18) ⊕ ce.SiteIdx ()) ≠ .inr u :=
      by simp
    exact ⟨hne, .inl rfl⟩
  cases v with
  | inl m =>
    have hmv := inl_mem_baseMembers_val hn thresh (.site u) m hv
    rcases hmv with hmB | hmA | hmC | ⟨l, hlAdj, hmO⟩
    · have h18 : m.val < 18 := by
        rw [hmB]; dsimp [coreB]; simp
      have hfin : (⟨m.val, h18⟩ : Fin 18) = u.1 := Fin.ext (by
        dsimp only; rw [hmB]; dsimp [coreB]; simp)
      refine ⟨.inl (.inr u.1), ?_, hstep _ hport_adj rfl⟩
      dsimp only [representative]; rw [dite_eq_left h18]
      exact congrArg (fun j : Fin 18 =>
        some (Sum.inl (Sum.inr j : Fin b ⊕ Fin 18))) hfin
    · have hge18 : ¬m.val < 18 := by
        rw [hmA]; dsimp [coreA]; omega
      have h36 : m.val < 36 := by
        rw [hmA]; dsimp [coreA]; simp; omega
      have hfin : (⟨m.val - 18, by omega⟩ : Fin 18) = u.1 := Fin.ext (by
        dsimp only; rw [hmA]; dsimp [coreA]; simp)
      refine ⟨.inl (.inr u.1), ?_, hstep _ hport_adj rfl⟩
      dsimp only [representative]; rw [dite_eq_right hge18, dite_eq_left h36]
      exact congrArg (fun j : Fin 18 =>
        some (Sum.inl (Sum.inr j : Fin b ⊕ Fin 18))) hfin
    · have hge18 : ¬m.val < 18 := by
        rw [hmC]; dsimp [coreC]; omega
      have hge36 : ¬m.val < 36 := by
        rw [hmC]; dsimp [coreC]; omega
      have h54 : m.val < 54 := by
        rw [hmC]; dsimp [coreC]; simp; omega
      have hfin : (⟨m.val - 36, by omega⟩ : Fin 18) = u.1 := Fin.ext (by
        dsimp only; rw [hmC]; dsimp [coreC]; simp)
      refine ⟨.inl (.inr u.1), ?_, hstep _ hport_adj rfl⟩
      dsimp only [representative]; rw [dite_eq_right hge18, dite_eq_right hge36, dite_eq_left h54]
      exact congrArg (fun j : Fin 18 =>
        some (Sum.inl (Sum.inr j : Fin b ⊕ Fin 18))) hfin
    · have hge18 : ¬m.val < 18 := by
        rw [hmO]; unfold outLabel siteMainOverhead; omega
      have hge36 : ¬m.val < 36 := by
        rw [hmO]; unfold outLabel siteMainOverhead; omega
      have hge54 : ¬m.val < 54 := by
        rw [hmO]; unfold outLabel siteMainOverhead; omega
      have hout : siteMainOverhead ≤ m.val ∧ m.val - siteMainOverhead < b := by
        rw [hmO]; unfold outLabel; exact ⟨by omega, by have := l.isLt; omega⟩
      have hfin : (⟨m.val - siteMainOverhead, hout.2⟩ : Fin b) = l := Fin.ext (by
        dsimp only; rw [hmO]; unfold outLabel; omega)
      have hl_adj : (ce.fullGraph ()).Adj (.inl (.inl l)) (.inr u) :=
        ⟨by simp, .inl hlAdj⟩
      refine ⟨.inl (.inl l), ?_, hstep _ hl_adj rfl⟩
      dsimp only [representative]; rw [dite_eq_right hge18, dite_eq_right hge36,
        dite_eq_right hge54, dite_eq_left hout]
      exact congrArg (fun j : Fin b =>
        some (Sum.inl (Sum.inl j : Fin b ⊕ Fin 18))) hfin
  | inr s2 =>
    simp only [G₀, baseNet, baseMembers, mem_union, mem_insert, mem_singleton, mem_image,
      mem_filter, mem_univ, true_and, reduceCtorEq, false_or, Sum.inr.injEq] at hv
    rcases hv with ⟨l, _, hfalse⟩ | ⟨v', hv'Adj, hs2⟩
    · cases hfalse
    · subst hs2
      have hex : ∃ w : Σ _ : Fin 18, Fin K, w ∈ s(u, v') ∧ ω (.site w) = true :=
        ⟨u, Sym2.mem_mk_left u v', hσu⟩
      refine ⟨.inr hex.choose, by dsimp only [representative]; rw [dite_eq_left hex], ?_⟩
      have hch := hex.choose_spec
      rcases Sym2.mem_iff.1 hch.1 with hEq | hEq
      · rw [hEq]; exact fullConn.refl' _
      · rw [hEq]
        have hadj : (ce.fullGraph ()).Adj (.inr v') (.inr u) :=
          ⟨fun h => RG.ne_of_adj hv'Adj (congrArg Sum.inr (Sum.inr.inj h)).symm,
            .inl ((RG.adj_comm _ _).1 hv'Adj)⟩
        exact hstep (.inr v') hadj (hEq ▸ hch.2)

private lemma clean_embedding_iff {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (hK : 0 < K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω : BaseE K → Bool}
    (hclean : ω .switch = false ∧ (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false) :
    let G₀ := baseNet hn thresh
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh t ht0 ht1
    let σ : ce.SiteIdx () → Bool := fun u => ω (.site u)
    let y := ce.obs () σ
    let emb : Fin b ⊕ Fin 18 → BaseV n K
      | .inl l => .inl ⟨outLabel l.val, outLabel_lt l.isLt hn⟩
      | .inr i => .inl ⟨coreB (port18Equiv.symm i),
          (coreB_lt _).trans (by unfold siteMainOverhead at hn; omega)⟩
    ∀ x₁ x₂ : Fin b ⊕ Fin 18, G₀.conn ω (emb x₁) (emb x₂) ↔ y.2 x₁ x₂ := by
  classical
  intro G₀ ce σ y emb
  let RG := rulerGraph K outPortX0 outPortY0 thresh
  let fullConn : Setoid ((Fin b ⊕ Fin 18) ⊕ ce.SiteIdx ()) :=
    siteConn (ce.fullGraph ()) (Sum.elim (fun _ => true) σ)
  intro x₁ x₂
  constructor
  · intro hc
    -- Map each `BaseV n K` to an optional vertex in `fullGraph`
    let rep := @representative n K b ω
    let R : Setoid (BaseV n K) :=
      { r := fun v₁ v₂ => match rep v₁, rep v₂ with
          | some w₁, some w₂ => fullConn w₁ w₂
          | none, none => True
          | _, _ => False
        iseqv :=
          { refl := fun v => by cases rep v <;> [trivial; exact fullConn.refl' _]
            symm := fun {v₁ v₂} h => by
              cases h1 : rep v₁ <;> cases h2 : rep v₂ <;> rw [h1, h2] at h
              · trivial
              · exact h.elim
              · exact h.elim
              · exact fullConn.symm' h
            trans := fun {v₁ v₂ v₃} h12 h23 => by
              cases hr1 : rep v₁ <;> cases hr2 : rep v₂ <;> cases hr3 : rep v₃ <;>
                rw [hr1, hr2] at h12 <;> rw [hr2, hr3] at h23
              · trivial
              · exact h23.elim
              · exact h12.elim
              · exact h12.elim
              · exact h12.elim
              · exact h23.elim
              · exact h23.elim
              · exact fullConn.trans' h12 h23 } }
    have hle : G₀.conn ω ≤ R := Setoid.eqvGen_le fun v₁ v₂ ⟨e, he, hv₁, hv₂⟩ => by
      cases e with
      | switch => rw [hclean.1] at he; exact absurd he Bool.false_ne_true
      | monPort p => rw [hclean.2.1 p] at he; exact absurd he Bool.false_ne_true
      | monSwitch => rw [hclean.2.2] at he; exact absurd he Bool.false_ne_true
      | scalar k =>
        have hnone : ∀ v ∈ G₀.members (.scalar k), rep v = none := fun v hv => by
          simp only [G₀, baseNet, baseMembers, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · have h1 := core_lt_scalarRoot 53 (by unfold siteMainCoreCount; omega)
            have h2 := scalarBase_add_leaves_lt_overhead
            dsimp only [rep, representative]
            split_ifs with c1 c2 c3 c4
            · change scalarRoot < 18 at c1; omega
            · change scalarRoot < 36 at c2; omega
            · change scalarRoot < 54 at c3; omega
            · change siteMainOverhead ≤ scalarRoot ∧ _ at c4; unfold scalarRoot at c4; omega
            · rfl
          · have h1 := core_lt_scalarRoot 53 (by unfold siteMainCoreCount; omega)
            have h2 := scalarLeaf_lt_overhead_of_lt_used k.isLt
            dsimp only [rep, representative]
            split_ifs with c1 c2 c3 c4
            · change scalarLeaf k.val < 18 at c1; unfold scalarLeaf scalarRoot at *; omega
            · change scalarLeaf k.val < 36 at c2; unfold scalarLeaf scalarRoot at *; omega
            · change scalarLeaf k.val < 54 at c3; unfold scalarLeaf scalarRoot at *; omega
            · change siteMainOverhead ≤ scalarLeaf k.val ∧ _ at c4
              unfold scalarLeaf scalarRoot at *; omega
            · rfl
        change match rep v₁, rep v₂ with
          | some w₁, some w₂ => fullConn w₁ w₂
          | none, none => True
          | _, _ => False
        rw [hnone v₁ hv₁, hnone v₂ hv₂]
        trivial
      | site u =>
        have hσu : σ u = true := he
        have hmem_rep := representative_of_mem hn thresh hK ht0 ht1 u hσu
        obtain ⟨w₁, hw₁, hc₁⟩ := hmem_rep v₁ hv₁
        obtain ⟨w₂, hw₂, hc₂⟩ := hmem_rep v₂ hv₂
        change match rep v₁, rep v₂ with
          | some w₁, some w₂ => fullConn w₁ w₂
          | none, none => True
          | _, _ => False
        rw [show rep v₁ = _ from hw₁, show rep v₂ = _ from hw₂]
        exact fullConn.trans' hc₁ (fullConn.symm' hc₂)
    have hrep_emb : ∀ x : Fin b ⊕ Fin 18, rep (emb x) = some (.inl x) := fun x => by
      cases x with
      | inl l =>
        have hge18 : ¬outLabel l.val < 18 := by unfold outLabel siteMainOverhead; omega
        have hge36 : ¬outLabel l.val < 36 := by unfold outLabel siteMainOverhead; omega
        have hge54 : ¬outLabel l.val < 54 := by unfold outLabel siteMainOverhead; omega
        have hout : siteMainOverhead ≤ outLabel l.val ∧
            outLabel l.val - siteMainOverhead < b := by
          unfold outLabel; exact ⟨by omega, by have := l.isLt; omega⟩
        have hfin : (⟨outLabel l.val - siteMainOverhead, hout.2⟩ : Fin b) = l := Fin.ext (by
          dsimp only; unfold outLabel; omega)
        dsimp only [emb, rep, representative]; rw [dite_eq_right hge18, dite_eq_right hge36,
          dite_eq_right hge54, dite_eq_left hout]
        exact congrArg (fun j : Fin b => some (Sum.inl (Sum.inl j : Fin b ⊕ Fin 18))) hfin
      | inr i =>
        have h18 : coreB (port18Equiv.symm i) < 18 := by dsimp [coreB]; simp
        have hfin : (⟨coreB (port18Equiv.symm i), h18⟩ : Fin 18) = i := Fin.ext (by
          dsimp only [coreB]; simp)
        dsimp only [emb, rep, representative]; rw [dite_eq_left h18]
        exact congrArg (fun j : Fin 18 => some (Sum.inl (Sum.inr j : Fin b ⊕ Fin 18))) hfin
    have hR := hle hc
    change match rep (emb x₁), rep (emb x₂) with
      | some w₁, some w₂ => fullConn w₁ w₂
      | none, none => True
      | _, _ => False at hR
    rw [hrep_emb x₁, hrep_emb x₂] at hR
    exact hR
  · intro hc
    let lift : (Fin b ⊕ Fin 18) ⊕ ce.SiteIdx () → BaseV n K
      | .inl x => emb x
      | .inr u => emb (.inr u.1)
    have hlift : fullConn ≤ (G₀.conn ω).comap lift :=
      Setoid.eqvGen_le fun w₁ w₂ ⟨hadj, hw₁, hw₂⟩ => by
        have hdir : ∀ (a₁ a₂ : (Fin b ⊕ Fin 18) ⊕ ce.SiteIdx ()),
            (match a₁, a₂ with
              | .inl (.inl l₁), .inl (.inl l₂) => (ce.graph ()).Adj (.inl l₁) (.inl l₂)
              | .inl (.inl l), .inr s => (ce.graph ()).Adj (.inl l) (.inr s)
              | .inl (.inr i), .inr s => s.1 = i
              | .inr s₁, .inr s₂ => (ce.graph ()).Adj (.inr s₁) (.inr s₂)
              | _, _ => False) →
            Sum.elim (fun _ => true) σ a₁ = true →
            Sum.elim (fun _ => true) σ a₂ = true →
            G₀.conn ω (lift a₁) (lift a₂) := by
          intro a₁ a₂ hrel ha₁ ha₂
          rcases a₁ with (l₁ | i₁) | u₁ <;> rcases a₂ with (l₂ | i₂) | u₂
          · exfalso; rcases hrel.2 with h | h <;> exact h
          · exact hrel.elim
          · have he : ω (.site u₂) = true := ha₂
            have hm1 : lift (.inl (.inl l₁)) ∈ G₀.members (.site u₂) := by
              simp only [lift, emb, G₀, baseNet, baseMembers, mem_union, mem_image, mem_filter,
                mem_univ, true_and]
              exact .inl (.inr ⟨l₁, hrel, rfl⟩)
            have hm2 : lift (.inr u₂) ∈ G₀.members (.site u₂) := by
              simp [lift, emb, G₀, baseNet, baseMembers]
            exact Network.conn_of_mem_members he hm1 hm2
          · exact hrel.elim
          · exact hrel.elim
          · dsimp only [lift]; rw [hrel]
          · exact hrel.elim
          · exact hrel.elim
          · have he1 : ω (.site u₁) = true := ha₁
            have he2 : ω (.site u₂) = true := ha₂
            have hm1a : lift (.inr u₁) ∈ G₀.members (.site u₁) := by
              simp [lift, emb, G₀, baseNet, baseMembers]
            have hm1b : (Sum.inr s(u₁, u₂) : BaseV n K) ∈ G₀.members (.site u₁) := by
              simp only [G₀, baseNet, baseMembers, mem_union, mem_image, mem_filter, mem_univ,
                true_and]
              exact .inr ⟨u₂, hrel, rfl⟩
            have hm2a : (Sum.inr s(u₁, u₂) : BaseV n K) ∈ G₀.members (.site u₂) := by
              simp only [G₀, baseNet, baseMembers, mem_union, mem_image, mem_filter, mem_univ,
                true_and]
              exact .inr ⟨u₁, (RG.adj_comm _ _).1 hrel, congrArg Sum.inr Sym2.eq_swap⟩
            have hm2b : lift (.inr u₂) ∈ G₀.members (.site u₂) := by
              simp [lift, emb, G₀, baseNet, baseMembers]
            exact (G₀.conn ω).trans' (Network.conn_of_mem_members he1 hm1a hm1b)
              (Network.conn_of_mem_members he2 hm2a hm2b)
        rcases hadj.2 with hr | hr
        · rcases w₁ with (l₁ | i₁) | u₁ <;> rcases w₂ with (l₂ | i₂) | u₂ <;>
            exact hdir _ _ hr hw₁ hw₂
        · rcases w₁ with (l₁ | i₁) | u₁ <;> rcases w₂ with (l₂ | i₂) | u₂ <;>
            exact (G₀.conn ω).symm' (hdir _ _ hr hw₂ hw₁)
    exact hlift hc

/-- Under a switch- and monitor-free configuration `ω`, `baseNet` agrees identically with
`rulerContactExp` on port activities, inter-port / output connectivity, and has zero anchor leak. -/
private lemma baseNet_clean_conn_iff {n b K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (hK : 0 < K) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {ω : BaseE K → Bool}
    (hclean : ω .switch = false ∧ (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false) :
    let G₀ := baseNet hn thresh
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh t ht0 ht1
    let σ : ce.SiteIdx () → Bool := fun u => ω (.site u)
    let y := ce.obs () σ
    let hn_ov : siteMainOverhead ≤ n := by omega
    NoAnchorLeak hn_ov ((G₀.conn ω).comap fun v : coreV n => .inl v.val) ∧
    (∀ p : Port18, ∀ v : Fin n,
      v.val ≠ coreB p → v.val ≠ coreA p →
      (G₀.conn ω (.inl ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩)
        (.inl v) ↔
       G₀.conn ω (.inl ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩)
         (.inl v))) ∧
    (∀ role : Port18 → PortRole,
      roleMatchesCut hn_ov role ((G₀.conn ω).comap fun v : coreV n => .inl v.val) ↔
        obsMatchesRole role y) ∧
    (∀ (p : Port18) (l : Fin b),
      G₀.conn ω (.inl ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩)
        (.inl ⟨outLabel l.val, outLabel_lt l.isLt hn⟩) ↔
      y.1 (port18Equiv p) = true ∧ y.2 (.inl l) (.inr (port18Equiv p))) := by
  classical
  dsimp only
  set G₀ := baseNet hn thresh
  let ce := rulerContactExp K hK outPortX0 outPortY0 thresh t ht0 ht1
  let σ : ce.SiteIdx () → Bool := fun u => ω (.site u)
  let y := ce.obs () σ
  have hn_ov : siteMainOverhead ≤ n := by omega
  -- Helper: active port iff `y.1 = true`
  have hact : ∀ p : Port18,
      (G₀.conn ω (.inl (coreBInV hn_ov p).val) (.inl (coreAInV hn_ov p).val)) ↔
        y.1 (port18Equiv p) = true := fun p => by
    have h := (port_active_of_noMon hn thresh hclean.2 p).1
    change G₀.conn ω (.inl (coreBInV hn_ov p).val) (.inl (coreAInV hn_ov p).val) ↔
      decide (∃ c : Fin K, σ ⟨port18Equiv p, c⟩ = true) = true
    rw [decide_eq_true_iff]
    exact h
  -- Helper: `A_p` is isolated when port `p` is inactive
  have ha_iso : ∀ p : Port18, (∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false) →
      ∀ v : BaseV n K,
        G₀.conn ω (.inl ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩) v →
        v = .inl ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩ := by
    intro p hall v hcv
    set aP : BaseV n K := .inl ⟨coreA p, (coreA_lt p).trans
        (by unfold siteMainOverhead at hn; omega)⟩
    let R : Setoid (BaseV n K) := Setoid.ker fun z => decide (z = aP)
    have hno : ∀ e : BaseE K, ω e = true → aP ∈ G₀.members e → False := fun e he hm => by
      have hv := inl_mem_baseMembers_val hn thresh e _ hm
      have hltp := (port18Equiv p).isLt
      cases e with
      | switch => rw [hclean.1] at he; exact Bool.false_ne_true he
      | monPort p' => rw [hclean.2.1 p'] at he; exact Bool.false_ne_true he
      | monSwitch => rw [hclean.2.2] at he; exact Bool.false_ne_true he
      | site u =>
        rcases hv with h1 | h1 | h1 | ⟨l, _, h1⟩
        · have := coreB_lt (port18Equiv.symm u.1); dsimp [aP, coreA] at h1; omega
        · have hu1 : u.1 = port18Equiv p := Fin.ext (by
            dsimp [aP, coreA] at h1; rw [Equiv.apply_symm_apply] at h1; omega)
          have hfalse : ω (.site u) = false := by
            rcases u with ⟨i, c⟩; dsimp at hu1; subst hu1; exact hall c
          rw [hfalse] at he; exact Bool.false_ne_true he
        · have := (port18Equiv (port18Equiv.symm u.1)).isLt; dsimp [aP, coreA, coreC] at h1; omega
        · dsimp [aP, coreA, outLabel, siteMainOverhead] at h1; omega
      | scalar k =>
        rcases hv with h1 | h1
        · have := coreA_lt_scalarRoot p; dsimp [aP] at h1; omega
        · have := coreA_lt_scalarRoot p; dsimp [aP] at h1; unfold scalarLeaf scalarRoot at *; omega
    have hle : G₀.conn ω ≤ R := Setoid.eqvGen_le fun a' b' ⟨e, he, ha', hb'⟩ => by
      have hna : a' ≠ aP := fun h => hno e he (h ▸ ha')
      have hnb : b' ≠ aP := fun h => hno e he (h ▸ hb')
      change decide (a' = aP) = decide (b' = aP); simp [hna, hnb]
    have hR := hle hcv
    change decide (aP = aP) = decide (v = aP) at hR
    simpa using hR.symm
  -- Core bijection between `G₀.conn ω` on `{B_p, outLabel l}` and `y.2`
  let emb : Fin b ⊕ Fin 18 → BaseV n K
    | .inl l => .inl ⟨outLabel l.val, outLabel_lt l.isLt hn⟩
    | .inr i => .inl ⟨coreB (port18Equiv.symm i),
        (coreB_lt _).trans (by unfold siteMainOverhead at hn; omega)⟩
  have hconn_iff : ∀ x₁ x₂ : Fin b ⊕ Fin 18,
      G₀.conn ω (emb x₁) (emb x₂) ↔ y.2 x₁ x₂ :=
    clean_embedding_iff hn thresh hK ht0 ht1 hclean
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: `NoAnchorLeak`
    intro x hinact y hyx
    have hall : ∀ c : Fin K, ω (.site ⟨port18Equiv x, c⟩) = false := by
      by_contra h
      push Not at h
      obtain ⟨c, hc⟩ := h
      exact hinact ((port_active_of_noMon hn thresh hclean.2 x).1.2 ⟨c,
        Bool.eq_true_of_not_eq_false hc⟩)
    have hb_iso := (port_active_of_noMon hn thresh hclean.2 x).2.2.2 hall
    have ha_iso_x := ha_iso x hall
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
    · have := hb_iso (.inl (coreBInV hn_ov y).val) hc
      have hval := congrArg Fin.val (Sum.inl.inj this)
      dsimp [coreBInV, coreB] at hval
      exact hyx (port18Equiv.injective (Fin.ext hval))
    · have := hb_iso (.inl (coreAInV hn_ov y).val) hc
      have hval := congrArg Fin.val (Sum.inl.inj this)
      have := (port18Equiv x).isLt
      dsimp [coreBInV, coreAInV, coreB, coreA] at hval; omega
    · have := ha_iso_x (.inl (coreBInV hn_ov y).val) hc
      have hval := congrArg Fin.val (Sum.inl.inj this)
      have := (port18Equiv y).isLt
      dsimp [coreBInV, coreAInV, coreB, coreA] at hval; omega
    · have := ha_iso_x (.inl (coreAInV hn_ov y).val) hc
      have hval := congrArg Fin.val (Sum.inl.inj this)
      dsimp [coreAInV, coreA] at hval
      exact hyx (port18Equiv.injective (Fin.ext (by omega)))
  · -- Conjunct 2: `conn A_p v ↔ conn B_p v` for `v ≠ B_p, A_p`
    intro p v hvB hvA
    by_cases hex : ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true
    · have hBA := (port_active_of_noMon hn thresh hclean.2 p).1.2 hex
      exact ⟨fun h => (G₀.conn ω).trans' hBA h, fun h => (G₀.conn ω).trans' ((G₀.conn
        ω).symm' hBA) h⟩
    · push Not at hex
      have hall : ∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false :=
        fun c => Bool.eq_false_iff.2 (hex c)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have heq := ha_iso p hall (.inl v) h
        exact absurd (congrArg Fin.val (Sum.inl.inj heq)) hvA
      · have heq := (port_active_of_noMon hn thresh hclean.2 p).2.2.2 hall (.inl v) h
        exact absurd (congrArg Fin.val (Sum.inl.inj heq)) hvB
  · -- Conjunct 3: `roleMatchesCut ↔ obsMatchesRole`
    intro role
    have hBconn : ∀ x y' : Port18,
        ((G₀.conn ω).comap fun v : coreV n => .inl v.val) (coreBInV hn_ov x) (coreBInV hn_ov y') ↔
          y.2 (.inr (port18Equiv x)) (.inr (port18Equiv y')) := fun x y' => by
      have h := hconn_iff (.inr (port18Equiv x)) (.inr (port18Equiv y'))
      simpa [emb, coreBInV] using h
    unfold roleMatchesCut obsMatchesRole portActiveInV
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun x hx => (hact x).1 (h1 x hx),
        fun x hx => Bool.eq_false_iff.2 fun ht => h2 x hx ((hact x).2 ht),
        fun x y' hx hy hc => h3 x y' hx hy ((hBconn x y').2 hc)⟩,
      fun ⟨h1, h2, h3⟩ => ⟨fun x hx => (hact x).2 (h1 x hx),
        fun x hx ha => by
          have := (hact x).1 ha; rw [h2 x hx] at this; exact Bool.false_ne_true this,
        fun x y' hx hy hc => h3 x y' hx hy ((hBconn x y').1 hc)⟩⟩
  · -- A mark reaches an output exactly on an active hit.
    intro p l
    have hbo := hconn_iff (.inl l) (.inr (port18Equiv p))
    simp only [emb, Equiv.symm_apply_apply] at hbo
    constructor
    · intro hc
      have hact_p : y.1 (port18Equiv p) = true := by
        by_contra h0
        have hall : ∀ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = false := fun c => by
          by_contra hc'
          have : y.1 (port18Equiv p) = true := by
            change decide (∃ c' : Fin K, ω (.site ⟨port18Equiv p, c'⟩) = true) = true
            exact decide_eq_true ⟨c, Bool.eq_true_of_not_eq_false hc'⟩
          exact h0 this
        have heq := (port_active_of_noMon hn thresh hclean.2 p).2.2.2 hall _ hc
        have hval := congrArg Fin.val (Sum.inl.inj heq)
        have := coreB_lt p; dsimp only at hval; unfold outLabel siteMainOverhead at hval; omega
      exact ⟨hact_p, hbo.1 ((G₀.conn ω).symm' hc)⟩
    · intro ⟨_, hc⟩
      exact (G₀.conn ω).symm' (hbo.2 hc)

/-- Marginalization of a function of `.site` coordinates under `baseBiasClean`. -/
private lemma bernExp_baseBiasClean_sites (g : ℕ) (H : ℤ) (K : ℕ) (x : ℝ)
    (F : ((Σ _i : Fin 18, Fin K) → Bool) → ℝ) :
    bernExp (baseBiasClean g H K x) (fun ω => F (fun u => ω (.site u))) =
      bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K ((exactA g H ((K : ℝ)⁻¹) x)
        ^ 2)) F := by
  let : DecidableEq (Unit ⊕ Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars) := Classical.decEq _
  set pC := baseBiasClean g H K x
  let e : (Σ _i : Fin 18, Fin K) ⊕ (Unit ⊕ Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars) ≃ BaseE K :=
    { toFun
        | .inl u => .site u
        | .inr (.inl ()) => .switch
        | .inr (.inr (.inl p)) => .monPort p
        | .inr (.inr (.inr (.inl ()))) => .monSwitch
        | .inr (.inr (.inr (.inr k))) => .scalar k
      invFun
        | .site u => .inl u
        | .switch => .inr (.inl ())
        | .monPort p => .inr (.inr (.inl p))
        | .monSwitch => .inr (.inr (.inr (.inl ())))
        | .scalar k => .inr (.inr (.inr (.inr k)))
      left_inv := fun y => by rcases y with u | (⟨⟩ | p | ⟨⟩ | k) <;> rfl
      right_inv := fun y => by cases y <;> rfl }
  have h1 : bernExp pC (fun ω => F (fun u => ω (.site u))) =
      bernExp (pC ∘ e) (fun τ => F (fun u => τ (.inl u))) :=
    bernExp_comp_equiv e pC (fun τ => F (fun u => τ (.inl u)))
  set rS : ℝ := SiteRegister.siteProb K ((exactA g H ((K : ℝ)⁻¹) x) ^ 2)
  have hp_split : pC ∘ e =
      Sum.elim (fun _ : Σ _i : Fin 18, Fin K => rS)
        (fun r : Unit ⊕ Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars => pC (e (.inr r))) :=
    funext fun z => by rcases z with u | (⟨⟩ | p | ⟨⟩ | k) <;> rfl
  rw [h1, hp_split]
  exact bernExp_comp_inl (p := fun _ : Σ _i : Fin 18, Fin K => rS)
    (q := fun r : Unit ⊕ Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars => pC (e (.inr r))) F

/-- Exact ruler-experiment correspondence for `baseNet` under `baseBiasClean`:
zero anchor leak, exact port reverse-equality, exact cut probabilities for all `1036` assignments
(including `tripleSepOmit - tripleSepOff`), and `34 * a ^ 4` output hit accuracy. -/
theorem baseNet_clean_ruler_eq {n b g K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let hn_ov : siteMainOverhead ≤ n := by omega
    let μC := (baseNet hn thresh).termLaw baseEmb (baseBiasClean g H K x)
    let a := exactA g H ((K : ℝ)⁻¹) x
    have ha0 : 0 < a := by
      unfold a exactA
      have _hH' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
      have _hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      positivity
    have ha_sm : a ≤ 1 / 1000000 :=
      exactA_le_small hg hH ⟨inv_nonneg.2 (Nat.cast_nonneg K),
        inv_le_one_of_one_le₀ (by exact_mod_cast hK)⟩ ⟨hx0.le, hx1⟩
    have ht1 : a ^ 2 < 1 := by nlinarith only [ha0, ha_sm]
    let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2) (sq_pos_of_pos ha0) ht1
    lawProb μC {π | ¬NoAnchorLeak hn_ov (π.comap Subtype.val)} = 0 ∧
    (∀ p : Port18, ∀ v : Fin n, v.val ≠ coreB p → v.val ≠ coreA p →
      connProb μC ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩ v =
      connProb μC ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩ v) ∧
    (∀ id : AssignId, (∀ g' t, id ≠ .tripleSepOmit g' t) → (∀ g' t, id ≠ .tripleSepOff g' t) →
      lawProb μC {π | roleMatchesCut hn_ov (assignRole id) (π.comap Subtype.val)} =
        (a ^ 2) ^ assignViewCard id * (1 - a ^ 2) ^ (18 - assignViewCard id) *
          cutProb ce (assignCut id)) ∧
    (∀ (g' : Fin 3) (t : Fin 20),
      lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOmit g' t)) (π.comap
        Subtype.val)} -
      lawProb μC {π | roleMatchesCut hn_ov (assignRole (.tripleSepOff g' t)) (π.comap
        Subtype.val)} =
        (a ^ 2) ^ 3 * (1 - a ^ 2) ^ 15 * cutProb ce (assignCut (.tripleSepOmit g' t))) ∧
    (∀ (p : Port18) (l : Fin b),
      |connProb μC ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
          ⟨outLabel l.val, outLabel_lt l.isLt hn⟩ - a ^ 2 * outputHit ce l p| ≤ 34 * a ^ 4) := by
  classical
  dsimp only
  have hn_ov : siteMainOverhead ≤ n := by omega
  set G₀ := baseNet hn thresh
  set pC := baseBiasClean g H K x
  set a := exactA g H ((K : ℝ)⁻¹) x
  have ha0 : 0 < a := by
    unfold a exactA
    have hH' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hK' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    positivity
  have ha_sm : a ≤ 1 / 1000000 :=
    exactA_le_small hg hH ⟨inv_nonneg.2 (Nat.cast_nonneg K),
      inv_le_one_of_one_le₀ (by exact_mod_cast hK)⟩ ⟨hx0.le, hx1⟩
  have ht1 : a ^ 2 < 1 := by nlinarith only [ha0, ha_sm]
  let ce := rulerContactExp K hK outPortX0 outPortY0 thresh (a ^ 2) (sq_pos_of_pos ha0) ht1
  have hclean_of_zero : ∀ ω : BaseE K → Bool, (∀ e, pC e = 0 → ω e = false) →
      ω .switch = false ∧ (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false := fun ω h0 =>
    ⟨h0 .switch rfl, fun p => h0 (.monPort p) rfl, h0 .monSwitch rfl⟩
  have hce_exp : ∀ φ : PortObs 18 (Fin b) → ℝ,
      bernExp pC (fun ω => φ (ce.obs () (fun u => ω (.site u)))) = ce.exp φ := fun φ => by
    refine (bernExp_baseBiasClean_sites g H K x (fun σ => φ (ce.obs () σ))).trans ?_
    change bernExp (ce.siteBias ()) (fun σ => φ (ce.obs () σ)) =
      ∑ z : Unit, (1 : ℝ) * bernExp (ce.siteBias z) (fun σ => φ (ce.obs z σ))
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `lawProb μC {¬NoAnchorLeak} = 0`
    rw [lawProb_termLaw, bernProb_def]
    refine (bernExp_congr_of_pinned (p := pC) (g := fun _ => (0 : ℝ)) fun ω h0 _ => ?_).trans
      (bernExp_const _ 0)
    have hno := (baseNet_clean_conn_iff hn thresh hK (sq_pos_of_pos ha0) ht1
      (hclean_of_zero ω h0)).1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    exact ite_eq_right (not_not.2 hno)
  · -- 2. `connProb μC A_p v = connProb μC B_p v`
    intro p v hvB hvA
    rw [connProb_termLaw, connProb_termLaw, bernProb_def, bernProb_def]
    refine bernExp_congr_of_pinned fun ω h0 _ => ?_
    have hiff := (baseNet_clean_conn_iff hn thresh hK (sq_pos_of_pos ha0) ht1
      (hclean_of_zero ω h0)).2.1 p v hvB hvA
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb]
    by_cases h : G₀.conn ω (.inl ⟨coreB p, (coreB_lt p).trans
      (by unfold siteMainOverhead at hn; omega)⟩) (.inl v)
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  · -- 3. Standard cuts
    intro id h1 h2
    rw [lawProb_termLaw, bernProb_def]
    let φ : PortObs 18 (Fin b) → ℝ := fun y =>
      @ite ℝ (y.1 = (fun i => decide (i ∈ (assignCut id).viewFin)) ∧ (assignCut id).holds y)
        (Classical.propDecidable _) 1 0
    refine (bernExp_congr_of_pinned (p := pC)
      (g := fun ω => φ (ce.obs () (fun u => ω (.site u)))) fun ω h0 _ => ?_).trans ?_
    · have hrole := (baseNet_clean_conn_iff hn thresh hK (sq_pos_of_pos ha0) ht1
        (hclean_of_zero ω h0)).2.2.1 (assignRole id)
      have hstd := obsMatchesRole_std_iff (L := Fin b) h1 h2 (ce.obs () (fun u => ω (.site u)))
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, φ]
      change (if roleMatchesCut hn_ov (assignRole id)
          ((G₀.conn ω).comap fun v : coreV n => .inl v.val) then (1 : ℝ) else 0) = _
      by_cases hc : (ce.obs () (fun u => ω (.site u))).1 =
          (fun i => decide (i ∈ (assignCut id).viewFin)) ∧
          (assignCut id).holds (ce.obs () (fun u => ω (.site u)))
      · rw [ite_eq_left (hrole.2 (hstd.2 hc)), ite_eq_left hc]
      · rw [ite_eq_right (fun hm => hc (hstd.1 (hrole.1 hm))), ite_eq_right hc]
    · rw [hce_exp φ, ce_exp_cut_eq ha0 ce (assignCut id), assignCut_view_card]
  · -- 4. `tripleSepOmit - tripleSepOff`
    intro g' t
    rw [lawProb_termLaw, lawProb_termLaw, bernProb_def, bernProb_def, ← bernExp_sub]
    let φ : PortObs 18 (Fin b) → ℝ := fun y =>
      @ite ℝ (y.1 = (fun i => decide (i ∈ (assignCut (.tripleSepOmit g' t)).viewFin)) ∧
        (assignCut (.tripleSepOmit g' t)).holds y) (Classical.propDecidable _) 1 0
    refine (bernExp_congr_of_pinned (p := pC)
      (g := fun ω => φ (ce.obs () (fun u => ω (.site u)))) fun ω h0 _ => ?_).trans ?_
    · have hcl := (baseNet_clean_conn_iff hn thresh hK (sq_pos_of_pos ha0) ht1
        (hclean_of_zero ω h0)).2.2.1
      have hsub := obsMatchesRole_tripleSep_sub (L := Fin b) g' t (ce.obs () (fun u => ω (.site u)))
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, φ]
      have ho : (if roleMatchesCut hn_ov (assignRole (.tripleSepOmit g' t))
            ((G₀.termPartition baseEmb ω).comap Subtype.val) then (1 : ℝ) else 0) =
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOmit g' t))
            (ce.obs () (fun u => ω (.site u)))) (Classical.propDecidable _) 1 0 := by
        change (if roleMatchesCut hn_ov (assignRole (.tripleSepOmit g' t))
            ((G₀.conn ω).comap fun v : coreV n => .inl v.val) then (1 : ℝ) else 0) = _
        by_cases hm : obsMatchesRole (assignRole (.tripleSepOmit g' t))
            (ce.obs () (fun u => ω (.site u)))
        · rw [ite_eq_left ((hcl _).2 hm), ite_eq_left hm]
        · rw [ite_eq_right (fun h => hm ((hcl _).1 h)), ite_eq_right hm]
      have hf : (if roleMatchesCut hn_ov (assignRole (.tripleSepOff g' t))
            ((G₀.termPartition baseEmb ω).comap Subtype.val) then (1 : ℝ) else 0) =
          @ite ℝ (obsMatchesRole (assignRole (.tripleSepOff g' t))
            (ce.obs () (fun u => ω (.site u)))) (Classical.propDecidable _) 1 0 := by
        change (if roleMatchesCut hn_ov (assignRole (.tripleSepOff g' t))
            ((G₀.conn ω).comap fun v : coreV n => .inl v.val) then (1 : ℝ) else 0) = _
        by_cases hm : obsMatchesRole (assignRole (.tripleSepOff g' t))
            (ce.obs () (fun u => ω (.site u)))
        · rw [ite_eq_left ((hcl _).2 hm), ite_eq_left hm]
        · rw [ite_eq_right (fun h => hm ((hcl _).1 h)), ite_eq_right hm]
      rw [ho, hf, hsub]
    · rw [hce_exp φ, ce_exp_cut_eq ha0 ce (assignCut (.tripleSepOmit g' t)), assignCut_view_card]
      rfl
  · -- 5. Output hit approximation
    intro p l
    let φ : PortObs 18 (Fin b) → ℝ := fun y =>
      if y.1 (port18Equiv p) = true ∧ y.2 (.inl l) (.inr (port18Equiv p)) then 1 else 0
    have hconn_eq : connProb (G₀.termLaw baseEmb pC)
        ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
        ⟨outLabel l.val, outLabel_lt l.isLt hn⟩ = ce.exp φ := by
      rw [connProb_termLaw, bernProb_def]
      refine (bernExp_congr_of_pinned (p := pC)
        (g := fun ω => φ (ce.obs () (fun u => ω (.site u)))) fun ω h0 _ => ?_).trans (hce_exp φ)
      have hout := (baseNet_clean_conn_iff hn thresh hK (sq_pos_of_pos ha0) ht1
        (hclean_of_zero ω h0)).2.2.2 p l
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb, φ]
      by_cases h : (ce.obs () (fun u => ω (.site u))).1 (port18Equiv p) = true ∧
          (ce.obs () (fun u => ω (.site u))).2 (.inl l) (.inr (port18Equiv p))
      · rw [ite_eq_left (hout.2 h), ite_eq_left h]
      · rw [ite_eq_right (mt hout.1 h), ite_eq_right h]
    rw [hconn_eq]
    have ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹ := by nlinarith only [ha0, ha_sm]
    exact abs_ce_exp_out_sub_t_mul_outputHit_le ha0 ha2_sm ce l p

end Percolation.SiteMain
