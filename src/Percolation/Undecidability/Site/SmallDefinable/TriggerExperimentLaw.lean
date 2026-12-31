/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.TriggerExperiment
public import Percolation.Undecidability.Contact.Association
public import Percolation.Undecidability.Contact.AdjustRates

/-!
# The law of the separated experiment

See `GUIDE.md` §10. The decomposition into independent blocks preserves terminal connectivity.
Harris association for the neutral environment persists when the guard rates are adjusted.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

open scoped Classical in
/-- Forward connectivity: if two ports connect in `triggerContactExp` under `(z, σ)`, their first
terminals connect in `G.conn ω`. -/
private lemma triggerContactExp_conn_imp {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) (ω : E → Bool) (i j : Fin m) :
    let ce := triggerContactExp G t ht hp hsupp hnc
    let z : ENeut G t → Bool := fun e => ω e.val
    let σ : (Σ k : Fin m, Fin (trigNumSites G t k)) → Bool :=
      Sum.elim (fun s : Σ k, ETrig G t k => ω s.2.val)
        (fun k => actPriv G t k (ω ∘ Subtype.val)) ∘ siteSplitEquiv G t
    siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ) (.inl (.inr i)) (.inl (.inr j)) →
      G.conn ω (t (i, false)) (t (j, false)) := by
  intro ce z σ h
  let trigEquiv (k : Fin m) := Fintype.equivFin (ETrig G t k)
  let Gneut : Network V (ENeut G t) := G.comp Subtype.val
  have hσ_trig : ∀ (k : Fin m) (e : ETrig G t k), σ ⟨k, (trigEquiv k e).castSucc⟩ = ω e.val := by
    intro k e
    change Sum.elim _ _ (siteSplitEquiv G t ((siteSplitEquiv G t).symm (.inl ⟨k, e⟩))) = _
    rw [(siteSplitEquiv G t).apply_symm_apply]; rfl
  let φ : (Empty ⊕ Fin m) ⊕ (Σ k : Fin m, Fin (trigNumSites G t k)) → V :=
    Sum.elim (Sum.elim Empty.elim fun k => t (k, false)) fun u => t (u.1, false)
  have hadj_step : ∀ (a₁ a₂ : Σ k : Fin m, Fin (trigNumSites G t k)),
      σ a₁ = true → σ a₂ = true →
      (a₁.1 ≠ a₂.1 ∧ ∃ (h₁ : a₁.2.val < Fintype.card (ETrig G t a₁.1))
        (h₂ : a₂.2.val < Fintype.card (ETrig G t a₂.1)),
        ∃ u' ∈ G.members ((trigEquiv a₁.1).symm ⟨a₁.2.val, h₁⟩).val,
        ∃ v' ∈ G.members ((trigEquiv a₂.1).symm ⟨a₂.2.val, h₂⟩).val,
          neutVert G t u' ∧ neutVert G t v' ∧ Gneut.conn z u' v') →
      G.conn ω (t (a₁.1, false)) (t (a₂.1, false)) := by
    rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ hr₁ hr₂ ⟨_, h₁, h₂, u', hu', v', hv', _, _, hzc⟩
    let e₁ := (trigEquiv i₁).symm ⟨r₁.val, h₁⟩
    let e₂ := (trigEquiv i₂).symm ⟨r₂.val, h₂⟩
    have he₁ : ω e₁.val = true := by
      rw [← hσ_trig i₁ e₁]
      have hreq : (trigEquiv i₁ e₁).castSucc = r₁ := Fin.ext (by simp [e₁])
      rwa [hreq]
    have he₂ : ω e₂.val = true := by
      rw [← hσ_trig i₂ e₂]
      have hreq : (trigEquiv i₂ e₂).castSucc = r₂ := Fin.ext (by simp [e₂])
      rwa [hreq]
    have hc1 : G.conn ω (t (i₁, false)) u' :=
      Network.conn_of_mem_members he₁ e₁.property.1 hu'
    have hc2 : G.conn ω u' v' :=
      Setoid.eqvGen_le (fun _ _ ⟨e, he, hx, hy⟩ => .rel _ _ ⟨e.val, he, hx, hy⟩) hzc
    have hc3 : G.conn ω v' (t (i₂, false)) :=
      Network.conn_of_mem_members he₂ hv' e₂.property.1
    exact (G.conn ω).trans' hc1 ((G.conn ω).trans' hc2 hc3)
  have hgraph_step : ∀ (a₁ a₂ : Σ k : Fin m, Fin (trigNumSites G t k)),
      σ a₁ = true → σ a₂ = true → (ce.graph z).Adj (.inr a₁) (.inr a₂) →
      G.conn ω (t (a₁.1, false)) (t (a₂.1, false)) := by
    intro a₁ a₂ h1 h2 hadj
    obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hadj
    · exact hadj_step a₁ a₂ h1 h2 hrel
    · exact (G.conn ω).symm' (hadj_step a₂ a₁ h2 h1 hrel)
  have hle : siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ) ≤
      (G.conn ω).comap φ := by
    refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
    change G.conn ω (φ a) (φ b)
    obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hab
    · rcases a with (e | k) | s₁ <;> rcases b with (e' | k') | s₂
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e'
      · exact hrel.elim
      · dsimp only at hrel; subst hrel; exact (G.conn ω).refl' _
      · exact Empty.elim e'
      · exact hrel.elim
      · exact hgraph_step s₁ s₂ ha hb hrel
    · rcases b with (e | k) | s₁ <;> rcases a with (e' | k') | s₂
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e'
      · exact hrel.elim
      · dsimp only at hrel; subst hrel; exact (G.conn ω).refl' _
      · exact Empty.elim e'
      · exact hrel.elim
      · exact (G.conn ω).symm' (hgraph_step s₁ s₂ hb ha hrel)
  exact hle h

open scoped Classical in
/-- For every configuration `ω : E → Bool`, `triggerContactExp` produces the exact terminal
partition `G.termPartition t ω`. -/
private lemma triggerContactExp_obs_eq {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) (ω : E → Bool) :
    let ce := triggerContactExp G t ht hp hsupp hnc
    let z : ENeut G t → Bool := fun e => ω e.val
    let σ : (Σ i : Fin m, Fin (trigNumSites G t i)) → Bool :=
      Sum.elim (fun s : Σ i, ETrig G t i => ω s.2.val)
        (fun i => actPriv G t i (ω ∘ Subtype.val)) ∘ siteSplitEquiv G t
    partOfPortObs (ce.obs z σ) = G.termPartition t ω := by
  intro ce z σ
  let trigEquiv (i : Fin m) := Fintype.equivFin (ETrig G t i)
  let Gneut : Network V (ENeut G t) := G.comp Subtype.val
  have hσ_trig : ∀ (i : Fin m) (e : ETrig G t i), σ ⟨i, (trigEquiv i e).castSucc⟩ = ω e.val := by
    intro i e
    change Sum.elim _ _ (siteSplitEquiv G t ((siteSplitEquiv G t).symm (.inl ⟨i, e⟩))) = _
    rw [(siteSplitEquiv G t).apply_symm_apply]; rfl
  have hσ_last : ∀ i : Fin m, σ ⟨i, Fin.last _⟩ = actPriv G t i (ω ∘ Subtype.val) := by
    intro i
    change Sum.elim _ _ (siteSplitEquiv G t ((siteSplitEquiv G t).symm (.inr i))) = _
    rw [(siteSplitEquiv G t).apply_symm_apply]; rfl
  have hpart_obs : ce.obs z σ = portObsOfPart (G.termPartition t ω) := by
    refine Prod.ext (funext fun i => ?_) ?_
    · dsimp only [ContactExperiment.obs, portObsOfPart]
      refine decide_eq_decide.2 ?_
      change (∃ s, σ ⟨i, s⟩ = true) ↔ G.conn ω (t (i, false)) (t (i, true))
      rw [guard_iff_trigger_or_priv ht hp hsupp hnc ω i]
      constructor
      · rintro ⟨s, hs⟩
        refine Fin.lastCases ?_ (fun j hj => ?_) s hs
        · intro hlast
          rw [hσ_last i] at hlast
          exact .inr (by simpa [actPriv] using hlast)
        · have htr : σ ⟨i, (trigEquiv i ((trigEquiv i).symm j)).castSucc⟩ = true := by
            simpa using hj
          rw [hσ_trig] at htr
          exact .inl ⟨((trigEquiv i).symm j).val, ((trigEquiv i).symm j).property, htr⟩
      · rintro (⟨e, hti, heo⟩ | hpr)
        · exact ⟨(trigEquiv i ⟨e, hti⟩).castSucc, by rw [hσ_trig]; exact heo⟩
        · exact ⟨Fin.last _, by rw [hσ_last]; simpa [actPriv] using hpr⟩
    · ext x y
      rcases x with e | i; · exact Empty.elim e
      rcases y with e | j; · exact Empty.elim e
      change siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ) (.inl (.inr i))
        (.inl (.inr j)) ↔ G.conn ω (t (i, false)) (t (j, false))
      constructor
      · exact triggerContactExp_conn_imp G t ht hp hsupp hnc ω i j
      · let F : V → Set (Fin m) := fun v =>
          if h : ∃ k, privVert G t k v then
            {k' | (ce.obs z σ).2 (.inr h.choose) (.inr k')}
          else
            {k' | ∃ (k : Fin m) (e : ETrig G t k), ω e.val = true ∧
              (∃ u ∈ G.members e.val, neutVert G t u ∧ Gneut.conn z v u) ∧
              (ce.obs z σ).2 (.inr k) (.inr k')}
        have hF_priv : ∀ {k v}, privVert G t k v →
            F v = {k' | (ce.obs z σ).2 (.inr k) (.inr k')} := by
          intro k v hkv
          have hex : ∃ k', privVert G t k' v := ⟨k, hkv⟩
          have heq : hex.choose = k := privVert_disj ht hp hsupp hex.choose_spec hkv
          dsimp only [F]; rw [dite_eq_left hex, heq]
        have hF_neut : ∀ {v}, neutVert G t v →
            F v = {k' | ∃ (k : Fin m) (e : ETrig G t k), ω e.val = true ∧
              (∃ u ∈ G.members e.val, neutVert G t u ∧ Gneut.conn z v u) ∧
              (ce.obs z σ).2 (.inr k) (.inr k')} := by
          intro v hnv
          have hno : ¬∃ k, privVert G t k v := fun ⟨k, b, hkb⟩ => hnv k b hkb
          dsimp only [F]; rw [dite_eq_right hno]
        have hker : G.conn ω ≤ Setoid.ker F := by
          refine Setoid.eqvGen_le fun a b ⟨e, heo, ha, hb⟩ => ?_
          change F a = F b
          by_cases htr : ∃ k, IsTrigger G t k e
          · obtain ⟨k, htk⟩ := htr
            have hF_mem : ∀ v ∈ G.members e, F v = {k' | (ce.obs z σ).2 (.inr k) (.inr k')} := by
              intro v hv
              rcases trigger_mem_priv_or_neut ht hp hsupp hnc htk hv with hkv | hnv
              · exact hF_priv hkv
              · rw [hF_neut hnv]
                ext k'
                simp only [Set.mem_ofPred_eq]
                constructor
                · rintro ⟨k₂, e₂, he₂o, ⟨u, hu, hnu, hvu⟩, hk₂k'⟩
                  by_cases hkk₂ : k = k₂
                  · exact hkk₂ ▸ hk₂k'
                  · have hadj : (ce.graph z).Adj (.inr ⟨k, (trigEquiv k ⟨e, htk⟩).castSucc⟩)
                        (.inr ⟨k₂, (trigEquiv k₂ e₂).castSucc⟩) := by
                      refine (SimpleGraph.fromRel_adj ..).2 ⟨fun h => hkk₂ (congrArg Sigma.fst
                        (Sum.inr.inj h)), .inl ⟨hkk₂, (trigEquiv k ⟨e, htk⟩).isLt,
                        (trigEquiv k₂ e₂).isLt, v, ?_, u, ?_, hnv, hnu, hvu⟩⟩
                      · simpa [trigEquiv] using hv
                      · simpa [trigEquiv] using hu
                    have hs₁ : σ ⟨k, (trigEquiv k ⟨e, htk⟩).castSucc⟩ = true := by
                      rw [hσ_trig]; exact heo
                    have hs₂ : σ ⟨k₂, (trigEquiv k₂ e₂).castSucc⟩ = true := by
                      rw [hσ_trig]; exact he₂o
                    have hmark1 : siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ)
                        (.inl (.inr k)) (.inr ⟨k, (trigEquiv k ⟨e, htk⟩).castSucc⟩) :=
                      .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl, hs₁⟩
                    have hmid : siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ)
                        (.inr ⟨k, (trigEquiv k ⟨e, htk⟩).castSucc⟩)
                        (.inr ⟨k₂, (trigEquiv k₂ e₂).castSucc⟩) :=
                      .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2
                        ⟨fun h => hkk₂ (congrArg Sigma.fst (Sum.inr.inj h)), .inl hadj⟩, hs₁, hs₂⟩
                    have hmark2 : siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ)
                        (.inr ⟨k₂, (trigEquiv k₂ e₂).castSucc⟩) (.inl (.inr k₂)) :=
                      (siteConn _ _).symm'
                        (.rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl, hs₂⟩)
                    have hkk₂_conn : (ce.obs z σ).2 (.inr k) (.inr k₂) :=
                      (siteConn _ _).trans' hmark1 ((siteConn _ _).trans' hmid hmark2)
                    exact (ce.obs z σ).2.trans' hkk₂_conn hk₂k'
                · intro hkk'
                  exact ⟨k, ⟨e, htk⟩, heo, ⟨v, hv, hnv, (Gneut.conn z).refl' v⟩, hkk'⟩
            exact (hF_mem a ha).trans (hF_mem b hb).symm
          · have hnt : ∀ k, ¬IsTrigger G t k e := fun k htk => htr ⟨k, htk⟩
            have hnt_open : nonTrigConf G t e = true := nonTrigConf_eq_true_iff.2 hnt
            by_cases hpr : ∃ k, ∃ v ∈ G.members e, privVert G t k v
            · obtain ⟨k, v, hv, b', hvb'⟩ := hpr
              have ha_priv : privVert G t k a :=
                ⟨b', (G.conn _).trans' (Network.conn_of_mem_members hnt_open ha hv) hvb'⟩
              have hb_priv : privVert G t k b :=
                ⟨b', (G.conn _).trans' (Network.conn_of_mem_members hnt_open hb hv) hvb'⟩
              rw [hF_priv ha_priv, hF_priv hb_priv]
            · have hneut : ∀ v ∈ G.members e, neutVert G t v :=
                fun v hv k b' hvb' => hpr ⟨k, v, hv, b', hvb'⟩
              have hab_neut : Gneut.conn z a b :=
                Network.conn_of_mem_members (e := (⟨e, hnt, hneut⟩ : ENeut G t)) heo ha hb
              rw [hF_neut (hneut a ha), hF_neut (hneut b hb)]
              ext k'
              simp only [Set.mem_ofPred_eq]
              exact exists_congr fun k => exists_congr fun e' => and_congr_right fun _ =>
                and_congr_left fun _ => exists_congr fun u => and_congr_right fun _ =>
                  and_congr_right fun _ =>
                    ⟨fun hau => (Gneut.conn z).trans' ((Gneut.conn z).symm' hab_neut) hau,
                     fun hbu => (Gneut.conn z).trans' hab_neut hbu⟩
        intro hconn
        have hFeq : F (t (i, false)) = F (t (j, false)) := hker hconn
        rw [hF_priv ⟨false, (G.conn _).refl' _⟩, hF_priv ⟨false, (G.conn _).refl' _⟩] at hFeq
        exact hFeq.symm.subset ((ce.obs z σ).2.refl' (.inr j))
  rw [hpart_obs]
  exact partOfPortObs_portObsOfPart (termPartition_notMem_forbidden_of_fullSupport hp hsupp ω)

open scoped Classical in
/-- `pairLaw (triggerContactExp ...)` equals `G.termLaw t p`. -/
private lemma triggerContactExp_pairLaw {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) :
    pairLaw (triggerContactExp G t ht hp hsupp hnc) = G.termLaw t p := by
  let ce := triggerContactExp G t ht hp hsupp hnc
  let eEquiv := edgeSplitEquiv G t ht hp hsupp hnc
  let siteSplit := siteSplitEquiv G t
  let pNeut : ENeut G t → ℝ := fun e => p e.val
  let pTrig : (Σ i : Fin m, ETrig G t i) → ℝ := fun s => p s.2.val
  let pPrivE (i : Fin m) : EPriv G t i → ℝ := fun e => p e.val
  let pPrivAll : (Σ i : Fin m, EPriv G t i) → ℝ := fun s => p s.2.val
  funext π
  have hce_side : pairLaw ce π = bernExp pNeut fun z => bernExp pTrig fun τ =>
      bernExp (pPriv G t p) fun δ =>
        if partOfPortObs (ce.obs z (Sum.elim τ δ ∘ siteSplit)) = π then 1 else 0 := by
    dsimp only [pairLaw, ContactExperiment.exp, ContactExperiment.envExp_apply,
      ContactExperiment.condExp, ce]
    rw [bernExp]
    refine sum_congr rfl fun z _ => congrArg (bernWeight pNeut z * ·) ?_
    have hcomp := bernExp_comp_equiv siteSplit.symm (ce.siteBias z)
      (fun x => if partOfPortObs (ce.obs z (x ∘ siteSplit)) = π then (1 : ℝ) else 0)
    have hlhs : bernExp (ce.siteBias z) (fun σ =>
        if partOfPortObs (ce.obs z σ) = π then (1 : ℝ) else 0) =
        bernExp (ce.siteBias z) fun σ =>
          if partOfPortObs (ce.obs z ((fun a => σ (siteSplit.symm a)) ∘ siteSplit)) = π
          then 1 else 0 := by
      refine bernExp_congr _ fun σ => ?_
      have hσ : (fun a => σ (siteSplit.symm a)) ∘ siteSplit = σ := funext fun u => by simp
      exact congrArg (fun τ => if partOfPortObs (ce.obs z τ) = π then (1 : ℝ) else 0) hσ.symm
    have hbias : (fun a => ce.siteBias z (siteSplit.symm a)) =
        Sum.elim pTrig (pPriv G t p) := by
      funext a
      rcases a with ⟨i, e⟩ | i
      · simp [ce, triggerContactExp, ContactExperiment.siteBias, siteSplit, siteSplitEquiv,
          trigSiteP, pTrig]
      · simp [ce, triggerContactExp, ContactExperiment.siteBias, siteSplit, siteSplitEquiv,
          trigSiteP]
    exact hlhs.trans (hcomp.trans (by rw [hbias, bernExp_sumElim]))
  have hG_side : G.termLaw t p π = bernExp pNeut fun z => bernExp pTrig fun τ =>
      bernExp (pPriv G t p) fun δ =>
        if partOfPortObs (ce.obs z (Sum.elim τ δ ∘ siteSplit)) = π then 1 else 0 := by
    rw [Network.termLaw_apply, ← bernExp_ite_one]
    have hcomp := bernExp_comp_equiv eEquiv.symm p
      (fun y => if G.termPartition t (y ∘ eEquiv) = π then (1 : ℝ) else 0)
    have hlhs : (fun ω : E → Bool =>
        if G.termPartition t ((fun a => ω (eEquiv.symm a)) ∘ eEquiv) = π then (1 : ℝ) else 0) =
        fun ω => if G.termPartition t ω = π then 1 else 0 := by
      funext ω
      have hω : (fun a => ω (eEquiv.symm a)) ∘ eEquiv = ω := funext fun e => by simp
      rw [hω]
    have hbias : (fun a => p (eEquiv.symm a)) = Sum.elim pNeut (Sum.elim pTrig pPrivAll) := by
      funext a; rcases a with e | (⟨i, e⟩ | ⟨i, e⟩) <;> rfl
    rw [hlhs, hbias, bernExp_sumElim] at hcomp
    rw [hcomp]
    refine bernExp_congr pNeut fun z => ?_
    rw [bernExp_sumElim]
    refine bernExp_congr pTrig fun τ => ?_
    let privCurry : ((Σ i : Fin m, EPriv G t i) → Bool) ≃ ((i : Fin m) → (EPriv G t i → Bool)) :=
      { toFun := fun u i e => u ⟨i, e⟩
        invFun := fun v s => v s.1 s.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [bernExp, ← Equiv.sum_comp privCurry.symm]
    have hterm : ∀ ωp : (i : Fin m) → (EPriv G t i → Bool),
        bernWeight pPrivAll (privCurry.symm ωp) *
            (if G.termPartition t (Sum.elim z (Sum.elim τ (privCurry.symm ωp)) ∘ eEquiv) = π
            then (1 : ℝ) else 0) =
          (∏ i, bernWeight (pPrivE i) (ωp i)) *
            (if partOfPortObs
                (ce.obs z (Sum.elim τ (fun i => actPriv G t i (ωp i)) ∘ siteSplit)) = π
            then 1 else 0) := fun ωp => by
      congr 1
      · rw [bernWeight, Fintype.prod_sigma]; rfl
      · let ω : E → Bool := Sum.elim z (Sum.elim τ (privCurry.symm ωp)) ∘ eEquiv
        have hz_eq : (fun e : ENeut G t => ω e.val) = z := funext fun e => by
          change Sum.elim z _ (eEquiv (eEquiv.symm (.inl e))) = _
          rw [eEquiv.apply_symm_apply]; rfl
        have hτ_eq : (fun s : Σ i : Fin m, ETrig G t i => ω s.2.val) = τ := funext fun s => by
          change Sum.elim z _ (eEquiv (eEquiv.symm (.inr (.inl s)))) = _
          rw [eEquiv.apply_symm_apply]; rfl
        have hδ_eq : (fun i => actPriv G t i (ω ∘ Subtype.val)) =
            fun i => actPriv G t i (ωp i) := by
          funext i; congr 1; funext e
          change Sum.elim z _ (eEquiv (eEquiv.symm (.inr (.inr ⟨i, e⟩)))) = _
          rw [eEquiv.apply_symm_apply]; rfl
        have h := triggerContactExp_obs_eq G t ht hp hsupp hnc ω
        dsimp only at h
        rw [hz_eq, hτ_eq, hδ_eq] at h
        change (if G.termPartition t ω = π then (1 : ℝ) else 0) = _
        rw [← h]; rfl
    simp_rw [hterm]
    exact sum_prod_bernWeight_comp_eq_bernExp pPrivE (actPriv G t)
      (fun δ => if partOfPortObs (ce.obs z (Sum.elim τ δ ∘ siteSplit)) = π then 1 else 0)
  exact hce_side.trans hG_side.symm

open scoped Classical in
/-- A network with separated triggers has an exact contact representation. The guard rates can
vanish; their upper bounds are strict. Association persists under admissible rate changes. -/
theorem contactExperiment_of_no_common_triggers {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E]
    (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) :
    let t' : Fin m → ℝ := fun i => connProb (G.termLaw t p) (i, false) (i, true)
    ∃ ce : ContactExperiment m Empty t',
      (∀ i, 0 ≤ t' i ∧ t' i < 1) ∧
      pairLaw ce = G.termLaw t p ∧
      HasPosPatternCov ce ∧
      ∀ (t'' : Fin m → ℝ) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3))
        (ht'' : ∀ i, t'' i ∈ Set.Icc (0 : ℝ) (2 / 3)),
        HasPosPatternCov (ce.adjustRates ht' ht'') := by
  let ce := triggerContactExp G t ht hp hsupp hnc
  have hpNeut : IsBias (fun e : ENeut G t => p e.val) := fun e => ⟨(hp e.val).1.le, (hp e.val).2.le⟩
  have ht'_bounds : ∀ i, 0 ≤ connProb (G.termLaw t p) (i, false) (i, true) ∧
      connProb (G.termLaw t p) (i, false) (i, true) < 1 := fun i => by
    rw [connProb_termLaw]
    exact ⟨bernProb_nonneg (FullSupport.isBias hp) _, guardProb_lt_one G ht hp (by simp)⟩
  have hcov : HasPosPatternCov ce :=
    hasPosPatternCov_of_bernCube_mono hpNeut (n := trigNumSites G t) (fun _ => trigSiteP G t p)
      ce.siteP_mem (fun _ _ _ _ => rfl) ce.prod_one_sub_siteP (trigContactGraph G t)
      (trigContactGraph_mono G t)
  have hcov_adj : ∀ (t'' : Fin m → ℝ)
      (ht' : ∀ i, connProb (G.termLaw t p) (i, false) (i, true) ∈ Set.Icc (0 : ℝ) (2 / 3))
      (ht'' : ∀ i, t'' i ∈ Set.Icc (0 : ℝ) (2 / 3)),
      HasPosPatternCov (ce.adjustRates ht' ht'') := by
    intro t'' ht' ht''
    have hlift_mono : ∀ ⦃z₁ z₂ : ENeut G t → Bool⦄, z₁ ≤ z₂ →
        ∀ u v : Empty ⊕ Σ i : Fin m, Fin (trigNumSites G t i + 1),
          (ce.liftGraph z₁).Adj u v → (ce.liftGraph z₂).Adj u v := by
      intro z₁ z₂ hle u v huv
      obtain ⟨hne, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 huv
      · refine (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inl ?_⟩
        rcases u with e | ⟨i, s₁⟩
        · exact Empty.elim e
        rcases v with e' | ⟨j, s₂⟩
        · exact Empty.elim e'
        obtain ⟨h₁, h₂, hadj⟩ := hrel
        exact ⟨h₁, h₂, trigContactGraph_mono G t hle _ _ hadj⟩
      · refine (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inr ?_⟩
        rcases v with e | ⟨i, s₁⟩
        · exact Empty.elim e
        rcases u with e' | ⟨j, s₂⟩
        · exact Empty.elim e'
        obtain ⟨h₁, h₂, hadj⟩ := hrel
        exact ⟨h₁, h₂, trigContactGraph_mono G t hle _ _ hadj⟩
    exact hasPosPatternCov_of_bernCube_mono hpNeut (n := fun i => trigNumSites G t i + 1)
      (ce.adjustedSiteP ht' ht'')
      (fun z i s => (ce.adjustedSiteP_spec ht' ht'' z i).1 s)
      (fun _ _ _ _ => rfl)
      (fun z i => (ce.adjustedSiteP_spec ht' ht'' z i).2.1)
      ce.liftGraph hlift_mono
  exact ⟨ce, ht'_bounds, triggerContactExp_pairLaw G t ht hp hsupp hnc, hcov, hcov_adj⟩

end Percolation.SmallDefinable
