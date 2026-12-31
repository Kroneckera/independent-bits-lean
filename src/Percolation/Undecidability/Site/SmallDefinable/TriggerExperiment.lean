/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.Triggers
public import Percolation.Undecidability.Contact.Views

/-!
# The experiment of a separated network

See `GUIDE.md` §10. Partition edges into neutral, private and trigger blocks. A private block
contributes one Bernoulli bit and the neutral block supplies the environment for the contact
graph.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-- Marginalizing independent Bernoulli blocks `ω i : I i → Bool` through Boolean summaries
`act i : (I i → Bool) → Bool` produces independent bits with biases `P(act i = true)`. -/
lemma sum_prod_bernWeight_comp_eq_bernExp {m : ℕ} {I : Fin m → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p : (i : Fin m) → I i → ℝ) (act : (i : Fin m) → (I i → Bool) → Bool)
    (H : (Fin m → Bool) → ℝ) :
    ∑ ω : (i : Fin m) → (I i → Bool),
        (∏ i, bernWeight (p i) (ω i)) * H (fun i => act i (ω i)) =
      bernExp (fun i => bernProb (p i) {u | act i u = true}) H := by
  classical
  rw [ContactExperiment.sum_prod_comp_marginal (fun i => bernWeight (p i)) act H, bernExp]
  refine sum_congr rfl fun σ _ => congrArg (· * H σ) ?_
  rw [bernWeight]
  refine prod_congr rfl fun i _ => ?_
  rw [← sum_filter]
  cases hσ : σ i
  · have hc : {u : I i → Bool | act i u = false} = {u : I i → Bool | act i u = true}ᶜ := by
      ext u; cases act i u <;> simp
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← bernProb_compl, ← hc, bernProb_setOf_eq_sum]
  · rw [ite_eq_left rfl, bernProb_setOf_eq_sum]

/-- Configuration opening all hyperedges that are not triggers of any port. -/
noncomputable def nonTrigConf {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) : E → Bool :=
  letI := Classical.dec
  fun e => decide (∀ i : Fin m, ¬IsTrigger G t i e)

/-- The non-trigger configuration opens precisely the edges triggering no port. -/
lemma nonTrigConf_eq_true_iff {m : ℕ} {V E : Type*}
    {G : Network V E} {t : Fin m × Bool → V} {e : E} :
    nonTrigConf G t e = true ↔ ∀ i : Fin m, ¬IsTrigger G t i e := by
  dsimp only [nonTrigConf]
  exact @decide_eq_true_iff _ (Classical.dec _)

/-- Vertices reachable from a terminal of port `i` without using any trigger edge. -/
def privVert {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) (i : Fin m) (v : V) : Prop :=
  ∃ b : Bool, G.conn (nonTrigConf G t) v (t (i, b))

/-- Neutral vertices: unreachable from every terminal without using trigger edges. -/
def neutVert {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) (v : V) : Prop :=
  ∀ (i : Fin m) (b : Bool), ¬G.conn (nonTrigConf G t) v (t (i, b))

/-- Trigger hyperedges of port `i`. -/
abbrev ETrig {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) (i : Fin m) :=
  {e : E // IsTrigger G t i e}

/-- Private non-trigger hyperedges of port `i`. -/
abbrev EPriv {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) (i : Fin m) :=
  {e : E // (∀ k, ¬IsTrigger G t k e) ∧ ∃ v ∈ G.members e, privVert G t i v}

/-- Neutral non-trigger hyperedges. -/
abbrev ENeut {m : ℕ} {V E : Type*}
    (G : Network V E) (t : Fin m × Bool → V) :=
  {e : E // (∀ k, ¬IsTrigger G t k e) ∧ ∀ v ∈ G.members e, neutVert G t v}

/-- Private parts of distinct ports are disjoint. -/
lemma privVert_disj {m : ℕ} {V E : Type*}
    [Fintype E] [DecidableEq E] {G : Network V E} {t : Fin m × Bool → V} (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    {i j : Fin m} {v : V}
    (hi : privVert G t i v) (hj : privVert G t j v) : i = j := by
  by_contra hij
  obtain ⟨b₁, hb₁⟩ := hi
  obtain ⟨b₂, hb₂⟩ := hj
  have h1 : G.conn (nonTrigConf G t) (t (i, b₁)) (t (j, b₂)) :=
    (G.conn _).trans' ((G.conn _).symm' hb₁) hb₂
  have hle : nonTrigConf G t ≤ fun e => @decide (¬IsTrigger G t i e) (Classical.dec _) := fun e =>
    Bool.le_iff_imp.2 fun h =>
      @decide_eq_true _ (Classical.dec _) ((nonTrigConf_eq_true_iff.1 h) i)
  exact not_conn_of_no_triggers G t ht hp hsupp i j hij b₁ b₂ (G.conn_mono hle h1)

/-- Every vertex of a trigger of port `i` lies in port `i`'s private part or in the neutral part.
-/
lemma trigger_mem_priv_or_neut {m : ℕ} {V E : Type*}
    [Fintype E] [DecidableEq E] {G : Network V E} {t : Fin m × Bool → V} (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) {i : Fin m} {e : E} (hti : IsTrigger G t i e)
    {v : V} (hv : v ∈ G.members e) : privVert G t i v ∨ neutVert G t v := by
  by_cases hn : neutVert G t v
  · exact .inr hn
  · left
    have hex : ∃ j : Fin m, privVert G t j v := by
      simp only [neutVert, not_forall, not_not] at hn
      obtain ⟨j, b, hjb⟩ := hn
      exact ⟨j, b, hjb⟩
    obtain ⟨j, b, hjb⟩ := hex
    by_cases hij : j = i
    · exact hij ▸ ⟨b, hjb⟩
    · exfalso
      have hnj : ¬IsTrigger G t j e := fun htj => hnc e ⟨i, j, Ne.symm hij, hti, htj⟩
      let ω_no_j : E → Bool := fun f => @decide (¬IsTrigger G t j f) (Classical.dec _)
      have hle : nonTrigConf G t ≤ ω_no_j := fun f =>
        Bool.le_iff_imp.2 fun h =>
          @decide_eq_true _ (Classical.dec _) ((nonTrigConf_eq_true_iff.1 h) j)
      have h1 : G.conn ω_no_j (t (j, b)) v := (G.conn _).symm' (G.conn_mono hle hjb)
      have h2 : G.conn ω_no_j v (t (i, false)) :=
        Network.conn_of_mem_members (@decide_eq_true _ (Classical.dec _) hnj) hv hti.1
      exact not_conn_of_no_triggers G t ht hp hsupp j i hij b false ((G.conn _).trans' h1 h2)

/-- Port `i` is active in configuration `ω` iff either some trigger of port `i` is open or its two
terminals are connected inside port `i`'s private non-trigger edges. -/
lemma guard_iff_trigger_or_priv {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] {G : Network V E} {t : Fin m × Bool → V} (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) (ω : E → Bool) (i : Fin m) :
    G.conn ω (t (i, false)) (t (i, true)) ↔
      (∃ e : E, IsTrigger G t i e ∧ ω e = true) ∨
        (G.comp (Subtype.val : EPriv G t i → E)).conn
          (ω ∘ Subtype.val) (t (i, false)) (t (i, true)) := by
  classical
  let Gpriv : Network V (EPriv G t i) := G.comp Subtype.val
  constructor
  · intro hconn
    by_cases htr : ∃ e : E, IsTrigger G t i e ∧ ω e = true
    · exact .inl htr
    · right
      push Not at htr
      let W : Set V := {v | privVert G t i v ∧ Gpriv.conn (ω ∘ Subtype.val) (t (i, false)) v}
      have hstart : t (i, false) ∈ W :=
        ⟨⟨false, (G.conn _).refl' _⟩, (Gpriv.conn _).refl' _⟩
      have hclosed : ∀ e, ω e = true → ∀ a ∈ G.members e, a ∈ W → ∀ b ∈ G.members e, b ∈ W := by
        intro e heo a ha ⟨ha_priv, ha_conn⟩ b hb
        have hnt : ∀ k : Fin m, ¬IsTrigger G t k e := by
          intro k htk
          by_cases hki : k = i
          · subst hki; exact absurd heo (htr e htk)
          · rcases trigger_mem_priv_or_neut ht hp hsupp hnc htk ha with hk | hn
            · exact hki (privVert_disj ht hp hsupp hk ha_priv)
            · obtain ⟨b', hb'⟩ := ha_priv
              exact hn i b' hb'
        have hb_priv : privVert G t i b := by
          obtain ⟨b', hb'⟩ := ha_priv
          have hnt_open : nonTrigConf G t e = true := nonTrigConf_eq_true_iff.2 hnt
          exact ⟨b', (G.conn _).trans' (Network.conn_of_mem_members hnt_open hb ha) hb'⟩
        have hb_conn : Gpriv.conn (ω ∘ Subtype.val) (t (i, false)) b :=
          (Gpriv.conn _).trans' ha_conn
            (Network.conn_of_mem_members (e := (⟨e, hnt, a, ha, ha_priv⟩ : EPriv G t i)) heo ha hb)
        exact ⟨hb_priv, hb_conn⟩
      exact (Network.mem_of_conn hclosed hconn hstart).2
  · rintro (⟨e, hti, heo⟩ | hpriv)
    · exact Network.conn_of_mem_members heo hti.1 hti.2
    · exact Setoid.eqvGen_le (fun _ _ ⟨e, he, hx, hy⟩ => .rel _ _ ⟨e.val, he, hx, hy⟩) hpriv

open scoped Classical in
/-- Equivalence partitioning `E` into neutral edges, port triggers, and port private edges. -/
noncomputable def edgeSplitEquiv {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) :
    E ≃ ENeut G t ⊕ ((Σ i : Fin m, ETrig G t i) ⊕ (Σ i : Fin m, EPriv G t i)) where
  toFun := fun e =>
    if htr : ∃ i, IsTrigger G t i e then
      .inr (.inl ⟨htr.choose, ⟨e, htr.choose_spec⟩⟩)
    else
      have hnt : ∀ k, ¬IsTrigger G t k e := fun k htk => htr ⟨k, htk⟩
      if hpr : ∃ i, ∃ v ∈ G.members e, privVert G t i v then
        .inr (.inr ⟨hpr.choose, ⟨e, hnt, hpr.choose_spec⟩⟩)
      else
        .inl ⟨e, hnt, fun v hv k b hvb => hpr ⟨k, v, hv, b, hvb⟩⟩
  invFun := Sum.elim Subtype.val (Sum.elim (fun s => s.2.val) (fun s => s.2.val))
  left_inv := fun e => by dsimp only; split_ifs <;> rfl
  right_inv := by
    rintro (⟨e, hnt, hneut⟩ | ⟨i, ⟨e, hti⟩⟩ | ⟨i, ⟨e, hnt, v, hv, hpi⟩⟩)
    · have h1 : ¬∃ k, IsTrigger G t k e := fun ⟨k, htk⟩ => hnt k htk
      have h2 : ¬∃ k, ∃ w ∈ G.members e, privVert G t k w :=
        fun ⟨k, w, hw, b, hwb⟩ => hneut w hw k b hwb
      dsimp only [Sum.elim]
      rw [dite_eq_right h1, dite_eq_right h2]
    · have h1 : ∃ k, IsTrigger G t k e := ⟨i, hti⟩
      have heq : h1.choose = i := by
        by_contra hne
        exact hnc e ⟨h1.choose, i, hne, h1.choose_spec, hti⟩
      have hsig : ∀ {k : Fin m} (hk : IsTrigger G t k e), k = i →
          (⟨k, ⟨e, hk⟩⟩ : Σ k, ETrig G t k) = ⟨i, ⟨e, hti⟩⟩ := by rintro k hk rfl; rfl
      dsimp only [Sum.elim]
      rw [dite_eq_left h1]
      exact congrArg (Sum.inr ∘ Sum.inl) (hsig h1.choose_spec heq)
    · have h1 : ¬∃ k, IsTrigger G t k e := fun ⟨k, htk⟩ => hnt k htk
      have h2 : ∃ k, ∃ w ∈ G.members e, privVert G t k w := ⟨i, v, hv, hpi⟩
      have heq : h2.choose = i := by
        obtain ⟨w, hw, hpw⟩ := h2.choose_spec
        have hnt_open : nonTrigConf G t e = true := nonTrigConf_eq_true_iff.2 hnt
        obtain ⟨b, hb⟩ := hpw
        have hpw_v : privVert G t h2.choose v :=
          ⟨b, (G.conn _).trans' (Network.conn_of_mem_members hnt_open hv hw) hb⟩
        exact privVert_disj ht hp hsupp hpw_v hpi
      have hsig : ∀ {k : Fin m} (hk : (∀ j, ¬IsTrigger G t j e) ∧
            ∃ w ∈ G.members e, privVert G t k w), k = i →
          (⟨k, ⟨e, hk⟩⟩ : Σ k, EPriv G t k) = ⟨i, ⟨e, hnt, v, hv, hpi⟩⟩ := by
        rintro k hk rfl; rfl
      dsimp only [Sum.elim]
      rw [dite_eq_right h1, dite_eq_left h2]
      exact congrArg (Sum.inr ∘ Sum.inr) (hsig ⟨hnt, h2.choose_spec⟩ heq)

open scoped Classical in
/-- Boolean indicator of private connectivity of port `i`. -/
noncomputable def actPriv {m : ℕ} {V E : Type}
    (G : Network V E) (t : Fin m × Bool → V) (i : Fin m)
    (ωp : EPriv G t i → Bool) : Bool :=
  decide ((G.comp Subtype.val).conn ωp (t (i, false)) (t (i, true)))

open scoped Classical in
/-- Probability that port `i`'s terminals connect using only its private non-trigger edges. -/
noncomputable def pPriv {m : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
    (G : Network V E) (t : Fin m × Bool → V) (p : E → ℝ) (i : Fin m) : ℝ :=
  bernProb (fun e : EPriv G t i => p e.val) {ωp | actPriv G t i ωp = true}

open scoped Classical in
/-- Number of sites at port `i`: one per trigger plus one dummy site for the private event. -/
noncomputable def trigNumSites {m : ℕ} {V E : Type} [Fintype E]
    (G : Network V E) (t : Fin m × Bool → V) (i : Fin m) : ℕ :=
  Fintype.card (ETrig G t i) + 1

open scoped Classical in
/-- Site biases at port `i`: real trigger biases followed by the dummy private probability. -/
noncomputable def trigSiteP {m : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
    (G : Network V E) (t : Fin m × Bool → V) (p : E → ℝ) (i : Fin m) :
    Fin (trigNumSites G t i) → ℝ :=
  Fin.lastCases (pPriv G t p i) (fun s => p ((Fintype.equivFin (ETrig G t i)).symm s).val)

open scoped Classical in
/-- Per-environment contact graph on `Empty ⊕ Σ i, Fin (trigNumSites G t i)`: two real triggers
of distinct ports are adjacent iff they meet neutral vertices joined in `z`. -/
noncomputable def trigContactGraph {m : ℕ} {V E : Type} [Fintype E]
    (G : Network V E) (t : Fin m × Bool → V) (z : ENeut G t → Bool) :
    SimpleGraph (Empty ⊕ Σ i : Fin m, Fin (trigNumSites G t i)) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inr ⟨i, s₁⟩, .inr ⟨j, s₂⟩ =>
        i ≠ j ∧ ∃ (h₁ : s₁.val < Fintype.card (ETrig G t i))
          (h₂ : s₂.val < Fintype.card (ETrig G t j)),
          ∃ u ∈ G.members ((Fintype.equivFin (ETrig G t i)).symm ⟨s₁.val, h₁⟩).val,
          ∃ v ∈ G.members ((Fintype.equivFin (ETrig G t j)).symm ⟨s₂.val, h₂⟩).val,
            neutVert G t u ∧ neutVert G t v ∧ (G.comp (Subtype.val : ENeut G t → E)).conn z u v
    | _, _ => False

open scoped Classical in
/-- Monotonicity of `trigContactGraph` in the neutral configuration `z`. -/
lemma trigContactGraph_mono {m : ℕ} {V E : Type} [Fintype E]
    (G : Network V E) (t : Fin m × Bool → V) ⦃z₁ z₂ : ENeut G t → Bool⦄ (hle : z₁ ≤ z₂)
    (u v : Empty ⊕ Σ i : Fin m, Fin (trigNumSites G t i))
    (huv : (trigContactGraph G t z₁).Adj u v) : (trigContactGraph G t z₂).Adj u v := by
  have hstep : ∀ a b : Empty ⊕ Σ i : Fin m, Fin (trigNumSites G t i),
      (match a, b with
        | .inr ⟨i, s₁⟩, .inr ⟨j, s₂⟩ =>
            i ≠ j ∧ ∃ (h₁ : s₁.val < Fintype.card (ETrig G t i))
              (h₂ : s₂.val < Fintype.card (ETrig G t j)),
              ∃ u ∈ G.members ((Fintype.equivFin (ETrig G t i)).symm ⟨s₁.val, h₁⟩).val,
              ∃ v ∈ G.members ((Fintype.equivFin (ETrig G t j)).symm ⟨s₂.val, h₂⟩).val,
                neutVert G t u ∧ neutVert G t v ∧
                  (G.comp (Subtype.val : ENeut G t → E)).conn z₁ u v
        | _, _ => False) →
      (match a, b with
        | .inr ⟨i, s₁⟩, .inr ⟨j, s₂⟩ =>
            i ≠ j ∧ ∃ (h₁ : s₁.val < Fintype.card (ETrig G t i))
              (h₂ : s₂.val < Fintype.card (ETrig G t j)),
              ∃ u ∈ G.members ((Fintype.equivFin (ETrig G t i)).symm ⟨s₁.val, h₁⟩).val,
              ∃ v ∈ G.members ((Fintype.equivFin (ETrig G t j)).symm ⟨s₂.val, h₂⟩).val,
                neutVert G t u ∧ neutVert G t v ∧
                  (G.comp (Subtype.val : ENeut G t → E)).conn z₂ u v
        | _, _ => False) := by
    rintro (e | ⟨i, s₁⟩) (e' | ⟨j, s₂⟩) hrel
    · exact Empty.elim e
    · exact Empty.elim e
    · exact Empty.elim e'
    · obtain ⟨hij, h₁, h₂, x, hx, y, hy, hnx, hny, hconn⟩ := hrel
      exact ⟨hij, h₁, h₂, x, hx, y, hy, hnx, hny, (G.comp Subtype.val).conn_mono hle hconn⟩
  obtain ⟨hne, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 huv
  · exact (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inl (hstep u v hrel)⟩
  · exact (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inr (hstep v u hrel)⟩

open scoped Classical in
/-- `∏ s, (1 - trigSiteP G t p i s) = 1 - connProb (G.termLaw t p) (i, false) (i, true)`. -/
theorem trigSiteP_prod_one_sub {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) (i : Fin m) :
    ∏ s, (1 - trigSiteP G t p i s) = 1 - connProb (G.termLaw t p) (i, false) (i, true) := by
  have hdisj : Function.Injective
      (Sum.elim (Subtype.val : ETrig G t i → E) (Subtype.val : EPriv G t i → E)) := by
    rintro (e₁ | e₁) (e₂ | e₂) heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · dsimp only [Sum.elim] at heq; exact absurd (heq ▸ e₁.property) (e₂.property.1 i)
    · dsimp only [Sum.elim] at heq; exact absurd (heq.symm ▸ e₂.property) (e₁.property.1 i)
    · exact congrArg Sum.inr (Subtype.ext heq)
  let emb : ETrig G t i ⊕ EPriv G t i ↪ E := ⟨Sum.elim Subtype.val Subtype.val, hdisj⟩
  have h1mt : 1 - connProb (G.termLaw t p) (i, false) (i, true) =
      bernProb p {ω | ¬G.conn ω (t (i, false)) (t (i, true))} := by
    rw [connProb_termLaw, ← bernProb_compl]; rfl
  have hset : {ω : E → Bool | ¬G.conn ω (t (i, false)) (t (i, true))} =
      {ω | ω ∘ emb ∈ {x : ETrig G t i ⊕ EPriv G t i → Bool |
        (∀ e : ETrig G t i, x (.inl e) = false) ∧
          actPriv G t i (fun e => x (.inr e)) = false}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, guard_iff_trigger_or_priv ht hp hsupp hnc ω i, not_or,
      not_exists, not_and, actPriv, decide_eq_false_iff_not, emb, Function.comp_apply,
      Function.Embedding.coeFn_mk, Sum.elim_inl]
    refine and_congr ⟨fun h e => Bool.eq_false_iff.2 (h e.val e.property),
      fun h e hti heo => Bool.false_ne_true ((h ⟨e, hti⟩).symm.trans heo)⟩ Iff.rfl
  rw [h1mt, hset, bernProb_comp_embedding emb p]
  have hpe : p ∘ emb = Sum.elim (fun e : ETrig G t i => p e.val) (fun e : EPriv G t i => p e.val) :=
    funext fun x => by cases x <;> rfl
  rw [hpe, bernProb_sumElim]
  have hinner : ∀ x : ETrig G t i → Bool,
      bernProb (fun e : EPriv G t i => p e.val)
          {z | (∀ e : ETrig G t i, Sum.elim x z (.inl e) = false) ∧
            actPriv G t i (fun e => Sum.elim x z (.inr e)) = false} =
        if ∀ e : ETrig G t i, x e = false then 1 - pPriv G t p i else 0 := fun x => by
    by_cases hx : ∀ e : ETrig G t i, x e = false
    · rw [ite_eq_left hx]
      have hset' : {z : EPriv G t i → Bool |
            (∀ e : ETrig G t i, Sum.elim x z (.inl e) = false) ∧
              actPriv G t i (fun e => Sum.elim x z (.inr e)) = false} =
          {z : EPriv G t i → Bool | actPriv G t i z = true}ᶜ := by
        ext z
        simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_compl_iff, Set.mem_ofPred_eq, hx]
        cases actPriv G t i z <;> simp
      rw [hset', bernProb_compl]; rfl
    · rw [ite_eq_right hx]
      have hempty : {z : EPriv G t i → Bool |
            (∀ e : ETrig G t i, Sum.elim x z (.inl e) = false) ∧
              actPriv G t i (fun e => Sum.elim x z (.inr e)) = false} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hx h.1
      rw [hempty, bernProb_empty]
  simp only [Set.mem_ofPred_eq]
  rw [bernExp_congr _ hinner]
  have hexp : bernExp (fun e : ETrig G t i => p e.val)
      (fun x => if ∀ e : ETrig G t i, x e = false then 1 - pPriv G t p i else 0) =
      (∏ e : ETrig G t i, (1 - p e.val)) * (1 - pPriv G t p i) := by
    rw [bernExp, sum_eq_single (fun _ => false)]
    · simp [bernWeight]
    · intro x _ hne
      have : ¬∀ e : ETrig G t i, x e = false := fun h => hne (funext h)
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  rw [hexp]
  have hprod : ∏ s : Fin (trigNumSites G t i), (1 - trigSiteP G t p i s) =
      (∏ s : Fin (Fintype.card (ETrig G t i)),
        (1 - p ((Fintype.equivFin (ETrig G t i)).symm s).val)) * (1 - pPriv G t p i) :=
    (Fin.prod_univ_castSucc (n := Fintype.card (ETrig G t i))
      (f := fun s : Fin (Fintype.card (ETrig G t i) + 1) => 1 - trigSiteP G t p i s)).trans
      (by simp only [trigSiteP, Fin.lastCases_castSucc, Fin.lastCases_last])
  rw [hprod]
  congr 1
  exact Fintype.prod_equiv (Fintype.equivFin (ETrig G t i)).symm _ _ fun _ => rfl

open scoped Classical in
/-- Equivalence splitting `Σ i, Fin (trigNumSites G t i)` into real trigger sites and dummy sites.
-/
noncomputable def siteSplitEquiv {m : ℕ} {V E : Type} [Fintype E]
    (G : Network V E) (t : Fin m × Bool → V) :
    (Σ i : Fin m, Fin (trigNumSites G t i)) ≃ (Σ i : Fin m, ETrig G t i) ⊕ Fin m where
  toFun := fun ⟨i, s⟩ =>
    if h : s.val < Fintype.card (ETrig G t i) then
      .inl ⟨i, (Fintype.equivFin (ETrig G t i)).symm ⟨s.val, h⟩⟩
    else
      .inr i
  invFun := Sum.elim
    (fun ⟨i, e⟩ => ⟨i, (Fintype.equivFin (ETrig G t i) e).castSucc⟩)
    (fun i => ⟨i, Fin.last _⟩)
  left_inv := fun ⟨i, s⟩ => by
    dsimp only
    split_ifs with h
    · dsimp only [Sum.elim]
      simp only [Equiv.apply_symm_apply]
      exact congrArg (Sigma.mk i) (Fin.ext rfl)
    · dsimp only [Sum.elim]
      congr 1; refine Fin.ext ?_
      have hlt : s.val < Fintype.card (ETrig G t i) + 1 := s.isLt
      dsimp only [Fin.last]; omega
  right_inv := by
    rintro (⟨i, e⟩ | i)
    · dsimp only [Sum.elim]
      have hlt : ((Fintype.equivFin (ETrig G t i) e).castSucc : Fin (trigNumSites G t i)).val <
          Fintype.card (ETrig G t i) := (Fintype.equivFin (ETrig G t i) e).isLt
      rw [dite_eq_left hlt]
      simp
    · dsimp only [Sum.elim]
      have hnot : ¬(Fin.last (Fintype.card (ETrig G t i))).val < Fintype.card (ETrig G t i) :=
        lt_irrefl _
      rw [dite_eq_right hnot]

open scoped Classical in
/-- The trigger-separated contact experiment built from `(G, t, p)`. -/
noncomputable def triggerContactExp {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (hnc : ∀ e, ¬IsCommonTrigger G t e) :
    ContactExperiment m Empty (fun i => connProb (G.termLaw t p) (i, false) (i, true)) where
  Env := ENeut G t → Bool
  fintypeEnv := inferInstance
  decEqEnv := inferInstance
  envW := bernWeight fun e : ENeut G t => p e.val
  envW_nonneg := bernWeight_nonneg fun e => ⟨(hp e.val).1.le, (hp e.val).2.le⟩
  sum_envW := sum_bernWeight _
  numSites := fun _ => trigNumSites G t
  siteP := fun _ => trigSiteP G t p
  siteP_mem := fun _ i s => by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · have hpE : IsBias (fun e : EPriv G t i => p e.val) :=
        fun e => ⟨(hp e.val).1.le, (hp e.val).2.le⟩
      simpa [trigSiteP] using ⟨bernProb_nonneg hpE _, bernProb_le_one hpE _⟩
    · simpa [trigSiteP] using ⟨(hp _).1.le, (hp _).2.le⟩
  prod_one_sub_siteP := fun _ => trigSiteP_prod_one_sub G t ht hp hsupp hnc
  graph := trigContactGraph G t

end Percolation.SmallDefinable
