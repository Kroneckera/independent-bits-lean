/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Stage
public import Percolation.Tools.Combinatorics.SimpleChain
public import Percolation.Network.Cluster
public import Percolation.Undecidability.Definability.PositivePrimitive
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Reduction on the serial face

Remove deterministic coordinates and loops. A path between the anchors forces each
connected region away from that path to carry at most one probe colour.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.ZeroFace

open SerialChain

/-- A cleaned full-support bond network on non-probe vertices `Fin numV` and probes `I`,
with no loops, no probe-probe edges, and two distinct anchor ends `left ≠ right`. -/
structure ReducedNet (I : Type*) where
  /-- Number of non-probe vertices. -/
  numV : ℕ
  /-- Number of bonds. -/
  numE : ℕ
  /-- The incidence network. -/
  net : Network (Fin numV ⊕ I) (Fin numE)
  /-- Opening probabilities. -/
  bias : Fin numE → ℝ
  /-- All configurations have positive mass. -/
  fullSupp : FullSupport bias
  /-- Each bond has two distinct endpoints. -/
  card_two : ∀ e, (net.members e).card = 2
  /-- No edge joins two different probes. -/
  no_probe_probe : ∀ e (i j : I), Sum.inr i ∈ net.members e → Sum.inr j ∈ net.members e → i = j
  /-- First anchor. -/
  left : Fin numV
  /-- Second anchor. -/
  right : Fin numV
  /-- The two anchors are distinct. -/
  ne_ends : left ≠ right

/-- Select the anchors and probe vertices of the reduced network. -/
def ReducedNet.termMap {I : Type*} (N : ReducedNet I) : Bool ⊕ I → Fin N.numV ⊕ I
  | .inl false => .inl N.left
  | .inl true => .inl N.right
  | .inr i => .inr i

/-- Terminal law of the reduced network. -/
noncomputable def ReducedNet.law {I : Type*} (N : ReducedNet I) : Setoid (Bool ⊕ I) → ℝ :=
  N.net.termLaw N.termMap N.bias

/-- Each reduced edge is a bond. -/
theorem ReducedNet.isBond {I : Type*} (N : ReducedNet I) : N.net.IsBond :=
  fun e => (N.card_two e).le

/-- Probe-deleted simple graph on `Fin N.numV`. -/
def ReducedNet.graph {I : Type*} (N : ReducedNet I) : SimpleGraph (Fin N.numV) where
  Adj x y := x ≠ y ∧ ∃ e : Fin N.numE,
    Sum.inl x ∈ N.net.members e ∧ Sum.inl y ∈ N.net.members e
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hx, hy⟩ => ⟨hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertex `v` carries probe colour `i` if some bond joins `v` and probe `i`. -/
def ReducedNet.HasColour {I : Type*} (N : ReducedNet I) (v : Fin N.numV) (i : I) : Prop :=
  ∃ e : Fin N.numE, Sum.inl v ∈ N.net.members e ∧ Sum.inr i ∈ N.net.members e

/-- No configuration of `N` falls in the forbidden event. -/
def ReducedNet.NoForb {I : Type*} (N : ReducedNet I) : Prop :=
  ∀ ω : Fin N.numE → Bool, N.net.termPartition N.termMap ω ∉
        anchorForbiddenEvent (.inl false) (.inl true)

/-- A bond is either internal or joins an internal vertex to a probe. -/
theorem ReducedNet.edge_cases {I : Type*} [DecidableEq I] (N : ReducedNet I) (e : Fin N.numE) :
    (∃ x y : Fin N.numV, x ≠ y ∧ N.net.members e = {.inl x, .inl y}) ∨
    (∃ (x : Fin N.numV) (i : I), N.net.members e = {.inl x, .inr i}) := by
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.1 (N.card_two e)
  rcases a with x | i <;> rcases b with y | j
  · exact .inl ⟨x, y, fun h => hab (congrArg Sum.inl h), heq⟩
  · exact .inr ⟨x, j, heq⟩
  · exact .inr ⟨y, i, by rw [heq, Finset.pair_comm]⟩
  · exfalso
    have hij : i = j := N.no_probe_probe e i j
      (heq ▸ Finset.mem_insert_self _ _)
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hab (congrArg Sum.inr hij)

/-- An adjacency has a witnessing bond. -/
theorem ReducedNet.exists_edge_of_adj {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {x y : Fin N.numV} (h : N.graph.Adj x y) :
    ∃ e : Fin N.numE, N.net.members e = {.inl x, .inl y} := by
  obtain ⟨hne, e, hx, hy⟩ := h
  exact ⟨e, N.isBond.members_eq_pair hx hy (fun h => hne (Sum.inl.inj h))⟩

/-- A probe colour is witnessed by a bond to the probe. -/
theorem ReducedNet.exists_edge_of_hasColour {I : Type*} [DecidableEq I] (N : ReducedNet I)
    {v : Fin N.numV} {i : I} (h : N.HasColour v i) :
    ∃ e : Fin N.numE, N.net.members e = {.inl v, .inr i} := by
  obtain ⟨e, hv, hi⟩ := h
  exact ⟨e, N.isBond.members_eq_pair hv hi (by simp)⟩

/-- Opening the bonds of a vertex chain connects its ends. -/
theorem ReducedNet.conn_of_isChain_subset {I : Type*} (N : ReducedNet I)
    {ω : Fin N.numE → Bool} {S : Finset (Fin N.numV ⊕ I)}
    (hS : ∀ e, N.net.members e ⊆ S → ω e = true)
    {u v : Fin N.numV} {l : List (Fin N.numV)}
    (hc : (u :: l).IsChain N.graph.Adj) (hv : v ∈ (u :: l).getLast?)
    (hsub : ∀ z ∈ u :: l, Sum.inl z ∈ S) :
    N.net.conn ω (.inl u) (.inl v) := by
  classical
  induction l generalizing u with
  | nil =>
    have huv : u = v := Option.some.inj hv
    subst huv; exact (N.net.conn ω).refl' _
  | cons u' t ih =>
    obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hv
    obtain ⟨e, heq⟩ := N.exists_edge_of_adj hadj
    have heS : N.net.members e ⊆ S := by
      rw [heq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hsub u List.mem_cons_self, hsub u' (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    have hstep : N.net.conn ω (.inl u) (.inl u') :=
      Network.conn_of_mem_members (hS e heS)
        (heq ▸ Finset.mem_insert_self _ _)
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (N.net.conn ω).trans' hstep (ih hc' hv fun z hz => hsub z (List.mem_cons_of_mem _ hz))

/-- Every vertex along a chain is reachable from the first one. -/
theorem reflTransGen_of_mem_isChain {α : Type*} {r : α → α → Prop} {x z : α} {m : List α}
    (hc : (x :: m).IsChain r) (hz : z ∈ x :: m) : Relation.ReflTransGen r x z := by
  induction m generalizing x with
  | nil => rw [List.mem_singleton.1 hz]
  | cons a t ih =>
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact .refl
    · obtain ⟨hxa, ht⟩ := List.isChain_cons_cons.1 hc
      exact Relation.ReflTransGen.head hxa (ih ht hz')

/-- Off any `left`-`right` chain `P` in `N.graph`, every connected component of `N.graph - V(P)`
carries at most one probe colour. -/
theorem ReducedNet.colour_unique_off_path {I : Type*} (N : ReducedNet I)
    (hforb : N.NoForb) {l : List (Fin N.numV)}
    (hPch : (N.left :: l).IsChain N.graph.Adj) (hPlast : N.right ∈ (N.left :: l).getLast?)
    {x y : Fin N.numV} (hxP : x ∉ N.left :: l) (_hyP : y ∉ N.left :: l)
    (hxy : Relation.ReflTransGen
      (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: l ∧ b ∉ N.left :: l) x y)
    {i j : I} (hxi : N.HasColour x i) (hyj : N.HasColour y j) : i = j := by
  classical
  by_contra hij
  obtain ⟨ex, hex⟩ := N.exists_edge_of_hasColour hxi
  obtain ⟨ey, hey⟩ := N.exists_edge_of_hasColour hyj
  let SP : Finset (Fin N.numV ⊕ I) := (N.left :: l).toFinset.image Sum.inl
  let Cx : Finset (Fin N.numV ⊕ I) :=
    (Finset.univ.filter fun z : Fin N.numV =>
      Relation.ReflTransGen
        (fun a b => N.graph.Adj a b ∧ a ∉ N.left :: l ∧ b ∉ N.left :: l) x z).image
      Sum.inl
  let ω : Fin N.numE → Bool := fun f =>
    decide (N.net.members f ⊆ SP ∨ N.net.members f ⊆ Cx ∨ f = ex ∨ f = ey)
  have hω_SP : ∀ f, N.net.members f ⊆ SP → ω f = true := fun f hf =>
    decide_eq_true (.inl hf)
  have hω_Cx : ∀ f, N.net.members f ⊆ Cx → ω f = true := fun f hf =>
    decide_eq_true (.inr (.inl hf))
  have hconn_ab : N.net.conn ω (.inl N.left) (.inl N.right) :=
    N.conn_of_isChain_subset hω_SP hPch hPlast fun z hz =>
      Finset.mem_image_of_mem Sum.inl (List.mem_toFinset.2 hz)
  have hconn_xy : N.net.conn ω (.inl x) (.inl y) := by
    obtain ⟨m, _, hmch, hmlast⟩ := exists_nodup_isChain_of_reflTransGen hxy
    refine N.conn_of_isChain_subset hω_Cx (hmch.imp fun _ _ h => h.1) hmlast fun z hz => ?_
    exact Finset.mem_image_of_mem Sum.inl
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, reflTransGen_of_mem_isChain hmch hz⟩)
  have hconn_ij : N.net.conn ω (.inr i) (.inr j) := by
    have h1 : N.net.conn ω (.inr i) (.inl x) :=
      Network.conn_of_mem_members (e := ex) (decide_eq_true (.inr (.inr (.inl rfl))))
        (hex ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (hex ▸ Finset.mem_insert_self _ _)
    have h2 : N.net.conn ω (.inl y) (.inr j) :=
      Network.conn_of_mem_members (e := ey) (decide_eq_true (.inr (.inr (.inr rfl))))
        (hey ▸ Finset.mem_insert_self _ _)
        (hey ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (N.net.conn ω).trans' h1 ((N.net.conn ω).trans' hconn_xy h2)
  let B₁ : Set (Fin N.numV ⊕ I) := (SP : Set _)
  let B₂ : Set (Fin N.numV ⊕ I) := (Cx : Set _) ∪ {.inr i, .inr j}
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    rintro _ h1 (h2 | h2)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 h2
      have hab : a = b := Sum.inl.inj hba.symm
      subst hab
      have haP : a ∈ N.left :: l := List.mem_toFinset.1 ha
      have hxa := (Finset.mem_filter.1 hb).2
      cases hxa with
      | refl => exact hxP haP
      | tail _ hstep => exact hstep.2.2 haP
    · obtain ⟨a, _, h⟩ := Finset.mem_image.1 h1
      rcases h2 with h2 | h2 <;> exact absurd (h.trans h2) (by simp)
  have hx_Cx : Sum.inl x ∈ Cx :=
    Finset.mem_image_of_mem Sum.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl⟩)
  have hy_Cx : Sum.inl y ∈ Cx :=
    Finset.mem_image_of_mem Sum.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩)
  have hle : N.net.conn ω ≤ Setoid.block B₁ ⊔ Setoid.block B₂ := by
    refine Setoid.eqvGen_le fun a b ⟨f, hf, ha, hb⟩ => ?_
    rcases of_decide_eq_true hf with hSP | hCx | rfl | rfl
    · exact (le_sup_left : Setoid.block B₁ ≤ _) (.inr ⟨hSP ha, hSP hb⟩)
    · exact (le_sup_right : Setoid.block B₂ ≤ _) (.inr ⟨.inl (hCx ha), .inl (hCx hb)⟩)
    · have ha' : a ∈ B₂ := by
        rw [hex, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact .inl hx_Cx
        · exact .inr (Or.inl rfl)
      have hb' : b ∈ B₂ := by
        rw [hex, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact .inl hx_Cx
        · exact .inr (Or.inl rfl)
      exact (le_sup_right : Setoid.block B₂ ≤ _) (.inr ⟨ha', hb'⟩)
    · have ha' : a ∈ B₂ := by
        rw [hey, Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact .inl hy_Cx
        · exact .inr (Or.inr rfl)
      have hb' : b ∈ B₂ := by
        rw [hey, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact .inl hy_Cx
        · exact .inr (Or.inr rfl)
      exact (le_sup_right : Setoid.block B₂ ≤ _) (.inr ⟨ha', hb'⟩)
  have hno_probe : ∀ s : Bool ⊕ I, N.net.termPartition N.termMap ω (.inl false) s →
      s = .inl false ∨ s = .inl true := by
    intro s hs
    rcases s with (false | true) | k
    · exact .inl rfl
    · exact .inr rfl
    · exfalso
      have hrel := Setoid.block_sup_block_rel_iff.1 (hle hs)
      have hleft_B1 : Sum.inl N.left ∈ B₁ :=
        Finset.mem_image_of_mem Sum.inl (List.mem_toFinset.2 List.mem_cons_self)
      have hleft_not_B2 : Sum.inl N.left ∉ B₂ := Set.disjoint_left.1 hdisj hleft_B1
      have hk_not_B1 : Sum.inr k ∉ B₁ := by
        intro h
        obtain ⟨_, _, heq⟩ := Finset.mem_image.1 h
        simp at heq
      rcases hrel with h | ⟨_, hk⟩ | ⟨hl, _⟩ | ⟨hne, _, _⟩
      · simp [ReducedNet.termMap] at h
      · exact hk_not_B1 hk
      · exact hleft_not_B2 hl
      · obtain ⟨w, hw1, hw2⟩ := hne
        exact Set.disjoint_left.1 hdisj hw1 hw2
  exact hforb ω ⟨hconn_ab, hno_probe, .inr i, .inr j, by simp, by simp, by simp [hij], hconn_ij⟩

private theorem reduce_edges.{u} {I : Type u} [Finite I]
    {μ : Setoid (Bool ⊕ I) → ℝ} (hμ : μ ∈ bondLaws (Bool ⊕ I)) :
    ∃ (Q : Type u) (_ : Fintype Q) (_ : DecidableEq Q)
      (E : Type) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network Q E) (p : E → ℝ) (t : Bool ⊕ I → Q),
      FullSupport p ∧ (∀ e, (G.members e).card = 2) ∧ G.termLaw t p = μ := by
  classical
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨h, m, G₀, p₀, hbond₀, hbias₀, rfl⟩ := hμ
  -- drop edges with `p₀ e = 0`
  let E₁ := {e : Fin m // p₀ e ≠ 0}
  let G₁ : Network ((Bool ⊕ I) ⊕ Fin h) E₁ := G₀.comp Subtype.val
  let p₁ : E₁ → ℝ := p₀ ∘ Subtype.val
  have hlaw₁ : G₁.termLaw Sum.inl p₁ = G₀.termLaw Sum.inl p₀ := by
    funext π
    rw [Network.termLaw_apply, Network.termLaw_apply, bernProb_def, bernProb_def]
    symm
    refine bernExp_of_forall_eq_zero (Function.Embedding.subtype _)
      (fun e he => by simpa [Set.mem_range] using he) fun ω hω => ?_
    have hconn : G₀.conn ω = G₁.conn (ω ∘ Subtype.val) := by
      refine le_antisymm (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
        (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => .rel _ _ ⟨e.val, he, ha, hb⟩)
      have hne : p₀ e ≠ 0 := fun h0 => by
        have hfalse := hω e (by simpa [Set.mem_range] using h0)
        rw [hfalse] at he; exact Bool.false_ne_true he
      exact .rel _ _ ⟨⟨e, hne⟩, he, ha, hb⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Network.termPartition, hconn, Pi.one_apply]
    rfl
  have hp₁_pos : ∀ e : E₁, 0 < p₁ e := fun e => lt_of_le_of_ne (hbias₀ e.val).1 e.property.symm
  have hp₁_le : ∀ e : E₁, p₁ e ≤ 1 := fun e => (hbias₀ e.val).2
  -- contract edges with `p₁ e = 1`
  let E_rand := {e : E₁ // p₁ e < 1}
  let E_one := {e : E₁ // p₁ e = 1}
  let eSplit : E_rand ⊕ E_one ≃ E₁ :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun e => if h : p₁ e < 1 then .inl ⟨e, h⟩
        else .inr ⟨e, le_antisymm (hp₁_le e) (not_lt.1 h)⟩
      left_inv := by
        rintro (⟨e, he⟩ | ⟨e, he⟩)
        · simp [he]
        · have hnot : ¬(p₁ e < 1) := by linarith
          simp [hnot]
      right_inv := fun e => by by_cases h : p₁ e < 1 <;> simp [h] }
  let ω₁ : E₁ → Bool := fun e => decide (p₁ e = 1)
  let R : Setoid ((Bool ⊕ I) ⊕ Fin h) := G₁.conn ω₁
  let Q := Quotient R
  let q : (Bool ⊕ I) ⊕ Fin h → Q := Quotient.mk R
  let G₂ : Network Q E_rand := (G₁.map q).comp Subtype.val
  let p₂ : E_rand → ℝ := p₁ ∘ Subtype.val
  let t₂ : Bool ⊕ I → Q := q ∘ Sum.inl
  have hp₂_full : FullSupport p₂ := fun e => ⟨hp₁_pos e.val, e.property⟩
  have hlaw₂ : G₂.termLaw t₂ p₂ = G₁.termLaw Sum.inl p₁ := by
    have hcomp_p : p₁ ∘ eSplit = Sum.elim p₂ (fun _ => 1) := by
      funext x; rcases x with ⟨e, _⟩ | ⟨e, he⟩
      · rfl
      · exact he
    funext π
    rw [← G₁.termLaw_comp eSplit Sum.inl p₁, hcomp_p, Network.termLaw_apply, Network.termLaw_apply,
      bernProb_sumElim_one]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    suffices hpart : G₂.termPartition t₂ ω =
        (G₁.comp eSplit).termPartition Sum.inl (Sum.elim ω fun _ => true) by rw [hpart]
    let ω_full : E₁ → Bool := Sum.elim ω (fun _ => true) ∘ eSplit.symm
    have hω_comp : ω_full ∘ eSplit = Sum.elim ω fun _ => true := by funext x; simp [ω_full]
    have hconn_comp : (G₁.comp eSplit).conn (Sum.elim ω fun _ => true) = G₁.conn ω_full := by
      rw [← hω_comp, G₁.conn_comp]
    have hR_le : R ≤ G₁.conn ω_full := by
      refine G₁.conn_mono fun e => ?_
      simp only [Bool.le_iff_imp, ω₁, decide_eq_true_eq]
      intro he1
      have hnot : ¬(p₁ e < 1) := by linarith
      simp [ω_full, eSplit, hnot]
    have hker_q : Setoid.ker q = R := by ext a b; exact Quotient.eq
    have hmap_comap : ((G₁.map q).conn ω_full).comap q = G₁.conn ω_full := by
      rw [Network.conn_map, Setoid.comap_map_of_ker_le q _ (hker_q.symm ▸ hR_le)]
    have hG₂_conn : G₂.conn ω = (G₁.map q).conn ω_full := by
      refine le_antisymm (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
        (Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ => ?_)
      · refine .rel _ _ ⟨e.val, ?_, ha, hb⟩
        simpa [ω_full, eSplit, e.property] using he
      · by_cases hlt : p₁ e < 1
        · refine .rel _ _ ⟨⟨e, hlt⟩, ?_, ha, hb⟩
          simpa [ω_full, eSplit, hlt] using he
        · have he1 : p₁ e = 1 := le_antisymm (hp₁_le e) (not_lt.1 hlt)
          obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
          have hqab : q a' = q b' :=
            Quotient.sound (Network.conn_of_mem_members (decide_eq_true he1) ha' hb')
          rw [hqab]
    rw [Network.termPartition, Network.termPartition, hconn_comp, ← hmap_comap, ← hG₂_conn]
    rfl
  -- drop edges with `card ≤ 1`
  have hbond₂ : G₂.IsBond :=
    Network.isBond_comp (Network.isBond_map (Network.isBond_comp hbond₀ _) _) _
  let E₃ := {e : E_rand // (G₂.members e).card = 2}
  let G₃ : Network Q E₃ := G₂.comp Subtype.val
  let p₃ : E₃ → ℝ := p₂ ∘ Subtype.val
  have hlaw₃ : G₃.termLaw t₂ p₃ = G₀.termLaw Sum.inl p₀ := by
    rw [← hlaw₁, ← hlaw₂]
    refine G₂.termLaw_comp_of_card_le_one Subtype.val_injective (fun e he => ?_) t₂ p₂
    have hle := hbond₂ e
    have hne : (G₂.members e).card ≠ 2 := fun h2 => he ⟨⟨e, h2⟩, rfl⟩
    omega
  exact ⟨Q, inferInstance, inferInstance, E₃, inferInstance, inferInstance, G₃, p₃, t₂,
    fun e => hp₂_full e.val, fun e => e.property, hlaw₃⟩

private theorem no_probe_probe_of_noForb {I : Type*} {nV nE : ℕ}
    (G : Network (Fin nV ⊕ I) (Fin nE)) (uL uR : Fin nV)
    (hcard : ∀ e, (G.members e).card = 2)
    (H : SimpleGraph (Fin nV))
    (hH : ∀ x y, H.Adj x y → x ≠ y ∧ ∃ e, Sum.inl x ∈ G.members e ∧ Sum.inl y ∈ G.members e)
    (hreachH : H.Reachable uL uR)
    (t : Bool ⊕ I → Fin nV ⊕ I)
    (htL : t (.inl false) = .inl uL) (htR : t (.inl true) = .inl uR)
    (htI : ∀ i, t (.inr i) = .inr i)
    (hforb : ∀ ω : Fin nE → Bool, G.termPartition t ω ∉
        anchorForbiddenEvent (.inl false) (.inl true)) :
    ∀ e (i j : I), Sum.inr i ∈ G.members e → Sum.inr j ∈ G.members e → i = j := by
  classical
  intro e i j hi hj
  by_contra hij
  obtain ⟨lP, _, hPch, hPlast⟩ :=
    exists_nodup_isChain_of_reflTransGen ((H.reachable_iff_reflTransGen uL uR).1 hreachH)
  let SP : Finset (Fin nV ⊕ I) := (uL :: lP).toFinset.image Sum.inl
  let ω : Fin nE → Bool := fun f => decide (G.members f ⊆ SP ∨ f = e)
  have hbond : G.IsBond := fun f => (hcard f).le
  have hmembers_e : G.members e = {.inr i, .inr j} :=
    hbond.members_eq_pair hi hj (fun h => hij (Sum.inr.inj h))
  have hconn_ab : G.conn ω (.inl uL) (.inl uR) := by
    have haux : ∀ (u : Fin nV) (l : List (Fin nV)),
        (u :: l).IsChain H.Adj → uR ∈ (u :: l).getLast? →
        (∀ z ∈ u :: l, Sum.inl z ∈ SP) → G.conn ω (.inl u) (.inl uR) := by
      intro u l hc hlast hsub
      induction l generalizing u with
      | nil =>
        have : u = uR := Option.some.inj hlast
        subst this; exact (G.conn ω).refl' _
      | cons u' t' ih =>
        obtain ⟨hadj, hc'⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨hne, f, hf1, hf2⟩ := hH u u' hadj
        rw [List.getLast?_cons_cons] at hlast
        have hfeq : G.members f = {.inl u, .inl u'} :=
          hbond.members_eq_pair hf1 hf2 (fun h => hne (Sum.inl.inj h))
        have hfSP : G.members f ⊆ SP := by
          rw [hfeq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hsub u List.mem_cons_self, hsub u' (List.mem_cons_of_mem _ List.mem_cons_self)⟩
        have hstep : G.conn ω (.inl u) (.inl u') :=
          Network.conn_of_mem_members (decide_eq_true (.inl hfSP)) hf1 hf2
        exact (G.conn ω).trans' hstep (ih u' hc' hlast fun z hz =>
          hsub z (List.mem_cons_of_mem _ hz))
    exact haux uL lP hPch hPlast fun z hz =>
      Finset.mem_image_of_mem Sum.inl (List.mem_toFinset.2 hz)
  let B₁ : Set (Fin nV ⊕ I) := (SP : Set (Fin nV ⊕ I))
  let B₂ : Set (Fin nV ⊕ I) := {Sum.inr i, Sum.inr j}
  have hle : G.conn ω ≤ Setoid.block B₁ ⊔ Setoid.block B₂ := by
    refine Setoid.eqvGen_le fun a b ⟨f, hf, ha, hb⟩ => ?_
    rcases of_decide_eq_true hf with hSP | rfl
    · exact (le_sup_left : Setoid.block B₁ ≤ _) (.inr ⟨hSP ha, hSP hb⟩)
    · rw [hmembers_e] at ha hb
      exact (le_sup_right : Setoid.block B₂ ≤ _)
        (.inr ⟨by simpa [B₂] using ha, by simpa [B₂] using hb⟩)
  have hno_probe : ∀ s : Bool ⊕ I, G.termPartition t ω (.inl false) s →
      s = .inl false ∨ s = .inl true := by
    intro s hs
    rcases s with (false | true) | k
    · exact .inl rfl
    · exact .inr rfl
    · exfalso
      have hrel := Setoid.block_sup_block_rel_iff.1 (hle hs)
      have hdisj : Disjoint B₁ B₂ := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
        rcases hx2 with h | h <;> simp at h
      rcases hrel with h | ⟨_, hk⟩ | ⟨hl, _⟩ | ⟨hne, _, _⟩
      · rw [htL, htI] at h; simp at h
      · rw [htI] at hk; obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hk; simp at heq
      · rw [htL] at hl; rcases hl with h | h <;> simp at h
      · obtain ⟨w, hw1, hw2⟩ := hne; exact Set.disjoint_left.1 hdisj hw1 hw2
  refine hforb ω ⟨?_, hno_probe, .inr i, .inr j, by simp, by simp, by simp [hij], ?_⟩
  · change G.conn ω (t (.inl false)) (t (.inl true)); rw [htL, htR]; exact hconn_ab
  · change G.conn ω (t (.inr i)) (t (.inr j))
    rw [htI, htI]
    exact Network.conn_of_mem_members (e := e) (decide_eq_true (.inr rfl)) hi hj

/-- Steps 1–2: reduce any `μ ∈ bondLaws (Bool ⊕ I)` with `O > 0`, `A > 0`, `Z = 0` to a cleaned
full-support `ReducedNet I` with `N.law = μ`, `N.graph.Reachable N.left N.right`, and `N.NoForb`. -/
theorem exists_reducedNet {I : Type*} [Finite I]
    {μ : Setoid (Bool ⊕ I) → ℝ} (hμ : μ ∈ bondLaws (Bool ⊕ I))
    (hO : 0 < μ ⊥) (hA : 0 < μ (serialAnchorBlock I))
    (hZ : lawProb μ (anchorForbiddenEvent (.inl false) (.inl true)) = 0) :
    ∃ N : ReducedNet I, N.law = μ ∧ N.graph.Reachable N.left N.right ∧ N.NoForb := by
  classical
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨Q, _, _, E₃, _, _, G₃, p₃, t₂, hp₃_full, hcard₃, hlaw₃⟩ := reduce_edges hμ
  -- Injectivity of `t₂` from `hO : 0 < μ ⊥`
  have ht₂_inj : t₂.Injective := by
    rw [← hlaw₃] at hO
    obtain ⟨ω₀, hω₀⟩ := exists_pos_of_bernExp_pos hp₃_full.isBias hO
    have hbot : G₃.termPartition t₂ ω₀ = ⊥ := by
      by_contra hne; simp [hne] at hω₀
    intro x y hxy
    have hrel : G₃.termPartition t₂ ω₀ x y := by rw [Network.termPartition_apply, hxy]
    rw [hbot] at hrel; exact hrel
  -- Reindex `Q ≃ Fin numV ⊕ I` and `E₃ ≃ Fin numE`
  let V₀ := {x : Q // ∀ i : I, x ≠ t₂ (.inr i)}
  let eV : V₀ ≃ Fin (Fintype.card V₀) := Fintype.equivFin V₀
  let eE : E₃ ≃ Fin (Fintype.card E₃) := Fintype.equivFin E₃
  let φ : Q ≃ Fin (Fintype.card V₀) ⊕ I :=
    { toFun := fun x =>
        if h : ∃ i : I, x = t₂ (.inr i) then .inr h.choose
        else .inl (eV ⟨x, fun i hi => h ⟨i, hi⟩⟩)
      invFun := Sum.elim (fun v => (eV.symm v).val) (fun i => t₂ (.inr i))
      left_inv := fun x => by
        by_cases h : ∃ i : I, x = t₂ (.inr i)
        · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact h.choose_spec.symm
        · simp [h]
      right_inv := by
        rintro (v | i)
        · have hnot : ¬∃ i : I, (eV.symm v).val = t₂ (.inr i) := by
            rintro ⟨i, hi⟩; exact (eV.symm v).property i hi
          simp [hnot]
        · have hex : ∃ j : I, t₂ (.inr i) = t₂ (.inr j) := ⟨i, rfl⟩
          simp only [Sum.elim_inr, hex, ↓reduceDIte, Sum.inr.injEq]
          exact Sum.inr.inj (ht₂_inj hex.choose_spec.symm) }
  have hφ_inr : ∀ i : I, φ (t₂ (.inr i)) = .inr i := fun i => by
    have hex : ∃ j : I, t₂ (.inr i) = t₂ (.inr j) := ⟨i, rfl⟩
    simp only [φ, Equiv.coe_fn_mk, hex, ↓reduceDIte, Sum.inr.injEq]
    exact Sum.inr.inj (ht₂_inj hex.choose_spec.symm)
  have hφ_inl : ∀ b : Bool, ∃ v : Fin (Fintype.card V₀), φ (t₂ (.inl b)) = .inl v := fun b => by
    have hnot : ¬∃ i : I, t₂ (.inl b) = t₂ (.inr i) := by
      rintro ⟨i, hi⟩; exact absurd (ht₂_inj hi) (by simp)
    exact ⟨eV ⟨t₂ (.inl b), fun i hi => hnot ⟨i, hi⟩⟩, by simp [φ, hnot]⟩
  let uL : Fin (Fintype.card V₀) := (hφ_inl false).choose
  let uR : Fin (Fintype.card V₀) := (hφ_inl true).choose
  have huL : φ (t₂ (.inl false)) = .inl uL := (hφ_inl false).choose_spec
  have huR : φ (t₂ (.inl true)) = .inl uR := (hφ_inl true).choose_spec
  have hne_ends : uL ≠ uR := fun h => by
    have : t₂ (.inl false) = t₂ (.inl true) := φ.injective (huL.trans (h ▸ huR.symm))
    exact absurd (ht₂_inj this) (by simp)
  let G₄ : Network (Fin (Fintype.card V₀) ⊕ I) (Fin (Fintype.card E₃)) :=
    (G₃.map φ).comp eE.symm
  let p₄ : Fin (Fintype.card E₃) → ℝ := p₃ ∘ eE.symm
  let t₄ : Bool ⊕ I → Fin (Fintype.card V₀) ⊕ I
    | .inl false => .inl uL
    | .inl true => .inl uR
    | .inr i => .inr i
  have ht₄_eq : t₄ = φ ∘ t₂ := by
    funext x; rcases x with (false | true) | i
    · exact huL.symm
    · exact huR.symm
    · exact (hφ_inr i).symm
  have hlaw₄ : G₄.termLaw t₄ p₄ = μ := by
    rw [← hlaw₃, ht₄_eq]
    exact (G₃.map φ).termLaw_comp eE.symm (φ ∘ t₂) p₃ |>.trans (G₃.termLaw_map φ.injective t₂ p₃)
  have hp₄_full : FullSupport p₄ := fun e => hp₃_full (eE.symm e)
  have hcard₄ : ∀ e, (G₄.members e).card = 2 := fun e => by
    simp only [G₄, Network.members_comp, Network.members_map]
    rw [Finset.card_image_of_injective _ φ.injective]
    exact hcard₃ (eE.symm e)
  have hforb₄ : ∀ ω : Fin (Fintype.card E₃) → Bool,
      G₄.termPartition t₄ ω ∉ anchorForbiddenEvent (.inl false) (.inl true) := by
    intro ω hmem
    rw [← hlaw₄, lawProb_termLaw] at hZ
    have hpos : 0 < bernProb p₄ {ω' | G₄.termPartition t₄ ω' ∈
        anchorForbiddenEvent (.inl false) (.inl true)} :=
      bernProb_pos_of_mem hp₄_full.isBias hmem (bernWeight_pos hp₄_full ω)
    linarith
  let H : SimpleGraph (Fin (Fintype.card V₀)) :=
    { Adj := fun x y => x ≠ y ∧ ∃ e, Sum.inl x ∈ G₄.members e ∧ Sum.inl y ∈ G₄.members e
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hx, hy⟩ => ⟨hy, hx⟩⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hreachH : H.Reachable uL uR := by
    rw [← hlaw₄] at hA
    obtain ⟨ωA, hωA⟩ := exists_pos_of_bernExp_pos hp₄_full.isBias hA
    have hpartA : G₄.termPartition t₄ ωA = serialAnchorBlock I := by
      by_contra hne; simp [hne] at hωA
    have hconnA : G₄.conn ωA (.inl uL) (.inl uR) := by
      have : G₄.termPartition t₄ ωA (.inl false) (.inl true) := by
        rw [hpartA]; exact .inr ⟨Or.inl rfl, Or.inr rfl⟩
      exact this
    have hnoProbeA : ∀ i : I, ¬G₄.conn ωA (.inl uL) (.inr i) := by
      intro i hi
      have : G₄.termPartition t₄ ωA (.inl false) (.inr i) := hi
      rw [hpartA] at this
      rcases this with h | ⟨_, h2⟩
      · simp at h
      · simp at h2
    have hrt := G₄.conn_iff_reflTransGen.1 hconnA
    rw [H.reachable_iff_reflTransGen]
    have hlift : ∀ a : Fin (Fintype.card V₀) ⊕ I,
        Relation.ReflTransGen (G₄.Joins ωA) (.inl uL) a →
        ∃ v : Fin (Fintype.card V₀), a = .inl v ∧ Relation.ReflTransGen H.Adj uL v := by
      intro a ha
      induction ha with
      | refl => exact ⟨uL, rfl, .refl⟩
      | @tail b c hbc hstep ih =>
        obtain ⟨v, rfl, hv⟩ := ih
        obtain ⟨e, he, hve, hce⟩ := hstep
        rcases c with w | i
        · refine ⟨w, rfl, ?_⟩
          by_cases hvw : v = w
          · exact hvw ▸ hv
          · exact hv.tail ⟨hvw, e, hve, hce⟩
        · exact absurd (G₄.conn_iff_reflTransGen.2 (hbc.tail ⟨e, he, hve, hce⟩)) (hnoProbeA i)
    obtain ⟨w, hw, hreach⟩ := hlift (.inl uR) hrt
    exact Sum.inl.inj hw ▸ hreach
  have hno_pp := no_probe_probe_of_noForb G₄ uL uR hcard₄ H (fun _ _ h => h) hreachH t₄
    rfl rfl (fun _ => rfl) hforb₄
  exact ⟨⟨Fintype.card V₀, Fintype.card E₃, G₄, p₄, hp₄_full, hcard₄, hno_pp, uL, uR, hne_ends⟩,
    hlaw₄, hreachH, hforb₄⟩

end Percolation.ZeroFace
