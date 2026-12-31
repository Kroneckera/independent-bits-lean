/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.SuppressedLeaves
public import Percolation.Undecidability.Contact.AdjustRates

/-!
# Coupling one leaf to a contact graph

We reconstruct a network configuration by assigning independent bits to the suppressed edges.
The leaf graph gives the same observation outside the specified failures. Changing the port
rates then costs a sum of absolute errors. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Suppressed edges assigned to port `i` in leaf record `r`. -/
def portEdges (r : SupLeafRec m E) (i : Fin m) : List E :=
  (r.supList.filter fun x => decide (x.2 = i)).map Prod.fst

/-- Index type of unadjusted port sites at leaf `r`. -/
abbrev RawSiteIdx (r : SupLeafRec m E) : Type :=
  Σ i : Fin m, Fin (portEdges r i).length

/-- Hyperedge corresponding to raw site `u = ⟨i, s⟩` at leaf `r`. -/
def rawSiteEdge (r : SupLeafRec m E) (u : RawSiteIdx r) : E :=
  (portEdges r u.1)[u.2]

omit [Fintype E] [DecidableEq E] in
/-- The indexed edge occurs with its own mark in the suppressed list. -/
theorem rawSiteEdge_mem_supList (r : SupLeafRec m E) (u : RawSiteIdx r) :
    (rawSiteEdge r u, u.1) ∈ r.supList := by
  have hmem : rawSiteEdge r u ∈ portEdges r u.1 := List.getElem_mem _
  unfold portEdges at hmem
  obtain ⟨x, hx, hfst⟩ := List.mem_map.1 hmem
  rw [List.mem_filter] at hx
  have hsnd : x.2 = u.1 := of_decide_eq_true hx.2
  have hx_eq : x = (rawSiteEdge r u, u.1) := Prod.ext hfst hsnd
  exact hx_eq ▸ hx.1

omit [Fintype E] [DecidableEq E] in
/-- Without repeated queries, distinct raw sites index distinct edges. -/
theorem rawSiteEdge_injective {r : SupLeafRec m E} (hnd : (r.supList.map Prod.fst).Nodup) :
    Function.Injective (rawSiteEdge r) := by
  intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hEq
  have h1 := rawSiteEdge_mem_supList r ⟨i₁, s₁⟩
  have h2 := rawSiteEdge_mem_supList r ⟨i₂, s₂⟩
  have hi : i₁ = i₂ := by
    have hall : ∀ (L : List (E × Fin m)), (L.map Prod.fst).Nodup →
        ∀ a b₁ b₂, (a, b₁) ∈ L → (a, b₂) ∈ L → b₁ = b₂ := by
      intro L
      induction L with
      | nil => intro _ _ _ _ h; cases h
      | cons x xs ih =>
        intro hndL a b₁ b₂ h1 h2
        rw [List.map_cons, List.nodup_cons] at hndL
        rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with h2eq | h2'
        · exact congrArg Prod.snd h2eq.symm
        · exact absurd (List.mem_map.2 ⟨(a, b₂), h2', rfl⟩) hndL.1
        · subst h2eq; exact absurd (List.mem_map.2 ⟨(a, b₁), h1', rfl⟩) hndL.1
        · exact ih hndL.2 a b₁ b₂ h1' h2'
    exact hall r.supList hnd (rawSiteEdge r ⟨i₁, s₁⟩) i₁ i₂ h1 (hEq ▸ h2)
  subst hi
  have hnd_i : (portEdges r i₁).Nodup := by
    have hsub : (r.supList.filter fun x => decide (x.2 = i₁)).Sublist r.supList :=
      List.filter_sublist
    exact hnd.sublist (hsub.map Prod.fst)
  exact Sigma.ext rfl (heq_of_eq (Fin.ext ((List.Nodup.getElem_inj_iff hnd_i).1 hEq)))

/-- Bijection between `RawSiteIdx r` and `{e : E // e ∉ r.ordSet}` under `LeafInv`. -/
noncomputable def rawSiteEquiv {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) : RawSiteIdx r ≃ {e : E // e ∉ r.ordSet} :=
  Equiv.ofBijective
    (fun u => ⟨rawSiteEdge r u, hr.disjoint_ord _ (rawSiteEdge_mem_supList r u)⟩)
    ⟨fun u₁ u₂ h => rawSiteEdge_injective hr.nodup_fst (congrArg Subtype.val h),
     fun ⟨e, he⟩ => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hr.cover_univ e).resolve_left he)
      have hmem : x.1 ∈ portEdges r x.2 := by
        unfold portEdges
        exact List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simp⟩, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
      exact ⟨⟨x.2, ⟨k, hk⟩⟩, Subtype.ext hget⟩⟩

/-- Reconstructed full hyperedge configuration `ω(r, σ)` matching `r.baseVal` on `r.ordSet` and
`σ` on the suppressed edges `U`. -/
noncomputable def recon {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (σ : RawSiteIdx r → Bool) : E → Bool :=
  fun e => if h : e ∈ r.ordSet then r.baseVal e else σ ((rawSiteEquiv hr).symm ⟨e, h⟩)

/-- Reconstruction preserves every edge open in the base configuration. -/
theorem baseVal_le_recon {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (σ : RawSiteIdx r → Bool) :
    r.baseVal ≤ recon hr σ := by
  intro e
  unfold recon
  by_cases h : e ∈ r.ordSet
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hr.cover_univ e).resolve_left h)
    rw [hr.baseVal_false x hx]; exact Bool.false_le _

/-- Reading a reconstructed suppressed edge returns its site bit. -/
theorem recon_rawSiteEdge {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (σ : RawSiteIdx r → Bool) (u : RawSiteIdx r) :
    recon hr σ (rawSiteEdge r u) = σ u := by
  unfold recon
  have hnm : rawSiteEdge r u ∉ r.ordSet := hr.disjoint_ord _ (rawSiteEdge_mem_supList r u)
  rw [dite_eq_right hnm]
  congr 1
  exact (rawSiteEquiv hr).symm_apply_apply u

/-- Exact measure-preserving identity: averaging over raw site bits `σ` at leaf `r` equals
`condOn p r.ordSet F r.baseVal`. -/
theorem bernExp_recon_eq_condOn {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (F : (E → Bool) → ℝ) :
    bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u)) (fun σ => F (recon hr σ)) =
      condOn p r.ordSet F r.baseVal := by
  rw [condOn_eq_bernExp_condBias]
  let eqv : (E → Bool) ≃ (({e : E // e ∈ r.ordSet} → Bool) × (RawSiteIdx r → Bool)) :=
    { toFun := fun ω => (fun e => ω e.val, fun u => ω (rawSiteEdge r u))
      invFun := fun ⟨α, σ⟩ e =>
        if h : e ∈ r.ordSet then α ⟨e, h⟩ else σ ((rawSiteEquiv hr).symm ⟨e, h⟩)
      left_inv := fun ω => funext fun e => by
        dsimp only
        by_cases h : e ∈ r.ordSet
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]
          exact congrArg ω (congrArg Subtype.val ((rawSiteEquiv hr).apply_symm_apply ⟨e, h⟩))
      right_inv := fun ⟨α, σ⟩ => Prod.ext
        (funext fun ⟨e, he⟩ => by dsimp only; exact dite_eq_left he)
        (funext fun u => by
          dsimp only
          have hnm : rawSiteEdge r u ∉ r.ordSet := hr.disjoint_ord _ (rawSiteEdge_mem_supList r u)
          rw [dite_eq_right hnm]
          exact congrArg σ ((rawSiteEquiv hr).symm_apply_apply u)) }
  rw [bernExp, bernExp, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (fun e : {e : E // e ∈ r.ordSet} => r.baseVal e.val)]
  · have hEq : eqv.symm (fun e => r.baseVal e.val, σ) = recon hr σ := rfl
    rw [hEq]
    congr 1
    rw [bernWeight, bernWeight]
    have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun e : E => e ∈ r.ordSet)
      (fun e => if recon hr σ e = true then condBias p r.ordSet r.baseVal e
        else 1 - condBias p r.ordSet r.baseVal e)
    rw [← hsplit]
    have h1 : ∏ e : {e : E // e ∈ r.ordSet},
        (if recon hr σ e.val = true then condBias p r.ordSet r.baseVal e.val
          else 1 - condBias p r.ordSet r.baseVal e.val) = 1 :=
      prod_eq_one fun ⟨e, he⟩ _ => by
        unfold recon condBias; rw [dite_eq_left he]
        cases hv : r.baseVal e <;> simp [he]
    have h2 : ∏ e : {e : E // e ∉ r.ordSet},
        (if recon hr σ e.val = true then condBias p r.ordSet r.baseVal e.val
          else 1 - condBias p r.ordSet r.baseVal e.val) =
        ∏ u : RawSiteIdx r,
          (if σ u = true then p (rawSiteEdge r u) else 1 - p (rawSiteEdge r u)) := by
      refine (Fintype.prod_equiv (rawSiteEquiv hr) _ _ fun u => ?_).symm
      have hnm : rawSiteEdge r u ∉ r.ordSet := hr.disjoint_ord _ (rawSiteEdge_mem_supList r u)
      have hv : ((rawSiteEquiv hr) u).val = rawSiteEdge r u := rfl
      rw [hv, recon_rawSiteEdge hr σ u]
      simp [condBias, hnm]
    have h1' : (∏ e ∈ @univ {e : E // e ∈ r.ordSet} (Subtype.fintype fun e => e ∈ r.ordSet),
        (if recon hr σ e.val = true then condBias p r.ordSet r.baseVal e.val
          else 1 - condBias p r.ordSet r.baseVal e.val)) = 1 := by
      convert h1
    rw [h1', one_mul]
    exact h2.symm
  · intro α _ hne
    have hex : ∃ e : {e : E // e ∈ r.ordSet}, α e ≠ r.baseVal e.val := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨⟨e₀, he₀⟩, hdiff⟩ := hex
    have hzero : bernWeight (condBias p r.ordSet r.baseVal) (eqv.symm (α, σ)) = 0 := by
      rw [bernWeight]
      refine prod_eq_zero (mem_univ e₀) ?_
      have hv : eqv.symm (α, σ) e₀ = α ⟨e₀, he₀⟩ := dite_eq_left he₀
      rw [hv]
      cases hα : α ⟨e₀, he₀⟩ <;> cases hb : r.baseVal e₀ <;> simp_all [condBias]
    rw [hzero, zero_mul]
  · intro h; exact absurd (mem_univ _) h

/-- Per-leaf base contact graph on `pt.L ⊕ RawSiteIdx r`: two vertices are adjacent iff their
associated vertex sets in `G` meet a common `r.baseVal`-cluster. -/
def leafBaseGraph (pt : PortTriple m T) (G : Network V E) (f : T → V) (r : SupLeafRec m E) :
    SimpleGraph (pt.L ⊕ RawSiteIdx r) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl l₁, .inl l₂ => G.conn r.baseVal (f l₁.val) (f l₂.val)
    | .inl l, .inr s => ∃ w ∈ G.members (rawSiteEdge r s), G.conn r.baseVal (f l.val) w
    | .inr s₁, .inr s₂ =>
        ∃ w₁ ∈ G.members (rawSiteEdge r s₁), ∃ w₂ ∈ G.members (rawSiteEdge r s₂),
          G.conn r.baseVal w₁ w₂
    | _, _ => False

/-- Full unadjusted graph on `(pt.L ⊕ Fin m) ⊕ RawSiteIdx r` attaching mark `i` to port `i`'s
raw sites. -/
def leafFullGraph (pt : PortTriple m T) (G : Network V E) (f : T → V) (r : SupLeafRec m E) :
    SimpleGraph ((pt.L ⊕ Fin m) ⊕ RawSiteIdx r) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl (.inl l₁), .inl (.inl l₂) => (leafBaseGraph pt G f r).Adj (.inl l₁) (.inl l₂)
    | .inl (.inl l), .inr s => (leafBaseGraph pt G f r).Adj (.inl l) (.inr s)
    | .inl (.inr i), .inr s => s.1 = i
    | .inr s₁, .inr s₂ => (leafBaseGraph pt G f r).Adj (.inr s₁) (.inr s₂)
    | _, _ => False

/-- Unadjusted observation at leaf `r` under raw site bits `σ`. -/
def leafBaseObs (pt : PortTriple m T) (G : Network V E) (f : T → V) (r : SupLeafRec m E)
    (σ : RawSiteIdx r → Bool) : PortObs m pt.L :=
  (fun i => decide (∃ s : Fin (portEdges r i).length, σ ⟨i, s⟩ = true),
    (siteConn (leafFullGraph pt G f r) (Sum.elim (fun _ => true) σ)).comap Sum.inl)

private theorem leafFullGraph_reflects_conn {pt : PortTriple m T} {G : Network V E}
    {f : T → V} {p : E → ℝ} {r : SupLeafRec m E} (hr : LeafInv pt G f p r)
    (σ : RawSiteIdx r → Bool) (x y : pt.L ⊕ Fin m)
    (hsc : siteConn (leafFullGraph pt G f r) (Sum.elim (fun _ => true) σ) (.inl x) (.inl y)) :
    G.conn (recon hr σ) (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) x)
      (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) y) := by
  classical
  set ω := recon hr σ
  set openF : (pt.L ⊕ Fin m) ⊕ RawSiteIdx r → Bool := Sum.elim (fun _ => true) σ
  have hle_ω : r.baseVal ≤ ω := baseVal_le_recon hr σ
  -- Every raw site edge meets the `r.baseVal`-cluster of its mark `B u.1`.
  have htouch : ∀ u : RawSiteIdx r,
      ∃ w ∈ G.members (rawSiteEdge r u), G.conn r.baseVal (f (pt.B u.1)) w :=
    fun u => hr.touches_mark _ (rawSiteEdge_mem_supList r u)
  let repV : (pt.L ⊕ Fin m) ⊕ RawSiteIdx r → V := fun u =>
    match u with
    | .inl (.inl l) => f l.val
    | .inl (.inr i) => f (pt.B i)
    | .inr s => (htouch s).choose
  have hrep_mem : ∀ s : RawSiteIdx r, repV (.inr s) ∈ G.members (rawSiteEdge r s) :=
    fun s => (htouch s).choose_spec.1
  have hrep_conn : ∀ s : RawSiteIdx r, G.conn r.baseVal (f (pt.B s.1)) (repV (.inr s)) :=
    fun s => (htouch s).choose_spec.2
  have hle_G : siteConn (leafFullGraph pt G f r) openF ≤ (G.conn ω).comap repV := by
    refine Setoid.eqvGen_le fun a b ⟨hab, ha, hb⟩ => ?_
    change G.conn ω (repV a) (repV b)
    have hStep : ∀ u v : (pt.L ⊕ Fin m) ⊕ RawSiteIdx r,
        openF u = true → openF v = true →
        (match u, v with
          | .inl (.inl l₁), .inl (.inl l₂) => (leafBaseGraph pt G f r).Adj (.inl l₁) (.inl l₂)
          | .inl (.inl l), .inr s => (leafBaseGraph pt G f r).Adj (.inl l) (.inr s)
          | .inl (.inr i), .inr s => s.1 = i
          | .inr s₁, .inr s₂ => (leafBaseGraph pt G f r).Adj (.inr s₁) (.inr s₂)
          | _, _ => False) →
        G.conn ω (repV u) (repV v) := by
      intro u v hu hv hrel
      match u, v with
      | .inl (.inl l₁), .inl (.inl l₂) =>
        obtain ⟨_, h1 | h1⟩ := (SimpleGraph.fromRel_adj ..).1 hrel
        · exact G.conn_mono hle_ω h1
        · exact G.conn_mono hle_ω ((G.conn r.baseVal).symm' h1)
      | .inl (.inl l₁), .inr s₂ =>
        obtain ⟨_, ⟨w, hw, hlw⟩ | h1⟩ := (SimpleGraph.fromRel_adj ..).1 hrel
        · have hωs : ω (rawSiteEdge r s₂) = true := by
            change recon hr σ (rawSiteEdge r s₂) = true
            rw [recon_rawSiteEdge hr σ s₂]; exact hv
          exact (G.conn ω).trans' (G.conn_mono hle_ω hlw)
            (Network.conn_of_mem_members hωs hw (hrep_mem s₂))
        · exact h1.elim
      | .inl (.inr i), .inr s₂ =>
        dsimp only at hrel; subst hrel
        exact G.conn_mono hle_ω (hrep_conn s₂)
      | .inr s₁, .inr s₂ =>
        have hω1 : ω (rawSiteEdge r s₁) = true := by
          change recon hr σ (rawSiteEdge r s₁) = true
          rw [recon_rawSiteEdge hr σ s₁]; exact hu
        have hω2 : ω (rawSiteEdge r s₂) = true := by
          change recon hr σ (rawSiteEdge r s₂) = true
          rw [recon_rawSiteEdge hr σ s₂]; exact hv
        obtain ⟨_, ⟨w₁, hw₁, w₂, hw₂, h12⟩ | ⟨w₂, hw₂, w₁, hw₁, h21⟩⟩ :=
          (SimpleGraph.fromRel_adj ..).1 hrel
        · exact (G.conn ω).trans' (Network.conn_of_mem_members hω1 (hrep_mem s₁) hw₁)
            ((G.conn ω).trans' (G.conn_mono hle_ω h12)
              (Network.conn_of_mem_members hω2 hw₂ (hrep_mem s₂)))
        · exact (G.conn ω).trans' (Network.conn_of_mem_members hω1 (hrep_mem s₁) hw₁)
            ((G.conn ω).trans' (G.conn_mono hle_ω ((G.conn r.baseVal).symm' h21))
              (Network.conn_of_mem_members hω2 hw₂ (hrep_mem s₂)))
      | .inl (.inl _), .inl (.inr _) => exact hrel.elim
      | .inl (.inr _), .inl (.inl _) => exact hrel.elim
      | .inl (.inr _), .inl (.inr _) => exact hrel.elim
      | .inr _, .inl (.inl _) => exact hrel.elim
      | .inr _, .inl (.inr _) => exact hrel.elim
    obtain ⟨_, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hab
    · exact hStep a b ha hb hrel
    · exact (G.conn ω).symm' (hStep b a hb ha hrel)
  have hres := hle_G hsc
  cases x <;> cases y <;> exact hres

/-- **Exact graph identity**: whenever guards match (`G_i = H_i`) and no mark leaks in
`ω = recon hr σ`, `pt.obs G f ω` agrees identically with `leafBaseObs pt G f r σ`. -/
theorem obs_recon_eq_leafBaseObs {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (σ : RawSiteIdx r → Bool)
    (hguard : ∀ i : Fin m, G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) ↔
      ∃ s : Fin (portEdges r i).length, σ ⟨i, s⟩ = true)
    (hnoleak : ∀ i : Fin m, ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) →
      (∀ j : Fin m, j ≠ i → ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.B j))) ∧
      (∀ l ∈ pt.L, ¬G.conn (recon hr σ) (f (pt.B i)) (f l))) :
    pt.obs G f (recon hr σ) = leafBaseObs pt G f r σ := by
  classical
  set ω := recon hr σ
  set openF : (pt.L ⊕ Fin m) ⊕ RawSiteIdx r → Bool := Sum.elim (fun _ => true) σ
  have hle_ω : r.baseVal ≤ ω := baseVal_le_recon hr σ
  -- Every raw site edge meets the `r.baseVal`-cluster of its mark `B u.1`.
  have htouch : ∀ u : RawSiteIdx r,
      ∃ w ∈ G.members (rawSiteEdge r u), G.conn r.baseVal (f (pt.B u.1)) w :=
    fun u => hr.touches_mark _ (rawSiteEdge_mem_supList r u)
  refine Prod.ext (funext fun i => ?_) ?_
  · exact decide_eq_decide.2 (hguard i)
  · ext x y
    change G.conn ω (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) x)
        (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) y) ↔
      siteConn (leafFullGraph pt G f r) openF (.inl x) (.inl y)
    constructor
    · -- Relate vertices through open anchors in the contact graph.
      intro hconn
      by_cases hxy : x = y
      · subst hxy; exact Setoid.refl' _ _
      let reaches (u : pt.L ⊕ RawSiteIdx r) (a : V) : Prop :=
        match u with
        | .inl l => G.conn r.baseVal (f l.val) a
        | .inr s => σ s = true ∧ ∃ w ∈ G.members (rawSiteEdge r s), G.conn r.baseVal w a
      let emb : pt.L ⊕ RawSiteIdx r → (pt.L ⊕ Fin m) ⊕ RawSiteIdx r :=
        Sum.elim (fun l => .inl (.inl l)) Sum.inr
      have hemb_open : ∀ u a, reaches u a → openF (emb u) = true := by
        rintro (l | s) a hr'
        · rfl
        · exact hr'.1
      have hmeet_conn : ∀ u v a, reaches u a → reaches v a →
          siteConn (leafFullGraph pt G f r) openF (emb u) (emb v) := by
        intro u v a hu hv
        by_cases huv : u = v
        · subst huv; exact Setoid.refl' _ _
        refine .rel _ _ ⟨?_, hemb_open u a hu, hemb_open v a hv⟩
        match u, v with
        | .inl l₁, .inl l₂ =>
          have h12 : G.conn r.baseVal (f l₁.val) (f l₂.val) :=
            (G.conn r.baseVal).trans' hu ((G.conn r.baseVal).symm' hv)
          exact (SimpleGraph.fromRel_adj ..).2
            ⟨fun h => huv (congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj h))),
              .inl ((SimpleGraph.fromRel_adj ..).2 ⟨huv, .inl h12⟩)⟩
        | .inl l₁, .inr s₂ =>
          obtain ⟨_, w₂, hw₂, hwa⟩ := hv
          have h12 : G.conn r.baseVal (f l₁.val) w₂ :=
            (G.conn r.baseVal).trans' hu ((G.conn r.baseVal).symm' hwa)
          exact (SimpleGraph.fromRel_adj ..).2
            ⟨by simp [emb], .inl ((SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl ⟨w₂, hw₂, h12⟩⟩)⟩
        | .inr s₁, .inl l₂ =>
          obtain ⟨_, w₁, hw₁, hwa⟩ := hu
          have h21 : G.conn r.baseVal (f l₂.val) w₁ :=
            (G.conn r.baseVal).trans' hv ((G.conn r.baseVal).symm' hwa)
          exact (SimpleGraph.fromRel_adj ..).2
            ⟨by simp [emb], .inr ((SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl ⟨w₁, hw₁, h21⟩⟩)⟩
        | .inr s₁, .inr s₂ =>
          obtain ⟨_, w₁, hw₁, hw1a⟩ := hu
          obtain ⟨_, w₂, hw₂, hw2a⟩ := hv
          have h12 : G.conn r.baseVal w₁ w₂ :=
            (G.conn r.baseVal).trans' hw1a ((G.conn r.baseVal).symm' hw2a)
          exact (SimpleGraph.fromRel_adj ..).2
            ⟨fun h => huv (congrArg Sum.inr (Sum.inr.inj h)),
              .inl ((SimpleGraph.fromRel_adj ..).2 ⟨huv, .inl ⟨w₁, hw₁, w₂, hw₂, h12⟩⟩)⟩
      let R : Setoid V :=
        { r := fun a b => G.conn r.baseVal a b ∨
            ∃ u v : pt.L ⊕ RawSiteIdx r, reaches u a ∧ reaches v b ∧
              siteConn (leafFullGraph pt G f r) openF (emb u) (emb v)
          iseqv :=
            ⟨fun a => .inl (Setoid.refl' _ _),
             fun {a b} h => h.elim (fun h1 => .inl ((G.conn _).symm' h1))
               fun ⟨u, v, hu, hv, hsc⟩ => .inr ⟨v, u, hv, hu, Setoid.symm' _ hsc⟩,
             fun {a b c} h1 h2 => by
              have hreaches_trans : ∀ u p q, reaches u p → G.conn r.baseVal p q → reaches u q := by
                rintro (l | s) p q hu hpq
                · exact (G.conn r.baseVal).trans' hu hpq
                · obtain ⟨hs, w, hw, hwp⟩ := hu
                  exact ⟨hs, w, hw, (G.conn r.baseVal).trans' hwp hpq⟩
              rcases h1 with h1 | ⟨u₁, v₁, hu₁, hv₁, hsc₁⟩ <;>
                rcases h2 with h2 | ⟨u₂, v₂, hu₂, hv₂, hsc₂⟩
              · exact .inl ((G.conn r.baseVal).trans' h1 h2)
              · exact .inr ⟨u₂, v₂, hreaches_trans u₂ _ _ hu₂ ((G.conn r.baseVal).symm' h1),
                  hv₂, hsc₂⟩
              · exact .inr ⟨u₁, v₁, hu₁, hreaches_trans v₁ _ _ hv₁ h2, hsc₁⟩
              · exact .inr ⟨u₁, v₂, hu₁, hv₂, Setoid.trans' _ hsc₁
                  (Setoid.trans' _ (hmeet_conn v₁ u₂ b hv₁ hu₂) hsc₂)⟩⟩ }
      have hle_R : G.conn ω ≤ R := Setoid.eqvGen_le fun a b ⟨e, heω, ha, hb⟩ => by
        by_cases he : e ∈ r.ordSet
        · have hbase : r.baseVal e = true := by
            have : ω e = r.baseVal e := dite_eq_left he
            exact this ▸ heω
          exact .inl (Network.conn_of_mem_members hbase ha hb)
        · set u : RawSiteIdx r := (rawSiteEquiv hr).symm ⟨e, he⟩
          have hedge : rawSiteEdge r u = e :=
            congrArg Subtype.val ((rawSiteEquiv hr).apply_symm_apply ⟨e, he⟩)
          have hσu : σ u = true := by
            have h1 : ω e = σ u := by unfold ω recon; rw [dite_eq_right he]
            exact h1 ▸ heω
          exact .inr ⟨.inr u, .inr u,
            ⟨hσu, a, hedge ▸ ha, Setoid.refl' _ _⟩,
            ⟨hσu, b, hedge ▸ hb, Setoid.refl' _ _⟩, Setoid.refl' _ _⟩
      -- Attach an open anchor `u_x, u_y` to both `x` and `y` using `hnoleak` and `hguard`
      have hanchor : ∀ z : pt.L ⊕ Fin m,
          (∃ w : pt.L ⊕ Fin m, w ≠ z ∧
            G.conn ω (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) z)
              (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) w)) →
          ∃ u : pt.L ⊕ RawSiteIdx r,
            reaches u (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) z) ∧
            siteConn (leafFullGraph pt G f r) openF (.inl z) (emb u) := by
        rintro (l | i) ⟨w, hwz, hzw⟩
        · exact ⟨.inl l, Setoid.refl' _ _, Setoid.refl' _ _⟩
        · have hGi : G.conn ω (f (pt.B i)) (f (pt.A i)) := by
            by_contra hng
            rcases w with l' | j
            · exact (hnoleak i hng).2 l'.val l'.property hzw
            · exact (hnoleak i hng).1 j (fun hEq => hwz (congrArg Sum.inr hEq)) hzw
          obtain ⟨s, hs⟩ := (hguard i).1 hGi
          obtain ⟨v₀, hv₀, hbv⟩ := htouch ⟨i, s⟩
          have hmark_adj : siteConn (leafFullGraph pt G f r) openF (.inl (.inr i)) (.inr ⟨i, s⟩) :=
            .rel _ _ ⟨(SimpleGraph.fromRel_adj ..).2 ⟨by simp, .inl rfl⟩, rfl, hs⟩
          exact ⟨.inr ⟨i, s⟩, ⟨hs, v₀, hv₀, (G.conn r.baseVal).symm' hbv⟩, hmark_adj⟩
      obtain ⟨ux, hux, hscx⟩ := hanchor x ⟨y, Ne.symm hxy, hconn⟩
      obtain ⟨uy, huy, hscy⟩ := hanchor y ⟨x, hxy, (G.conn ω).symm' hconn⟩
      rcases hle_R hconn with hbase | ⟨u, v, hu, hv, hsc⟩
      · have hux' : reaches ux (Sum.elim (fun l : pt.L => f l.val) (fun i => f (pt.B i)) y) := by
          cases ux with
          | inl l => exact (G.conn r.baseVal).trans' hux hbase
          | inr s =>
            obtain ⟨hs, w, hw, hwx⟩ := hux
            exact ⟨hs, w, hw, (G.conn r.baseVal).trans' hwx hbase⟩
        exact Setoid.trans' _ hscx (Setoid.trans' _ (hmeet_conn ux uy _ hux' huy)
          (Setoid.symm' _ hscy))
      · exact Setoid.trans' _ hscx (Setoid.trans' _ (hmeet_conn ux u _ hux hu)
          (Setoid.trans' _ hsc (Setoid.trans' _ (hmeet_conn v uy _ hv huy) (Setoid.symm' _ hscy))))
    · exact leafFullGraph_reflects_conn hr σ x y

omit [Fintype E] [DecidableEq E] in
/-- Raw product `∏ s, (1 - p (rawSiteEdge r ⟨i, s⟩))` equals `portMissProb p r.supList i`. -/
theorem prod_one_sub_rawSiteEdge (p : E → ℝ) (r : SupLeafRec m E) (i : Fin m) :
    ∏ s : Fin (portEdges r i).length, (1 - p (rawSiteEdge r ⟨i, s⟩)) =
      portMissProb p r.supList i := by
  have h1 : ∏ s : Fin (portEdges r i).length, (1 - p (rawSiteEdge r ⟨i, s⟩)) =
      ((portEdges r i).map fun e => 1 - p e).prod := by
    rw [← Fin.prod_univ_getElem]
    exact Fintype.prod_equiv (finCongr (List.length_map _).symm) _ _ fun s => by
      simp [rawSiteEdge, finCongr]
  rw [h1, portMissProb, portEdges, List.map_map]
  rfl

/-- Per-leaf lifted graph adding one isolated dummy site `Fin.last` per port. -/
def leafLiftGraph (pt : PortTriple m T) (G : Network V E) (f : T → V) (r : SupLeafRec m E) :
    SimpleGraph (pt.L ⊕ Σ i : Fin m, Fin ((portEdges r i).length + 1)) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl l₁, .inl l₂ => (leafBaseGraph pt G f r).Adj (.inl l₁) (.inl l₂)
    | .inl l, .inr ⟨i, s⟩ =>
        ∃ h : s.val < (portEdges r i).length,
          (leafBaseGraph pt G f r).Adj (.inl l) (.inr ⟨i, ⟨s.val, h⟩⟩)
    | .inr ⟨i, s₁⟩, .inr ⟨j, s₂⟩ =>
        ∃ (h₁ : s₁.val < (portEdges r i).length) (h₂ : s₂.val < (portEdges r j).length),
          (leafBaseGraph pt G f r).Adj (.inr ⟨i, ⟨s₁.val, h₁⟩⟩) (.inr ⟨j, ⟨s₂.val, h₂⟩⟩)
    | _, _ => False

/-- Per-leaf rate-adjustment shift: replacing raw site biases by adjusted site biases shifts any
`[-1, 1]`-bounded observable by at most `6 * ∑ i, |s_i(r) - t i|`. -/
theorem abs_rawExp_sub_adjusted_le {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r)
    {t : Fin m → ℝ}
    (q : (i : Fin m) → Fin ((portEdges r i).length + 1) → ℝ)
    (hq_bias : ∀ i, IsBias (q i))
    (hq_dist : ∀ i, (∑ s : Fin (portEdges r i).length,
        |p (rawSiteEdge r ⟨i, s⟩) - q i s.castSucc|) +
        q i (Fin.last (portEdges r i).length) ≤ 3 * |portHitProb p r.supList i - t i|)
    (g' : SimpleGraph ((pt.L ⊕ Fin m) ⊕ Σ i : Fin m, Fin ((portEdges r i).length + 1)))
    (hg' : g' = SimpleGraph.fromRel fun u v => match u, v with
      | .inl (.inl l₁), .inl (.inl l₂) => (leafLiftGraph pt G f r).Adj (.inl l₁) (.inl l₂)
      | .inl (.inl l), .inr s => (leafLiftGraph pt G f r).Adj (.inl l) (.inr s)
      | .inl (.inr i), .inr s => s.1 = i
      | .inr s₁, .inr s₂ => (leafLiftGraph pt G f r).Adj (.inr s₁) (.inr s₂)
      | _, _ => False)
    {φ : PortObs m pt.L → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    let SiteIdx' := Σ i : Fin m, Fin ((portEdges r i).length + 1)
    let obs' : (SiteIdx' → Bool) → PortObs m pt.L := fun σ =>
      (fun i => decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true),
        (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl)
    |bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u)) (fun σ => φ (leafBaseObs pt G f r σ)) -
      bernExp (fun u : SiteIdx' => q u.1 u.2) (fun σ => φ (obs' σ))| ≤
      6 * ∑ i : Fin m, |portHitProb p r.supList i - t i| := by
  -- Construct a single-environment `ContactExperiment` at leaf `r` with rates `s_i(r)` and invoke
  -- `ContactExperiment.abs_condExp_adjustRates_sub_le` directly!
  let s : Fin m → ℝ := fun i => portHitProb p r.supList i
  have hs_mem : ∀ i, s i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i =>
    ⟨(portHitProb_mem_Icc hp r.supList i).1,
      (portHitProb_le_largeWeightSum hp r.supList i).trans (by linarith [hr.largeWeight_lt])⟩
  let ce₀ : ContactExperiment m pt.L s :=
    { Env := Unit
      fintypeEnv := inferInstance
      decEqEnv := inferInstance
      envW := fun _ => 1
      envW_nonneg := fun _ => zero_le_one
      sum_envW := by simp
      numSites := fun _ i => (portEdges r i).length
      siteP := fun _ i s₀ => p (rawSiteEdge r ⟨i, s₀⟩)
      siteP_mem := fun _ i s₀ => hp _
      prod_one_sub_siteP := fun _ i => by
        rw [prod_one_sub_rawSiteEdge]; unfold s portHitProb; ring
      graph := fun _ => leafBaseGraph pt G f r }
  -- Use `abs_bernExp_sub_bernExp_le` with `p₀` zero-padded at `Fin.last`
  dsimp only
  let SiteIdx' := Σ i : Fin m, Fin ((portEdges r i).length + 1)
  let p₀ : SiteIdx' → ℝ := fun ⟨i, s₀⟩ =>
    if h : s₀.val < (portEdges r i).length then p (rawSiteEdge r ⟨i, ⟨s₀.val, h⟩⟩) else 0
  have hp₀ : IsBias p₀ := fun ⟨i, s₀⟩ => by
    dsimp [p₀]; split_ifs with h
    · exact hp _
    · exact ⟨le_rfl, zero_le_one⟩
  let obs' : (SiteIdx' → Bool) → PortObs m pt.L := fun σ =>
    (fun i => decide (∃ s₀ : Fin ((portEdges r i).length + 1), σ ⟨i, s₀⟩ = true),
      (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl)
  have hmid : bernExp p₀ (fun σ => φ (obs' σ)) =
      bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => φ (leafBaseObs pt G f r σ)) := by
    have hself := ce₀.abs_condExp_adjustRates_sub_le hs_mem hs_mem hφ ()
    have hdist0 : ∑ i : Fin m, |s i - s i| = 0 := by simp
    rw [hdist0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hself
    have hq_eq : ∀ u : SiteIdx', ce₀.adjustedSiteP hs_mem hs_mem () u.1 u.2 = p₀ u :=
      fun ⟨i, s₀⟩ => by
      have hsp := (ce₀.adjustedSiteP_spec hs_mem hs_mem () i).2.2
      simp only [sub_self, abs_zero, mul_zero] at hsp
      have hnn1 : 0 ≤ ∑ k : Fin (ce₀.numSites () i),
          |ce₀.siteP () i k - ce₀.adjustedSiteP hs_mem hs_mem () i k.castSucc| :=
        sum_nonneg fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ ce₀.adjustedSiteP hs_mem hs_mem () i (Fin.last (ce₀.numSites () i)) :=
        ((ce₀.adjustedSiteP_spec hs_mem hs_mem () i).1 _).1
      have hsum0 : ∑ k : Fin (ce₀.numSites () i),
          |ce₀.siteP () i k - ce₀.adjustedSiteP hs_mem hs_mem () i k.castSucc| = 0 := by linarith
      have hlast0 : ce₀.adjustedSiteP hs_mem hs_mem () i (Fin.last (ce₀.numSites () i)) = 0 := by
        linarith
      dsimp [p₀]
      by_cases hlt : s₀.val < (portEdges r i).length
      · rw [dite_eq_left hlt]
        have hk : s₀ = (⟨s₀.val, hlt⟩ : Fin (ce₀.numSites () i)).castSucc := Fin.ext rfl
        have hq_k : ce₀.adjustedSiteP hs_mem hs_mem () i s₀ =
            ce₀.adjustedSiteP hs_mem hs_mem () i
              (⟨s₀.val, hlt⟩ : Fin (ce₀.numSites () i)).castSucc :=
          congrArg _ hk
        rw [hq_k]
        have hterm := (sum_eq_zero_iff_of_nonneg fun k _ => abs_nonneg _).1 hsum0
          ⟨s₀.val, hlt⟩ (mem_univ _)
        rw [abs_eq_zero, sub_eq_zero] at hterm
        exact hterm.symm
      · rw [dite_eq_right hlt]
        have hk : s₀ = Fin.last (ce₀.numSites () i) :=
          Fin.ext (by dsimp [Fin.last, ce₀]; have := s₀.isLt; omega)
        have hq_k : ce₀.adjustedSiteP hs_mem hs_mem () i s₀ =
            ce₀.adjustedSiteP hs_mem hs_mem () i (Fin.last (ce₀.numSites () i)) := congrArg _ hk
        rw [hq_k]; exact hlast0
    have hself' : (ce₀.adjustRates hs_mem hs_mem).condExp φ () = ce₀.condExp φ () := hself.symm
    have hp_fun : p₀ = (ce₀.adjustRates hs_mem hs_mem).siteBias () :=
      funext fun u => (hq_eq u).symm
    have hlift_eq : (ce₀.adjustRates hs_mem hs_mem).graph () = leafLiftGraph pt G f r := by
      ext u v
      simp only [ContactExperiment.adjustRates, ContactExperiment.liftGraph, leafLiftGraph]
      rcases u with l₁ | ⟨i₁, s₁⟩ <;> rcases v with l₂ | ⟨i₂, s₂⟩ <;> exact Iff.rfl
    have hfull0_eq : ce₀.fullGraph () = leafFullGraph pt G f r := by
      ext u v
      simp only [ContactExperiment.fullGraph, leafFullGraph, SimpleGraph.fromRel_adj]
      rcases u with (l₁ | i₁) | s₁ <;> rcases v with (l₂ | i₂) | s₂ <;> exact Iff.rfl
    have hgraph_eq : (ce₀.adjustRates hs_mem hs_mem).fullGraph () = g' := by
      rw [hg']
      ext u v
      simp only [ContactExperiment.fullGraph, hlift_eq, SimpleGraph.fromRel_adj]
      rcases u with (l₁ | i₁) | s₁ <;> rcases v with (l₂ | i₂) | s₂ <;> exact Iff.rfl
    have hce₀_obs : ce₀.condExp φ () =
        bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
          (fun σ => φ (leafBaseObs pt G f r σ)) := by
      unfold ContactExperiment.condExp ContactExperiment.siteBias ContactExperiment.obs leafBaseObs
      refine bernExp_congr _ fun σ => congrArg φ (Prod.ext (funext fun i => ?_) ?_)
      · simp only [decide_eq_decide]; exact Iff.rfl
      · dsimp only; rw [hfull0_eq]
    rw [hp_fun, ← hce₀_obs, ← hself']
    unfold ContactExperiment.condExp ContactExperiment.obs
    refine bernExp_congr _ fun σ => congrArg φ (Prod.ext (funext fun i => ?_) ?_)
    · dsimp only [obs']; rfl
    · dsimp only [obs']; rw [hgraph_eq]; rfl
  rw [← hmid]
  have hq'_bias : IsBias (fun u : SiteIdx' => q u.1 u.2) := fun u => hq_bias u.1 u.2
  refine (ContactExperiment.abs_bernExp_sub_bernExp_le hp₀ hq'_bias
    (f := fun σ => φ (obs' σ)) fun σ => hφ _).trans ?_
  have hsum_eq : ∑ u : SiteIdx', |p₀ u - q u.1 u.2| =
      ∑ i : Fin m, ((∑ s₀ : Fin (portEdges r i).length,
          |p (rawSiteEdge r ⟨i, s₀⟩) - q i s₀.castSucc|) +
        q i (Fin.last (portEdges r i).length)) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl fun s₀ _ => ?_; simp [p₀, s₀.isLt]
    · simp only [p₀, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_sub, abs_neg, abs_of_nonneg (hq_bias i _).1]
  rw [hsum_eq]
  calc 2 * ∑ i, _ ≤ 2 * ∑ i, 3 * |portHitProb p r.supList i - t i| :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hq_dist i) zero_le_two
    _ = 6 * ∑ i, |portHitProb p r.supList i - t i| := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => by ring

end Percolation.SiteTrigger
