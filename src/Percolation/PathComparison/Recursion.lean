/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.PathComparison.ArrivalWeight

/-!
# Splitting a hyperedge incidence in a path exploration

At a vertex `x` of a hyperedge `e` we can stay at `x`, replacing its incidence by a new
marked vertex, or follow `e`, removing `x` from it and forcing the remaining edge open.
`arrivalMean_split` gives the two coefficients. The avoidance comparisons transport the
walk hypothesis to each branch. See `GUIDE.md` §5.6 and Feng (arXiv:2612.24674), Lemma 1.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq E]

/-! ### Invariance of `arrivalWeight` under injective vertex maps -/

/-- Pushing a partition forward along an injective map preserves `arrivalWeight`. -/
theorem _root_.Setoid.arrivalWeight_map {W : Type*} (r : Setoid V) (f : V ↪ W)
    (S A T : Finset V) (x : V) :
    (r.map f).arrivalWeight (S.map f) (A.map f) (T.map f) (f x) = r.arrivalWeight S A T x := by
  classical
  have hrel : ∀ u v : V, r.map f (f u) (f v) ↔ r u v := fun _ _ =>
    Setoid.map_rel_map_iff r f.injective
  have hA : (∃ a ∈ A.map f, r.map f (f x) a) ↔ ∃ a ∈ A, r x a := by
    simp only [mem_map, exists_exists_and_eq_and, hrel]
  have hT : (r.map f).Apart (insert (f x) (S.map f)) (T.map f) ↔ r.Apart (insert x S) T := by
    rw [← map_insert]
    simp only [Setoid.Apart, mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hrel]
  have hcls : ∀ s : V, {w | r.map f (f s) w} = f '' {v | r s v} := fun s => Set.ext fun w => by
    constructor
    · intro h
      by_cases hw : w ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hw
        exact ⟨v, (hrel s v).1 h, rfl⟩
      · exact ⟨s, r.refl' s, (Setoid.map_rel_iff_eq_of_notMem_range_right r hw).1 h⟩
    · rintro ⟨v, hv, rfl⟩
      exact (hrel s v).2 hv
  have hfc : (r.map f).freeClasses (S.map f) (A.map f) =
      (r.freeClasses S A).image (Set.image f) := by
    ext D
    simp only [Setoid.mem_freeClasses, mem_image, mem_map]
    constructor
    · rintro ⟨w, ⟨s, hs, rfl⟩, hA', rfl⟩
      refine ⟨{v | r s v}, ⟨s, hs,
        fun a ha hsa => hA' (f a) ⟨a, ha, rfl⟩ ((hrel s a).2 hsa), rfl⟩, (hcls s).symm⟩
    · rintro ⟨C, ⟨s, hs, hA', rfl⟩, rfl⟩
      refine ⟨f s, ⟨s, hs, rfl⟩, ?_, hcls s⟩
      rintro _ ⟨a, ha, rfl⟩ hsa
      exact hA' a ha ((hrel s a).1 hsa)
  have hw : (r.map f).freeWeight (S.map f) (A.map f) = r.freeWeight S A := by
    rw [Setoid.freeWeight_def, Setoid.freeWeight_def, hfc,
      card_image_of_injective _ (Set.image_injective.2 f.injective)]
  by_cases h : (∃ a ∈ A, r x a) ∧ r.Apart (insert x S) T
  · rw [Setoid.arrivalWeight_of_exists (hA.2 h.1) (hT.2 h.2),
      Setoid.arrivalWeight_of_exists h.1 h.2, hw]
  · rcases not_and_or.1 h with h | h
    · rw [Setoid.arrivalWeight_of_not_exists (hA.not.2 h), Setoid.arrivalWeight_of_not_exists h]
    · rw [Setoid.arrivalWeight_of_not_apart (hT.not.2 h), Setoid.arrivalWeight_of_not_apart h]

/-! ### Splitting a single incidence -/

/-- The mean arrival weight `E[2^{b_{S, A}}; x ∼ A, (S ∪ {x}) ≁ T]`. -/
noncomputable def arrivalMean [Fintype E] (G : Network V E) (p : E → ℝ) (S A T : Finset V)
    (x : V) : ℝ :=
  bernExp p fun ω => (G.conn ω).arrivalWeight S A T x

/-- The arrival mean averages the arrival weight over the independent edges. -/
theorem arrivalMean_def [Fintype E] (G : Network V E) (p : E → ℝ) (S A T : Finset V)
    (x : V) : G.arrivalMean p S A T x = bernExp p fun ω => (G.conn ω).arrivalWeight S A T x :=
  rfl

/-- Replace the incidence of `x` in hyperedge `e` by the fresh vertex `none : Option V`,
embedding all other vertices via `Option.some`. -/
def splitEdge [DecidableEq V] (G : Network V E) (e : E) (x : V) : Network (Option V) E where
  members f :=
    if f = e then insert none (((G.members e).erase x).map Function.Embedding.some)
    else (G.members f).map Function.Embedding.some

/-- The detached incidence is replaced by the new vertex. -/
@[simp]
theorem members_splitEdge_self [DecidableEq V] (G : Network V E) (e : E) (x : V) :
    (G.splitEdge e x).members e =
      insert none (((G.members e).erase x).map Function.Embedding.some) :=
  ite_eq_left rfl

/-- Every other edge is mapped by the inclusion of the original vertices. -/
@[simp]
theorem members_splitEdge_of_ne [DecidableEq V] (G : Network V E) {e f : E} (h : f ≠ e) (x : V) :
    (G.splitEdge e x).members f = (G.members f).map Function.Embedding.some :=
  ite_eq_right h

/-- Erasing `e` after `splitEdge e x` yields `(G.erase e).map some`. -/
theorem erase_splitEdge [DecidableEq V] (G : Network V E) (e : E) (x : V) :
    (G.splitEdge e x).erase e = (G.erase e).map Option.some := by
  ext f v
  rcases eq_or_ne f e with rfl | hfe
  · simp
  · simp [hfe, Function.Embedding.some]

/-- Total incidence count is unchanged by `splitEdge e x` when `x ∈ G.members e`. -/
theorem sum_card_members_splitEdge [Fintype E] [DecidableEq V] (G : Network V E) {e : E} {x : V}
    (hx : x ∈ G.members e) :
    ∑ f : E, #((G.splitEdge e x).members f) = ∑ f : E, #(G.members f) := by
  refine sum_congr rfl fun f _ => ?_
  rcases eq_or_ne f e with rfl | hfe
  · rw [members_splitEdge_self, card_insert_of_notMem (by simp), card_map, card_erase_of_mem hx]
    have hpos : 0 < #(G.members f) := card_pos.2 ⟨x, hx⟩
    omega
  · rw [members_splitEdge_of_ne G hfe, card_map]

/-- Rank bound is preserved by `splitEdge e x` when `x ∈ G.members e`. -/
theorem card_members_splitEdge_le [DecidableEq V] {G : Network V E} {k : ℕ}
    (hG : ∀ f, #(G.members f) ≤ k) {e : E} {x : V} (hx : x ∈ G.members e) (f : E) :
    #((G.splitEdge e x).members f) ≤ k := by
  rcases eq_or_ne f e with rfl | hfe
  · rw [members_splitEdge_self, card_insert_of_notMem (by simp), card_map, card_erase_of_mem hx]
    have hpos : 0 < #(G.members f) := card_pos.2 ⟨x, hx⟩
    have := hG f
    omega
  · rw [members_splitEdge_of_ne G hfe, card_map]
    exact hG f

/-- **One hyperedge incidence split.** Let `x ∈ G.members e` and `y ∈ (G.members e).erase x`. Then
`G.arrivalMean p S A T x` equals `1 / 2` times the arrival mean of `G.splitEdge e x` at `some x`
with `none` marked, plus `p e / 2` times the arrival mean of
`G.setMembers e ((G.members e).erase x)` with `e` forced open, `x` marked, and vertex `y`. -/
theorem arrivalMean_split [Fintype E] [DecidableEq V] (G : Network V E) (p : E → ℝ) {e : E}
    {x y : V} (hx : x ∈ G.members e) (hy : y ∈ (G.members e).erase x) (S A T : Finset V) :
    G.arrivalMean p S A T x =
      1 / 2 * (G.splitEdge e x).arrivalMean p
          (insert none (S.map Function.Embedding.some))
          (A.map Function.Embedding.some) (T.map Function.Embedding.some) (some x) +
        p e / 2 * (G.setMembers e ((G.members e).erase x)).arrivalMean
          (Function.update p e 1) (insert x S) A T y := by
  set Y : Finset V := (G.members e).erase x
  set emb : V ↪ Option V := Function.Embedding.some
  set r : (E → Bool) → Setoid V := fun ω => (G.erase e).conn ω ⊔ Setoid.block (Y : Set V)
  have hY_coe : (G.members e : Set V) = (Y : Set V) ∪ {x, y} := by
    ext v
    simp only [Set.mem_union, mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff, Y, mem_erase]
    constructor
    · intro hv
      rcases eq_or_ne v x with rfl | hvx
      · exact .inr (.inl rfl)
      · exact .inl ⟨hvx, hv⟩
    · rintro (⟨_, hv⟩ | rfl | rfl)
      exacts [hv, hx, (mem_erase.1 hy).2]
  have hblk_G : Setoid.block (G.members e : Set V) =
      Setoid.block (Y : Set V) ⊔ Setoid.block {x, y} := by
    rw [hY_coe, Setoid.block_sup_block_of_nonempty_inter ⟨y, mem_coe.2 hy, by simp⟩]
  have hG_split : G.arrivalMean p S A T x =
      (1 - p e) * (bernExp p fun ω => ((G.erase e).conn ω).arrivalWeight S A T x) +
        p e / 2 * (bernExp p fun ω => (r ω).arrivalWeight (insert x S) A T y) +
        p e / 2 * bernExp p fun ω => (r ω).arrivalWeight (insert y S) A T x := by
    have h1 := G.bernExp_conn_split p e fun s => s.arrivalWeight S A T x
    have hop : ∀ ω, ((G.erase e).conn ω ⊔ Setoid.block (G.members e : Set V)).arrivalWeight
        S A T x = ((r ω).arrivalWeight (insert x S) A T y +
          (r ω).arrivalWeight (insert y S) A T x) / 2 := fun ω => by
      rw [hblk_G, ← sup_assoc]
      exact Setoid.arrivalWeight_sup_block_pair
    simp only [hop] at h1
    rw [bernExp_div_const, bernExp_add] at h1
    change G.arrivalMean p S A T x = _ at h1
    linear_combination h1
  have hG''_erase : (G.setMembers e Y).erase e = G.erase e := by
    ext f v
    rcases eq_or_ne f e with rfl | hfe
    · simp
    · simp [hfe]
  have hG''_split : (G.setMembers e Y).arrivalMean (Function.update p e 1) (insert x S) A T y =
      bernExp p fun ω => (r ω).arrivalWeight (insert x S) A T y := by
    have h2 := (G.setMembers e Y).bernExp_conn_split (Function.update p e 1) e fun s =>
      s.arrivalWeight (insert x S) A T y
    simp only [Function.update_self, sub_self, zero_mul, zero_add, one_mul, hG''_erase,
      members_setMembers_self] at h2
    change (G.setMembers e Y).arrivalMean (Function.update p e 1) (insert x S) A T y = _ at h2
    rw [h2]
    let F : (E → Bool) → ℝ := fun ω =>
      (G.conn ω ⊔ Setoid.block (Y : Set V)).arrivalWeight (insert x S) A T y
    have hF : ∀ ω, ((G.erase e).conn ω ⊔ Setoid.block (Y : Set V)).arrivalWeight
        (insert x S) A T y = F (Function.update ω e false) := fun ω => by
      simp only [F, conn_erase]
    simp only [hF]
    exact (bernExp_update_bias p F e 1 false).trans (bernExp_congr p fun ω => (hF ω).symm)
  have hnone_iso : ∀ (s : Setoid V) (u : Option V), s.map Option.some none u → none = u :=
    fun s _ hu => (Setoid.map_rel_iff_eq_of_notMem_range s (by simp)).1 hu
  have hnone_mem : ∀ X : Finset V, none ∉ X.map emb := fun X => by simp [emb]
  have hblk_G' : Setoid.block (((G.splitEdge e x).members e : Finset (Option V)) : Set (Option V)) =
      (Setoid.block (Y : Set V)).map Option.some ⊔ Setoid.block {some y, none} := by
    have hne : (Option.some '' (Y : Set V) ∩ {some y, none}).Nonempty :=
      ⟨some y, ⟨y, mem_coe.2 hy, rfl⟩, Or.inl rfl⟩
    rw [Setoid.map_block, Setoid.block_sup_block_of_nonempty_inter hne]
    congr 1
    ext (v | v)
    · simp
    · simp only [members_splitEdge_self, mem_coe, mem_insert, mem_map, reduceCtorEq, false_or,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, Set.mem_union,
        Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, or_false]
      exact ⟨.inl, fun h => h.elim id fun h' => h' ▸ hy⟩
  have hG'_split : (G.splitEdge e x).arrivalMean p (insert none (S.map emb)) (A.map emb)
      (T.map emb) (some x) =
      2 * (1 - p e) * (bernExp p fun ω => ((G.erase e).conn ω).arrivalWeight S A T x) +
        p e * bernExp p fun ω => (r ω).arrivalWeight (insert y S) A T x := by
    have h3 := (G.splitEdge e x).bernExp_conn_split p e fun s =>
      s.arrivalWeight (insert none (S.map emb)) (A.map emb) (T.map emb) (some x)
    have hcl : ∀ ω, (((G.splitEdge e x).erase e).conn ω).arrivalWeight
        (insert none (S.map emb)) (A.map emb) (T.map emb) (some x) =
          2 * ((G.erase e).conn ω).arrivalWeight S A T x := fun ω => by
      rw [erase_splitEdge, conn_map, Setoid.arrivalWeight_insert_of_isolated (hnone_iso _)
        (hnone_mem S) (hnone_mem A) (hnone_mem T)]
      exact congrArg (2 * ·) (Setoid.arrivalWeight_map _ emb S A T x)
    have hinsert : insert (some y) (S.map emb) = (insert y S).map emb := by
      rw [map_insert]
      rfl
    have hop : ∀ ω, (((G.splitEdge e x).erase e).conn ω ⊔
        Setoid.block (((G.splitEdge e x).members e : Finset (Option V)) :
          Set (Option V))).arrivalWeight (insert none (S.map emb)) (A.map emb) (T.map emb)
        (some x) = (r ω).arrivalWeight (insert y S) A T x := fun ω => by
      rw [erase_splitEdge, conn_map, hblk_G', ← sup_assoc, ← Setoid.map_sup,
        Setoid.arrivalWeight_sup_block_isolated (hnone_iso _) (hnone_mem S) (hnone_mem A)
          (hnone_mem T) (by simp), hinsert]
      exact Setoid.arrivalWeight_map (r ω) emb (insert y S) A T x
    simp only [hcl, hop, bernExp_const_mul] at h3
    change (G.splitEdge e x).arrivalMean p _ _ _ _ = _ at h3
    linear_combination h3
  rw [hG_split, hG'_split, hG''_split]
  ring

/-! ### Walk reduction and avoidance comparison -/

/-- Any walk in `G.splitEdge e x` between embedded vertices `some u` and `some v` shortcuts
(eliminating visits to `none` inside `Y = (G.members e).erase x`) to a walk in `G` from `u` to `v`
whose vertices all appear (embedded via `some`) in the original walk. -/
theorem exists_walk_of_splitEdge [DecidableEq V] (G : Network V E) {e : E} {x u v : V}
    (γ' : ((G.splitEdge e x).openGraph fun _ => true).Walk (some u) (some v)) :
    ∃ γ : (G.openGraph fun _ => true).Walk u v, ∀ w ∈ γ.support, some w ∈ γ'.support := by
  have hmem_of : ∀ {f : E} {a : V},
      some a ∈ (G.splitEdge e x).members f → a ∈ G.members f := by
    intro f a ha
    rcases eq_or_ne f e with rfl | hfe
    · rw [members_splitEdge_self, mem_insert, mem_map] at ha
      rcases ha with h | ⟨b, hb, hba⟩
      · cases h
      · exact (mem_erase.1 (Option.some.inj hba ▸ hb)).2
    · rw [members_splitEdge_of_ne G hfe, mem_map] at ha
      obtain ⟨b, hb, hba⟩ := ha
      exact Option.some.inj hba ▸ hb
  have hadj_some : ∀ {a b : V},
      ((G.splitEdge e x).openGraph fun _ => true).Adj (some a) (some b) →
      (G.openGraph fun _ => true).Adj a b := fun h => by
    obtain ⟨hne, f, _, ha, hb⟩ := (G.splitEdge e x).openGraph_adj.1 h
    exact G.openGraph_adj.2
      ⟨fun heq => hne (congrArg some heq), f, rfl, hmem_of ha, hmem_of hb⟩
  have hmem_none : ∀ {a : V},
      ((G.splitEdge e x).openGraph fun _ => true).Adj (some a) none → a ∈ G.members e := by
    intro a h
    obtain ⟨_, f, _, ha, hnone⟩ := (G.splitEdge e x).openGraph_adj.1 h
    rcases eq_or_ne f e with rfl | hfe
    · exact hmem_of ha
    · rw [members_splitEdge_of_ne G hfe, mem_map] at hnone
      obtain ⟨_, _, hb⟩ := hnone
      cases hb
  induction hn : γ'.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  cases γ' with
  | nil =>
    exact ⟨.nil, fun w hw => by simpa using hw⟩
  | @cons _ z _ h₁ γ₁ =>
    cases z with
    | some w =>
      obtain ⟨δ, hδ⟩ := ih γ₁.length (hn ▸ Nat.lt_succ_self _) γ₁ rfl
      refine ⟨.cons (hadj_some h₁) δ, fun a ha => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha ⊢
      exact ha.imp (congrArg some) (hδ a)
    | none =>
      cases γ₁ with
      | @cons _ z₂ _ h₂ γ₂ =>
        cases z₂ with
        | none => exact absurd rfl h₂.ne
        | some w =>
          have hlt : γ₂.length < n := by
            rw [← hn]
            simp only [SimpleGraph.Walk.length_cons]
            omega
          obtain ⟨δ, hδ⟩ := ih γ₂.length hlt γ₂ rfl
          rcases eq_or_ne u w with rfl | huw
          · refine ⟨δ, fun a ha => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact .inr (.inr (hδ a ha))
          · have hadj : (G.openGraph fun _ => true).Adj u w :=
              G.openGraph_adj.2 ⟨huw, e, rfl, hmem_none h₁, hmem_none h₂.symm⟩
            refine ⟨.cons hadj δ, fun a ha => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha ⊢
            exact ha.imp (congrArg some) fun h => .inr (hδ a h)

/-- Avoidance probability in `G.splitEdge e x`: when `none ∈ U'`, `x ∈ U`, and `U.map some ⊆ U'`,
`G'.avoidProb p U' (T.map some) ≤ G.avoidProb p U T`. -/
theorem avoidProb_splitEdge_le [Fintype E] [DecidableEq V] [Fintype V] (G : Network V E)
    {p : E → ℝ} (hp : IsBias p) {e : E} {x : V} (hx : x ∈ G.members e) {U T : Finset V}
    {U' : Finset (Option V)} (hxU : x ∈ U) (hnone : none ∈ U')
    (hsub : U.map Function.Embedding.some ⊆ U') :
    (G.splitEdge e x).avoidProb p U' (T.map Function.Embedding.some) ≤ G.avoidProb p U T := by
  set emb : V ↪ Option V := Function.Embedding.some
  refine ((G.splitEdge e x).avoidProb_anti hp (insert_subset hnone hsub) Subset.rfl).trans_eq ?_
  have hmeet' : ¬Disjoint ((G.splitEdge e x).members e) (insert none (U.map emb)) :=
    not_disjoint_iff.2 ⟨none, by simp, by simp⟩
  have hmeet : ¬Disjoint (G.members e) U := not_disjoint_iff.2 ⟨x, hx, hxU⟩
  have hpeel' : (G.splitEdge e x).avoidProb p (insert none (U.map emb)) (T.map emb) =
      (1 - p e) * ((G.splitEdge e x).erase e).avoidProb p (insert none (U.map emb)) (T.map emb) +
        p e * ((G.splitEdge e x).erase e).avoidProb p
          (insert none (U.map emb) ∪ (G.splitEdge e x).members e) (T.map emb) := by
    rw [avoidProb_comm, avoidProb_comm _ p (insert none _), avoidProb_comm _ p (_ ∪ _),
      avoidProb_apply, avoidProb_apply, avoidProb_apply]
    exact (G.splitEdge e x).bernExp_cluster_peel p hmeet' fun K =>
      if Disjoint (T.map emb) K then 1 else 0
  have hpeel : G.avoidProb p U T = (1 - p e) * (G.erase e).avoidProb p U T +
      p e * (G.erase e).avoidProb p (U ∪ G.members e) T := by
    rw [G.avoidProb_comm p U T, (G.erase e).avoidProb_comm p U T,
      (G.erase e).avoidProb_comm p (U ∪ G.members e) T, avoidProb_apply, avoidProb_apply,
      avoidProb_apply]
    exact G.bernExp_cluster_peel p hmeet fun K => if Disjoint T K then 1 else 0
  have hmap : ∀ A : Finset V,
      ((G.erase e).map Option.some).avoidProb p (insert none (A.map emb)) (T.map emb) =
        (G.erase e).avoidProb p A T := fun A => by
    rw [avoidProb_apply, avoidProb_apply]
    refine bernExp_congr p fun ω => if_congr ?_ rfl rfl
    rw [disjoint_cluster_iff_apart, disjoint_cluster_iff_apart, conn_map]
    have hnoneT : ∀ t ∈ T.map emb, ¬((G.erase e).conn ω).map Option.some none t :=
      Setoid.forall_not_rel_of_notMem
        (fun _ hu => (Setoid.map_rel_iff_eq_of_notMem_range _ (by simp)).1 hu) (by simp [emb])
    rw [Setoid.apart_insert_left, and_iff_right hnoneT]
    simp only [Setoid.Apart, mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun _ _ => forall₂_congr fun _ _ =>
      not_congr (Setoid.map_rel_map_iff _ (Option.some_injective V))
  have hunion : insert none (U.map emb) ∪ (G.splitEdge e x).members e =
      insert none ((U ∪ G.members e).map emb) := by
    ext (v | v)
    · simp
    · simp only [members_splitEdge_self, mem_union, mem_insert, mem_map, mem_erase,
        reduceCtorEq, false_or, emb, Function.Embedding.some]
      rcases eq_or_ne v x with rfl | hvx
      · simp [hxU]
      · simp [hvx]
  rw [hpeel', hpeel, hunion, erase_splitEdge, hmap U, hmap (U ∪ G.members e)]

/-- Avoidance probability when `e` is replaced by the sure hyperedge `(G.members e).erase x`:
if `x ∈ U` and `y ∈ (G.members e).erase x ∩ U`, then
`G''.avoidProb (Function.update p e 1) U T ≤ G.avoidProb p U T`. -/
theorem avoidProb_setMembers_update_one_le [Fintype E] [DecidableEq V] [Fintype V]
    (G : Network V E) {p : E → ℝ} (hp : IsBias p) {e : E} {x y : V}
    (hx : x ∈ G.members e) (hy : y ∈ (G.members e).erase x) {U T : Finset V}
    (hxU : x ∈ U) (hyU : y ∈ U) :
    (G.setMembers e ((G.members e).erase x)).avoidProb (Function.update p e 1) U T ≤
      G.avoidProb p U T := by
  set G'' := G.setMembers e ((G.members e).erase x)
  have hG''_erase : G''.erase e = G.erase e := by
    ext f v
    rcases eq_or_ne f e with rfl | hfe
    · simp
    · simp [G'', hfe]
  have hunion : U ∪ G''.members e = U ∪ G.members e := by
    ext v
    simp only [G'', members_setMembers_self, mem_union, mem_erase]
    rcases eq_or_ne v x with rfl | hvx
    · simp [hxU]
    · simp [hvx]
  have hmeet'' : ¬Disjoint (G''.members e) U := not_disjoint_iff.2 ⟨y, by simp [G'', hy], hyU⟩
  have hmeet : ¬Disjoint (G.members e) U := not_disjoint_iff.2 ⟨x, hx, hxU⟩
  have h1 : G''.avoidProb (Function.update p e 1) U T =
      (G.erase e).avoidProb p (U ∪ G.members e) T := by
    rw [G''.avoidProb_comm _ U T, (G.erase e).avoidProb_comm p (U ∪ G.members e) T,
      avoidProb_apply, avoidProb_apply,
      G''.bernExp_cluster_update p hmeet'' (fun K => if Disjoint T K then 1 else 0) 1]
    simp only [sub_self, zero_mul, zero_add, one_mul, hG''_erase, hunion]
  have h2 : G.avoidProb p U T = (1 - p e) * (G.erase e).avoidProb p U T +
      p e * (G.erase e).avoidProb p (U ∪ G.members e) T := by
    rw [G.avoidProb_comm p U T, (G.erase e).avoidProb_comm p U T,
      (G.erase e).avoidProb_comm p (U ∪ G.members e) T, avoidProb_apply, avoidProb_apply,
      avoidProb_apply]
    exact G.bernExp_cluster_peel p hmeet fun K => if Disjoint T K then 1 else 0
  have hle : (G.erase e).avoidProb p (U ∪ G.members e) T ≤ (G.erase e).avoidProb p U T :=
    (G.erase e).avoidProb_anti hp subset_union_left Subset.rfl
  rw [h1, h2]
  have h1p : 0 ≤ 1 - p e := sub_nonneg.2 (hp e).2
  calc (G.erase e).avoidProb p (U ∪ G.members e) T
      = (1 - p e) * (G.erase e).avoidProb p (U ∪ G.members e) T +
          p e * (G.erase e).avoidProb p (U ∪ G.members e) T := by ring
    _ ≤ (1 - p e) * (G.erase e).avoidProb p U T +
          p e * (G.erase e).avoidProb p (U ∪ G.members e) T := by gcongr

end Percolation.Network
