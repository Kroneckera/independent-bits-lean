/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.ExploreTree
public import Percolation.Undecidability.Pair.SiteTrigger.HitProbability

/-!
# Weighted leaves and completion of the tree

The completion queries the remaining ordinary bits. The resulting weighted records cover all
edges and retain the mark incidence of every suppressed edge. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {E : Type*}

/-- Linear ordinary-query tree exposing every edge in `rem` in list order. -/
def ordChain : List E → ExpTree E (Fin m)
  | [] => .leaf
  | e :: es => .ord e (ordChain es) (ordChain es)

/-- A chain of fresh distinct ordinary queries is valid. -/
theorem ordChain_valid [DecidableEq E] {rem : List E} (hnd : rem.Nodup) :
    ∀ {S : Finset E}, (∀ e ∈ rem, e ∉ S) → (ordChain (m := m) rem).Valid S := by
  induction rem with
  | nil => intro S _; trivial
  | cons e es ih =>
    intro S hdisj
    rw [List.nodup_cons] at hnd
    have he : e ∉ S := hdisj e (List.mem_cons_self ..)
    have hdisj' : ∀ x ∈ es, x ∉ insert e S := fun x hx hm => by
      rcases mem_insert.1 hm with rfl | hS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hS
    exact ⟨he, ih hnd.2 hdisj', ih hnd.2 hdisj'⟩

/-- Complete a tree by querying all unexamined edges `univ \ S` as ordinary edges at every leaf. -/
noncomputable def completeTree [Fintype E] [DecidableEq E] :
    Finset E → ExpTree E (Fin m) → ExpTree E (Fin m)
  | S, .leaf => ordChain (univ \ S).toList
  | S, .ord e lo hi => .ord e (completeTree (insert e S) lo) (completeTree (insert e S) hi)
  | S, .large e i lo hi =>
      .large e i (completeTree (insert e S) lo) (completeTree (insert e S) hi)

/-- Completing a valid tree preserves validity. -/
theorem completeTree_valid [Fintype E] [DecidableEq E] :
    ∀ {S : Finset E} {t : ExpTree E (Fin m)}, t.Valid S → (completeTree S t).Valid S
  | S, .leaf, _ => ordChain_valid (Finset.nodup_toList _) fun e he => by
      rw [Finset.mem_toList, mem_sdiff] at he; exact he.2
  | S, .ord e lo hi, ⟨he, hlo, hhi⟩ =>
      ⟨he, completeTree_valid hlo, completeTree_valid hhi⟩
  | S, .large e i lo hi, ⟨he, hlo, hhi⟩ =>
      ⟨he, completeTree_valid hlo, completeTree_valid hhi⟩

/-- Ordinary completion preserves the suppressed conditional expectation. -/
theorem supExp_condOn_ordChain [Fintype E] [DecidableEq E] (p : E → ℝ)
    (h : List (E × Fin m) → (E → Bool) → ℝ) :
    ∀ {rem : List E}, rem.Nodup →
      ∀ {S S_ord : Finset E} (v : E → Bool) (U : List (E × Fin m)),
        (∀ e ∈ rem, e ∉ S_ord) →
        ExpTree.supExp p (fun _ S' v' U' => condOn p S' (h U') v') S S_ord v U (ordChain rem) =
          condOn p S_ord (h U) v
  | [], _, _, _, _, _, _ => rfl
  | e :: es, hnd, S, S_ord, v, U, hdisj => by
    rw [List.nodup_cons] at hnd
    have he : e ∉ S_ord := hdisj e (List.mem_cons_self ..)
    have hdisj' : ∀ x ∈ es, x ∉ insert e S_ord := fun x hx hm => by
      rcases mem_insert.1 hm with rfl | hS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hS
    simp only [ordChain, ExpTree.supExp]
    rw [supExp_condOn_ordChain p h hnd.2 _ U hdisj',
      supExp_condOn_ordChain p h hnd.2 _ U hdisj',
      ← ExpTree.condOn_split_update p he (h U) v]

/-- Completing ordinary queries preserves the conditional expectation at a leaf. -/
theorem supExp_condOn_completeTree [Fintype E] [DecidableEq E] (p : E → ℝ)
    (h : List (E × Fin m) → (E → Bool) → ℝ) :
    ∀ {S S_ord : Finset E} (v : E → Bool) (U : List (E × Fin m)) {t : ExpTree E (Fin m)},
      t.Valid S → S_ord ⊆ S →
      ExpTree.supExp p (fun _ S' v' U' => condOn p S' (h U') v') S S_ord v U (completeTree S t) =
        ExpTree.supExp p (fun _ S' v' U' => condOn p S' (h U') v') S S_ord v U t
  | S, S_ord, v, U, .leaf, _, hsub =>
      supExp_condOn_ordChain p h (Finset.nodup_toList _) v U fun e he hmem => by
        rw [Finset.mem_toList, mem_sdiff] at he; exact he.2 (hsub hmem)
  | S, S_ord, v, U, .ord e lo hi, ⟨_, hlo, hhi⟩, hsub => by
      simp only [completeTree, ExpTree.supExp]
      rw [supExp_condOn_completeTree p h _ U hhi (insert_subset_insert e hsub),
        supExp_condOn_completeTree p h _ U hlo (insert_subset_insert e hsub)]
  | S, S_ord, v, U, .large e i lo _, ⟨_, hlo, _⟩, hsub => by
      simp only [completeTree, ExpTree.supExp]
      exact supExp_condOn_completeTree p h _ _ hlo (hsub.trans (subset_insert e S))

/-- Completion preserves functionals of the suppressed list alone. -/
theorem supExp_U_only_completeTree [Fintype E] [DecidableEq E] (p : E → ℝ)
    (F : List (E × Fin m) → ℝ) {S S_ord : Finset E} (v : E → Bool) (U : List (E × Fin m))
    {t : ExpTree E (Fin m)} (ht : t.Valid S) (hsub : S_ord ⊆ S) :
    ExpTree.supExp p (fun _ _ _ U' => F U') S S_ord v U (completeTree S t) =
      ExpTree.supExp p (fun _ _ _ U' => F U') S S_ord v U t := by
  have h := supExp_condOn_completeTree p (fun U' _ => F U') v U ht hsub
  have hc : ∀ (S' : Finset E) (v' : E → Bool) (U' : List (E × Fin m)),
      condOn p S' (fun _ => F U') v' = F U' := fun S' v' U' => by
    rw [condOn_eq_bernExp_condBias, bernExp_const]
  simpa only [hc] using h

/-- One leaf record of the suppressed execution: `(S_ord, v_base, U, weight)`. -/
structure SupLeafRec (m : ℕ) (E : Type*) where
  /-- Revealed ordinary edges along this leaf path. -/
  ordSet : Finset E
  /-- Revealed ordinary values (`false` on suppressed large edges `U`). -/
  baseVal : E → Bool
  /-- Suppressed large queries `(e, i)` along this leaf path. -/
  supList : List (E × Fin m)
  /-- Suppressed probability weight of this leaf. -/
  weight : ℝ

/-- Enumerate all suppressed leaves of a decision tree `t`. -/
def supLeaves [DecidableEq E] (p : E → ℝ) :
    Finset E → (E → Bool) → List (E × Fin m) → ℝ → ExpTree E (Fin m) → List (SupLeafRec m E)
  | S_ord, v, U, w, .leaf => [⟨S_ord, v, U, w⟩]
  | S_ord, v, U, w, .ord e lo hi =>
      supLeaves p (insert e S_ord) (Function.update v e true) U (w * p e) hi ++
        supLeaves p (insert e S_ord) (Function.update v e false) U (w * (1 - p e)) lo
  | S_ord, v, U, w, .large e i lo _ =>
      supLeaves p S_ord (Function.update v e false) ((e, i) :: U) w lo

/-- Summing over the weighted records computes the suppressed expectation. -/
theorem sum_supLeaves [DecidableEq E] (p : E → ℝ)
    (F : Finset E → (E → Bool) → List (E × Fin m) → ℝ) :
    ∀ (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (w : ℝ) (t : ExpTree E (Fin m)),
      ((supLeaves p S_ord v U w t).map fun r => r.weight * F r.ordSet r.baseVal r.supList).sum =
        w * ExpTree.supExp p (fun _ S' v' U' => F S' v' U') S S_ord v U t
  | _, S_ord, v, U, w, .leaf => by simp [supLeaves, ExpTree.supExp]
  | S, S_ord, v, U, w, .ord e lo hi => by
      simp only [supLeaves, List.map_append, List.sum_append, ExpTree.supExp]
      rw [sum_supLeaves p F (insert e S) (insert e S_ord) (Function.update v e true) U (w * p e) hi,
        sum_supLeaves p F (insert e S) (insert e S_ord) (Function.update v e false) U
          (w * (1 - p e)) lo]
      ring
  | S, S_ord, v, U, w, .large e i lo _ => by
      simp only [supLeaves, ExpTree.supExp]
      exact sum_supLeaves p F (insert e S) S_ord (Function.update v e false) ((e, i) :: U) w lo

/-- Invariant satisfied by every leaf produced by `completeTree` applied to `exploreTree`. -/
structure LeafInv {T V : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ)
      (r : SupLeafRec m E) : Prop where
  weight_nonneg : 0 ≤ r.weight
  nodup_fst : (r.supList.map Prod.fst).Nodup
  disjoint_ord : ∀ x ∈ r.supList, x.1 ∉ r.ordSet
  cover_univ : ∀ e : E, e ∈ r.ordSet ∨ e ∈ r.supList.map Prod.fst
  baseVal_false : ∀ x ∈ r.supList, r.baseVal x.1 = false
  touches_mark : ∀ x ∈ r.supList, ∃ w ∈ G.members x.1, G.conn r.baseVal (f (pt.B x.2)) w
  largeWeight_lt : largeWeightSum p r.supList < 1 / 4 + 1 / 3

/-- `knownOpen` is monotone when inserting a fresh ordinary edge. -/
private lemma knownOpen_le_insert [DecidableEq E] {S : Finset E} {v : E → Bool} {e : E}
    (he : e ∉ S) (b : Bool) :
    knownOpen S v ≤ knownOpen (insert e S) (Function.update v e b) := by
  intro x
  unfold knownOpen
  by_cases hx : x ∈ S ∧ v x = true
  · have hxe : x ≠ e := fun hEq => he (hEq ▸ hx.1)
    rw [decide_eq_true hx, decide_eq_true ⟨mem_insert_of_mem hx.1, by simp [hxe, hx.2]⟩]
  · rw [decide_eq_false hx]; exact Bool.false_le _

/-- Leaf invariant preserved across `ordChain rem`. -/
private lemma supLeaves_ordChain_inv {T V : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V) {p : E → ℝ}
    (hp : IsBias p) :
    ∀ (rem : List E), rem.Nodup →
      ∀ (S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (w : ℝ),
        0 ≤ w → (U.map Prod.fst).Nodup →
        (∀ x ∈ U, x.1 ∉ S_ord ∧ x.1 ∉ rem ∧ v x.1 = false) →
        (∀ e ∈ rem, e ∉ S_ord) →
        (∀ e : E, e ∈ S_ord ∨ e ∈ rem ∨ e ∈ U.map Prod.fst) →
        (∀ x ∈ U, ∃ u ∈ G.members x.1, G.conn (knownOpen S_ord v) (f (pt.B x.2)) u) →
        largeWeightSum p U < 1 / 4 + 1 / 3 →
        ∀ r ∈ supLeaves p S_ord v U w (ordChain rem), LeafInv pt G f p r
  | [], _, S_ord, v, U, w, hw, hndU, hU, _, hcov, htouch, hls, r, hr => by
      simp only [ordChain, supLeaves, List.mem_singleton] at hr
      subst hr
      have hcov' : ∀ e : E, e ∈ S_ord ∨ e ∈ U.map Prod.fst := fun e => by
        rcases hcov e with h1 | h2 | h3
        · exact .inl h1
        · exact absurd h2 (List.not_mem_nil)
        · exact .inr h3
      have hko : knownOpen S_ord v = v := by
        funext e; unfold knownOpen
        by_cases he : e ∈ S_ord
        · cases hv : v e <;> simp [he]
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hcov' e).resolve_left he)
          simp [he, (hU x hx).2.2]
      exact ⟨hw, hndU, fun x hx => (hU x hx).1, hcov', fun x hx => (hU x hx).2.2,
        fun x hx => by have := htouch x hx; rwa [hko] at this, hls⟩
  | e :: es, hnd, S_ord, v, U, w, hw, hndU, hU, hrem, hcov, htouch, hls, r, hr => by
      rw [List.nodup_cons] at hnd
      have he_not : e ∉ S_ord := hrem e (List.mem_cons_self ..)
      simp only [ordChain, supLeaves, List.mem_append] at hr
      have hstep : ∀ (b : Bool) (w' : ℝ), 0 ≤ w' →
          r ∈ supLeaves p (insert e S_ord) (Function.update v e b) U w' (ordChain es) →
          LeafInv pt G f p r := fun b w' hw' hmem =>
        supLeaves_ordChain_inv pt G f hp es hnd.2 (insert e S_ord) (Function.update v e b) U w'
          hw' hndU
          (fun x hx => by
            have hxe : x.1 ≠ e := fun hEq => (hU x hx).2.1 (hEq ▸ List.mem_cons_self ..)
            refine ⟨fun hm => (mem_insert.1 hm).elim hxe (hU x hx).1,
              fun hm => (hU x hx).2.1 (List.mem_cons_of_mem _ hm), ?_⟩
            rw [Function.update_of_ne hxe]; exact (hU x hx).2.2)
          (fun x hx hm => (mem_insert.1 hm).elim (fun hEq => hnd.1 (hEq ▸ hx))
            (hrem x (List.mem_cons_of_mem _ hx)))
          (fun x => by
            rcases hcov x with h1 | h2 | h3
            · exact .inl (mem_insert_of_mem h1)
            · rcases List.mem_cons.1 h2 with rfl | h2'
              · exact .inl (mem_insert_self ..)
              · exact .inr (.inl h2')
            · exact .inr (.inr h3))
          (fun x hx => by
            obtain ⟨u, hu, hconn⟩ := htouch x hx
            exact ⟨u, hu, G.conn_mono (knownOpen_le_insert he_not b) hconn⟩)
          hls r hmem
      rcases hr with hr | hr
      · exact hstep true (w * p e) (mul_nonneg hw (hp e).1) hr
      · exact hstep false (w * (1 - p e)) (mul_nonneg hw (sub_nonneg.2 (hp e).2)) hr

private lemma knownOpen_of_suppressed [DecidableEq E] {S S_ord : Finset E} {v : E → Bool}
    {U : List (E × Fin m)} (hsub : S_ord ⊆ S)
    (hcovS : ∀ e ∈ S, e ∈ S_ord ∨ e ∈ U.map Prod.fst)
    (hU : ∀ x ∈ U, x.1 ∈ S ∧ x.1 ∉ S_ord ∧ v x.1 = false) :
    knownOpen S v = knownOpen S_ord v := by
  funext x; unfold knownOpen
  by_cases hx : x ∈ S_ord
  · simp [hx, hsub hx]
  · by_cases hxS : x ∈ S
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hcovS x hxS).resolve_left hx)
      simp [hx, hxS, (hU y hy).2.2]
    · simp [hx, hxS]

private lemma knownOpen_update [DecidableEq E] {S : Finset E} (v : E → Bool) {e : E}
    (he : e ∉ S) : knownOpen S (Function.update v e false) = knownOpen S v := by
  funext x
  by_cases hx : x ∈ S
  · have hxe : x ≠ e := fun h => he (h ▸ hx)
    simp [knownOpen, hx, hxe]
  · simp [knownOpen, hx]

/-- Leaf invariant preserved across `completeTree S (exploreTreeAux ...)`. -/
theorem supLeaves_exploreAux_inv {T V : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ)
    (τ : ℝ) {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (w : ℝ)
    (phase : ℕ) (largeSum : ℝ)
    (hw : 0 ≤ w) (hsub : S_ord ⊆ S) (hndU : (U.map Prod.fst).Nodup)
    (hcovS : ∀ e ∈ S, e ∈ S_ord ∨ e ∈ U.map Prod.fst)
    (hU : ∀ x ∈ U, x.1 ∈ S ∧ x.1 ∉ S_ord ∧ v x.1 = false)
    (htouch : ∀ x ∈ U, ∃ u ∈ G.members x.1, G.conn (knownOpen S_ord v) (f (pt.B x.2)) u)
    (hls_eq : largeWeightSum p U = largeSum) (hls_lt : largeSum < 1 / 4 + 1 / 3) :
    ∀ r ∈ supLeaves p S_ord v U w (completeTree S (exploreTreeAux pt G f p τ S v phase largeSum)),
      LeafInv pt G f p r := by
  classical
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]
    simp only [completeTree]
    refine supLeaves_ordChain_inv pt G f hp (univ \ S).toList (Finset.nodup_toList _)
      S_ord v U w hw hndU
      (fun x hx => ⟨(hU x hx).2.1, fun hm => by
        rw [Finset.mem_toList, mem_sdiff] at hm; exact hm.2 (hU x hx).1, (hU x hx).2.2⟩)
      (fun e he hmem => by rw [Finset.mem_toList, mem_sdiff] at he; exact he.2 (hsub hmem))
      (fun e => by
        by_cases he : e ∈ S
        · rcases hcovS e he with h1 | h2
          · exact .inl h1
          · exact .inr (.inr h2)
        · exact .inr (.inl (by rw [Finset.mem_toList, mem_sdiff]; exact ⟨mem_univ e, he⟩)))
      htouch (by linarith)
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_cand : e ∈ candEdges pt G f S v i0 := hne.choose_spec
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f he_cand
      have he_ord : e ∉ S_ord := fun h => he_not (hsub h)
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]; simp only [completeTree, supLeaves]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hls_q : largeSum < 1 / 4 := not_le.1 fun h => hnab (.inr (.inr h))
        have hpe_lt := (large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge).1
        have hko_eq := knownOpen_of_suppressed hsub hcovS hU
        have hko_upd := knownOpen_update v he_ord
        have hndU' : (((e, i0) :: U).map Prod.fst).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, hndU⟩
          obtain ⟨y, hy, hyEq⟩ := List.mem_map.1 hm
          dsimp at hyEq; exact he_not (hyEq ▸ (hU y hy).1)
        have htouch_e : ∃ u ∈ G.members e,
            G.conn (knownOpen S_ord (Function.update v e false)) (f (pt.B i0)) u := by
          have hnd_e := not_disjoint_of_mem_candEdges pt G f he_cand
          rw [Finset.not_disjoint_iff] at hnd_e
          obtain ⟨u, huM, huC⟩ := hnd_e
          rw [hko_eq, ← hko_upd] at huC
          obtain ⟨a, ha, hau⟩ := G.mem_cluster.1 huC
          simp only [mem_singleton] at ha; subst ha
          exact ⟨u, huM, hau⟩
        exact supLeaves_exploreAux_inv pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) S_ord (Function.update v e false) ((e, i0) :: U) w phase (largeSum + p e)
          hw (hsub.trans (subset_insert e S)) hndU'
          (fun x hx => by
            rcases mem_insert.1 hx with rfl | hxS
            · exact .inr (by simp)
            · rcases hcovS x hxS with h1 | h2
              · exact .inl h1
              · exact .inr (List.mem_cons_of_mem _ h2))
          (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hxU
            · exact ⟨mem_insert_self e S, he_ord, by simp⟩
            · have hxe : x.1 ≠ e := fun hEq => he_not (hEq ▸ (hU x hxU).1)
              exact ⟨mem_insert_of_mem (hU x hxU).1, (hU x hxU).2.1, by
                rw [Function.update_of_ne hxe]; exact (hU x hxU).2.2⟩)
          (fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hxU
            · exact htouch_e
            · rw [hko_upd]; exact htouch x hxU)
          (by rw [largeWeightSum_cons, hls_eq, add_comm]) (add_lt_add hls_q hpe_lt)
      · rw [ite_eq_right hlarge]; simp only [completeTree, supLeaves]
        intro r hr
        rw [List.mem_append] at hr
        have hbranch : ∀ (b : Bool) (w' : ℝ), 0 ≤ w' →
            r ∈ supLeaves p (insert e S_ord) (Function.update v e b) U w'
              (completeTree (insert e S)
                (exploreTreeAux pt G f p τ (insert e S) (Function.update v e b) phase largeSum)) →
            LeafInv pt G f p r := fun b w' hw' hmem =>
          supLeaves_exploreAux_inv pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
            (insert e S) (insert e S_ord) (Function.update v e b) U w' phase largeSum
            hw' (insert_subset_insert e hsub) hndU
            (fun x hx => by
              rcases mem_insert.1 hx with rfl | hxS
              · exact .inl (mem_insert_self e S_ord)
              · rcases hcovS x hxS with h1 | h2
                · exact .inl (mem_insert_of_mem h1)
                · exact .inr h2)
            (fun x hx => by
              have hxe : x.1 ≠ e := fun hEq => he_not (hEq ▸ (hU x hx).1)
              exact ⟨mem_insert_of_mem (hU x hx).1,
                fun hm => (mem_insert.1 hm).elim hxe (hU x hx).2.1,
                by rw [Function.update_of_ne hxe]; exact (hU x hx).2.2⟩)
            (fun x hx => by
              obtain ⟨u, hu, hconn⟩ := htouch x hx
              exact ⟨u, hu, G.conn_mono (knownOpen_le_insert he_ord b) hconn⟩)
            hls_eq hls_lt r hmem
        rcases hr with hr | hr
        · exact hbranch true (w * p e) (mul_nonneg hw (hp e).1) hr
        · exact hbranch false (w * (1 - p e)) (mul_nonneg hw (sub_nonneg.2 (hp e).2)) hr
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supLeaves_exploreAux_inv pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
        S S_ord v U w (phase + 1) largeSum hw hsub hndU hcovS hU htouch hls_eq hls_lt
termination_by (Fintype.card E - S.card, m - phase)

/-- Suppressed expectation of `condOn p S' F v'` along any valid tree equals `condOn`. -/
theorem supExp_condOn_eq_condOn {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (F : (E → Bool) → ℝ) :
    ∀ {S S_ord : Finset E} (_ : S_ord ⊆ S) (v : E → Bool) (U : List (E × Fin m))
      {t' : ExpTree E (Fin m)}, t'.Valid S →
      ExpTree.supExp p (fun _ S' v' _ => condOn p S' F v') S S_ord v U t' =
        condOn p S_ord F v
  | _, _, _, _, _, .leaf, _ => rfl
  | S, S_ord, hsub, v, U, .ord e lo hi, ht' => by
    have he : e ∉ S_ord := fun hm => ht'.1 (hsub hm)
    simp only [ExpTree.supExp,
      supExp_condOn_eq_condOn p F (insert_subset_insert e hsub) _ _ ht'.2.1,
      supExp_condOn_eq_condOn p F (insert_subset_insert e hsub) _ _ ht'.2.2]
    exact (ExpTree.condOn_split_update p he F v).symm
  | S, S_ord, hsub, v, U, .large e _ lo _, ht' => by
    have he : e ∉ S_ord := fun hm => ht'.1 (hsub hm)
    simp only [ExpTree.supExp,
      supExp_condOn_eq_condOn p F (hsub.trans (subset_insert e S)) _ _ ht'.2.1]
    refine bernExp_congr p fun y => congrArg F (funext fun x => ?_)
    by_cases hx : x ∈ S_ord
    · have hxe : x ≠ e := fun hEq => he (hEq ▸ hx)
      simp [hx, Function.update_of_ne hxe]
    · simp [hx]

end Percolation.SiteTrigger
