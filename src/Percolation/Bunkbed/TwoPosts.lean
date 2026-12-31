/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Bunkbed.Defs
public import Percolation.Elimination.BHK

/-!
# The bunkbed inequality for at most two posts

Let `G` be a finite network with hyperedges of any size and any probabilities. If the bunk bed over
`G` has at most two posts, then a vertex `u` is joined to `v` on its own floor with at least the
probability of being joined to `v` on the other floor (`Network.bunkbedProb_le_of_card_le_two`). For
bond networks this is due to P. Lohr. The proof is the one of the book *Monotone Functions of
Independent Bits*. It combines Harris' inequality, for the event that both vertices reach posts,
with the repulsion of separated clusters, for the case that the two posts do not help each other.

* `Network.floors_rel_imp`: how far a cluster of the bunk bed can reach. If on both floors the posts
  `A` are joined to no other posts, a vertex whose posts lie in `A` is joined only to its own
  cluster on its floor and to the clusters of `A`.
* `Network.bunkbedProb_other_floor_le` is the upper bound for the other floor, and
  `Network.le_bunkbedProb_same_floor` the lower bound for the same floor, in terms of the
  probabilities in `G` alone.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] {G : Network V E} {T : Finset V}

/-! ### Connections in a bunk bed -/

/-- **The reach of a cluster of a bunk bed.** Let `A` be a set of posts that on both floors are
joined to no post outside `A`, and let the posts joined to `u` on the floor `i` lie in `A`. Then
everything that is joined to `u` in the bunk bed is joined to `u` on the floor `i`, or to a post of
`A` on its own floor. -/
theorem floors_rel_imp {ω : E × Bool → Bool} {A : Finset V}
    (hA : ∀ i, ∀ a ∈ A, ∀ t ∈ T, G.conn (fun e => ω (e, i)) a t → t ∈ A) {i j : Bool} {u v : V}
    (hu : ∀ t ∈ T, G.conn (fun e => ω (e, i)) u t → t ∈ A)
    (h : G.floors T ω (floor T i u) (floor T j v)) :
    (i = j ∧ G.conn (fun e => ω (e, j)) u v) ∨ ∃ a ∈ A, G.conn (fun e => ω (e, j)) a v := by
  -- the vertices `w` of the floor `k` that are reached
  let R : Bool → V → Prop := fun k w =>
    (i = k ∧ G.conn (fun e => ω (e, k)) u w) ∨ ∃ a ∈ A, G.conn (fun e => ω (e, k)) a w
  have hR : ∀ k w, R k w → w ∈ T → w ∈ A := by
    rintro k w (⟨rfl, h⟩ | ⟨a, ha, h⟩) hw
    exacts [hu w hw h, hA k a ha w hw h]
  -- being reached does not depend on the floor of a post
  have hfl : ∀ {k k' w w'}, floor T k w = floor T k' w' → R k w → R k' w' := by
    intro k k' w w' hw h
    obtain ⟨rfl, rfl | hT⟩ := floor_eq_floor_iff.1 hw
    exacts [h, .inr ⟨w, hR k w h hT, Setoid.refl' _ w⟩]
  let L : V × Bool → Prop := fun x => ∃ k w, x = floor T k w ∧ R k w
  have hL : ∀ k w, L (floor T k w) ↔ R k w := fun k w =>
    ⟨fun ⟨_, _, hw, h⟩ => hfl hw.symm h, fun h => ⟨k, w, rfl, h⟩⟩
  have hle : G.floors T ω ≤ Setoid.ker L := by
    refine iSup_le fun k => Setoid.gc_map_comap.l_le fun w w' hw => propext ?_
    have step : ∀ {w w'}, G.conn (fun e => ω (e, k)) w w' → R k w → R k w' := fun hw =>
      Or.imp (And.imp_right (Setoid.trans' _ · hw)) fun ⟨a, ha, h⟩ => ⟨a, ha, Setoid.trans' _ h hw⟩
    exact (hL k w).trans (Iff.trans ⟨step hw, step (Setoid.symm' _ hw)⟩ (hL k w').symm)
  exact (hL j v).1 (((hle h : L _ = L _)).mp ((hL i u).2 (.inl ⟨rfl, Setoid.refl' _ u⟩)))

/-- A connection to the other floor uses posts: `u` is joined to a post on its own floor. -/
theorem exists_post_of_floors {ω : E × Bool → Bool} {i j : Bool} (hij : i ≠ j) {u v : V}
    (h : G.floors T ω (floor T i u) (floor T j v)) :
    ∃ t ∈ T, G.conn (fun e => ω (e, i)) u t := by
  by_contra! hu
  rcases floors_rel_imp (A := ∅) (by simp) (fun t ht h => absurd h (hu t ht)) h with h | ⟨a, ha, -⟩
  exacts [hij h.1, absurd ha (notMem_empty a)]

/-- If two posts `s` and `t` are the only ones and are joined on neither floor, then a vertex joined
to `s` below is not joined to a vertex that is joined to `t` above. -/
theorem not_floors_of_not_conn {ω : E × Bool → Bool} {s t : V} (hT : T ⊆ {s, t})
    (hD : ∀ i, ¬G.conn (fun e => ω (e, i)) s t) {i j : Bool} {u v : V}
    (hu : G.conn (fun e => ω (e, i)) u s) (hv : G.conn (fun e => ω (e, j)) v t) (hij : i ≠ j) :
    ¬G.floors T ω (floor T i u) (floor T j v) := by
  intro h
  have hs : ∀ i, ∀ r ∈ T, G.conn (fun e => ω (e, i)) s r → r ∈ ({s} : Finset V) := by
    intro i r hr hsr
    rcases mem_insert.1 (hT hr) with rfl | hr
    · exact mem_singleton_self _
    · exact absurd (mem_singleton.1 hr ▸ hsr) (hD i)
  rcases floors_rel_imp (fun i a ha r hr h => hs i r hr (mem_singleton.1 ha ▸ h))
    (fun r hr h => hs i r hr (Setoid.trans' _ (Setoid.symm' _ hu) h)) h with h | ⟨a, ha, h⟩
  · exact hij h.1
  · exact hD j (Setoid.trans' _ (mem_singleton.1 ha ▸ h) hv)

/-- Two posts that are joined on some floor are joined in the bunk bed. -/
theorem floors_of_mem {ω : E × Bool → Bool} {s t : V} (hs : s ∈ T) (ht : t ∈ T) {i j : Bool}
    (h : G.conn (fun e => ω (e, i)) s t) : G.floors T ω (floor T j s) (floor T j t) := by
  have h' := floors_of_conn (T := T) h
  rw [floor_of_mem hs, floor_of_mem ht] at h' ⊢
  exact h'

/-! ### The two probabilities -/

variable [Fintype E] [DecidableEq E]

/-- The two floors are independent copies of the network. -/
theorem bernProb_floor_inter (p : E → ℝ) (A B : Set (E → Bool)) :
    bernProb (fun e : E × Bool => p e.1)
        {ω | (fun e => ω (e, false)) ∈ A ∧ (fun e => ω (e, true)) ∈ B} =
      bernProb p A * bernProb p B := by
  have hdep : ∀ (i : Bool) (A : Set (E → Bool)), DependsOn (fun ω : E × Bool → Bool =>
      A.indicator (1 : (E → Bool) → ℝ) fun e => ω (e, i)) {x | x.2 = i} :=
    fun i A ω ω' h => congrArg _ (funext fun e => h (e, i) rfl)
  have hE : ∀ (i : Bool) (A : Set (E → Bool)), bernExp (fun e : E × Bool => p e.1)
      (fun ω => A.indicator (1 : (E → Bool) → ℝ) fun e => ω (e, i)) = bernProb p A := fun i A =>
    bernExp_comp_embedding (Function.Embedding.sectL E i) (fun e : E × Bool => p e.1) _
  rw [← hE false A, ← hE true B, ← bernExp_mul_of_dependsOn _ _ (hdep false A) (hdep true B),
    bernProb_def]
  · refine bernExp_congr _ fun ω => ?_
    by_cases hA : (fun e => ω (e, false)) ∈ A <;> by_cases hB : (fun e => ω (e, true)) ∈ B <;>
      simp [hA, hB]
  · exact Set.disjoint_left.2 fun x h h' => by simp_all

section Two

variable {p : E → ℝ} (hp : IsBias p) (u v s t : V)
include hp

/-- **The other floor.** With the posts `s` and `t`, the vertex `u` is joined to `v` on the other
floor only if both reach posts on their own floors; and this is not enough when `s` and `t` are
joined on neither floor and `u` and `v` reach different posts. -/
theorem bunkbedProb_other_floor_le :
    G.bunkbedProb {s, t} p (u, false) (v, true) ≤
      bernProb p {ω | G.conn ω u s ∨ G.conn ω u t} * bernProb p {ω | G.conn ω v s ∨ G.conn ω v t} -
        bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u s} *
          bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω v t} -
        bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u t} *
          bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω v s} := by
  have hq : IsBias fun e : E × Bool => p e.1 := fun e => hp e.1
  rw [bunkbedProb_eq, ← bernProb_floor_inter, ← bernProb_floor_inter, ← bernProb_floor_inter,
    le_sub_iff_add_le, le_sub_iff_add_le, ← bernProb_union_disjoint, ← bernProb_union_disjoint]
  · refine bernProb_mono hq ?_
    rintro ω ((h | ⟨⟨-, h⟩, -, h'⟩) | ⟨⟨-, h⟩, -, h'⟩)
    · have h1 := exists_post_of_floors Bool.false_ne_true h
      have h2 := exists_post_of_floors Bool.false_ne_true.symm (Setoid.symm' _ h)
      exact ⟨by simpa using h1, by simpa using h2⟩
    · exact ⟨.inr h, .inl h'⟩
    · exact ⟨.inl h, .inr h'⟩
  · refine Set.disjoint_left.2 fun ω h h' => ?_
    obtain ⟨⟨hD, hus⟩, hD', hvt⟩ := h'
    rcases h with h | ⟨⟨-, hut⟩, -⟩
    · exact not_floors_of_not_conn subset_rfl (Bool.forall_bool.2 ⟨hD, hD'⟩) hus hvt
        Bool.false_ne_true h
    · exact hD (Setoid.trans' _ (Setoid.symm' _ hus) hut)
  · exact Set.disjoint_left.2 fun ω h ⟨⟨hD, hut⟩, hD', hvs⟩ =>
      not_floors_of_not_conn (pair_comm s t).subset (Bool.forall_bool.2
        ⟨fun h => hD (Setoid.symm' _ h), fun h => hD' (Setoid.symm' _ h)⟩) hut hvs
        Bool.false_ne_true h

/-- **The same floor.** With the posts `s` and `t`, the vertices `u` and `v` of one floor are joined
if both reach posts on this floor, unless they reach different posts and `s` and `t` are joined on
neither floor. -/
theorem le_bunkbedProb_same_floor :
    bernProb p {ω | (G.conn ω u s ∨ G.conn ω u t) ∧ (G.conn ω v s ∨ G.conn ω v t)} -
        bernProb p {ω | ¬G.conn ω s t} * bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u s ∧
          G.conn ω v t} -
        bernProb p {ω | ¬G.conn ω s t} * bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u t ∧
          G.conn ω v s} ≤
      G.bunkbedProb {s, t} p (u, false) (v, false) := by
  have hq : IsBias fun e : E × Bool => p e.1 := fun e => hp e.1
  have h1 : bernProb p {ω | (G.conn ω u s ∨ G.conn ω u t) ∧ (G.conn ω v s ∨ G.conn ω v t)} =
      bernProb p {ω | (G.conn ω u s ∨ G.conn ω u t) ∧ (G.conn ω v s ∨ G.conn ω v t)} *
        bernProb p Set.univ := by rw [bernProb_univ, mul_one]
  rw [h1, mul_comm (bernProb p {ω | ¬G.conn ω s t}), mul_comm (bernProb p {ω | ¬G.conn ω s t}),
    bunkbedProb_eq, ← bernProb_floor_inter, ← bernProb_floor_inter, ← bernProb_floor_inter,
    sub_le_iff_le_add, sub_le_iff_le_add]
  refine le_trans (bernProb_mono hq ?_) ((bernProb_union_le hq _ _).trans
    (add_le_add_left (bernProb_union_le hq _ _) _))
  have hs : s ∈ ({s, t} : Finset V) := by simp
  have ht : t ∈ ({s, t} : Finset V) := by simp
  rintro ω ⟨⟨hu, hv⟩, -⟩
  set r := G.floors {s, t} ω
  have key : ∀ {x y : V}, x ∈ ({s, t} : Finset V) → y ∈ ({s, t} : Finset V) →
      G.conn (fun e => ω (e, false)) u x → G.conn (fun e => ω (e, false)) v y →
      r (floor _ false x) (floor _ false y) → r (floor _ false u) (floor _ false v) :=
    fun _ _ hux hvy hxy => r.trans' (floors_of_conn hux) (r.trans' hxy
      (r.symm' (floors_of_conn hvy)))
  by_cases hD : ∃ i, G.conn (fun e => ω (e, i)) s t
  · obtain ⟨i, hi⟩ := hD
    refine .inl (.inl ?_)
    rcases hu with hu | hu <;> rcases hv with hv | hv
    exacts [key hs hs hu hv (r.refl' _), key hs ht hu hv (floors_of_mem hs ht hi),
      key ht hs hu hv (floors_of_mem ht hs (Setoid.symm' _ hi)), key ht ht hu hv (r.refl' _)]
  · rw [not_exists] at hD
    rcases hu with hu | hu <;> rcases hv with hv | hv
    exacts [.inl (.inl (key hs hs hu hv (r.refl' _))), .inr ⟨⟨hD _, hu, hv⟩, hD _⟩,
      .inl (.inr ⟨⟨hD _, hu, hv⟩, hD _⟩), .inl (.inl (key ht ht hu hv (r.refl' _)))]

omit [DecidableEq V] in
/-- Repulsion of the clusters of two vertices `s` and `t`, for one vertex in each cluster. -/
private theorem repulsion_pair [Finite V] :
    bernProb p {ω | ¬G.conn ω s t} *
        bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u s ∧ G.conn ω v t} ≤
      bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω u s} *
        bernProb p {ω | ¬G.conn ω s t ∧ G.conn ω v t} := by
  classical
  cases nonempty_fintype V
  have h := G.bernProb_disjoint_cluster_inter_le hp {s} {t} (𝒜 := {S | u ∈ S}) (ℬ := {S | v ∈ S})
    (fun _ _ h hu => h hu) fun _ _ h hv => h hv
  rw [avoidProb_apply, bernExp_ite_one] at h
  simpa only [disjoint_singleton_left, mem_cluster_singleton, Set.mem_ofPred_eq,
    (G.conn _).comm' (x := t) (y := s), (G.conn _).comm' (x := s) (y := u),
    (G.conn _).comm' (x := t) (y := v)] using h

end Two

variable [Finite V] (G T)

/-- **The bunkbed inequality for at most two posts.** In a bunk bed with at most two posts, over a
finite network with hyperedges of any size and any probabilities, a vertex `u` is joined to `v` on
its own floor with at least the probability of being joined to `v` on the other floor. -/
theorem bunkbedProb_le_of_card_le_two (hT : #T ≤ 2) {p : E → ℝ} (hp : IsBias p) (u v : V) :
    G.bunkbedProb T p (u, false) (v, true) ≤ G.bunkbedProb T p (u, false) (v, false) := by
  have hq : IsBias fun e : E × Bool => p e.1 := fun e => hp e.1
  rcases T.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · -- without posts the other floor is not reached
    rw [bunkbedProb_eq, bunkbedProb_eq]
    refine bernProb_mono hq fun ω h => ?_
    obtain ⟨t, ht, -⟩ := exists_post_of_floors Bool.false_ne_true h
    exact absurd ht (notMem_empty t)
  · obtain ⟨t, rfl⟩ : ∃ t, T = {s, t} := by
      rcases (T.erase s).eq_empty_or_nonempty with h | ⟨t, ht⟩
      · exact ⟨s, by rw [← insert_erase hs, h, insert_empty_eq, pair_eq_singleton]⟩
      · refine ⟨t, (eq_of_subset_of_card_le (insert_subset hs
          (singleton_subset_iff.2 (mem_of_mem_erase ht))) ?_).symm⟩
        rwa [card_pair (ne_of_mem_erase ht).symm]
    have h1 := bunkbedProb_other_floor_le (G := G) hp u v s t
    have h2 := le_bunkbedProb_same_floor (G := G) hp u v s t
    have h3 := repulsion_pair (G := G) hp u v s t
    have h4 := repulsion_pair (G := G) hp u v t s
    have hup : ∀ x : V, IsUpperSet {ω | G.conn ω x s ∨ G.conn ω x t} := fun x =>
      (G.isUpperSet_setOf_conn x s).union (G.isUpperSet_setOf_conn x t)
    have h5 := bernProb_mul_le_bernProb_inter hp (hup u) (hup v)
    simp only [(G.conn _).comm' (x := t) (y := s)] at h4
    have h5' : bernProb p {ω | G.conn ω u s ∨ G.conn ω u t} *
        bernProb p {ω | G.conn ω v s ∨ G.conn ω v t} ≤
      bernProb p {ω | (G.conn ω u s ∨ G.conn ω u t) ∧ (G.conn ω v s ∨ G.conn ω v t)} := h5
    linarith

end Percolation.Network
