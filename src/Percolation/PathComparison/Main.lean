/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Percolation.PathComparison.Recursion
public import Percolation.Tools.Combinatorics.Walk

/-!
# Path comparison in networks of bounded rank

For a network with finitely many hyperedges of size at most `k`, `k ≥ 2`, a uniform
avoidance bound `η` for the vertices of each first-hit path gives a conditional avoidance
bound `η ^ (1 / (2 ^ k - 1))`. Only the edges need form a finite type. The division-free
version also covers a target reached with probability zero.

The induction first decreases the total number of incidences, then the number of
nontrivial edges at the current vertex. The bond case gives the exponent `1 / 3`
of Theorem 2 of Feng (arXiv:2612.24674). See `GUIDE.md` §5.6.
-/

@[expose] public section

universe u

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq E]

/-! ### The nested induction for hyperedge exploration -/

section Exploration

variable [Fintype E]

/-- The hypothesis of the hyperedge exploration at `(G, p, S, x)`: for every walk `γ` from `x` to
`A`, the marked points `S` and the vertices of `γ` miss `T` with probability at most
`c ^ (2 ^ k - 1)`. -/
def WalkBound [DecidableEq V] [Fintype V] (G : Network V E) (p : E → ℝ) (k : ℕ)
    (S A T : Finset V) (c : ℝ) (x : V) : Prop :=
  ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk x a,
    G.avoidProb p (S ∪ γ.support.toFinset) T ≤ c ^ (2 ^ k - 1)

/-- Base case `x ∈ A`: the hyperedge power bound applies directly. -/
private theorem arrivalMean_le_of_mem [DecidableEq V] [Fintype V] {G : Network V E} {k : ℕ}
    (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k) {p : E → ℝ} (hp : IsBias p)
    {S A T : Finset V} {x : V} (hx : x ∈ A) {c : ℝ} (hc : 0 ≤ c)
    (h : G.avoidProb p (insert x S) T ≤ c ^ (2 ^ k - 1)) :
    G.arrivalMean p S A T x ≤ c * G.arrivalMean p S A ∅ x := by
  have hw : ∀ r : Setoid V, r.freeWeight (insert x S) A = r.freeWeight S A := fun r =>
    Setoid.freeWeight_insert_left_of_rel hx (r.refl' _)
  have hM : ∀ T : Finset V, G.arrivalMean p S A T x = bernExp p fun ω =>
      if Disjoint (insert x S) (G.cluster ω T) then (G.conn ω).freeWeight (insert x S) A else 0 :=
    fun T => bernExp_congr p fun ω => by
      have hex : ∃ a ∈ A, G.conn ω x a := ⟨x, hx, Setoid.refl' _ _⟩
      split_ifs with hd
      · rw [disjoint_cluster_iff_apart] at hd
        rw [Setoid.arrivalWeight_of_exists hex hd, hw]
      · rw [disjoint_cluster_iff_apart] at hd
        exact Setoid.arrivalWeight_of_not_apart hd
  have hZ : G.arrivalMean p S A ∅ x = bernExp p fun ω => (G.conn ω).freeWeight (insert x S) A := by
    rw [hM]
    simp
  have hZ0 : 0 ≤ G.arrivalMean p S A ∅ x := by
    rw [hZ]
    exact bernExp_nonneg hp fun ω => Setoid.freeWeight_pos.le
  have hq : 2 ^ k - 1 ≠ 0 := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  refine le_of_pow_le_pow_left₀ hq (mul_nonneg hc hZ0) ?_
  rw [mul_pow, hM, hZ]
  refine (pow_freeWeight_le_of_card_le hk hG hp (insert x S) A T).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg ?_ _))
  rwa [← hZ]

/-- Base case `x ∉ A` with no nontrivial hyperedge incident to `x`: `x` is isolated, so
`arrivalMean = 0`. -/
private theorem arrivalMean_eq_zero {G : Network V E} (p : E → ℝ) {S A : Finset V} (T : Finset V)
    {x : V} (hx : ∀ e, x ∈ G.members e → #(G.members e) ≤ 1) (hxA : x ∉ A) :
    G.arrivalMean p S A T x = 0 := by
  have hiso : ∀ (ω : E → Bool) (u : V), G.conn ω x u → x = u := fun ω u h => by
    rw [conn_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨e, -, hbe, hce⟩ := hbc
      have hxe : x ∈ G.members e := ih ▸ hbe
      have hcard : #(G.members e) ≤ 1 := hx e hxe
      exact card_le_one.1 hcard x hxe c hce
  exact (bernExp_congr p fun ω => Setoid.arrivalWeight_of_not_exists (by
    rintro ⟨a, ha, hxa⟩
    exact hxA (hiso ω a hxa ▸ ha))).trans (bernExp_const p 0)

/-- **Hyperedge path exploration.** For any finite hyperedge network `G` of rank at most `k`
(`2 ≤ k`), if every walk `γ` from `x` to `A` has `P((S ∪ γ) ≁ T) ≤ c ^ (2 ^ k - 1)`, then
`G.arrivalMean p S A T x ≤ c * G.arrivalMean p S A ∅ x`. -/
theorem arrivalMean_le_of_card_le {V : Type u} [Fintype V] [DecidableEq V] {G : Network V E}
    {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k) {p : E → ℝ} (hp : IsBias p)
    {S A T : Finset V} {x : V} {c : ℝ} (hc : 0 ≤ c) (h : G.WalkBound p k S A T c x) :
    G.arrivalMean p S A T x ≤ c * G.arrivalMean p S A ∅ x := by
  -- outer induction on total incidence count `∑ f, #(G.members f)`
  induction hM : ∑ f : E, #(G.members f) using Nat.strong_induction_on
    generalizing V G p S A T x with
  | _ M ihM =>
  -- inner induction on nontrivial hyperedges incident to `x`
  induction hN : #{f : E | x ∈ G.members f ∧ 1 < #(G.members f)} using Nat.strong_induction_on
    generalizing V G p S A T x with
  | _ N ihN =>
  by_cases hxA : x ∈ A
  · refine arrivalMean_le_of_mem hk hG hp hxA hc ?_
    have := h x hxA .nil
    rwa [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      union_singleton] at this
  by_cases hdeg : ∀ e, x ∈ G.members e → #(G.members e) ≤ 1
  · rw [arrivalMean_eq_zero p T hdeg hxA, arrivalMean_eq_zero p ∅ hdeg hxA, mul_zero]
  push Not at hdeg
  obtain ⟨e, hx, hcard⟩ := hdeg
  have hYne : ((G.members e).erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := hYne
  -- Branch 1: `G' = G.splitEdge e x` (same total incidences, fewer nontrivial hyperedges at `x`)
  have hM' : ∑ f : E, #((G.splitEdge e x).members f) = M :=
    (G.sum_card_members_splitEdge hx).trans hM
  have hN' : #{f : E | some x ∈ (G.splitEdge e x).members f ∧
      1 < #((G.splitEdge e x).members f)} < N := by
    rw [← hN]
    refine card_lt_card ⟨fun f hf => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hf ⊢
      rcases eq_or_ne f e with rfl | hfe
      · exfalso
        have hmem := hf.2.1
        simp only [members_splitEdge_self, mem_insert, mem_map, reduceCtorEq, false_or,
          Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, mem_erase] at hmem
        exact hmem.1 rfl
      · rw [members_splitEdge_of_ne G hfe, mem_map, card_map] at hf
        obtain ⟨⟨v, hv, hvx⟩, hlt⟩ := hf.2
        exact ⟨mem_univ f, Option.some.inj hvx ▸ hv, hlt⟩
    · have he_mem : e ∈ ({f : E | x ∈ G.members f ∧ 1 < #(G.members f)} : Finset E) :=
        mem_filter.2 ⟨mem_univ e, hx, hcard⟩
      have he_in := hsub he_mem
      rw [mem_filter] at he_in
      have hmem := he_in.2.1
      simp only [members_splitEdge_self, mem_insert, mem_map, reduceCtorEq, false_or,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, mem_erase] at hmem
      exact hmem.1 rfl
  have hwb' : (G.splitEdge e x).WalkBound p k
      (insert none (S.map Function.Embedding.some)) (A.map Function.Embedding.some)
      (T.map Function.Embedding.some) c (some x) := by
    intro a' ha' γ'
    obtain ⟨a, ha, rfl⟩ := mem_map.1 ha'
    obtain ⟨γ, hγ⟩ := G.exists_walk_of_splitEdge γ'
    refine (G.avoidProb_splitEdge_le hp hx (mem_union_right _ (List.mem_toFinset.2
      γ.start_mem_support)) (mem_union_left _ (mem_insert_self none _)) ?_).trans (h a ha γ)
    intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hu
    rcases mem_union.1 hv with hvS | hvγ
    · exact mem_union_left _ (mem_insert_of_mem (mem_map_of_mem _ hvS))
    · exact mem_union_right _ (List.mem_toFinset.2 (hγ v (List.mem_toFinset.1 hvγ)))
  have hstay := ihN _ hN' (V := Option V) (G := G.splitEdge e x)
    (card_members_splitEdge_le hG hx) hp hwb' hM' rfl
  -- Branch 2: `G'' = G.setMembers e ((G.members e).erase x)` with `e` forced open (smaller `M`)
  set G'' := G.setMembers e ((G.members e).erase x)
  set p'' := Function.update p e 1
  have hM'' : ∑ f : E, #(G''.members f) < M := by
    rw [← hM]
    refine sum_lt_sum (fun f _ => ?_) ⟨e, mem_univ e, ?_⟩
    · rcases eq_or_ne f e with rfl | hfe
      · simp only [G'', members_setMembers_self]
        exact card_le_card (erase_subset x (G.members f))
      · simp [G'', hfe]
    · simp only [G'', members_setMembers_self]
      exact card_erase_lt_of_mem hx
  have hG'' : ∀ f, #(G''.members f) ≤ k := fun f => by
    rcases eq_or_ne f e with rfl | hfe
    · simp only [G'', members_setMembers_self]
      exact (card_le_card (erase_subset x (G.members f))).trans (hG f)
    · simpa [G'', hfe] using hG f
  have hp'' : IsBias p'' := fun f => by
    rcases eq_or_ne f e with rfl | hfe
    · simp [p'']
    · simpa [p'', hfe] using hp f
  have hwb'' : G''.WalkBound p'' k (insert x S) A T c y := by
    intro a ha γ
    have hsub : ∀ f, G''.members f ⊆ G.members f := fun f => by
      rcases eq_or_ne f e with rfl | hfe
      · simp only [G'', members_setMembers_self]
        exact erase_subset x (G.members f)
      · simp [G'', hfe]
    have hle : (G''.openGraph fun _ => true) ≤ G.openGraph fun _ => true := fun u v huv => by
      obtain ⟨hne, f, hf, hu, hv⟩ := G''.openGraph_adj.1 huv
      exact G.openGraph_adj.2 ⟨hne, f, hf, hsub f hu, hsub f hv⟩
    have hadj : (G.openGraph fun _ => true).Adj x y :=
      G.openGraph_adj.2 ⟨(mem_erase.1 hy).1.symm, e, rfl, hx, (mem_erase.1 hy).2⟩
    have hγ := h a ha (.cons hadj (γ.mapLe hle))
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_mapLe_eq_support,
      List.toFinset_cons, union_insert, ← insert_union] at hγ
    exact (G.avoidProb_setMembers_update_one_le hp hx hy (mem_union_left _ (mem_insert_self x S))
      (mem_union_right _ (List.mem_toFinset.2 γ.start_mem_support))).trans hγ
  have hfollow := ihM _ hM'' (V := V) (G := G'') hG'' hp'' hwb'' rfl
  -- Combine the two branches
  rw [G.arrivalMean_split p hx hy S A T, G.arrivalMean_split p hx hy S A ∅]
  have h1 := mul_le_mul_of_nonneg_left hstay (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := mul_le_mul_of_nonneg_left hfollow (div_nonneg (hp e).1 zero_le_two)
  have hempty : (∅ : Finset V).map Function.Embedding.some = ∅ := by simp
  rw [hempty]
  linear_combination h1 + h2

/-- `Network.bernProb_conn_and_not_conn_le_mul_of_card_le` for a finite set of vertices. -/
private theorem bernProb_conn_and_not_conn_le_mul_of_finite [Finite V] {G : Network V E} {k : ℕ}
    (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k) {p : E → ℝ} (hp : IsBias p)
    (o : V) (A T : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a,
      bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ c ^ (2 ^ k - 1)) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
      c * bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := by
  classical
  have := Fintype.ofFinite V
  have hM : ∀ T : Finset V, G.arrivalMean p ∅ A T o =
      bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} := fun T => by
    rw [← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    have hT : (G.conn ω).Apart (insert o ∅) T ↔ ∀ t ∈ T, ¬G.conn ω o t := by
      simp [Setoid.Apart]
    split_ifs with hω
    · rw [Setoid.arrivalWeight_of_exists hω.1 (hT.2 hω.2)]
      simp
    · rcases not_and_or.1 hω with hω | hω
      · exact Setoid.arrivalWeight_of_not_exists hω
      · exact Setoid.arrivalWeight_of_not_apart (hT.not.2 hω)
  have key := arrivalMean_le_of_card_le hk hG hp (S := ∅) (A := A) (T := T) (x := o) hc
    fun a ha γ => by
      refine le_of_eq_of_le ?_ (h a ha γ)
      rw [avoidProb_apply, ← bernExp_ite_one]
      refine bernExp_congr p fun ω => if_congr ?_ rfl rfl
      rw [disjoint_cluster_iff_apart, empty_union]
      simp only [Setoid.Apart, List.mem_toFinset]
  rw [hM, hM] at key
  simpa using key

end Exploration

/-! ### Infinitely many vertices -/

section

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : Network V E}

omit [Fintype E] [DecidableEq E] in
/-- The clusters of a network do not change when the vertices outside a set `W` that contains all
members are left out. -/
private theorem conn_subtype_iff [DecidableEq V] {W : Finset V} (hW : ∀ e, G.members e ⊆ W)
    {ω : E → Bool} {x y : W} :
    (Network.mk fun e => (G.members e).subtype (· ∈ W)).conn ω x y ↔ G.conn ω x y := by
  have hj : ∀ a b : W, (Network.mk fun e => (G.members e).subtype (· ∈ W)).Joins ω a b ↔
      G.Joins ω a b := fun a b => by simp [joins_iff]
  simp only [conn_iff_reflTransGen]
  refine ⟨fun h => h.lift Subtype.val fun a b => (hj a b).1, fun h => ?_⟩
  suffices key : ∀ z, Relation.ReflTransGen (G.Joins ω) x z →
      ∃ hz : z ∈ W, Relation.ReflTransGen _ x ⟨z, hz⟩ from (key y h).2
  intro z h
  induction h with
  | refl => exact ⟨x.property, .refl⟩
  | tail _ h ih =>
    obtain ⟨hb, ih⟩ := ih
    have hc : _ ∈ W := h.elim fun e he => hW e he.2.2
    exact ⟨hc, ih.tail ((hj ⟨_, hb⟩ ⟨_, hc⟩).2 h)⟩

/-- **Comparison with walks for hyperedge networks.** Let `2 ≤ k`, `∀ e, #(G.members e) ≤ k`, and
`c ≥ 0`. If every walk `γ` from `o` to `A` misses `T` with probability at most `c ^ (2 ^ k - 1)`,
then `P(o ∼ A, o ≁ T) ≤ c * P(o ∼ A)`. The number of hyperedges is finite; the vertex type `V` is
arbitrary. -/
theorem bernProb_conn_and_not_conn_le_mul_of_card_le {k : ℕ} (hk : 2 ≤ k)
    (hG : ∀ e, #(G.members e) ≤ k) {p : E → ℝ} (hp : IsBias p)
    (o : V) (A T : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a,
      bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ c ^ (2 ^ k - 1)) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
      c * bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := by
  classical
  let W : Finset V := insert o (A ∪ T ∪ univ.biUnion G.members)
  have hW : ∀ e, G.members e ⊆ W := fun e =>
    (subset_biUnion_of_mem G.members (mem_univ e)).trans
      (subset_union_right.trans (subset_insert _ _))
  have hA : ∀ a ∈ A, a ∈ W := fun a ha => by simp [W, ha]
  have hT : ∀ t ∈ T, t ∈ W := fun t ht => by simp [W, ht]
  let G' : Network W E := ⟨fun e => (G.members e).subtype (· ∈ W)⟩
  have hconn : ∀ {ω : E → Bool} {x y : W}, G'.conn ω x y ↔ G.conn ω x y := conn_subtype_iff hW
  have hG' : ∀ e, #(G'.members e) ≤ k := fun e =>
    ((card_subtype _ _).trans_le (card_filter_le _ _)).trans (hG e)
  have hTW : ∀ (ω : E → Bool) (v : W), (∀ t ∈ T.subtype (· ∈ W), ¬G'.conn ω v t) ↔
      ∀ t ∈ T, ¬G.conn ω v t := fun ω v => by
    simp only [mem_subtype, Subtype.forall, hconn]
    exact ⟨fun h t ht => h t (hT t ht) ht, fun h t _ ht => h t ht⟩
  have hAW : ∀ ω : E → Bool, (∃ a ∈ A.subtype (· ∈ W), G'.conn ω ⟨o, mem_insert_self _ _⟩ a) ↔
      ∃ a ∈ A, G.conn ω o a := fun ω => by
    simp only [mem_subtype, Subtype.exists, hconn]
    exact ⟨fun ⟨a, _, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, hA a ha, ha, h⟩⟩
  have key := bernProb_conn_and_not_conn_le_mul_of_finite hk hG' hp ⟨o, mem_insert_self _ _⟩
    (A.subtype (· ∈ W)) (T.subtype (· ∈ W)) hc fun a ha γ => by
      let f : (G'.openGraph fun _ => true) →g G.openGraph fun _ => true :=
        ⟨Subtype.val, fun {x y} hxy => by
          obtain ⟨hne, e, he, hx, hy⟩ := G'.openGraph_adj.1 hxy
          exact G.openGraph_adj.2
            ⟨Subtype.coe_ne_coe.2 hne, e, he, mem_subtype.1 hx, mem_subtype.1 hy⟩⟩
      refine le_of_eq_of_le (congrArg _ (Set.ext fun ω => ?_)) (h a (mem_subtype.1 ha) (γ.map f))
      simp only [Set.mem_ofPred_eq, hTW, SimpleGraph.Walk.support_map, List.forall_mem_map]
      rfl
  simpa only [hTW, hAW] using key

/-- **Comparison with walks for bond networks.** Let `c ≥ 0`. If every walk `γ` from `o` to `A` is
joined to `T` except with a probability at most `c ^ 3`, then the probability that `o` is joined to
`A` and not to `T` is at most `c` times the probability that `o` is joined to `A`. -/
theorem IsBond.bernProb_conn_and_not_conn_le_mul (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (o : V) (A T : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a,
      bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ c ^ 3) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
      c * bernProb p {ω | ∃ a ∈ A, G.conn ω o a} :=
  bernProb_conn_and_not_conn_le_mul_of_card_le (k := 2) le_rfl hG hp o A T hc h

end

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : Network V E}

omit [Fintype E] [DecidableEq E] in
/-- A connection in some configuration gives a walk along the hyperedges of the network. -/
theorem nonempty_walk_of_conn {ω : E → Bool} {x y : V} (h : G.conn ω x y) :
    Nonempty ((G.openGraph fun _ => true).Walk x y) :=
  G.conn_iff_reachable.1 (G.conn_mono (fun _ => Bool.le_true _) h)
/-- **Hyperedge path comparison** (without division). Let `2 ≤ k` and `∀ e, #(G.members e) ≤ k`.
Suppose that every self-avoiding path `γ` from `o` that stops at its first vertex in `A` is not
joined to `T` with a probability at most `η`. Then
`P(o ∼ A, o ≁ T) ≤ η ^ (1 / (2 ^ k - 1)) * P(o ∼ A)`. -/
theorem pathComparison_of_card_le {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k)
    {p : E → ℝ} (hp : IsBias p) (o : V) (A T : Finset V) {η : ℝ}
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath →
      (∀ v ∈ γ.support, v ∈ A → v = a) →
        bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ η) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
      η ^ (1 / (2 ^ k - 1 : ℝ)) * bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := by
  -- the hypothesis extends to all walks, since a walk contains such a path
  have hwalk : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a,
      bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ η := fun a ha γ => by
    obtain ⟨b, hb, δ, hδ, hfirst, hsub⟩ := γ.exists_isPath_forall_mem_eq ha
    refine (bernProb_mono hp ?_).trans (h b hb δ hδ hfirst)
    exact Set.ofPred_subset_ofPred.2 fun ω hω v hv => hω v (hsub hv)
  rcases le_or_gt 0 η with hη | hη
  · have hq : 0 < 2 ^ k - 1 := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = (2 ^ k - 1 : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_pow k 2 two_pos), Nat.cast_pow, Nat.cast_two, Nat.cast_one]
    have hqR : (2 ^ k - 1 : ℝ) ≠ 0 := by rw [← hcast]; exact_mod_cast hq.ne'
    refine bernProb_conn_and_not_conn_le_mul_of_card_le hk hG hp o A T (Real.rpow_nonneg hη _)
      fun a ha γ => (hwalk a ha γ).trans_eq ?_
    rw [← Real.rpow_natCast (η ^ _), ← Real.rpow_mul hη, hcast, one_div_mul_cancel hqR,
      Real.rpow_one]
  · -- there is no walk from `o` to `A`, and both events are empty
    have hempty : {ω : E → Bool | ∃ a ∈ A, G.conn ω o a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨a, ha, hoa⟩ => by
        obtain ⟨γ⟩ := nonempty_walk_of_conn hoa
        exact absurd (bernProb_nonneg hp _) (not_le.2 ((hwalk a ha γ).trans_lt hη))
    have hle : bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
        bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := bernProb_mono hp fun _ hω => hω.1
    rw [hempty, bernProb_empty] at hle
    rwa [hempty, bernProb_empty, mul_zero]

/-- **Hyperedge path comparison**, conditional form. If `2 ≤ k`, `∀ e, #(G.members e) ≤ k`,
`P(o ∼ A) > 0`, and every first-hit self-avoiding path from `o` to `A` misses `T` with probability
at most `η`, then `P(o ≁ T | o ∼ A) ≤ η ^ (1 / (2 ^ k - 1))`. -/
theorem pathComparison_cond_of_card_le {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k)
    {p : E → ℝ} (hp : IsBias p) (o : V) (A T : Finset V)
    (hA : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}) {η : ℝ}
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath →
      (∀ v ∈ γ.support, v ∈ A → v = a) →
        bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ η) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} /
      bernProb p {ω | ∃ a ∈ A, G.conn ω o a} ≤ η ^ (1 / (2 ^ k - 1 : ℝ)) :=
  (div_le_iff₀ hA).2 (pathComparison_of_card_le hk hG hp o A T h)

/-- **Path comparison** (Feng, Theorem 2, without division). Suppose that every self-avoiding path
`γ` from `o` that stops at its first vertex in `A` is not joined to `T` with a probability at most
`η`. Then `P(o ∼ A, o ≁ T) ≤ η ^ (1 / 3) * P(o ∼ A)`. -/
theorem IsBond.pathComparison (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (o : V)
    (A T : Finset V) {η : ℝ}
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath →
      (∀ v ∈ γ.support, v ∈ A → v = a) →
        bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ η) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} ≤
      η ^ (1 / 3 : ℝ) * bernProb p {ω | ∃ a ∈ A, G.conn ω o a} := by
  have h3 : (1 / (2 ^ 2 - 1 : ℝ)) = 1 / 3 := by norm_num
  simpa only [h3] using pathComparison_of_card_le (k := 2) le_rfl hG hp o A T h

/-- **Path comparison**, conditional form. If `P(o ∼ A) > 0` and every self-avoiding path from `o`
that stops at its first vertex in `A` is not joined to `T` with a probability at most `η`, then
`P(o ≁ T | o ∼ A) ≤ η ^ (1 / 3)`. -/
theorem IsBond.pathComparison_cond (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (o : V)
    (A T : Finset V) (hA : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}) {η : ℝ}
    (h : ∀ a ∈ A, ∀ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath →
      (∀ v ∈ γ.support, v ∈ A → v = a) →
        bernProb p {ω | ∀ v ∈ γ.support, ∀ t ∈ T, ¬G.conn ω v t} ≤ η) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} /
      bernProb p {ω | ∃ a ∈ A, G.conn ω o a} ≤ η ^ (1 / 3 : ℝ) :=
  (div_le_iff₀ hA).2 (hG.pathComparison hp o A T h)

/-! ### The maximum over the paths -/

section HittingPaths

variable [Fintype V] [DecidableEq V] (G)

open Classical in
/-- The vertex sets of the self-avoiding paths of the network that start at `o` and stop at their
first vertex in `A`. -/
noncomputable def hittingPaths (o : V) (A : Finset V) : Finset (Finset V) :=
  {C | ∃ a ∈ A, ∃ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath ∧
    (∀ v ∈ γ.support, v ∈ A → v = a) ∧ γ.support.toFinset = C}

omit [Fintype E] [DecidableEq E] in
variable {G} in
/-- A set is a member of `G.hittingPaths o A` when it is the vertex set of a self-avoiding path
from `o` that stops at its first vertex in `A`. -/
theorem mem_hittingPaths {o : V} {A C : Finset V} :
    C ∈ G.hittingPaths o A ↔ ∃ a ∈ A, ∃ γ : (G.openGraph fun _ => true).Walk o a, γ.IsPath ∧
      (∀ v ∈ γ.support, v ∈ A → v = a) ∧ γ.support.toFinset = C := by
  simp [hittingPaths]

/-- If `o` is joined to `A` with a positive probability, there is a path from `o` to `A`. -/
theorem hittingPaths_nonempty {p : E → ℝ} {o : V} {A : Finset V}
    (h : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}) : (G.hittingPaths o A).Nonempty := by
  obtain ⟨ω, a, ha, hoa⟩ : {ω : E → Bool | ∃ a ∈ A, G.conn ω o a}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.1 hempty, bernProb_empty] at h
    exact h.false
  obtain ⟨γ⟩ := nonempty_walk_of_conn hoa
  obtain ⟨b, hb, δ, hδ, hfirst, -⟩ := γ.exists_isPath_forall_mem_eq ha
  exact ⟨_, mem_hittingPaths.2 ⟨b, hb, δ, hδ, hfirst, rfl⟩⟩

variable {G}

/-- **Hyperedge path comparison** (supremum form). If `2 ≤ k`, `∀ e, #(G.members e) ≤ k`, and
`P(o ∼ A) > 0`, then `P(o ≁ T | o ∼ A) ≤ (max_γ P(γ ≁ T)) ^ (1 / (2 ^ k - 1))`, where `γ` runs
over the self-avoiding paths from `o` that stop at their first vertex in `A`. -/
theorem pathComparison_sup'_of_card_le {k : ℕ} (hk : 2 ≤ k) (hG : ∀ e, #(G.members e) ≤ k)
    {p : E → ℝ} (hp : IsBias p) (o : V) (A T : Finset V)
    (hA : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} /
        bernProb p {ω | ∃ a ∈ A, G.conn ω o a} ≤
      ((G.hittingPaths o A).sup' (G.hittingPaths_nonempty hA) fun C =>
        bernProb p {ω | ∀ v ∈ C, ∀ t ∈ T, ¬G.conn ω v t}) ^ (1 / (2 ^ k - 1 : ℝ)) :=
  pathComparison_cond_of_card_le hk hG hp o A T hA fun a ha γ hγ hfirst => by
    simpa only [List.mem_toFinset] using le_sup' (fun C : Finset V =>
      bernProb p {ω | ∀ v ∈ C, ∀ t ∈ T, ¬G.conn ω v t})
      (mem_hittingPaths.2 ⟨a, ha, γ, hγ, hfirst, rfl⟩)

/-- **Path comparison** (Feng, Theorem 2). If `P(o ∼ A) > 0`, then
`P(o ≁ T | o ∼ A) ≤ (max_γ P(γ ≁ T)) ^ (1 / 3)`, where `γ` runs over the self-avoiding paths from
`o` that stop at their first vertex in `A`, and `γ ≁ T` means that no vertex of `γ` is joined
to `T`. -/
theorem IsBond.pathComparison_sup' (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (o : V)
    (A T : Finset V) (hA : 0 < bernProb p {ω | ∃ a ∈ A, G.conn ω o a}) :
    bernProb p {ω | (∃ a ∈ A, G.conn ω o a) ∧ ∀ t ∈ T, ¬G.conn ω o t} /
        bernProb p {ω | ∃ a ∈ A, G.conn ω o a} ≤
      ((G.hittingPaths o A).sup' (G.hittingPaths_nonempty hA) fun C =>
        bernProb p {ω | ∀ v ∈ C, ∀ t ∈ T, ¬G.conn ω v t}) ^ (1 / 3 : ℝ) := by
  have h3 : (1 / (2 ^ 2 - 1 : ℝ)) = 1 / 3 := by norm_num
  simpa only [h3] using pathComparison_sup'_of_card_le (k := 2) le_rfl hG hp o A T hA

end HittingPaths

end Percolation.Network
