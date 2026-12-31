/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.FourPoint.NearMiss

/-!
# Separating edges and the covariance of two connections

Source: *Monotone Functions of Independent Bits*, the chapter on four points.

Let `a, b, c, d` be vertices of a bond network, `v` the covariance of the events that `a, b` are
joined and that `c, d` are joined, and `X` the event of a crossing. An open edge separates `x` from
`z` if `x` and `z` are no longer joined when it is closed; `β(x, z)` is the number of the open edges
with probability less than `1` that separate `x` from `z` (`Network.separatingEdges`).

* `Network.card_separatingEdges_lt`: `β(x, z) ≤ |C(x)| - 1`.
* `Network.conn_swapAt_of_blue`, `Network.sum_repair_le`: the repair of one edge. If the colours of
  a blue edge between the red clusters of `x` and `z` are exchanged, the probability of the
  colouring does not change, and a colouring arises from at most `β(x, z)` colourings.
* `Network.bernCov_le_bernExp_separating`: `v ≤ E[1 + β_a + β_b + 2 β_a β_b; X]`, where `β_a` counts
  the edges that separate `a` from the one of `c, d` in its cluster, and `β_b` is the same for `b`.
* `Network.bernCov_conn_le_bernExp_separating`, `Network.bernCov_conn_le_card_sub_one_mul`: for
  three points `Cov (a ∼ b, a ∼ d) ≤ E[1 + β(b, d); b ∼ d ≁ a] ≤ (n - 1) P(b ∼ d ≁ a)`.
* `Network.bernCov_le_of_card_randomEdges_le`: `v ≤ (1 + m + m ² / 2) P(X)` if at most `m` edges are
  random.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-! ### Separating edges -/

section Separating

variable [Fintype E] [DecidableEq E]

open Classical in
/-- The open edges with probability less than `1` that separate `x` from `z`: if one of them is
closed, `x` and `z` are not joined. (Sure edges never need a repair.) -/
noncomputable def separatingEdges (G : Network V E) (p : E → ℝ) (ω : E → Bool) (x z : V) :
    Finset E :=
  {e | p e ≠ 1 ∧ ω e = true ∧ ¬G.conn (Function.update ω e false) x z}

/-- Membership in `Network.separatingEdges`. -/
@[simp]
theorem mem_separatingEdges {p : E → ℝ} {ω : E → Bool} {x z : V} {e : E} :
    e ∈ G.separatingEdges p ω x z ↔
      p e ≠ 1 ∧ ω e = true ∧ ¬G.conn (Function.update ω e false) x z := by
  simp [separatingEdges]

/-- Nothing separates a vertex from itself. -/
@[simp]
theorem separatingEdges_self (p : E → ℝ) (ω : E → Bool) (x : V) :
    G.separatingEdges p ω x x = ∅ := by
  ext e
  simp

variable [Fintype V]

/-- **Separating edges lie in the cluster**: an edge that separates two joined vertices `x` and `z`
meets the cluster of `x`. -/
theorem not_disjoint_of_mem_separatingEdges {p : E → ℝ} {ω : E → Bool} {x z : V} {e : E}
    (hxz : G.conn ω x z) (he : e ∈ G.separatingEdges p ω x z) :
    ¬Disjoint (G.members e) (G.cluster ω {x}) := fun hd => by
  have h := cluster_update_false_of_disjoint hd
  exact (mem_separatingEdges.1 he).2.2 (mem_cluster_singleton.1 (h ▸ mem_cluster_singleton.2 hxz))

/-- An edge that does not meet the cluster of `x` does not change the edges that separate `x` from a
vertex `z` of its cluster. -/
theorem separatingEdges_update_of_disjoint {p : E → ℝ} {ω : E → Bool} {x z : V} {e : E}
    (hxz : G.conn ω x z) (hd : Disjoint (G.members e) (G.cluster ω {x})) (b : Bool) :
    G.separatingEdges p (Function.update ω e b) x z = G.separatingEdges p ω x z := by
  have hcl : G.cluster (Function.update ω e b) {x} = G.cluster ω {x} :=
    cluster_update_of_disjoint hd b
  have hxz' : G.conn (Function.update ω e b) x z :=
    mem_cluster_singleton.1 (hcl ▸ mem_cluster_singleton.2 hxz)
  ext f
  rcases eq_or_ne f e with rfl | hf
  · exact iff_of_false (fun h => not_disjoint_of_mem_separatingEdges hxz' h (hcl ▸ hd))
      fun h => not_disjoint_of_mem_separatingEdges hxz h hd
  · have hd' : Disjoint (G.members e) (G.cluster (Function.update ω f false) {x}) :=
      hd.mono_right (G.cluster_mono (update_le_self_iff.2 (Bool.false_le _)) _)
    have h := cluster_update_of_disjoint hd' b
    rw [mem_separatingEdges, mem_separatingEdges, Function.update_of_ne hf,
      Function.update_comm hf.symm, ← mem_cluster_singleton,
      ← mem_cluster_singleton (ω := Function.update ω f false), h]

/-- **At most `|C(x)| - 1` edges separate**: if `x` and `z` are joined, fewer hyperedges separate
them than their cluster has vertices. A member of a separating hyperedge that is cut off from `x`
determines the hyperedge. -/
theorem card_separatingEdges_lt {p : E → ℝ} {ω : E → Bool} {x z : V}
    (hxz : G.conn ω x z) : #(G.separatingEdges p ω x z) < #(G.cluster ω {x}) := by
  classical
  have : Nonempty (V × V) := ⟨(x, x)⟩
  -- the ends of a separating edge
  have hends : ∀ e ∈ G.separatingEdges p ω x z, ∃ w : V × V, w.1 ∈ G.members e ∧
      w.2 ∈ G.members e ∧ G.conn (Function.update ω e false) x w.1 ∧
      ¬G.conn (Function.update ω e false) x w.2 := fun e he => by
    obtain ⟨-, -, hn⟩ := mem_separatingEdges.1 he
    obtain ⟨u, hu, w, hw, hxu, hwz⟩ := (G.conn_update_false_or hxz).resolve_left hn
    exact ⟨(u, w), hu, hw, hxu, fun h => hn ((G.conn _).trans' h hwz)⟩
  choose! w hw1 hw2 hx1 hx2 using hends
  have hle (e : E) : Function.update ω e false ≤ ω := update_le_self_iff.2 (Bool.false_le _)
  have hx : x ∈ G.cluster ω {x} := G.subset_cluster ω {x} (mem_singleton_self x)
  rw [← card_erase_add_one hx, Nat.lt_succ_iff]
  refine card_le_card_of_injOn (fun e => (w e).2) (fun e he => ?_) fun e he f hf hef => ?_
  · refine mem_coe.2 (mem_erase.2 ⟨fun h => hx2 e he ?_, mem_cluster_singleton.2 ?_⟩)
    · dsimp only at h
      rw [h]
    · exact (G.conn ω).trans' (G.conn_mono (hle e) (hx1 e he))
        (.rel _ _ ⟨e, (mem_separatingEdges.1 he).2.1, hw1 e he, hw2 e he⟩)
  · by_contra hne
    dsimp only at hef
    -- without `e` the cluster of `x` does not meet `f`, so it does not need `f`
    have key : ∀ e ∈ G.separatingEdges p ω x z, ∀ f ∈ G.separatingEdges p ω x z, e ≠ f →
        (w e).2 = (w f).2 → G.conn (Function.update ω f false) x (w e).1 := by
      intro e he f hf hne hef
      have hfo := (mem_separatingEdges.1 hf).2.1
      have hd : Disjoint (G.members f) (G.cluster (Function.update ω e false) {x}) := by
        by_contra hd
        refine hx2 e he (mem_cluster_singleton.1 (G.members_subset_cluster
          (by rwa [Function.update_of_ne hne.symm]) hd ?_))
        rw [hef]
        exact hw2 f hf
      have h1 := cluster_update_false_of_disjoint hd
      have h2 : (w e).1 ∈ G.cluster (Function.update (Function.update ω e false) f false) {x} := by
        rw [h1]
        exact mem_cluster_singleton.2 (hx1 e he)
      refine G.conn_mono ?_ (mem_cluster_singleton.1 h2)
      rw [Function.update_comm hne]
      exact update_le_self_iff.2 (Bool.false_le _)
    refine hx2 f hf ((G.conn _).trans' (key e he f hf hne hef) (hef ▸ ?_))
    exact .rel _ _ ⟨e, by rw [Function.update_of_ne hne]; exact (mem_separatingEdges.1 he).2.1,
      hw1 e he, hw2 e he⟩

end Separating

/-! ### The repair of one edge -/

section Repair

variable [DecidableEq E]

variable [Fintype V]

/-- A blue edge between two different red clusters is not red, so its repair opens it in red. -/
theorem swapAt_fst_of_blue {D : Colouring E} {x z : V} {e : E} (hxz : ¬G.conn D.1 x z)
    (he : D.2 e = true) (hx : ¬Disjoint (G.members e) (G.cluster D.1 {x}))
    (hz : ¬Disjoint (G.members e) (G.cluster D.1 {z})) :
    D.1 e = false ∧ (swapAt e D).1 = Function.update D.1 e true := by
  refine ⟨?_, by rw [swapAt_eq, he]⟩
  by_contra h
  obtain ⟨w, hw, hwz⟩ := not_disjoint_iff.1 hz
  exact disjoint_left.1 (disjoint_cluster_singleton.2 hxz)
    (G.members_subset_cluster (by simpa using h) hx hw) hwz

variable [Fintype E]

/-- **Repair**: exchange the colours of a blue edge `e` between two different red clusters, those of
`x` and `z`. In the new colouring red joins `x` and `z`, and `e` is one of the red edges with
probability less than `1` that separate them, if the colouring has positive probability. So the
colouring can be recovered from the new one and from one of `β(x, z)` edges. -/
theorem conn_swapAt_of_blue {D : Colouring E} {x z : V} {e : E} (hxz : ¬G.conn D.1 x z)
    (he : D.2 e = true) (hx : ¬Disjoint (G.members e) (G.cluster D.1 {x}))
    (hz : ¬Disjoint (G.members e) (G.cluster D.1 {z})) :
    G.conn (swapAt e D).1 x z ∧ ∀ p : E → ℝ, pairWeight p D ≠ 0 →
      e ∈ G.separatingEdges p (swapAt e D).1 x z := by
  obtain ⟨hr, h1⟩ := swapAt_fst_of_blue hxz he hx hz
  obtain ⟨u, hu, hxu⟩ := not_disjoint_iff.1 hx
  obtain ⟨w, hw, hzw⟩ := not_disjoint_iff.1 hz
  have hle : G.conn D.1 ≤ G.conn (Function.update D.1 e true) :=
    G.conn_mono (le_update_self_iff.2 (Bool.le_true _))
  rw [h1]
  refine ⟨(G.conn _).trans' (hle (mem_cluster_singleton.1 hxu)) ((G.conn _).trans'
    (.rel _ _ ⟨e, Function.update_self .., hu, hw⟩)
      ((G.conn _).symm' (hle (mem_cluster_singleton.1 hzw)))), fun p hp => ?_⟩
  refine mem_separatingEdges.2 ⟨fun hpe => ?_, Function.update_self .., ?_⟩
  swap
  · rwa [Function.update_idem, Function.update_eq_self_iff.2 hr.symm]
  have h2 := bernWeight_ne_zero_iff.1 (left_ne_zero_of_mul hp) e
  simp [hr, hpe] at h2

open Classical in
/-- **The count of a repair.** Let `F` be a function of the colourings that vanishes unless the red
clusters of `x` and `z` are different and some red or blue edge joins them, and suppose that
`F D ≤ F' (swapAt e D)` for every blue edge `e` between these clusters. Then the mean of `F` is at
most the mean of `β(x, z) F'`: a colouring arises from at most `β(x, z)` colourings by the repair of
one edge. -/
theorem sum_repair_le {p : E → ℝ} (hp : IsBias p) (x z : V) {F F' : Colouring E → ℝ}
    (hF' : ∀ D, 0 ≤ F' D)
    (h0 : ∀ D, ¬(¬G.conn D.1 x z ∧ G.Adjacent D (G.cluster D.1 {x}) (G.cluster D.1 {z})) → F D ≤ 0)
    (hF : ∀ D e, ¬G.conn D.1 x z → D.2 e = true → ¬Disjoint (G.members e) (G.cluster D.1 {x}) →
      ¬Disjoint (G.members e) (G.cluster D.1 {z}) → F D ≤ F' (swapAt e D)) :
    ∑ D, pairWeight p D * F D ≤
      ∑ D, pairWeight p D * (#(G.separatingEdges p D.1 x z) * F' D) := by
  let S (e : E) (D : Colouring E) : ℝ :=
    if e ∈ G.separatingEdges p D.1 x z then F' D else 0
  have hS (e : E) (D : Colouring E) : 0 ≤ S e D := by
    simp only [S]
    split_ifs
    exacts [hF' D, le_rfl]
  calc ∑ D, pairWeight p D * F D ≤ ∑ D, pairWeight p D * ∑ e, S e (swapAt e D) := by
        refine sum_le_sum fun D _ => ?_
        rcases eq_or_ne (pairWeight p D) 0 with hw | hw
        · simp [hw]
        refine mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg hp D)
        by_cases h : ¬G.conn D.1 x z ∧ G.Adjacent D (G.cluster D.1 {x}) (G.cluster D.1 {z})
        · obtain ⟨hxz, e, hcol, hx, hz⟩ := h
          have he : D.2 e = true := hcol.resolve_left fun h1 => by
            obtain ⟨w, hw, hwz⟩ := not_disjoint_iff.1 hz
            exact disjoint_left.1 (disjoint_cluster_singleton.2 hxz)
              (G.members_subset_cluster h1 hx hw) hwz
          refine le_trans ?_ (single_le_sum (f := fun e => S e (swapAt e D))
            (fun e _ => hS e _) (mem_univ e))
          simp only [S]
          rw [ite_eq_left ((conn_swapAt_of_blue hxz he hx hz).2 p hw)]
          exact hF D e hxz he hx hz
        · exact (h0 D h).trans (sum_nonneg fun e _ => hS e _)
    _ = ∑ D, pairWeight p D * ∑ e, S e D := by
        simp only [mul_sum]
        rw [sum_comm]
        exact (sum_congr rfl fun e _ => sum_pairWeight_comp_swapOn p {e} (S e)).trans sum_comm
    _ = _ := by
        refine sum_congr rfl fun D _ => ?_
        simp only [S, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

end Repair

/-! ### Two repairs -/

section Sums

variable [Fintype E] [DecidableEq E] [Fintype V]

open Classical in
/-- The weight `β(y, z') (1 + β(x, z))` of a configuration in which `x ∼ z` and `y ∼ z'` lie in two
different clusters, and `0` elsewhere. -/
noncomputable def sepWeight (G : Network V E) (p : E → ℝ) (x y z z' : V) (ω : E → Bool) : ℝ :=
  if G.conn ω x z ∧ G.conn ω y z' ∧ ¬G.conn ω x y then
    #(G.separatingEdges p ω y z') * (1 + #(G.separatingEdges p ω x z)) else 0

omit [Fintype E] in
/-- What the repair of a blue edge between the red clusters of `y` and `z'` keeps, in a bond
network: the red cluster of a vertex `x` outside these two clusters. -/
private theorem swapAt_keeps (hG : G.IsBond) {D : Colouring E} {x y z' : V} {e : E}
    (hyz : ¬G.conn D.1 y z') (he : D.2 e = true)
    (hy : ¬Disjoint (G.members e) (G.cluster D.1 {y}))
    (hz : ¬Disjoint (G.members e) (G.cluster D.1 {z'})) (hxy : ¬G.conn D.1 x y)
    (hxz : ¬G.conn D.1 x z') :
    Disjoint (G.members e) (G.cluster D.1 {x}) ∧
      G.cluster (swapAt e D).1 {x} = G.cluster D.1 {x} := by
  obtain ⟨u, hu, hyu⟩ := not_disjoint_iff.1 hy
  obtain ⟨w, hw, hzw⟩ := not_disjoint_iff.1 hz
  have hdy := disjoint_cluster_singleton.2 hxy
  have hdz := disjoint_cluster_singleton.2 hxz
  have huw : u ≠ w := fun h =>
    disjoint_left.1 (disjoint_cluster_singleton.2 hyz) hyu (h ▸ hzw)
  have hd := hG.disjoint_members hu hw huw (fun h => disjoint_left.1 hdy h hyu)
    fun h => disjoint_left.1 hdz h hzw
  exact ⟨hd, by
    rw [(swapAt_fst_of_blue hyz he hy hz).2]
    exact cluster_update_of_disjoint hd true⟩

open Classical in
/-- One missing edge: the colourings of `Network.NearY` lead to red crossings by the repair of an
edge between the red clusters of `y` and `z'`. -/
private theorem sum_nearY_le_sep (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (x y z z' : V) :
    ∑ D, pairWeight p D * (if G.NearY x y z z' D then 1 else 0) ≤
      ∑ D, pairWeight p D * (#(G.separatingEdges p D.1 y z') *
        if G.RedCross x y z z' D then 1 else 0) := by
  refine sum_repair_le hp y z' (fun D => by split_ifs <;> norm_num) (fun D h => ?_)
    fun D e hyz he hy hz => ?_
  · rw [ite_eq_right fun hN => h ⟨(nearY_iff.1 hN).2.2.2.1, (nearY_iff.1 hN).2.2.2.2⟩]
  · by_cases hN : G.NearY x y z z' D
    · obtain ⟨hxz, hxy, hxz', -, -⟩ := nearY_iff.1 hN
      have hcl := (swapAt_keeps hG hyz he hy hz hxy hxz').2
      rw [ite_eq_left hN, ite_eq_left (redCross_iff.2 ⟨mem_cluster_singleton.1
        (hcl ▸ mem_cluster_singleton.2 hxz), (conn_swapAt_of_blue hyz he hy hz).1, fun h =>
          hxy (mem_cluster_singleton.1 (hcl ▸ mem_cluster_singleton.2 h))⟩)]
    · rw [ite_eq_right hN]
      split_ifs <;> norm_num

open Classical in
/-- Two missing edges: the colourings of `Network.NearW` lead to red crossings by the repair of an
edge between the red clusters of `y` and `z'` and of one between those of `x` and `z`. -/
private theorem sum_nearW_le_sep (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (x y z z' : V) :
    ∑ D, pairWeight p D * (if G.NearW x y z z' D then 1 else 0) ≤
      ∑ D, pairWeight p D * (#(G.separatingEdges p D.1 x z) *
        (#(G.separatingEdges p D.1 y z') * if G.RedCross x y z z' D then 1 else 0)) := by
  -- after the first repair
  let P (D : Colouring E) : Prop := G.conn D.1 y z' ∧ ¬G.conn D.1 x y ∧ ¬G.conn D.1 y z ∧
    ¬G.conn D.1 x z ∧ G.Adjacent D (G.cluster D.1 {x}) (G.cluster D.1 {z})
  have h1 : ∑ D, pairWeight p D * (if G.NearW x y z z' D then 1 else 0) ≤
      ∑ D, pairWeight p D * (#(G.separatingEdges p D.1 y z') * if P D then 1 else 0) := by
    refine sum_repair_le hp y z' (fun D => by split_ifs <;> norm_num) (fun D h => ?_)
      fun D e hyz he hy hz => ?_
    · rw [ite_eq_right fun hN => h ⟨(nearW_iff.1 hN).1.2.2.2.2.1, (nearW_iff.1 hN).2.2⟩]
    · by_cases hN : G.NearW x y z z' D
      · obtain ⟨⟨hxy, hxz, hxz', hyz1, -, hzz'⟩, ⟨g, hg, hgx, hgz⟩, -⟩ := nearW_iff.1 hN
        obtain ⟨hdx, hcx⟩ := swapAt_keeps hG hyz he hy hz hxy hxz'
        obtain ⟨-, hcz⟩ := swapAt_keeps hG hyz he hy hz (fun h => hyz1 ((G.conn _).symm' h)) hzz'
        have hge : g ≠ e := fun h => hgx (h ▸ hdx)
        have hnc {u w : V} (hcu : G.cluster (swapAt e D).1 {u} = G.cluster D.1 {u})
            (h : ¬G.conn D.1 u w) : ¬G.conn (swapAt e D).1 u w := fun h' =>
          h (mem_cluster_singleton.1 (hcu ▸ mem_cluster_singleton.2 h'))
        have hP : P (swapAt e D) := by
          refine ⟨(conn_swapAt_of_blue hyz he hy hz).1, hnc hcx hxy, fun h =>
            hnc hcz (fun h => hyz1 ((G.conn _).symm' h)) ((G.conn _).symm' h), hnc hcx hxz, ?_⟩
          rw [hcx, hcz]
          exact ⟨g, by simpa [swapAt, hge] using hg, hgx, hgz⟩
        rw [ite_eq_left hN, ite_eq_left hP]
      · rw [ite_eq_right hN]
        split_ifs <;> norm_num
  refine h1.trans (sum_repair_le hp x z (fun D => by positivity) (fun D h => ?_)
    fun D e hxz he hx hz => ?_)
  · rw [ite_eq_right fun hP => h ⟨hP.2.2.2.1, hP.2.2.2.2⟩, mul_zero]
  · by_cases hP : P D
    · obtain ⟨hyz', hxy, hyz, -, -⟩ := hP
      obtain ⟨hdy, hcy⟩ := swapAt_keeps hG hxz he hx hz (fun h => hxy ((G.conn _).symm' h)) hyz
      have hsep : G.separatingEdges p (swapAt e D).1 y z' = G.separatingEdges p D.1 y z' := by
        rw [(swapAt_fst_of_blue hxz he hx hz).2]
        exact separatingEdges_update_of_disjoint hyz' hdy true
      have hR : G.RedCross x y z z' (swapAt e D) := by
        refine redCross_iff.2 ⟨(conn_swapAt_of_blue hxz he hx hz).1,
          mem_cluster_singleton.1 (hcy ▸ mem_cluster_singleton.2 hyz'), fun h => hxy ?_⟩
        exact (G.conn _).symm' (mem_cluster_singleton.1
          (hcy ▸ mem_cluster_singleton.2 ((G.conn _).symm' h)))
      rw [ite_eq_left hR, hsep]
      split_ifs <;> simp
    · rw [ite_eq_right hP, mul_zero]
      positivity

open Classical in
/-- **The roles `(x, y; z, z')` are rare**: the sources with these roles have probability at most
`E[β(y, z') (1 + β(x, z)); x ∼ z, y ∼ z', x ≁ y]`. -/
theorem sum_roles_le_sepWeight [DecidableEq V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (x y z z' : V) :
    ∑ D, pairWeight p D * (if G.Roles x y z z' D then 1 else 0) ≤
      bernExp p (G.sepWeight p x y z z') := by
  let N (D : Colouring E) : ℝ :=
    (if G.NearY x y z z' D then 1 else 0) + if G.NearW x y z z' D then 1 else 0
  calc ∑ D, pairWeight p D * (if G.Roles x y z z' D then 1 else 0)
      ≤ ∑ D, pairWeight p D * N (G.stage [(y, false), (z', true), (x, false)] {1, 3} D) := by
        refine sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (pairWeight_nonneg hp D)
        have h0 : ∀ P : Prop, (0 : ℝ) ≤ if P then 1 else 0 := fun P => by split_ifs <;> norm_num
        by_cases h : G.Roles x y z z' D
        · rw [ite_eq_left h]
          rcases nearY_or_nearW_stage_of_roles h with h' | h'
          · exact (ite_eq_left h').ge.trans (le_add_of_nonneg_right (h0 _))
          · exact (ite_eq_left h').ge.trans (le_add_of_nonneg_left (h0 _))
        · rw [ite_eq_right h]
          exact add_nonneg (h0 _) (h0 _)
    _ = ∑ D, pairWeight p D * N D := G.sum_pairWeight_comp_stage p _ _ N
    _ ≤ ∑ D, pairWeight p D * G.sepWeight p x y z z' D.1 := by
        simp only [N, mul_add, sum_add_distrib]
        refine (add_le_add (sum_nearY_le_sep hG hp x y z z')
          (sum_nearW_le_sep hG hp x y z z')).trans_eq ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun D _ => ?_
        simp only [sepWeight, redCross_iff]
        split_ifs <;> ring
    _ = _ := sum_pairWeight_fst p _

end Sums

/-! ### The bounds for the covariance -/

section Bounds

variable [Fintype E] [DecidableEq E]

open Classical in
/-- The number of the edges with probability less than `1` that separate `a` from the one of `c`,
`d` that lies in its cluster (in a crossing exactly one of them does). -/
noncomputable def sepCount (G : Network V E) (p : E → ℝ) (ω : E → Bool) (a c d : V) : ℕ :=
  #(G.separatingEdges p ω a (if G.conn ω a c then c else d))

open Classical in
omit [Fintype E] [DecidableEq E] in
/-- If the cluster of `a` contains `c` or `d`, it contains the vertex chosen in
`Network.sepCount`. -/
private theorem conn_ite {ω : E → Bool} {a c d : V} (h : G.conn ω a c ∨ G.conn ω a d) :
    G.conn ω a (if G.conn ω a c then c else d) := by
  split_ifs with hc
  exacts [hc, h.resolve_left hc]

/-- If the cluster of `a` contains `c` or `d`, then `β_a ≤ |C(a)| - 1`. -/
theorem sepCount_lt_card_cluster [Fintype V] (p : E → ℝ) {ω : E → Bool} {a c d : V}
    (h : G.conn ω a c ∨ G.conn ω a d) : G.sepCount p ω a c d < #(G.cluster ω {a}) :=
  card_separatingEdges_lt (conn_ite h)

/-- On one configuration, `1 + β_a + β_b + 2 β_a β_b` on the crossing event is `1` plus the weights
of the four roles. -/
private theorem indicator_crossing_sep_eq (p : E → ℝ) (a b c d : V) (ω : E → Bool) :
    {ω | IsCrossing (G.conn ω) a b c d}.indicator (fun ω => 1 + (G.sepCount p ω a c d : ℝ) +
        G.sepCount p ω b c d + 2 * G.sepCount p ω a c d * G.sepCount p ω b c d) ω =
      {ω | IsCrossing (G.conn ω) a b c d}.indicator 1 ω +
        (G.sepWeight p a b c d ω + G.sepWeight p a b d c ω + G.sepWeight p b a c d ω +
          G.sepWeight p b a d c ω) := by
  simp only [sepWeight]
  have hs : ∀ {u v : V}, G.conn ω u v → G.conn ω v u := fun h => (G.conn ω).symm' h
  have ht : ∀ {u v w : V}, G.conn ω u v → G.conn ω v w → G.conn ω u w :=
    fun h h' => (G.conn ω).trans' h h'
  by_cases hX : IsCrossing (G.conn ω) a b c d
  · have hXm : ω ∈ {ω | IsCrossing (G.conn ω) a b c d} := hX
    rw [Set.indicator_of_mem hXm, Set.indicator_of_mem hXm, Pi.one_apply]
    obtain ⟨hab, ⟨hac, hbd⟩ | ⟨had, hbc⟩⟩ := hX
    · have had : ¬G.conn ω a d := fun h => hab (ht h (hs hbd))
      have hbc : ¬G.conn ω b c := fun h => hab (hs (ht h (hs hac)))
      rw [ite_eq_left ⟨hac, hbd, hab⟩, ite_eq_right fun h => had h.1, ite_eq_right fun h => hbc h.1,
        ite_eq_left ⟨hbd, hac, fun h => hab (hs h)⟩, sepCount, sepCount, ite_eq_left hac,
        ite_eq_right hbc]
      ring
    · have hac : ¬G.conn ω a c := fun h => hab (ht h (hs hbc))
      have hbd : ¬G.conn ω b d := fun h => hab (hs (ht h (hs had)))
      rw [ite_eq_right fun h => hac h.1, ite_eq_left ⟨had, hbc, hab⟩,
        ite_eq_left ⟨hbc, had, fun h => hab (hs h)⟩, ite_eq_right fun h => hbd h.1, sepCount,
        sepCount, ite_eq_right hac, ite_eq_left hbc]
      ring
  · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX,
      ite_eq_right fun h => hX ⟨h.2.2, .inl ⟨h.1, h.2.1⟩⟩,
      ite_eq_right fun h => hX ⟨h.2.2, .inr ⟨h.1, h.2.1⟩⟩,
      ite_eq_right fun h => hX ⟨fun h' => h.2.2 (hs h'), .inr ⟨h.2.1, h.1⟩⟩,
      ite_eq_right fun h => hX ⟨fun h' => h.2.2 (hs h'), .inl ⟨h.2.1, h.1⟩⟩]
    ring

/-- **Separating edges control the covariance.** In bond percolation the covariance of the events
that `a, b` are joined and that `c, d` are joined is at most
`E[1 + β_a + β_b + 2 β_a β_b; X]`, where `X` is the event of a crossing and `β_a` is the number of
the edges that separate `a` from the one of `c, d` in its cluster, and `β_b` is the same for `b`. -/
theorem bernCov_le_bernExp_separating [Finite V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        1 + (G.sepCount p ω a c d : ℝ) + G.sepCount p ω b c d +
          2 * G.sepCount p ω a c d * G.sepCount p ω b c d) := by
  classical
  have := Fintype.ofFinite V
  have hX : ∑ D, pairWeight p D * (if IsCrossing (G.conn D.2) a b c d then (1 : ℝ) else 0) =
      bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator 1) :=
    (sum_pairWeight_snd p (fun ω => if IsCrossing (G.conn ω) a b c d then (1 : ℝ) else 0)).trans
      (bernExp_congr p fun ω => by simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply])
  rw [bernCov_eq_sum_signedSource, bernExp_congr p (indicator_crossing_sep_eq p a b c d)]
  simp only [bernExp_add]
  refine (sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (signedSource_le hG a b c d D)
    (pairWeight_nonneg hp D)).trans ?_
  simp only [mul_add, sum_add_distrib]
  rw [hX]
  exact add_le_add le_rfl (add_le_add (add_le_add (add_le_add
    (sum_roles_le_sepWeight hG hp a b c d) (sum_roles_le_sepWeight hG hp a b d c))
    (sum_roles_le_sepWeight hG hp b a c d)) (sum_roles_le_sepWeight hG hp b a d c))

/-- **Three points.** In a bond network on `n` vertices
`Cov (a ∼ b, a ∼ d) ≤ E[1 + β(b, d); b ∼ d ≁ a]`, where `β(b, d)` is the number of the edges that
separate `b` from `d`. -/
theorem bernCov_conn_le_bernExp_separating [Finite V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a d}.indicator 1) ≤
      bernExp p ({ω | G.conn ω b d ∧ ¬G.conn ω a b}.indicator fun ω =>
        1 + (#(G.separatingEdges p ω b d) : ℝ)) := by
  refine (bernCov_le_bernExp_separating hG hp a b a d).trans_eq (bernExp_congr p fun ω => ?_)
  have hiff : IsCrossing (G.conn ω) a b a d ↔ G.conn ω b d ∧ ¬G.conn ω a b := by
    refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, .inl ⟨(G.conn ω).refl' a, h.1⟩⟩⟩
    exact h.2.elim (fun h' => h'.2) fun h' => absurd ((G.conn ω).symm' h'.2) h.1
  by_cases h : G.conn ω b d ∧ ¬G.conn ω a b
  · have hba : ¬G.conn ω b a := fun h' => h.2 ((G.conn ω).symm' h')
    rw [Set.indicator_of_mem (by exact hiff.2 h), Set.indicator_of_mem (by exact h), sepCount,
      sepCount, ite_eq_left ((G.conn ω).refl' a), ite_eq_right hba, separatingEdges_self]
    simp
  · rw [Set.indicator_of_notMem (by exact fun h' => h (hiff.1 h')),
      Set.indicator_of_notMem (by exact h)]

/-- **Three points, with the number of vertices**: in a bond network on `n` vertices
`Cov (a ∼ b, a ∼ d) ≤ (n - 1) P(b ∼ d ≁ a)`. -/
theorem bernCov_conn_le_card_sub_one_mul [Fintype V] (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a d}.indicator 1) ≤
      (Fintype.card V - 1) * bernProb p {ω | G.conn ω b d ∧ ¬G.conn ω a b} := by
  classical
  refine (bernCov_conn_le_bernExp_separating hG hp a b d).trans ?_
  rw [bernProb_def, ← bernExp_const_mul]
  refine bernExp_mono hp fun ω => ?_
  by_cases h : G.conn ω b d ∧ ¬G.conn ω a b
  · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h), Pi.one_apply, mul_one]
    have h1 := card_separatingEdges_lt (p := p) h.1
    have h2 : #(G.cluster ω {b}) ≤ Fintype.card V - 1 := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ a)]
      refine card_le_card fun v hv => mem_erase.2 ⟨?_, mem_univ v⟩
      rintro rfl
      exact h.2 ((G.conn ω).symm' (mem_cluster_singleton.1 hv))
    have h3 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
    rw [le_sub_iff_add_le, add_right_comm]
    exact_mod_cast (by omega : 1 + 1 + #(G.separatingEdges p ω b d) ≤ Fintype.card V)
  · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem (by exact h), mul_zero]

/-- `Network.bernCov_le_of_card_randomEdges_le` for finitely many vertices. -/
private theorem bernCov_le_of_card_randomEdges_le_of_finite [Finite V] (hG : G.IsBond) {p : E → ℝ}
    (hp : IsBias p) (a b c d : V) {m : ℕ} (hm : #(randomEdges p) ≤ m) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      (1 + m + 1 / 2 * m ^ 2) * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  classical
  have := Fintype.ofFinite V
  refine (bernCov_le_bernExp_separating hG hp a b c d).trans ?_
  rw [bernProb_def, ← bernExp_const_mul]
  refine sum_le_sum fun ω _ => ?_
  dsimp only
  rcases eq_or_ne (bernWeight p ω) 0 with hw | hw
  · rw [hw, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp ω)
  by_cases hX : IsCrossing (G.conn ω) a b c d
  swap
  · rw [Set.indicator_of_notMem (by exact hX), Set.indicator_of_notMem (by exact hX), mul_zero]
  rw [Set.indicator_of_mem (by exact hX), Set.indicator_of_mem (by exact hX), Pi.one_apply, mul_one]
  -- the two sets of edges are disjoint and random
  have hrand (x z : V) : G.separatingEdges p ω x z ⊆ randomEdges p := fun e he => by
    obtain ⟨h1, h2, -⟩ := mem_separatingEdges.1 he
    refine mem_randomEdges.2 ⟨fun h0 => ?_, h1⟩
    have h3 := bernWeight_ne_zero_iff.1 hw e
    simp [h2, h0] at h3
  have ha := conn_ite (hX.2.imp And.left And.left)
  have hb := conn_ite (hX.2.symm.imp And.right And.right)
  have hdisj : Disjoint (G.separatingEdges p ω a (if G.conn ω a c then c else d))
      (G.separatingEdges p ω b (if G.conn ω b c then c else d)) := by
    refine disjoint_left.2 fun e he hf => ?_
    obtain ⟨w, hw', hwb⟩ := not_disjoint_iff.1 (not_disjoint_of_mem_separatingEdges hb hf)
    exact disjoint_left.1 (disjoint_cluster_singleton.2 hX.1) (G.members_subset_cluster
      (mem_separatingEdges.1 he).2.1 (not_disjoint_of_mem_separatingEdges ha he) hw') hwb
  have hsum : G.sepCount p ω a c d + G.sepCount p ω b c d ≤ m := by
    rw [sepCount, sepCount, ← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (hrand _ _) (hrand _ _))).trans hm
  have hsum' : (G.sepCount p ω a c d : ℝ) + G.sepCount p ω b c d ≤ m := by exact_mod_cast hsum
  have h0 : (0 : ℝ) ≤ G.sepCount p ω a c d + G.sepCount p ω b c d := by positivity
  nlinarith [sq_nonneg ((G.sepCount p ω a c d : ℝ) - G.sepCount p ω b c d)]

/-- **Few random edges.** If at most `m` edges of a bond network are random, the covariance of the
events that `a, b` are joined and that `c, d` are joined is at most `1 + m + m ² / 2` times the
probability of a crossing: in a crossing the edges that separate `a` and those that separate `b` lie
in two different clusters. The number of vertices may be infinite. -/
theorem bernCov_le_of_card_randomEdges_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V)
    {m : ℕ} (hm : #(randomEdges p) ≤ m) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      (1 + m + 1 / 2 * m ^ 2) * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  classical
  -- finitely many vertices are enough
  obtain ⟨S, G, hS, rfl⟩ := G.exists_map_subtypeVal_eq {a, b, c, d}
  have hG' : G.IsBond := fun e => by
    simpa only [members_map, card_image_of_injective _ Subtype.val_injective] using hG e
  have h := bernCov_le_of_card_randomEdges_le_of_finite hG' hp ⟨a, hS (by simp)⟩ ⟨b, hS (by simp)⟩
    ⟨c, hS (by simp)⟩ ⟨d, hS (by simp)⟩ hm
  have hc (ω : E → Bool) (x y : S) : G.conn ω x y ↔ (G.map Subtype.val).conn ω x y :=
    (Setoid.ext_iff.1 (G.comap_conn_map Subtype.val_injective ω) x y).symm
  simpa only [isCrossing_iff, hc] using h

end Bounds

end Percolation.Network
