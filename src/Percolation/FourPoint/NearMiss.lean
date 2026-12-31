/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.Defs
public import Percolation.FourPoint.SignedSource

/-!
# Near misses of a crossing

Outline: `GUIDE.md` §9.2.

Let `D = (red, blue)` be two independent copies of a bond network and `a, b, c, d` vertices. By
`Network.bernCov_eq_sum_signedSource` the covariance of the connections `a ∼ b` and `c ∼ d` is the
mean of the signed source `s(D)`. This module leads a colouring with `s = 1` by one stage to a near
miss of a red crossing. Write `C(v)` for the red cluster of `v`; two sets of vertices are *adjacent*
when a hyperedge that is red or blue meets both (`Network.Adjacent`).

* `Network.RedCross x y z z' D`: red joins `x` with `z` and `y` with `z'`, but not `x` with `y`.
* `Network.NearY x y z z' D`: one edge is missing for this crossing. The vertex `z` lies in `C(x)`,
  and `C(y)`, `C(z')` are adjacent; the clusters `C(x)`, `C(y)`, `C(z')` are distinct.
* `Network.NearW x y z z' D`: two edges are missing. The four clusters are distinct, `C(x)` is
  adjacent to `C(z)`, and `C(y)` to `C(z')`.

*The case `s = 1`.* Let `s = 1` and let blue have no crossing. Then the colouring splits for the
roles `a, b` or `b, a` (`Network.IsSplit`, `Network.isSplit_of_signedSource_eq_one`), and a split
gives roles `(x, y; z, z')` (`Network.Roles`, `Network.roles_of_isSplit`): `x, y` is `a, b` or
`b, a`, and `z, z'` is `c, d` or `d, c`. In given roles the stage `Σ = (y, blue), (z', red),
(x, blue)` with the classes `{1, 3}` leads to one of the two near misses
(`Network.nearY_or_nearW_stage_of_roles`). Stages preserve the weight of two copies.

`Percolation.FourPoint.Separating` repairs the missing edges and counts the colourings that lead to
one crossing.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-! ### Near misses -/

variable (G) in
/-- Some hyperedge that is red or blue meets both `S` and `T`. -/
def Adjacent (D : Colouring E) (S T : Finset V) : Prop :=
  ∃ e, (D.1 e = true ∨ D.2 e = true) ∧ ¬Disjoint (G.members e) S ∧ ¬Disjoint (G.members e) T

variable (G) in
/-- **A red crossing** `xz | yz'`: red joins `x` with `z` and `y` with `z'`, but not `x` with
`y`. -/
def RedCross (x y z z' : V) (D : Colouring E) : Prop :=
  G.conn D.1 x z ∧ G.conn D.1 y z' ∧ ¬G.conn D.1 x y

/-- Unfolding of `Network.Adjacent`. -/
theorem adjacent_iff {D : Colouring E} {S T : Finset V} :
    G.Adjacent D S T ↔
      ∃ e, (D.1 e = true ∨ D.2 e = true) ∧ ¬Disjoint (G.members e) S ∧
        ¬Disjoint (G.members e) T :=
  Iff.rfl

/-- Unfolding of `Network.RedCross`. -/
theorem redCross_iff {x y z z' : V} {D : Colouring E} :
    G.RedCross x y z z' D ↔ G.conn D.1 x z ∧ G.conn D.1 y z' ∧ ¬G.conn D.1 x y :=
  Iff.rfl

variable [Fintype V]

variable (G) in
/-- **One missing edge**: red joins `x` with `z`, the red clusters of `x`, `y`, `z'` are distinct,
and an edge with some colour joins those of `y` and `z'`. If this edge were red, there would be a
red crossing `xz | yz'`. -/
def NearY (x y z z' : V) (D : Colouring E) : Prop :=
  G.conn D.1 x z ∧ ¬G.conn D.1 x y ∧ ¬G.conn D.1 x z' ∧ ¬G.conn D.1 y z' ∧
    G.Adjacent D (G.cluster D.1 {y}) (G.cluster D.1 {z'})

variable (G) in
/-- **Two missing edges**: the red clusters of `x, y, z, z'` are distinct, an edge with some colour
joins those of `x` and `z`, and an edge with some colour joins those of `y` and `z'`. If these two
edges were red, there would be a red crossing `xz | yz'`. -/
def NearW (x y z z' : V) (D : Colouring E) : Prop :=
  [x, y, z, z'].Pairwise (fun u w => ¬G.conn D.1 u w) ∧
    G.Adjacent D (G.cluster D.1 {x}) (G.cluster D.1 {z}) ∧
    G.Adjacent D (G.cluster D.1 {y}) (G.cluster D.1 {z'})

/-- Unfolding of `Network.NearY`. -/
theorem nearY_iff {x y z z' : V} {D : Colouring E} :
    G.NearY x y z z' D ↔ G.conn D.1 x z ∧ ¬G.conn D.1 x y ∧ ¬G.conn D.1 x z' ∧
      ¬G.conn D.1 y z' ∧ G.Adjacent D (G.cluster D.1 {y}) (G.cluster D.1 {z'}) :=
  Iff.rfl

/-- Unfolding of `Network.NearW`, with the six pairs written out. -/
theorem nearW_iff {x y z z' : V} {D : Colouring E} :
    G.NearW x y z z' D ↔ (¬G.conn D.1 x y ∧ ¬G.conn D.1 x z ∧ ¬G.conn D.1 x z' ∧
      ¬G.conn D.1 y z ∧ ¬G.conn D.1 y z' ∧ ¬G.conn D.1 z z') ∧
      G.Adjacent D (G.cluster D.1 {x}) (G.cluster D.1 {z}) ∧
      G.Adjacent D (G.cluster D.1 {y}) (G.cluster D.1 {z'}) := by
  unfold NearW
  simp only [List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, IsEmpty.forall_iff, and_true]
  tauto

variable [DecidableEq V]

/-! ### Roles in the case `s = 1` -/

/-- The classes of the hyperedges under three steps with the explored sets `K₁`, `K₂`, `K₃`. -/
theorem edgeClass_of_explore_eq_triple {s : List (V × Bool)} {D : Colouring E}
    {K₁ K₂ K₃ : Finset V} (h : G.explore s ∅ D = [K₁, K₂, K₃]) (e : E) :
    G.edgeClass s D e = if ¬Disjoint (G.members e) K₁ then 1 else
      if ¬Disjoint (G.members e) K₂ then 2 else
        if ¬Disjoint (G.members e) K₃ then 3 else 0 := by
  rw [edgeClass, h]
  by_cases h1 : ¬Disjoint (G.members e) K₁
  · simp [List.findIdx?_cons, h1]
  · by_cases h2 : ¬Disjoint (G.members e) K₂
    · simp [List.findIdx?_cons, h1, h2]
    · by_cases h3 : ¬Disjoint (G.members e) K₃
      · simp [List.findIdx?_cons, h1, h2, h3]
      · simp [List.findIdx?_cons, h1, h2, h3]

variable (G) in
/-- **The split for the roles `x, y`**: `x` and `y` are not joined in blue; `c` and `d` lie outside
the blue cluster `L_y` of `y` and are joined in red, but not after the deletion of `L_y`; and the
blue cluster of `x` meets the red clusters of `c` and `d` after the deletion of `L_y`. -/
def IsSplit (x y c d : V) (D : Colouring E) : Prop :=
  ¬G.conn D.2 x y ∧ c ∉ G.cluster D.2 {y} ∧ d ∉ G.cluster D.2 {y} ∧ G.conn D.1 c d ∧
    ¬G.conn (G.avoid (G.cluster D.2 {y}) D.1) c d ∧
    ¬Disjoint (G.cluster D.2 {x}) (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {c, d})

variable (G) in
/-- **The roles `(x, y; z, z')`**: let `L_y` be the blue cluster of `y`, and `U_z`, `V` the red
clusters of `z`, `z'` after the deletion of `L_y`. Then `z, z', x ∉ L_y`, `z` and `z'` are joined in
red but `U_z ≠ V`, `x ∉ V`, and the blue cluster `K` of `x` after the deletion of `L_y ∪ V` meets
`U_z`. -/
def Roles (x y z z' : V) (D : Colouring E) : Prop :=
  z ∉ G.cluster D.2 {y} ∧ z' ∉ G.cluster D.2 {y} ∧ G.conn D.1 z z' ∧
    ¬G.conn (G.avoid (G.cluster D.2 {y}) D.1) z z' ∧ x ∉ G.cluster D.2 {y} ∧
    x ∉ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} ∧
    ¬Disjoint
      (G.cluster (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
        D.2) {x})
      (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z})

/-- **Choice of `z`.** In a bond network a split for the roles `x, y` gives the roles
`(x, y; c, d)` or `(x, y; d, c)`: follow the blue cluster of `x` to its first vertex in the red
clusters of `c` and `d` after the deletion of `L_y`. -/
theorem roles_of_isSplit (hG : G.IsBond) {x y c d : V} {D : Colouring E}
    (h : G.IsSplit x y c d D) : G.Roles x y c d D ∨ G.Roles x y d c D := by
  unfold IsSplit at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold Roles
  set L := G.cluster D.2 {y}
  set ω := G.avoid L D.1
  set M := G.cluster ω {c, d} with hM
  have hx : x ∉ L := fun hx => h1 ((G.conn D.2).symm' (mem_cluster_singleton.1 hx))
  have hdisj : Disjoint (G.cluster ω {c}) (G.cluster ω {d}) := disjoint_cluster_singleton.2 h5
  have hMmem : ∀ v, v ∈ M ↔ v ∈ G.cluster ω {c} ∨ v ∈ G.cluster ω {d} :=
    fun v => by rw [hM, Finset.insert_eq, G.mem_cluster_union]
  have hUc : G.cluster ω {c} ⊆ M := fun v hv => (hMmem v).2 (Or.inl hv)
  have hUd : G.cluster ω {d} ⊆ M := fun v hv => (hMmem v).2 (Or.inr hv)
  by_cases hxc : x ∈ G.cluster ω {c}
  · exact Or.inl ⟨h2, h3, h4, h5, hx, fun hxd => Finset.disjoint_left.1 hdisj hxc hxd,
      Finset.not_disjoint_iff.2 ⟨x, G.subset_cluster _ _ (Finset.mem_singleton_self x), hxc⟩⟩
  by_cases hxd : x ∈ G.cluster ω {d}
  · exact Or.inr ⟨h3, h2, (G.conn D.1).symm' h4, fun h => h5 ((G.conn ω).symm' h), hx, hxc,
      Finset.not_disjoint_iff.2 ⟨x, G.subset_cluster _ _ (Finset.mem_singleton_self x), hxd⟩⟩
  -- a blue bridge `e` joins the blue cluster of `x` to `L ∪ M`
  have hxS : x ∉ L ∪ M := fun h =>
    (Finset.mem_union.1 h).elim hx fun h' => ((hMmem x).1 h').elim hxc hxd
  obtain ⟨e, he, hSe, hBe⟩ := exists_bridge_of_not_disjoint hxS fun hd =>
    h6 (hd.mono_right Finset.subset_union_right)
  have hBS : Disjoint (G.cluster (G.avoid (L ∪ M) D.2) {x}) (L ∪ M) :=
    G.disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hxS) D.2
  have hBL : G.cluster (G.avoid (L ∪ M) D.2) {x} ⊆ G.cluster D.2 {x} := by
    have h' := G.cluster_avoid_anti (Finset.empty_subset (L ∪ M)) D.2 {x}
    rwa [G.avoid_empty] at h'
  have hdisjLy : Disjoint (G.members e) L :=
    (disjoint_cluster_singleton.2 h1).mono_left
      (G.members_subset_cluster he fun hd => hBe (hd.mono_right hBL))
  have hMe : ¬Disjoint (G.members e) M := fun hd =>
    hSe (Finset.disjoint_union_right.2 ⟨hdisjLy, hd⟩)
  obtain ⟨w, hwe, hwM⟩ := Finset.not_disjoint_iff.1 hMe
  have hwL : w ∉ L := Finset.disjoint_left.1 hdisjLy hwe
  obtain ⟨u, hue, huB⟩ := Finset.not_disjoint_iff.1 hBe
  have huS : u ∉ L ∪ M := Finset.disjoint_left.1 hBS huB
  have huw : u ≠ w := fun h => huS (h ▸ Finset.mem_union_right _ hwM)
  -- the bridge `e` carries `w` into the blue cluster of `x` after the deletion of `L ∪ U`
  have hcarry : ∀ U ⊆ M, w ∉ U → w ∈ G.cluster (G.avoid (L ∪ U) D.2) {x} := fun U hU hwU =>
    hG.mem_cluster_avoid he hue hwe huw
      (fun h => huS (Finset.union_subset_union (Finset.Subset.refl _) hU h))
      (fun h => (Finset.mem_union.1 h).elim hwL hwU)
      (G.cluster_avoid_anti (Finset.union_subset_union (Finset.Subset.refl _) hU) D.2 {x} huB)
  rcases (hMmem w).1 hwM with hwc | hwd
  · exact Or.inl ⟨h2, h3, h4, h5, hx, hxd, Finset.not_disjoint_iff.2
      ⟨w, hcarry _ hUd fun hwd => Finset.disjoint_left.1 hdisj hwc hwd, hwc⟩⟩
  · exact Or.inr ⟨h3, h2, (G.conn D.1).symm' h4, fun h => h5 ((G.conn ω).symm' h), hx, hxc,
      Finset.not_disjoint_iff.2 ⟨w, hcarry _ hUc fun hwc => Finset.disjoint_left.1 hdisj hwc hwd,
        hwd⟩⟩

/-- A red bridge from `c` to `K ∪ L` gives a vertex of `K` (or of `L`) joined to `c` and `d` in
the red clusters after the deletion of `L` (resp. `K`), as needed for the split. -/
private theorem bridge_pair (hG : G.IsBond) {K L : Finset V} {D : Colouring E}
    (hKL : Disjoint K L) (d : V) {c : V} (hc : c ∉ K ∪ L)
    (hcK : ¬Disjoint (G.cluster D.1 {c}) (K ∪ L)) :
    (∃ w ∈ K, w ∈ G.cluster (G.avoid L D.1) {c, d}) ∨
      (∃ w ∈ L, w ∈ G.cluster (G.avoid K D.1) {c, d}) := by
  obtain ⟨e, he, hw0, hu0⟩ := exists_bridge_of_not_disjoint hc hcK
  obtain ⟨w, hw, hwKL⟩ := Finset.not_disjoint_iff.1 hw0
  obtain ⟨u, hu, huR⟩ := Finset.not_disjoint_iff.1 hu0
  have huKL : u ∉ K ∪ L :=
    Finset.disjoint_left.1 (G.disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hc) D.1) huR
  have huK : u ∉ K := fun h => huKL (Finset.mem_union_left L h)
  have huL : u ∉ L := fun h => huKL (Finset.mem_union_right K h)
  have hRL : G.cluster (G.avoid (K ∪ L) D.1) {c} ⊆ G.cluster (G.avoid L D.1) {c, d} :=
    (G.cluster_avoid_anti Finset.subset_union_right D.1 {c}).trans
      (G.cluster_mono_right _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self c {d})))
  have hRK : G.cluster (G.avoid (K ∪ L) D.1) {c} ⊆ G.cluster (G.avoid K D.1) {c, d} :=
    (G.cluster_avoid_anti Finset.subset_union_left D.1 {c}).trans
      (G.cluster_mono_right _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self c {d})))
  rcases Finset.mem_union.1 hwKL with hwK | hwL
  · exact Or.inl ⟨w, hwK, hG.mem_cluster_avoid he hu hw (fun h => huK (h ▸ hwK)) huL
      (Finset.disjoint_left.1 hKL hwK) (hRL huR)⟩
  · exact Or.inr ⟨w, hwL, hG.mem_cluster_avoid he hu hw (fun h => huL (h ▸ hwL)) huK
      (Finset.disjoint_left.1 hKL.symm hwL) (hRK huR)⟩

/-- In a bond network, if the signed source is `1` and blue has no crossing, the colouring splits
for the roles `a, b` or `b, a`. -/
theorem isSplit_of_signedSource_eq_one (hG : G.IsBond) {a b c d : V} {D : Colouring E}
    (hs : G.signedSource a b c d D = 1) (hX : ¬IsCrossing (G.conn D.2) a b c d) :
    G.IsSplit a b c d D ∨ G.IsSplit b a c d D := by
  obtain ⟨hab, h2, hK2, hL2⟩ := (G.signedSource_eq_one_iff a b c d D).1 hs
  have hred : G.conn D.1 c d := by
    obtain ⟨-, -, h⟩ := h2
    rwa [G.avoid_empty] at h
  have hba : ¬G.conn D.2 b a := fun h => hab ((G.conn D.2).symm' h)
  have hKL : Disjoint (G.cluster D.2 {a}) (G.cluster D.2 {b}) := disjoint_cluster_singleton.2 hab
  unfold IsSplit
  by_cases hA : c ∈ G.cluster D.2 {a} ∨ d ∈ G.cluster D.2 {a}
  · have hcL : c ∉ G.cluster D.2 {b} := fun hcL => by
      rcases hA with hcK | hdK
      · exact Finset.disjoint_left.1 hKL hcK hcL
      · exact hX (isCrossing_iff.2 ⟨hab, Or.inr ⟨mem_cluster_singleton.1 hdK,
          mem_cluster_singleton.1 hcL⟩⟩)
    have hdL : d ∉ G.cluster D.2 {b} := fun hdL => by
      rcases hA with hcK | hdK
      · exact hX (isCrossing_iff.2 ⟨hab, Or.inl ⟨mem_cluster_singleton.1 hcK,
          mem_cluster_singleton.1 hdL⟩⟩)
      · exact Finset.disjoint_left.1 hKL hdK hdL
    refine Or.inl ⟨hab, hcL, hdL, hred, fun h => hL2 ⟨hcL, hdL, h⟩, ?_⟩
    rcases hA with hcK | hdK
    · exact Finset.not_disjoint_iff.2 ⟨c, hcK, G.subset_cluster _ _ (Finset.mem_insert_self c {d})⟩
    · exact Finset.not_disjoint_iff.2
        ⟨d, hdK, G.subset_cluster _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
  obtain ⟨hcK, hdK⟩ := not_or.1 hA
  by_cases hB : c ∈ G.cluster D.2 {b} ∨ d ∈ G.cluster D.2 {b}
  · refine Or.inr ⟨hba, hcK, hdK, hred, fun h => hK2 ⟨hcK, hdK, h⟩, ?_⟩
    rcases hB with hcL | hdL
    · exact Finset.not_disjoint_iff.2 ⟨c, hcL, G.subset_cluster _ _ (Finset.mem_insert_self c {d})⟩
    · exact Finset.not_disjoint_iff.2
        ⟨d, hdL, G.subset_cluster _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
  obtain ⟨hcL, hdL⟩ := not_or.1 hB
  have hc' : c ∉ G.cluster D.2 {a} ∪ G.cluster D.2 {b} := fun h =>
    (Finset.mem_union.1 h).elim hcK hcL
  have hK0 : ¬Disjoint (G.cluster D.1 {c}) (G.cluster D.2 {a}) := fun hdis =>
    hK2 ⟨hcK, hdK, mem_cluster_singleton.1 (by
      rw [cluster_avoid_eq_of_disjoint hdis]; exact mem_cluster_singleton.2 hred)⟩
  have hK0' : ¬Disjoint (G.cluster D.1 {c}) (G.cluster D.2 {a} ∪ G.cluster D.2 {b}) :=
    fun hd => hK0 (hd.mono_right Finset.subset_union_left)
  rcases bridge_pair hG hKL d hc' hK0' with ⟨w, hwK, hw⟩ | ⟨w, hwL, hw⟩
  · exact Or.inl ⟨hab, hcL, hdL, hred, fun h => hL2 ⟨hcL, hdL, h⟩,
      Finset.not_disjoint_iff.2 ⟨w, hwK, hw⟩⟩
  · exact Or.inr ⟨hba, hcK, hdK, hred, fun h => hK2 ⟨hcK, hdK, h⟩,
      Finset.not_disjoint_iff.2 ⟨w, hwL, hw⟩⟩

/-- **A source splits for the roles `b, a`**: if red joins `c` and `d`, but not after the deletion
of `a`, and blue joins `c` and `d`, but not after the deletion of `b`, and not `a` with `b`. -/
theorem isSplit_of_source {a b c d : V} {D : Colouring E}
    (h₁ : G.conn D.1 c d) (h₁a : ¬G.conn (G.avoid {a} D.1) c d) (h₂ : G.conn D.2 c d)
    (h₂b : ¬G.conn (G.avoid {b} D.2) c d) (h₂ab : ¬G.conn D.2 a b) :
    G.IsSplit b a c d D := by
  have hcL : c ∈ G.cluster D.2 {b} := by
    by_contra hc
    have hdisj : Disjoint (G.cluster D.2 {c}) {b} := by
      rw [Finset.disjoint_singleton_right]
      intro hb
      exact hc (mem_cluster_singleton.2 ((G.conn D.2).symm' (mem_cluster_singleton.1 hb)))
    have hd : d ∈ G.cluster (G.avoid {b} D.2) {c} := by
      rw [cluster_avoid_eq_of_disjoint hdisj]
      exact mem_cluster_singleton.2 h₂
    exact h₂b (mem_cluster_singleton.1 hd)
  have hdL : d ∈ G.cluster D.2 {b} :=
    mem_cluster_singleton.2 ((G.conn D.2).trans' (mem_cluster_singleton.1 hcL) h₂)
  have hKL : Disjoint (G.cluster D.2 {a}) (G.cluster D.2 {b}) := disjoint_cluster_singleton.2 h₂ab
  have hcK : c ∉ G.cluster D.2 {a} := fun h => Finset.disjoint_left.1 hKL h hcL
  have hdK : d ∉ G.cluster D.2 {a} := fun h => Finset.disjoint_left.1 hKL h hdL
  have hKa : ({a} : Finset V) ⊆ G.cluster D.2 {a} := G.subset_cluster _ _
  have hncon : ¬G.conn (G.avoid (G.cluster D.2 {a}) D.1) c d :=
    fun h => h₁a (G.conn_mono (G.avoid_anti hKa D.1) h)
  unfold IsSplit
  exact ⟨fun h => h₂ab ((G.conn D.2).symm' h), hcK, hdK, h₁, hncon,
    Finset.not_disjoint_iff.2 ⟨c, hcL, G.subset_cluster _ _ (Finset.mem_insert_self c {d})⟩⟩

/-! ### The stage `Σ` -/

/-- The sets explored by `(y, blue), (z', red), (x, blue)` are the blue cluster `L_y` of `y`, the
red cluster `V` of `z'` after the deletion of `L_y`, and the blue cluster of `x` after the deletion
of `L_y ∪ V`. -/
theorem explore_roles {x y z' : V} {D : Colouring E} (hz' : z' ∉ G.cluster D.2 {y})
    (hx : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :
    G.explore [(y, false), (z', true), (x, false)] ∅ D =
      [G.cluster D.2 {y}, G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'},
        G.cluster (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
          D.2) {x}] := by
  have hy : y ∉ (∅ : Finset V) := Finset.notMem_empty y
  have hA : G.avoid ∅ (colour D false) = D.2 := by rw [avoid_empty, colour_false]
  rw [G.explore_cons_of_notMem false _ D hy, hA, Finset.empty_union,
    G.explore_cons_of_notMem true _ D hz', colour_true, G.explore_cons_of_notMem false _ D hx,
    colour_false, explore_nil]

/-- After `Σ` the red cluster of `y` is its former blue cluster `L_y`. -/
theorem cluster_stage_roles_y {x y z' : V} {D : Colouring E} (hz' : z' ∉ G.cluster D.2 {y})
    (hx : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :
    G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {y} =
      G.cluster D.2 {y} := by
  have hE := explore_roles hz' hx
  have h1 : (1 : ℕ) ∈ ({1, 3} : Finset ℕ) := Finset.mem_insert_self 1 {3}
  refine G.cluster_eq_of_forall_not_disjoint fun e he => ?_
  have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 1 := by
    rw [edgeClass_of_explore_eq_triple hE e, ite_eq_left he]
  rw [stage_fst_apply, hc, ite_eq_left h1]

/-- After `Σ` the red cluster of `z'` is `V`, its former red cluster after the deletion of
`L_y`. -/
theorem cluster_stage_roles_z' {x y z' : V} {D : Colouring E} (hz' : z' ∉ G.cluster D.2 {y})
    (hx : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :
    G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {z'} =
      G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} := by
  have hE := explore_roles hz' hx
  have h1 : (1 : ℕ) ∈ ({1, 3} : Finset ℕ) := Finset.mem_insert_self 1 {3}
  have h23 : (2 : ℕ) ∉ ({1, 3} : Finset ℕ) := by simp
  have hdisj : Disjoint (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
      (G.cluster D.2 {y}) :=
    disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hz') D.1
  refine G.cluster_eq_of_forall_not_disjoint fun e he => ?_
  by_cases hL : Disjoint (G.members e) (G.cluster D.2 {y})
  · have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 2 := by
      rw [edgeClass_of_explore_eq_triple hE e, ite_eq_right (fun h => h hL), ite_eq_left he]
    rw [stage_fst_apply, hc, ite_eq_right h23, avoid_apply, decide_eq_true hL, Bool.and_true]
  · have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 1 := by
      rw [edgeClass_of_explore_eq_triple hE e, ite_eq_left hL]
    have hD2 : D.2 e = false := by
      cases hb : D.2 e
      · rfl
      · obtain ⟨v, hv, hvV⟩ := Finset.not_disjoint_iff.1 he
        exact (Finset.disjoint_left.1 hdisj hvV (G.members_subset_cluster hb hL hv)).elim
    rw [stage_fst_apply, hc, ite_eq_left h1, hD2, avoid_apply, decide_eq_false hL, Bool.and_false]

/-- After `Σ` the red cluster of `x` is its former blue cluster after the deletion of
`L_y ∪ V`. -/
theorem cluster_stage_roles_x {x y z' : V} {D : Colouring E} (hz' : z' ∉ G.cluster D.2 {y})
    (hx : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :
    G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {x} =
      G.cluster (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
        D.2) {x} := by
  have hE := explore_roles hz' hx
  have h1 : (1 : ℕ) ∈ ({1, 3} : Finset ℕ) := Finset.mem_insert_self 1 {3}
  have h2 : (2 : ℕ) ∉ ({1, 3} : Finset ℕ) := by simp
  have h3 : (3 : ℕ) ∈ ({1, 3} : Finset ℕ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)
  have hKU : Disjoint (G.cluster (G.avoid (G.cluster D.2 {y} ∪
      G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) D.2) {x})
      (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :=
    disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hx) D.2
  refine G.cluster_eq_of_forall_not_disjoint fun e he => ?_
  have key : ¬G.members e ⊆
      G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} := fun hsub => by
    obtain ⟨k, hk, hkK⟩ := Finset.not_disjoint_iff.1 he
    exact Finset.disjoint_left.1 hKU hkK (hsub hk)
  by_cases hL : Disjoint (G.members e) (G.cluster D.2 {y})
  · by_cases hV : Disjoint (G.members e) (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
    · have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 3 := by
        rw [edgeClass_of_explore_eq_triple hE e, ite_eq_right (fun h => h hL),
          ite_eq_right (fun h => h hV), ite_eq_left he]
      rw [stage_fst_apply, hc, ite_eq_left h3, avoid_apply,
        decide_eq_true (Finset.disjoint_union_right.2 ⟨hL, hV⟩), Bool.and_true]
    · have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 2 := by
        rw [edgeClass_of_explore_eq_triple hE e, ite_eq_right (fun h => h hL), ite_eq_left hV]
      have hUe : ¬Disjoint (G.members e) (G.cluster D.2 {y} ∪
          G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :=
        fun h => hV (Finset.disjoint_union_right.1 h).2
      have hD1 : D.1 e = false := by
        cases hb : D.1 e
        · rfl
        · have hav : G.avoid (G.cluster D.2 {y}) D.1 e = true := G.avoid_eq_true.2 ⟨hb, hL⟩
          exact (key fun v hv => Finset.mem_union.2
            (Or.inr (G.members_subset_cluster hav hV hv))).elim
      rw [stage_fst_apply, hc, ite_eq_right h2, hD1, avoid_apply, decide_eq_false hUe,
        Bool.and_false]
  · have hc : G.edgeClass [(y, false), (z', true), (x, false)] D e = 1 := by
      rw [edgeClass_of_explore_eq_triple hE e, ite_eq_left hL]
    have hD2 : D.2 e = false := by
      cases hb : D.2 e
      · rfl
      · exact (key fun v hv => Finset.mem_union.2
          (Or.inl (G.members_subset_cluster hb hL hv))).elim
    rw [stage_fst_apply, hc, ite_eq_left h1, avoid_apply, hD2, Bool.false_and]

/-- After `Σ` the clusters `L_y` and `V` are adjacent: a red edge of `D` between them has class `1`
and turns blue. -/
theorem adjacent_stage_roles {x y z z' : V} {D : Colouring E} (h : G.Roles x y z z' D) :
    G.Adjacent (G.stage [(y, false), (z', true), (x, false)] {1, 3} D)
      (G.cluster D.2 {y}) (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) := by
  unfold Roles at h
  obtain ⟨hz, hz', hzz', hnzz', hx, hxV, -⟩ := h
  have hmeet : ¬Disjoint (G.cluster D.1 {z'}) (G.cluster D.2 {y}) := fun hd => by
    have hz1 : z ∈ G.cluster D.1 {z'} := mem_cluster_singleton.2 ((G.conn D.1).symm' hzz')
    rw [← cluster_avoid_eq_of_disjoint hd, mem_cluster_singleton] at hz1
    exact hnzz' ((G.conn _).symm' hz1)
  obtain ⟨e, he, hLe, hVe⟩ := exists_bridge_of_not_disjoint hz' hmeet
  have hcl := edgeClass_of_explore_eq_triple
    (explore_roles hz' (fun hm => (Finset.mem_union.1 hm).elim hx hxV)) e
  rw [ite_eq_left hLe] at hcl
  rw [adjacent_iff]
  exact ⟨e, Or.inr (by simp [hcl, he]), hLe, hVe⟩

/-- If `z` is not in the explored blue cluster `K` of `x`, then after `Σ` the red cluster of `z` is
adjacent to `K`: the red edge of `D` by which `U_z` enters `K` has class `3` and turns blue. -/
theorem adjacent_stage_roles_of_not_mem {x y z z' : V} {D : Colouring E} (h : G.Roles x y z z' D)
    (hz : z ∉ G.cluster
      (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) D.2) {x}) :
    G.Adjacent (G.stage [(y, false), (z', true), (x, false)] {1, 3} D)
      (G.cluster
        (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) D.2) {x})
      (G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {z}) := by
  unfold Roles at h
  obtain ⟨hz0, hz'0, hzz', hnzz', hx, hxV, hmeet⟩ := h
  have hexp := explore_roles hz'0 fun hm => (Finset.mem_union.1 hm).elim hx hxV
  have hUV : Disjoint (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z})
      (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :=
    disjoint_cluster_singleton.2 hnzz'
  obtain ⟨e, he, heK, hR⟩ := exists_bridge_of_not_disjoint hz (fun hd => hmeet hd.symm)
  obtain ⟨hD1, hLe⟩ := G.avoid_eq_true.1 he
  have hRU := G.cluster_mono (G.avoid_le
    (G.cluster (G.avoid (G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'})
      D.2) {x}) (G.avoid (G.cluster D.2 {y}) D.1)) {z}
  have hsubE := G.members_subset_cluster (U := {z}) he fun hd => hR (hd.mono_right hRU)
  have hdV : Disjoint (G.members e) (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :=
    Finset.disjoint_of_subset_left hsubE hUV
  have hcl : G.edgeClass [(y, false), (z', true), (x, false)] D e = 3 := by
    rw [edgeClass_of_explore_eq_triple hexp e, ite_eq_right (not_not.2 hLe),
      ite_eq_right (not_not.2 hdV), ite_eq_left heK]
  have hblue : (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).2 e = true := by
    simp [hcl, hD1]
  have hRS : G.cluster (G.avoid (G.cluster (G.avoid (G.cluster D.2 {y} ∪
      G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) D.2) {x}) (G.avoid (G.cluster D.2 {y}) D.1))
      {z} ⊆ G.cluster (G.stage [(y, false), (z', true), (x, false)] {1, 3} D).1 {z} := by
    refine G.cluster_subset_of_forall_not_disjoint fun f hf hfR => ?_
    obtain ⟨hωf, hfK⟩ := G.avoid_eq_true.1 hf
    obtain ⟨hD1f, hfL⟩ := G.avoid_eq_true.1 hωf
    have hfV : Disjoint (G.members f) (G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}) :=
      Finset.disjoint_of_subset_left (G.members_subset_cluster (U := {z}) hωf
        fun hd => hfR (hd.mono_right hRU)) hUV
    have hc : G.edgeClass [(y, false), (z', true), (x, false)] D f = 0 := by
      rw [edgeClass_of_explore_eq_triple hexp f, ite_eq_right (not_not.2 hfL),
        ite_eq_right (not_not.2 hfV), ite_eq_right (not_not.2 hfK)]
    rw [stage_fst_apply, hc]
    simpa using hD1f
  rw [adjacent_iff]
  exact ⟨e, Or.inr hblue, heK, fun hd => hR (hd.mono_right hRS)⟩

/-- **The stage `Σ`** maps a colouring with the roles `(x, y; z, z')` to one in which one edge, or
two edges, are missing for a red crossing `xz | yz'`. -/
theorem nearY_or_nearW_stage_of_roles {x y z z' : V} {D : Colouring E} (h : G.Roles x y z z' D) :
    G.NearY x y z z' (G.stage [(y, false), (z', true), (x, false)] {1, 3} D) ∨
      G.NearW x y z z' (G.stage [(y, false), (z', true), (x, false)] {1, 3} D) := by
  have hadj := adjacent_stage_roles h
  have hadjZ := fun hz => adjacent_stage_roles_of_not_mem h hz
  unfold Roles at h
  obtain ⟨hzL, hz'L, -, hnzz', hxL, hxV, -⟩ := h
  have hx' : x ∉ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} :=
    fun hm => (Finset.mem_union.1 hm).elim hxL hxV
  have hyL := cluster_stage_roles_y hz'L hx'
  have hV := cluster_stage_roles_z' hz'L hx'
  have hxK := cluster_stage_roles_x hz'L hx'
  have hdisj := G.disjoint_cluster_avoid (Finset.disjoint_singleton_left.2 hx') D.2
  have hKL := Finset.disjoint_of_subset_right Finset.subset_union_left hdisj
  have hKV := Finset.disjoint_of_subset_right Finset.subset_union_right hdisj
  have hyLm := G.subset_cluster D.2 {y} (Finset.mem_singleton_self y)
  have hV'm := G.subset_cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'}
    (Finset.mem_singleton_self z')
  have hzV : z ∉ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'} := fun hm =>
    hnzz' ((G.conn _).symm' (mem_cluster_singleton.1 hm))
  set S := G.stage [(y, false), (z', true), (x, false)] {1, 3} D
  -- the blue cluster of `x` avoids the explored set `C(y) ∪ V`, and `y` reaches only `C(y)`
  have hxLV : ∀ v ∈ G.cluster D.2 {y} ∪ G.cluster (G.avoid (G.cluster D.2 {y}) D.1) {z'},
      ¬G.conn S.1 x v := fun v hv h =>
    Finset.disjoint_left.1 hdisj (by rw [← hxK]; exact mem_cluster_singleton.2 h) hv
  have hyC : ∀ v, G.conn S.1 y v → v ∈ G.cluster D.2 {y} := fun v h => by
    rw [← hyL]; exact mem_cluster_singleton.2 h
  have hxLy : ¬G.conn S.1 x y := hxLV y (Finset.mem_union_left _ hyLm)
  have hxLz' : ¬G.conn S.1 x z' := hxLV z' (Finset.mem_union_right _ hV'm)
  have hyz' : ¬G.conn S.1 y z' := fun h => hz'L (hyC z' h)
  by_cases hz : G.conn S.1 x z
  · left
    rw [nearY_iff]
    exact ⟨hz, hxLy, hxLz', hyz', by rw [hyL, hV]; exact hadj⟩
  · right
    rw [nearW_iff]
    refine ⟨⟨hxLy, hz, hxLz', fun h => hzL (hyC z h), hyz', fun h => hzV
      (by rw [← hV]; exact mem_cluster_singleton.2 ((G.conn _).symm' h))⟩, ?_, ?_⟩
    · rw [hxK]
      exact hadjZ fun hzK => hz (mem_cluster_singleton.1 (by rw [hxK]; exact hzK))
    · rw [hyL, hV]
      exact hadj

open Classical in
/-- **The signed source is controlled by blue crossings and roles**: if `s = 1`, then blue has a
crossing or one of the four roles occurs. -/
theorem signedSource_le (hG : G.IsBond) (a b c d : V) (D : Colouring E) :
    (G.signedSource a b c d D : ℝ) ≤ (if IsCrossing (G.conn D.2) a b c d then 1 else 0) +
      ((if G.Roles a b c d D then 1 else 0) + (if G.Roles a b d c D then 1 else 0) +
        (if G.Roles b a c d D then 1 else 0) + (if G.Roles b a d c D then 1 else 0)) := by
  have hnn : ∀ P : Prop, (0 : ℝ) ≤ if P then 1 else 0 := fun P => by split_ifs <;> norm_num
  have h0 := hnn (IsCrossing (G.conn D.2) a b c d)
  have h1 := hnn (G.Roles a b c d D)
  have h2 := hnn (G.Roles a b d c D)
  have h3 := hnn (G.Roles b a c d D)
  have h4 := hnn (G.Roles b a d c D)
  rcases G.signedSource_mem a b c d D with h | h | h
  · rw [h]; push_cast; linarith
  · rw [h]; push_cast; linarith
  rw [h, Int.cast_one]
  by_cases hX : IsCrossing (G.conn D.2) a b c d
  · rw [ite_eq_left hX]; linarith
  have hR : G.Roles a b c d D ∨ G.Roles a b d c D ∨ G.Roles b a c d D ∨
      G.Roles b a d c D := by
    rcases isSplit_of_signedSource_eq_one hG h hX with hs | hs <;>
      rcases roles_of_isSplit hG hs with hr | hr <;> tauto
  rw [ite_eq_right hX, zero_add]
  rcases hR with hR | hR | hR | hR <;> rw [ite_eq_left hR] <;> linarith

end Percolation.Network
