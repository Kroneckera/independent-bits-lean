/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Cluster
public import Percolation.Network.Deletion
public import Percolation.Network.Inside

/-!
# The cluster of a point inside a finite set, and where a connection leaves it

Outline: `GUIDE.md` §12.4.

Let `S` be a finite set of vertices of a network, which may be infinite.

* `Network.clusterIn G S ω o` is the cluster of `o` inside `S`, that is, at `Network.inside G S ω`.
  Whether it equals `A` is decided by the hyperedges inside `S` that meet `A`
  (`Network.dependsOn_clusterIn_eq`).
* `Network.IsBond.exists_exit`: in a bond network a connection from `o ∈ S` to a point outside `S`
  uses an open bond that leads from the cluster `A` of `o` inside `S` to a point outside `S`, and
  goes on without the bonds that meet `A`.
-/

@[expose] public section

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

/-! ### Connections inside a set -/

open Classical in
/-- The cluster of `o` inside `S`. -/
noncomputable def clusterIn (S : Finset V) (ω : E → Bool) (o : V) : Finset V :=
  {x ∈ S | G.conn (G.inside S ω) o x}

variable {G} in
/-- A vertex lies in the cluster of `o` inside `S` when it is joined to `o` inside `S`. -/
@[simp]
theorem mem_clusterIn {S : Finset V} {ω : E → Bool} {o x : V} :
    x ∈ G.clusterIn S ω o ↔ x ∈ S ∧ G.conn (G.inside S ω) o x := by
  simp [clusterIn]

/-- The cluster inside `S` is a part of `S`. -/
theorem clusterIn_subset (S : Finset V) (ω : E → Bool) (o : V) : G.clusterIn S ω o ⊆ S :=
  fun _ hx => (mem_clusterIn.1 hx).1

/-- **The read set of a cluster inside `S`.** Whether the cluster of `o` inside `S` is `A` is
decided by the hyperedges inside `S` that meet `A`. -/
theorem dependsOn_clusterIn_eq {S : Finset V} {o : V} (ho : o ∈ S) (A : Finset V) :
    DependsOn (fun ω : E → Bool => G.clusterIn S ω o = A)
      {e | (G.members e : Set V) ⊆ S ∧ ¬Disjoint (G.members e) A} := by
  have key : ∀ ω ω' : E → Bool,
      (∀ e ∈ {e | (G.members e : Set V) ⊆ S ∧ ¬Disjoint (G.members e) A}, ω e = ω' e) →
      G.clusterIn S ω o = A → G.clusterIn S ω' o = A := by
    rintro ω ω' h rfl
    have hsub : G.clusterIn S ω' o ⊆ G.clusterIn S ω o := fun x hx => by
      refine mem_of_conn (W := G.clusterIn S ω o) (fun e he a ha haW b hb => ?_)
        (mem_clusterIn.1 hx).2 (mem_clusterIn.2 ⟨ho, (G.conn _).refl' o⟩)
      obtain ⟨ho', hS⟩ := inside_eq_true.1 he
      have he' := (h e ⟨hS, Finset.not_disjoint_iff.2 ⟨a, ha, haW⟩⟩).trans ho'
      exact mem_clusterIn.2 ⟨hS hb, (G.conn _).trans' (mem_clusterIn.1 haW).2
        (conn_of_mem_members (inside_eq_true.2 ⟨he', hS⟩) ha hb)⟩
    refine subset_antisymm hsub fun x hx => ?_
    obtain ⟨hxS, hx⟩ := mem_clusterIn.1 hx
    refine mem_clusterIn.2 ⟨hxS, conn_of_forall_mem hx fun e he a ha hoa => ?_⟩
    obtain ⟨ho', hS⟩ := inside_eq_true.1 he
    refine inside_eq_true.2 ⟨?_, hS⟩
    have haA := mem_clusterIn.2 ⟨hS ha, hoa⟩
    exact (h e ⟨hS, Finset.not_disjoint_iff.2 ⟨a, ha, haA⟩⟩).symm.trans ho'
  exact fun ω ω' h => propext ⟨key ω ω' h, key ω' ω fun e he => (h e he).symm⟩

/-! ### The exit bond -/

variable {G} in
/-- **The exit bond.** In a bond network let `A` be the cluster of `o` inside `S`. A connection from
`o` to a point `y` outside `S` uses an open bond from a point of `A` to a point `z` outside `S`,
and `z` is joined to `y` without the bonds that meet `A`. -/
theorem IsBond.exists_exit [DecidableEq V] (hG : G.IsBond) {S : Finset V} {ω : E → Bool}
    {o y : V} (ho : o ∈ S) (hy : y ∉ S) (h : G.conn ω o y) :
    ∃ e, ω e = true ∧ ∃ x ∈ G.clusterIn S ω o, x ∈ G.members e ∧ ∃ z ∉ S, z ∈ G.members e ∧
      G.conn (G.avoid (G.clusterIn S ω o) ω) z y := by
  set C := G.clusterIn S ω o with hC
  have hCS : C ⊆ S := G.clusterIn_subset S ω o
  have hoC : o ∈ C := mem_clusterIn.2 ⟨ho, (G.conn _).refl' o⟩
  have hclosed : ∀ e, ω e = true → (G.members e : Set V) ⊆ S →
      ∀ x ∈ G.members e, x ∈ C → ∀ b ∈ G.members e, b ∈ C := fun e he heS x hx hxC b hb =>
    mem_clusterIn.2 ⟨heS hb, (G.conn _).trans' (mem_clusterIn.1 hxC).2
      (conn_of_mem_members (inside_eq_true.2 ⟨he, heS⟩) hx hb)⟩
  by_contra hex
  suffices key : G.conn (G.avoid C ω) o y from hy ((eq_of_conn_avoid hoC key).symm ▸ ho)
  clear hoC ho hC
  clear_value C
  rw [conn_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (G.conn _).refl' y
  | @head a b hab _ ih =>
    obtain ⟨e, he, ha, hb⟩ := hab
    by_cases hd : Disjoint (G.members e) C
    · exact (G.conn _).trans' (conn_of_mem_members (G.avoid_eq_true.2 ⟨he, hd⟩) ha hb) ih
    obtain ⟨x, hx, hxC⟩ := Finset.not_disjoint_iff.1 hd
    have hbC : b ∉ C := fun hbC => hy ((eq_of_conn_avoid hbC ih).symm ▸ hCS hbC)
    refine absurd ⟨e, he, x, hxC, hx, b, fun hbS => hbC ?_, hb, ih⟩ hex
    refine hclosed e he (fun w hw => ?_) x hx hxC b hb
    rcases hG.eq_or_eq_of_mem hx hb (fun h => hbC (h ▸ hxC)) (Finset.mem_coe.1 hw) with rfl | rfl
    exacts [hCS hxC, hbS]

end Percolation.Network
