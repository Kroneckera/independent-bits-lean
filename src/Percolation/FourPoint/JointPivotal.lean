/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import Percolation.FourPoint.CommonPivotal
public import Percolation.Network.Cluster

/-!
# Joint pivotality and crossings

Outline: `GUIDE.md` §9.3; catalog `docs/04-four-point-covariance-and-influences.md`, §4.2, item 3.
Source: the joint influence of the two connections, proof of Theorem 1, part 1, in the results on
two-ended joint influences.

Let `A` be the event that `a ∼ b` and `B` the event that `c ∼ d`.

* `Network.IsBond.isPivotal_and_isPivotal_iff`: in a bond network an edge `e` is pivotal for both
  `A` and `B` exactly when the configuration with `e` closed has a crossing and the configuration
  with `e` open has none. One direction holds in every network
  (`Network.isPivotal_and_isPivotal_of_isCrossing`); the other needs edges with two ends.
* `Network.IsBond.sum_mul_bernProb_isPivotal_and_isPivotal`: the joint influence
  `J = ∑ₑ pₑ (1 - pₑ) P(e pivotal for A and B)` is the mean, on the crossing event, of the sum of
  `pₑ` over the edges that meet the clusters of `a` and of `b`. It holds for every real vector `p`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} {G : Network V E}

/-- If opening `e` joins `a` to `b` but they are not joined with `e` closed, then `a` and `b` are
joined through members of `e`. -/
private theorem exists_members_of_conn_update_true [DecidableEq E] (ω : E → Bool) (e : E)
    {a b : V}
    (h : G.conn (Function.update ω e true) a b) (hn : ¬G.conn (Function.update ω e false) a b) :
    (∃ s ∈ G.members e, G.conn (Function.update ω e false) a s) ∧
      ∃ t ∈ G.members e, G.conn (Function.update ω e false) t b := by
  rw [G.conn_update_true, Setoid.sup_block_iff] at h
  exact h.resolve_left hn

/-- Opening an edge that destroys a crossing makes it pivotal for both connections; this holds in
every network. -/
theorem isPivotal_and_isPivotal_of_isCrossing [DecidableEq E] {a b c d : V} {e : E}
    {ω : E → Bool} (h₀ : IsCrossing (G.conn (Function.update ω e false)) a b c d)
    (h₁ : ¬IsCrossing (G.conn (Function.update ω e true)) a b c d) :
    IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω := by
  obtain ⟨hn₀, hcase₀⟩ := isCrossing_iff.1 h₀
  have hle : G.conn (Function.update ω e false) ≤ G.conn (Function.update ω e true) :=
    G.conn_mono update_false_le_update_true
  have hab' : G.conn (Function.update ω e true) a b := by
    by_contra hn
    exact h₁ (isCrossing_iff.2 ⟨hn, hcase₀.imp (fun h => ⟨hle h.1, hle h.2⟩)
      (fun h => ⟨hle h.1, hle h.2⟩)⟩)
  have hcd' : G.conn (Function.update ω e true) c d := by
    rcases hcase₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ (hle h1)) hab') (hle h2)
    · exact Setoid.trans' _ (Setoid.trans' _ (Setoid.symm' _ (hle h2)) (Setoid.symm' _ hab'))
        (hle h1)
  exact ⟨(isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn a b) e ω).2 ⟨hab', hn₀⟩,
    (isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn c d) e ω).2 ⟨hcd', h₀.not_rel_right⟩⟩

/-- In a bond network an edge that is pivotal for both connections closes a crossing: with the
edge closed there is a crossing, with the edge open there is none. -/
theorem IsBond.isCrossing_of_isPivotal_and_isPivotal [DecidableEq E] (hG : G.IsBond)
    {a b c d : V} {e : E} {ω : E → Bool} (hA : IsPivotal {ω | G.conn ω a b} e ω)
    (hB : IsPivotal {ω | G.conn ω c d} e ω) :
    IsCrossing (G.conn (Function.update ω e false)) a b c d ∧
      ¬IsCrossing (G.conn (Function.update ω e true)) a b c d := by
  classical
  obtain ⟨hA', hA₀⟩ := (isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn a b) e ω).1 hA
  obtain ⟨hB', hB₀⟩ := (isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn c d) e ω).1 hB
  obtain ⟨⟨s, hsM, has⟩, ⟨t, htM, htb⟩⟩ := exists_members_of_conn_update_true ω e hA' hA₀
  obtain ⟨⟨s', hs'M, hcs'⟩, ⟨t', ht'M, ht'd⟩⟩ :=
    exists_members_of_conn_update_true ω e hB' hB₀
  have hst : s ≠ t := by
    rintro rfl
    exact hA₀ (Setoid.trans' _ has htb)
  rw [hG.members_eq_pair hsM htM hst, Finset.mem_insert, Finset.mem_singleton] at hs'M ht'M
  refine ⟨isCrossing_iff.2 ⟨hA₀, ?_⟩, fun h => (isCrossing_iff.1 h).1 hA'⟩
  rcases hs'M with rfl | rfl <;> rcases ht'M with rfl | rfl
  · exact absurd (Setoid.trans' _ hcs' ht'd) hB₀
  · exact Or.inl ⟨Setoid.trans' _ has (Setoid.symm' _ hcs'),
      Setoid.trans' _ (Setoid.symm' _ htb) ht'd⟩
  · exact Or.inr ⟨Setoid.trans' _ has ht'd,
      Setoid.trans' _ (Setoid.symm' _ htb) (Setoid.symm' _ hcs')⟩
  · exact absurd (Setoid.trans' _ hcs' ht'd) hB₀

/-- **Joint pivotality**: in a bond network an edge is pivotal for both `a ∼ b` and `c ∼ d`
exactly when the configuration with the edge closed has a crossing and the configuration with the
edge open has none. -/
theorem IsBond.isPivotal_and_isPivotal_iff [DecidableEq E] (hG : G.IsBond) (a b c d : V) (e : E)
    (ω : E → Bool) :
    IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω ↔
      IsCrossing (G.conn (Function.update ω e false)) a b c d ∧
        ¬IsCrossing (G.conn (Function.update ω e true)) a b c d :=
  ⟨fun h => hG.isCrossing_of_isPivotal_and_isPivotal h.1 h.2,
    fun h => isPivotal_and_isPivotal_of_isCrossing h.1 h.2⟩

/-- In a bond network, a crossing together with an edge that meets the clusters of `a` and of `b`
is the same as the edge being closed and pivotal for both connections. -/
theorem IsBond.isCrossing_and_meets_iff [Fintype V] [DecidableEq E]
    (hG : G.IsBond) {a b c d : V} {e : E} {ω : E → Bool} :
    IsCrossing (G.conn ω) a b c d ∧ ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
        ¬Disjoint (G.members e) (G.cluster ω {b}) ↔
      ω e = false ∧ IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω := by
  constructor
  · rintro ⟨hcross, h1, h2⟩
    obtain ⟨x, hxM, hx⟩ := Finset.not_disjoint_iff.1 h1
    obtain ⟨y, hyM, hy⟩ := Finset.not_disjoint_iff.1 h2
    obtain ⟨u, hu, hux⟩ := mem_cluster.1 hx
    obtain ⟨v, hv, hvy⟩ := mem_cluster.1 hy
    rw [Finset.mem_singleton.1 hu] at hux
    rw [Finset.mem_singleton.1 hv] at hvy
    have hω : ω e = false := by
      by_contra hne
      have hωe : ω e = true := by simpa using hne
      exact hcross.1 (Setoid.trans' _ (Setoid.trans' _ hux
        (Relation.EqvGen.rel _ _ ⟨e, hωe, hxM, hyM⟩)) (Setoid.symm' _ hvy))
    have hua : Function.update ω e false = ω := Function.update_eq_self_iff.2 hω.symm
    have h₀ : IsCrossing (G.conn (Function.update ω e false)) a b c d := by rwa [hua]
    have hax : G.conn (Function.update ω e false) a x := by rwa [hua]
    have hvy' : G.conn (Function.update ω e false) b y := by rwa [hua]
    have hxy' : G.conn (Function.update ω e true) x y :=
      Relation.EqvGen.rel _ _ ⟨e, Function.update_self .., hxM, hyM⟩
    have hab' : G.conn (Function.update ω e true) a b :=
      Setoid.trans' _ (Setoid.trans' _ (G.conn_mono update_false_le_update_true hax) hxy')
        (Setoid.symm' _ (G.conn_mono update_false_le_update_true hvy'))
    exact ⟨hω, isPivotal_and_isPivotal_of_isCrossing h₀
      fun h => (isCrossing_iff.1 h).1 hab'⟩
  · rintro ⟨hω, hA, hB⟩
    have hua : Function.update ω e false = ω := Function.update_eq_self_iff.2 hω.symm
    have hcross := (hG.isCrossing_of_isPivotal_and_isPivotal hA hB).1
    rw [hua] at hcross
    obtain ⟨hA', hA₀⟩ := (isPivotal_iff_of_isUpperSet (G.isUpperSet_setOf_conn a b) e ω).1 hA
    obtain ⟨⟨s, hsM, has⟩, ⟨t, htM, htb⟩⟩ := exists_members_of_conn_update_true ω e hA' hA₀
    rw [hua] at has htb
    exact ⟨hcross, Finset.not_disjoint_iff.2 ⟨s, hsM, mem_cluster.2 ⟨a, Finset.mem_singleton_self a,
      has⟩⟩, Finset.not_disjoint_iff.2 ⟨t, htM, mem_cluster.2 ⟨b, Finset.mem_singleton_self b,
      Setoid.symm' _ htb⟩⟩⟩

/-- **The joint influence**: in a bond network, for every real vector `p`,
`∑ₑ pₑ (1 - pₑ) P(e pivotal for a ∼ b and for c ∼ d)` is the mean, on the crossing event, of the
sum of `pₑ` over the edges that meet the clusters of `a` and of `b`. -/
theorem IsBond.sum_mul_bernProb_isPivotal_and_isPivotal [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (hG : G.IsBond) (a b c d : V) (p : E → ℝ) :
    ∑ e, p e * (1 - p e) *
        bernProb p {ω | IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω} =
      bernExp p ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
        ∑ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {b}), p e) := by
  have hterm : ∀ e : E, p e * (1 - p e) *
      bernProb p {ω | IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω} =
      p e * bernProb p {ω | IsCrossing (G.conn ω) a b c d ∧
        ¬Disjoint (G.members e) (G.cluster ω {a}) ∧ ¬Disjoint (G.members e) (G.cluster ω {b})} := by
    intro e
    have hT : {ω | IsCrossing (G.conn ω) a b c d ∧
        ¬Disjoint (G.members e) (G.cluster ω {a}) ∧ ¬Disjoint (G.members e) (G.cluster ω {b})} =
        {x : E → Bool | x e = false} ∩
          {ω | IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω} := by
      ext ω
      exact hG.isCrossing_and_meets_iff
    have hD : ∀ (x : E → Bool) (β : Bool),
        Function.update x e β ∈
            {ω | IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω} ↔
          x ∈ {ω | IsPivotal {ω | G.conn ω a b} e ω ∧ IsPivotal {ω | G.conn ω c d} e ω} := by
      intro x β
      simp only [Set.mem_ofPred_eq, isPivotal_update_self]
    rw [hT, bernProb_eq_false_inter p hD]
    ring
  have hpt : ({ω | IsCrossing (G.conn ω) a b c d}.indicator fun ω =>
      ∑ e with ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
        ¬Disjoint (G.members e) (G.cluster ω {b}), p e) =
      fun ω => ∑ e, p e * ({ω | IsCrossing (G.conn ω) a b c d ∧
        ¬Disjoint (G.members e) (G.cluster ω {a}) ∧
        ¬Disjoint (G.members e) (G.cluster ω {b})}.indicator 1 ω) := by
    funext ω
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_filter]
    by_cases hS : IsCrossing (G.conn ω) a b c d <;> simp [hS]
  rw [Finset.sum_congr rfl fun e _ => hterm e, hpt, bernExp_finset_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [bernExp_const_mul]
  rfl

end Percolation.Network
