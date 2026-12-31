/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Reimer
public import Percolation.DisjointOccurrence.Menger

/-!
# Covariance of two connections to a root and a common separating hyperedge

Outline: `GUIDE.md` §8.2.

Let `x`, `y` and `r` be vertices of a finite network of hyperedges. If `x` and `y` are joined to `r`
and no single hyperedge separates both of them from `r`, then Menger's theorem for connections to a
root (`Network.mem_boxAll_conn_iff`) joins `x` and `y` to `r` by disjoint sets of open hyperedges.
The van den Berg–Kesten–Reimer inequality then bounds the covariance of the two connections.

* `Network.mem_box_conn_of_forall`: the two connections occur disjointly unless one hyperedge
  separates both `x` and `y` from `r`.
* `Network.bernProb_conn_inter_le`: the covariance of `x ↔ r` and `y ↔ r` is at most the
  probability that both connections occur and that closing one hyperedge cuts both. The case
  `x = y` is included.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-- Closing the single coordinate `e` is the configuration `ω` with `e` closed. -/
private theorem and_decide_notMem_singleton {E : Type*} [DecidableEq E] (ω : E → Bool) (e : E) :
    (fun f => ω f && decide (f ∉ ({e} : Finset E))) = Function.update ω e false := by
  ext f
  rcases eq_or_ne f e with rfl | h
  · simp
  · simp [h]

namespace Network

variable {V E : Type*} {G : Network V E}

/-- If closing any single hyperedge leaves `x` or `y` joined to `r`, then the connections of `x`
and of `y` to `r` occur disjointly. -/
theorem mem_box_conn_of_forall [Finite E] [DecidableEq E] {x y r : V} {ω : E → Bool}
    (hx : G.conn ω x r) (hy : G.conn ω y r)
    (h : ∀ e, G.conn (Function.update ω e false) x r ∨ G.conn (Function.update ω e false) y r) :
    ω ∈ box {ω | G.conn ω x r} {ω | G.conn ω y r} := by
  have hxy : (![{ω | G.conn ω x r}, {ω | G.conn ω y r}] : Fin 2 → Set (E → Bool)) =
      fun j => {ω | G.conn ω (![x, y] j) r} := by
    ext j
    fin_cases j <;> rfl
  rw [box_eq_boxAll, hxy, G.mem_boxAll_conn_iff]
  intro Z
  rcases Nat.lt_or_ge #Z 2 with hZ | hZ
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hZ with hZ | hZ
    · obtain rfl : Z = ∅ := card_eq_zero.1 (Nat.lt_one_iff.1 hZ)
      have h0 : (fun e => ω e && decide (e ∉ (∅ : Finset E))) = ω := by
        ext e
        simp
      have : {j | ¬G.conn ω (![x, y] j) r} = ∅ := by
        ext j
        fin_cases j <;> simp [hx, hy]
      rw [h0, this, Set.ncard_empty]
      exact Nat.zero_le _
    · obtain ⟨e, rfl⟩ := card_eq_one.1 hZ
      rw [and_decide_notMem_singleton, card_singleton]
      rcases h e with h0 | h1
      · refine (Set.ncard_le_ncard (t := {1}) (fun j hj => ?_)).trans (Set.ncard_singleton _).le
        fin_cases j
        exacts [absurd h0 hj, rfl]
      · refine (Set.ncard_le_ncard (t := {0}) (fun j hj => ?_)).trans (Set.ncard_singleton _).le
        fin_cases j
        exacts [rfl, absurd h1 hj]
  · exact ((Set.ncard_le_card _).trans_eq (by simp)).trans hZ

/-- **Covariance and a common separating hyperedge**: for two vertices `x` and `y` and a root `r`,
the probability that both are joined to `r` is at most the product of the probabilities plus the
probability that both are joined to `r` and that closing one hyperedge separates both from `r`.
The case `x = y` is included. -/
theorem bernProb_conn_inter_le [Fintype E] [DecidableEq E] {p : E → ℝ} (hp : IsBias p)
    (x y r : V) :
    bernProb p {ω | G.conn ω x r ∧ G.conn ω y r} ≤
      bernProb p {ω | G.conn ω x r} * bernProb p {ω | G.conn ω y r} +
        bernProb p {ω | G.conn ω x r ∧ G.conn ω y r ∧
          ∃ e, ¬G.conn (Function.update ω e false) x r ∧
            ¬G.conn (Function.update ω e false) y r} := by
  refine (bernProb_mono hp (B := box {ω | G.conn ω x r} {ω | G.conn ω y r} ∪
    {ω | G.conn ω x r ∧ G.conn ω y r ∧ ∃ e, ¬G.conn (Function.update ω e false) x r ∧
      ¬G.conn (Function.update ω e false) y r}) fun ω hω => ?_).trans
    ((bernProb_union_le hp _ _).trans (add_le_add_left (bernProb_box_le_mul hp _ _) _))
  obtain ⟨hx, hy⟩ := hω
  by_cases hN : ∃ e, ¬G.conn (Function.update ω e false) x r ∧
      ¬G.conn (Function.update ω e false) y r
  · exact .inr ⟨hx, hy, hN⟩
  · push Not at hN
    exact .inl (mem_box_conn_of_forall hx hy fun e => or_iff_not_imp_left.2 (hN e))

end Network

end Percolation
