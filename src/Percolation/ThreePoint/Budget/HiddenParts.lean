/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Budget.PivotalPrice
public import Percolation.Tools.Combinatorics.SimpleChain

/-!
# Networks with small hidden parts

Let `a`, `b`, `c` be vertices of a finite bond network. Delete them, and open all other edges. The
connected components of this graph are the hidden parts of the network. If every hidden part has at
most `m` vertices, then the covariance of the events `a ∼ b` and `a ∼ c` is at most `m + 2` times
the probability that `b ∼ c` and `a ≁ b` (`Network.bernCov_conn_le_of_card_hidden_le`).

For on this event a path from `b` to `c` without repetitions stays in one hidden part, so it has at
most `m + 1` edges, and every pivotal edge lies on it (`Network.card_pivotalEdges_le`). The bound
follows from the price in pivotal edges, `Network.bernCov_conn_le_pivotal`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E}

/-- **Every pivotal edge lies on every open path.** If an open path from `x` to `c` has `n` steps,
there are at most `n` open hyperedges whose closing separates `x` from `c`. -/
theorem card_pivotalEdges_le {ω : E → Bool} {c : V} (l : List V) {x : V}
    (hl : (x :: l).IsChain (G.Joins ω)) (hc : c ∈ (x :: l).getLast?) :
    #(G.pivotalEdges ω {x} c) ≤ l.length := by
  classical
  induction l generalizing x with
  | nil =>
    obtain rfl : x = c := by simpa using hc
    rw [pivotalEdges_eq_empty_of_mem (mem_singleton_self x)]
    simp
  | cons y l ih =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨⟨e, he, hx, hy⟩, hl⟩ := hl
    have hsub : G.pivotalEdges ω {x} c ⊆ insert e (G.pivotalEdges ω {y} c) := fun g hg => by
      rw [mem_insert, or_iff_not_imp_left]
      intro hge
      rw [mem_pivotalEdges, mem_cluster_singleton, mem_cluster_singleton] at hg ⊢
      have he' : Function.update ω g false e = true := by
        rw [Function.update_of_ne (Ne.symm hge), he]
      exact ⟨(G.conn ω).trans' (conn_of_mem_members he hy hx) hg.1, fun h =>
        hg.2 ((G.conn _).trans' (conn_of_mem_members he' hx hy) h)⟩
    calc #(G.pivotalEdges ω {x} c) ≤ #(insert e (G.pivotalEdges ω {y} c)) := card_le_card hsub
      _ ≤ #(G.pivotalEdges ω {y} c) + 1 := card_insert_le _ _
      _ ≤ (y :: l).length := by
        rw [List.length_cons]
        exact Nat.add_le_add_right (ih hl (by rwa [List.getLast?_cons_cons] at hc)) 1

variable [DecidableEq V]

/-- **Few pivotal edges.** Let every hidden part of a bond network with the terminals `a`, `b`, `c`
have at most `m` vertices. If `b ∼ c` and `a ≁ b`, there are at most `m + 1` pivotal edges. -/
theorem card_pivotalEdges_le_of_card_hidden_le (hG : G.IsBond) {a b c : V} {m : ℕ}
    (hm : ∀ x ∉ ({a, b, c} : Finset V),
      #(G.cluster (G.avoid {a, b, c} fun _ => true) {x}) ≤ m) {ω : E → Bool}
    (hbc : G.conn ω b c) (hab : ¬G.conn ω a b) : #(G.pivotalEdges ω {b} c) ≤ m + 1 := by
  obtain ⟨l, hn, hl, hc⟩ := exists_nodup_isChain_of_reflTransGen (G.conn_iff_reflTransGen.1 hbc)
  refine (card_pivotalEdges_le l hl hc).trans ?_
  rcases eq_or_ne l [] with rfl | hne
  · simp
  -- `s` is the path without its two ends
  obtain ⟨s, z, rfl⟩ : ∃ s z, l = s ++ [z] :=
    ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  obtain rfl : z = c := by
    rw [← List.cons_append, List.getLast?_append, List.getLast?_singleton, Option.some_or] at hc
    exact Option.some.inj hc
  rw [List.length_append, List.length_singleton]
  refine Nat.add_le_add_right ?_ 1
  rw [← List.cons_append] at hl
  obtain ⟨hbs, hn⟩ := List.nodup_cons.1 hn
  have hns := List.nodup_append.1 hn
  have hs : ∀ x ∈ s, x ∉ ({a, b, z} : Finset V) := fun x hx h => by
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · refine hab ((G.conn ω).symm' ((eqvGen_of_mem_of_isChain hl (x := b) (y := x) ?_ ?_).mono ?_))
      · simp
      · simp [hx]
      · exact fun _ _ h => h.1
    · exact hbs (List.mem_append_left _ hx)
    · exact hns.2.2 x hx x (List.mem_singleton_self x) rfl
  rcases s with - | ⟨x, s⟩
  · simp
  refine le_trans ?_ (hm x (hs x List.mem_cons_self))
  rw [← List.toFinset_card_of_nodup hns.1]
  refine card_le_card fun y hy => mem_cluster_singleton.2 ?_
  have hsub : (x :: s).IsChain (G.Joins ω) := (List.isChain_append.1 hl).1.tail
  refine Setoid.eqvGen_le (s := G.conn (G.avoid {a, b, z} fun _ => true)) ?_
    (eqvGen_of_mem_of_isChain hsub List.mem_cons_self (List.mem_toFinset.1 hy))
  rintro u v ⟨⟨e, he, hu, hv⟩, hus, hvs⟩
  rcases eq_or_ne u v with rfl | huv
  · exact (G.conn _).refl' u
  · exact conn_of_mem_members ((G.avoid_eq_true).2 ⟨rfl, hG.disjoint_members hu hv huv (hs u hus)
      (hs v hvs)⟩) hu hv

/-- **Small hidden parts.** Let every hidden part of a bond network with the terminals `a`, `b`, `c`
have at most `m` vertices. A hidden part is a connected component of the graph that is left when the
terminals are deleted. Then the covariance of the events `a ∼ b` and `a ∼ c` is at most `m + 2`
times the probability that `b ∼ c` and `a ≁ b`. -/
theorem bernCov_conn_le_of_card_hidden_le {p : E → ℝ} (hp : IsBias p) (hG : G.IsBond) (a b c : V)
    {m : ℕ} (hm : ∀ x ∉ ({a, b, c} : Finset V),
      #(G.cluster (G.avoid {a, b, c} fun _ => true) {x}) ≤ m) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ≤
      (m + 2) * bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b} := by
  refine (G.bernCov_conn_le_pivotal hp hG a b c).trans ?_
  rw [bernProb_def p {ω | G.conn ω b c ∧ ¬G.conn ω a b}, ← bernExp_const_mul]
  refine bernExp_mono hp fun ω => ?_
  by_cases hω : ω ∈ {ω | G.conn ω b c ∧ ¬G.conn ω a b}
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, mul_one]
    have h1 : ∑ g ∈ G.pivotalEdges ω {b} c, (1 - p g) ≤ #(G.pivotalEdges ω {b} c) := by
      refine (sum_le_card_nsmul _ _ 1 fun g _ => sub_le_self 1 (hp g).1).trans_eq ?_
      rw [nsmul_one]
    have h2 : (#(G.pivotalEdges ω {b} c) : ℝ) ≤ m + 1 := by
      exact_mod_cast card_pivotalEdges_le_of_card_hidden_le hG hm hω.1 hω.2
    linarith [bernProb_le_one hp {ω | G.conn ω a b}]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]

end Percolation.Network
