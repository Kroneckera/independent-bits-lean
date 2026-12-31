/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.FourPoint.Saturation

/-!
# Separated clusters nearly touch

Let `c` and `d` be vertices of a finite network with independent hyperedges, and let `κ(S, T)` be
the product of `1 - pₑ` over the hyperedges `e` that meet both `S` and `T`: the probability that
these hyperedges are closed when they are tossed again.

* `Network.bernExp_one_sub_prod_cluster_eq`: given that the cluster of `c` is `S`, the mean of
  `1 - κ(S, C_d)` is the probability that `d` is joined to the set `S` in a new configuration. By
  `Network.bernProb_conn_le_mem_cluster` this is at least `P(c ∼ d)`.
* `Network.mul_le_bernProb_exists_pivotal`: with probability at least `P(c ∼ d) * P(c ≁ d)` the
  vertices `c` and `d` are not joined, but there is a closed hyperedge such that they are joined as
  soon as it is opened.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- **Tossing the hyperedges between two clusters again.** Let `d ∉ S`. Given that the cluster of
`c` is `S`, the hyperedges that meet both `S` and the cluster of `d` contain an open one, when they
are tossed again, with the probability that `d` is joined to `S` in a new configuration. The
statement is multiplied by `P(C_c = S)`. -/
theorem bernExp_one_sub_prod_cluster_eq (p : E → ℝ) (c : V) {d : V} {S : Finset V} (hd : d ∉ S) :
    (bernExp p fun ω => if G.cluster ω {c} = S then
        1 - ∏ e with ¬Disjoint (G.members e) (G.cluster ω {c}) ∧
          ¬Disjoint (G.members e) (G.cluster ω {d}), (1 - p e) else 0) =
      bernProb p {ω | G.cluster ω {c} = S} * bernProb p {ω | d ∈ G.cluster ω S} := by
  have h := G.bernExp_cluster_fresh p ∅ {c} (fun W => if W = S then (1 : ℝ) else 0)
    (fun W ω => 1 - ∏ e with ¬Disjoint (G.members e) W ∧
      ¬Disjoint (G.members e) (G.cluster ω {d}), (1 - p e))
  simp only [avoid_empty, ite_mul, one_mul, zero_mul] at h
  have hS : bernExp p (fun ω => 1 - ∏ e with ¬Disjoint (G.members e) S ∧
      ¬Disjoint (G.members e) (G.cluster (G.avoid S ω) {d}), (1 - p e)) =
        bernProb p {ω | d ∈ G.cluster ω S} := by
    rw [bernExp_sub, bernExp_const, G.bernExp_prod_eq_bernProb hd, sub_eq_iff_eq_add,
      ← sub_eq_iff_eq_add', ← bernProb_compl]
    rfl
  refine Eq.trans (bernExp_congr p fun ω => ?_) (h.trans ?_)
  · split_ifs with hW
    · rw [G.cluster_avoid_cluster {d} {c} ω (by rwa [hW, disjoint_singleton_left])]
    · rfl
  · rw [mul_comm, ← bernExp_ite_one p fun ω => G.cluster ω {c} = S, ← bernExp_const_mul]
    refine bernExp_congr p fun ω => ?_
    split_ifs with hW
    · rw [hW, hS, mul_one]
    · rw [mul_zero]

omit [DecidableEq V] in
/-- A vertex is joined to a set that contains `c` at least as often as to `c`. -/
theorem bernProb_conn_le_mem_cluster {p : E → ℝ} (hp : IsBias p) {c : V} (d : V) {S : Finset V}
    (hc : c ∈ S) : bernProb p {ω | G.conn ω c d} ≤ bernProb p {ω | d ∈ G.cluster ω S} :=
  bernProb_mono hp fun _ h => mem_cluster.2 ⟨c, hc, h⟩

omit [DecidableEq V] [Fintype V] in
/-- **Separated clusters nearly touch.** With probability at least `P(c ∼ d) * P(c ≁ d)` the
vertices `c` and `d` are not joined, but there is a closed hyperedge such that they are joined as
soon as it is opened. -/
theorem mul_le_bernProb_exists_pivotal [Finite V] {p : E → ℝ} (hp : IsBias p) (c d : V) :
    bernProb p {ω | G.conn ω c d} * bernProb p {ω | ¬G.conn ω c d} ≤
      bernProb p {ω | ¬G.conn ω c d ∧
        ∃ e, ω e = false ∧ G.conn (Function.update ω e true) c d} := by
  classical
  cases nonempty_fintype V
  refine (G.twoTerminalSaturation_le hp c d).trans ?_
  rw [bernProb_def]
  refine bernExp_mono hp fun ω => ?_
  by_cases hcd : G.conn ω c d
  · simp [hcd]
  rw [Set.indicator_of_mem (show ω ∈ {ω | ¬G.conn ω c d} from hcd)]
  by_cases hex : ∃ e, ¬Disjoint (G.members e) (G.cluster ω {c}) ∧
      ¬Disjoint (G.members e) (G.cluster ω {d})
  · -- a hyperedge that meets both clusters is closed, and opening it joins them
    obtain ⟨e, h1, h2⟩ := hex
    obtain ⟨x, hx, hxc⟩ := Finset.not_disjoint_iff.1 h1
    obtain ⟨y, hy, hyd⟩ := Finset.not_disjoint_iff.1 h2
    have hle := G.conn_mono (le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩ :
      ω ≤ Function.update ω e true)
    have hj : G.conn (Function.update ω e true) c d :=
      Setoid.trans' _ (hle (mem_cluster_singleton.1 hxc)) (Setoid.trans' _
        (conn_of_mem_members (Function.update_self ..) hx hy)
        (hle (Setoid.symm' _ (mem_cluster_singleton.1 hyd))))
    have hf : ω e = false := by
      by_contra hne
      rw [Bool.not_eq_false] at hne
      exact hcd (by rwa [Function.update_eq_self_iff.2 hne.symm] at hj)
    have hmem : ω ∈ {ω | ¬G.conn ω c d ∧ ∃ e, ω e = false ∧
        G.conn (Function.update ω e true) c d} := ⟨hcd, e, hf, hj⟩
    rw [Set.indicator_of_mem hmem, Pi.one_apply]
    exact sub_le_self _ (prod_nonneg fun e _ => sub_nonneg.2 (hp e).2)
  · rw [Finset.filter_false_of_mem fun e _ h => hex ⟨e, h⟩, prod_empty, sub_self]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end Percolation.Network
