/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Exclusion

/-!
# The generalized surplus inequality and Kozma–Nitzan gluing

Outline: `GUIDE.md` §4.6.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, let `F` be
a monotone function of vertex sets, and let `A` be a finite set of relay points. If `c a` is at most
the conditional mean of `F(C_a)` given `a ≁ B` for every `a ∈ A`, then for every vertex `u` the
weight of `F(C_u)` on `u ≁ B` is at least its weight on `u ≁ A ∪ B` plus the mean of the least `c a`
over the relay points in `C_u`.

* `Network.surplus_le_of_nonneg` is this inequality for `F ≥ 0`, by induction on `A`: exclude the
  relay point of the least level (`Network.exists_exclusion`) and apply the inequality to the
  others.
* `Network.surplus_le` is the inequality for signed `F`, by a shift with the constant `F ∅`.
* `Network.gluing_avoid_le`: for `F ≥ 0`, the weight of `F(C_u)` on `u ≁ B` is at least
  `P(u ∼ A, u ≁ B)` times the least level on `A`.
* `Network.kozmaNitzan`: `P(x ∼ A) * min_{a ∈ A} P(a ∼ y) ≤ P(x ∼ y)`, which is Conjecture 1 of
  Kozma and Nitzan on every finite hyperedge network.

All statements are free of division by `P(a ≁ B)` or hold with the value `0` of `Network.level` on
null events, so they are valid for every `IsBias p`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Weights of the relay minimum -/

/-- **Relay splitting.** On `u ≁ B`, either `u` is joined to the relay point `z` and the relay
minimum is at most `c z`, or `u` avoids `z` as well and only the other relay points count. -/
theorem rootedWeight_relayMin_split_le {p : E → ℝ} (hp : IsBias p) {A : Finset V} (B : Finset V)
    (c : V → ℝ) {z : V} (hz : z ∈ A) (u : V) :
    G.rootedWeight p {u} B (relayMin A c) ≤
      c z * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) (relayMin (A.erase z) c) := by
  rw [meetProb_apply, ← rootedWeight_const_mul]
  simp only [rootedWeight_apply]
  rw [← bernExp_add]
  refine bernExp_mono hp fun ω => ?_
  simp only [Finset.disjoint_singleton_left, mem_cluster_union,
    G.mem_cluster_comm (x := u) (y := z)]
  by_cases hB : u ∈ G.cluster ω B
  · simp [hB]
  · by_cases hz' : z ∈ G.cluster ω {u}
    · have hmem : z ∈ A ∩ G.cluster ω {u} := mem_inter.2 ⟨hz, hz'⟩
      simpa [hB, hz'] using relayMin_le_of_mem c hmem
    · simpa [hB, hz'] using le_of_eq (relayMin_erase_of_notMem A c hz').symm

omit [Fintype V] [DecidableEq V] in
/-- Subtracting a constant from the values commutes with the least value on a nonempty set. -/
private theorem inf'_sub_const {s : Finset V} (hs : s.Nonempty) (c : V → ℝ) (t : ℝ) :
    s.inf' hs (fun a => c a - t) = s.inf' hs c - t :=
  (map_finset_inf' (OrderIso.subRight t) hs c).symm

/-- Subtracting a constant `s` from the relay values subtracts `s * P(u ∼ A, u ≁ B)` from the
weight of the relay minimum. -/
theorem rootedWeight_relayMin_sub_const (p : E → ℝ) (A B : Finset V) (c : V → ℝ) (s : ℝ) (u : V) :
    G.rootedWeight p {u} B (relayMin A fun a => c a - s) =
      G.rootedWeight p {u} B (relayMin A c) -
        s * (G.avoidProb p {u} B - G.avoidProb p {u} (A ∪ B)) := by
  simp only [rootedWeight_apply, avoidProb_apply]
  rw [← bernExp_sub, ← bernExp_const_mul, ← bernExp_sub]
  refine bernExp_congr p fun ω => ?_
  simp only [relayMin_apply, disjoint_singleton_left]
  by_cases hB : u ∈ G.cluster ω B
  · have hAB : u ∈ G.cluster ω (A ∪ B) := G.mem_cluster_union.2 (Or.inr hB)
    simp [hB, hAB]
  · by_cases hA : (A ∩ G.cluster ω {u}).Nonempty
    · have hAB : u ∈ G.cluster ω (A ∪ B) :=
        G.mem_cluster_union.2 (Or.inl (G.mem_cluster_iff_inter_nonempty.2 hA))
      simp [hB, hAB, hA, inf'_sub_const]
    · have hAB : u ∉ G.cluster ω (A ∪ B) := fun h =>
        (G.mem_cluster_union.1 h).elim (fun h' => hA (G.mem_cluster_iff_inter_nonempty.1 h')) hB
      simp [hB, hAB, hA]

/-! ### Bounds for weights and levels -/

/-- With nothing to avoid, the weight of `y ∈ C_a` is the probability that `a` is joined to `y`. -/
theorem rootedWeight_empty_ite_mem (p : E → ℝ) (a y : V) :
    G.rootedWeight p {a} ∅ (fun S => if y ∈ S then 1 else 0) = bernProb p {ω | G.conn ω a y} := by
  classical
  simp only [rootedWeight_apply, cluster_empty, Finset.disjoint_empty_right, ite_true, mem_cluster,
    Finset.mem_singleton, exists_eq_left, bernExp_ite_one]

/-- `P(u ∼ z, u ≁ B)` is at most `P(u ≁ B)`. -/
theorem meetProb_le_avoidProb {p : E → ℝ} (hp : IsBias p) (B : Finset V) (u z : V) :
    G.meetProb p B u z ≤ G.avoidProb p {u} B := by
  rw [G.avoidProb_eq_meetProb_add p B u z]
  exact le_add_of_nonneg_right (G.avoidProb_nonneg hp {u} ({z} ∪ B))

/-- To avoid `{z} ∪ B` is at most as likely as to avoid `B`. -/
theorem avoidProb_singleton_union_le {p : E → ℝ} (hp : IsBias p) (B : Finset V) (u z : V) :
    G.avoidProb p {u} ({z} ∪ B) ≤ G.avoidProb p {u} B :=
  G.rootedWeight_anti_right hp {u} subset_union_right fun _ => zero_le_one

/-- A lower bound `c` for the conditional mean, stated without division, may be multiplied by every
`r` between `0` and `P(a ≁ B)`. -/
theorem mul_le_level_mul {p : E → ℝ} {B : Finset V} {F : Finset V → ℝ} {a : V} {c r : ℝ}
    (hc : c * G.avoidProb p {a} B ≤ G.rootedWeight p {a} B F) (hr0 : 0 ≤ r)
    (hr : r ≤ G.avoidProb p {a} B) : c * r ≤ G.level p B F a * r := by
  rcases hr0.eq_or_lt with rfl | hr0'
  · rw [mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hr0'.trans_le hr)).2 hc) hr0

/-! ### The surplus inequality -/

/-- **Generalized surplus inequality for nonnegative weights.** If `c a * P(a ≁ B)` is at most the
weight of `F(C_a)` on `a ≁ B` for all `a ∈ A`, then for every `u` the weight of `F(C_u)` on
`u ≁ A ∪ B` plus the weight of the relay minimum on `u ≁ B` is at most the weight of `F(C_u)` on
`u ≁ B`. -/
theorem surplus_le_of_nonneg {p : E → ℝ} (hp : IsBias p) (A B : Finset V) {F : Finset V → ℝ}
    (hF : Monotone F) (hF0 : ∀ S, 0 ≤ F S) {c : V → ℝ}
    (hc : ∀ a ∈ A, c a * G.avoidProb p {a} B ≤ G.rootedWeight p {a} B F) (u : V) :
    G.rootedWeight p {u} (A ∪ B) F + G.rootedWeight p {u} B (relayMin A c) ≤
      G.rootedWeight p {u} B F := by
  induction A using Finset.strongInduction generalizing B F with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : relayMin ∅ c = fun _ => 0 := funext (relayMin_empty_left c)
    rw [empty_union, h0, rootedWeight_const, zero_mul, add_zero]
  -- exclude a relay point `z` of the least level
  obtain ⟨z, hzA, hz⟩ := exists_min_image A (G.level p B F) hA
  obtain ⟨F', hF', hFF', hex⟩ := G.exists_exclusion hp B z hF
  -- the relay values stay admissible after the exclusion of `z`
  have hc' : ∀ a ∈ A.erase z, c a * G.avoidProb p {a} ({z} ∪ B) ≤
      G.rootedWeight p {a} ({z} ∪ B) F' := fun a ha => by
    have haA := mem_of_mem_erase ha
    have hsum := hex a
    rw [← G.level_mul_avoidProb hp, G.avoidProb_eq_meetProb_add p B a z, mul_add] at hsum
    have hca := G.mul_le_level_mul (hc a haA) (G.avoidProb_nonneg hp {a} ({z} ∪ B))
      (G.avoidProb_singleton_union_le hp B a z)
    refine hca.trans (le_of_add_le_add_left (a := G.level p B F z * G.meetProb p B a z) ?_)
    rw [← hsum]
    exact add_le_add (mul_le_mul_of_nonneg_right (hz a haA) (G.meetProb_nonneg hp B a z)) le_rfl
  have hrec := ih _ (erase_ssubset hzA) ({z} ∪ B) hF' (fun S => (hF0 S).trans (hFF' S)) hc'
  rw [← union_assoc, union_comm _ {z}, ← insert_eq, insert_erase hzA] at hrec
  have hcz := G.mul_le_level_mul (hc z hzA) (G.meetProb_nonneg hp B z u)
    (G.meetProb_le_avoidProb hp B z u)
  rw [G.meetProb_comm] at hcz
  calc G.rootedWeight p {u} (A ∪ B) F + G.rootedWeight p {u} B (relayMin A c)
      ≤ G.rootedWeight p {u} (A ∪ B) F' + (c z * G.meetProb p B u z +
          G.rootedWeight p {u} ({z} ∪ B) (relayMin (A.erase z) c)) :=
        add_le_add (G.rootedWeight_mono hp {u} (A ∪ B) hFF')
          (G.rootedWeight_relayMin_split_le hp B c hzA u)
    _ ≤ G.level p B F z * G.meetProb p B u z + G.rootedWeight p {u} ({z} ∪ B) F' := by
        rw [add_left_comm]
        exact add_le_add hcz hrec
    _ = G.rootedWeight p {u} B F := (hex u).symm

/-- **Generalized surplus inequality**, for signed monotone `F`, stated without division. -/
theorem surplus_le {p : E → ℝ} (hp : IsBias p) (A B : Finset V) {F : Finset V → ℝ}
    (hF : Monotone F) {c : V → ℝ}
    (hc : ∀ a ∈ A, c a * G.avoidProb p {a} B ≤ G.rootedWeight p {a} B F) (u : V) :
    G.rootedWeight p {u} (A ∪ B) F + G.rootedWeight p {u} B (relayMin A c) ≤
      G.rootedWeight p {u} B F := by
  have hshift : ∀ U W : Finset V, G.rootedWeight p U W (fun S => F S - F ∅) =
      G.rootedWeight p U W F - F ∅ * G.avoidProb p U W := fun U W => by
    rw [rootedWeight_sub, rootedWeight_const]
  have h := G.surplus_le_of_nonneg hp A B (F := fun S => F S - F ∅) (c := fun a => c a - F ∅)
    (fun _ _ hS => sub_le_sub_right (hF hS) _) (fun S => sub_nonneg.2 (hF (empty_subset S)))
    (fun a ha => by rw [hshift, sub_mul]; exact sub_le_sub_right (hc a ha) _) u
  rw [hshift, hshift, rootedWeight_relayMin_sub_const] at h
  linarith

/-! ### Gluing -/

/-- **Multiplicative gluing with an excluded set.** For nonnegative monotone `F` and nonempty `A`,
the weight of `F(C_u)` on `u ≁ B` is at least `P(u ∼ A, u ≁ B)` times the least conditional mean of
`F(C_a)` given `a ≁ B` over `a ∈ A`. -/
theorem gluing_avoid_le {p : E → ℝ} (hp : IsBias p) (B : Finset V) {A : Finset V}
    (hA : A.Nonempty) {F : Finset V → ℝ} (hF : Monotone F) (hF0 : ∀ S, 0 ≤ F S) (u : V) :
    bernProb p {ω | ¬Disjoint A (G.cluster ω {u}) ∧ Disjoint {u} (G.cluster ω B)} *
      A.inf' hA (G.level p B F) ≤ G.rootedWeight p {u} B F := by
  set l := A.inf' hA (G.level p B F)
  have h := G.surplus_le_of_nonneg hp A B hF hF0 (c := fun _ => l) (fun a ha => by
    rw [← G.level_mul_avoidProb hp]
    exact mul_le_mul_of_nonneg_right (inf'_le _ ha) (G.avoidProb_nonneg hp {a} B)) u
  have hrelay : G.rootedWeight p {u} B (relayMin A fun _ => l) =
      bernProb p {ω | ¬Disjoint A (G.cluster ω {u}) ∧ Disjoint {u} (G.cluster ω B)} * l := by
    rw [funext (relayMin_const A l), rootedWeight_ite_disjoint, mul_comm]
  rw [← hrelay]
  exact (le_add_of_nonneg_left (G.rootedWeight_nonneg hp {u} (A ∪ B) hF0)).trans h

omit [DecidableEq V] [Fintype V] in
/-- **Kozma–Nitzan Conjecture 1**, on every finite hyperedge network and for every `IsBias p`: for a
nonempty set `A`, `P(x ∼ A) * min_{a ∈ A} P(a ∼ y) ≤ P(x ∼ y)`. -/
theorem kozmaNitzan [Finite V] {p : E → ℝ} (hp : IsBias p) {A : Finset V} (hA : A.Nonempty)
    (x y : V) :
    bernProb p {ω | ∃ a ∈ A, G.conn ω x a} *
      A.inf' hA (fun a => bernProb p {ω | G.conn ω a y}) ≤ bernProb p {ω | G.conn ω x y} := by
  classical
  have := Fintype.ofFinite V
  have h := G.gluing_avoid_le hp ∅ hA (monotone_ite_mem y)
    (fun S => by split_ifs; exacts [zero_le_one, le_rfl]) x
  have hlevel : G.level p ∅ (fun S => if y ∈ S then 1 else 0) =
      fun a => bernProb p {ω | G.conn ω a y} := funext fun a => by
    rw [level_apply, avoidProb_empty_right, div_one, rootedWeight_empty_ite_mem]
  have hevent : {ω : E → Bool | ¬Disjoint A (G.cluster ω {x}) ∧ Disjoint {x} (G.cluster ω ∅)} =
      {ω | ∃ a ∈ A, G.conn ω x a} := by
    ext ω
    simp [Finset.not_disjoint_iff]
  rwa [hlevel, hevent, rootedWeight_empty_ite_mem] at h

end Network

end Percolation
