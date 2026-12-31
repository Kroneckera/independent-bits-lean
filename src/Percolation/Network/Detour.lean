/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Inside

/-!
# A strict form of Harris' inequality at a vertex

Outline: `GUIDE.md` §12.10.

By Harris' inequality `P(x ↔ z) P(z ↔ y) ≤ P(x ↔ y)`. The inequality is strict, with an explicit
surplus, if any two neighbours of `z` can be connected by a detour that avoids `z`: with positive
probability `x` and `y` are connected although `z` is isolated
(`Network.add_mul_connProb_mul_connProb_le`). The proof compares the connections through `z` with
the connections that avoid `z`, by independence and Harris' inequality.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Network

variable {V E : Type*} {G : Network V E} [Countable E] {p : E → unitInterval} {x y z : V}
  {S : Finset E}

/-- Let `S` be the set of the hyperedges at `z`. A connection of `x` to `y` through `z`, and a
connection that avoids `z` while all hyperedges at `z` are closed, are disjoint events. -/
theorem measureReal_conn_add_prod_mul_le (hS : ∀ e, e ∈ S ↔ z ∈ G.members e) (hy : z ≠ y) :
    (bernMeasure p).real {ω | G.conn ω x z ∧ G.conn ω z y} +
        (∏ e ∈ S, (1 - p e : ℝ)) * G.connProbIn p {z}ᶜ x y ≤ G.connProb p x y := by
  have hm := G.measurableSet_setOf_conn_inside {z}ᶜ x y
  have hD : MeasurableSet {ω : E → Bool | ∀ e ∈ S, ω e = false} := by
    simp only [Set.ofPred_forall]
    exact S.measurableSet_biInter fun e _ => measurableSet_setOf_apply_eq e false
  rw [connProbIn_def, ← bernMeasure_forall_mem_false,
    ← bernMeasure_inter_eq_mul_of_dependsOn p hD hm (S := S)
      (T := {e | (G.members e : Set V) ⊆ {z}ᶜ}), ← measureReal_union ?_ (hD.inter hm)]
  · exact measureReal_mono (Set.union_subset (fun ω h => (G.conn ω).trans' h.1 h.2)
      fun ω h => G.conn_of_conn_inside h.2)
  · refine Set.disjoint_left.2 fun ω h h' => ?_
    obtain ⟨e, he, hz, -⟩ := exists_mem_members_of_conn h.2 hy
    simp [h'.1 e ((hS e).2 hz)] at he
  · exact fun ω ω' h => propext (forall₂_congr fun e he => by rw [h e he])
  · exact G.dependsOn_conn_inside {z}ᶜ x y
  · exact Set.disjoint_left.2 fun e he h => h ((hS e).1 he) rfl

variable [DecidableEq V]

/-- Let `S` be the set of the hyperedges at `z`. Suppose that any two members `u`, `v ≠ z` of
hyperedges `e`, `f ∈ S` are connected by a detour that avoids `z` with at least `κ` times the
probability that `e` and `f` are open. Then the connections of `x` to `y` that avoid `z` are not
much less probable than those through `z`. -/
theorem mul_measureReal_conn_le_sq_mul (hS : ∀ e, e ∈ S ↔ z ∈ G.members e) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ e ∈ S, ∀ u ∈ (G.members e).erase z, ∀ f ∈ S, ∀ v ∈ (G.members f).erase z,
      κ * (bernMeasure p).real {ω | ω e = true ∧ ω f = true} ≤ G.connProbIn p {z}ᶜ u v)
    (hx : x ≠ z) (hy : z ≠ y) :
    κ * (bernMeasure p).real {ω | G.conn ω x z ∧ G.conn ω z y} ≤
      ((∑ e ∈ S, #((G.members e).erase z) : ℕ) : ℝ) ^ 2 *
        G.connProbIn p {z}ᶜ x y := by
  -- `C u v`: the vertices `u` and `v` are connected without `z`; `O e f`: `e` and `f` are open;
  -- `I`: the pairs of a hyperedge at `z` and another member of it
  let C : V → V → Set (E → Bool) := fun u v => {ω | G.conn (G.inside {z}ᶜ ω) u v}
  let O : E → E → Set (E → Bool) := fun e f => {ω | ω e = true ∧ ω f = true}
  let I : Finset (Σ _ : E, V) := S.sigma fun e => (G.members e).erase z
  have hCm := G.measurableSet_setOf_conn_inside {z}ᶜ
  have hCu := G.isUpperSet_setOf_conn_inside {z}ᶜ
  have hCd := G.dependsOn_conn_inside {z}ᶜ
  have hOm : ∀ e f, MeasurableSet (O e f) := fun e f =>
    (measurableSet_setOf_apply_eq e true).inter (measurableSet_setOf_apply_eq f true)
  have hOd : ∀ e f, DependsOn (· ∈ O e f) {e, f} := fun e f ω ω' h => by
    simp only [O, Set.mem_ofPred_eq, h e (.inl rfl), h f (.inr rfl)]
  -- if `z` is connected to `x` and to `y`, then so are two of its neighbours, without `z`
  have hsub : {ω | G.conn ω x z ∧ G.conn ω z y} ⊆
      ⋃ a ∈ I, ⋃ b ∈ I, O a.1 b.1 ∩ (C x a.2 ∩ C b.2 y) := by
    rintro ω ⟨hxz, hzy⟩
    obtain ⟨e, he, hze, u, hu, huz, hux⟩ :=
      exists_conn_inside_of_conn ((G.conn ω).symm' hxz) hx.symm
    obtain ⟨f, hf, hzf, v, hv, hvz, hvy⟩ := exists_conn_inside_of_conn hzy hy
    simp only [Set.mem_iUnion]
    exact ⟨⟨e, u⟩, mem_sigma.2 ⟨(hS e).2 hze, mem_erase.2 ⟨huz, hu⟩⟩, ⟨f, v⟩,
      mem_sigma.2 ⟨(hS f).2 hzf, mem_erase.2 ⟨hvz, hv⟩⟩, ⟨he, hf⟩, (G.conn _).symm' hux, hvy⟩
  have hterm : ∀ a ∈ I, ∀ b ∈ I, κ * (bernMeasure p).real (O a.1 b.1 ∩ (C x a.2 ∩ C b.2 y)) ≤
      (bernMeasure p).real (C x y) := by
    rintro ⟨e, u⟩ ha ⟨f, v⟩ hb
    obtain ⟨he, hu⟩ := mem_sigma.1 ha
    obtain ⟨hf, hv⟩ := mem_sigma.1 hb
    have hdis : Disjoint {e, f} {e | (G.members e : Set V) ⊆ {z}ᶜ} := by
      simpa [Set.disjoint_left] using ⟨(hS e).1 he, (hS f).1 hf⟩
    rw [bernMeasure_inter_eq_mul_of_dependsOn p (hOm e f) ((hCm x u).inter (hCm v y)) (hOd e f)
      (fun ω ω' h => congrArg₂ And (hCd x u h) (hCd v y h)) hdis, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h e he u hu f hf v hv) measureReal_nonneg).trans ?_
    refine (mul_le_bernMeasure_inter p (hCu u v) ((hCu x u).inter (hCu v y)) (hCm u v)
      ((hCm x u).inter (hCm v y))).trans (measureReal_mono ?_)
    exact fun ω ⟨huv, hxu, hvy⟩ => (G.conn _).trans' hxu ((G.conn _).trans' huv hvy)
  calc κ * (bernMeasure p).real {ω | G.conn ω x z ∧ G.conn ω z y}
      ≤ κ * ∑ a ∈ I, ∑ b ∈ I, (bernMeasure p).real (O a.1 b.1 ∩ (C x a.2 ∩ C b.2 y)) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans <|
          (measureReal_biUnion_finset_le _ _).trans <| sum_le_sum fun a _ =>
            measureReal_biUnion_finset_le _ _) hκ
    _ ≤ ∑ a ∈ I, ∑ b ∈ I, (bernMeasure p).real (C x y) := by
        simp only [mul_sum]
        exact sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a ha b hb
    _ = _ := by
        simp only [sum_const, nsmul_eq_mul, I, card_sigma, sq, mul_assoc, C, connProbIn]

/-- **A strict form of Harris' inequality.** Let `S` be the set of the hyperedges at the vertex `z`,
and let `N` be the number of the pairs of a hyperedge of `S` and a member `u ≠ z` of it. Suppose
that any two members `u`, `v ≠ z` of hyperedges `e`, `f ∈ S` are connected by a detour that avoids
`z` with at least `κ` times the probability that `e` and `f` are open. Then
`(N² + κ ∏ e ∈ S, (1 - pₑ)) P(x ↔ z) P(z ↔ y) ≤ N² P(x ↔ y)`: the surplus comes from the
configurations in which `z` is isolated and `x` is connected to `y`. -/
theorem add_mul_connProb_mul_connProb_le (hS : ∀ e, e ∈ S ↔ z ∈ G.members e) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ e ∈ S, ∀ u ∈ (G.members e).erase z, ∀ f ∈ S, ∀ v ∈ (G.members f).erase z,
      κ * (bernMeasure p).real {ω | ω e = true ∧ ω f = true} ≤ G.connProbIn p {z}ᶜ u v)
    (hx : x ≠ z) (hy : z ≠ y) :
    (((∑ e ∈ S, #((G.members e).erase z) : ℕ) : ℝ) ^ 2 + κ * ∏ e ∈ S, (1 - p e : ℝ)) *
        (G.connProb p x z * G.connProb p z y) ≤
      ((∑ e ∈ S, #((G.members e).erase z) : ℕ) : ℝ) ^ 2 * G.connProb p x y := by
  have hP : 0 ≤ ∏ e ∈ S, (1 - p e : ℝ) := prod_nonneg fun e _ => unitInterval.one_sub_nonneg _
  have h₁ := mul_measureReal_conn_le_sq_mul hS hκ h hx hy
  have h₂ := measureReal_conn_add_prod_mul_le (p := p) (x := x) hS hy
  have h₃ : G.connProb p x z * G.connProb p z y ≤
      (bernMeasure p).real {ω | G.conn ω x z ∧ G.conn ω z y} :=
    mul_le_bernMeasure_inter p (G.isUpperSet_setOf_conn x z) (G.isUpperSet_setOf_conn z y)
      (G.measurableSet_setOf_conn x z) (G.measurableSet_setOf_conn z y)
  generalize ((∑ e ∈ S, #((G.members e).erase z) : ℕ) : ℝ) = N at *
  generalize ∏ e ∈ S, (1 - p e : ℝ) = P at *
  generalize (bernMeasure p).real {ω | G.conn ω x z ∧ G.conn ω z y} = B at *
  generalize G.connProbIn p {z}ᶜ x y = A at *
  calc (N ^ 2 + κ * P) * (G.connProb p x z * G.connProb p z y)
      ≤ (N ^ 2 + κ * P) * B := by gcongr
    _ = N ^ 2 * B + P * (κ * B) := by ring
    _ ≤ N ^ 2 * B + P * (N ^ 2 * A) := by gcongr
    _ = N ^ 2 * (B + P * A) := by ring
    _ ≤ N ^ 2 * G.connProb p x y := by gcongr

end Percolation.Network
