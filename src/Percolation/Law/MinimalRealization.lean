/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.EssentialCoordinates
public import Percolation.Law.TransformClasses
public import Percolation.Network.EdgeInduction

/-!
# Networks with the fewest edges

Outline: `GUIDE.md` §7.8.

* **Deleting edges.** If opening an edge never changes the terminal partition, the law does not
  depend on its probability (`Network.termLaw_update_of_forall`), and a closed edge may be deleted
  (`Network.termLaw_update_zero_mem_boundedBondLaws`).
* **A minimal realization.** A law of a bond network has a realization with the fewest edges
  (`exists_minimal_realization`).
* **The two extreme partitions.** The events that all terminals are joined and that the terminals
  are pairwise separated are increasing and decreasing (`Network.monotone_indicator_top`,
  `Network.antitone_indicator_bot`). Under full support, if all terminals are joined with positive
  probability, some edge influences the first event and some edge the second
  (`Network.exists_influence_top_pos`, `Network.exists_influence_bot_ne_zero`).
-/

@[expose] public section

open BernoulliCube Finset Function
open scoped Percolation.Partitions

namespace Percolation

variable {V E T : Type*} [Fintype E] [DecidableEq E]

namespace Network

/-! ### Deleting edges -/

/-- If opening the edge `e` never changes the terminal partition, the law does not depend on the
probability of `e`. -/
theorem termLaw_update_of_forall (G : Network V E) (t : T → V) (p : E → ℝ) {e : E}
    (he : ∀ ω, G.termPartition t (update ω e true) = G.termPartition t (update ω e false))
    (s : ℝ) : G.termLaw t (update p e s) = G.termLaw t p := by
  funext π
  refine bernProb_update_bias_of_iff p e s false fun ω => ?_
  rcases Bool.eq_false_or_eq_true (ω e) with h | h
  · rw [← he ω, ← h, update_eq_self]
  · rw [← h, update_eq_self]

/-- **Deleting an edge.** The law of a bond network in which the edge `e` is closed is the law of a
bond network with one edge fewer. -/
theorem termLaw_update_zero_mem_boundedBondLaws {h : ℕ} (G : Network (T ⊕ Fin h) E)
    (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (e : E) :
    G.termLaw Sum.inl (update p e 0) ∈ boundedBondLaws T h (Fintype.card E - 1) := by
  have ha : G.termLaw Sum.inl (update p e 0) = (G.erase e).termLaw Sum.inl p := by
    funext π
    simp only [termLaw_apply, bernProb_def]
    rw [bernExp_update_bias_eq, zero_mul, add_zero]
    refine bernExp_congr p fun ω => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, termPartition_erase]
  have hp' : IsBias (p ∘ (Subtype.val : {f // f ≠ e} → E)) := fun i => hp i.val
  have hm := termLaw_mem_boundedBondLaws _ (isBond_comp (hG.erase e) Subtype.val) hp'
  have hc : Fintype.card {f : E // f ≠ e} = Fintype.card E - 1 := by
    have := Fintype.card_subtype_compl (fun f : E => f = e)
    rw [Fintype.card_subtype_eq e] at this
    exact this
  rw [Fintype.card_fin, hc] at hm
  rwa [ha, ← (G.erase e).termLaw_comp_of_card_le_one (κ := (Subtype.val : {f // f ≠ e} → E))
    Subtype.val_injective (fun f hf => ?_)]
  obtain rfl : f = e := by simpa using hf
  simp

/-! ### The two extreme partitions -/

omit [Fintype E] [DecidableEq E] in
/-- With the edges closed, the terminals are pairwise disjoint. -/
theorem termPartition_false (G : Network V E) {t : T → V} (ht : Injective t) :
    G.termPartition t (fun _ => false) = ⊥ := by
  have hc : G.conn (fun _ => false) = ⊥ := by
    rw [conn_eq_iSup]
    simp
  ext x y
  rw [termPartition_apply, hc]
  simp [ht.eq_iff]

/-- If all terminals are joined with positive probability, the open network joins them. -/
theorem termPartition_true_eq_top (G : Network V E) {t : T → V} {p : E → ℝ}
    (h : 0 < G.termLaw t p ⊤) : G.termPartition t (fun _ => true) = ⊤ := by
  by_contra hne
  have hall : ∀ ω, G.termPartition t ω ≠ ⊤ := by
    intro ω hω
    have hle := G.monotone_termPartition t (fun _ => Bool.le_true _ : ω ≤ fun _ => true)
    exact hne (top_le_iff.1 (by rw [← hω]; exact hle))
  have hempty : {ω | G.termPartition t ω = ⊤} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ω hω => hall ω hω
  have h0 : G.termLaw t p ⊤ = 0 := by
    rw [termLaw_apply, hempty, bernProb_empty]
  rw [h0] at h
  exact lt_irrefl 0 h

/-- An edge with a positive influence on the event that all terminals are joined is pivotal for
it in some configuration. -/
theorem exists_update_of_influence_pos (G : Network V E) {t : T → V} {p : E → ℝ} {e : E}
    (h : 0 < influence p ({ω | G.termPartition t ω = ⊤}.indicator 1) e) :
    ∃ ω, G.termPartition t (update ω e true) = ⊤ ∧
      G.termPartition t (update ω e false) ≠ ⊤ := by
  have hA : IsUpperSet {ω | G.termPartition t ω = ⊤} := fun a b hab (ha : _ = ⊤) =>
    top_le_iff.1 (by rw [← ha]; exact G.monotone_termPartition t hab)
  obtain ⟨ω, hω⟩ := exists_isPivotal_of_influence_ne_zero h.ne'
  exact ⟨ω, (isPivotal_iff_of_isUpperSet hA e ω).1 hω⟩

omit [Fintype E] [DecidableEq E] in
/-- The indicator of the event that all terminals are joined is increasing. -/
theorem monotone_indicator_top (G : Network V E) (t : T → V) :
    Monotone ({ω | G.termPartition t ω = ⊤}.indicator (1 : (E → Bool) → ℝ)) := by
  refine IsUpperSet.monotone_indicator_one fun a b hab ha => ?_
  change G.termPartition t a = ⊤ at ha
  change G.termPartition t b = ⊤
  exact top_le_iff.1 (by rw [← ha]; exact G.monotone_termPartition t hab)

omit [Fintype E] [DecidableEq E] in
/-- The indicator of the event that the terminals are pairwise disjoint is decreasing. -/
theorem antitone_indicator_bot (G : Network V E) (t : T → V) :
    Antitone ({ω | G.termPartition t ω = ⊥}.indicator (1 : (E → Bool) → ℝ)) := by
  refine IsLowerSet.antitone_indicator_one fun x y hyx hx => ?_
  change G.termPartition t x = ⊥ at hx
  change G.termPartition t y = ⊥
  exact le_bot_iff.1 (by rw [← hx]; exact G.monotone_termPartition t hyx)

/-- Some edge influences the event that all terminals are joined, if it has positive probability and
there are at least two terminals. -/
theorem exists_influence_top_pos [Nontrivial T] (G : Network V E) {t : T → V} (ht : Injective t)
    {p : E → ℝ} (hp : FullSupport p) (htop : 0 < G.termLaw t p ⊤) :
    ∃ e, 0 < influence p ({ω | G.termPartition t ω = ⊤}.indicator 1) e :=
  BernoulliCube.exists_influence_pos hp (G.monotone_indicator_top t) (x := fun _ => true)
    (y := fun _ => false) (by
      simp [G.termPartition_true_eq_top htop, G.termPartition_false ht, bot_ne_top])

/-- Some edge influences the event that the terminals are pairwise disjoint, if they are all joined
with positive probability and there are at least two terminals. -/
theorem exists_influence_bot_ne_zero [Nontrivial T] (G : Network V E) {t : T → V}
    (ht : Injective t) {p : E → ℝ} (hp : FullSupport p) (htop : 0 < G.termLaw t p ⊤) :
    ∃ e, influence p ({ω | G.termPartition t ω = ⊥}.indicator 1) e ≠ 0 := by
  obtain ⟨e, he⟩ := BernoulliCube.exists_influence_pos hp (G.antitone_indicator_bot t).neg
    (x := fun _ => true) (y := fun _ => false) (by
      simp [G.termPartition_true_eq_top htop, G.termPartition_false ht, top_ne_bot])
  exact ⟨e, (neg_pos.1 (he.trans_eq (influence_neg p _ e))).ne⟩

end Network

/-! ### A minimal realization -/

/-- **A realization with the fewest edges**: a law of a bond network is the law of a bond network
with `m` edges such that no bond network with fewer edges has this law. -/
theorem exists_minimal_realization {μ : Setoid T → ℝ} (hμ : μ ∈ bondLaws T) :
    ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      G.IsBond ∧ IsBias p ∧
      μ = G.termLaw Sum.inl p ∧ ∀ h' m', m' < m → μ ∉ boundedBondLaws T h' m' := by
  classical
  have hex : ∃ m h, μ ∈ boundedBondLaws T h m := by
    obtain ⟨h, m, G, p, hG, hp, rfl⟩ := hμ
    exact ⟨m, h, G, p, hG, hp, rfl⟩
  obtain ⟨h, G, p, hG, hp, hμ⟩ := Nat.find_spec hex
  exact ⟨h, _, G, p, hG, hp, hμ, fun h' m' hm' hμ' => Nat.find_min hex hm' ⟨h', hμ'⟩⟩

end Percolation
