/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Compactness.Shape

/-!
# Networks with few random hyperedges

Outline: `GUIDE.md` §10.3. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3, Theorem 6.1. Source: *Monotone Functions of Independent Bits*, the chapter on the influences
of a connection.

The law of the partition of the terminals `T` in a network with at most `N` random hyperedges is the
law of a network with at most `N` random hyperedges, at most `|T| - 1` sure ones, no others and at
most `2 ^ N` hidden vertices: the shape of the network (`Network.shape`), relabelled. The new
hyperedges are not larger than the old ones; the sure ones have two ends.

* `Network.exists_termLaw_eq_sure`: the normal form.
  `Network.termLaw_eq_of_card_le_one`: hyperedges of at most one member give the point mass at `⊥`.
* `exists_network_of_mem_randomRankLaws`, `exists_network_of_mem_randomHyperLaws`: the laws of the
  classes `randomRankLaws T k N` and `randomHyperLaws T N` have such networks.
* `exists_shape_of_mem_randomRankLaws`: networks on `T ⊕ Fin (2 ^ N)` with a given number
  `M ≥ N + |T|` of hyperedges, after adding hyperedges without members
  (`Network.exists_termLaw_eq_fin_of_card_le`).
* `randomHyperLaws_eq_randomRankLaws`: hyperedges of more than `|T| + 2 ^ N` members are not needed.
* `isCompact_randomRankLaws`, `isCompact_randomHyperLaws`: these classes are compact, as finite
  unions of continuous images of compact sets of biases.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace Network

variable {V T A E : Type*} [Fintype E] [DecidableEq E]

/-- **Normal form with few random and few sure hyperedges.** The law of a network with the terminals
`T` and at most `N` random hyperedges is the law of a network with at most `2 ^ N` hidden vertices,
at most `N` random hyperedges, at most `|T| - 1` sure ones and no others. Its hyperedges have at
most `k ≥ 2` members when those of the given network have. -/
theorem exists_termLaw_eq_sure [Fintype T] (G : Network (T ⊕ A) E) {p : E → ℝ} (hp : IsBias p)
    {N : ℕ} (hN : #(randomEdges p) ≤ N) :
    ∃ (r : ℕ) (G' : Network (T ⊕ Fin (2 ^ N)) (Fin r)) (p' : Fin r → ℝ),
      IsBias p' ∧ (∀ e, p' e ≠ 0) ∧ #(randomEdges p') ≤ N ∧
      #{e | p' e = 1} ≤ Fintype.card T - 1 ∧
      (∀ k, 2 ≤ k → (∀ e, #(G.members e) ≤ k) → ∀ e, #(G'.members e) ≤ k) ∧
      G'.termLaw Sum.inl p' = G.termLaw Sum.inl p := by
  classical
  have hcard : Fintype.card (Finset (randomEdges p)) ≤ 2 ^ N := by
    rw [Fintype.card_finset, Fintype.card_coe]
    exact Nat.pow_le_pow_right two_pos hN
  let g : Finset (randomEdges p) ↪ Fin (2 ^ N) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  have hinj : (Sum.map id g : T ⊕ Finset (randomEdges p) → T ⊕ Fin (2 ^ N)).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, g.injective⟩
  -- the random hyperedges and the sure bonds with two ends
  let S : Finset (E ⊕ T) :=
    (randomEdges p).disjSum {t | G.shapeVertex p (.inl t) ≠ .inl t}
  let q : E ⊕ T → ℝ := Sum.elim p fun _ => 1
  let κ : Fin #S → E ⊕ T := fun j => S.equivFin.symm j
  have hκ : κ.Injective := Subtype.val_injective.comp (Equiv.injective _)
  have hκS (j) : κ j ∈ S := (S.equivFin.symm j).property
  have hout : ∀ e ∉ Set.range κ, #(((G.shape p).map (Sum.map id g)).members e) ≤ 1 := by
    intro e he
    have heS : e ∉ S := fun h => he ⟨S.equivFin ⟨e, h⟩, by simp [κ]⟩
    rcases e with e | t
    · rw [inl_mem_disjSum] at heS
      simp [shape_members_inl_of_notMem heS]
    · have ht : G.shapeVertex p (.inl t) = .inl t := by simpa [S] using heS
      simp [ht]
  refine ⟨#S, ((G.shape p).map (Sum.map id g)).comp κ, q ∘ κ, fun j => ?_, fun j => ?_, ?_, ?_,
    fun k hk hG j => ?_, ?_⟩
  · exact (hp.sumElim fun _ => ⟨zero_le_one, le_rfl⟩ : IsBias q) _
  · have h := hκS j
    simp only [Function.comp_apply]
    rcases hj : κ j with e | t
    · rw [hj, inl_mem_disjSum, mem_randomEdges] at h
      exact h.1
    · exact one_ne_zero
  · refine le_trans ?_ hN
    refine le_trans (card_le_card_of_injOn κ (t := (randomEdges p).map .inl) (fun j hj => ?_)
      hκ.injOn) (card_map _).le
    have hj' : j ∈ randomEdges (q ∘ κ) := hj
    rw [mem_randomEdges, Function.comp_apply] at hj'
    rcases h : κ j with e | t
    · rw [h] at hj'
      exact mem_coe.2 (mem_map_of_mem _ (mem_randomEdges.2 hj'))
    · rw [h] at hj'
      exact absurd rfl hj'.2
  · refine le_trans ?_ (card_shapeVertex_inl_ne_le (G := G) (p := p))
    refine le_trans (card_le_card_of_injOn κ
      (t := ({t | G.shapeVertex p (.inl t) ≠ .inl t} : Finset T).map .inr) (fun j hj => ?_)
      hκ.injOn) (card_map _).le
    have hj' : q (κ j) = 1 := (mem_filter.1 hj).2
    have hS := hκS j
    rcases h : κ j with e | t
    · rw [h, inl_mem_disjSum, mem_randomEdges] at hS
      rw [h] at hj'
      exact absurd hj' hS.2
    · rw [h, inr_mem_disjSum] at hS
      exact mem_coe.2 (mem_map_of_mem _ hS)
  · refine card_image_le.trans ?_
    rcases κ j with e | t
    · exact (card_shape_members_inl_le e).trans (hG e)
    · exact (card_shape_members_inr_le t).trans hk
  · rw [termLaw_comp_of_card_le_one _ hκ hout, ← termLaw_shape (G := G) (p := p)]
    exact (G.shape p).termLaw_map hinj Sum.inl _

/-- **Adding hyperedges without members**: the law of a network with at most `M` hyperedges is the
law of a network with the hyperedges `Fin M`, each of which is a hyperedge of the given network with
its probability or has no members and probability `0`. -/
theorem exists_termLaw_eq_fin_of_card_le (G : Network V E) (t : T → V) (p : E → ℝ) {M : ℕ}
    (hM : Fintype.card E ≤ M) :
    ∃ (G' : Network V (Fin M)) (p' : Fin M → ℝ),
      (∀ j, (G'.members j = ∅ ∧ p' j = 0) ∨ ∃ e, G'.members j = G.members e ∧ p' j = p e) ∧
      #(randomEdges p') ≤ #(randomEdges p) ∧ G'.termLaw t p' = G.termLaw t p := by
  let ι : E ↪ Fin M := (Fintype.equivFin E).toEmbedding.trans (Fin.castLEEmb hM)
  let G' : Network V (Fin M) := ⟨Function.extend ι G.members fun _ => ∅⟩
  let p' : Fin M → ℝ := Function.extend ι p fun _ => 0
  have hG (e : E) : G'.members (ι e) = G.members e :=
    ι.injective.extend_apply G.members (fun _ => ∅) e
  have hp (e : E) : p' (ι e) = p e := ι.injective.extend_apply p (fun _ => 0) e
  have hG0 (j : Fin M) (hj : j ∉ Set.range ι) : G'.members j = ∅ :=
    Function.extend_apply' G.members (fun _ => ∅) j hj
  have hp0 (j : Fin M) (hj : j ∉ Set.range ι) : p' j = 0 :=
    Function.extend_apply' p (fun _ => 0) j hj
  refine ⟨G', p', fun j => ?_, ?_, ?_⟩
  · by_cases hj : j ∈ Set.range ι
    · obtain ⟨e, rfl⟩ := hj
      exact .inr ⟨e, hG e, hp e⟩
    · exact .inl ⟨hG0 j hj, hp0 j hj⟩
  · rw [← card_map ι]
    refine card_le_card fun j hj => ?_
    by_cases hr : j ∈ Set.range ι
    · obtain ⟨e, rfl⟩ := hr
      rw [mem_randomEdges, hp] at hj
      exact mem_map_of_mem _ (mem_randomEdges.2 hj)
    · simp [hp0 j hr] at hj
  · rw [← termLaw_comp_of_card_le_one G' ι.injective (fun j hj => by simp [hG0 j hj]) t p',
      show G'.comp ι = G from Network.ext (funext hG), show p' ∘ ι = p from funext hp]

/-- The terminal partition of a network whose hyperedges have at most one member is `⊥`, so its
law is the point mass at `⊥`. -/
theorem termLaw_eq_of_card_le_one {G : Network (T ⊕ A) E}
    (hG : ∀ e, (G.members e).card ≤ 1) (p : E → ℝ) (π : Setoid T) :
    G.termLaw Sum.inl p π = if π = ⊥ then 1 else 0 := by
  have h (ω : E → Bool) : G.termPartition Sum.inl ω = ⊥ := by
    rw [termPartition, conn_eq_bot_of_card_le_one hG, Setoid.comap_bot,
      Setoid.ker_eq_bot_iff.2 Sum.inl_injective]
  rw [termLaw_apply]
  split_ifs with hπ
  · simp [h, hπ]
  · simp [h, Ne.symm hπ]

end Network

/-! ### The classes with few random hyperedges -/

variable {T : Type*}

/-- **Networks for the laws with few random hyperedges of at most `k` members**: each law of
`randomRankLaws T k N` is the law of a network with hyperedges of at most `k` members and at most
`2 ^ N` hidden vertices, with at most `N` random hyperedges, at most `|T| - 1` sure ones and no
others. -/
theorem exists_network_of_mem_randomRankLaws [Fintype T] {k N : ℕ} {ν : Setoid T → ℝ}
    (hν : ν ∈ randomRankLaws T k N) :
    ∃ (r : ℕ) (G : Network (T ⊕ Fin (2 ^ N)) (Fin r)) (p : Fin r → ℝ),
      (∀ e, #(G.members e) ≤ k) ∧ IsBias p ∧ (∀ e, p e ≠ 0) ∧ #(randomEdges p) ≤ N ∧
        #{e | p e = 1} ≤ Fintype.card T - 1 ∧ ν = G.termLaw Sum.inl p := by
  obtain ⟨h, m, G, p, hG, hp, hN, rfl⟩ := hν
  rcases le_or_gt 2 k with hk | hk
  · obtain ⟨r, G', p', hp', h0, hN', h1, hk', hlaw⟩ := G.exists_termLaw_eq_sure hp hN
    exact ⟨r, G', p', hk' k hk hG, hp', h0, hN', h1, hlaw.symm⟩
  · refine ⟨0, ⟨Fin.elim0⟩, Fin.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
      by simp [randomEdges], by simp, funext fun π => ?_⟩
    rw [Network.termLaw_eq_of_card_le_one (fun e => (hG e).trans (by omega)) _ π,
      Network.termLaw_eq_of_card_le_one (fun e => e.elim0) _ π]

/-- **Networks for the laws with few random hyperedges**: each law of `randomHyperLaws T N` is the
law of a network with at most `2 ^ N` hidden vertices, at most `N` random hyperedges, at most
`|T| - 1` sure ones and no others. -/
theorem exists_network_of_mem_randomHyperLaws [Fintype T] {N : ℕ} {ν : Setoid T → ℝ}
    (hν : ν ∈ randomHyperLaws T N) :
    ∃ (r : ℕ) (G : Network (T ⊕ Fin (2 ^ N)) (Fin r)) (p : Fin r → ℝ),
      IsBias p ∧ (∀ e, p e ≠ 0) ∧ #(randomEdges p) ≤ N ∧
        #{e | p e = 1} ≤ Fintype.card T - 1 ∧ ν = G.termLaw Sum.inl p := by
  obtain ⟨h, m, G, p, hp, hN, rfl⟩ := hν
  obtain ⟨r, G', p', hp', h0, hN', h1, -, hlaw⟩ := G.exists_termLaw_eq_sure hp hN
  exact ⟨r, G', p', hp', h0, hN', h1, hlaw.symm⟩

/-- **Shapes of the laws with few random hyperedges of at most `k` members**: each is the law of a
network on `T ⊕ Fin (2 ^ N)` with the hyperedges `Fin M`, `N + |T| ≤ M`, of at most `k` members,
at most `N` of them random. -/
theorem exists_shape_of_mem_randomRankLaws [Fintype T] {k N M : ℕ}
    (hM : N + Fintype.card T ≤ M) {ν : Setoid T → ℝ} (hν : ν ∈ randomRankLaws T k N) :
    ∃ (G : Network (T ⊕ Fin (2 ^ N)) (Fin M)) (p : Fin M → ℝ),
      (∀ e, #(G.members e) ≤ k) ∧ IsBias p ∧ #(randomEdges p) ≤ N ∧ ν = G.termLaw Sum.inl p := by
  obtain ⟨r, G, p, hG, hp, h0, hN, h1, rfl⟩ := exists_network_of_mem_randomRankLaws hν
  have hr : Fintype.card (Fin r) ≤ M := by
    have hu : (univ : Finset (Fin r)) ⊆ randomEdges p ∪ ({e | p e = 1} : Finset (Fin r)) :=
      fun e _ => by simpa [h0 e] using em' (p e = 1)
    have := (card_le_card hu).trans (card_union_le _ _)
    rw [card_univ] at this
    omega
  obtain ⟨G', p', h, hN', hlaw⟩ := G.exists_termLaw_eq_fin_of_card_le Sum.inl p hr
  refine ⟨G', p', fun j => ?_, fun j => ?_, hN'.trans hN, hlaw.symm⟩
  · rcases h j with ⟨h, -⟩ | ⟨e, h, -⟩ <;> simp [h, hG]
  · rcases h j with ⟨-, h⟩ | ⟨e, -, h⟩
    · simp [h]
    · exact h ▸ hp e

/-- With at most `N` random hyperedges, hyperedges of more than `|T| + 2 ^ N` members are not
needed. -/
theorem randomHyperLaws_eq_randomRankLaws [Fintype T] (N : ℕ) :
    randomHyperLaws T N = randomRankLaws T (Fintype.card T + 2 ^ N) N := by
  refine Set.Subset.antisymm (fun ν hν => ?_) (randomRankLaws_subset_randomHyperLaws T _ N)
  obtain ⟨r, G, p, hp, -, hN, -, rfl⟩ := exists_network_of_mem_randomHyperLaws hν
  refine ⟨2 ^ N, r, G, p, fun e => ?_, hp, hN, rfl⟩
  calc #(G.members e) ≤ Fintype.card (T ⊕ Fin (2 ^ N)) := card_le_univ _
    _ = Fintype.card T + 2 ^ N := by simp

/-- **The laws with at most `N` random hyperedges of at most `k` members form a compact set**: a
finite union, over the networks of the shapes, of continuous images of compact sets of
probabilities. -/
theorem isCompact_randomRankLaws [Finite T] (k N : ℕ) :
    IsCompact (randomRankLaws T k N) := by
  classical
  have := Fintype.ofFinite T
  let M := N + Fintype.card T
  let P (S : Finset (Fin M)) : Set (Fin M → ℝ) := {p | IsBias p ∧ ∀ e ∉ S, p e = 0 ∨ p e = 1}
  have hP (S : Finset (Fin M)) : IsCompact (P S) := by
    refine isCompact_setOf_isBias.inter_right (t := {p | ∀ e ∉ S, p e = 0 ∨ p e = 1}) ?_
    simp only [Set.ofPred_forall, Set.ofPred_or]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      (isClosed_eq (continuous_apply e) continuous_const).union
        (isClosed_eq (continuous_apply e) continuous_const)
  let ι := {x : (Fin M → Finset (T ⊕ Fin (2 ^ N))) × Finset (Fin M) //
    (∀ e, (x.1 e).card ≤ k) ∧ x.2.card ≤ N}
  have heq : randomRankLaws T k N = ⋃ x : ι,
      (fun p => (⟨x.val.1⟩ : Network (T ⊕ Fin (2 ^ N)) (Fin M)).termLaw Sum.inl p) ''
        P x.val.2 := by
    ext ν
    refine ⟨fun hν => ?_, fun hν => ?_⟩
    · obtain ⟨G, p, hG, hp, hN, rfl⟩ := exists_shape_of_mem_randomRankLaws le_rfl hν
      refine Set.mem_iUnion.2 ⟨⟨(G.members, randomEdges p), hG, hN⟩, p, ⟨hp, fun e he => ?_⟩, rfl⟩
      by_contra h
      push Not at h
      exact he (mem_randomEdges.2 h)
    · obtain ⟨⟨⟨f, S⟩, hf, hS⟩, p, ⟨hp, hpS⟩, rfl⟩ := Set.mem_iUnion.1 hν
      refine ⟨2 ^ N, M, ⟨f⟩, p, hf, hp, (Finset.card_le_card fun e he => ?_).trans hS, rfl⟩
      by_contra heS
      rcases hpS e heS with h | h <;> simp [h] at he
  rw [heq]
  exact isCompact_iUnion fun x => (hP _).image (Network.continuous_termLaw _ _)

/-- **The laws with at most `N` random hyperedges form a compact set.** -/
theorem isCompact_randomHyperLaws [Finite T] (N : ℕ) :
    IsCompact (randomHyperLaws T N) := by
  have := Fintype.ofFinite T
  rw [randomHyperLaws_eq_randomRankLaws]
  exact isCompact_randomRankLaws _ N

end Percolation
