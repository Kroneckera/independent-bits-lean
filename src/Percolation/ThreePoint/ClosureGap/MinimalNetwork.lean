/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.EssentialCoordinates
public import Percolation.Law.MinimalRealization
public import Percolation.ThreePoint.Defs
public import Percolation.Tools.Combinatorics.FinsetCounting

/-!
# Three terminals in a network with the fewest edges

Outline: `GUIDE.md` §7.8. Source: the closure gap for three terminals, Proof §3a and §3e.

* **Three terminals.** A strict refinement of partitions of three terminals starts at `⊥` or ends
  at `⊤` (`eq_bot_or_eq_top_of_lt`). Opening one edge of a bond network merges at most two blocks
  (`Network.termPartition_update_true_ne_top`), so some configuration has a partition with two
  blocks (`Network.exists_termPartition_ne_bot_ne_top`). If every edge is pivotal for joining all
  terminals, the line graph is connected (`Network.reflTransGen_of_pivotal`).
* **The minimal network** (`exists_minimal_realization`). If its law gives positive mass to `⊥`, its
  edge probabilities are interior (`fullSupport_of_minimal`), and every edge influences the events
  `⊤` or `⊥` (`influence_sub_pos_of_minimal`).
-/

@[expose] public section

open BernoulliCube Finset Function
open scoped Percolation.Partitions

namespace Percolation

/-! ### Three terminals -/

/-- A strict refinement of partitions of three terminals starts at `⊥` or ends at `⊤`. -/
theorem eq_bot_or_eq_top_of_lt {σ τ : Setoid (Fin 3)} (h : σ < τ) : σ = ⊥ ∨ τ = ⊤ := by
  have key : ∀ i j : Fin 3, i ≠ j → ∃ x y : Fin 3,
      (x = y ∨ x ≠ i ∧ y ≠ i) ∧ ¬(x = y ∨ x ≠ j ∧ y ≠ j) := by
    decide
  rcases setoid_fin_three_cases σ with rfl | rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · exact (not_top_lt h).elim
  rcases setoid_fin_three_cases τ with rfl | rfl | ⟨j, rfl⟩
  · exact (not_lt_bot h).elim
  · exact Or.inr rfl
  · obtain ⟨x, y, hi, hj⟩ := key i j fun hij => h.ne (congrArg alone hij)
    exact (hj (alone_rel.1 (h.le (alone_rel.2 hi)))).elim

namespace Network

variable {V E : Type*} [DecidableEq E] (G : Network V E)

/-- **Opening one edge merges at most two blocks**: in a bond network, if three terminals are
pairwise disjoint while the edge `e` is closed, they are not all joined when `e` is open. -/
theorem termPartition_update_true_ne_top (hG : G.IsBond) (t : Fin 3 → V) (ω : E → Bool) (e : E)
    (h : G.termPartition t (update ω e false) = ⊥) :
    G.termPartition t (update ω e true) ≠ ⊤ := by
  classical
  intro htop
  set σ := G.conn (update ω e false) with hσ
  have hsep : ∀ i j, σ (t i) (t j) → i = j := fun i j hij => by
    have hb : G.termPartition t (update ω e false) i j := hij
    rw [h] at hb
    exact hb
  have hcard : (G.members e).card ≤ 2 := hG e
  -- the vertices joined to an end of `e` in the closed network
  let A : Set V := {x | ∃ m ∈ G.members e, σ x m}
  have hAcl : ∀ x y, x ∈ A → σ x y → y ∈ A := by
    intro x y hx hxy
    obtain ⟨m, hm, hxm⟩ := hx
    exact ⟨m, hm, σ.trans' (σ.symm' hxy) hxm⟩
  -- the closed clusters, merged along the vertices of `A`
  let R : Setoid V :=
    ⟨fun x y => σ x y ∨ (x ∈ A ∧ y ∈ A), ⟨fun x => Or.inl (σ.refl' x),
      fun hs => hs.elim (fun hs => Or.inl (σ.symm' hs)) fun hs => Or.inr hs.symm,
      fun {x y z} hxy hyz => by
        rcases hxy with hxy | ⟨hx, hy⟩ <;> rcases hyz with hyz | ⟨hy', hz⟩
        · exact Or.inl (σ.trans' hxy hyz)
        · exact Or.inr ⟨hAcl _ _ hy' (σ.symm' hxy), hz⟩
        · exact Or.inr ⟨hx, hAcl _ _ hy hyz⟩
        · exact Or.inr ⟨hx, hz⟩⟩⟩
  have hle : σ ⊔ Setoid.block (G.members e : Set V) ≤ R := by
    refine sup_le (by intro x y hxy; exact Or.inl hxy) (Setoid.block_le_iff.2 fun x hx y hy => ?_)
    exact Or.inr ⟨⟨x, Finset.mem_coe.1 hx, σ.refl' x⟩,
      ⟨y, Finset.mem_coe.1 hy, σ.refl' y⟩⟩
  have hR : ∀ i j, σ (t i) (t j) ∨ (t i ∈ A ∧ t j ∈ A) := fun i j => by
    have hij : G.conn (update ω e true) (t i) (t j) :=
      G.termPartition_apply.1 (by rw [htop]; trivial)
    rw [conn_update_true] at hij
    exact hle hij
  have hne : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hA : ∀ i, t i ∈ A := fun i => by
    rcases hR i (i + 1) with hs | hs
    · exact absurd (hsep _ _ hs) (hne i)
    · exact hs.1
  choose m hmM hσm using fun i => (hA i : ∃ m ∈ G.members e, σ (t i) m)
  have hcard3 : (G.members e).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, -, j, -, hij, hmij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard3
    (f := m) (fun k _ => Finset.mem_coe.2 (hmM k))
  exact hij (hsep i j (σ.trans' (hσm i) (by rw [hmij]; exact σ.symm' (hσm j))))

omit [DecidableEq E] in
/-- **A partition with two blocks.** If the open bond network joins three terminals and the closed
one separates them, some configuration joins exactly two of them. Open the edges one at a time. -/
theorem exists_termPartition_ne_bot_ne_top [Finite E] (hG : G.IsBond) (t : Fin 3 → V)
    (h0 : G.termPartition t (fun _ => false) = ⊥) (h1 : G.termPartition t (fun _ => true) = ⊤) :
    ∃ ω, G.termPartition t ω ≠ ⊥ ∧ G.termPartition t ω ≠ ⊤ := by
  classical
  have := Fintype.ofFinite E
  by_contra hcon
  have hcon' : ∀ ω, G.termPartition t ω ≠ ⊥ → G.termPartition t ω = ⊤ :=
    fun ω hω => Classical.byContradiction fun hne => hcon ⟨ω, hω, hne⟩
  have key : ∀ s : Finset E, G.termPartition t (fun i => decide (i ∈ s)) = ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      have hupd : (fun i => decide (i ∈ insert a s)) =
          update (fun i => decide (i ∈ s)) a true := by
        funext i
        simp only [Function.update_apply]
        split_ifs with hi <;> simp [hi]
      have hupd' : update (fun i => decide (i ∈ s)) a false = fun i => decide (i ∈ s) := by
        funext i
        simp only [Function.update_apply]
        split_ifs with hi <;> simp [hi, ha]
      by_contra hne
      have htop := hcon' _ hne
      rw [hupd] at htop
      exact termPartition_update_true_ne_top G hG t (fun i => decide (i ∈ s)) a
        (by rw [hupd']; exact ih) htop
  have hfull := key Finset.univ
  have hall : (fun i => decide (i ∈ (Finset.univ : Finset E))) = fun _ => true := by
    funext i
    simp
  rw [hall, h1] at hfull
  have h01 : (⊥ : Setoid (Fin 3)) 0 1 := by
    rw [← hfull]
    trivial
  have h01' : (0 : Fin 3) = 1 := h01
  exact absurd h01' (by decide)

/-- **The line graph is connected** if every edge is pivotal for joining all terminals: the edges
that share vertices with the edges of `e`, step by step, reach the terminal `t i`. -/
theorem reflTransGen_of_pivotal {T : Type*} (t : T → V) (i : T)
    (hpiv : ∀ e, ∃ ω, G.termPartition t (update ω e true) = ⊤ ∧
      G.termPartition t (update ω e false) ≠ ⊤) (e f : E) :
    Relation.ReflTransGen (fun e f => ∃ v, v ∈ G.members e ∧ v ∈ G.members f) e f := by
  classical
  have hsymm : Std.Symm (fun e f : E => ∃ v, v ∈ G.members e ∧ v ∈ G.members f) :=
    ⟨fun _ _ ⟨v, hva, hvb⟩ => ⟨v, hvb, hva⟩⟩
  have claim : ∀ a : E, ∃ g, t i ∈ G.members g ∧
      Relation.ReflTransGen
        (fun e f : E => ∃ v, v ∈ G.members e ∧ v ∈ G.members f) a g := by
    intro a
    by_contra hne
    push Not at hne
    obtain ⟨ω, h1, h0⟩ := hpiv a
    -- the vertices of the edges reachable from `a` do not join the rest of the open network
    have key : ∀ x y, Relation.ReflTransGen (G.Joins (update ω a true)) x y →
        (∀ g, x ∈ G.members g →
          ¬ Relation.ReflTransGen
            (fun e f : E => ∃ v, v ∈ G.members e ∧ v ∈ G.members f) a g) →
        (∀ g, y ∈ G.members g →
          ¬ Relation.ReflTransGen
            (fun e f : E => ∃ v, v ∈ G.members e ∧ v ∈ G.members f) a g) ∧
          G.conn (update ω a false) x y := by
      intro x y hxy
      induction hxy with
      | refl => exact fun hx => ⟨hx, (G.conn (update ω a false)).refl' x⟩
      | @tail b c _ hbc ih =>
        intro hx
        obtain ⟨hb, hbconn⟩ := ih hx
        obtain ⟨g, hg1, hbg, hcg⟩ := hbc
        have hga : g ≠ a := by
          rintro rfl
          exact hb _ hbg Relation.ReflTransGen.refl
        have hg0 : update ω a false g = true := by
          rw [Function.update_of_ne hga] at hg1 ⊢
          exact hg1
        have hbc' : G.conn (update ω a false) b c :=
          G.conn_iff_reflTransGen.2 (Relation.ReflTransGen.single ⟨g, hg0, hbg, hcg⟩)
        exact ⟨fun g' hcg' hK => hb g hbg (hK.tail ⟨c, hcg', hcg⟩),
          (G.conn (update ω a false)).trans' hbconn hbc'⟩
    have hall : ∀ j, G.conn (update ω a false) (t i) (t j) := fun j => by
      have hj : G.termPartition t (update ω a true) i j := by
        rw [h1]
        trivial
      exact (key _ _ (G.conn_iff_reflTransGen.1 (G.termPartition_apply.1 hj)) hne).2
    apply h0
    rw [eq_top_iff]
    intro x y _
    exact (G.conn (update ω a false)).trans' ((G.conn (update ω a false)).symm' (hall x))
      (hall y)
  obtain ⟨g, hig, heg⟩ := claim e
  obtain ⟨g', hig', hfg'⟩ := claim f
  exact (heg.trans (Relation.ReflTransGen.single ⟨t i, hig, hig'⟩)).trans
    (Relation.ReflTransGen.stdSymm.symm _ _ hfg')

end Network

/-! ### The network with the fewest edges -/

section MinimalFinThree

variable {h m : ℕ} {G : Network (Fin 3 ⊕ Fin h) (Fin m)} {p : Fin m → ℝ}

private theorem joins_update_iff_of_members_empty {V E : Type*} [DecidableEq E]
    (G : Network V E) {e : E} (hz : G.members e = ∅) (ω : E → Bool) (b b' : Bool) (x y : V) :
    G.Joins (update ω e b) x y ↔ G.Joins (update ω e b') x y := by
  rw [Network.joins_iff, Network.joins_iff]
  refine exists_congr fun f => ?_
  by_cases hfe : f = e
  · subst hfe
    simp [hz]
  · rw [Function.update_of_ne hfe, Function.update_of_ne hfe]

private theorem termLaw_mem_of_partition_eq (G : Network (Fin 3 ⊕ Fin h) (Fin m))
    (hG : G.IsBond) {p : Fin m → ℝ} (hp : IsBias p) {e : Fin m}
    (he : ∀ ω, G.termPartition Sum.inl (update ω e true) =
      G.termPartition Sum.inl (update ω e false)) :
    G.termLaw Sum.inl p ∈ boundedBondLaws (Fin 3) h (Fintype.card (Fin m) - 1) := by
  have hdel := Network.termLaw_update_zero_mem_boundedBondLaws G hG hp e
  rwa [G.termLaw_update_of_forall Sum.inl p he 0] at hdel

private theorem termLaw_mem_of_members_empty (G : Network (Fin 3 ⊕ Fin h) (Fin m))
    (hG : G.IsBond) {p : Fin m → ℝ} (hp : IsBias p) {e : Fin m} (hz : G.members e = ∅) :
    G.termLaw Sum.inl p ∈ boundedBondLaws (Fin 3) h (Fintype.card (Fin m) - 1) :=
  termLaw_mem_of_partition_eq (e := e) G hG hp fun ω => by
    have hc : G.conn (update ω e true) = G.conn (update ω e false) :=
      Network.conn_congr fun x y => joins_update_iff_of_members_empty G hz ω true false x y
    simp only [Network.termPartition, hc]

private theorem contractTo_comp_inl {x w : Fin 3 ⊕ Fin h}
    (hcon : w = x ∨ ∀ i : Fin 3, Sum.inl i ≠ w) :
    Network.contractTo x w ∘ (Sum.inl : Fin 3 → Fin 3 ⊕ Fin h) = Sum.inl := by
  funext i
  rw [Function.comp_apply]
  rcases hcon with hwx | hcon
  · subst hwx
    by_cases hi : (Sum.inl i : Fin 3 ⊕ Fin h) = w
    · rw [← hi, Network.contractTo_self]
    · exact Network.contractTo_of_ne _ hi
  · exact Network.contractTo_of_ne x (hcon i)

private theorem termLaw_mem_of_contract (G : Network (Fin 3 ⊕ Fin h) (Fin m))
    (hG : G.IsBond) {p : Fin m → ℝ} (hp : IsBias p) {e : Fin m} {x w : Fin 3 ⊕ Fin h}
    (hxw : G.members e = {x, w}) (hpe : p e = 1)
    (hcon : w = x ∨ ∀ i : Fin 3, Sum.inl i ≠ w) :
    G.termLaw Sum.inl p ∈ boundedBondLaws (Fin 3) h (Fintype.card (Fin m) - 1) := by
  have hlaw : G.termLaw Sum.inl p =
      ((G.erase e).map (Network.contractTo x w)).termLaw Sum.inl p := by
    funext π
    rw [G.termLaw_eq_erase_add_contract Sum.inl p hxw π, hpe, contractTo_comp_inl hcon]
    ring
  rw [hlaw]
  exact termLaw_mem_of_members_empty _ (Network.isBond_map (hG.erase e) _) hp
    (e := e) (by simp [Network.members_map, Network.members_erase_self])

private theorem termLaw_bot_eq_zero_of_join (G : Network (Fin 3 ⊕ Fin h) (Fin m))
    {p : Fin m → ℝ} {e : Fin m} {i j : Fin 3} (hij : i ≠ j)
    (hxw : G.members e = {Sum.inl i, Sum.inl j}) (hpe : p e = 1) :
    G.termLaw Sum.inl p ⊥ = 0 := by
  have hi : Network.contractTo (Sum.inl i : Fin 3 ⊕ Fin h) (Sum.inl j) (Sum.inl i) =
      Sum.inl i := by
    apply Network.contractTo_of_ne
    intro h
    exact hij (Sum.inl_injective h)
  have hj : Network.contractTo (Sum.inl i : Fin 3 ⊕ Fin h) (Sum.inl j) (Sum.inl j) =
      Sum.inl i :=
    Network.contractTo_self _ _
  have hempty : {ω : Fin m → Bool |
      ((G.erase e).map (Network.contractTo (Sum.inl i) (Sum.inl j))).termPartition
        (Network.contractTo (Sum.inl i) (Sum.inl j) ∘ Sum.inl) ω = ⊥} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hω
    have hrel : ((G.erase e).map (Network.contractTo (Sum.inl i) (Sum.inl j))).termPartition
        (Network.contractTo (Sum.inl i) (Sum.inl j) ∘ Sum.inl) ω i j := by
      rw [Network.termPartition_apply]
      simp only [Function.comp_apply, hi, hj]
      exact Setoid.refl' _ _
    rw [hω, Setoid.bot_def] at hrel
    exact hij hrel
  rw [G.termLaw_eq_erase_add_contract Sum.inl p hxw ⊥, hpe, sub_self, zero_mul, one_mul,
    zero_add, Network.termLaw_apply, hempty, bernProb_empty]

private theorem card_fin_pred_lt {m : ℕ} (e : Fin m) : Fintype.card (Fin m) - 1 < m := by
  rw [Fintype.card_fin]
  have := e.pos
  omega

/-- The edge probabilities of a network with the fewest edges are interior, if the three terminals
are pairwise disjoint with positive probability: an edge of probability `0` can be deleted, and
one of probability `1` can be contracted, as its ends are not two terminals. -/
theorem fullSupport_of_minimal (hG : G.IsBond) (hp : IsBias p)
    (hbot : 0 < G.termLaw Sum.inl p ⊥)
    (hmin : ∀ h' m', m' < m → G.termLaw Sum.inl p ∉ boundedBondLaws (Fin 3) h' m') :
    FullSupport p := by
  intro e
  have hnot := hmin h _ (card_fin_pred_lt e)
  constructor
  · rcases (hp e).1.lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have hupd : update p e 0 = p := Function.update_eq_self_iff.2 h0
      have hdel := Network.termLaw_update_zero_mem_boundedBondLaws G hG hp e
      rw [hupd] at hdel
      exact hnot hdel
  · rcases (hp e).2.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rcases (G.members e).eq_empty_or_nonempty with hz | ⟨v, hv⟩
      · exact hnot (termLaw_mem_of_members_empty G hG hp hz)
      · obtain ⟨x, hx⟩ := Finset.exists_eq_pair_of_mem hv (hG e)
        by_cases hc1 : x = v ∨ ∀ i : Fin 3, Sum.inl i ≠ x
        · exact hnot (termLaw_mem_of_contract G hG hp hx h1 hc1)
        by_cases hc2 : v = x ∨ ∀ i : Fin 3, Sum.inl i ≠ v
        · exact hnot (termLaw_mem_of_contract G hG hp (hx.trans (Finset.pair_comm v x)) h1 hc2)
        push Not at hc1 hc2
        obtain ⟨hxv, i, rfl⟩ := hc1
        obtain ⟨-, j, rfl⟩ := hc2
        have hij : i ≠ j := by
          rintro rfl
          exact hxv rfl
        rw [termLaw_bot_eq_zero_of_join G hij (hx.trans (Finset.pair_comm _ _)) h1] at hbot
        exact lt_irrefl _ hbot

/-- In a network with the fewest edges every edge influences the event that the terminals are all
joined or the event that they are pairwise disjoint; otherwise it could be deleted. -/
theorem influence_sub_pos_of_minimal (hG : G.IsBond) (hp : FullSupport p)
    (hmin : ∀ h' m', m' < m → G.termLaw Sum.inl p ∉ boundedBondLaws (Fin 3) h' m')
    (e : Fin m) :
    0 < influence p ({ω | G.termPartition Sum.inl ω = ⊤}.indicator 1) e -
      influence p ({ω | G.termPartition Sum.inl ω = ⊥}.indicator 1) e := by
  have hZ := G.monotone_indicator_top (Sum.inl : Fin 3 → _)
  have hW : Monotone (-({ω | G.termPartition Sum.inl ω = ⊥}.indicator (1 : (Fin m → Bool) → ℝ))) :=
    (G.antitone_indicator_bot Sum.inl).neg
  have hx0 := influence_nonneg hp.isBias hZ e
  have hy0 := influence_nonneg hp.isBias hW e
  rw [influence_neg] at hy0
  by_contra! hle
  -- the edge changes neither event, so it does not change the partition
  have hx := coordDeriv_eq_zero_of_influence_eq_zero hp hZ (i := e) (by linarith)
  have hy := coordDeriv_eq_zero_of_influence_eq_zero hp hW (i := e) (by
    rw [influence_neg]
    linarith)
  refine hmin h _ (card_fin_pred_lt e) (termLaw_mem_of_partition_eq G hG hp.isBias (e := e)
    fun ω => ?_)
  have hTop := not_not.1 (coordDeriv_indicator_eq_zero_iff.1 (hx ω))
  have hBot : ¬IsPivotal {ω | G.termPartition Sum.inl ω = ⊥} e ω :=
    coordDeriv_indicator_eq_zero_iff.1 (neg_eq_zero.1 (by
      rw [← hy ω, coordDeriv_apply, coordDeriv_apply]
      simp only [Pi.neg_apply]
      ring))
  have hBot := not_not.1 hBot
  have hmono := G.monotone_termPartition (Sum.inl : Fin 3 → _)
    (update_mono (Bool.false_le true) : update ω e false ≤ update ω e true)
  by_contra hne
  rcases eq_bot_or_eq_top_of_lt (hmono.lt_of_ne (Ne.symm hne)) with hb | ht
  · exact hne ((hBot.2 hb).trans hb.symm)
  · exact hne (ht.trans (hTop.1 ht).symm)

end MinimalFinThree

end Percolation
