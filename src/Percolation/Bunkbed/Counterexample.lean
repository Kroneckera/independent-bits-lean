/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Percolation.Bunkbed.Gadget
public import Percolation.Network.OfSimpleGraph
public import Percolation.ThreePoint.Entropy.Fan

/-!
# The bunkbed conjecture is false

Replace every ferry of Hollom's chain by a fan with `m` hidden vertices. This gives a finite
connected simple graph `bunkbedGraph m` with `10 + 6 m` vertices and `6 (2 m + 3)` edges, with three
posts. For `m ≥ 1201`, and with every edge of both floors open with probability `1 / 2`, the vertex
`0` at the beginning of the chain is joined to the vertex `6` at its end with a smaller probability
than to the vertex above it.

* `bunkbedProb_lt_bunkbedGraph`: the strict inequality, for every `m ≥ 1201`.
* `bunkbedGraph_connected`, `card_edgeSet_bunkbedGraph`: the graph is connected, and the number of
  its edges.
* `bunkbed_conjecture_false`: **the bunkbed conjecture is false**. There is a connected simple graph
  with 7222 vertices and 14442 edges, with three posts, for which the bunkbed inequality fails for
  bond percolation with probability `1 / 2`.

The counterexample is due to N. Gladkov, I. Pak, and A. Zimin (*The bunkbed conjecture is false*).
It is built on the chain of ferries of L. Hollom. The proof follows the book *Monotone Functions of
Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

/-! ### Chains of gadgets that are simple graphs -/

section Chain

variable {n : ℕ} {P A E : Type*} [DecidableEq P] [DecidableEq A] {post : Fin n → P}
  {G : Network (Fin 3 ⊕ A) E}

omit [DecidableEq P] in
/-- The three terminals of a place are different. -/
theorem chainEnds_injective (post : Fin n → P) (i : Fin n) :
    Function.Injective (chainEnds post i) := by
  have h : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  intro s t hst
  fin_cases s <;> fin_cases t <;> simp_all [chainEnds, eq_comm]

omit [DecidableEq P] [DecidableEq A] in
/-- The vertices of one gadget of a chain are different. -/
theorem gadgetPlace_injective (post : Fin n → P) (i : Fin n) :
    Function.Injective (Sum.map (chainEnds post i) (Prod.mk i) :
      Fin 3 ⊕ A → (P ⊕ Fin (n + 1)) ⊕ Fin n × A) :=
  Sum.map_injective.2 ⟨chainEnds_injective post i, Prod.mk_right_injective i⟩

/-- All vertices of a chain of gadgets are in one cluster when this holds for the gadget and every
post is used. -/
theorem conn_gadgetChain_true (hG : ∀ u v, G.conn (fun _ => true) u v)
    (hpost : Function.Surjective post) (u v : (P ⊕ Fin (n + 1)) ⊕ Fin n × A) :
    (gadgetChain post G).conn (fun _ => true) u v := by
  set r := (gadgetChain post G).conn fun _ => true with hr
  -- every gadget lies in one cluster
  have hplace : ∀ (i : Fin n) (x y : Fin 3 ⊕ A), r (Sum.map (chainEnds post i) (Prod.mk i) x)
      (Sum.map (chainEnds post i) (Prod.mk i) y) := fun i x y => by
    rw [hr, gadgetChain, conn_copies]
    exact (le_iSup (fun i => (G.conn fun _ => true).map
      (Sum.map (chainEnds post i) (Prod.mk i))) i) (Setoid.le_comap_map (hG x y))
  have hrow : ∀ k : Fin (n + 1), r (.inl (.inr 0)) (.inl (.inr k)) := by
    intro k
    induction k using Fin.induction with
    | zero => exact r.refl' _
    | succ i ih => exact r.trans' ih (hplace i (.inl 1) (.inl 2))
  have key : ∀ u, r (.inl (.inr 0)) u := by
    rintro ((p | k) | ⟨i, a⟩)
    · obtain ⟨i, rfl⟩ := hpost p
      exact r.trans' (hrow i.castSucc) (hplace i (.inl 1) (.inl 0))
    · exact hrow k
    · exact r.trans' (hrow i.castSucc) (hplace i (.inl 1) (.inr a))
  exact r.trans' (r.symm' (key u)) (key v)

/-- If every hyperedge of the gadget has two members, the same holds for the chain. -/
theorem card_members_gadgetChain (post : Fin n → P) (hG : ∀ e, #(G.members e) = 2)
    (x : Fin n × E) : #((gadgetChain post G).members x) = 2 := by
  rw [gadgetChain, members_copies, card_image_of_injective _ (gadgetPlace_injective post x.1)]
  exact hG x.2

/-- Let the hyperedges of the gadget have two members and be different, and let neighbouring places
of the chain have different posts. Then the hyperedges of the chain are different. -/
theorem members_gadgetChain_injective (hG : ∀ e, #(G.members e) = 2)
    (hinj : Function.Injective G.members)
    (hpost : ∀ i j : Fin n, i.succ = j.castSucc → post i ≠ post j) :
    Function.Injective (gadgetChain post G).members := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  rw [gadgetChain, members_copies, members_copies] at h
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl (hinj (image_injective (gadgetPlace_injective post i) h))
  -- two gadgets have at most a post or one vertex of the row in common
  exfalso
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (hG e)
  have hx : Sum.map (chainEnds post i) (Prod.mk i) x ∈ (G.members f).image
      (Sum.map (chainEnds post j) (Prod.mk j)) := h ▸ mem_image_of_mem _ (by simp [he])
  have hy : Sum.map (chainEnds post i) (Prod.mk i) y ∈ (G.members f).image
      (Sum.map (chainEnds post j) (Prod.mk j)) := h ▸ mem_image_of_mem _ (by simp [he])
  obtain ⟨x', -, hx'⟩ := mem_image.1 hx
  obtain ⟨y', -, hy'⟩ := mem_image.1 hy
  -- a common vertex is a common post, or the right end of one place and the left end of the other
  have key : ∀ x x' : Fin 3 ⊕ A, Sum.map (chainEnds post j) (Prod.mk j) x' =
      Sum.map (chainEnds post i) (Prod.mk i) x →
        x = .inl 0 ∧ post i = post j ∨ x = .inl 1 ∧ j.succ = i.castSucc ∨
          x = .inl 2 ∧ i.succ = j.castSucc := by
    rintro (s | a) (t | b) h
    · have h : chainEnds post j t = chainEnds post i s := Sum.inl_injective h
      have hc : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective _ h).symm
      have hs : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h).symm
      fin_cases s <;> fin_cases t <;>
        simp only [chainEnds, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
          hc, hs] at h
      exacts [.inl ⟨rfl, h.symm⟩, .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨rfl, h.symm⟩)]
    · simp at h
    · simp at h
    · exact absurd (congrArg Prod.fst (Sum.inr_injective h)).symm hij
  have hno : ¬(j.succ = i.castSucc ∧ i.succ = j.castSucc) := by
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  rcases key x x' hx' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases key y y' hy' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  exacts [hxy rfl, hpost j i h2 h1.symm, hpost i j h2 h1, hpost j i h1 h2.symm, hxy rfl,
    hno ⟨h1, h2⟩, hpost i j h1 h2, hno ⟨h2, h1⟩, hxy rfl]

end Chain

/-! ### The fan as a simple graph -/

/-- The edges of the fan have two ends. -/
theorem card_members_fan (m : ℕ) (e : Fin (m + 2) ⊕ Fin (m + 1)) : #((fan m).members e) = 2 := by
  rcases e with i | i
  · exact card_pair (fanVertex_ne_root i).symm
  · exact card_pair ((fanVertex_injective m).ne i.castSucc_lt_succ.ne)

/-- The edges of the fan are different. -/
theorem members_fan_injective (m : ℕ) : Function.Injective (fan m).members := by
  have hv := fanVertex_injective m
  have h0 := fanVertex_ne_root (m := m)
  have hlt : ∀ i : Fin (m + 1), i.castSucc < i.succ := fun i => i.castSucc_lt_succ
  rintro (i | i) (j | j) h
  · have h1 : fanVertex m i ∈ (fan m).members (.inl j) := h ▸ by simp
    rw [members_fan_inl, mem_insert, mem_singleton] at h1
    exact congrArg _ (hv (h1.resolve_left (h0 i)))
  · have h1 : .inl 0 ∈ (fan m).members (.inr j) := h ▸ by simp
    rw [members_fan_inr, mem_insert, mem_singleton] at h1
    exact (h1.elim (fun h => h0 _ h.symm) fun h => h0 _ h.symm).elim
  · have h1 : .inl 0 ∈ (fan m).members (.inr i) := h ▸ by simp
    rw [members_fan_inr, mem_insert, mem_singleton] at h1
    exact (h1.elim (fun h => h0 _ h.symm) fun h => h0 _ h.symm).elim
  · have h1 : fanVertex m i.castSucc ∈ (fan m).members (.inr j) := h ▸ by simp
    have h2 : fanVertex m i.succ ∈ (fan m).members (.inr j) := h ▸ by simp
    rw [members_fan_inr, mem_insert, mem_singleton, hv.eq_iff, hv.eq_iff] at h1 h2
    refine congrArg _ (Fin.ext ?_)
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h1 h2
    omega

/-- Every vertex of the fan is the root or a vertex of the path. -/
theorem eq_root_or_exists_fanVertex {m : ℕ} (u : Fin 3 ⊕ Fin m) :
    u = .inl 0 ∨ ∃ i, fanVertex m i = u := by
  rcases u with t | i
  · fin_cases t
    exacts [.inl rfl, .inr ⟨0, rfl⟩, .inr ⟨Fin.last _, fanVertex_last m⟩]
  · exact .inr ⟨i.castSucc.succ, fanVertex_succ_castSucc i⟩

/-- The fan is connected. -/
theorem conn_fan_true (m : ℕ) (u v : Fin 3 ⊕ Fin m) : (fan m).conn (fun _ => true) u v := by
  have key : ∀ u, (fan m).conn (fun _ => true) (.inl 0) u := fun u => by
    rcases eq_root_or_exists_fanVertex u with rfl | ⟨i, rfl⟩
    · exact Setoid.refl' _ _
    · exact conn_of_mem_members (e := .inl i) rfl (by simp) (by simp)
  exact Setoid.trans' _ (Setoid.symm' _ (key u)) (key v)

end Network

/-! ### The counterexample -/

open Network

/-- The posts of Hollom's chain of gadgets are three. -/
theorem card_gadgetPosts (n : ℕ) (P A : Type*) [Fintype P] :
    #(gadgetPosts n P A) = Fintype.card P := by
  rw [gadgetPosts, card_map, card_univ]

/-- The graph of the counterexample: Hollom's chain with fans with `m` hidden vertices. -/
def bunkbedGraph (m : ℕ) : SimpleGraph ((Fin 3 ⊕ Fin 7) ⊕ Fin 6 × Fin m) :=
  (gadgetChain hollomPost (fan m)).openGraph fun _ => true

/-- The bunkbed inequality fails for Hollom's chain of fans with at least `1201` hidden vertices. -/
theorem bunkbedProb_lt_gadgetChain_fan {m : ℕ} (hm : 1201 ≤ m) :
    (gadgetChain hollomPost (fan m)).bunkbedProb (gadgetPosts 6 (Fin 3) (Fin m)) (fun _ => 1 / 2)
        (.inl (.inr 0), false) (.inl (.inr 6), false) <
      (gadgetChain hollomPost (fan m)).bunkbedProb (gadgetPosts 6 (Fin 3) (Fin m)) (fun _ => 1 / 2)
        (.inl (.inr 0), false) (.inl (.inr 6), true) := by
  have hm' : (400 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) / 3 - 1 := by
    have : (1201 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  have hx : 0 < (fan m).termLaw Sum.inl (fun _ => 1 / 2) (alone 0) := by
    rw [termLaw_fan_alone_zero]
    positivity
  have h := le_surplus_termLaw_fan m
  have h400 := (mul_le_mul_of_nonneg_right hm' hx.le).trans h
  have hpos := (mul_pos (by norm_num : (0 : ℝ) < 400) hx).trans_le h400
  have hp : IsBias fun _ : Fin (m + 2) ⊕ Fin (m + 1) => (1 / 2 : ℝ) := fun _ => by norm_num
  have hlt := bunkbedProb_lt_of_gadget (fan m) hp hpos h400
  exact hlt

/-- The graph of the counterexample is connected. -/
theorem bunkbedGraph_connected (m : ℕ) : (bunkbedGraph m).Connected :=
  connected_openGraph_true (conn_gadgetChain_true (conn_fan_true m) (by decide))

/-- The edges of the graph are the edges of the chain of fans. -/
theorem exists_equiv_edgeSet_bunkbedGraph (m : ℕ) :
    ∃ g : Fin 6 × (Fin (m + 2) ⊕ Fin (m + 1)) ≃ (bunkbedGraph m).edgeSet,
      ∀ e v, v ∈ (edgeNetwork (bunkbedGraph m)).members (g e) ↔
        v ∈ (gadgetChain hollomPost (fan m)).members e :=
  exists_equiv_edgeSet (card_members_gadgetChain hollomPost (card_members_fan m))
    (members_gadgetChain_injective (card_members_fan m) (members_fan_injective m) (by decide))

/-- A bunk bed over a simple graph does not depend on the names of the vertices. -/
theorem bunkbedProb_edgeNetwork_map {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (A : SimpleGraph V) (f : V ≃ V') [Fintype A.edgeSet] [Fintype (A.map f).edgeSet]
    (T : Finset V) (c : ℝ) (u v : V) (i j : Bool) :
    (edgeNetwork (A.map f)).bunkbedProb (T.map f.toEmbedding) (fun _ => c)
        (f u, i) (f v, j) =
      (edgeNetwork A).bunkbedProb T (fun _ => c) (u, i) (v, j) := by
  refine bunkbedProb_relabel f (SimpleGraph.Iso.map f A).mapEdgeSet (fun e w => ?_)
    (fun w => by simp) (fun _ => c) u v i j
  rw [mem_ofBonds, mem_ofBonds]
  exact Sym2.mem_map.trans ⟨fun ⟨w', hw', h⟩ => f.injective h ▸ hw', fun h => ⟨w, h, rfl⟩⟩

/-- **The bunkbed inequality fails for the graph `bunkbedGraph m`**, for every `m ≥ 1201`. -/
theorem bunkbedProb_lt_bunkbedGraph {m : ℕ} (hm : 1201 ≤ m) [Fintype (bunkbedGraph m).edgeSet] :
    (edgeNetwork (bunkbedGraph m)).bunkbedProb (gadgetPosts 6 (Fin 3) (Fin m)) (fun _ => 1 / 2)
        (.inl (.inr 0), false) (.inl (.inr 6), false) <
      (edgeNetwork (bunkbedGraph m)).bunkbedProb (gadgetPosts 6 (Fin 3) (Fin m)) (fun _ => 1 / 2)
        (.inl (.inr 0), false) (.inl (.inr 6), true) := by
  obtain ⟨g, hg⟩ := exists_equiv_edgeSet_bunkbedGraph m
  have h := bunkbedProb_relabel (T := gadgetPosts 6 (Fin 3) (Fin m)) (Equiv.refl _) g hg
    (fun _ => Iff.rfl) (fun _ => 1 / 2) (.inl (.inr 0)) (.inl (.inr 6)) false
  have hlt := bunkbedProb_lt_gadgetChain_fan hm
  exact (h false).trans_lt (hlt.trans_eq (h true).symm)

/-- The number of the edges of the graph of the counterexample. -/
theorem card_edgeSet_bunkbedGraph (m : ℕ) [Fintype (bunkbedGraph m).edgeSet] :
    Fintype.card (bunkbedGraph m).edgeSet = 6 * (2 * m + 3) := by
  obtain ⟨g, -⟩ := exists_equiv_edgeSet_bunkbedGraph m
  rw [← Fintype.card_congr g]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  omega

/-- **The bunkbed conjecture is false.** There is a connected simple graph `G` with 7222 vertices
and 14442 edges, together with three posts and two vertices `u` and `v`, with the following
property. In the bunk bed over `G` let every edge of the two floors be open with probability
`1 / 2`, independently, and let the posts always be open. Then `u` is joined to `v` on its own floor
with a smaller probability than to `v` on the other floor. -/
theorem bunkbed_conjecture_false :
    ∃ (G : SimpleGraph (Fin 7222)) (_ : Fintype G.edgeSet) (T : Finset (Fin 7222))
      (u v : Fin 7222), G.Connected ∧ #G.edgeFinset = 14442 ∧ #T = 3 ∧
        (edgeNetwork G).bunkbedProb T (fun _ => 1 / 2) (u, false) (v, false) <
          (edgeNetwork G).bunkbedProb T (fun _ => 1 / 2) (u, false) (v, true) := by
  classical
  -- the counterexample with `1202` hidden vertices in every fan, and the vertices `0, …, 7221`
  have hV : Fintype.card ((Fin 3 ⊕ Fin 7) ⊕ Fin 6 × Fin 1202) = 7222 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let f := Fintype.equivFinOfCardEq hV
  refine ⟨(bunkbedGraph 1202).map f, inferInstance,
    (gadgetPosts 6 (Fin 3) (Fin 1202)).map f.toEmbedding, f (.inl (.inr 0)), f (.inl (.inr 6)),
    ?_, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Iso.map f _).connected_iff.1 (bunkbedGraph_connected _)
  · rw [SimpleGraph.edgeFinset_card,
      ← Fintype.card_congr (SimpleGraph.Iso.map f (bunkbedGraph 1202)).mapEdgeSet,
      card_edgeSet_bunkbedGraph]
  · rw [card_map, card_gadgetPosts, Fintype.card_fin]
  · rw [bunkbedProb_edgeNetwork_map, bunkbedProb_edgeNetwork_map]
    exact bunkbedProb_lt_bunkbedGraph (by norm_num)

end Percolation
