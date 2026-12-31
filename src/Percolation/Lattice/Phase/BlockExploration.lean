/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import Percolation.Sharpness.Exploration
public import Percolation.Network.ExplorationComparison

/-!
# Exploration of blocks in a finite network

Outline: `GUIDE.md` §12.15.

Let the vertices of a finite network contain disjoint blocks `Q i`, one for every site `i` of a
finite graph `A`, with targets `K i`, and let `o` be a vertex in `K r`. The hyperedges inside `Q r`
are open. Suppose that

* `o` is joined to `K i` inside `Q r ∪ Q i`, except with probability `ζ`, for every neighbour `i` of
  `r`;
* for all other neighbours `i`, `j`, whatever the biases outside `Q i ∪ Q j` are, `o` is joined to
  `K i` and not to `K j` with probability at most `η`.

Then `o` is joined to `K y` at least as often as independent site percolation of density `1 - δ`
on `A` joins `r` to `y`, where `δ = ζ + Δ η / ζ` and `Δ` bounds the degrees of `A`
(`Network.bernProb_openPath_le_hitEvent`).

The proof has no exploration process and no coupling. In the state `(S, B)` of
`bernProb_openPath_le_of_exploration` the blocks in `S` have been found good and those in `B` bad.
The possible values of the conditional probability are the conditional probabilities, given a
configuration `x` on the hyperedges inside the blocks of `S`, that `o` is joined to `K y` without
the blocks of `B`. The configuration `x` is admissible if it joins `o` to `K u` for every `u ∈ S`,
and if every further block `v ∉ B` next to `S` is reached with a conditional probability at least
`1 - ζ`. What has been seen in a bad block is forgotten, because the target avoids this block.

* `Network.reachIn G Q K o S i`: the event that `o` is joined to `K i` inside the blocks of `S`.
-/

@[expose] public section

open BernoulliCube Finset

/-! ### Connections inside a union of blocks -/

namespace Percolation.Network

variable {V E I : Type*}

/-- The event that `o` is joined to `K i` inside the union of the blocks `Q j`, `j ∈ S`. -/
def reachIn (G : Network V E) (Q K : I → Set V) (o : V) (S : Finset I) (i : I) :
    Set (E → Bool) :=
  {ω | G.inside (⋃ j ∈ S, Q j) ω ∈ G.hitEvent (K i) o}

section ReachIn

variable {G : Network V E} {Q K : I → Set V} {o : V} {S S' : Finset I} {i : I}

/-- Unfolding of `Network.reachIn`. -/
@[simp]
theorem mem_reachIn {ω : E → Bool} :
    ω ∈ G.reachIn Q K o S i ↔ G.inside (⋃ j ∈ S, Q j) ω ∈ G.hitEvent (K i) o :=
  Iff.rfl

variable (G Q K o i)

/-- The event `Network.reachIn` increases with the set of blocks. -/
theorem reachIn_mono (h : S ⊆ S') : G.reachIn Q K o S i ⊆ G.reachIn Q K o S' i := fun ω hω =>
  G.isUpperSet_hitEvent (K i) o
    (G.inside_mono_left (Set.biUnion_subset_biUnion_left fun _ hj => h hj) ω) hω

/-- A connection inside a union of blocks is a connection. -/
theorem reachIn_subset_hitEvent (S : Finset I) : G.reachIn Q K o S i ⊆ G.hitEvent (K i) o :=
  fun ω hω => G.isUpperSet_hitEvent (K i) o (G.inside_le _ ω) hω

/-- The event `Network.reachIn` reads only the hyperedges inside the union of the blocks. -/
theorem dependsOn_reachIn (S : Finset I) :
    DependsOn (· ∈ G.reachIn Q K o S i) {e | (G.members e : Set V) ⊆ ⋃ j ∈ S, Q j} :=
  fun _ _ h => congrArg (· ∈ G.hitEvent (K i) o) (G.dependsOn_inside _ h)

end ReachIn

variable [Fintype E]

/-! ### The conditional law given the hyperedges inside some blocks -/

section CondProb

variable (G : Network V E) (Q : I → Set V)

open Classical in
/-- The hyperedges inside the union of the blocks `Q j`, `j ∈ S`. -/
private noncomputable def blockEdges (S : Finset I) : Finset E :=
  {e | (G.members e : Set V) ⊆ ⋃ j ∈ S, Q j}

variable {G Q} {p : E → ℝ} {S S' : Finset I} {x z : E → Bool} {X Y : Set (E → Bool)}

private theorem mem_blockEdges {e : E} :
    e ∈ G.blockEdges Q S ↔ (G.members e : Set V) ⊆ ⋃ j ∈ S, Q j := by
  simp [blockEdges]

private theorem blockEdges_mono (h : S ⊆ S') : G.blockEdges Q S ⊆ G.blockEdges Q S' :=
  fun _ he => mem_blockEdges.2 <|
    (mem_blockEdges.1 he).trans (Set.biUnion_subset_biUnion_left fun _ hj => h hj)

/-- A hyperedge inside the blocks of `S` and inside the blocks of `S'` is inside the common
blocks. -/
private theorem mem_blockEdges_of_mem [DecidableEq I]
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) {e : E} (h : e ∈ G.blockEdges Q S)
    (h' : e ∈ G.blockEdges Q S') : e ∈ G.blockEdges Q (S ∩ S') := by
  refine mem_blockEdges.2 fun a ha => ?_
  obtain ⟨i, hi, hai⟩ := Set.mem_iUnion₂.1 (mem_blockEdges.1 h ha)
  obtain ⟨j, hj, haj⟩ := Set.mem_iUnion₂.1 (mem_blockEdges.1 h' ha)
  have hij : i = j := by_contra fun hne => Set.disjoint_left.1 (hQ hne) hai haj
  exact Set.mem_iUnion₂.2 ⟨i, mem_inter.2 ⟨hi, hij ▸ hj⟩, hai⟩

variable [DecidableEq E]

variable (G Q) in
/-- The conditional probability of `X` given the hyperedges inside the blocks of `S`, at `x`. -/
private noncomputable def condProb (p : E → ℝ) (S : Finset I) (x : E → Bool)
    (X : Set (E → Bool)) : ℝ :=
  condOn p (G.blockEdges Q S) (X.indicator 1) x

/-- The conditional probability as the probability of an event on the resampled hyperedges. -/
private theorem condProb_eq :
    G.condProb Q p S x X = bernProb p {y | (G.blockEdges Q S).piecewise x y ∈ X} :=
  rfl

private theorem condProb_nonneg (hp : IsBias p) : 0 ≤ G.condProb Q p S x X :=
  condProb_eq (X := X) ▸ bernProb_nonneg hp _

private theorem condProb_mono (hp : IsBias p) (h : X ⊆ Y) :
    G.condProb Q p S x X ≤ G.condProb Q p S x Y := by
  rw [condProb_eq, condProb_eq]
  exact bernProb_mono hp fun _ hy => h hy

/-- The tower property for the blocks of `S ⊆ S'`. -/
private theorem condProb_eq_bernExp (h : S ⊆ S') :
    G.condProb Q p S x X =
      bernExp p fun y => G.condProb Q p S' ((G.blockEdges Q S).piecewise x y) X :=
  condOn_eq_bernExp_condOn p (blockEdges_mono h) _ x

/-- The conditional probability of a connection inside the blocks of `T` does not change when the
hyperedges inside blocks outside `T` are revealed. -/
private theorem condProb_reachIn_congr [DecidableEq I]
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) {K : I → Set V} {o : V} {i : I}
    {T : Finset I} (h : S ⊆ S') (hT : S' ∩ T ⊆ S) (hz : ∀ e ∈ G.blockEdges Q S, z e = x e) :
    G.condProb Q p S' z (G.reachIn Q K o T i) = G.condProb Q p S x (G.reachIn Q K o T i) :=
  condOn_congr_of_dependsOn p (dependsOn_indicator_one (G.dependsOn_reachIn Q K o i T))
    (blockEdges_mono h) (fun _ he heT =>
      blockEdges_mono hT (mem_blockEdges_of_mem hQ he (mem_blockEdges.2 heT))) hz

/-- Resampling the hyperedges outside the blocks of `S` does not change a connection inside them. -/
private theorem piecewise_mem_reachIn {K : I → Set V} {o : V} {i : I} {y : E → Bool} :
    (G.blockEdges Q S).piecewise x y ∈ G.reachIn Q K o S i ↔ x ∈ G.reachIn Q K o S i :=
  Eq.to_iff <| G.dependsOn_reachIn Q K o i S fun _ he =>
    piecewise_eq_of_mem _ _ _ (mem_blockEdges.2 he)

end CondProb

variable [DecidableEq E]

/-! ### One step of the exploration -/

section Step

variable [DecidableEq I]

/-- The admissible configurations in the state `(S, B)`: `o` is joined to the targets of all blocks
of `S` inside these blocks, and every further block next to `S` that was not found bad is reached
with a conditional probability at least `1 - ζ`. -/
private structure Admissible (G : Network V E) (Q K : I → Set V) (A : SimpleGraph I) (p : E → ℝ)
    (o : V) (ζ : ℝ) (S B : Finset I) (x : E → Bool) : Prop where
  reach : ∀ u ∈ S, x ∈ G.reachIn Q K o S u
  next : ∀ v, v ∉ S → v ∉ B → (∃ u ∈ S, A.Adj u v) →
    1 - ζ ≤ G.condProb Q p S x (G.reachIn Q K o (insert v S) v)

/-- The event, for the resampled hyperedges `y`, that the block `v` is found good after the blocks
of `S` with the configuration `x`. -/
private def goodEvent (G : Network V E) (Q K : I → Set V) (A : SimpleGraph I) (p : E → ℝ)
    (o : V) (ζ : ℝ) (S B : Finset I) (x : E → Bool) (v : I) : Set (E → Bool) :=
  {y | (G.blockEdges Q S).piecewise x y ∈ G.reachIn Q K o (insert v S) v ∧
    ∀ w, w ∉ insert v S → w ∉ B → A.Adj v w →
      1 - ζ ≤ G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
        (G.reachIn Q K o (insert w (insert v S)) w)}

variable {G : Network V E} {Q K : I → Set V} {A : SimpleGraph I} {p : E → ℝ} {o : V}
  {ζ η : ℝ} {S B : Finset I} {x y : E → Bool} {v w : I}

/-- After a good block the configuration is admissible. -/
private theorem Admissible.of_mem_goodEvent (hx : Admissible G Q K A p o ζ S B x)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hp : IsBias p)
    (hy : y ∈ goodEvent G Q K A p o ζ S B x v) :
    Admissible G Q K A p o ζ (insert v S) B ((G.blockEdges Q S).piecewise x y) where
  reach u hu := by
    rcases mem_insert.1 hu with rfl | hu
    · exact hy.1
    · exact G.reachIn_mono Q K o u (subset_insert v S) (piecewise_mem_reachIn.2 (hx.reach u hu))
  next w hwS hwB := by
    rintro ⟨u, hu, huw⟩
    rcases mem_insert.1 hu with rfl | hu
    · exact hy.2 w hwS hwB huw
    obtain ⟨hwv, hwS⟩ := not_or.1 (mt mem_insert.2 hwS)
    have hT : insert v S ∩ insert w S ⊆ S := fun j hj => by
      simp only [mem_inter, mem_insert] at hj
      rcases hj with ⟨rfl | hj, rfl | hj'⟩
      exacts [absurd rfl hwv, hj', hj, hj]
    refine (hx.next w hwS hwB ⟨u, hu, huw⟩).trans ?_
    rw [← condProb_reachIn_congr hQ (subset_insert v S) hT fun e he =>
      piecewise_eq_of_mem _ x y he]
    exact condProb_mono hp
      (G.reachIn_mono Q K o w (insert_subset_insert w (subset_insert v S)))

/-- Given the hyperedges inside the blocks of `S`, it is unlikely that the block `v` is reached and
its neighbour `w` is not. The biases for the hypothesis are pinned to `x` inside the blocks of `S`
and vanish outside the blocks of `S`, `v` and `w`. -/
private theorem condProb_diff_le (hQ : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hG : ∀ e, (G.members e).Nonempty) (hp : IsBias p) (hvS : v ∉ S) (hwS : w ∉ S)
    (hvw : ∀ q : E → ℝ, IsBias q → (∀ e, (G.members e : Set V) ⊆ Q v ∪ Q w → q e = p e) →
      bernProb q (G.hitEvent (K v) o \ G.hitEvent (K w) o) ≤ η) (x : E → Bool) :
    G.condProb Q p S x (G.reachIn Q K o (insert v S) v \
      G.reachIn Q K o (insert w (insert v S)) w) ≤ η := by
  set T := insert w (insert v S)
  have hvT : insert v S ⊆ T := subset_insert w _
  have hST : G.blockEdges Q S ⊆ G.blockEdges Q T :=
    blockEdges_mono ((subset_insert v S).trans hvT)
  let q : E → ℝ := (G.blockEdges Q S).piecewise (fun e => bitInd (x e))
    ((G.blockEdges Q T).piecewise p 0)
  have hq : IsBias q := IsBias.piecewise_bitInd (fun e => by
    by_cases he : e ∈ G.blockEdges Q T <;> simp [he, hp e]) _ _
  have hqp : ∀ e, (G.members e : Set V) ⊆ Q v ∪ Q w → q e = p e := fun e he => by
    have heT : e ∈ G.blockEdges Q T := mem_blockEdges.2 <| he.trans <| Set.union_subset
      (Set.subset_biUnion_of_mem (u := Q) (hvT (mem_insert_self v S)))
      (Set.subset_biUnion_of_mem (u := Q) (mem_insert_self w _))
    have heS : e ∉ G.blockEdges Q S := fun heS => by
      obtain ⟨a, ha⟩ := hG e
      obtain ⟨j, hj, haj⟩ := Set.mem_iUnion₂.1 (mem_blockEdges.1 heS ha)
      rcases he ha with hav | haw
      · exact Set.disjoint_left.1 (hQ (ne_of_mem_of_not_mem hj hvS)) haj hav
      · exact Set.disjoint_left.1 (hQ (ne_of_mem_of_not_mem hj hwS)) haj haw
    simp [q, heT, heS]
  -- the event reads only hyperedges on which `q` is the conditional law
  have hread : DependsOn (· ∈ G.reachIn Q K o (insert v S) v \ G.reachIn Q K o T w)
      {e | (G.members e : Set V) ⊆ ⋃ j ∈ T, Q j} := fun ω ω' h =>
    congrArg₂ (· ∧ ¬·) (G.dependsOn_reachIn Q K o v _ fun e he =>
      h e (mem_blockEdges.1 (blockEdges_mono hvT (mem_blockEdges.2 he))))
      (G.dependsOn_reachIn Q K o w T h)
  have hlaw : G.condProb Q p S x (G.reachIn Q K o (insert v S) v \ G.reachIn Q K o T w) =
      bernProb q (G.reachIn Q K o (insert v S) v \ G.reachIn Q K o T w) := by
    refine (condOn_eq_bernExp_piecewise p _ _ x).trans
      (bernExp_congr_bias (dependsOn_indicator_one hread) fun e he => ?_)
    by_cases heS : e ∈ G.blockEdges Q S <;> simp [q, heS, mem_blockEdges.2 he]
  -- under `q` there are no open hyperedges outside the blocks of `T`
  have hout : bernProb q (G.reachIn Q K o (insert v S) v \ G.reachIn Q K o T w) =
      bernProb q (G.reachIn Q K o (insert v S) v \ G.hitEvent (K w) o) := by
    refine bernProb_congr_of_pinned fun ω h0 _ => and_congr_right fun _ => not_congr ?_
    have hω : G.inside (⋃ j ∈ T, Q j) ω = ω := funext fun e => by
      by_cases he : e ∈ G.blockEdges Q T
      · simp [inside, mem_blockEdges.1 he]
      · simp [inside, h0 e (by simp [q, he, mt (@hST e) he])]
    rw [mem_reachIn, hω]
  rw [hlaw, hout]
  exact (bernProb_mono hq (Set.sdiff_subset_sdiff_left (G.reachIn_subset_hitEvent Q K o v _))).trans
    (hvw q hq hqp)

/-- Markov's inequality: it is unlikely that the block `v` is reached and its neighbour `w` has a
conditional probability less than `1 - ζ` of being reached. -/
private theorem bernProb_reach_and_lt_le (hp : IsBias p) (hζ : 0 < ζ)
    (h : G.condProb Q p S x (G.reachIn Q K o (insert v S) v \
      G.reachIn Q K o (insert w (insert v S)) w) ≤ η) :
    bernProb p {y | (G.blockEdges Q S).piecewise x y ∈ G.reachIn Q K o (insert v S) v ∧
      G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
        (G.reachIn Q K o (insert w (insert v S)) w) < 1 - ζ} ≤ η / ζ := by
  rw [condProb_eq_bernExp (subset_insert v S)] at h
  refine le_trans (bernProb_mono hp ?_) <|
    (bernProb_le_bernExp_div hp (fun _ => condProb_nonneg hp) hζ).trans
      (div_le_div_of_nonneg_right h hζ.le)
  rintro y ⟨hv, hw⟩
  have hcompl : G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
      (G.reachIn Q K o (insert v S) v \ G.reachIn Q K o (insert w (insert v S)) w) =
        1 - G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
          (G.reachIn Q K o (insert w (insert v S)) w) := by
    rw [condProb_eq, condProb_eq, ← bernProb_compl]
    exact congrArg (bernProb p) (Set.ext fun t => and_iff_right (piecewise_mem_reachIn.2 hv))
  rw [Set.mem_ofPred_eq, hcompl]
  linarith

/-- A block next to `S` is found good with probability at least `1 - δ`. -/
private theorem le_bernProb_goodEvent [Fintype I] [DecidableRel A.Adj] (hp : IsBias p)
    (hζ : 0 < ζ) (hη : 0 ≤ η) {δ : ℝ} {Δ : ℕ} (hΔ : #{j | A.Adj v j} ≤ Δ)
    (hδ : ζ + Δ * (η / ζ) ≤ δ)
    (hv : 1 - ζ ≤ G.condProb Q p S x (G.reachIn Q K o (insert v S) v))
    (hw : ∀ w, w ∉ insert v S → A.Adj v w → G.condProb Q p S x
      (G.reachIn Q K o (insert v S) v \ G.reachIn Q K o (insert w (insert v S)) w) ≤ η) :
    1 - δ ≤ bernProb p (goodEvent G Q K A p o ζ S B x v) := by
  let N : Finset I := {w | A.Adj v w ∧ w ∉ insert v S}
  let F (w : I) : Set (E → Bool) :=
    {y | (G.blockEdges Q S).piecewise x y ∈ G.reachIn Q K o (insert v S) v ∧
      G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
        (G.reachIn Q K o (insert w (insert v S)) w) < 1 - ζ}
  have hN : #N ≤ Δ := (card_le_card fun w hw => by simp_all [N]).trans hΔ
  have hF : bernProb p (⋃ w ∈ N, F w) ≤ Δ * (η / ζ) := calc
    bernProb p (⋃ w ∈ N, F w) ≤ ∑ w ∈ N, bernProb p (F w) := bernProb_biUnion_le hp N F
    _ ≤ ∑ _w ∈ N, η / ζ := sum_le_sum fun w hwN => by
      obtain ⟨hvw, hwS⟩ := (mem_filter.1 hwN).2
      exact bernProb_reach_and_lt_le hp hζ (hw w hwS hvw)
    _ = #N * (η / ζ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Δ * (η / ζ) := by gcongr
  have hcover : {y | (G.blockEdges Q S).piecewise x y ∈ G.reachIn Q K o (insert v S) v} ⊆
      goodEvent G Q K A p o ζ S B x v ∪ ⋃ w ∈ N, F w := fun y hy => by
    by_contra hyn
    obtain ⟨hgood, hyF⟩ := not_or.1 hyn
    refine hgood ⟨hy, fun w hwS _ hvw => not_lt.1 fun hlt => hyF ?_⟩
    exact Set.mem_iUnion₂.2 ⟨w, mem_filter.2 ⟨mem_univ w, hvw, hwS⟩, hy, hlt⟩
  have hsum := (bernProb_mono hp hcover).trans (bernProb_union_le hp _ _)
  rw [← condProb_eq] at hsum
  linarith

/-- **One step.** A lower bound `a` after a good block `v` and a lower bound `b ≤ a` after a bad one
give the lower bound `(1 - δ) a + δ b`. -/
private theorem Admissible.le_condProb [Fintype I] (hx : Admissible G Q K A p o ζ S B x)
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hp : IsBias p) {δ a b : ℝ} {t : I}
    (hgood : 1 - δ ≤ bernProb p (goodEvent G Q K A p o ζ S B x v)) (hba : b ≤ a)
    (ha : ∀ z, Admissible G Q K A p o ζ (insert v S) B z →
      a ≤ G.condProb Q p (insert v S) z (G.reachIn Q K o Bᶜ t))
    (hb : ∀ z, Admissible G Q K A p o ζ S (insert v B) z →
      b ≤ G.condProb Q p S z (G.reachIn Q K o (insert v B)ᶜ t)) :
    (1 - δ) * a + (1 - (1 - δ)) * b ≤ G.condProb Q p S x (G.reachIn Q K o Bᶜ t) := by
  have hpt : ∀ y, b + (goodEvent G Q K A p o ζ S B x v).indicator (fun _ => a - b) y ≤
      G.condProb Q p (insert v S) ((G.blockEdges Q S).piecewise x y)
        (G.reachIn Q K o Bᶜ t) := fun y => by
    by_cases hy : y ∈ goodEvent G Q K A p o ζ S B x v
    · rw [Set.indicator_of_mem hy, add_sub_cancel]
      exact ha _ (hx.of_mem_goodEvent hQ hp hy)
    -- what was seen in a bad block is forgotten
    have hT : insert v S ∩ (insert v B)ᶜ ⊆ S := fun j hj => by
      simp only [mem_inter, mem_insert, mem_compl, not_or] at hj
      exact hj.1.resolve_left hj.2.1
    rw [Set.indicator_of_notMem hy, add_zero]
    refine (hb x ⟨hx.reach, fun w hwS hwB => hx.next w hwS (mt mem_insert_of_mem hwB)⟩).trans ?_
    rw [← condProb_reachIn_congr hQ (subset_insert v S) hT fun e he =>
      piecewise_eq_of_mem _ x y he]
    exact condProb_mono hp (G.reachIn_mono Q K o t (compl_subset_compl.2 (subset_insert v B)))
  calc (1 - δ) * a + (1 - (1 - δ)) * b = b + (a - b) * (1 - δ) := by ring
    _ ≤ b + (a - b) * bernProb p (goodEvent G Q K A p o ζ S B x v) := by
      have := sub_nonneg.2 hba
      gcongr
    _ = bernExp p fun y =>
        b + (goodEvent G Q K A p o ζ S B x v).indicator (fun _ => a - b) y := by
      rw [bernExp_add, bernExp_const, bernExp_indicator_const]
    _ ≤ _ := bernExp_mono hp hpt
    _ = _ := (condProb_eq_bernExp (subset_insert v S)).symm

end Step

/-! ### Comparison with site percolation -/

variable [Fintype I] [DecidableEq I]

/-- **Exploration of blocks.** The vertex `o` is joined to the target `K y` with at least the
probability that independent site percolation of density `1 - δ` on the graph `A` of the blocks
joins the block `r` of `o` to the block `y`. See the module docstring. -/
theorem bernProb_openPath_le_hitEvent (G : Network V E) {Q K : I → Set V}
    (hQ : Pairwise fun i j => Disjoint (Q i) (Q j)) (hG : ∀ e, (G.members e).Nonempty)
    {A : SimpleGraph I} [DecidableRel A.Adj] {Δ : ℕ} (hΔ : ∀ i, #{j | A.Adj i j} ≤ Δ)
    {p : E → ℝ} (hp : IsBias p) {o : V} {r : I} (ho : o ∈ K r)
    (hr : ∀ e, (G.members e : Set V) ⊆ Q r → p e = 1) {ζ η δ : ℝ} (hζ : 0 < ζ)
    (hη : 0 ≤ η) (hδ : ζ + Δ * (η / ζ) ≤ δ) (hδ₁ : δ ≤ 1)
    (hstart : ∀ i, A.Adj r i → 1 - ζ ≤ bernProb p (G.reachIn Q K o {r, i} i))
    (hstep : ∀ i j, A.Adj i j → i ≠ r → j ≠ r → ∀ q : E → ℝ, IsBias q →
      (∀ e, (G.members e : Set V) ⊆ Q i ∪ Q j → q e = p e) →
        bernProb q (G.hitEvent (K i) o \ G.hitEvent (K j) o) ≤ η) (y : I) :
    bernProb (fun _ => 1 - δ) (openPath A r y) ≤ bernProb p (G.hitEvent (K y) o) := by
  have hδ₀ : 0 ≤ δ := le_trans (by positivity) hδ
  -- the hyperedges inside `Q r` are open, so the first state is the law itself
  have hlaw : ∀ X, G.condProb Q p {r} (fun _ => true) X = bernProb p X := fun X => by
    rw [condProb_eq]
    refine bernProb_congr_of_pinned fun ω _ h1 => ?_
    have hω : (G.blockEdges Q {r}).piecewise (fun _ => true) ω = ω := funext fun e => by
      by_cases he : e ∈ G.blockEdges Q {r}
      · simp [he, h1 e (hr e (by simpa using mem_blockEdges.1 he))]
      · simp [he]
    rw [Set.mem_ofPred_eq, hω]
  have hfirst : Admissible G Q K A p o ζ {r} ∅ fun _ => true := by
    refine ⟨fun u hu => ?_, fun v _ _ hv => ?_⟩
    · obtain rfl := mem_singleton.1 hu
      exact ⟨o, ho, (G.conn _).refl' o⟩
    · obtain ⟨u, hu, huv⟩ := hv
      obtain rfl := mem_singleton.1 hu
      rw [hlaw, pair_comm]
      exact hstart v huv
  refine (bernProb_openPath_le_of_exploration (A := A) (fun _ => ⟨by linarith, by linarith⟩) r y
    (P := fun S B => {t | ∃ x, Admissible G Q K A p o ζ S B x ∧
      t = G.condProb Q p S x (G.reachIn Q K o Bᶜ y)}) ?_ ?_ ?_ ⟨_, hfirst, rfl⟩).trans ?_
  · rintro S B _ ⟨x, -, rfl⟩
    exact condProb_nonneg hp
  · rintro S B hSB hy _ ⟨x, hx, rfl⟩
    rw [condProb_eq, ← bernProb_univ p]
    refine bernProb_mono hp fun ω _ => G.reachIn_mono Q K o y ?_
      (piecewise_mem_reachIn.2 (hx.reach y hy))
    exact subset_compl_iff_disjoint_right.2 hSB
  · rintro S B hrS - v hvS hvB hv a b hba ha hb _ ⟨x, hx, rfl⟩
    refine hx.le_condProb hQ hp (le_bernProb_goodEvent hp hζ hη (hΔ v) hδ (hx.next v hvS hvB hv)
      fun w hwS hvw => ?_) hba (fun z hz => ha _ ⟨z, hz, rfl⟩) fun z hz => hb _ ⟨z, hz, rfl⟩
    have hwS := mt mem_insert_of_mem hwS
    exact condProb_diff_le hQ hG hp hvS hwS
      (hstep v w hvw (ne_of_mem_of_not_mem hrS hvS).symm (ne_of_mem_of_not_mem hrS hwS).symm) x
  · rw [hlaw]
    exact bernProb_mono hp (G.reachIn_subset_hitEvent Q K o y _)

end Percolation.Network
