/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.LinearCombination
public import Percolation.Tools.Combinatorics.MinimalCutset
public import Percolation.Tools.Combinatorics.SimpleChain
public import Percolation.Tools.Probability.ChainUnionBound

/-!
# The Peierls argument in a square

Outline: `GUIDE.md` §12.9.

The square `[0, a]²` of the quadrant `ℕ × ℕ`, with its nearest-neighbour edges, has the opposite
corners `(0, 0)` and `(a, a)`; let `(a, b)` be a site of its right side. The two arcs of the
boundary from `(0, 0)` to `(a, b)` are far apart except near their ends. By
`SimpleGraph.exists_vertex_chain_of_forall_walk` a set of sites that separates `(0, 0)` from
`(a, b)` contains a chain from the lower to the upper arc with steps to one of the eight surrounding
sites. The union bound over these chains (`measureReal_exists_chain_le`) gives the estimate, without
planar duality.

* `Lattice.exists_surround_chain`: the chain.
* `Lattice.one_sub_le_measureReal_exists_walk_square`: if every set `T` of sites is bad with
  probability at most `δ ^ #T`, some walk from `(0, 0)` to `(a, b)` in the square avoids the bad
  sites with probability at least `1 - 3 δ / (1 - 8 δ) ^ 2`. The bad sites need not be independent.
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {a b : ℕ}

/-! ### The square and its unit cells -/

/-- The nearest-neighbour graph of the square `[0, a]²` in `ℕ × ℕ`; the other sites are isolated. -/
def squareGraph (a : ℕ) : SimpleGraph (ℕ × ℕ) where
  Adj u v := u ≤ (a, a) ∧ v ≤ (a, a) ∧
    ((v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) ∨ (u = (v.1 + 1, v.2) ∨ u = (v.1, v.2 + 1)))
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun u ⟨_, _, h⟩ => by simp [Prod.ext_iff] at h⟩

/-- Horizontal edges of the square. -/
theorem squareGraph_adj_right {s t : ℕ} (hs : s < a) (ht : t ≤ a) :
    (squareGraph a).Adj (s, t) (s + 1, t) :=
  ⟨⟨hs.le, ht⟩, ⟨hs, ht⟩, .inl (.inl rfl)⟩

/-- Vertical edges of the square. -/
theorem squareGraph_adj_up {s t : ℕ} (hs : s ≤ a) (ht : t < a) :
    (squareGraph a).Adj (s, t) (s, t + 1) :=
  ⟨⟨hs, ht.le⟩, ⟨hs, ht⟩, .inl (.inr rfl)⟩

/-- A walk that starts in the square stays in it. -/
theorem le_of_mem_support_squareGraph {u v z : ℕ × ℕ} (hv : v ≤ (a, a))
    (w : (squareGraph a).Walk u v) (hz : z ∈ w.support) : z ≤ (a, a) := by
  rcases Walk.mem_support_iff_exists_mem_edges.1 hz with rfl | ⟨e, he, hze⟩
  · exact hv
  · have := w.edges_subset_edgeSet he
    induction e with | _ x y => ?_
    rcases Sym2.mem_iff.1 hze with rfl | rfl
    exacts [this.1, this.2.1]

/-- The unit cells of the square, as closed walks. -/
def cell (q : Fin a × Fin a) :
    (squareGraph a).Walk ((q.1 : ℕ), (q.2 : ℕ)) ((q.1 : ℕ), (q.2 : ℕ)) :=
  .cons (squareGraph_adj_right q.1.isLt q.2.isLt.le) <|
    .cons (squareGraph_adj_up q.1.isLt q.2.isLt) <|
    .cons (squareGraph_adj_right q.1.isLt q.2.isLt).symm <|
    .cons (squareGraph_adj_up q.1.isLt.le q.2.isLt).symm .nil

/-- The corners of a unit cell. -/
theorem le_of_mem_support_cell {q : Fin a × Fin a} {z : ℕ × ℕ} (hz : z ∈ (cell q).support) :
    (q.1 ≤ z.1 ∧ z.1 ≤ q.1 + 1) ∧ q.2 ≤ z.2 ∧ z.2 ≤ q.2 + 1 := by
  simp only [cell, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp

/-- An edge function modulo 2 that sums to zero along every unit cell is a gradient. -/
theorem exists_potential_square {f : Sym2 (ℕ × ℕ) → ZMod 2}
    (hf : ∀ q : Fin a × Fin a, ((cell q).edges.map f).sum = 0) :
    ∃ g : ℕ × ℕ → ZMod 2, ∀ u v, (squareGraph a).Adj u v → f s(u, v) = g u + g v := by
  let g : ℕ × ℕ → ZMod 2 := fun u =>
    ∑ i ∈ range u.1, f s((i, 0), (i + 1, 0)) + ∑ j ∈ range u.2, f s((u.1, j), (u.1, j + 1))
  have up : ∀ s t, f s((s, t), (s, t + 1)) = g (s, t) + g (s, t + 1) := fun s t => by
    have : g (s, t + 1) = g (s, t) + f s((s, t), (s, t + 1)) := by
      simp only [g]
      rw [sum_range_succ _ t, add_assoc]
    rw [this, CharTwo.add_cancel_left]
  have right : ∀ s < a, ∀ t ≤ a, f s((s, t), (s + 1, t)) = g (s, t) + g (s + 1, t) := by
    intro s hs t
    induction t with
    | zero =>
      intro _
      simp only [g, range_zero, sum_empty, add_zero]
      rw [sum_range_succ, CharTwo.add_cancel_left]
    | succ t ih =>
      intro ht
      have h := hf (⟨s, hs⟩, ⟨t, ht⟩)
      simp only [cell, Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] at h
      rw [ih (by omega), up (s + 1) t, Sym2.eq_swap (a := (s + 1, t + 1)),
        Sym2.eq_swap (a := (s, t + 1)) (b := (s, t)), up s t] at h
      linear_combination h - CharTwo.add_self_eq_zero (g (s, t)) -
        CharTwo.add_self_eq_zero (g (s + 1, t)) - CharTwo.add_self_eq_zero (g (s, t + 1)) -
        CharTwo.add_self_eq_zero (g (s + 1, t + 1))
  refine ⟨g, ?_⟩
  rintro ⟨s, t⟩ ⟨s', t'⟩ ⟨⟨hs, ht⟩, ⟨hs', ht'⟩, (h | h) | (h | h)⟩ <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact right _ hs' _ ht
  · exact up _ _
  · rw [Sym2.eq_swap, add_comm (g _)]
    exact right _ hs _ ht
  · rw [Sym2.eq_swap, add_comm (g _)]
    exact up _ _

/-- A horizontal segment of the square as a walk. -/
theorem exists_walk_row {s s' t : ℕ} (hs : s ≤ s') (hs' : s' ≤ a) (ht : t ≤ a) :
    ∃ w : (squareGraph a).Walk (s, t) (s', t), ∀ z ∈ w.support, z.2 = t ∧ z.1 ≤ s' := by
  induction s', hs using Nat.le_induction with
  | base => exact ⟨.nil, by simp⟩
  | succ s' hs ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    refine ⟨w.concat (squareGraph_adj_right (by omega) ht), fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    exacts [⟨(hw z hz).1, (hw z hz).2.trans (by omega)⟩, ⟨rfl, le_rfl⟩]

/-- A vertical segment of the square as a walk. -/
theorem exists_walk_column {s t t' : ℕ} (hs : s ≤ a) (ht : t ≤ t') (ht' : t' ≤ a) :
    ∃ w : (squareGraph a).Walk (s, t) (s, t'), ∀ z ∈ w.support, z.1 = s ∧ t ≤ z.2 ∧ z.2 ≤ t' := by
  induction t', ht using Nat.le_induction with
  | base => exact ⟨.nil, by simp⟩
  | succ t' ht ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    refine ⟨w.concat (squareGraph_adj_up hs (by omega)), fun z hz => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    exacts [⟨(hw z hz).1, (hw z hz).2.1, (hw z hz).2.2.trans (by omega)⟩,
      ⟨rfl, ht.trans t'.le_succ, le_rfl⟩]

/-- The at most eight sites around `u`. -/
def surround (u : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Icc (u.1 - 1) (u.1 + 1) ×ˢ Icc (u.2 - 1) (u.2 + 1)).erase u

/-- The sites around `u` are those at sup distance one. -/
theorem mem_surround {u v : ℕ × ℕ} : v ∈ surround u ↔
    v ≠ u ∧ (u.1 ≤ v.1 + 1 ∧ v.1 ≤ u.1 + 1) ∧ u.2 ≤ v.2 + 1 ∧ v.2 ≤ u.2 + 1 := by
  simp [surround, tsub_le_iff_right]

/-- There are at most eight sites around a site. -/
theorem card_surround_le (u : ℕ × ℕ) : #(surround u) ≤ 8 := by
  rw [surround, card_erase_of_mem (by simp), card_product, Nat.card_Icc, Nat.card_Icc]
  have h : ∀ n : ℕ, n + 1 + 1 - (n - 1) ≤ 3 := fun n => by omega
  exact Nat.sub_le_sub_right (Nat.mul_le_mul (h u.1) (h u.2)) 1

/-- **The chain across a square.** Let `b ≤ a`, and let `S` meet every walk from `(0, 0)` to
`(a, b)` in the square `[0, a]²`. Then `S` contains a chain with steps to a surrounding site from
the lower arc of the boundary between `(0, 0)` and `(a, b)` to the upper arc. -/
theorem exists_surround_chain (hb : b ≤ a) {S : Set (ℕ × ℕ)}
    (hS : ∀ w : (squareGraph a).Walk (0, 0) (a, b), ∃ v ∈ w.support, v ∈ S) :
    ∃ u v : ℕ × ℕ, (u.2 = 0 ∧ u.1 ≤ a ∨ u.1 = a ∧ u.2 ≤ b) ∧
      (v.1 = 0 ∨ v.2 = a ∨ v.1 = a ∧ b ≤ v.2) ∧ u ∈ S ∧
      Relation.ReflTransGen (fun u v => v ∈ surround u ∧ v ≤ (a, a) ∧ v ∈ S) u v := by
  obtain ⟨w₁, h₁⟩ := exists_walk_row a.zero_le le_rfl a.zero_le
  obtain ⟨w₂, h₂⟩ := exists_walk_column le_rfl b.zero_le hb
  obtain ⟨w₃, h₃⟩ := exists_walk_column a.zero_le a.zero_le le_rfl
  obtain ⟨w₄, h₄⟩ := exists_walk_row a.zero_le le_rfl le_rfl
  obtain ⟨w₅, h₅⟩ := exists_walk_column le_rfl hb le_rfl
  obtain ⟨u, hu, v, hv, huS, h⟩ := exists_vertex_chain_of_forall_walk (cell (a := a))
    (γ₁ := w₁.append w₂) (γ₂ := (w₃.append w₄).append w₅.reverse) (fun f hf => by
      obtain ⟨g, hg⟩ := exists_potential_square hf
      rw [Walk.sum_map_edges hg, Walk.sum_map_edges hg]) hS
  refine ⟨u, v, ?_, ?_, huS, ?_⟩
  · rcases (Walk.mem_support_append_iff _ _).1 hu with hu | hu
    exacts [.inl (h₁ u hu), .inr ⟨(h₂ u hu).1, (h₂ u hu).2.2⟩]
  · rcases (Walk.mem_support_append_iff _ _).1 hv with hv | hv
    · rcases (Walk.mem_support_append_iff _ _).1 hv with hv | hv
      exacts [.inl (h₃ v hv).1, .inr (.inl (h₄ v hv).1)]
    · rw [Walk.support_reverse, List.mem_reverse] at hv
      exact .inr (.inr ⟨(h₅ v hv).1, (h₅ v hv).2.1⟩)
  · clear hv
    induction h with
    | refl => exact .refl
    | @tail z z' _ h ih =>
      obtain ⟨-, hz'S, q, hz, hz'⟩ := h
      rcases eq_or_ne z' z with rfl | hne
      · exact ih
      have h₁ := le_of_mem_support_cell hz
      have h₂ := le_of_mem_support_cell hz'
      have := q.1.isLt
      have := q.2.isLt
      exact ih.tail ⟨mem_surround.2 ⟨hne, by omega, by omega⟩, ⟨by simp only; omega,
        by simp only; omega⟩, hz'S⟩

/-! ### The ends of a chain -/

/-- A chain of steps to surrounding sites with `j` steps has ends at sup distance at most `j`. -/
theorem dist_le_length_of_isChain {u v : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hl : (u :: l).IsChain (fun v w => w ∈ surround v)) (hv : v ∈ (u :: l).getLast?) :
    (u.1 ≤ v.1 + l.length ∧ v.1 ≤ u.1 + l.length) ∧
      u.2 ≤ v.2 + l.length ∧ v.2 ≤ u.2 + l.length := by
  induction l generalizing u with
  | nil =>
    obtain rfl : u = v := by simpa using hv
    simp
  | cons z l ih =>
    obtain ⟨huz, hl⟩ := List.isChain_cons_cons.1 hl
    have := ih hl (by rwa [List.getLast?_cons_cons] at hv)
    have := (mem_surround.1 huz).2
    rw [List.length_cons]
    omega

/-- The sites of the lower arc that can be the start of a chain of `j` steps to the upper arc: they
lie within distance `j` of `(0, 0)`, of `(a, 0)` on the lower side, or of `(a, b)` on the right
side. -/
def starts (a b j : ℕ) : Finset (ℕ × ℕ) :=
  (range (j + 1)).image (fun i => (i, 0)) ∪ (range (j + 1)).image (fun i => (a - i, 0)) ∪
    (range (j + 1)).image fun i => (a, b - i)

/-- There are at most `3 (j + 1)` possible starts of a chain with `j` steps. -/
theorem card_starts_le (a b j : ℕ) : #(starts a b j) ≤ 3 * (j + 1) := by
  have h : ∀ f : ℕ → ℕ × ℕ, #((range (j + 1)).image f) ≤ j + 1 := fun f =>
    card_image_le.trans (card_range _).le
  refine (card_union_le _ _).trans ?_
  have := card_union_le ((range (j + 1)).image fun i => (i, 0))
    ((range (j + 1)).image fun i => (a - i, 0))
  have := h fun i => (i, 0)
  have := h fun i => (a - i, 0)
  have := h fun i => (a, b - i)
  omega

/-- A chain of `j` steps from the lower to the upper arc starts in `starts a b j`. -/
theorem mem_starts (hb : b ≤ a) {j : ℕ} {u v : ℕ × ℕ} (hu : u.2 = 0 ∧ u.1 ≤ a ∨ u.1 = a ∧ u.2 ≤ b)
    (hv : v.1 = 0 ∨ v.2 = a ∨ v.1 = a ∧ b ≤ v.2)
    (h : (u.1 ≤ v.1 + j ∧ v.1 ≤ u.1 + j) ∧ u.2 ≤ v.2 + j ∧ v.2 ≤ u.2 + j) : u ∈ starts a b j := by
  obtain ⟨s, t⟩ := u
  simp only [starts, mem_union, mem_image, mem_range, Prod.mk.injEq, or_assoc]
  dsimp only at hu h
  rcases hu with ⟨rfl, hs⟩ | ⟨rfl, ht⟩
  · by_cases hsj : s ≤ j
    · exact .inl ⟨s, by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨a - s, by omega, by omega, rfl⟩)
  · exact .inr (.inr ⟨b - t, by omega, rfl, by omega⟩)

/-! ### The estimate -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ}

/-- **The Peierls estimate in a square.** Let `b ≤ a`, and let every set `T` of sites of the square
`[0, a]²` be bad with probability at most `δ ^ #T`, where `8 δ < 1`. With probability at least
`1 - 3 δ / (1 - 8 δ) ^ 2` some walk from `(0, 0)` to `(a, b)` in the square avoids the bad sites. -/
theorem one_sub_le_measureReal_exists_walk_square (hb : b ≤ a) (hδ₀ : 0 ≤ δ) (hδ : 8 * δ < 1)
    {Z : ℕ × ℕ → Set Ω} (h : ∀ T ⊆ Iic (a, a), μ.real (⋂ v ∈ T, Z v) ≤ δ ^ #T) :
    1 - 3 * δ / (1 - 8 * δ) ^ 2 ≤
      μ.real {ω | ∃ w : (squareGraph a).Walk (0, 0) (a, b), ∀ v ∈ w.support, ω ∉ Z v} := by
  set A := {ω | ∃ w : (squareGraph a).Walk (0, 0) (a, b), ∀ v ∈ w.support, ω ∉ Z v} with hA
  let E : ℕ → ℕ × ℕ → Set Ω := fun j u => {ω | ∃ l, (u :: l).Nodup ∧
    (u :: l).IsChain (fun v w => w ∈ surround v) ∧ l.length = j ∧
      ∀ v ∈ u :: l, v ∈ Iic (a, a) ∧ ω ∈ Z v}
  have hE : ∀ j u, μ.real (E j u) ≤ 8 ^ j * δ ^ (j + 1) := fun j u =>
    mod_cast measureReal_exists_chain_le card_surround_le hδ₀ h j u
  have hsub : Aᶜ ⊆ ⋃ j ∈ range #(Iic (a, a)), ⋃ u ∈ starts a b j, E j u := by
    intro ω hω
    obtain ⟨u, v, hu, hv, huS, huv⟩ := exists_surround_chain hb (S := {v | ω ∈ Z v}) fun w => by
      by_contra! hw
      exact hω ⟨w, hw⟩
    obtain ⟨l, hn, hc, hlast⟩ := exists_nodup_isChain_of_reflTransGen huv
    have hmem : ∀ z ∈ u :: l, z ∈ Iic (a, a) ∧ ω ∈ Z z := by
      have huB : u ∈ Iic (a, a) := mem_Iic.2 ⟨by simp only; omega, by simp only; omega⟩
      clear hn hlast huv hu
      induction l generalizing u with
      | nil => simpa using ⟨mem_Iic.1 huB, huS⟩
      | cons z l ih =>
        obtain ⟨⟨-, hz, hzS⟩, hl⟩ := List.isChain_cons_cons.1 hc
        exact List.forall_mem_cons.2 ⟨⟨huB, huS⟩, ih z hzS hl (mem_Iic.2 hz)⟩
    have hc' := hc.imp fun _ _ h => h.1
    have hcard : l.length < #(Iic (a, a)) := by
      have := card_le_card (s := (u :: l).toFinset) (t := Iic (a, a)) fun z hz =>
        (hmem z (List.mem_toFinset.1 hz)).1
      rwa [List.toFinset_card_of_nodup hn, List.length_cons, Nat.succ_le_iff] at this
    exact Set.mem_iUnion₂.2 ⟨l.length, mem_range.2 hcard, Set.mem_iUnion₂.2
      ⟨u, mem_starts hb hu hv (dist_le_length_of_isChain hc' hlast), l, hn, hc', rfl, hmem⟩⟩
  have hsum := hasSum_choose_mul_geometric_of_norm_lt_one 1
    (r := 8 * δ) (by rwa [Real.norm_of_nonneg (by positivity)])
  have hbad : μ.real Aᶜ ≤ 3 * δ / (1 - 8 * δ) ^ 2 :=
    calc μ.real Aᶜ ≤ ∑ j ∈ range #(Iic (a, a)), ∑ u ∈ starts a b j, μ.real (E j u) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans <|
            (measureReal_biUnion_finset_le _ _).trans <|
              sum_le_sum fun j _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ range #(Iic (a, a)), 3 * δ * ((j + 1).choose 1 * (8 * δ) ^ j) := by
          refine sum_le_sum fun j _ => (sum_le_sum fun u _ => hE j u).trans ?_
          rw [sum_const, nsmul_eq_mul, Nat.choose_one_right]
          refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_starts_le a b j))
            (by positivity)).trans_eq ?_
          push_cast
          ring
      _ ≤ 3 * δ * (1 / (1 - 8 * δ) ^ 2) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_le_hasSum _ (fun j _ => by positivity) hsum) (by positivity)
      _ = 3 * δ / (1 - 8 * δ) ^ 2 := by ring
  have hone : 1 ≤ μ.real A + μ.real Aᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self A]
    exact measureReal_union_le _ _
  linarith

end Percolation.Lattice
