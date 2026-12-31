/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Layers.Rooted

/-!
# Two potentials for the cluster of a set in a rooted network

Let `Γ` be a finite graph with a contact to the root at every vertex (`rootedNetwork`). Explore the
cluster of a set `U` in the network without a set `A`, edge by edge. For a nonnegative function `H`
on the vertices let `boundarySum Γ A H U` be the sum of `H z` over the edges `{x, z}` with `x ∈ U`
and `z ∉ U ∪ A`; for `H = 1` this is the number of these edges.

Let `β = 1 - r + r q`. The potential `g ^ #U * β ^ (boundary edges) * M` with
`M = 1` for `c ∈ U` and `M = (r q / β) * boundarySum H` otherwise is compared with the probability
that `c` lies in the cluster of `U` and the root does not.

* `missMean_le_potential`: an upper bound, if `H` is a supersolution of
  `H z = 1_{z = c} + (r q / β) ∑_{z' ∼ z} H z'` and `q` is not too small.
* `potential_le_missMean`: a lower bound for clusters with fewer than `K` vertices, if `H` is a
  subsolution and `q` is not too large.

Both bounds have an error `g ^ K`, because the exploration stops when `U` has `K` vertices. The
proofs are inductions along the exploration: a closed edge lowers the number of boundary edges, and
an open edge `{x, z}` replaces `U` by `U ∪ {z}`.
-/

@[expose] public section

open Finset

namespace Percolation

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Sums over the boundary edges -/

open Classical in
/-- The neighbors `z ∉ U ∪ A` of the vertex `x`. -/
noncomputable def outer (Γ : SimpleGraph W) (A U : Finset W) (x : W) : Finset W :=
  {z | z ∉ U ∧ z ∉ A ∧ Γ.Adj x z}

/-- Membership in `outer`. -/
@[simp]
theorem mem_outer {Γ : SimpleGraph W} {A U : Finset W} {x z : W} :
    z ∈ outer Γ A U x ↔ z ∉ U ∧ z ∉ A ∧ Γ.Adj x z := by
  classical
  rw [outer, mem_filter_univ]

/-- The sum of `w z` over the edges `{x, z}` of `Γ` with `x ∈ U` and `z ∉ U ∪ A`. -/
noncomputable def boundarySum {M : Type*} [AddCommMonoid M] (Γ : SimpleGraph W) (A : Finset W)
    (w : W → M) (U : Finset W) : M :=
  ∑ x ∈ U, ∑ z ∈ outer Γ A U x, w z

section Boundary

variable {M : Type*} [AddCommMonoid M] {Γ Γ₀ : SimpleGraph W} {A U : Finset W} {w : W → M}

/-- Unfolding of `boundarySum`. -/
theorem boundarySum_def : boundarySum Γ A w U = ∑ x ∈ U, ∑ z ∈ outer Γ A U x, w z :=
  rfl

/-- **A boundary edge is deleted.** -/
theorem boundarySum_deleteEdges {x z : W} (hx : x ∈ U) (hzU : z ∉ U) (hzA : z ∉ A)
    (h : Γ.Adj x z) :
    boundarySum (Γ.deleteEdges {s(x, z)}) A w U + w z = boundarySum Γ A w U := by
  have hne : ∀ y ∈ U, y ≠ x → outer (Γ.deleteEdges {s(x, z)}) A U y = outer Γ A U y :=
    fun y hy hyx => by
      ext t
      have : s(y, t) ≠ s(x, z) := fun h' => by
        rcases Sym2.eq_iff.1 h' with h' | h'
        exacts [hyx h'.1, hzU (h'.1 ▸ hy)]
      rw [mem_outer, mem_outer, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      tauto
  have hset : outer Γ A U x = insert z (outer (Γ.deleteEdges {s(x, z)}) A U x) := by
    ext t
    rw [mem_insert, mem_outer, mem_outer, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    rcases eq_or_ne t z with rfl | htz
    · simp [hzU, hzA, h]
    · have : s(x, t) ≠ s(x, z) := fun h' => by
        rcases Sym2.eq_iff.1 h' with h' | h'
        exacts [htz h'.2, htz (h'.2.trans h'.1)]
      tauto
  have hone : ∑ t ∈ outer (Γ.deleteEdges {s(x, z)}) A U x, w t + w z =
      ∑ t ∈ outer Γ A U x, w t := by
    rw [hset, sum_insert (by simp), add_comm]
  rw [boundarySum_def, boundarySum_def, ← add_sum_erase U _ hx, ← add_sum_erase U _ hx, ← hone,
    add_right_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun y hy => ?_)
  rw [hne y (mem_of_mem_erase hy) (ne_of_mem_erase hy)]

/-- **A boundary edge is opened.** Let `{x, z}` be a boundary edge of `U` in `Γ`, and let all edges
of `Γ₀` between vertices outside `U` belong to `Γ`. After `{x, z}` has been deleted and `z` has been
added to `U`, all edges between `U` and `z` are lost, and the edges of `Γ₀` from `z` to vertices
outside `U ∪ A` are new. -/
theorem boundarySum_insert (hle : Γ ≤ Γ₀) (hout : ∀ y ∉ U, ∀ t ∉ U, Γ₀.Adj y t → Γ.Adj y t)
    {x z : W} (hx : x ∈ U) (hzU : z ∉ U) (hzA : z ∉ A) (h : Γ.Adj x z) :
    ∃ k, 1 ≤ k ∧ k ≤ #U ∧ ∀ {M : Type*} [AddCommMonoid M] (w : W → M),
      boundarySum (Γ.deleteEdges {s(x, z)}) A w (insert z U) + k • w z =
        boundarySum Γ A w U + ∑ t ∈ outer Γ₀ A U z, w t := by
  classical
  refine ⟨#{y ∈ U | Γ.Adj y z}, card_pos.2 ⟨x, by simp [hx, h]⟩, card_filter_le _ _, ?_⟩
  intro M _ w
  have hold : ∀ y ∈ U, ∑ t ∈ outer (Γ.deleteEdges {s(x, z)}) A (insert z U) y, w t +
      (if Γ.Adj y z then w z else 0) = ∑ t ∈ outer Γ A U y, w t := fun y hy => by
    have hyz : y ≠ z := fun h' => hzU (h' ▸ hy)
    have hset : outer (Γ.deleteEdges {s(x, z)}) A (insert z U) y = (outer Γ A U y).erase z := by
      ext t
      rw [mem_erase, mem_outer, mem_outer, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        mem_insert]
      rcases eq_or_ne t z with rfl | htz
      · simp
      · have : s(y, t) ≠ s(x, z) := fun h' => by
          rcases Sym2.eq_iff.1 h' with h' | h'
          exacts [htz h'.2, hyz h'.1]
        tauto
    rw [hset]
    split_ifs with hadj
    · exact sum_erase_add _ _ (by simp [hzU, hzA, hadj])
    · rw [add_zero, erase_eq_of_notMem (by simp [hadj])]
  have hnew : outer (Γ.deleteEdges {s(x, z)}) A (insert z U) z = outer Γ₀ A U z := by
    ext t
    rw [mem_outer, mem_outer, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, mem_insert]
    by_cases ht : t ∈ U
    · simp [ht]
    · rcases eq_or_ne t z with rfl | htz
      · simp
      · have hne : s(z, t) ≠ s(x, z) := fun h' => by
          rcases Sym2.eq_iff.1 h' with h' | h'
          exacts [htz h'.2, ht (h'.2 ▸ hx)]
        have : Γ.Adj z t ↔ Γ₀.Adj z t := ⟨fun h => hle h, hout z hzU t ht⟩
        tauto
  rw [boundarySum_def, boundarySum_def, sum_insert hzU, hnew, ← sum_congr rfl hold,
    sum_add_distrib, ← sum_filter, sum_const]
  abel

end Boundary

/-! ### The potentials -/

/-- The number of boundary edges. -/
noncomputable def boundaryCard (Γ : SimpleGraph W) (A U : Finset W) : ℕ :=
  boundarySum Γ A (fun _ => 1) U

/-- Unfolding of `boundaryCard`. -/
theorem boundaryCard_def (Γ : SimpleGraph W) (A U : Finset W) :
    boundaryCard Γ A U = boundarySum Γ A (fun _ => 1) U :=
  rfl

/-- **One reading.** Let `{x, z}` be a boundary edge of `U` in `Γ`, and let all edges of `Γ₀`
between vertices outside `U` belong to `Γ`. The boundary sums and the numbers of boundary edges
after the edge has been deleted, for `U` and for `U ∪ {z}`. -/
private theorem boundary_step {Γ Γ₀ : SimpleGraph W} {A U : Finset W} (hle : Γ ≤ Γ₀)
    (hout : ∀ y ∉ U, ∀ t ∉ U, Γ₀.Adj y t → Γ.Adj y t) {x z : W} (hx : x ∈ U) (hzU : z ∉ U)
    (hzA : z ∉ A) (h : Γ.Adj x z) (H : W → ℝ) :
    boundaryCard (Γ.deleteEdges {s(x, z)}) A U + 1 = boundaryCard Γ A U ∧
      boundarySum (Γ.deleteEdges {s(x, z)}) A H U + H z = boundarySum Γ A H U ∧
      ∃ k, 1 ≤ k ∧ k ≤ #U ∧ boundaryCard (Γ.deleteEdges {s(x, z)}) A (insert z U) + k =
          boundaryCard Γ A U + #(outer Γ₀ A U z) ∧
        boundarySum (Γ.deleteEdges {s(x, z)}) A H (insert z U) + k * H z =
          boundarySum Γ A H U + ∑ t ∈ outer Γ₀ A U z, H t := by
  obtain ⟨k, hk₁, hkU, hk⟩ := boundarySum_insert hle hout hx hzU hzA h
  refine ⟨boundarySum_deleteEdges hx hzU hzA h, boundarySum_deleteEdges hx hzU hzA h, k, hk₁, hkU,
    ?_, ?_⟩
  · simpa [boundaryCard_def] using hk fun _ => (1 : ℕ)
  · simpa using hk H

section Potential

variable {Γ₀ : SimpleGraph W} {r g β q : ℝ} {A : Finset W} {K : ℕ}

omit [Fintype W] [DecidableEq W] in
/-- A vertex of `U` with an edge that leads out of `U ∪ A`, or the statement that there is none. -/
private theorem closed_or_exists (Γ : SimpleGraph W) (A U : Finset W) :
    (∀ x ∈ U, ∀ z, Γ.Adj x z → z ∈ U ∨ z ∈ A) ∨ ∃ x ∈ U, ∃ z, z ∉ U ∧ z ∉ A ∧ Γ.Adj x z := by
  by_contra! h
  obtain ⟨⟨x, hx, z, hxz, hz⟩, h'⟩ := h
  exact h' x hx z hz.1 hz.2 hxz

/-- Without edges that lead out, the boundary sums vanish. -/
private theorem boundarySum_eq_zero {M : Type*} [AddCommMonoid M] {Γ : SimpleGraph W}
    {A U : Finset W} (h : ∀ x ∈ U, ∀ z, Γ.Adj x z → z ∈ U ∨ z ∈ A) (w : W → M) :
    boundarySum Γ A w U = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun z hz => ?_
  rw [mem_outer] at hz
  exact absurd (h x hx z hz.2.2) (not_or.2 ⟨hz.1, hz.2.1⟩)

omit [Fintype W] [DecidableEq W] in
/-- Deleting an edge makes the graph smaller. -/
private theorem deleteEdges_lt {Γ : SimpleGraph W} {x z : W} (h : Γ.Adj x z) :
    Γ.deleteEdges {s(x, z)} < Γ := by
  refine lt_of_le_of_ne (Γ.deleteEdges_le _) fun h' => ?_
  have := congrArg (fun G : SimpleGraph W => G.Adj x z) h'
  simp [h] at this

omit [Fintype W] [DecidableEq W] in
/-- Deleting an edge at `U` keeps the edges between vertices outside `U`. -/
private theorem adj_deleteEdges_of_notMem {Γ : SimpleGraph W} {U : Finset W}
    (hout : ∀ y ∉ U, ∀ t ∉ U, Γ₀.Adj y t → Γ.Adj y t) {x z : W} (hx : x ∈ U) :
    ∀ y ∉ U, ∀ t ∉ U, Γ₀.Adj y t → (Γ.deleteEdges {s(x, z)}).Adj y t := fun y hy t ht hyt => by
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hout y hy t ht hyt, fun h' => ?_⟩
  rcases Sym2.eq_iff.1 h' with h' | h'
  exacts [hy (h'.1 ▸ hx), ht (h'.2 ▸ hx)]

/-- **The upper potential.** Let `H ≥ 0` satisfy `H z ≥ 1_{z = c} + (r q / β) ∑ H` over the
neighbors of `z`, where `β = 1 - r + r q`, and let `g * β ^ (d - 3 K) ≤ q`, where every vertex
outside `A` has at least `d` neighbors and `#A ≤ K`. Then the mean of `s + t 1_{c ∈ C}` over the
event that the cluster `C` of `U` misses the root is at most
`g ^ #U * β ^ (boundary edges) * (s + t (1_{c ∈ U} + (r q / β) boundarySum H)) + (s + t) g ^ K`. -/
theorem missMean_le_potential {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q)
    (hβ₀ : 0 < β) {d : ℕ} (hd : ∀ z ∉ A, d ≤ #(outer Γ₀ ∅ ∅ z)) (hKd : 3 * K ≤ d) (hA : #A ≤ K)
    (hq' : g * β ^ (d - 3 * K) ≤ q) {c : W} {H : W → ℝ} (hH : ∀ z, 0 ≤ H z)
    (hsup : ∀ z, (if z = c then 1 else 0) + r * q / β * ∑ y ∈ outer Γ₀ ∅ ∅ z, H y ≤ H z)
    (Γ : SimpleGraph W) (U : Finset W) (hle : Γ ≤ Γ₀)
    (hout : ∀ y ∉ U, ∀ z ∉ U, Γ₀.Adj y z → Γ.Adj y z) (hUA : Disjoint U A) (hU : #U ≤ K) :
    missMean Γ r g A (fun C => s + t * if c ∈ C then 1 else 0) U ≤
      g ^ #U * β ^ boundaryCard Γ A U *
        (s + t * ((if c ∈ U then 1 else 0) + r * q / β * boundarySum Γ A H U)) +
          (s + t) * g ^ K := by
  have hβ₁ : β ≤ 1 := by
    have := mul_le_of_le_one_right hr.1 hq.2
    linarith
  have hκ : 0 ≤ r * q / β := div_nonneg (mul_nonneg hr.1 hq.1) hβ₀.le
  have hκβ : β * (r * q / β) = r * q := mul_div_cancel₀ _ hβ₀.ne'
  have hS : ∀ (Γ : SimpleGraph W) (U : Finset W), 0 ≤ boundarySum Γ A H U := fun Γ U =>
    sum_nonneg fun _ _ => sum_nonneg fun z _ => hH z
  have hι : ∀ U : Finset W, 0 ≤ (if c ∈ U then 1 else 0 : ℝ) := fun U => by split_ifs <;> norm_num
  have hE : 0 ≤ (s + t) * g ^ K := mul_nonneg (add_nonneg hs ht) (pow_nonneg hg.1 K)
  have hX : ∀ (Γ : SimpleGraph W) (U : Finset W),
      0 ≤ s + t * ((if c ∈ U then 1 else 0) + r * q / β * boundarySum Γ A H U) := fun Γ U =>
    add_nonneg hs (mul_nonneg ht (add_nonneg (hι U) (mul_nonneg hκ (hS Γ U))))
  induction Γ using WellFoundedLT.induction generalizing U with
  | ind Γ ih =>
  rcases hU.eq_or_lt with hU' | hU'
  · -- the exploration stops
    have h := missMean_le Γ hr hg hUA (φ := fun C => s + t * if c ∈ C then 1 else 0)
      (add_nonneg hs ht) fun C => add_le_add_right (mul_le_of_le_one_right ht (by
        split_ifs <;> norm_num)) s
    rw [hU'] at h ⊢
    refine h.trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg hβ₀.le _)) (hX Γ U)
  rcases closed_or_exists Γ A U with hcl | ⟨x, hx, z, hzU, hzA, h⟩
  · rw [missMean_of_closed Γ r g A _ hUA hcl, boundaryCard_def, boundarySum_eq_zero hcl,
      boundarySum_eq_zero hcl, pow_zero, mul_one, mul_zero, add_zero]
    exact le_add_of_nonneg_right hE
  -- one reading
  have hxA := disjoint_left.1 hUA hx
  obtain ⟨hb₀, hS₀, k, hk₁, hkU, hb₁, hS₁⟩ := boundary_step hle hout hx hzU hzA h H
  have hlt := deleteEdges_lt h
  have hle' := hlt.le.trans hle
  have hout₀ := adj_deleteEdges_of_notMem (z := z) hout hx
  have hzUA : Disjoint (insert z U) A := disjoint_insert_left.2 ⟨hzA, hUA⟩
  have i₀ := ih _ hlt U hle' hout₀ hUA hU
  have i₁ := ih _ hlt (insert z U) hle'
    (fun y hy t ht => hout₀ y (fun h => hy (mem_insert_of_mem h)) t
      fun h => ht (mem_insert_of_mem h)) hzUA (by rw [card_insert_of_notMem hzU]; exact hU')
  rw [card_insert_of_notMem hzU] at i₁
  -- the new vertex has many neighbors outside `U ∪ A`
  have hsub : outer Γ₀ ∅ ∅ z ⊆ outer Γ₀ A U z ∪ (U ∪ A) := fun y hy => by
    rw [mem_outer] at hy
    simp only [mem_union, mem_outer]
    tauto
  have hν := (hd z hzA).trans ((card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le U A) _)))
  have hexp : boundaryCard (Γ.deleteEdges {s(x, z)}) A U + (d - 3 * K) ≤
      boundaryCard (Γ.deleteEdges {s(x, z)}) A (insert z U) := by omega
  have hO : ∑ y ∈ outer Γ₀ A U z, H y ≤ ∑ y ∈ outer Γ₀ ∅ ∅ z, H y :=
    sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rw [mem_outer] at hy ⊢
      exact ⟨notMem_empty y, notMem_empty y, hy.2.2⟩) fun y _ _ => hH y
  set κ := r * q / β
  set b₀ := boundaryCard (Γ.deleteEdges {s(x, z)}) A U
  set b₁ := boundaryCard (Γ.deleteEdges {s(x, z)}) A (insert z U)
  set S₀ := boundarySum (Γ.deleteEdges {s(x, z)}) A H U
  set S₁ := boundarySum (Γ.deleteEdges {s(x, z)}) A H (insert z U)
  set P := g ^ #U * β ^ b₀ with hPdef
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg hβ₀.le _)
  have hP₁ : g ^ (#U + 1) * β ^ b₁ ≤ P * q := by
    calc g ^ (#U + 1) * β ^ b₁ ≤ g ^ (#U + 1) * β ^ (b₀ + (d - 3 * K)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ₀.le hβ₁ hexp) (pow_nonneg hg.1 _)
      _ = P * (g * β ^ (d - 3 * K)) := by rw [hPdef, pow_succ, pow_add]; ring
      _ ≤ P * q := mul_le_mul_of_nonneg_left hq' hP
  have hM : s + t * ((if c ∈ insert z U then 1 else 0) + κ * S₁) ≤
      s + t * ((if c ∈ U then 1 else 0) + κ * S₀) + t * H z := by
    have h1 : (if c ∈ insert z U then 1 else 0 : ℝ) =
        (if c ∈ U then 1 else 0) + if z = c then 1 else 0 := by
      rcases eq_or_ne z c with rfl | hzc
      · simp [hzU]
      · simp [hzc, hzc.symm]
    have h2 : κ * S₁ ≤ κ * S₀ + κ * ∑ y ∈ outer Γ₀ ∅ ∅ z, H y := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      have : H z ≤ k * H z := le_mul_of_one_le_left (hH z) (by exact_mod_cast hk₁)
      linarith
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 (hsup z)) ht
    rw [h1]
    linarith
  have h₁ := i₁.trans (add_le_add_left (mul_le_mul hP₁ hM (hX _ _) (mul_nonneg hP hq.1)) _)
  rw [missMean_peel Γ r g A _ hx hxA hzA h, ← hb₀, ← hS₀, pow_succ]
  have e₀ := mul_le_mul_of_nonneg_left i₀ (sub_nonneg.2 hr.2)
  have e₁ := mul_le_mul_of_nonneg_left h₁ hr.1
  refine (add_le_add e₀ e₁).trans (le_of_eq ?_)
  linear_combination (-(P * (s + t * ((if c ∈ U then 1 else 0) + κ * S₀)))) * hβ -
    (P * t * H z) * hκβ

/-- **The lower potential.** Let `H ≥ 0` satisfy `(1 + κ K) H z ≤ κ ∑ H` over the neighbors of `z`
outside `U ∪ A`, for `z ≠ c`, `z ∉ A` and every set `U ∌ c` with at most `K` vertices, where
`κ = r q / β` and `β = 1 - r + r q`. Let `K κ ∑ H ≤ m` over the neighbors of every vertex, and
`H c ≤ 1 - m`. Let `q ≤ g * β ^ d`, where no vertex has more than `d` neighbors. Then the
probability that the cluster of `U` misses the root, contains `c` and has fewer than `K` vertices is
at least `g ^ #U * β ^ (boundary edges) * M - g ^ K`, where `M = 1` for `c ∈ U` and
`M = κ boundarySum H` otherwise. -/
theorem potential_le_missMean {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q)
    (hβ₀ : 0 < β) {d : ℕ} (hd : ∀ z, #(outer Γ₀ ∅ ∅ z) ≤ d) (hq' : q ≤ g * β ^ d) {c : W}
    {H : W → ℝ} (hH : ∀ z, 0 ≤ H z) (hHc : H c ≤ 1 - m)
    (hcap : ∀ x, K * (r * q / β * ∑ y ∈ outer Γ₀ ∅ ∅ x, H y) ≤ m)
    (hsub : ∀ z ∉ A, z ≠ c → ∀ U : Finset W, #U ≤ K → c ∉ U →
      (1 + r * q / β * K) * H z ≤ r * q / β * ∑ y ∈ outer Γ₀ A U z, H y)
    (Γ : SimpleGraph W) (U : Finset W) (hle : Γ ≤ Γ₀)
    (hout : ∀ y ∉ U, ∀ z ∉ U, Γ₀.Adj y z → Γ.Adj y z) (hUA : Disjoint U A) (hU : #U ≤ K) :
    g ^ #U * β ^ boundaryCard Γ A U *
        (if c ∈ U then 1 else r * q / β * boundarySum Γ A H U) - g ^ K ≤
      missMean Γ r g A (fun C => if c ∈ C ∧ #C < K then 1 else 0) U := by
  have hβ₁ : β ≤ 1 := by
    have := mul_le_of_le_one_right hr.1 hq.2
    linarith
  have hκ : 0 ≤ r * q / β := div_nonneg (mul_nonneg hr.1 hq.1) hβ₀.le
  have hκβ : β * (r * q / β) = r * q := mul_div_cancel₀ _ hβ₀.ne'
  have hS : ∀ (Γ : SimpleGraph W) (U : Finset W), 0 ≤ boundarySum Γ A H U := fun Γ U =>
    sum_nonneg fun _ _ => sum_nonneg fun z _ => hH z
  have hE : 0 ≤ g ^ K := pow_nonneg hg.1 K
  have hO : ∀ (U : Finset W) z, ∑ y ∈ outer Γ₀ A U z, H y ≤ ∑ y ∈ outer Γ₀ ∅ ∅ z, H y :=
    fun U z => sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rw [mem_outer] at hy ⊢
      exact ⟨notMem_empty y, notMem_empty y, hy.2.2⟩) fun y _ _ => hH y
  -- the boundary sums are small
  have hcap' : ∀ (Γ : SimpleGraph W) (U : Finset W), Γ ≤ Γ₀ → #U ≤ K →
      r * q / β * boundarySum Γ A H U ≤ m := fun Γ U hle hU => by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · have : U = ∅ := card_eq_zero.1 (Nat.le_zero.1 (hK ▸ hU))
      rw [this, boundarySum_def, sum_empty, mul_zero]
      exact hm.1
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
    refine le_of_mul_le_mul_left ?_ hK'
    calc (K : ℝ) * (r * q / β * boundarySum Γ A H U)
        = ∑ x ∈ U, K * (r * q / β * ∑ y ∈ outer Γ A U x, H y) := by
          rw [boundarySum_def, mul_sum, mul_sum]
      _ ≤ ∑ x ∈ U, m := sum_le_sum fun x _ => le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun y hy => by
            rw [mem_outer] at hy ⊢
            exact ⟨notMem_empty y, notMem_empty y, hle hy.2.2⟩) fun y _ _ => hH y) hκ) hK'.le)
          (hcap x)
      _ = #U * m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * m := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hU) hm.1
  have hφ : ∀ C : Finset W, 0 ≤ (if c ∈ C ∧ #C < K then 1 else 0 : ℝ) := fun C => by
    split_ifs <;> norm_num
  induction Γ using WellFoundedLT.induction generalizing U with
  | ind Γ ih =>
  have hM₁ : (if c ∈ U then 1 else r * q / β * boundarySum Γ A H U) ≤ 1 := by
    split_ifs
    exacts [le_rfl, (hcap' Γ U hle hU).trans hm.2]
  have hM₀ : 0 ≤ (if c ∈ U then 1 else r * q / β * boundarySum Γ A H U) := by
    split_ifs
    exacts [zero_le_one, mul_nonneg hκ (hS Γ U)]
  rcases hU.eq_or_lt with hU' | hU'
  · -- the exploration stops
    refine le_trans (sub_nonpos.2 ?_) (missMean_nonneg Γ hr hg hφ U)
    rw [hU', mul_assoc]
    exact mul_le_of_le_one_right hE
      ((mul_le_of_le_one_left hM₀ (pow_le_one₀ hβ₀.le hβ₁)).trans hM₁)
  rcases closed_or_exists Γ A U with hcl | ⟨x, hx, z, hzU, hzA, h⟩
  · rw [missMean_of_closed Γ r g A _ hUA hcl, boundaryCard_def, boundarySum_eq_zero hcl,
      boundarySum_eq_zero hcl, pow_zero, mul_one, mul_zero]
    by_cases hcU : c ∈ U
    · simp [hcU, hU', hE]
    · simp [hcU, hE]
  -- one reading
  have hxA := disjoint_left.1 hUA hx
  obtain ⟨hb₀, hS₀, k, hk₁, hkU, hb₁, hS₁⟩ := boundary_step hle hout hx hzU hzA h H
  have hlt := deleteEdges_lt h
  have hle' := hlt.le.trans hle
  have hout₀ := adj_deleteEdges_of_notMem (z := z) hout hx
  have hzUA : Disjoint (insert z U) A := disjoint_insert_left.2 ⟨hzA, hUA⟩
  have i₀ := ih _ hlt U hle' hout₀ hUA hU
  have i₁ := ih _ hlt (insert z U) hle'
    (fun y hy t ht => hout₀ y (fun h => hy (mem_insert_of_mem h)) t
      fun h => ht (mem_insert_of_mem h)) hzUA (by rw [card_insert_of_notMem hzU]; exact hU')
  rw [card_insert_of_notMem hzU] at i₁
  have hν : #(outer Γ₀ A U z) ≤ d := (card_le_card fun y hy => by
    rw [mem_outer] at hy ⊢
    exact ⟨notMem_empty y, notMem_empty y, hy.2.2⟩).trans (hd z)
  have hexp : boundaryCard (Γ.deleteEdges {s(x, z)}) A (insert z U) ≤
      boundaryCard (Γ.deleteEdges {s(x, z)}) A U + d := by omega
  have hcap₀ := hcap' _ U hle' hU
  set κ := r * q / β
  set b₀ := boundaryCard (Γ.deleteEdges {s(x, z)}) A U
  set b₁ := boundaryCard (Γ.deleteEdges {s(x, z)}) A (insert z U)
  set S₀ := boundarySum (Γ.deleteEdges {s(x, z)}) A H U
  set S₁ := boundarySum (Γ.deleteEdges {s(x, z)}) A H (insert z U) with hS₁def
  set P := g ^ #U * β ^ b₀ with hPdef
  have hP : 0 ≤ P := mul_nonneg (pow_nonneg hg.1 _) (pow_nonneg hβ₀.le _)
  have hP₁ : P * q ≤ g ^ (#U + 1) * β ^ b₁ := by
    calc P * q ≤ P * (g * β ^ d) := mul_le_mul_of_nonneg_left hq' hP
      _ = g ^ (#U + 1) * β ^ (b₀ + d) := by rw [hPdef, pow_succ, pow_add]; ring
      _ ≤ g ^ (#U + 1) * β ^ b₁ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ₀.le hβ₁ hexp) (pow_nonneg hg.1 _)
  have hM' : 0 ≤ (if c ∈ insert z U then 1 else κ * S₁) := by
    split_ifs
    exacts [zero_le_one, mul_nonneg hκ (hS _ _)]
  have h₁ := (sub_le_sub_right (mul_le_mul_of_nonneg_right hP₁ hM') (g ^ K)).trans i₁
  have hrq := mul_nonneg hr.1 hq.1
  -- the inequality for the factors `M`
  have key : β * (if c ∈ U then 1 else κ * (S₀ + H z)) ≤
      (1 - r) * (if c ∈ U then 1 else κ * S₀) + r * q * (if c ∈ insert z U then 1 else κ * S₁) := by
    by_cases hcU : c ∈ U
    · simp only [hcU, mem_insert_of_mem, ite_true, hβ]
      linarith
    rcases eq_or_ne z c with rfl | hzc
    · simp only [hcU, mem_insert_self, ite_true, ite_false]
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hcap₀ hHc) hrq
      have e : β * (κ * (S₀ + H z)) = (1 - r) * (κ * S₀) + r * q * (κ * S₀ + H z) := by
        linear_combination (κ * S₀) * hβ + H z * hκβ
      rw [e]
      linarith
    · have hcz : c ∉ insert z U := by simp [hcU, hzc.symm]
      simp only [hcU, hcz, ite_false]
      have h2 := hsub z hzA hzc U hU hcU
      have h3 : (k : ℝ) * (κ * H z) ≤ K * (κ * H z) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hkU.trans hU)) (mul_nonneg hκ (hH z))
      have h4 : κ * S₀ + H z ≤ κ * S₁ := by
        have : κ * S₁ = κ * S₀ + κ * H z + κ * ∑ y ∈ outer Γ₀ A U z, H y - k * (κ * H z) := by
          linear_combination κ * hS₁ - κ * hS₀
        rw [this]
        linarith [mul_nonneg hκ (hH z)]
      have e : β * (κ * (S₀ + H z)) = (1 - r) * (κ * S₀) + r * q * (κ * S₀ + H z) := by
        linear_combination (κ * S₀) * hβ + H z * hκβ
      rw [e]
      linarith [mul_le_mul_of_nonneg_left h4 hrq]
  rw [missMean_peel Γ r g A _ hx hxA hzA h, ← hb₀, ← hS₀, pow_succ]
  have e₀ := mul_le_mul_of_nonneg_left i₀ (sub_nonneg.2 hr.2)
  have e₁ := mul_le_mul_of_nonneg_left h₁ hr.1
  refine le_trans ?_ (add_le_add e₀ e₁)
  have := mul_le_mul_of_nonneg_left key hP
  linarith

/-- The boundary sums of one vertex. -/
private theorem boundarySum_singleton {M : Type*} [AddCommMonoid M] (Γ : SimpleGraph W)
    (A : Finset W) (w : W → M) (x : W) :
    boundarySum Γ A w {x} = ∑ y ∈ outer Γ A {x} x, w y := by
  rw [boundarySum_def, sum_singleton]

/-- **An upper bound for one vertex.** With the hypotheses of `missMean_le_potential`, the mean of
`s + t 1_{c ∈ C}` over the event that the cluster `C` of the vertex `x` misses the root is at most
`q (s + t H x) + (s + t) g ^ K`. -/
theorem missMean_singleton_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q)
    (hβ₀ : 0 < β) {d : ℕ} (hd : ∀ z, d ≤ #(outer Γ₀ ∅ ∅ z)) (hKd : 3 * K ≤ d) (hA : #A ≤ K)
    (hK : 1 ≤ K) (hq' : g * β ^ (d - 3 * K) ≤ q) {c : W} {H : W → ℝ} (hH : ∀ z, 0 ≤ H z)
    (hsup : ∀ z, (if z = c then 1 else 0) + r * q / β * ∑ y ∈ outer Γ₀ ∅ ∅ z, H y ≤ H z)
    {x : W} (hx : x ∉ A) :
    missMean Γ₀ r g A (fun C => s + t * if c ∈ C then 1 else 0) {x} ≤
      q * (s + t * H x) + (s + t) * g ^ K := by
  have hκ : 0 ≤ r * q / β := div_nonneg (mul_nonneg hr.1 hq.1) hβ₀.le
  have hβ₁ : β ≤ 1 := by
    have := mul_le_of_le_one_right hr.1 hq.2
    linarith
  have h := missMean_le_potential hs ht hr hg hq hβ hβ₀ (fun z _ => hd z) hKd hA hq' hH hsup Γ₀ {x}
    le_rfl (fun _ _ _ _ h => h) (disjoint_singleton_left.2 hx) (by rwa [card_singleton])
  refine h.trans (add_le_add_left ?_ _)
  rw [card_singleton, pow_one, boundaryCard_def, boundarySum_singleton, boundarySum_singleton,
    sum_const, smul_eq_mul, mul_one]
  have hsub : outer Γ₀ ∅ ∅ x ⊆ outer Γ₀ A {x} x ∪ A := fun y hy => by
    rw [mem_outer] at hy
    have : y ≠ x := fun h' => Γ₀.irrefl (h' ▸ hy.2.2)
    simp only [mem_union, mem_outer, mem_singleton]
    tauto
  have hcard := (hd x).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hO : ∑ y ∈ outer Γ₀ A {x} x, H y ≤ ∑ y ∈ outer Γ₀ ∅ ∅ x, H y :=
    sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rw [mem_outer] at hy ⊢
      exact ⟨notMem_empty y, notMem_empty y, hy.2.2⟩) fun y _ _ => hH y
  have h1 : g * β ^ #(outer Γ₀ A {x} x) ≤ q := (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hβ₀.le hβ₁ (by omega)) hg.1).trans hq'
  have h2 : (if c ∈ ({x} : Finset W) then 1 else 0) + r * q / β * ∑ y ∈ outer Γ₀ A {x} x, H y ≤
      H x := by
    refine le_trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left hO hκ)) (hsup x)
    simp [eq_comm]
  exact mul_le_mul h1 (add_le_add_right (mul_le_mul_of_nonneg_left h2 ht) s)
    (add_nonneg hs (mul_nonneg ht (add_nonneg (by split_ifs <;> norm_num)
      (mul_nonneg hκ (sum_nonneg fun y _ => hH y))))) hq.1

/-- **A lower bound for one vertex.** With the hypotheses of `potential_le_missMean`, the
probability that the cluster of the vertex `x ≠ c` misses the root, contains `c` and has fewer than
`K` vertices is at least `q H x - g ^ K`. -/
theorem le_missMean_singleton {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hg : g ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hβ : β = 1 - r + r * q)
    (hβ₀ : 0 < β) {d : ℕ} (hd : ∀ z, #(outer Γ₀ ∅ ∅ z) ≤ d) (hq' : q ≤ g * β ^ d) {c : W}
    {H : W → ℝ} (hH : ∀ z, 0 ≤ H z) (hHc : H c ≤ 1 - m)
    (hcap : ∀ x, K * (r * q / β * ∑ y ∈ outer Γ₀ ∅ ∅ x, H y) ≤ m)
    (hsub : ∀ z ∉ A, z ≠ c → ∀ U : Finset W, #U ≤ K → c ∉ U →
      (1 + r * q / β * K) * H z ≤ r * q / β * ∑ y ∈ outer Γ₀ A U z, H y)
    (hK : 1 ≤ K) {x : W} (hx : x ∉ A) (hxc : x ≠ c) :
    q * H x - g ^ K ≤ missMean Γ₀ r g A (fun C => if c ∈ C ∧ #C < K then 1 else 0) {x} := by
  have hκ : 0 ≤ r * q / β := div_nonneg (mul_nonneg hr.1 hq.1) hβ₀.le
  have hβ₁ : β ≤ 1 := by
    have := mul_le_of_le_one_right hr.1 hq.2
    linarith
  have hcx : c ∉ ({x} : Finset W) := by simpa using hxc.symm
  have h := potential_le_missMean hm hr hg hq hβ hβ₀ hd hq' hH hHc hcap hsub Γ₀ {x}
    le_rfl (fun _ _ _ _ h => h) (disjoint_singleton_left.2 hx) (by rwa [card_singleton])
  refine le_trans (sub_le_sub_right ?_ _) h
  rw [ite_eq_right hcx, card_singleton, pow_one, boundaryCard_def, boundarySum_singleton,
    boundarySum_singleton, sum_const, smul_eq_mul, mul_one]
  have hcard : #(outer Γ₀ A {x} x) ≤ d := (card_le_card fun y hy => by
    rw [mem_outer] at hy ⊢
    exact ⟨notMem_empty y, notMem_empty y, hy.2.2⟩).trans (hd x)
  have h2 := hsub x hx hxc {x} (by rwa [card_singleton]) hcx
  have h3 : H x ≤ r * q / β * ∑ y ∈ outer Γ₀ A {x} x, H y := by
    linarith [mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg K)) (hH x)]
  exact mul_le_mul (hq'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hβ₀.le hβ₁ hcard) hg.1)) h3 (hH x)
    (mul_nonneg hg.1 (pow_nonneg hβ₀.le _))

end Potential

end Percolation
