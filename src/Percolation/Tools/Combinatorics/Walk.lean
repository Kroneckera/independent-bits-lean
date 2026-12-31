/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Walks in a graph and sets of vertices

Mathlib-only tool. Outline: `GUIDE.md` §1.11.

* `SimpleGraph.Walk.exists_mem_support_eq`: discrete intermediate values along a walk.
* `SimpleGraph.Walk.exists_isPath_forall_mem_eq`: a walk into a set `A` contains a path that stops
  at its first vertex in `A`.
-/

@[expose] public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- **Discrete intermediate values along a walk.** If a function `f` decreases by at most one along
every edge, a walk from a vertex with `m ≤ f` to a vertex with `f ≤ m` has a vertex with `f = m`. -/
theorem exists_mem_support_eq {f : V → ℕ}
    (hf : ∀ u v, G.Adj u v → f u ≤ f v + 1) {m : ℕ} {x y : V} (w : G.Walk x y) (hx : m ≤ f x)
    (hy : f y ≤ m) : ∃ v ∈ w.support, f v = m := by
  induction w with
  | nil => exact ⟨_, by simp, hy.antisymm hx⟩
  | @cons u v _ h w ih =>
    rcases hx.eq_or_lt with hx | hx
    · exact ⟨u, by simp, hx.symm⟩
    · obtain ⟨z, hz, hzm⟩ := ih (by have := hf u v h; omega) hy
      exact ⟨z, by simp [hz], hzm⟩

/-- Every walk from `o` to a point of `A` contains the vertices of a self-avoiding path from `o`
that stops at its first vertex in `A`. -/
theorem exists_isPath_forall_mem_eq {o a : V} (γ : G.Walk o a) {A : Finset V} (ha : a ∈ A) :
    ∃ b ∈ A, ∃ δ : G.Walk o b, δ.IsPath ∧ (∀ v ∈ δ.support, v ∈ A → v = b) ∧
      δ.support ⊆ γ.support := by
  classical
  obtain ⟨b, hb, hbγ, hfirst⟩ := γ.exists_mem_support_forall_mem_support_imp_eq A
    ⟨a, Finset.mem_filter.2 ⟨ha, γ.end_mem_support⟩⟩
  have hsub := (γ.takeUntil b hbγ).support_bypass_subset_support
  exact ⟨b, hb, (γ.takeUntil b hbγ).bypass, bypass_isPath _,
    fun v hv hvA => hfirst v hvA (hsub hv),
    hsub.trans (γ.support_takeUntil_subset_support hbγ)⟩

end SimpleGraph.Walk
