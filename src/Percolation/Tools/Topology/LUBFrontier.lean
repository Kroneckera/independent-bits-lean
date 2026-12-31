/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Order.IsLUB

/-!
# Least upper bounds lie on the frontier

Outline: `GUIDE.md` §10.8, the bond laws of three terminals are not semialgebraic.

`IsLUB.mem_frontier`: in a linear order with the order topology, the least upper bound of a
nonempty set is a frontier point of the set whenever it is approached from above
(`(𝓝[>] a).NeBot`, as in `ℝ`): it lies in the closure (`IsLUB.mem_closure`), and a neighbourhood
inside the set would contain points above it.
-/

@[expose] public section

open Filter Set Topology

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- The least upper bound of a nonempty set, approached from above, is a frontier point of the
set. -/
theorem IsLUB.mem_frontier {s : Set α} {a : α} (ha : IsLUB s a) (hs : s.Nonempty)
    [(𝓝[>] a).NeBot] : a ∈ frontier s := by
  refine ⟨ha.mem_closure hs, fun hint => ?_⟩
  have h : ∀ᶠ b in 𝓝[>] a, b ∈ s := nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨b, hbs, hab⟩ := (h.and self_mem_nhdsWithin).exists
  exact (ha.1 hbs).not_gt hab
