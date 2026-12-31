/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Percolation.Network.Basic

/-!
# Relabelling of networks, and Cayley networks

Outline: `GUIDE.md` §12.1.

For a family of steps `s : ι → Γ` in an additive group, the Cayley network has one bond
`{g, g + s i}` for every vertex `g` and every index `i`. The nearest-neighbour lattice `ℤ^d` and the
discrete torus are the cases of the coordinate steps.

* `Network.conn_of_hom`: a homomorphism of networks carries open clusters into open clusters.
* `Network.conn_relabel`: a relabelling of the vertices and of the hyperedges that respects
  membership carries clusters to clusters.
* `Network.cayley s`: the Cayley network, with the bonds labelled by `Γ × ι`.
* `Network.conn_cayley_add_left`: translations preserve the open clusters.
-/

@[expose] public section

namespace Percolation.Network

variable {V V' E E' Γ ι : Type*}

/-- A homomorphism of networks carries open clusters into open clusters. -/
theorem conn_of_hom {G : Network V E} {G' : Network V' E'} (f : V → V')
    (g : E → E') (h : ∀ e, ∀ v ∈ G.members e, f v ∈ G'.members (g e))
    {ω : E' → Bool} {x y : V} (hxy : G.conn (ω ∘ g) x y) : G'.conn ω (f x) (f y) := by
  have hle : G.conn (ω ∘ g) ≤ (G'.conn ω).comap f := Setoid.eqvGen_le fun a b ⟨e, he, ha, hb⟩ =>
    conn_of_mem_members (e := g e) he (h e a ha) (h e b hb)
  exact hle hxy

/-- A relabelling `f` of the vertices and `g` of the hyperedges that respects membership carries
the open clusters of one network to those of the other. -/
theorem conn_relabel {G : Network V E} {G' : Network V' E'} (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (ω : E' → Bool) (x y : V) :
    G'.conn ω (f x) (f y) ↔ G.conn (ω ∘ g) x y := by
  have key : ∀ a b, G'.Joins ω (f a) (f b) ↔ G.Joins (ω ∘ g) a b := fun a b => by
    simp only [joins_iff, g.surjective.exists, h, Function.comp_apply]
  simp only [conn_iff_reflTransGen]
  refine ⟨fun hxy => ?_, fun hxy => hxy.lift f fun a b => (key a b).2⟩
  have := hxy.lift (p := G.Joins (ω ∘ g)) f.symm fun a b hab =>
    (key (f.symm a) (f.symm b)).1 (by simpa only [f.apply_symm_apply] using hab)
  simpa only [Function.onFun, f.symm_apply_apply] using this

variable [DecidableEq Γ]

/-- The Cayley network of the steps `s : ι → Γ`: the bond `(g, i)` joins `g` and `g + s i`. -/
def cayley [Add Γ] (s : ι → Γ) : Network Γ (Γ × ι) where
  members e := {e.1, e.1 + s e.2}

/-- The bond `(g, i)` joins `g` and `g + s i`. -/
@[simp]
theorem members_cayley [Add Γ] (s : ι → Γ) (e : Γ × ι) :
    (cayley s).members e = {e.1, e.1 + s e.2} :=
  rfl

/-- A Cayley network is a bond network. -/
theorem isBond_cayley [Add Γ] (s : ι → Γ) : (cayley s).IsBond := fun _ => Finset.card_le_two

/-- Translations preserve the open clusters: the clusters of the translated configuration are the
translates of the clusters. -/
theorem conn_cayley_add_left [AddGroup Γ] (a : Γ) (s : ι → Γ) (ω : Γ × ι → Bool) (x y : Γ) :
    (cayley s).conn ω (a + x) (a + y) ↔ (cayley s).conn (fun e => ω (a + e.1, e.2)) x y :=
  conn_relabel (Equiv.addLeft a) ((Equiv.addLeft a).prodCongr (.refl ι))
    (fun e v => by simp [add_assoc]) ω x y

end Percolation.Network
