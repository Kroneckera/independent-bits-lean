/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Defs

/-!
# The site network of a register

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

For a number `k` of names, the graph `netGraph k` has one site for every port and every name. The
site `(x, a)` is joined to the two terminals of the port `x`. Two sites are joined (`SiteAdj`) if
they lie in different chunks of one group and have different names, or if the second port is the
one that is designated for the comparison sign of the two names.

`hitPartition N` is the partition of the terminals when the open sites at the port `x` are the
names in `N x`. All open sites of a port are joined through its terminals. So the graph of sites
reduces to a relation on ports: two ports are adjacent (`PortAdj N`) if they carry adjacent open
sites, and

* `hitPartition_mem_guard_iff`: the guard of `x` is on exactly when `x` carries a name;
* `hitPartition_mem_link_iff`: two ports are linked exactly when a chain of adjacent ports joins
  them;
* `apply_eq_of_hitPartition_mem_link`: a function of the ports that is constant along adjacent
  ports takes one value on linked ports. Every statement that two ports are *not* linked is one
  choice of this function.
-/

@[expose] public section

open PosetLaws.Tools (rankSign)
open Finset

namespace Percolation

namespace SiteRegister

/-! ### Definitions -/

/-- Two sites, given by their ports and names, are adjacent: they lie in different chunks of one
group and have different names, or the second port is designated for the sign of the names. -/
def SiteAdj {k : ℕ} (u v : Port × Fin k) : Prop :=
  (u.1.1 = v.1.1 ∧ u.1.2.1 ≠ v.1.2.1 ∧ u.2 ≠ v.2) ∨
    Opponent u.1 v.1.1 ∧ v.1 = mate u.1 v.1.1 (rankSign u.2 v.2)

/-- The site graph of the register with `k` names: every port has one site for every name, joined
to both terminals of the port, and the sites are joined by `SiteAdj`. -/
def netGraph (k : ℕ) : SimpleGraph (RegTerminal ⊕ (Port × Fin k)) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl a, .inr v => a.1 = v.1
    | .inr u, .inr v => SiteAdj u v
    | _, _ => False

/-- The partition of the terminals when the sites `(x, a)`, `a ∈ N x`, are open. -/
def hitPartition {k : ℕ} (N : Port → Finset (Fin k)) : Setoid RegTerminal :=
  (siteConn (netGraph k)
    (Sum.elim (fun _ => true) fun u => decide (u.2 ∈ N u.1))).comap Sum.inl

/-- All ports of `g` carry the one name `c`. -/
def Synchronized {k : ℕ} (N : Port → Finset (Fin k)) (g : Fin 4) (c : Fin k) : Prop :=
  ∀ x : Port, x.1 = g → N x = {c}

variable {k : ℕ}

/-! ### Adjacency of ports -/

/-- Two ports are adjacent if they carry open sites that are adjacent. -/
def PortAdj (N : Port → Finset (Fin k)) (x y : Port) : Prop :=
  ∃ a ∈ N x, ∃ b ∈ N y, SiteAdj (x, a) (y, b)

/-- The open vertices of `netGraph k`: all terminals, and the sites of the names in `N`. -/
private def openVertex (N : Port → Finset (Fin k)) : RegTerminal ⊕ (Port × Fin k) → Bool :=
  Sum.elim (fun _ => true) fun u => decide (u.2 ∈ N u.1)

private theorem hitPartition_apply {N : Port → Finset (Fin k)} {a b : RegTerminal} :
    hitPartition N a b ↔ siteConn (netGraph k) (openVertex N) (.inl a) (.inl b) :=
  Iff.rfl

/-- An open name at a port joins its site to both terminals. -/
private theorem siteConn_inl_inr {N : Port → Finset (Fin k)} {x : Port} {a : Fin k}
    (ha : a ∈ N x) (b : Bool) :
    siteConn (netGraph k) (openVertex N) (.inl (x, b)) (.inr (x, a)) :=
  .rel _ _ ⟨by simp [netGraph], rfl, by simpa [openVertex] using ha⟩

/-- The guard of a port is on exactly when the port carries a name. -/
theorem hitPartition_mem_guard_iff (N : Port → Finset (Fin k)) (x : Port) :
    hitPartition N ∈ guard x ↔ (N x).Nonempty := by
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => hitPartition_apply.2 <|
    Setoid.trans' _ (siteConn_inl_inr ha false) (Setoid.symm' _ (siteConn_inl_inr ha true))⟩
  by_contra hx
  have hle : siteConn (netGraph k) (openVertex N) ≤ Setoid.ker fun v => v = .inl (x, true) := by
    refine Setoid.eqvGen_le fun u v ⟨huv, hu, hv⟩ => Setoid.ker_def.2 (propext ?_)
    have key (a : RegTerminal) (w : Port × Fin k) (hw : w.2 ∈ N w.1) (haw : a.1 = w.1) :
        a ≠ (x, true) := by
      rintro rfl
      exact hx ⟨w.2, by rwa [show x = w.1 from haw]⟩
    rcases u with a | u <;> rcases v with b | v
    · simp [netGraph] at huv
    · simpa using key a v (by simpa [openVertex] using hv) (by simpa [netGraph] using huv)
    · simpa using key b u (by simpa [openVertex] using hu) (by simpa [netGraph] using huv)
    · simp
  have : (Sum.inl (x, false) : RegTerminal ⊕ (Port × Fin k)) = .inl (x, true) :=
    (Setoid.ker_def.1 (hle (hitPartition_apply.1 h))).mpr rfl
  simp at this

/-- Linked ports are joined by a chain of adjacent ports. -/
theorem hitPartition_mem_link_iff (N : Port → Finset (Fin k)) (x y : Port) :
    hitPartition N ∈ link x y ↔ Relation.EqvGen (PortAdj N) x y := by
  constructor
  · intro h
    have hle : siteConn (netGraph k) (openVertex N) ≤
        (Relation.EqvGen.setoid (PortAdj N)).comap (Sum.elim Prod.fst Prod.fst) := by
      refine Setoid.eqvGen_le fun u v ⟨huv, hu, hv⟩ => (Setoid.comap_rel _ _ _ _).2 ?_
      rcases u with a | u <;> rcases v with b | v
      · simp [netGraph] at huv
      · have h : a.1 = v.1 := by simpa [netGraph] using huv
        simp only [Sum.elim_inl, Sum.elim_inr, h, Setoid.refl']
      · have h : b.1 = u.1 := by simpa [netGraph] using huv
        simp only [Sum.elim_inl, Sum.elim_inr, h, Setoid.refl']
      · replace hu : u.2 ∈ N u.1 := by simpa [openVertex] using hu
        replace hv : v.2 ∈ N v.1 := by simpa [openVertex] using hv
        obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 huv
        · exact .rel _ _ ⟨u.2, hu, v.2, hv, h⟩
        · exact .symm _ _ (.rel _ _ ⟨v.2, hv, u.2, hu, h⟩)
    exact hle (hitPartition_apply.1 h)
  · have hle : Relation.EqvGen.setoid (PortAdj N) ≤ (hitPartition N).comap fun x => (x, false) := by
      refine Setoid.eqvGen_le fun x y ⟨a, ha, b, hb, hab⟩ => (Setoid.comap_rel _ _ _ _).2 ?_
      by_cases hxy : (x, a) = (y, b)
      · rw [(Prod.mk.inj hxy).1]
      · have hsite : siteConn (netGraph k) (openVertex N) (.inr (x, a)) (.inr (y, b)) :=
          .rel _ _ ⟨(SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hxy (Sum.inr.inj h), .inl hab⟩,
            by simpa [openVertex] using ha, by simpa [openVertex] using hb⟩
        exact hitPartition_apply.2 (Setoid.trans' _ (siteConn_inl_inr ha false)
          (Setoid.trans' _ hsite (Setoid.symm' _ (siteConn_inl_inr hb false))))
    exact fun h => hle h

/-- Adjacent ports are linked. -/
theorem hitPartition_mem_link_of_portAdj {N : Port → Finset (Fin k)} {x y : Port}
    (h : PortAdj N x y) : hitPartition N ∈ link x y :=
  (hitPartition_mem_link_iff N x y).2 (.rel _ _ h)

/-- A function of the ports that is constant along adjacent ports is constant along links. -/
theorem apply_eq_of_hitPartition_mem_link {α : Type*} {N : Port → Finset (Fin k)} (κ : Port → α)
    (hκ : ∀ x y, PortAdj N x y → κ x = κ y) {x y : Port} (h : hitPartition N ∈ link x y) :
    κ x = κ y :=
  Setoid.ker_def.1 (Setoid.eqvGen_le (s := Setoid.ker κ) hκ ((hitPartition_mem_link_iff N x y).1 h))

end SiteRegister

end Percolation
