/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Network.Basic
public import Percolation.Undecidability.Site.Network.Names
public import Percolation.Undecidability.Site.Ports

/-!
# Adjacent ports in the site network

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

* `exists_potential`: if one group is absent, the shifts that are given by names are the
  differences of a function of the groups.
* `portAdj_iff_of_ne`, `portAdj_iff_of_eq`: adjacency of ports in different groups and in one group;
  a synchronized group has no inner adjacency (`Synchronized.not_portAdj`).
-/

@[expose] public section

open PosetLaws.Tools (rankSign rankSign_comm)
open Finset

namespace Percolation

namespace SiteRegister

variable {k : ℕ}

/-! ### Potentials -/

/-- **Potentials.** If one of the four groups is not in `S`, then in a chunk `c` the shifts of the
signs of the names `n` between adjacent groups of `S` are the differences of one function. -/
theorem exists_potential {S : Finset (Fin 4)} (hS : S.card ≤ 3) (n : Fin 4 → Fin k) (c : Fin 3) :
    ∃ θ : Fin 4 → ZMod 13, ∀ g ∈ S, ∀ g' ∈ S, Adjacent c g g' →
      signedShift c g g' (rankSign (n g) (n g')) = θ g' - θ g := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Fin 4, g₀ ∉ S := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    rw [Finset.eq_univ_of_forall hcon, Finset.card_univ, Fintype.card_fin] at hS
    omega
  obtain ⟨m, hm⟩ : ∃ m : Fin 4, m = opposite c g₀ := ⟨_, rfl⟩
  refine ⟨fun g => if g = m then 0 else signedShift c m g (rankSign (n m) (n g)), ?_⟩
  intro g hg g' hg' hadj
  dsimp only
  have hgg₀ : g ≠ g₀ := fun e => hg₀ (e ▸ hg)
  have hgg₀' : g' ≠ g₀ := fun e => hg₀ (e ▸ hg')
  rcases adjacent_touches_opposite c g₀ g g' hgg₀ hgg₀' hadj with h | h
  · have hgm : g = m := h.trans hm.symm
    have hg'm : g' ≠ m := fun e => hadj.1 (e.trans hgm.symm)
    simp only [hgm, hg'm, ↓reduceIte, sub_zero]
  · have h' : g' = m := h.trans hm.symm
    have hgm : g ≠ m := fun e => hadj.1 (h'.trans e.symm)
    simp only [hgm, h', ↓reduceIte, zero_sub]
    rw [rankSign_comm (n m) (n g), signedShift_revSign (Ne.symm hgm)]

/-! ### Adjacent ports -/

/-- Adjacency of sites is symmetric. -/
theorem SiteAdj.symm {u v : Port × Fin k} (h : SiteAdj u v) : SiteAdj v u := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨hopp, hv⟩
  · exact Or.inl ⟨h1.symm, h2.symm, h3.symm⟩
  · have hc : v.1.2.1 = u.1.2.1 := by rw [hv, mate_snd_fst]
    have hne : u.1.1 ≠ v.1.1 := Opponent.ne hopp
    refine Or.inr ⟨?_, ?_⟩
    · change Adjacent v.1.2.1 v.1.1 u.1.1
      rw [hc]
      exact Adjacent.symm hopp
    · rw [rankSign_comm, hv]
      exact (mate_mate hne _).symm

/-- Adjacency of ports is symmetric. -/
theorem PortAdj.symm {N : Port → Finset (Fin k)} {x y : Port} (h : PortAdj N x y) :
    PortAdj N y x :=
  let ⟨a, ha, b, hb, hab⟩ := h
  ⟨b, hb, a, ha, hab.symm⟩

/-- Adjacent ports carry open names. -/
theorem PortAdj.nonempty_left {N : Port → Finset (Fin k)} {x y : Port} (h : PortAdj N x y) :
    (N x).Nonempty :=
  let ⟨a, ha, _⟩ := h
  ⟨a, ha⟩

/-- Adjacent ports carry open names. -/
theorem PortAdj.nonempty_right {N : Port → Finset (Fin k)} {x y : Port} (h : PortAdj N x y) :
    (N y).Nonempty :=
  h.symm.nonempty_left

/-- Ports of one group are adjacent if they lie in different chunks and carry different names. -/
theorem portAdj_iff_of_eq {N : Port → Finset (Fin k)} {x y : Port} (h : x.1 = y.1) :
    PortAdj N x y ↔ x.2.1 ≠ y.2.1 ∧ ∃ a ∈ N x, ∃ b ∈ N y, a ≠ b := by
  constructor
  · rintro ⟨a, ha, b, hb, h1 | ⟨hopp, -⟩⟩
    · exact ⟨h1.2.1, a, ha, b, hb, h1.2.2⟩
    · exact (Opponent.ne hopp h).elim
  · rintro ⟨hc, a, ha, b, hb, hab⟩
    exact ⟨a, ha, b, hb, Or.inl ⟨h, hc, hab⟩⟩

/-- No port is adjacent to itself. -/
theorem PortAdj.ne {N : Port → Finset (Fin k)} {x y : Port} (h : PortAdj N x y) : x ≠ y := by
  rintro rfl
  exact ((portAdj_iff_of_eq rfl).1 h).1 rfl

/-- Ports of different groups are adjacent if one is designated for a sign of names of the two. -/
theorem portAdj_iff_of_ne {N : Port → Finset (Fin k)} {x y : Port} (h : x.1 ≠ y.1) :
    PortAdj N x y ↔ Opponent x y.1 ∧ ∃ a ∈ N x, ∃ b ∈ N y, y = mate x y.1 (rankSign a b) := by
  constructor
  · rintro ⟨a, ha, b, hb, h1 | ⟨hopp, hy⟩⟩
    · exact (h h1.1).elim
    · exact ⟨hopp, a, ha, b, hb, hy⟩
  · rintro ⟨hopp, a, ha, b, hb, hy⟩
    exact ⟨a, ha, b, hb, Or.inr ⟨hopp, hy⟩⟩

/-- The designated ports of a synchronized opponent that are adjacent to `x`. -/
theorem portAdj_mate_iff {N : Port → Finset (Fin k)} {x : Port} {g : Fin 4} {c : Fin k}
    (hx : Opponent x g) (hg : Synchronized N g c) (a : Fin 3) :
    PortAdj N x (mate x g a) ↔ ∃ d ∈ N x, rankSign d c = a := by
  have hgl : (mate x g a).1 = g := mate_fst x g a
  have hne : x.1 ≠ (mate x g a).1 := by
    rw [hgl]
    exact Opponent.ne hx
  rw [portAdj_iff_of_ne hne, hgl]
  constructor
  · rintro ⟨-, d, hd, b, hb, hy⟩
    have hbc : b = c := by
      rw [hg _ hgl] at hb
      exact Finset.mem_singleton.1 hb
    have hab : a = rankSign d b := mate_injective x g hy
    exact ⟨d, hd, by rw [hbc] at hab; exact hab.symm⟩
  · rintro ⟨d, hd, hdc⟩
    refine ⟨hx, d, hd, c, ?_, ?_⟩
    · rw [hg _ hgl]
      exact Finset.mem_singleton_self c
    · rw [hdc]

/-- Adjacent ports of different groups lie in one chunk. -/
theorem PortAdj.snd_fst_eq {N : Port → Finset (Fin k)} {x y : Port} (h : PortAdj N x y)
    (hxy : x.1 ≠ y.1) : x.2.1 = y.2.1 := by
  obtain ⟨-, a, -, b, -, hy⟩ := (portAdj_iff_of_ne hxy).1 h
  rw [hy, mate_snd_fst]

/-- A synchronized group has no inner adjacency. -/
theorem Synchronized.not_portAdj {N : Port → Finset (Fin k)} {g : Fin 4} {c : Fin k}
    (hg : Synchronized N g c) {x y : Port} (hx : x.1 = g) (hy : y.1 = g) : ¬PortAdj N x y := by
  rw [portAdj_iff_of_eq (hx.trans hy.symm), hg x hx, hg y hy]
  simp

end SiteRegister

end Percolation
