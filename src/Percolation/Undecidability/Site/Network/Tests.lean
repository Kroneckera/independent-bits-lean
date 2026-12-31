/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Network.Links

/-!
# The deterministic facts on the site network

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Let `N` be the sets of open names at the ports.

* A full group that is displayed is synchronized (`exists_synchronized_of_notMem_collapse`).
  Synchronized groups are displayed beside one further port (`mem_display_of_synchronized`), and one
  synchronized group beside a second full group (`mem_display_singleton`).
* Two or three synchronized groups report the signs of their names on every designated link
  (`mem_groupReports_of_card_le`); four report equality on all links exactly when their names agree
  (`forall_mem_groupReports_one_iff`).
* A port reports exactly the signs of its names against synchronized opponents (`mem_signBit_iff`),
  and two synchronized groups keep their matching bits beside a further port
  (`mem_matchingReports`).
* The local tests do not feel the activation of one further port (`mem_event_update_iff`).

Every statement that two ports are not linked comes from a function of the ports that is constant
along adjacent ports (`apply_eq_of_hitPartition_mem_link`):

* the chunk, in a chunk in which all active ports lie in synchronized groups
  (`snd_fst_eq_of_mem_link`); so a group is displayed if one chunk is insulated in this way;
* the index corrected by a potential (`mem_reports_of_potential`): the reports of two or three
  synchronized groups, and of four groups with one name;
* the set of a port and its neighbours (`mem_link_iff_portAdj`): the reports of one port, also
  beside a further active port (`mem_link_mate_iff_portAdj`).
-/

@[expose] public section

open PosetLaws.Tools (rankSign rankSign_eq_one_iff rankSign_self)
open Finset

namespace Percolation

namespace SiteRegister

variable {k : ℕ} {N : Port → Finset (Fin k)}

/-! ### Displays -/

/-- If all active ports of the chunk `c` lie in synchronized groups, then the links of the ports of
this chunk stay in the chunk. -/
theorem snd_fst_eq_of_mem_link {c : Fin 3}
    (hc : ∀ y : Port, y.2.1 = c → (N y).Nonempty → ∃ n, Synchronized N y.1 n) {x y : Port}
    (hx : x.2.1 = c) (h : hitPartition N ∈ link x y) : y.2.1 = c := by
  have hκ (u v : Port) (huv : PortAdj N u v) (hu : u.2.1 = c) : v.2.1 = c := by
    by_cases h' : u.1 = v.1
    · obtain ⟨n, hn⟩ := hc u hu huv.nonempty_left
      exact absurd huv (hn.not_portAdj rfl h'.symm)
    · exact (huv.snd_fst_eq h').symm.trans hu
  exact (apply_eq_of_hitPartition_mem_link (fun z : Port => z.2.1 = c)
    (fun u v huv => propext ⟨hκ u v huv, hκ v u huv.symm⟩) h).mp hx

/-- If all active ports of some chunk lie in synchronized groups, then every group is displayed. -/
theorem notMem_collapse_of_insulated {c : Fin 3}
    (hc : ∀ y : Port, y.2.1 = c → (N y).Nonempty → ∃ n, Synchronized N y.1 n) (g : Fin 4) :
    hitPartition N ∉ collapse g := by
  intro h
  obtain ⟨x, y, -, hx, -, hy, hl⟩ := h c
  exact hy (snd_fst_eq_of_mem_link hc hx hl)

/-- A displayed full group is synchronized, whatever the other ports do. -/
theorem exists_synchronized_of_notMem_collapse {g : Fin 4}
    (hN : ∀ x : Port, x.1 = g → (N x).Nonempty) (h : hitPartition N ∉ collapse g) :
    ∃ c, Synchronized N g c := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, ∀ x y : Port, x.1 = g → x.2.1 = c → y.1 = g → y.2.1 ≠ c →
      hitPartition N ∉ link x y := by
    by_contra! hne
    exact h hne
  -- all names in the chunk `c` agree with all names outside
  have hadj {x y : Port} (hx : x.1 = g) (hxc : x.2.1 = c) (hy : y.1 = g) (hyc : y.2.1 ≠ c)
      {a b : Fin k} (ha : a ∈ N x) (hb : b ∈ N y) : a = b := by
    by_contra hab
    exact hc x y hx hxc hy hyc (hitPartition_mem_link_of_portAdj
      ((portAdj_iff_of_eq (hx.trans hy.symm)).2 ⟨hxc ▸ hyc.symm, a, ha, b, hb, hab⟩))
  obtain ⟨c', hc'⟩ := exists_ne c
  obtain ⟨a, ha⟩ := hN (g, c, 0) rfl
  obtain ⟨b, hb⟩ := hN (g, c', 0) rfl
  have hab : a = b := hadj (x := (g, c, 0)) (y := (g, c', 0)) rfl rfl rfl hc' ha hb
  refine ⟨a, fun x hx => (hN x hx).subset_singleton_iff.1 fun e he => mem_singleton.2 ?_⟩
  by_cases hxc : x.2.1 = c
  · exact (hadj (y := (g, c', 0)) hx hxc rfl hc' he hb).trans hab.symm
  · exact (hadj (x := (g, c, 0)) rfl rfl hx hxc ha he).symm

/-- Synchronized groups, and at most one port of another group, are displayed. -/
theorem mem_display_of_synchronized {S : Finset (Fin 4)} {c : Fin 4 → Fin k}
    (hS : ∀ g ∈ S, Synchronized N g (c g)) (hN : ∃ x, ∀ y, y.1 ∉ S → y ≠ x → N y = ∅) :
    hitPartition N ∈ display S := by
  obtain ⟨x, hx⟩ := hN
  obtain ⟨d, hd⟩ := exists_ne x.2.1
  refine fun g _ => notMem_collapse_of_insulated (c := d) (fun y hy hne => ?_) g
  by_cases hyS : y.1 ∈ S
  · exact ⟨c y.1, hS y.1 hyS⟩
  · refine absurd (hx y hyS ?_) hne.ne_empty
    rintro rfl
    exact hd hy.symm

/-- If all neighbours of the neighbours of `x` are `x`, then `x` is linked only to its
neighbours. -/
theorem mem_link_iff_portAdj {x y : Port} (h : ∀ u v, PortAdj N x u → PortAdj N u v → v = x)
    (hxy : y ≠ x) : hitPartition N ∈ link x y ↔ PortAdj N x y := by
  refine ⟨fun hl => ?_, hitPartition_mem_link_of_portAdj⟩
  have hκ (u v : Port) (huv : PortAdj N u v) : u = x ∨ PortAdj N x u → v = x ∨ PortAdj N x v := by
    rintro (rfl | hu)
    · exact .inr huv
    · exact .inl (h u v hu huv)
  exact ((apply_eq_of_hitPartition_mem_link (fun z => z = x ∨ PortAdj N x z)
    (fun u v huv => propext ⟨hκ u v huv, hκ v u huv.symm⟩) hl).mp (.inl rfl)).resolve_left hxy

/-- With two full groups a synchronized one is displayed: in the chunk in which the groups are
opposite its ports are isolated. -/
theorem mem_display_singleton {g g' : Fin 4} {c : Fin k} (hgg' : g ≠ g')
    (hN : ∀ y : Port, y.1 ≠ g → y.1 ≠ g' → N y = ∅) (hg : Synchronized N g c) :
    hitPartition N ∈ display {g} := by
  obtain ⟨d, rfl⟩ := exists_eq_opposite hgg'
  intro g₁ hg₁ hcol
  obtain rfl := mem_singleton.1 hg₁
  obtain ⟨x, y, hx, rfl, -, hy, hl⟩ := hcol d
  have hno (z : Port) : ¬PortAdj N x z := fun hxz => by
    by_cases hz : x.1 = z.1
    · exact hg.not_portAdj hx (hz.symm.trans hx) hxz
    · obtain ⟨hz₁, hz₂⟩ := ((portAdj_iff_of_ne hz).1 hxz).1
      rw [hx] at hz₁ hz₂
      exact hxz.nonempty_right.ne_empty (hN z hz₁ hz₂)
  refine hno y ((mem_link_iff_portAdj (fun u _ hu => absurd hu (hno u)) ?_).1 hl)
  rintro rfl
  exact hy rfl

/-! ### Reports of synchronized groups -/

/-- **Reports from a potential.** Let the groups in `S` be synchronized with the names `n`, and let
all other groups be empty in the chunk `c`. If the shifts of the signs of the names are the
differences of a function `θ` of the groups, then every port of the chunk `c` in a group of `S`
reports exactly the sign of the names against its opponents in `S`. -/
theorem mem_reports_of_potential {S : Finset (Fin 4)} {n : Fin 4 → Fin k} {c : Fin 3}
    (hS : ∀ g ∈ S, Synchronized N g (n g)) (hc : ∀ y : Port, y.2.1 = c → y.1 ∉ S → N y = ∅)
    {θ : Fin 4 → ZMod 13} (hθ : ∀ g ∈ S, ∀ g' ∈ S, Adjacent c g g' →
      signedShift c g g' (rankSign (n g) (n g')) = θ g' - θ g)
    {x : Port} {g : Fin 4} (hx : x.2.1 = c) (hxS : x.1 ∈ S) (hg : g ∈ S) (hxg : Opponent x g) :
    hitPartition N ∈ SiteRegister.reports x g (rankSign (n x.1) (n g)) := by
  have hactive {y : Port} (hy : y.2.1 = c) (hyN : (N y).Nonempty) : y.1 ∈ S := by
    by_contra h
    exact hyN.ne_empty (hc y hy h)
  -- the index corrected by the potential is constant along adjacent ports of the chunk `c`
  have hκ (y z : Port) (h : PortAdj N y z) (hy : y.2.1 = c) :
      z.2.1 = c ∧ y.2.2 - θ y.1 = z.2.2 - θ z.1 := by
    have hyS := hactive hy h.nonempty_left
    have hyz : y.1 ≠ z.1 := fun hyz => (hS y.1 hyS).not_portAdj rfl hyz.symm h
    have hz : z.2.1 = c := (h.snd_fst_eq hyz).symm.trans hy
    have hzS := hactive hz h.nonempty_right
    obtain ⟨hopp, a, ha, b, hb, hm⟩ := (portAdj_iff_of_ne hyz).1 h
    rw [hS y.1 hyS y rfl, mem_singleton] at ha
    rw [hS z.1 hzS z rfl, mem_singleton] at hb
    have hz₂ : z.2.2 = y.2.2 + signedShift c y.1 z.1 (rankSign (n y.1) (n z.1)) := by
      rw [← hy, ← ha, ← hb, ← mate_snd_snd, ← hm]
    rw [hθ y.1 hyS z.1 hzS (hy ▸ hopp)] at hz₂
    exact ⟨hz, by rw [hz₂]; abel⟩
  intro b
  constructor
  · intro hl
    have h := (apply_eq_of_hitPartition_mem_link
      (fun z : Port => z.2.1 = c ∧ x.2.2 - θ x.1 = z.2.2 - θ z.1)
      (fun y z h => propext ⟨fun ⟨hy, e⟩ => (hκ y z h hy).imp_right e.trans,
        fun ⟨hz, e⟩ => (hκ z y h.symm hz).imp_right e.trans⟩) hl).mp ⟨hx, rfl⟩
    have h₂ := h.2
    rw [mate_snd_snd, mate_fst, hx] at h₂
    refine signedShift_injective c x.1 g ?_
    rw [hθ x.1 hxS g hg (hx ▸ hxg)]
    linear_combination -h₂
  · rintro rfl
    exact hitPartition_mem_link_of_portAdj ((portAdj_mate_iff hxg (hS g hg) _).2
      ⟨n x.1, by rw [hS x.1 hxS x rfl]; exact mem_singleton_self _, rfl⟩)

/-- Two or three synchronized groups report their names on every designated link. -/
theorem mem_groupReports_of_card_le {S : Finset (Fin 4)} {c : Fin 4 → Fin k} (hcard : S.card ≤ 3)
    (hS : ∀ g ∈ S, Synchronized N g (c g)) (hN : ∀ y : Port, y.1 ∉ S → N y = ∅) {g g' : Fin 4}
    (hg : g ∈ S) (hg' : g' ∈ S) :
    hitPartition N ∈ groupReports g g' (rankSign (c g) (c g')) := by
  rintro x rfl hx
  obtain ⟨θ, hθ⟩ := exists_potential hcard c x.2.1
  exact mem_reports_of_potential hS (fun y _ => hN y) hθ rfl hg hg' hx

/-- Four synchronized groups report equality exactly when their names agree. -/
theorem forall_mem_groupReports_one_iff {c : Fin 4 → Fin k} (hN : ∀ g, Synchronized N g (c g)) :
    (∀ g g', g ≠ g' → hitPartition N ∈ groupReports g g' 1) ↔ ∀ g g', c g = c g' := by
  constructor
  · intro h g g'
    by_cases hgg' : g = g'
    · rw [hgg']
    obtain ⟨d, -, hd⟩ := exists_adjacent_ne hgg' 0
    have hlink : hitPartition N ∈ signBit (g, d, 0) g' (rankSign (c g) (c g')) :=
      hitPartition_mem_link_of_portAdj ((portAdj_mate_iff (x := (g, d, 0)) hd (hN g') _).2
        ⟨c g, by rw [hN g (g, d, 0) rfl]; exact mem_singleton_self _, rfl⟩)
    exact rankSign_eq_one_iff.1 ((h g g' hgg' (g, d, 0) rfl hd _).1 hlink)
  · rintro h g g' - x rfl hx
    have hrep := mem_reports_of_potential (N := N) (S := univ) (θ := 0) (fun g _ => hN g)
      (fun y _ hy => absurd (mem_univ y.1) hy)
      (fun g _ g' _ _ => by simp [h g g']) rfl (mem_univ x.1) (mem_univ g') hx
    rwa [h x.1 g', rankSign_self] at hrep

/-- The matching bits of two synchronized groups in the presence of one further port. -/
theorem mem_matchingReports {x : Port} {g g' : Fin 4} {c c' : Fin k} (hgg' : g ≠ g')
    (hg : Synchronized N g c) (hg' : Synchronized N g' c')
    (hN : ∀ y : Port, y.1 ≠ g → y.1 ≠ g' → y ≠ x → N y = ∅) :
    hitPartition N ∈ matchingReports g g' (rankSign c c') := by
  intro b
  constructor
  · -- a chunk without the further port
    intro hm
    obtain ⟨d, hdx, hd⟩ := exists_adjacent_ne hgg' x.2.1
    let n (h : Fin 4) : Fin k := if h = g then c else c'
    have hng : n g = c := ite_eq_left rfl
    have hng' : n g' = c' := ite_eq_right hgg'.symm
    have hS : ∀ h ∈ ({g, g'} : Finset (Fin 4)), Synchronized N h (n h) := by
      simpa [hng, hng'] using ⟨hg, hg'⟩
    have hc (y : Port) (hy : y.2.1 = d) (hyS : y.1 ∉ ({g, g'} : Finset (Fin 4))) : N y = ∅ := by
      rw [mem_insert, mem_singleton, not_or] at hyS
      refine hN y hyS.1 hyS.2 ?_
      rintro rfl
      exact hdx hy.symm
    obtain ⟨θ, hθ⟩ := exists_potential (card_le_two.trans (by norm_num)) n d
    have h := mem_reports_of_potential hS hc hθ (x := (g, d, 0)) rfl (mem_insert_self g _)
      (mem_insert_of_mem (mem_singleton_self g')) hd
    rw [hng, hng'] at h
    exact (h b).1 (hm (g, d, 0) rfl hd)
  · rintro rfl y hy hyg
    refine hitPartition_mem_link_of_portAdj ((portAdj_mate_iff hyg hg' _).2 ⟨c, ?_, rfl⟩)
    rw [hg y hy]
    exact mem_singleton_self c

/-! ### Reports of one port -/

/-- A port whose opponents in `S` are synchronized, all other ports being empty, is linked only to
its neighbours. -/
theorem mem_link_iff_portAdj_of_star {x : Port} {S : Finset (Fin 4)}
    (hS : ∀ g ∈ S, Opponent x g ∧ ∃ c, Synchronized N g c)
    (hN : ∀ y : Port, y.1 ∉ S → y ≠ x → N y = ∅) {y : Port} (hxy : y ≠ x) :
    hitPartition N ∈ link x y ↔ PortAdj N x y := by
  have hS' {u : Port} (hux : u ≠ x) (hu : (N u).Nonempty) : Opponent x u.1 ∧
      ∃ c, Synchronized N u.1 c := by
    by_cases h : u.1 ∈ S
    · exact hS _ h
    · exact absurd (hN u h hux) hu.ne_empty
  refine mem_link_iff_portAdj (fun u v hxu huv => ?_) hxy
  by_contra hvx
  obtain ⟨hu, c, hc⟩ := hS' hxu.symm.ne hxu.nonempty_right
  have hv := (hS' hvx huv.nonempty_right).1
  -- `x`, `u` and `v` lie in one chunk and in three groups that are adjacent in pairs
  by_cases h : u.1 = v.1
  · exact hc.not_portAdj rfl h.symm huv
  · have huv' : Adjacent u.2.1 u.1 v.1 := ((portAdj_iff_of_ne h).1 huv).1
    rw [← hxu.snd_fst_eq hu.ne] at huv'
    exact not_adjacent_of_adjacent_of_adjacent hu huv' hv

/-- A port reports exactly its names to synchronized opponents. -/
theorem mem_signBit_iff {x : Port} {S : Finset (Fin 4)} {c : Fin 4 → Fin k}
    (hS : ∀ g ∈ S, Opponent x g ∧ Synchronized N g (c g))
    (hN : ∀ y : Port, y.1 ∉ S → y ≠ x → N y = ∅) {g : Fin 4} (hg : g ∈ S) (a : Fin 3) :
    hitPartition N ∈ signBit x g a ↔ ∃ d ∈ N x, rankSign d (c g) = a := by
  have hne : mate x g a ≠ x := fun h => (hS g hg).1.ne (by rw [← h, mate_fst])
  rw [signBit, mem_link_iff_portAdj_of_star (fun g hg => ⟨(hS g hg).1, _, (hS g hg).2⟩) hN hne,
    portAdj_mate_iff (hS g hg).1 (hS g hg).2]

/-- **A further port does not change the designated links.** Let `g` be a synchronized opponent of
`x`, and let `x` and `y` be the only other active ports. Then `x` is linked to a designated port of
`g` only if the two are adjacent: a detour through `y` needs two common neighbours of `x` and `y`
in `g`. -/
theorem mem_link_mate_iff_portAdj {x y : Port} {g : Fin 4} {c : Fin k} (hx : Opponent x g)
    (hg : Synchronized N g c) (hy : y.1 ≠ g) (hN : ∀ z : Port, z.1 ≠ g → z ≠ x → z ≠ y → N z = ∅)
    (a : Fin 3) : hitPartition N ∈ link x (mate x g a) ↔ PortAdj N x (mate x g a) := by
  refine ⟨fun hl => ?_, hitPartition_mem_link_of_portAdj⟩
  by_contra hnot
  have hg' {u v : Port} (h : PortAdj N u v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x)
      (hvy : v ≠ y) : False := by
    have hmem {w : Port} (hw : (N w).Nonempty) (hwx : w ≠ x) (hwy : w ≠ y) : w.1 = g := by
      by_contra hwg
      exact hw.ne_empty (hN w hwg hwx hwy)
    exact hg.not_portAdj (hmem h.nonempty_left hux huy) (hmem h.nonempty_right hvx hvy) h
  have hgm : (mate x g a).1 = g := mate_fst x g a
  have hmx : mate x g a ≠ x := fun h => hx.ne (by rw [← h, mate_fst])
  have hmy : mate x g a ≠ y := fun h => hy (by rw [← h, mate_fst])
  -- a port that is linked to `x` is a neighbour of `x` or of `y`
  have hym : PortAdj N y (mate x g a) := by
    have hκ (u v : Port) (huv : PortAdj N u v) :
        (u = x ∨ u = y ∨ PortAdj N x u ∨ PortAdj N y u) →
          v = x ∨ v = y ∨ PortAdj N x v ∨ PortAdj N y v := by
      intro hu
      by_contra! hv
      refine hg' huv ?_ ?_ hv.1 hv.2.1
      · rintro rfl
        exact hv.2.2.1 huv
      · rintro rfl
        exact hv.2.2.2 huv
    have h := (apply_eq_of_hitPartition_mem_link
      (fun z => z = x ∨ z = y ∨ PortAdj N x z ∨ PortAdj N y z)
      (fun u v huv => propext ⟨hκ u v huv, hκ v u huv.symm⟩) hl).mp (.inl rfl)
    exact ((h.resolve_left hmx).resolve_left hmy).resolve_left hnot
  have hyg : y.1 ≠ (mate x g a).1 := hgm.symm ▸ hy
  have hyx : y.2.1 = x.2.1 := (hym.snd_fst_eq hyg).trans (mate_snd_fst x g a)
  have hyo : Adjacent x.2.1 y.1 g := by
    have h : Adjacent y.2.1 y.1 (mate x g a).1 := ((portAdj_iff_of_ne hyg).1 hym).1
    rwa [hyx, hgm] at h
  have hne : y ≠ x := by
    rintro rfl
    exact hnot hym
  -- `x` and `y` are not adjacent, because their groups are both adjacent to `g`
  have hxy : ¬PortAdj N x y := fun h => by
    by_cases hxy : x.1 = y.1
    · exact ((portAdj_iff_of_eq hxy).1 h).1 hyx.symm
    · exact not_adjacent_of_adjacent_of_adjacent ((portAdj_iff_of_ne hxy).1 h).1 hyo hx
  by_cases hz : ∃ z, PortAdj N x z ∧ PortAdj N y z
  · -- the designated port and a common neighbour are two common designated ports of `x` and `y`
    obtain ⟨z, hxz, hyz⟩ := hz
    have hzg : z.1 = g := by
      by_contra hzg
      refine hxz.nonempty_right.ne_empty (hN z hzg hxz.symm.ne ?_)
      rintro rfl
      exact hxy hxz
    obtain ⟨-, a₁, -, b₁, -, hz₁⟩ := (portAdj_iff_of_ne (hzg.symm ▸ hx.ne)).1 hxz
    obtain ⟨-, a₂, -, b₂, -, hz₂⟩ := (portAdj_iff_of_ne (hzg.symm ▸ hy)).1 hyz
    obtain ⟨-, a₃, -, b₃, -, hz₃⟩ := (portAdj_iff_of_ne hyg).1 hym
    rw [hzg] at hz₁ hz₂
    rw [hgm] at hz₃
    have h₁ := congrArg (fun w : Port => w.2.2) hz₃
    have h₂ := congrArg (fun w : Port => w.2.2) (hz₁.symm.trans hz₂)
    simp only [mate_snd_snd, hyx] at h₁ h₂
    have h : a = rankSign a₁ b₁ := sign_eq_of_two_common_mates (d := x.2.2 - y.2.2) hx hyo
      (fun h h' => hne (Prod.ext h.symm (Prod.ext hyx (sub_eq_zero.1 h').symm)))
      (by linear_combination h₁) (by linear_combination h₂)
    exact hnot (h ▸ hz₁ ▸ hxz)
  · -- without a common neighbour the neighbours of `x` have no other neighbours
    refine hnot ((mem_link_iff_portAdj (fun u v hxu huv => ?_) hmx).1 hl)
    by_contra hvx
    refine hg' huv hxu.symm.ne ?_ hvx ?_
    · rintro rfl
      exact hxy hxu
    · rintro rfl
      exact hz ⟨u, hxu, huv.symm⟩

/-! ### Insensitivity -/

/-- A change at a port of another group does not affect the synchronization of a group. -/
theorem synchronized_update_iff {g : Fin 4} {c : Fin k} {y : Port} (hy : y.1 ≠ g)
    (A : Finset (Fin k)) : Synchronized (Function.update N y A) g c ↔ Synchronized N g c := by
  refine forall₂_congr fun x hx => ?_
  rw [Function.update_of_ne]
  rintro rfl
  exact hy hx

/-- A full group that is not synchronized is collapsed, also after a change at a port of another
group. -/
theorem mem_collapse_update_of_not_synchronized {g : Fin 4} {y : Port} (hy : y.1 ≠ g)
    (hN : ∀ x : Port, x.1 = g → (N x).Nonempty) (h : ¬∃ c, Synchronized N g c)
    (A : Finset (Fin k)) :
    hitPartition (Function.update N y A) ∈ collapse g ∧ hitPartition N ∈ collapse g := by
  constructor <;> by_contra h'
  · obtain ⟨c, hc⟩ := exists_synchronized_of_notMem_collapse (fun x hx => by
      rw [Function.update_of_ne (by rintro rfl; exact hy hx)]
      exact hN x hx) h'
    exact h ⟨c, (synchronized_update_iff hy A).1 hc⟩
  · exact h (exists_synchronized_of_notMem_collapse hN h')

/-- Two synchronized groups and one further port: both groups are displayed, and the matching bits
are those of the names. -/
theorem notMem_collapse_and_matching_iff {g g' : Fin 4} {c c' : Fin k} (hgg' : g ≠ g')
    (hg : Synchronized N g c) (hg' : Synchronized N g' c') {y : Port}
    (hN : ∀ z : Port, z.1 ≠ g → z.1 ≠ g' → z ≠ y → N z = ∅) :
    hitPartition N ∉ collapse g ∧ hitPartition N ∉ collapse g' ∧
      ∀ a, hitPartition N ∈ matching g g' a ↔ a = rankSign c c' := by
  have h : hitPartition N ∈ display {g, g'} :=
    mem_display_of_synchronized (c := fun h => if h = g then c else c')
      (by simp [hg, hg', hgg'.symm]) ⟨y, fun z hz hzy => by
        simp only [mem_insert, mem_singleton, not_or] at hz
        exact hN z hz.1 hz.2 hzy⟩
  exact ⟨h g (by simp), h g' (by simp), mem_matchingReports hgg' hg hg' hN⟩

/-- A synchronized group is displayed in the presence of two further active ports: one of its
chunks meets neither. -/
theorem notMem_collapse_of_two {g : Fin 4} {c : Fin k} (hg : Synchronized N g c) {x y : Port}
    (hN : ∀ z : Port, z.1 ≠ g → z ≠ x → z ≠ y → N z = ∅) : hitPartition N ∉ collapse g := by
  obtain ⟨d, hdx, hdy⟩ : ∃ d : Fin 3, d ≠ x.2.1 ∧ d ≠ y.2.1 := by
    generalize x.2.1 = a, y.2.1 = b
    revert a b
    decide
  refine notMem_collapse_of_insulated (c := d) (fun z hz hzN => ?_) g
  by_cases hzg : z.1 = g
  · exact ⟨c, hzg ▸ hg⟩
  · exact absurd (hN z hzg (by rintro rfl; exact hdx hz.symm) (by rintro rfl; exact hdy hz.symm))
      hzN.ne_empty

/-- Local tests ignore one further active port. -/
theorem mem_event_update_iff {J : LocalTest} (hJ : J.Admissible) {y : Port} (hy : y ∉ J.active)
    (hN : ∀ x, (N x).Nonempty ↔ x ∈ J.active) (A : Finset (Fin k)) :
    hitPartition (Function.update N y A) ∈ J.event ↔ hitPartition N ∈ J.event := by
  have hNe (x : Port) (hx : x ∉ J.active) : N x = ∅ := by
    rwa [← hN, not_nonempty_iff_eq_empty] at hx
  -- one full group and at most one further port
  have key₁ {g : Fin 4} (x : Port) (hA : ∀ z : Port, z.1 = g → z ∈ J.active)
      (hA' : ∀ z ∈ J.active, z.1 = g ∨ z = x) :
      (hitPartition (Function.update N y A) ∈ collapse g ∧ hitPartition N ∈ collapse g) ∨
        ∃ c, Synchronized N g c ∧ hitPartition (Function.update N y A) ∉ collapse g ∧
          hitPartition N ∉ collapse g := by
    have hyg : y.1 ≠ g := fun h => hy (hA y h)
    by_cases h : ∃ c, Synchronized N g c
    · obtain ⟨c, hc⟩ := h
      have hz (z : Port) (hzg : z.1 ≠ g) (hzx : z ≠ x) : N z = ∅ :=
        hNe z fun h => (hA' z h).elim hzg hzx
      exact .inr ⟨c, hc, notMem_collapse_of_two ((synchronized_update_iff hyg A).2 hc)
        (x := x) (y := y) fun z hzg hzx hzy => by rw [Function.update_of_ne hzy, hz z hzg hzx],
        notMem_collapse_of_two hc (x := x) (y := x) fun z hzg hzx _ => hz z hzg hzx⟩
    · exact .inl (mem_collapse_update_of_not_synchronized hyg (fun x hx => (hN x).2 (hA x hx)) h A)
  -- two full groups
  have key₂ {g g' : Fin 4} (hgg' : g ≠ g') (hA : ∀ z, z ∈ J.active ↔ z.1 = g ∨ z.1 = g')
      (a : Fin 3) : (hitPartition (Function.update N y A) ∈ collapse g ∪ collapse g' ∧
        hitPartition N ∈ collapse g ∪ collapse g') ∨
      (hitPartition (Function.update N y A) ∉ collapse g ∪ collapse g' ∧
        hitPartition N ∉ collapse g ∪ collapse g' ∧
        (hitPartition (Function.update N y A) ∈ matching g g' a ↔
          hitPartition N ∈ matching g g' a)) := by
    have hyg : y.1 ≠ g ∧ y.1 ≠ g' := by simpa [hA] using hy
    by_cases h : ∃ c, Synchronized N g c
    · by_cases h' : ∃ c, Synchronized N g' c
      · obtain ⟨c, hc⟩ := h
        obtain ⟨c', hc'⟩ := h'
        have hz (z : Port) (hzg : z.1 ≠ g) (hzg' : z.1 ≠ g') : N z = ∅ :=
          hNe z (by simp [hA, hzg, hzg'])
        have h₁ := notMem_collapse_and_matching_iff hgg' hc hc' (y := y) fun z hzg hzg' _ =>
          hz z hzg hzg'
        have h₂ := notMem_collapse_and_matching_iff hgg' ((synchronized_update_iff hyg.1 A).2 hc)
          ((synchronized_update_iff hyg.2 A).2 hc') (y := y) fun z hzg hzg' hzy => by
            rw [Function.update_of_ne hzy, hz z hzg hzg']
        exact .inr ⟨not_or.2 ⟨h₂.1, h₂.2.1⟩, not_or.2 ⟨h₁.1, h₁.2.1⟩,
          (h₂.2.2 a).trans (h₁.2.2 a).symm⟩
      · have := mem_collapse_update_of_not_synchronized hyg.2
          (fun x hx => (hN x).2 ((hA x).2 (.inr hx))) h' A
        exact .inl ⟨.inr this.1, .inr this.2⟩
    · have := mem_collapse_update_of_not_synchronized hyg.1
        (fun x hx => (hN x).2 ((hA x).2 (.inl hx))) h A
      exact .inl ⟨.inl this.1, .inl this.2⟩
  cases J with
  | collapse₁ g =>
    rcases key₁ (g := g) y (by simp [LocalTest.active]) (by simp +contextual [LocalTest.active])
      with h | ⟨_, -, h⟩
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1 h.2
  | collapse₂ g g' =>
    rcases key₂ hJ (by simp [LocalTest.active]) 0 with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1 h.2.1
  | matched g g' a =>
    rcases key₂ hJ (by simp [LocalTest.active]) a with h | h
    · exact iff_of_true (.inl h.1) (.inl h.2)
    · exact or_congr (iff_of_false h.1 h.2.1) h.2.2
  | centered x g =>
    rcases key₁ (g := g) x (by simp +contextual [LocalTest.active])
      (by simp +contextual [LocalTest.active, or_comm]) with h | ⟨_, -, h⟩
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1 h.2
  | signed x g a =>
    have hyx : y ≠ x := by rintro rfl; simp [LocalTest.active] at hy
    have hyg : y.1 ≠ g := fun h => by simp [LocalTest.active, h] at hy
    rcases key₁ (g := g) x (by simp +contextual [LocalTest.active])
      (by simp +contextual [LocalTest.active, or_comm]) with h | ⟨c, hc, h⟩
    · exact iff_of_true (.inl h.1) (.inl h.2)
    · refine or_congr (iff_of_false h.1 h.2) ?_
      have hz (z : Port) (hzg : z.1 ≠ g) (hzx : z ≠ x) : N z = ∅ :=
        hNe z (by simp [LocalTest.active, hzg, hzx])
      have hc' := (synchronized_update_iff hyg A).2 hc
      rw [signBit, mem_link_mate_iff_portAdj hJ hc' hyg (fun z hzg hzx hzy => by
          rw [Function.update_of_ne hzy, hz z hzg hzx]) a,
        mem_link_mate_iff_portAdj hJ hc hyg (fun z hzg hzx _ => hz z hzg hzx) a,
        portAdj_mate_iff hJ hc', portAdj_mate_iff hJ hc, Function.update_of_ne hyx.symm]

end SiteRegister

end Percolation
