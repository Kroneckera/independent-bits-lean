/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.Network.Tests

/-!
# Displayed patterns of the site network in terms of names

Outline: `GUIDE.md` §10.11. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorem 6.3.

Let `g : Fin m → Fin 4` list some of the groups. The events of the tables of `IsRegisterLaw` are
read off the open names `N x` at the ports as follows.

* `mem_pattern_display_iff`, `mem_pattern_display_port_iff`: exactly the groups `g i`, and possibly
  one further port, are active and all of them are displayed, if and only if every group `g i`
  carries one name `n i` and the other ports are empty.
* `mem_groupReports_iff_rankSign`: up to three groups report the signs of their names.
* `mem_signBit_iff_rankSign`, `mem_reports_iff_rankSign`: a further port reports the signs of its
  names against the names of its opponents.
* `mem_matching_iff_rankSign`: the matching bits of two groups in the presence of a further port.
-/

@[expose] public section

open PosetLaws.Tools (rankSign)
open Finset

namespace Percolation

namespace SiteRegister

variable {k m : ℕ} {N : Port → Finset (Fin k)} {g : Fin m → Fin 4}

/-! ### Patterns -/

/-- The pattern of active ports: exactly the ports of `A` carry open names. -/
theorem mem_activePattern_iff {A : Finset Port} :
    hitPartition N ∈ activePattern A ↔ ∀ x, (N x).Nonempty ↔ x ∈ A :=
  forall_congr' fun x => iff_congr (hitPartition_mem_guard_iff N x) Iff.rfl

/-- Names of the groups `g i`, as names of all groups. -/
theorem exists_synchronized_extend (hk : 0 < k) (hg : g.Injective) {n : Fin m → Fin k}
    (hn : ∀ i, Synchronized N (g i) (n i)) :
    ∃ c : Fin 4 → Fin k, (∀ i, c (g i) = n i) ∧ ∀ h ∈ univ.image g, Synchronized N h (c h) := by
  have hc (i : Fin m) : Function.extend g n (fun _ => ⟨0, hk⟩) (g i) = n i := hg.extend_apply _ _ i
  refine ⟨_, hc, fun h hh => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hh
  rw [hc i]
  exact hn i

/-- The displayed pattern of the groups `g i` and of a set `B` of at most one further port. -/
private theorem mem_pattern_display_union_iff (hk : 0 < k) (hg : g.Injective) {B : Finset Port}
    {x : Port} (hx : B ⊆ {x}) :
    hitPartition N ∈ activePattern (B ∪ groupPorts (univ.image g)) ∩ display (univ.image g) ↔
      (∀ y ∈ B, (N y).Nonempty) ∧ (∀ y ∉ B, (∀ i, y.1 ≠ g i) → N y = ∅) ∧
        ∃ n : Fin m → Fin k, ∀ i, Synchronized N (g i) (n i) := by
  rw [Set.mem_inter_iff, mem_activePattern_iff]
  simp only [mem_union, mem_groupPorts, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hA, hD⟩
    refine ⟨fun y hy => (hA y).2 (.inl hy), fun y hy hyg => ?_, ?_⟩
    · rw [← not_nonempty_iff_eq_empty, hA]
      exact fun h => h.elim hy fun ⟨i, hi⟩ => hyg i hi.symm
    · have h (i : Fin m) : ∃ c, Synchronized N (g i) c :=
        exists_synchronized_of_notMem_collapse (fun y hy => (hA y).2 (.inr ⟨i, hy.symm⟩))
          (hD (g i) (mem_image_of_mem g (mem_univ i)))
      choose n hn using h
      exact ⟨n, hn⟩
  · rintro ⟨hB₁, hN, n, hn⟩
    refine ⟨fun y => ?_, ?_⟩
    · by_cases hy : y ∈ B
      · exact iff_of_true (hB₁ y hy) (.inl hy)
      · by_cases hyg : ∃ i, g i = y.1
        · obtain ⟨i, hi⟩ := hyg
          exact iff_of_true (hn i y hi.symm ▸ singleton_nonempty _) (.inr ⟨i, hi⟩)
        · rw [hN y hy fun i hi => hyg ⟨i, hi.symm⟩]
          exact iff_of_false not_nonempty_empty (not_or.2 ⟨hy, hyg⟩)
    · obtain ⟨c, -, hc⟩ := exists_synchronized_extend hk hg hn
      exact mem_display_of_synchronized hc ⟨x, fun y hy hyx =>
        hN y (fun h => hyx (mem_singleton.1 (hx h))) fun i hi =>
          hy (hi ▸ mem_image_of_mem g (mem_univ i))⟩

/-- The displayed patterns of the full groups `g i`: every group carries one name. -/
theorem mem_pattern_display_iff (hk : 0 < k) (hg : g.Injective) :
    hitPartition N ∈ activePattern (groupPorts (univ.image g)) ∩ display (univ.image g) ↔
      (∀ x : Port, (∀ i, x.1 ≠ g i) → N x = ∅) ∧
        ∃ n : Fin m → Fin k, ∀ i, Synchronized N (g i) (n i) := by
  simpa using mem_pattern_display_union_iff (N := N) hk hg (B := ∅)
    (empty_subset {((0, 0, 0) : Port)})

/-- The same with one further active port `x`. -/
theorem mem_pattern_display_port_iff (hk : 0 < k) (hg : g.Injective) {x : Port} :
    hitPartition N ∈ activePattern (insert x (groupPorts (univ.image g))) ∩
        display (univ.image g) ↔
      (N x).Nonempty ∧ (∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅) ∧
        ∃ n : Fin m → Fin k, ∀ i, Synchronized N (g i) (n i) := by
  simpa only [singleton_union, mem_singleton, forall_eq] using
    mem_pattern_display_union_iff (N := N) hk hg (B := {x}) Subset.rfl

/-- Two full groups, of which `g` is displayed: the group `g` carries one name. -/
theorem mem_pattern_display_singleton_iff {g g' : Fin 4} (hgg' : g ≠ g') :
    hitPartition N ∈ activePattern (groupPorts {g, g'}) ∩ display {g} ↔
      (∀ x : Port, x.1 = g' → (N x).Nonempty) ∧
        (∀ x : Port, x.1 ≠ g → x.1 ≠ g' → N x = ∅) ∧ ∃ c, Synchronized N g c := by
  rw [Set.mem_inter_iff, mem_activePattern_iff]
  simp only [mem_groupPorts, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hA, hD⟩
    refine ⟨fun x hx => (hA x).2 (.inr hx), fun x hx hx' => ?_,
      exists_synchronized_of_notMem_collapse (fun x hx => (hA x).2 (.inl hx))
        (hD g (mem_singleton_self g))⟩
    rw [← not_nonempty_iff_eq_empty, hA]
    exact not_or.2 ⟨hx, hx'⟩
  · rintro ⟨h', hN, c, hc⟩
    refine ⟨fun x => ?_, mem_display_singleton hgg' hN hc⟩
    by_cases hx : x.1 = g
    · exact iff_of_true (hc x hx ▸ singleton_nonempty _) (.inl hx)
    · by_cases hx' : x.1 = g'
      · exact iff_of_true (h' x hx') (.inr hx')
      · rw [hN x hx hx']
        exact iff_of_false not_nonempty_empty (not_or.2 ⟨hx, hx'⟩)

/-! ### Reports -/

/-- The exact reports of two groups are unique. -/
theorem eq_of_mem_groupReports {π : Setoid RegTerminal} {g g' : Fin 4} (hgg' : g ≠ g')
    {a b : Fin 3} (ha : π ∈ groupReports g g' a) (hb : π ∈ groupReports g g' b) : a = b := by
  obtain ⟨d, -, hd⟩ := exists_adjacent_ne hgg' 0
  exact (hb (g, d, 0) rfl hd a).1 ((ha (g, d, 0) rfl hd a).2 rfl)

/-- Up to three groups with one name each report exactly the signs of their names. -/
theorem mem_groupReports_iff_rankSign (hk : 0 < k) (hg : g.Injective) (hm : m ≤ 3)
    {n : Fin m → Fin k} (hN : ∀ x : Port, (∀ i, x.1 ≠ g i) → N x = ∅)
    (hn : ∀ i, Synchronized N (g i) (n i)) {i j : Fin m} (hij : i ≠ j) (a : Fin 3) :
    hitPartition N ∈ groupReports (g i) (g j) a ↔ rankSign (n i) (n j) = a := by
  obtain ⟨c, hc, hS⟩ := exists_synchronized_extend hk hg hn
  have h := mem_groupReports_of_card_le (card_image_le.trans (by simpa using hm)) hS
    (fun y hy => hN y fun i hi => hy (hi ▸ mem_image_of_mem g (mem_univ i)))
    (mem_image_of_mem g (mem_univ i)) (mem_image_of_mem g (mem_univ j))
  rw [hc, hc] at h
  exact ⟨fun ha => eq_of_mem_groupReports (hg.ne hij) h ha, fun ha => ha ▸ h⟩

variable {x : Port} {n : Fin m → Fin k}

/-- The sign bits of a port against opponents with one name each: the signs of its names. -/
theorem mem_signBit_iff_rankSign (hk : 0 < k) (hg : g.Injective) (hx : ∀ i, Opponent x (g i))
    (hN : ∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅)
    (hn : ∀ i, Synchronized N (g i) (n i)) (i : Fin m) (a : Fin 3) :
    hitPartition N ∈ signBit x (g i) a ↔ ∃ d ∈ N x, rankSign d (n i) = a := by
  obtain ⟨c, hc, hS⟩ := exists_synchronized_extend hk hg hn
  have hS' : ∀ h ∈ univ.image g, Opponent x h ∧ Synchronized N h (c h) := fun h hh => by
    refine ⟨?_, hS h hh⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hh
    exact hx i
  rw [mem_signBit_iff hS' (fun y hy hyx => hN y hyx fun i hi =>
    hy (hi ▸ mem_image_of_mem g (mem_univ i))) (mem_image_of_mem g (mem_univ i)), hc]

/-- The exact report of a port against opponents with one name each: the sign of all its names. -/
theorem mem_reports_iff_rankSign (hk : 0 < k) (hg : g.Injective) (hx : ∀ i, Opponent x (g i))
    (hN : ∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅)
    (hn : ∀ i, Synchronized N (g i) (n i)) (i : Fin m) (a : Fin 3) :
    hitPartition N ∈ reports x (g i) a ↔ ∀ b, (∃ d ∈ N x, rankSign d (n i) = b) ↔ b = a :=
  forall_congr' fun b => iff_congr (mem_signBit_iff_rankSign hk hg hx hN hn i b) Iff.rfl

/-- The matching bits of two groups with one name each, in the presence of one further port. -/
theorem mem_matching_iff_rankSign {g : Fin 2 → Fin 4} (hg : g.Injective) {n : Fin 2 → Fin k}
    (hN : ∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅)
    (hn : ∀ i, Synchronized N (g i) (n i)) (a : Fin 3) :
    hitPartition N ∈ matching (g 0) (g 1) a ↔ rankSign (n 0) (n 1) = a :=
  (mem_matchingReports (x := x) (hg.ne zero_ne_one) (hn 0) (hn 1)
    (fun y h₀ h₁ hy => hN y hy (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)) a).trans eq_comm

/-- The exact matching bits of two groups with one name each, in the presence of one further
port. -/
theorem mem_matchingReports_iff_rankSign {g : Fin 2 → Fin 4} (hg : g.Injective)
    {n : Fin 2 → Fin k} (hN : ∀ y : Port, y ≠ x → (∀ i, y.1 ≠ g i) → N y = ∅)
    (hn : ∀ i, Synchronized N (g i) (n i)) (a : Fin 3) :
    hitPartition N ∈ matchingReports (g 0) (g 1) a ↔ rankSign (n 0) (n 1) = a := by
  have h (b : Fin 3) := mem_matching_iff_rankSign hg hN hn b
  refine ⟨fun H => ((H _).1 ((h _).2 rfl)), ?_⟩
  rintro rfl b
  exact (h b).trans eq_comm

end SiteRegister

end Percolation
