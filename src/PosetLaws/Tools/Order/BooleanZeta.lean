/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination

/-!
# Alternating sums over Boolean intervals of finsets

Mathlib-only tool. Outline: GUIDE.md §3.7, §3.10 and §3.11: the Boolean inversions behind formula
(1) (lower zeta on the bottom downset), formula (2) (upper zeta on top supersets) and the
alternating sums behind (5) and (7).

Statements in words:
* `sum_Icc_neg_one_pow_card_sdiff`, `sum_Icc_neg_one_pow_card_sdiff'`: the alternating sum
  `∑_{s ⊆ u ⊆ t} (-1)^{|t \ u|}` (or `(-1)^{|u \ s|}`) is `1` if `s = t` and `0` otherwise;
* `sum_downset_zeta`: on a family `D` of finsets closed under subsets, for `a ∈ D` and any `Z`,
  `∑_{b ∈ D, b ∩ a = ∅} ∑_{d ∈ D, b ⊆ d ⊆ Z} (-1)^{|d \ b|} = [Z ∩ a = ∅]`.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Alternating sum over the powerset, over any commutative ring. -/
theorem sum_powerset_neg_one_pow_card_ring (x : Finset α) :
    ∑ m ∈ x.powerset, (-1 : R) ^ m.card = if x = ∅ then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (α := α) (x := x))
  push_cast at h
  exact h

/-- The alternating sum over a Boolean interval, signs measured from the bottom. -/
theorem sum_Icc_neg_one_pow_card_sdiff' (s t : Finset α) :
    ∑ u ∈ Icc s t, (-1 : R) ^ (u \ s).card = if s = t then 1 else 0 := by
  by_cases h : s ⊆ t
  · have hv : ∀ v ∈ (t \ s).powerset, (s ∪ v) \ s = v := by
      intro v hv
      rw [mem_powerset] at hv
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro hx
        exact ⟨Or.inr hx, fun hxs => (mem_sdiff.1 (hv hx)).2 hxs⟩
    have hinj : ∀ x ∈ (t \ s).powerset, ∀ y ∈ (t \ s).powerset,
        (fun v => s ∪ v) x = (fun v => s ∪ v) y → x = y := by
      intro x hx y hy e
      have e' : s ∪ x = s ∪ y := e
      calc x = (s ∪ x) \ s := (hv x hx).symm
        _ = (s ∪ y) \ s := by rw [e']
        _ = y := hv y hy
    rw [Icc_eq_image_powerset h, sum_image hinj]
    have e1 : ∑ v ∈ (t \ s).powerset, (-1 : R) ^ ((fun v => s ∪ v) v \ s).card
        = ∑ v ∈ (t \ s).powerset, (-1 : R) ^ v.card :=
      sum_congr rfl (fun v hv' => by simp only [hv v hv'])
    have e2 : t ⊆ s ↔ s = t :=
      ⟨fun h' => Finset.Subset.antisymm h h', fun e => by subst e; exact subset_refl _⟩
    rw [e1, sum_powerset_neg_one_pow_card_ring]
    simp only [sdiff_eq_empty_iff_subset, e2]
  · have hne : s ≠ t := fun e => h (e ▸ subset_refl _)
    have hempty : Icc s t = ∅ := Icc_eq_empty h
    simp [hempty, hne]

/-- The alternating sum over a Boolean interval, signs measured from the top. -/
theorem sum_Icc_neg_one_pow_card_sdiff (s t : Finset α) :
    ∑ u ∈ Icc s t, (-1 : R) ^ (t \ u).card = if s = t then 1 else 0 := by
  refine Eq.trans ?_ (sum_Icc_neg_one_pow_card_sdiff' (R := R) s t)
  have inv : ∀ u ∈ Icc s t, s ∪ (t \ (s ∪ (t \ u))) = u := by
    intro u hu
    rw [mem_Icc] at hu
    have hsu : s ⊆ u := hu.1
    have hut : u ⊆ t := hu.2
    have G : t \ (s ∪ (t \ u)) = u \ s := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by tauto, fun hxs => h2 (Or.inl hxs)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hut h1, fun h3 => h2 (by tauto)⟩
    rw [G, Finset.union_sdiff_of_subset hsu]
  refine sum_nbij' (fun u => s ∪ (t \ u)) (fun u => s ∪ (t \ u)) ?_ ?_ inv inv ?_
  · intro u hu
    rw [mem_Icc] at hu ⊢
    have hut : u ⊆ t := hu.2
    have hst : s ⊆ t := hu.1.trans hut
    exact ⟨subset_union_left, union_subset hst sdiff_subset⟩
  · intro u hu
    rw [mem_Icc] at hu ⊢
    have hut : u ⊆ t := hu.2
    have hst : s ⊆ t := hu.1.trans hut
    exact ⟨subset_union_left, union_subset hst sdiff_subset⟩
  · intro u hu
    rw [mem_Icc] at hu
    have hsu : s ⊆ u := hu.1
    have hut : u ⊆ t := hu.2
    have F1 : (s ∪ (t \ u)) \ s = t \ u := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h1 | ⟨h2, h3⟩, h4⟩
        · exact absurd h1 h4
        · exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨Or.inr ⟨h2, h3⟩, fun hs => h3 (hsu hs)⟩
    simp only [F1]

/-- Alternating sum over the subsets of `d` disjoint from `a` (helper). -/
theorem sum_powerset_filter_disjoint_sdiff (d a : Finset α) :
    ∑ b ∈ d.powerset.filter (fun b => Disjoint b a), (-1 : R) ^ (d \ b).card =
      if d ⊆ a then (-1 : R) ^ d.card else 0 := by
  have hf : d.powerset.filter (fun b => Disjoint b a) = (d \ a).powerset := by
    ext b
    simp [Finset.subset_sdiff]
  have hsign : ∀ b ∈ d.powerset.filter (fun b => Disjoint b a),
      (-1 : R) ^ (d \ b).card = (-1 : R) ^ d.card * (-1 : R) ^ b.card := by
    intro b hb
    rw [mem_filter, mem_powerset] at hb
    have hc : (d \ b).card = d.card - b.card := card_sdiff_of_subset hb.1
    have hk : b.card ≤ d.card := card_le_card hb.1
    have h1 : (-1 : R) ^ d.card = (-1 : R) ^ (d \ b).card * (-1 : R) ^ b.card := by
      rw [← pow_add, hc, Nat.sub_add_cancel hk]
    have h2 : (-1 : R) ^ b.card * (-1 : R) ^ b.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    linear_combination (-(-1 : R) ^ b.card) * h1 + (-(-1 : R) ^ (d \ b).card) * h2
  rw [sum_congr rfl hsign, ← mul_sum, hf, sum_powerset_neg_one_pow_card_ring]
  simp only [sdiff_eq_empty_iff_subset]
  by_cases h : d ⊆ a <;> simp [h]

/-- Zeta inversion on a downset of finsets, tested against one member `a`. -/
theorem sum_downset_zeta (D : Finset (Finset α)) (hD : ∀ d ∈ D, ∀ d' ⊆ d, d' ∈ D)
    {a : Finset α} (ha : a ∈ D) (Z : Finset α) :
    ∑ b ∈ D.filter (fun b => Disjoint b a),
        ∑ d ∈ D.filter (fun d => b ⊆ d ∧ d ⊆ Z), (-1 : R) ^ (d \ b).card =
      if Disjoint Z a then 1 else 0 := by
  have step1 : ∑ b ∈ D.filter (fun b => Disjoint b a),
        ∑ d ∈ D.filter (fun d => b ⊆ d ∧ d ⊆ Z), (-1 : R) ^ (d \ b).card =
      ∑ d ∈ D.filter (fun d => d ⊆ Z),
        ∑ b ∈ (D.filter (fun b => Disjoint b a)).filter (fun b => b ⊆ d),
          (-1 : R) ^ (d \ b).card := by
    apply sum_comm'
    intro b d
    simp only [mem_filter]
    tauto
  have hfil : ∀ d ∈ D, (D.filter (fun b => Disjoint b a)).filter (fun b => b ⊆ d) =
      d.powerset.filter (fun b => Disjoint b a) := by
    intro d hd
    ext b
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨_, hdis⟩, hbd⟩
      exact ⟨hbd, hdis⟩
    · rintro ⟨hbd, hdis⟩
      exact ⟨⟨hD d hd b hbd, hdis⟩, hbd⟩
  have step2 : ∀ d ∈ D.filter (fun d => d ⊆ Z),
      ∑ b ∈ (D.filter (fun b => Disjoint b a)).filter (fun b => b ⊆ d),
        (-1 : R) ^ (d \ b).card = if d ⊆ a then (-1 : R) ^ d.card else 0 := by
    intro d hd
    rw [hfil d (mem_filter.1 hd).1]
    exact sum_powerset_filter_disjoint_sdiff d a
  have step3 : (D.filter (fun d => d ⊆ Z)).filter (fun d => d ⊆ a) = (Z ∩ a).powerset := by
    ext d
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hD a ha d h2, h1⟩, h2⟩
  rw [step1, sum_congr rfl step2, ← sum_filter, step3, sum_powerset_neg_one_pow_card_ring]
  simp only [disjoint_iff_inter_eq_empty]


end PosetLaws.Tools
