/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Nat.Choose.Sum
public import Percolation.Tools.Order.Blocks
public import Percolation.Tools.Order.FreeClassCount

/-!
# Counting partitions and pointed partitions

See `GUIDE.md` §1. Removing the block of a distinguished element gives the Bell
recurrence. Inserting a new point into an existing block counts pointed partitions.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

private theorem count_partitions :
    ∀ n : ℕ, ∀ (S : Type*) [Fintype S], Fintype.card S = n →
      Fintype.card (Setoid S) = Nat.bell n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S _ hcard
    classical
    rcases n with _ | n
    · have : IsEmpty S := Fintype.card_eq_zero_iff.1 hcard
      have huniq : Unique (Setoid S) :=
        ⟨⟨⊥⟩, fun σ => Setoid.ext fun x => IsEmpty.elim this x⟩
      rw [Fintype.card_unique, Nat.bell]
    · have hne : Nonempty S := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨x⟩ := hne
      let rest := {y : S // y ≠ x}
      have hcard_rest : Fintype.card rest = n := by
        have h1 : Fintype.card {y : S // y = x} = 1 := Fintype.card_unique
        have h2 : Fintype.card {y : S // ¬y = x} =
            Fintype.card S - Fintype.card {y : S // y = x} :=
          Fintype.card_subtype_compl (fun y : S => y = x)
        change Fintype.card {y : S // ¬y = x} = n
        omega
      let toSig (σ : Setoid S) : Σ L : Finset rest, Setoid {y : rest // y ∉ L} :=
        ⟨Finset.univ.filter fun y : rest => σ x y.val,
          σ.comap fun z => z.val.val⟩
      let ofSig (p : Σ L : Finset rest, Setoid {y : rest // y ∉ L}) : Setoid S :=
        Setoid.ker fun u : S =>
          if hu : ∃ h : u ≠ x, (⟨u, h⟩ : rest) ∉ p.1 then
            some (Quotient.mk p.2 ⟨⟨u, hu.1⟩, hu.2⟩)
          else none
      have hbij : Function.Bijective toSig := by
        refine Function.bijective_iff_has_inverse.2 ⟨ofSig, ?_, ?_⟩
        · intro σ
          refine Setoid.ext fun u v => ?_
          have hmem (z : S) :
              (∃ h : z ≠ x, (⟨z, h⟩ : rest) ∉ (toSig σ).1) ↔ ¬σ x z := by
            simp only [toSig, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun hzx => h (hzx ▸ σ.refl' x), h⟩⟩
          change (if hu : ∃ h : u ≠ x, (⟨u, h⟩ : rest) ∉ (toSig σ).1 then
              some (Quotient.mk (toSig σ).2 ⟨⟨u, hu.1⟩, hu.2⟩) else none) =
            (if hv : ∃ h : v ≠ x, (⟨v, h⟩ : rest) ∉ (toSig σ).1 then
              some (Quotient.mk (toSig σ).2 ⟨⟨v, hv.1⟩, hv.2⟩) else none) ↔ σ u v
          by_cases hu : ∃ h : u ≠ x, (⟨u, h⟩ : rest) ∉ (toSig σ).1 <;>
            by_cases hv : ∃ h : v ≠ x, (⟨v, h⟩ : rest) ∉ (toSig σ).1
          · rw [dite_eq_left hu, dite_eq_left hv, Option.some.injEq, Quotient.eq]
            rfl
          · rw [dite_eq_left hu, dite_eq_right hv]
            refine iff_of_false (Option.some_ne_none _) fun huv => ?_
            have h1 := (hmem u).1 hu
            have h2 : σ x v := not_not.1 fun hn => hv ((hmem v).2 hn)
            exact h1 (σ.trans' h2 (σ.symm' huv))
          · rw [dite_eq_right hu, dite_eq_left hv]
            refine iff_of_false (Option.some_ne_none _).symm fun huv => ?_
            have h1 : σ x u := not_not.1 fun hn => hu ((hmem u).2 hn)
            have h2 := (hmem v).1 hv
            exact h2 (σ.trans' h1 huv)
          · rw [dite_eq_right hu, dite_eq_right hv]
            have h1 : σ x u := not_not.1 fun hn => hu ((hmem u).2 hn)
            have h2 : σ x v := not_not.1 fun hn => hv ((hmem v).2 hn)
            exact iff_of_true rfl (σ.trans' (σ.symm' h1) h2)
        · rintro ⟨L, τ⟩
          have hL : (toSig (ofSig ⟨L, τ⟩)).1 = L := by
            ext y
            simp only [toSig, Finset.mem_filter, Finset.mem_univ, true_and]
            have hnx : ¬∃ h : x ≠ x, (⟨x, h⟩ : rest) ∉ L := fun ⟨h, _⟩ => h rfl
            change (if hu : ∃ h : x ≠ x, (⟨x, h⟩ : rest) ∉ L then
                some (Quotient.mk τ ⟨⟨x, hu.1⟩, hu.2⟩) else none) =
              (if hv : ∃ h : y.val ≠ x, (⟨y.val, h⟩ : rest) ∉ L then
                some (Quotient.mk τ ⟨⟨y.val, hv.1⟩, hv.2⟩) else none) ↔ y ∈ L
            rw [dite_eq_right hnx]
            by_cases hy : y ∈ L
            · have hny : ¬∃ h : y.val ≠ x, (⟨y.val, h⟩ : rest) ∉ L := fun ⟨_, h⟩ => h hy
              rw [dite_eq_right hny]; exact iff_of_true rfl hy
            · have hy' : ∃ h : y.val ≠ x, (⟨y.val, h⟩ : rest) ∉ L := ⟨y.property, hy⟩
              rw [dite_eq_left hy']; exact iff_of_false (Option.some_ne_none _).symm hy
          refine Sigma.ext hL ?_
          have hτ : ∀ (L' : Finset rest), L = L' →
              ((ofSig ⟨L, τ⟩).comap fun z : {y : rest // y ∉ L'} => z.val.val) ≍ τ := by
            rintro _ rfl
            refine heq_of_eq (Setoid.ext fun a b => ?_)
            change (if hu : ∃ h : a.val.val ≠ x, (⟨a.val.val, h⟩ : rest) ∉ L then
                some (Quotient.mk τ ⟨⟨a.val.val, hu.1⟩, hu.2⟩) else none) =
              (if hv : ∃ h : b.val.val ≠ x, (⟨b.val.val, h⟩ : rest) ∉ L then
                some (Quotient.mk τ ⟨⟨b.val.val, hv.1⟩, hv.2⟩) else none) ↔ τ a b
            have ha : ∃ h : a.val.val ≠ x, (⟨a.val.val, h⟩ : rest) ∉ L :=
              ⟨a.val.property, a.property⟩
            have hb : ∃ h : b.val.val ≠ x, (⟨b.val.val, h⟩ : rest) ∉ L :=
              ⟨b.val.property, b.property⟩
            rw [dite_eq_left ha, dite_eq_left hb, Option.some.injEq, Quotient.eq]
          exact hτ _ hL.symm
      rw [Fintype.card_of_bijective hbij, Fintype.card_sigma]
      have hterm (L : Finset rest) :
          Fintype.card (Setoid {y : rest // y ∉ L}) = Nat.bell (n - L.card) := by
        have hc : Fintype.card {y : rest // y ∉ L} = n - L.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard_rest]
        exact ih (n - L.card) (by omega) _ hc
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
        (g := fun L : Finset rest => L.card)
        (fun L _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hcard_rest ▸ Finset.card_le_univ L))),
        Nat.bell_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => n.choose i * j.bell)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hflt : (Finset.univ.filter fun L : Finset rest => L.card = k) =
          (Finset.univ : Finset rest).powersetCard k := by
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
      rw [Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.1 hL).2],
        Finset.sum_const, smul_eq_mul, hflt, Finset.card_powersetCard, Finset.card_univ,
        hcard_rest]

/-- A finite set with `n` elements admits exactly `Nat.bell n` equivalence relations. -/
theorem card_setoid (S : Type*) [Fintype S] :
    Fintype.card (Setoid S) = Nat.bell (Fintype.card S) :=
  count_partitions _ S rfl

/-- Number of pointed partitions `(σ, L)` (`L ∈ blockSet σ`) on a finite set `S` is
`Nat.bell (|S| + 1) - Nat.bell |S|`. -/
theorem card_pointedPartitions (S : Type*) [Fintype S] [DecidableEq S] :
    Fintype.card {p : Setoid S × Finset S // p.2 ∈ blockSet p.1} =
      Nat.bell (Fintype.card S + 1) - Nat.bell (Fintype.card S) := by
  classical
  have h2 : Fintype.card (Setoid (Option S)) =
      ∑ π : Setoid S, Fintype.card (Option (Quotient π)) := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_of_bijective Setoid.insertPoint_bijective).symm
  have h3 (π : Setoid S) : Fintype.card (Option (Quotient π)) = 1 + (blockSet π).card := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← card_blockSet_eq_card_quotient, add_comm]
  simp_rw [h3] at h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    card_setoid (Option S), Fintype.card_option, card_setoid S] at h2
  have hpt : Fintype.card {p : Setoid S × Finset S // p.2 ∈ blockSet p.1} =
      ∑ π : Setoid S, (blockSet π).card := by
    let eqv : {p : Setoid S × Finset S // p.2 ∈ blockSet p.1} ≃
        Σ π : Setoid S, {L : Finset S // L ∈ blockSet π} :=
      { toFun := fun ⟨⟨π, L⟩, h⟩ => ⟨π, ⟨L, h⟩⟩
        invFun := fun ⟨π, ⟨L, h⟩⟩ => ⟨⟨π, L⟩, h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun π _ => Fintype.card_coe _
  rw [hpt]; omega

end Percolation
