/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Percolation.Tools.Order.SetoidLattice

/-!
# Sums over the classes of a partition

Mathlib-only tool. Outline: `GUIDE.md` §8.1.

Let `r` be a partition of a finite set `V` with real weights `w`.

* `Setoid.classSum r w h` is the sum `∑_C h(w(C))` over the classes `C`, where `w(C)` is the sum of
  the weights in `C`.
* `Setoid.classSum_sup_block_pair`: a merger of two classes of weights `a` and `b` changes it by
  `h(a + b) - h(a) - h(b)`.
* `Setoid.card_quotient_sup_block`: a merger of two classes lowers the number of classes by one.
-/

@[expose] public section

open Finset

namespace Setoid

variable {V : Type*} [Fintype V] {r : Setoid V} {w : V → ℝ}

/-- Sum over the classes of a function of their masses. -/
noncomputable def classSum (r : Setoid V) (w : V → ℝ) (h : ℝ → ℝ) : ℝ :=
  open Classical in ∑ q : Quotient r, h (∑ v with (Quotient.mk r v) = q, w v)

/-- The class sums are additive in the function of the masses. -/
theorem classSum_sub (f g : ℝ → ℝ) :
    (r.classSum w fun m => f m - g m) = r.classSum w f - r.classSum w g := by
  simp only [Setoid.classSum, Finset.sum_sub_distrib]

/-- A constant factor of the function of the masses may be taken out of the class sum. -/
theorem classSum_const_mul (c : ℝ) (f : ℝ → ℝ) :
    (r.classSum w fun m => c * f m) = c * r.classSum w f := by
  simp only [Setoid.classSum, Finset.mul_sum]

open Classical in
/-- A merger of the classes of `x` and `y`, of weights `a` and `b`, changes `∑_C h(w(C))` by
`h(a + b) - h(a) - h(b)`. -/
theorem classSum_sup_block_pair {x y : V} (hxy : ¬r x y) (h : ℝ → ℝ) :
    (r ⊔ block {x, y}).classSum w h =
      r.classSum w h + (h (∑ v with r x v, w v + ∑ v with r y v, w v) - h (∑ v with r x v, w v) -
        h (∑ v with r y v, w v)) := by
  set s := r ⊔ block {x, y}
  have hrs : r ≤ s := le_sup_left
  -- every class of `s` is a union of classes of `r`
  let φ : Quotient r → Quotient s :=
    Quotient.lift (fun v => Quotient.mk s v) fun a b hab => Quotient.sound (hrs hab)
  have hφ : ∀ v, φ (Quotient.mk r v) = Quotient.mk s v := fun v => rfl
  let M : Quotient r → ℝ := fun q => ∑ v with Quotient.mk r v = q, w v
  have hM : ∀ q', ∑ v with Quotient.mk s v = q', w v = ∑ q with φ q = q', M q := by
    intro q'
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_congr (filter_congr fun v _ => by simp [hφ]) fun _ _ => rfl
  obtain ⟨A, hA⟩ : ∃ A : V → ℝ, A = fun u => ∑ v with r u v, w v := ⟨_, rfl⟩
  have hMx : ∀ v, M (Quotient.mk r v) = A v := fun v => by
    rw [hA]
    exact sum_congr (filter_congr fun u _ => by rw [Quotient.eq]; exact ⟨r.symm', r.symm'⟩)
      fun _ _ => rfl
  simp only [show ∀ u, ∑ v with r u v, w v = A u from fun u => by rw [hA]]
  -- the fibres of `φ`: two classes over the class of `x`, one class elsewhere
  have key : ∀ q' : Quotient s, h (∑ q with φ q = q', M q) - ∑ q with φ q = q', h (M q) =
      if q' = Quotient.mk s x then
        h (A x + A y) - h (A x) - h (A y) else 0 := by
    intro q'
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q'
    split_ifs with hv
    · have hfib : ({q | φ q = ⟦v⟧} : Finset (Quotient r)) =
          {Quotient.mk r x, Quotient.mk r y} := by
        ext q
        obtain ⟨u, rfl⟩ := Quotient.exists_rep q
        have hvx : s v x := Quotient.exact hv
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        change Quotient.mk s u = Quotient.mk s v ↔ _
        rw [Quotient.eq, Quotient.eq, Quotient.eq, s.rel_congr_right hvx]
        exact sup_block_pair_iff.trans
          ⟨fun h => h.elim .inl And.left, fun h => .inr ⟨h, .inl (r.refl' x)⟩⟩
      have hne : Quotient.mk r x ≠ Quotient.mk r y := fun h => hxy (Quotient.exact h)
      rw [hfib, sum_pair hne, sum_pair hne, hMx, hMx]
      ring
    · have hfib : ({q | φ q = ⟦v⟧} : Finset (Quotient r)) = {Quotient.mk r v} := by
        ext q
        obtain ⟨u, rfl⟩ := Quotient.exists_rep q
        have hvx : ¬(r v x ∨ r v y) := fun h' => hv (Quotient.sound (sup_block_pair_iff.2
          (.inr ⟨h', .inl (r.refl' x)⟩)))
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        change Quotient.mk s u = Quotient.mk s v ↔ _
        rw [Quotient.eq, Quotient.eq]
        exact sup_block_pair_iff.trans ⟨fun h => h.elim id fun h => (hvx h.2).elim, .inl⟩
      rw [hfib, sum_singleton, sum_singleton, sub_self]
  have hsum : s.classSum w h - r.classSum w h =
      h (A x + A y) - h (A x) - h (A y) := by
    rw [classSum, classSum, ← sum_fiberwise univ φ (fun q => h (M q)), ← sum_sub_distrib]
    simp_rw [hM]
    rw [sum_congr rfl fun q' _ => key q', sum_ite_eq' univ, ite_eq_left (mem_univ _)]
  linarith

/-- A merger of two classes lowers the number of classes by one. -/
theorem card_quotient_sup_block {V : Type*} [Finite V] {r : Setoid V} {x y : V} (h : ¬r x y) :
    Nat.card (Quotient (r ⊔ block {x, y})) + 1 = Nat.card (Quotient r) := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ s : Setoid V, s.classSum 0 (fun _ => 1) = Nat.card (Quotient s) := fun s => by
    rw [classSum, sum_const, card_univ, nsmul_one, Nat.card_eq_fintype_card]
  have h1 := classSum_sup_block_pair (w := 0) h fun _ => 1
  rw [key, key] at h1
  have h2 : (Nat.card (Quotient (r ⊔ block {x, y})) : ℝ) + 1 = Nat.card (Quotient r) := by
    linarith
  exact_mod_cast h2

end Setoid
