/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# A leg of a spider

A leg with `m` edges hangs at a hub. Its `i`-th vertex is joined to the hub when the first `i` edges
of the leg are open, so the number `R` of the vertices that are joined to the hub is the length of
the initial run of open edges. If every edge of the leg is closed with probability at least `q > 0`,
then `E R ≤ 1 / q` (`bernExp_card_run_le`). If every edge is closed with probability at most `q`,
then `E (m - R) ≤ m² q` (`bernExp_sub_card_run_le`).

Source: the chapter on Aldous's conjecture of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {m : ℕ}

/-- The mean length of the initial run of ones among the bits `e 0, …, e (m - 1)`. -/
private theorem bernExp_card_run_eq (e : Fin m ↪ ι) :
    bernExp p (fun x => (#{i : Fin m | ∀ j ≤ i, x (e j) = true} : ℝ)) =
      ∑ i : Fin m, ∏ j ∈ Iic i, p (e j) := by
  have h (x : ι → Bool) : (#{i : Fin m | ∀ j ≤ i, x (e j) = true} : ℝ) =
      ∑ i : Fin m, {x : ι → Bool | ∀ k ∈ (Iic i).map e, x k = true}.indicator 1 x := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  simp_rw [h]
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  exact (bernProb_forall_mem p _).trans (prod_map _ _ _)

/-- **The reach of the hub into a leg**: if each of the `m` edges of a leg is closed with
probability at least `q > 0`, then on average at most `1 / q` vertices of the leg are joined to the
hub. -/
theorem bernExp_card_run_le (hp : IsBias p) (e : Fin m ↪ ι) {q : ℝ} (hq : 0 < q)
    (h : ∀ j, p (e j) ≤ 1 - q) :
    bernExp p (fun x => (#{i : Fin m | ∀ j ≤ i, x (e j) = true} : ℝ)) ≤ 1 / q := by
  rw [bernExp_card_run_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hq.le
  have h0 : 0 ≤ 1 - q := (hp _).1.trans (h ⟨0, hm⟩)
  calc ∑ i : Fin m, ∏ j ∈ Iic i, p (e j) ≤ ∑ i : Fin m, (1 - q) ^ (i : ℕ) :=
        sum_le_sum fun i _ => by
          refine (prod_le_prod₀ (fun j _ => (hp _).1) fun j _ => h j).trans ?_
          rw [prod_const, Fin.card_Iic]
          exact pow_le_pow_of_le_one h0 (by linarith) (Nat.le_succ _)
    _ = ∑ i ∈ Ico 0 m, (1 - q) ^ i := by
        rw [Fin.sum_univ_eq_sum_range fun i => (1 - q) ^ i, range_eq_Ico]
    _ ≤ (1 - q) ^ 0 / (1 - (1 - q)) := geom_sum_Ico_le_of_lt_one h0 (by linarith)
    _ = 1 / q := by rw [pow_zero, sub_sub_cancel]

/-- **The missing part of a leg**: if each of the `m` edges of a leg is closed with probability at
most `q`, then on average at most `m² q` vertices of the leg are cut from the hub. -/
theorem bernExp_sub_card_run_le (hp : IsBias p) (e : Fin m ↪ ι) {q : ℝ}
    (h : ∀ j, 1 - p (e j) ≤ q) :
    bernExp p (fun x => (m : ℝ) - #{i : Fin m | ∀ j ≤ i, x (e j) = true}) ≤ m ^ 2 * q := by
  rw [bernExp_sub, bernExp_const, bernExp_card_run_eq]
  have key (i : Fin m) : 1 - ∏ j ∈ Iic i, p (e j) ≤ m * q := by
    have hq : 0 ≤ q := (sub_nonneg.2 (hp _).2).trans (h i)
    calc 1 - ∏ j ∈ Iic i, p (e j) = bernProb p {x | ∀ k ∈ (Iic i).map e, x k = true}ᶜ := by
          rw [bernProb_compl, bernProb_forall_mem, prod_map]
      _ ≤ bernProb p (⋃ j ∈ Iic i, {x | x (e j) = false}) := bernProb_mono hp fun x hx => by
          simpa using hx
      _ ≤ ∑ j ∈ Iic i, bernProb p {x | x (e j) = false} := bernProb_biUnion_le hp _ _
      _ = ∑ j ∈ Iic i, (1 - p (e j)) := by simp only [bernProb_eq_false]
      _ ≤ ∑ _j ∈ Iic i, q := sum_le_sum fun j _ => h j
      _ = #(Iic i) * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ m * q := by
          gcongr
          exact (card_le_univ _).trans_eq (Fintype.card_fin m)
  calc (m : ℝ) - ∑ i : Fin m, ∏ j ∈ Iic i, p (e j) = ∑ i : Fin m, (1 - ∏ j ∈ Iic i, p (e j)) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ ∑ _i : Fin m, m * q := sum_le_sum fun i _ => key i
    _ = m ^ 2 * q := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Percolation
