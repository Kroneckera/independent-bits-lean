/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.EfronStein

/-!
# The number of closed coordinates

Let `Q(x)` be the number of the coordinates `i` with `x i = false`.

* `bernCov_card_closed_right`: `Cov(f, Q) = -∑ᵢ pᵢ (1 - pᵢ) Iᵢ(f)` for every function `f`, where
  `Iᵢ(f)` is the influence of `i`; in particular `Var Q = ∑ᵢ pᵢ (1 - pᵢ)` (`bernCov_card_closed`).
* `div_eight_le_bernCov_card_closed`: for `M` fair coordinates and `1 ≤ k ≤ (M + 1) / 2` the clipped
  count `(Q + 1 - k)₊` has a covariance at least `M / 8` with `Q`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The number of closed coordinates as a sum over the coordinates. -/
theorem natCast_card_closed (x : ι → Bool) :
    (#{i | x i = false} : ℝ) = ∑ i, (1 - bitInd (x i)) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [bitInd]

/-- **The covariance of a function with the number of closed coordinates** is
`-∑ᵢ pᵢ (1 - pᵢ) Iᵢ(f)`. -/
theorem bernCov_card_closed_right (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    bernCov p f (fun x => (#{i | x i = false} : ℝ)) =
      -∑ i, p i * (1 - p i) * influence p f i := by
  simp only [natCast_card_closed]
  rw [bernCov_finset_sum_right, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := bernCov_sub_right p f (fun _ => (1 : ℝ)) fun x => bitInd (x i)
  rw [bernCov_const_right, zero_sub, bernCov_bitInd_right] at h
  exact h

/-- Closing a coordinate `i` increases the number of closed coordinates by one. -/
theorem card_closed_update_false (x : ι → Bool) (i : ι) :
    #{j | Function.update x i false j = false} = #{j | Function.update x i true j = false} + 1 := by
  have h : univ.filter (fun j => Function.update x i false j = false) =
      insert i (univ.filter fun j => Function.update x i true j = false) := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [h, card_insert_of_notMem (by simp)]

/-- **The variance of the number of closed coordinates.** -/
theorem bernCov_card_closed (p : ι → ℝ) :
    bernCov p (fun x => (#{i | x i = false} : ℝ)) (fun x => (#{i | x i = false} : ℝ)) =
      ∑ i, p i * (1 - p i) := by
  have hinf (i : ι) : influence p (fun x => (#{i | x i = false} : ℝ)) i = -1 := by
    simp only [influence_eq_sub, ← bernExp_sub, card_closed_update_false, Nat.cast_add,
      Nat.cast_one, sub_add_cancel_left, bernExp_const]
  simp only [bernCov_card_closed_right, hinf, mul_neg, mul_one, sum_neg_distrib, neg_neg]

/-- The numbers of closed coordinates other than `i` of a word and of its reflection add up to the
number of these coordinates. -/
private theorem card_closed_add_card_closed_not (x : ι → Bool) (i : ι) :
    #{j | Function.update x i true j = false} +
      #{j | Function.update (fun j => !x j) i true j = false} + 1 = Fintype.card ι := by
  have h : univ.filter (fun j => Function.update (fun j => !x j) i true j = false) =
      (univ.filter fun j => Function.update x i false j = false)ᶜ := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [h, add_right_comm, ← card_closed_update_false, card_add_card_compl]

/-- The discrete derivative of the clipped count `(Q + 1 - k)₊` at the coordinate `i`. -/
private theorem coordDeriv_card_closed (k : ℕ) (i : ι) (x : ι → Bool) :
    coordDeriv (fun x : ι → Bool => ((#{j | x j = false} + 1 - k : ℕ) : ℝ)) i x =
      -(if k ≤ #{j | Function.update x i true j = false} + 1 then (1 : ℝ) else 0) := by
  rw [coordDeriv_apply, card_closed_update_false]
  generalize #{j | Function.update x i true j = false} = a
  split_ifs with h
  · rw [show a + 1 + 1 - k = (a + 1 - k) + 1 by omega, Nat.cast_add, Nat.cast_one,
      sub_add_cancel_left]
  · rw [show a + 1 - k = 0 by omega, show a + 1 + 1 - k = 0 by omega, sub_self, neg_zero]

/-- **The clipped count**: for `M ≥ 2 k - 1` fair coordinates and `k ≥ 1` the covariance of
`(Q + 1 - k)₊` with the number `Q` of closed coordinates is at least `M / 8`. For every coordinate
`i`, a word or its reflection has at least `k - 1` closed coordinates other than `i`, so the
influence of `i` on `(Q + 1 - k)₊` is at most `-1 / 2`. -/
theorem div_eight_le_bernCov_card_closed {k : ℕ} (hM : 2 * k ≤ Fintype.card ι + 1) :
    (Fintype.card ι : ℝ) / 8 ≤
      bernCov (fun _ => 1 / 2) (fun x : ι → Bool => ((#{i | x i = false} + 1 - k : ℕ) : ℝ))
        (fun x => (#{i | x i = false} : ℝ)) := by
  have hp : IsBias (fun _ : ι => (1 / 2 : ℝ)) := fun _ => ⟨by norm_num, by norm_num⟩
  have hinf (i : ι) : influence (fun _ : ι => (1 / 2 : ℝ))
      (fun x : ι → Bool => ((#{j | x j = false} + 1 - k : ℕ) : ℝ)) i ≤ -(1 / 2) := by
    set A : (ι → Bool) → ℝ := fun x =>
      if k ≤ #{j | Function.update x i true j = false} + 1 then 1 else 0 with hA
    have h1 : 1 ≤ bernExp (fun _ : ι => (1 / 2 : ℝ)) fun x => A x + A fun j => !x j := by
      refine (bernExp_const _ 1).symm.trans_le (bernExp_mono hp fun x => ?_)
      have h := card_closed_add_card_closed_not x i
      simp only [hA]
      split_ifs <;> first | omega | norm_num
    have hnot : bernExp (fun _ : ι => (1 / 2 : ℝ)) (fun x => A fun j => !x j) =
        bernExp (fun _ => 1 / 2) A := by
      simpa only [sub_half] using bernExp_one_sub_comp_not (fun _ => 1 / 2) A
    rw [bernExp_add, hnot] at h1
    rw [influence, funext (coordDeriv_card_closed k i), bernExp_neg]
    linarith
  rw [bernCov_card_closed_right, ← sum_neg_distrib]
  calc (Fintype.card ι : ℝ) / 8 = ∑ _i : ι, (1 / 8 : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum fun i _ => by linarith [hinf i]

end BernoulliCube
