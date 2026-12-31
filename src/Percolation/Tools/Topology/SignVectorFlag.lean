/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic

/-!
# Complete flags of sign vectors

Mathlib-only tool. Outline: `GUIDE.md` §1.12.

The nonzero sign vectors `x : ι → {-1, 0, 1}`, ordered by "agrees with on its support", are the
faces of the cross-polytope of dimension `card ι`; the maximal chains (complete flags) start with a
vector with one nonzero entry and add one nonzero entry at each step.

`Percolation.exists_signVector_flag`: if a set `p` of sign vectors contains exactly one of `x`, `-x`
for every `x ≠ 0`, then some complete flag lies in `p`. This is a combinatorial form of the
Borsuk–Ulam theorem, close to Ky Fan's lemma (*A generalization of Tucker's combinatorial lemma with
topological applications*, Ann. of Math. 56 (1952)) for the barycentric subdivision of the
cross-polytope.

The proof counts modulo two. Let `D x` be the number of flags in `p` that end strictly below `x`,
with all members below `x` and one nonzero entry added at each step. Every `z` with two nonzero
entries less than `x` lies below exactly two intermediate vectors, which gives `D (-x) = D x`, so
the numbers of flags that end in `x` and in `-x` add up to `D x`. Summing over the vectors with
support `S ∪ {c}` that are positive at `c`, all terms cancel in pairs except those that remove `c`;
so the number of flags on `S ∪ {c}` has the parity of the number of flags on `S`, which is one for
`S = ∅`.
-/

@[expose] public section

open Finset Function

namespace Percolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing a nonzero entry by zero leaves one nonzero entry less. -/
theorem card_update_zero_ne_zero_add_one {α : Type*} [Zero α] [DecidableEq α] {x : ι → α} {i : ι}
    (hi : x i ≠ 0) : #{j | update x i 0 j ≠ 0} + 1 = #{j | x j ≠ 0} := by
  have h : ({j | update x i 0 j ≠ 0} : Finset ι) = ({j | x j ≠ 0} : Finset ι).erase i := by
    ext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [h, card_erase_add_one (by simpa using hi)]

open Classical in
/-- The number modulo two of the flags `x₁ < ⋯ < xₖ = x` of sign vectors in `p`, where one nonzero
entry is added at each step. -/
private noncomputable def flagParity (p : (ι → SignType) → Prop) :
    ℕ → (ι → SignType) → ZMod 2
  | 0, _ => 1
  | k + 1, x => if p x then ∑ i with x i ≠ 0, flagParity p k (update x i 0) else 0

/-- Zeroing two entries one after the other reaches every vector twice. -/
private theorem sum_update_update (f : (ι → SignType) → ZMod 2) (x : ι → SignType) :
    ∑ i with x i ≠ 0, ∑ j with update x i 0 j ≠ 0, f (update (update x i 0) j 0) = 0 := by
  have hmem : ∀ a : (_ : ι) × ι,
      a ∈ ({i | x i ≠ 0} : Finset ι).sigma (fun i => {j | update x i 0 j ≠ 0}) ↔
        a.2 ≠ a.1 ∧ x a.1 ≠ 0 ∧ x a.2 ≠ 0 := fun ⟨i, j⟩ => by
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [sum_sigma']
  refine sum_involution (fun a _ => ⟨a.2, a.1⟩) (fun a ha => ?_) (fun a ha _ h => ?_)
    (fun a ha => ?_) fun _ _ => rfl
  · rw [update_comm ((hmem a).1 ha).1]
    exact CharTwo.add_self_eq_zero _
  · exact ((hmem a).1 ha).1 (Sigma.mk.inj_iff.1 h).1
  · have h := (hmem a).1 ha
    exact (hmem _).2 ⟨h.1.symm, h.2.2, h.2.1⟩

section Odd

variable {p : (ι → SignType) → Prop} (hp : ∀ x, x ≠ 0 → (p (-x) ↔ ¬p x))

include hp

/-- If the flags below `-x` and below `x` are equally many, those that end in `x` or `-x` are as
many as those below `x`. -/
private theorem flagParity_add_neg_of_sum_eq {k : ℕ} {x : ι → SignType} (hx : x ≠ 0)
    (h : ∑ i with x i ≠ 0, flagParity p k (-update x i 0) =
      ∑ i with x i ≠ 0, flagParity p k (update x i 0)) :
    flagParity p (k + 1) x + flagParity p (k + 1) (-x) =
      ∑ i with x i ≠ 0, flagParity p k (update x i 0) := by
  have hneg : ∀ i, update (-x) i 0 = -update x i 0 := fun i => by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  by_cases hpx : p x
  · simp [flagParity, hpx, hp x hx]
  · simp [flagParity, hpx, hp x hx, hneg, ← h]

/-- The flags below `-x` and below `x` are equally many modulo two. -/
private theorem sum_flagParity_neg (k : ℕ) (x : ι → SignType) (hx : #{i | x i ≠ 0} = k + 1) :
    ∑ i with x i ≠ 0, flagParity p k (-update x i 0) =
      ∑ i with x i ≠ 0, flagParity p k (update x i 0) := by
  induction k generalizing x with
  | zero => simp [flagParity]
  | succ k ih =>
    refine CharTwo.add_eq_zero.1 ?_
    rw [← sum_add_distrib, ← sum_update_update (flagParity p k) x]
    refine sum_congr rfl fun i hi => ?_
    have hc := card_update_zero_ne_zero_add_one (mem_filter.1 hi).2
    have hk : #{j | update x i 0 j ≠ 0} = k + 1 := by omega
    rw [add_comm]
    exact flagParity_add_neg_of_sum_eq hp (fun h => by simp [h] at hk) (ih _ hk)

/-- The number of complete flags in `p` on the coordinates in `S` is odd. -/
private theorem sum_flagParity (S : Finset ι) :
    ∑ x : ι → SignType with (∀ i, x i ≠ 0 ↔ i ∈ S), flagParity p #S x = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_filter, Fintype.sum_eq_single 0 fun x hx => ite_eq_right fun h =>
      hx (funext fun i => by simpa using h i)]
    simp [flagParity]
  | insert c S hc ih =>
    -- the vectors with support `insert c S` that are positive at `c`, and those with support `S`
    set A : Finset (ι → SignType) := {x | ∀ i, x i ≠ 0 ↔ i ∈ insert c S}
    set B : Finset (ι → SignType) := {x | ∀ i, x i ≠ 0 ↔ i ∈ S}
    have hA : ∀ x, x ∈ A ↔ ∀ i, x i ≠ 0 ↔ i ∈ insert c S := fun x => by simp [A]
    have hB : ∀ x, x ∈ B ↔ ∀ i, x i ≠ 0 ↔ i ∈ S := fun x => by simp [B]
    have hsupp : ∀ x ∈ A, ({i | x i ≠ 0} : Finset ι) = insert c S := fun x hx => by
      ext i; simpa using (hA x).1 hx i
    have hnegA : ∀ x ∈ A, -x ∈ A := fun x hx => (hA _).2 fun i => by simpa using (hA x).1 hx i
    have hsign : ∀ a : SignType, a ≠ 0 → (¬a = 1 ↔ -a = 1) := by decide
    have hswap : ∑ x ∈ A with ¬x c = 1, flagParity p (#S + 1) x =
        ∑ x ∈ A with x c = 1, flagParity p (#S + 1) (-x) := by
      refine sum_nbij' Neg.neg Neg.neg (fun x hx => ?_) (fun x hx => ?_) (fun _ _ => neg_neg _)
        (fun _ _ => neg_neg _) fun _ _ => by rw [neg_neg]
      · obtain ⟨hx, hxc⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hnegA x hx,
          (hsign _ (((hA x).1 hx c).2 (mem_insert_self c S))).1 hxc⟩
      · obtain ⟨hx, hxc⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hnegA x hx, by rw [Pi.neg_apply, hxc]; decide⟩
    -- the flags that remove the coordinate `c` first are the flags on `S`
    have hself : ∑ x ∈ A with x c = 1, flagParity p #S (update x c 0) = 1 := by
      refine (sum_nbij' (fun x => update x c 0) (fun x => update x c 1) (fun x hx => ?_)
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) fun _ _ => rfl).trans ih
      · refine (hB _).2 fun i => ?_
        rcases eq_or_ne i c with rfl | hi
        · simpa using hc
        · simpa [hi] using (hA x).1 (mem_filter.1 hx).1 i
      · refine mem_filter.2 ⟨(hA _).2 fun i => ?_, update_self ..⟩
        rcases eq_or_ne i c with rfl | hi
        · simp
        · simpa [hi] using (hB x).1 hx i
      · rw [update_idem, ← (mem_filter.1 hx).2, update_eq_self]
      · have h0 : x c = 0 := by simpa [hc] using (hB x).1 hx c
        rw [update_idem, ← h0, update_eq_self]
    -- the flags that remove another coordinate `j` first cancel in pairs
    have hother : ∀ j ∈ S, ∑ x ∈ A with x c = 1, flagParity p #S (update x j 0) = 0 := by
      intro j hj
      have hjc : c ≠ j := fun h => hc (h ▸ hj)
      have hxj : ∀ x ∈ A, x j ≠ 0 := fun x hx => ((hA x).1 hx j).2 (mem_insert_of_mem hj)
      refine sum_involution (fun x _ => update x j (-x j)) (fun x _ => ?_) (fun x hx _ h => ?_)
        (fun x hx => ?_) fun x _ => by simp
      · rw [update_idem]
        exact CharTwo.add_self_eq_zero _
      · have h' : -x j = x j := by simpa using congrFun h j
        exact hxj x (mem_filter.1 hx).1 (SignType.self_eq_neg_iff.1 h'.symm)
      · obtain ⟨hx, hxc⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨(hA _).2 fun i => ?_, by rw [update_of_ne hjc, hxc]⟩
        rcases eq_or_ne i j with rfl | hi
        · simpa [hj] using hxj x hx
        · rw [update_of_ne hi]
          exact (hA x).1 hx i
    rw [card_insert_of_notMem hc, ← sum_filter_add_sum_filter_not A fun x => x c = 1, hswap,
      ← sum_add_distrib]
    have hpair : ∀ x ∈ A.filter fun x => x c = 1,
        flagParity p (#S + 1) x + flagParity p (#S + 1) (-x) =
          ∑ j ∈ insert c S, flagParity p #S (update x j 0) := fun x hx => by
      have hs := hsupp x (mem_filter.1 hx).1
      have hcard : #{i | x i ≠ 0} = #S + 1 := by rw [hs, card_insert_of_notMem hc]
      rw [flagParity_add_neg_of_sum_eq hp (fun h => by simp [h] at hcard)
        (sum_flagParity_neg hp _ x hcard), hs]
    rw [sum_congr rfl hpair, sum_comm, sum_insert hc, hself, sum_eq_zero hother, add_zero]

end Odd

private theorem exists_flag_of_flagParity_ne_zero {p : (ι → SignType) → Prop} (k : ℕ)
    (x : ι → SignType) (hx : #{i | x i ≠ 0} = k) (h : flagParity p k x ≠ 0) :
    ∃ y : ℕ → ι → SignType, y k = x ∧ (∀ j ≤ k, #{i | y j i ≠ 0} = j) ∧
      ∀ j < k, p (y (j + 1)) ∧ ∃ i, y (j + 1) i ≠ 0 ∧ y j = update (y (j + 1)) i 0 := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => x, rfl, fun j hj => by rwa [Nat.le_zero.1 hj], fun j hj => by omega⟩
  | succ k ih =>
    have hpx : p x := by
      by_contra hpx
      exact h (by simp [flagParity, hpx])
    obtain ⟨i, hi, hne⟩ : ∃ i, x i ≠ 0 ∧ flagParity p k (update x i 0) ≠ 0 := by
      have hsum : ∑ i with x i ≠ 0, flagParity p k (update x i 0) ≠ 0 := by
        simpa [flagParity, hpx] using h
      obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hsum
      exact ⟨i, (mem_filter.1 hi).2, hne⟩
    have hcard := card_update_zero_ne_zero_add_one hi
    obtain ⟨y, hyk, hy, hflag⟩ := ih (update x i 0) (by omega) hne
    refine ⟨fun j => if j ≤ k then y j else x, by simp, fun j hj => ?_, fun j hj => ?_⟩
    · rcases hj.lt_or_eq with hj | rfl
      · simpa only [Nat.lt_succ_iff.1 hj, ↓reduceIte] using hy j (Nat.lt_succ_iff.1 hj)
      · simpa using hx
    · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · simpa only [hj.le, Nat.succ_le_of_lt hj, ↓reduceIte] using hflag j hj
      · exact ⟨by simpa using hpx, i, by simpa using hi, by simp [hyk]⟩

/-- **Complete flags of sign vectors.** Let `p` be a set of sign vectors that contains exactly one
of `x` and `-x` for every `x ≠ 0`. Then there are vectors `y 0 = 0, y 1, …, y (card ι)`, where `y k`
has `k` nonzero entries and is obtained from `y (k + 1)` by replacing one of them by zero, such that
`y 1, …, y (card ι)` all lie in `p`. -/
theorem exists_signVector_flag {p : (ι → SignType) → Prop}
    (hp : ∀ x, x ≠ 0 → (p (-x) ↔ ¬p x)) :
    ∃ y : ℕ → ι → SignType, (∀ k ≤ Fintype.card ι, #{i | y k i ≠ 0} = k) ∧
      ∀ k < Fintype.card ι, p (y (k + 1)) ∧
        ∃ i, y (k + 1) i ≠ 0 ∧ y k = update (y (k + 1)) i 0 := by
  have h := sum_flagParity hp univ
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hcard : #{i | x i ≠ 0} = #(univ : Finset ι) := by
    congr 1; ext i; simpa using (mem_filter.1 hx).2 i
  obtain ⟨y, -, hy, hp'⟩ := exists_flag_of_flagParity_ne_zero _ x hcard hne
  exact ⟨y, hy, hp'⟩

end Percolation
