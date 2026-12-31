/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import BernoulliCube.OpenWeight
public import BernoulliCube.Tools.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Splittings of a set of coordinates among events

Outline: `GUIDE.md` §15.

For events `A j` on the Boolean cube, with `j` in a finite set, `splittings A U` is the finite set
of the families of pairwise disjoint sets `t j` with union `U` such that `A j` occurs when exactly
the coordinates in `t j` are open. Increasing events occur disjointly at a point if and only if the
set `U` of its open coordinates has a splitting (`mem_boxAll_iff_splittings_nonempty`), so the
generating function of the disjoint occurrence is a sum over splittings
(`openWeight_boxAll_eq_sum`).

* Leaving out the `j`-th part maps the splittings of `U` with a given `j`-th part `t j` bijectively
  to the splittings of `U \ t j` for the remaining events (`restrict_mem_splittings`,
  `card_filter_splittings_eq`).
* Let `m j t` be the number of splittings of `U` with the same `j`-th part as `t`, and let `r` be
  the number of all splittings. Then `∑ t, ∏ j, m j t ≤ r ^ K` for `K` events
  (`sum_prod_card_filter_le`). For `K` equal events that do not occur when all coordinates are
  closed, the bound improves by the factor `K! / K ^ K`
  (`pow_mul_sum_prod_card_filter_splittings_le`).

The improvement is the case of the uniform law on the splittings of the following inequality
(`pow_mul_sum_prod_splittings_le`): if `K` independent random sets have the same law and are almost
surely nonempty, then they form a splitting of `U` with probability at most `K! / K ^ K`. For the
proof let `x ∈ U`, and let `p` and `q = 1 - p` be the probabilities that one random set contains `x`
or not. Exactly one of the `K` sets must contain `x`, and the others, which do not contain it, must
form a splitting of the rest. By induction the probability is at most
`K p q ^ (K - 1) (K - 1)! / (K - 1) ^ (K - 1) ≤ K! / K ^ K`.

For the event "at least one bit is `1`" this says that `m` random finite sets, chosen independently
by a law that does not charge the empty set, are pairwise disjoint with a prescribed union with
probability at most `m! / m ^ m` (`pow_mul_sum_prod_pairwise_disjoint_le`). This is the probability
that `m` balls that are thrown into `m` boxes fall into different boxes, so the bound is best
possible.
-/

@[expose] public section

open Finset
open scoped Nat

namespace BernoulliCube

/-! ### Splittings -/

section Splittings

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {A : J → Set (ι → Bool)} {U : Finset ι} {t : J → Finset ι}

open Classical in
/-- The splittings of a set `U` of coordinates for a family of events: the families of pairwise
disjoint sets `t j` with union `U` such that `A j` occurs when exactly the coordinates in `t j` are
open. -/
noncomputable def splittings (A : J → Set (ι → Bool)) (U : Finset ι) : Finset (J → Finset ι) :=
  {t | Pairwise (Function.onFun Disjoint t) ∧ univ.biUnion t = U ∧
    ∀ j, onesPoint (t j) ∈ A j}

/-- Membership in the splittings of a set. -/
theorem mem_splittings : t ∈ splittings A U ↔ Pairwise (Function.onFun Disjoint t) ∧
    univ.biUnion t = U ∧ ∀ j, onesPoint (t j) ∈ A j := by
  classical
  rw [splittings, mem_filter_univ]

/-- The parts of a splitting of `U` are subsets of `U`. -/
theorem subset_of_mem_splittings (ht : t ∈ splittings A U) (j : J) : t j ⊆ U :=
  (mem_splittings.1 ht).2.1 ▸ subset_biUnion_of_mem t (mem_univ j)

/-- Increasing events occur disjointly when exactly the coordinates in `U` are open if and only if
`U` has a splitting. -/
theorem mem_boxAll_iff_splittings_nonempty [Nonempty J] (hA : ∀ j, IsUpperSet (A j)) :
    onesPoint U ∈ boxAll A ↔ (splittings A U).Nonempty := by
  rw [IsUpperSet.mem_boxAll_iff hA]
  constructor
  · rintro ⟨K, hK, h⟩
    -- the coordinates of `U` in no set `K j` are added to the part with index `j₀`
    let j₀ : J := Classical.arbitrary J
    refine ⟨fun j => {i ∈ U | i ∈ K j ∨ j = j₀ ∧ ∀ j', i ∉ K j'},
      mem_splittings.2 ⟨fun j j' hj => ?_, ?_, fun j => hA j (fun i => ?_) (h j).2⟩⟩
    · refine disjoint_left.2 fun i hi hi' => ?_
      have h := disjoint_left.1 (hK hj)
      grind
    · ext i
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      grind
    · by_cases hi : i ∈ K j
      · simp [hi, of_decide_eq_true ((h j).1 i hi)]
      · simp [hi]
  · rintro ⟨t, ht⟩
    exact ⟨t, (mem_splittings.1 ht).1, fun j =>
      ⟨fun i hi => decide_eq_true (subset_of_mem_splittings ht j hi), (mem_splittings.1 ht).2.2 j⟩⟩

/-- The generating function of a disjoint occurrence of increasing events as a sum over families of
sets: the weight of every set `U` is divided evenly among the splittings of `U`. -/
theorem openWeight_boxAll_eq_sum [Nonempty J] (hA : ∀ j, IsUpperSet (A j)) (l : ι → ℝ) :
    openWeight l (boxAll A) = ∑ t : J → Finset ι,
      if t ∈ splittings A (univ.biUnion t) then
        (∏ i ∈ univ.biUnion t, l i) / #(splittings A (univ.biUnion t)) else 0 := by
  classical
  rw [openWeight_eq_sum_finset, ← sum_fiberwise univ fun t : J → Finset ι => univ.biUnion t,
    sum_filter]
  refine sum_congr rfl fun U _ => ?_
  have h : ∑ t : J → Finset ι with univ.biUnion t = U,
      (if t ∈ splittings A (univ.biUnion t) then
        (∏ i ∈ univ.biUnion t, l i) / (#(splittings A (univ.biUnion t)) : ℝ) else 0) =
      ∑ t ∈ splittings A U, (∏ i ∈ U, l i) / (#(splittings A U) : ℝ) := by
    rw [← sum_filter]
    refine sum_congr (ext fun t => ?_) fun t ht => ?_
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hU, ht⟩ => hU ▸ ht, fun ht => by rw [(mem_splittings.1 ht).2.1]; exact ⟨rfl, ht⟩⟩
    · rw [(mem_splittings.1 ht).2.1]
  rw [h, sum_const, nsmul_eq_mul]
  split_ifs with hU
  · have h := ((mem_boxAll_iff_splittings_nonempty hA).1 hU).card_ne_zero
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h)]
  · rw [mem_boxAll_iff_splittings_nonempty hA, not_nonempty_iff_eq_empty] at hU
    simp [hU]

/-- Without its `j`-th part, a splitting of `U` is a splitting of `U \ t j` for the family without
its `j`-th event. -/
theorem restrict_mem_splittings (ht : t ∈ splittings A U) (j : J) :
    (fun i : {i // i ≠ j} => t i) ∈ splittings (fun i : {i // i ≠ j} => A i) (U \ t j) := by
  obtain ⟨hd, rfl, hA⟩ := mem_splittings.1 ht
  refine mem_splittings.2 ⟨fun i i' h => hd (Subtype.coe_ne_coe.2 h), ?_, fun i => hA i⟩
  ext i
  simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨j', hj', hi⟩
    exact ⟨⟨j', hi⟩, disjoint_left.1 (hd hj') hi⟩
  · rintro ⟨⟨j', hi⟩, hij⟩
    exact ⟨j', fun h => hij (h ▸ hi), hi⟩

/-- The splittings of `U` with a given `j`-th part `t j` correspond to the splittings of `U \ t j`
for the family without its `j`-th event. -/
theorem card_filter_splittings_eq (ht : t ∈ splittings A U) (j : J) :
    #{s ∈ splittings A U | s j = t j} =
      #(splittings (fun i : {i // i ≠ j} => A i) (U \ t j)) := by
  refine card_nbij' (fun s i => s i) (fun s i => if h : i = j then t j else s ⟨i, h⟩) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hs, hj⟩ := mem_filter.1 hs
    exact hj ▸ restrict_mem_splittings hs j
  · intro s hs
    obtain ⟨hd, hU, hA⟩ := mem_splittings.1 hs
    have hs' : ∀ i, Disjoint (s i) (t j) := fun i =>
      disjoint_sdiff_self_left.mono_left (subset_of_mem_splittings hs i)
    refine mem_filter.2 ⟨mem_splittings.2 ⟨fun i i' h => ?_, ?_, fun i => ?_⟩, by simp⟩
    · by_cases hi : i = j <;> by_cases hi' : i' = j
      · exact absurd (hi.trans hi'.symm) h
      · simpa [Function.onFun, hi, hi'] using (hs' _).symm
      · simpa [Function.onFun, hi, hi'] using hs' _
      · simpa [Function.onFun, hi, hi'] using hd (by simpa using h)
    · rw [← sdiff_union_of_subset (subset_of_mem_splittings ht j), ← hU]
      ext i
      simp only [mem_biUnion, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨i', hi⟩
        by_cases h : i' = j
        · exact Or.inr (by simpa [h] using hi)
        · exact Or.inl ⟨⟨i', h⟩, by simpa [h] using hi⟩
      · rintro (⟨i', hi⟩ | hi)
        · exact ⟨i', by simpa [i'.property] using hi⟩
        · exact ⟨j, by simpa using hi⟩
    · by_cases hi : i = j
      · subst hi
        simpa using (mem_splittings.1 ht).2.2 i
      · simpa [hi] using hA ⟨i, hi⟩
  · intro s hs
    ext1 i
    by_cases hi : i = j
    · simp [hi, (mem_filter.1 hs).2]
    · simp [hi]
  · intro s hs
    ext1 i
    simp [i.property]

/-- Every coordinate of `U` lies in all but one of the sets `U \ t j` of a splitting `t`. -/
theorem prod_prod_sdiff_of_mem_splittings (ht : t ∈ splittings A U) (l : ι → ℝ) :
    ∏ j, ∏ i ∈ U \ t j, l i = (∏ i ∈ U, l i) ^ (Fintype.card J - 1) := by
  obtain ⟨hd, rfl, -⟩ := mem_splittings.1 ht
  rw [prod_comm' (t' := univ.biUnion t) (s' := fun i => {j | i ∉ t j})
    (by simp [and_comm]), ← prod_pow]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
  have : ({j' | i ∉ t j'} : Finset J) = univ.erase j := by
    ext j'
    simp only [mem_filter_univ, mem_erase, mem_univ, and_true]
    exact ⟨fun h h' => h (h' ▸ hj), fun h h' => disjoint_left.1 (hd h) h' hj⟩
  rw [this, prod_const, card_erase_of_mem (mem_univ j), card_univ]

end Splittings

/-! ### Counting splittings with a common part -/

/-- For a finite set `R` of families `t`, let `m j a` be the number of families in `R` with `j`-th
member `a`. Then the sum over `t ∈ R` of the products of the `m j (t j)` is at most `|R| ^ |J|`. -/
theorem sum_prod_card_filter_le {J X : Type*} [Fintype J] [Finite X] [DecidableEq X]
    (R : Finset (J → X)) : ∑ t ∈ R, ∏ j, #{s ∈ R | s j = t j} ≤ #R ^ Fintype.card J := by
  classical
  have := Fintype.ofFinite X
  let m : J → X → ℕ := fun j a => #{s ∈ R | s j = a}
  have hm : ∀ j, ∑ a, m j a = #R := fun j =>
    (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  calc ∑ t ∈ R, ∏ j, m j (t j)
      ≤ ∑ t : J → X, ∏ j, m j (t j) := sum_le_sum_of_subset (subset_univ R)
    _ = ∏ j, ∑ a, m j a := (Fintype.prod_sum m).symm
    _ = #R ^ Fintype.card J := by simp only [hm, prod_const, card_univ]

/-! ### Splittings for copies of one event -/

section Const

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Set (ι → Bool)} {U : Finset ι}

/-- Splittings may be relabelled along an equivalence. -/
theorem comp_equiv_mem_splittings {J J' : Type*} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] {A : J → Set (ι → Bool)} {t : J → Finset ι} (ht : t ∈ splittings A U)
    (e : J' ≃ J) : t ∘ e ∈ splittings (A ∘ e) U := by
  obtain ⟨hd, rfl, hA⟩ := mem_splittings.1 ht
  refine mem_splittings.2 ⟨hd.comp_of_injective e.injective, ?_, fun j => hA (e j)⟩
  ext i
  simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
  exact (e.surjective.exists (p := fun j => i ∈ t j)).symm

/-- Without its `l`-th part, a splitting of `U` for `k + 1` copies of one event is a splitting of
`U \ t l` for `k` copies. -/
theorem removeNth_mem_splittings {k : ℕ} {t : Fin (k + 1) → Finset ι}
    (ht : t ∈ splittings (fun _ : Fin (k + 1) => A) U) (l : Fin (k + 1)) :
    l.removeNth t ∈ splittings (fun _ : Fin k => A) (U \ t l) :=
  comp_equiv_mem_splittings (restrict_mem_splittings ht l) (finSuccAboveEquiv l)

/-- The number of splittings for copies of one event with a given `j`-th part is the same for every
`j`. -/
theorem card_filter_splittings_const {J : Type*} [Fintype J] [DecidableEq J]
    (A : Set (ι → Bool)) (U a : Finset ι) (j j' : J) :
    #{s ∈ splittings (fun _ : J => A) U | s j = a} =
      #{s ∈ splittings (fun _ : J => A) U | s j' = a} := by
  refine card_nbij' (· ∘ Equiv.swap j j') (· ∘ Equiv.swap j j') (fun s hs => ?_) (fun s hs => ?_)
    (fun s _ => ?_) fun s _ => ?_
  · rw [mem_coe, mem_filter] at hs ⊢
    exact ⟨comp_equiv_mem_splittings hs.1 _, by simpa using hs.2⟩
  · rw [mem_coe, mem_filter] at hs ⊢
    exact ⟨comp_equiv_mem_splittings hs.1 _, by simpa using hs.2⟩
  all_goals exact funext fun i => congrArg s (Equiv.swap_apply_self j j' i)

/-- An upper bound for a sum over the splittings of `U` into `k + 1` parts by sums over the
splittings into `k` parts: a given `x ∈ U` lies in exactly one part `a`, and the other parts split
`U \ a`. -/
theorem sum_prod_splittings_succ_le {k : ℕ} {w : Finset ι → ℝ} (hw : ∀ a, 0 ≤ w a) {x : ι}
    (hx : x ∈ U) {B : ℝ} (hB : ∀ a, ∑ s ∈ splittings (fun _ : Fin k => A) (U \ a),
      ∏ m, (if x ∉ s m then w (s m) else 0) ≤ B) :
    ∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U, ∏ j, w (t j) ≤
      (k + 1) * ((∑ a with x ∈ a, w a) * B) := by
  let w' : Finset ι → ℝ := fun a => if x ∉ a then w a else 0
  have hw' : ∀ a, 0 ≤ w' a := fun a => by dsimp only [w']; split_ifs <;> simp [hw a]
  -- the contribution of the splittings with `x` in the `l`-th part
  have hpart : ∀ l : Fin (k + 1), (∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U with x ∈ t l,
      w (t l) * ∏ m, w' (l.removeNth t m)) ≤ (∑ a with x ∈ a, w a) * B := by
    intro l
    calc _ ≤ ∑ y ∈ (univ.filter (x ∈ ·)).sigma fun a => splittings (fun _ : Fin k => A) (U \ a),
            w y.1 * ∏ m, w' (y.2 m) := by
          refine sum_le_sum_of_injOn (fun t => ⟨t l, l.removeNth t⟩) (fun t _ t' _ h => ?_)
            (image_subset_iff.2 fun t ht => ?_) (fun t _ => le_rfl)
            fun y _ _ => mul_nonneg (hw _) (prod_nonneg fun m _ => hw' _)
          · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
            rw [← l.insertNth_self_removeNth t, ← l.insertNth_self_removeNth t', h1, eq_of_heq h2]
          · obtain ⟨ht, hx⟩ := mem_filter.1 ht
            exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hx⟩, removeNth_mem_splittings ht l⟩
      _ ≤ (∑ a with x ∈ a, w a) * B := by
          rw [sum_sigma, sum_mul]
          refine sum_le_sum fun a _ => ?_
          simp only [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hB a) (hw a)
  have hle : ∀ t ∈ splittings (fun _ : Fin (k + 1) => A) U,
      ∏ j, w (t j) ≤ ∑ l, if x ∈ t l then w (t l) * ∏ m, w' (l.removeNth t m) else 0 := by
    intro t ht
    obtain ⟨hd, hU, -⟩ := mem_splittings.1 ht
    obtain ⟨l, -, hl⟩ := mem_biUnion.1 (hU.symm ▸ hx)
    refine le_of_eq_of_le ?_ (single_le_sum (fun l _ => ?_) (mem_univ l))
    · rw [Fin.prod_univ_succAbove _ l, ite_eq_left hl]
      congr 1
      exact prod_congr rfl fun m _ =>
        (ite_eq_left (disjoint_right.1 (hd (l.succAbove_ne m)) hl)).symm
    · split_ifs
      exacts [mul_nonneg (hw _) (prod_nonneg fun m _ => hw' _), le_rfl]
  calc ∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U, ∏ j, w (t j)
      ≤ ∑ l, ∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U with x ∈ t l,
          w (t l) * ∏ m, w' (l.removeNth t m) := by
        simp only [sum_filter]
        exact (sum_le_sum hle).trans_eq sum_comm
    _ ≤ ∑ _l : Fin (k + 1), (∑ a with x ∈ a, w a) * B := sum_le_sum fun l _ => hpart l
    _ = (k + 1) * ((∑ a with x ∈ a, w a) * B) := by simp

/-- Let `w` be nonnegative weights on the subsets of a finite set. For copies of an event that does
not occur when all coordinates are closed, the sum over the splittings `t` of `U` into `k` parts of
the products of the weights of the parts satisfies
`k ^ k * ∑ t, ∏ j, w (t j) ≤ k! * (∑ a, w a) ^ k`. -/
theorem pow_mul_sum_prod_splittings_le (hA : (fun _ => false) ∉ A) {w : Finset ι → ℝ}
    (hw : ∀ a, 0 ≤ w a) (k : ℕ) (U : Finset ι) :
    (k : ℝ) ^ k * ∑ t ∈ splittings (fun _ : Fin k => A) U, ∏ j, w (t j) ≤
      k ! * (∑ a, w a) ^ k := by
  induction k generalizing w U with
  | zero =>
    have : #(splittings (fun _ : Fin 0 => A) U) ≤ 1 := (card_le_univ _).trans_eq (by simp)
    simpa using this
  | succ k ih =>
    obtain h | ⟨t, ht⟩ := (splittings (fun _ : Fin (k + 1) => A) U).eq_empty_or_nonempty
    · rw [h, sum_empty, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sum_nonneg fun a _ => hw a) _)
    obtain ⟨x, hx⟩ : (t 0).Nonempty := ne_empty_iff_nonempty.1 fun h0 => hA <| by
      simpa [h0] using (mem_splittings.1 ht).2.2 0
    have hk : (0 : ℝ) < k ^ k := by exact_mod_cast Nat.pow_self_pos
    set p := ∑ a with x ∈ a, w a
    set q := ∑ a with x ∉ a, w a with hq
    have hB : ∀ a, ∑ s ∈ splittings (fun _ : Fin k => A) (U \ a),
        ∏ m, (if x ∉ s m then w (s m) else 0) ≤ k ! * q ^ k / k ^ k := fun a => by
      rw [le_div_iff₀' hk, hq, sum_filter]
      exact ih (w := fun b => if x ∉ b then w b else 0)
        (fun b => by split_ifs <;> simp [hw b]) (U \ a)
    calc ((k + 1 : ℕ) : ℝ) ^ (k + 1) *
          ∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U, ∏ j, w (t j)
        ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) * ((k + 1) * (p * (k ! * q ^ k / k ^ k))) := by
          gcongr
          exact sum_prod_splittings_succ_le hw (subset_of_mem_splittings ht 0 hx) hB
      _ = (k + 1) * k ! / k ^ k * ((k + 1 : ℝ) ^ (k + 1) * (p * q ^ k)) := by
          push_cast
          ring
      _ ≤ (k + 1) * k ! / k ^ k * (k ^ k * (p + q) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (succ_pow_mul_mul_pow_le
            (sum_nonneg fun a _ => hw a) (sum_nonneg fun a _ => hw a) k)
            (div_nonneg (by positivity) hk.le)
      _ = (k + 1)! * (∑ a, w a) ^ (k + 1) := by
          rw [sum_filter_add_sum_filter_not, ← mul_assoc, div_mul_cancel₀ _ hk.ne',
            Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

/-- The improvement of `sum_prod_card_filter_le` by the factor `K! / K ^ K`, where `K = k + 1`, for
the splittings of a set for `K` copies of one event that does not occur when all coordinates are
closed. -/
theorem pow_mul_sum_prod_card_filter_splittings_le (hA : (fun _ => false) ∉ A) (k : ℕ)
    (U : Finset ι) :
    (k + 1) ^ (k + 1) * ∑ t ∈ splittings (fun _ : Fin (k + 1) => A) U,
        ∏ j, #{s ∈ splittings (fun _ : Fin (k + 1) => A) U | s j = t j} ≤
      (k + 1)! * #(splittings (fun _ : Fin (k + 1) => A) U) ^ (k + 1) := by
  have h := pow_mul_sum_prod_splittings_le hA
    (w := fun a => (#{s ∈ splittings (fun _ : Fin (k + 1) => A) U | s 0 = a} : ℝ))
    (fun a => Nat.cast_nonneg _) (k + 1) U
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (t := univ)
    (s := splittings (fun _ : Fin (k + 1) => A) U) (f := fun s => s 0) fun _ _ => mem_univ _] at h
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun t _ => prod_congr rfl fun j _ =>
    card_filter_splittings_const A U (t j) j 0)) ?_
  exact_mod_cast h

end Const

/-! ### Random pieces rarely fit -/

open scoped Classical in
/-- **Random pieces rarely fit.** If `m` finite sets are chosen independently by a law `w` with
`w ∅ = 0`, then they are pairwise disjoint with union `U` with probability at most `m! / m ^ m`. -/
theorem pow_mul_sum_prod_pairwise_disjoint_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {w : Finset ι → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h1 : ∑ a, w a = 1) (h0 : w ∅ = 0) (m : ℕ) (U : Finset ι) :
    ∑ t : Fin m → Finset ι with Pairwise (Function.onFun Disjoint t) ∧ univ.biUnion t = U,
      ∏ j, w (t j) ≤ m.factorial / m ^ m := by
  have hm : (0 : ℝ) < (m : ℝ) ^ m := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · positivity
  have h := pow_mul_sum_prod_splittings_le (A := {x : ι → Bool | ∃ i, x i = true}) (by simp) hw m U
  rw [h1, one_pow, mul_one] at h
  rw [le_div_iff₀' hm]
  refine (mul_le_mul_of_nonneg_left (le_of_eq ?_) hm.le).trans h
  refine (sum_subset (fun t ht => ?_) fun t ht ht' => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, (mem_splittings.1 ht).1, (mem_splittings.1 ht).2.1⟩
  · -- one of the pieces is empty
    obtain ⟨j, hj⟩ : ∃ j, t j = ∅ := by
      by_contra! hne
      refine ht' (mem_splittings.2 ⟨(mem_filter.1 ht).2.1, (mem_filter.1 ht).2.2, fun j => ?_⟩)
      obtain ⟨i, hi⟩ := hne j
      exact ⟨i, by simpa using hi⟩
    exact prod_eq_zero (mem_univ j) (by rw [hj, h0])

end BernoulliCube
