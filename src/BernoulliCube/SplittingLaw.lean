/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.MinimalSets
public import BernoulliCube.Splitting
public import BernoulliCube.Tools.Analysis.GibbsShearer

/-!
# A random splitting of a random minimal set

Outline: `GUIDE.md` §15.

Let `A j`, `j ∈ J`, be increasing events on the Boolean cube, and give every set `U` of coordinates
the weight `l^U = ∏ i ∈ U, l i`. Choose a minimal set `U` of the disjoint occurrence `□ A` with
probability proportional to `l^U`, and then one of the splittings of `U` among the events, all with
the same probability. `splittingLaw l A` is the law of this random splitting `t`.

If the `j`-th part `t j` is removed, then a splitting of a minimal set for the disjoint occurrence
of the other events remains (`sdiff_mem_minimalSets`). The number `completionShare l A j c` compares
the probability of `t j = c` with the value `l^c z_j / z`, where `z` and `z_j` are the weights of
the minimal sets for all events and for all events except `A j`: it is at most the share, by weight,
of those minimal sets for the other events that `c` completes to a minimal set for all events. So it
is at most `1` (`completionShare_le_one`). Moreover:

* `sum_mul_completionShare`: the mean of `l^c completionShare l A j c` over all `c`.
* `sum_splittingLaw_mul_one_sub_le`: for `n + 2` events the mean of
  `1 - completionShare l A j (t j)` is at most the reserve `∑ i, log z_i - (n + 1) log z`. In
  particular `z ^ (n + 1) ≤ ∏ i, z_i`: the minimal sets alone satisfy the Loomis–Whitney
  inequality, and if there is almost equality, then a typical part completes almost all minimal sets
  for the other events.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {A : J → Set (ι → Bool)} {U : Finset ι} {t : J → Finset ι} {l : ι → ℝ}

/-! ### Minimal sets without one part -/

/-- If a minimal set `U` for the disjoint occurrence of all events is split, then `U` without the
`j`-th part is a minimal set for the disjoint occurrence of the other events. -/
theorem sdiff_mem_minimalSets (hA : ∀ j, IsUpperSet (A j)) (hU : U ∈ minimalSets (boxAll A))
    (ht : t ∈ splittings A U) (j : J) :
    U \ t j ∈ minimalSets (boxAll fun i : {i // i ≠ j} => A i.val) := by
  obtain ⟨-, hmin⟩ := mem_minimalSets.1 hU
  obtain ⟨hd, hV, hs⟩ := mem_splittings.1 (restrict_mem_splittings ht j)
  refine mem_minimalSets.2 ⟨(IsUpperSet.mem_boxAll_iff fun i : {i // i ≠ j} => hA i).2
    ⟨fun i => t i, hd, fun i => ⟨fun k hk => ?_, hs i⟩⟩, fun V hV hVU => ?_⟩
  · rw [onesPoint_apply, decide_eq_true_iff, ← hV]
    exact mem_biUnion.2 ⟨i, mem_univ _, hk⟩
  · obtain ⟨K, hK, h⟩ := (IsUpperSet.mem_boxAll_iff fun i : {i // i ≠ j} => hA i).1 hV
    have hKV (i) : K i ⊆ V := fun k hk => by simpa using (h i).1 k hk
    have hdisj (i) : Disjoint (K i) (t j) :=
      disjoint_sdiff_self_left.mono_left ((hKV i).trans hVU)
    have hbox : onesPoint (V ∪ t j) ∈ boxAll A := by
      refine (IsUpperSet.mem_boxAll_iff hA).2
        ⟨fun i => if h : i = j then t j else K ⟨i, h⟩, fun i i' hi => ?_, fun i => ?_⟩
      · by_cases h1 : i = j <;> by_cases h2 : i' = j
        · exact absurd (h1.trans h2.symm) hi
        · simpa [Function.onFun, h1, h2] using (hdisj _).symm
        · simpa [Function.onFun, h1, h2] using hdisj _
        · simpa [Function.onFun, h1, h2] using hK (by simpa using hi)
      · by_cases hi : i = j
        · subst hi
          simp only [dite_true]
          exact ⟨fun k hk => by simp [hk], (mem_splittings.1 ht).2.2 i⟩
        · refine ⟨fun k hk => ?_, by simpa [hi] using (h ⟨i, hi⟩).2⟩
          have := hKV ⟨i, hi⟩ (by simpa [hi] using hk)
          simp [this]
    have hle : V ∪ t j ⊆ U :=
      union_subset (hVU.trans sdiff_subset) (subset_of_mem_splittings ht j)
    exact sdiff_le_iff.2 (union_comm V _ ▸ hmin hbox hle)

/-! ### The law of the random splitting -/

open Classical in
/-- The law of a random splitting: a minimal set `U` of the disjoint occurrence is chosen with
probability proportional to its weight, and then a splitting of `U` with equal probabilities. -/
noncomputable def splittingLaw (l : ι → ℝ) (A : J → Set (ι → Bool)) (t : J → Finset ι) : ℝ :=
  if univ.biUnion t ∈ minimalSets (boxAll A) ∧ t ∈ splittings A (univ.biUnion t) then
    (∏ i ∈ univ.biUnion t, l i) / #(splittings A (univ.biUnion t)) / minimalWeight l (boxAll A)
  else 0

/-- The weight of a splitting of a minimal set. -/
theorem splittingLaw_of_mem (hU : U ∈ minimalSets (boxAll A)) (ht : t ∈ splittings A U) :
    splittingLaw l A t = (∏ i ∈ U, l i) / #(splittings A U) / minimalWeight l (boxAll A) := by
  obtain rfl := (mem_splittings.1 ht).2.1
  exact ite_eq_left ⟨hU, ht⟩

/-- The law of the random splitting is nonnegative for nonnegative weights. -/
theorem splittingLaw_nonneg (hl : ∀ i, 0 ≤ l i) (A : J → Set (ι → Bool)) (t : J → Finset ι) :
    0 ≤ splittingLaw l A t := by
  rw [splittingLaw]
  split_ifs
  · exact div_nonneg (div_nonneg (prod_nonneg fun i _ => hl i) (Nat.cast_nonneg _))
      (minimalWeight_nonneg hl _)
  · exact le_rfl

/-- A mean under the law of the random splitting is the weighted mean over the minimal sets of the
means over their splittings. -/
theorem sum_splittingLaw_mul (l : ι → ℝ) (A : J → Set (ι → Bool)) (f : (J → Finset ι) → ℝ) :
    ∑ t, splittingLaw l A t * f t = (∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) *
      ((∑ t ∈ splittings A U, f t) / #(splittings A U))) / minimalWeight l (boxAll A) := by
  classical
  rw [← sum_fiberwise univ fun t : J → Finset ι => univ.biUnion t, sum_div,
    ← sum_subset (subset_univ (minimalSets (boxAll A)))]
  · refine sum_congr rfl fun U hU => ?_
    rw [← sum_subset (s₁ := splittings A U)]
    · rw [sum_congr rfl fun t ht => by rw [splittingLaw_of_mem hU ht], ← mul_sum]
      ring
    · exact fun t ht => mem_filter.2 ⟨mem_univ _, (mem_splittings.1 ht).2.1⟩
    · intro t ht ht'
      obtain rfl := (mem_filter.1 ht).2
      rw [splittingLaw, ite_eq_right fun h => ht' h.2, zero_mul]
  · intro U _ hU
    refine sum_eq_zero fun t ht => ?_
    obtain rfl := (mem_filter.1 ht).2
    rw [splittingLaw, ite_eq_right fun h => hU h.1, zero_mul]

/-- The minimal sets of a disjoint occurrence of increasing events have splittings. -/
theorem splittings_nonempty_of_mem_minimalSets [Nonempty J] (hA : ∀ j, IsUpperSet (A j))
    (hU : U ∈ minimalSets (boxAll A)) : (splittings A U).Nonempty :=
  (mem_boxAll_iff_splittings_nonempty hA).1 (mem_minimalSets.1 hU).prop

/-- The law of the random splitting has total mass one. -/
theorem sum_splittingLaw [Nonempty J] (hl : ∀ i, 0 < l i) (hA : ∀ j, IsUpperSet (A j))
    (hne : (boxAll A).Nonempty) : ∑ t, splittingLaw l A t = 1 := by
  have h := sum_splittingLaw_mul l A fun _ => 1
  simp only [mul_one] at h
  rw [h, div_eq_one_iff_eq (minimalWeight_pos hl hne).ne', minimalWeight]
  refine sum_congr rfl fun U hU => ?_
  have := (splittings_nonempty_of_mem_minimalSets hA hU).card_ne_zero
  rw [sum_const, nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.2 this), mul_one]

/-! ### The share of the minimal sets that a part completes -/

/-- The probability that the `j`-th part of the random splitting is `c`, divided by the number
`l^c z_j / z`, where `z` and `z_j` are the weights of the minimal sets for all events and for all
events except `A j`. -/
noncomputable def completionShare (l : ι → ℝ) (A : J → Set (ι → Bool)) (j : J) (c : Finset ι) : ℝ :=
  minimalWeight l (boxAll A) * (∑ t with t j = c, splittingLaw l A t) /
    ((∏ i ∈ c, l i) * minimalWeight l (boxAll fun i : {i // i ≠ j} => A i.val))

/-- The share is nonnegative. -/
theorem completionShare_nonneg (hl : ∀ i, 0 ≤ l i) (A : J → Set (ι → Bool)) (j : J)
    (c : Finset ι) : 0 ≤ completionShare l A j c :=
  div_nonneg (mul_nonneg (minimalWeight_nonneg hl _)
      (sum_nonneg fun t _ => splittingLaw_nonneg hl A t))
    (mul_nonneg (prod_nonneg fun i _ => hl i) (minimalWeight_nonneg hl _))

/-- The weight of the minimal sets times the probability of a given `j`-th part, as a sum over the
minimal sets. -/
theorem minimalWeight_mul_sum_filter (hl : ∀ i, 0 < l i) (hne : (boxAll A).Nonempty) (j : J)
    (c : Finset ι) : minimalWeight l (boxAll A) * ∑ t with t j = c, splittingLaw l A t =
      ∑ U ∈ minimalSets (boxAll A), (∏ i ∈ U, l i) *
        (#{t ∈ splittings A U | t j = c} / #(splittings A U)) := by
  have h := sum_splittingLaw_mul l A fun t => if t j = c then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul] at h
  rw [h, mul_div_cancel₀ _ (minimalWeight_pos hl hne).ne']

/-- The minimal sets that have a splitting with the `j`-th part `c` weigh at most as much as `c`
times the minimal sets for the other events. -/
theorem sum_minimalSets_le_mul_minimalWeight (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j))
    (j : J) (c : Finset ι) :
    ∑ U ∈ minimalSets (boxAll A) with ({t ∈ splittings A U | t j = c} : Finset _).Nonempty,
        ∏ i ∈ U, l i ≤
      (∏ i ∈ c, l i) * minimalWeight l (boxAll fun i : {i // i ≠ j} => A i.val) := by
  have hW (U : Finset ι) : 0 ≤ ∏ i ∈ U, l i := prod_nonneg fun i _ => hl i
  have hsub {U : Finset ι} (h : ({t ∈ splittings A U | t j = c} : Finset _).Nonempty) :
      c ⊆ U ∧ (U ∈ minimalSets (boxAll A) →
        U \ c ∈ minimalSets (boxAll fun i : {i // i ≠ j} => A i.val)) := by
    obtain ⟨t, ht⟩ := h
    rw [mem_filter] at ht
    obtain ⟨ht, rfl⟩ := ht
    exact ⟨subset_of_mem_splittings ht j, fun hU => sdiff_mem_minimalSets hA hU ht j⟩
  rw [minimalWeight, mul_sum]
  refine sum_le_sum_of_injOn (· \ c) (fun U hU U' hU' h => ?_)
    (image_subset_iff.2 fun U hU => (hsub (mem_filter.1 hU).2).2 (mem_filter.1 hU).1)
    (fun U hU => ?_) fun V _ _ => mul_nonneg (hW c) (hW V)
  · rw [← union_sdiff_of_subset (hsub (mem_filter.1 hU).2).1,
      ← union_sdiff_of_subset (hsub (mem_filter.1 hU').2).1]
    exact congrArg (c ∪ ·) h
  · exact ((prod_sdiff (hsub (mem_filter.1 hU).2).1).symm.trans (mul_comm _ _)).le

/-- **A part completes at most all minimal sets for the other events.** -/
theorem completionShare_le_one (hl : ∀ i, 0 < l i) (hA : ∀ j, IsUpperSet (A j)) (j : J)
    (c : Finset ι) : completionShare l A j c ≤ 1 := by
  have hW (U : Finset ι) : 0 < ∏ i ∈ U, l i := prod_pos fun i _ => hl i
  refine div_le_one_of_le₀ ?_ (mul_nonneg (hW c).le (minimalWeight_nonneg (fun i => (hl i).le) _))
  rcases (boxAll A).eq_empty_or_nonempty with he | hne
  · have : minimalWeight l (boxAll A) = 0 :=
      sum_eq_zero fun U hU => by simpa [he] using (mem_minimalSets.1 hU).prop
    rw [this, zero_mul]
    exact mul_nonneg (hW c).le (minimalWeight_nonneg (fun i => (hl i).le) _)
  rw [minimalWeight_mul_sum_filter hl hne]
  calc _ ≤ ∑ U ∈ minimalSets (boxAll A) with ({t ∈ splittings A U | t j = c} : Finset _).Nonempty,
        ∏ i ∈ U, l i := by
        rw [sum_filter]
        refine sum_le_sum fun U _ => ?_
        split_ifs with h
        · exact mul_le_of_le_one_right (hW U).le (div_le_one_of_le₀
            (Nat.cast_le.2 (card_filter_le _ _)) (Nat.cast_nonneg _))
        · rw [not_nonempty_iff_eq_empty.1 h, card_empty, Nat.cast_zero, zero_div, mul_zero]
    _ ≤ _ := sum_minimalSets_le_mul_minimalWeight (fun i => (hl i).le) hA j c

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- If all events can occur disjointly, then so can all events except one. -/
theorem boxAll_ne_nonempty (hne : (boxAll A).Nonempty) (j : J) :
    (boxAll fun i : {i // i ≠ j} => A i.val).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hK, h⟩ := mem_boxAll.1 hx
  exact ⟨x, mem_boxAll.2 ⟨fun i => K i, fun i i' hi => hK (by simpa using Subtype.coe_ne_coe.2 hi),
    fun i => h i⟩⟩

/-- The mean of the shares with the weights `l^c` over all sets `c`. -/
theorem sum_mul_completionShare [Nonempty J] (hl : ∀ i, 0 < l i) (hA : ∀ j, IsUpperSet (A j))
    (hne : (boxAll A).Nonempty) (j : J) :
    (∑ c, (∏ i ∈ c, l i) * completionShare l A j c) *
      minimalWeight l (boxAll fun i : {i // i ≠ j} => A i.val) = minimalWeight l (boxAll A) := by
  have hz := (minimalWeight_pos hl (boxAll_ne_nonempty hne j)).ne'
  have hW (U : Finset ι) : (∏ i ∈ U, l i) ≠ 0 := (prod_pos fun i _ => hl i).ne'
  rw [sum_mul]
  calc _ = ∑ c, minimalWeight l (boxAll A) * ∑ t with t j = c, splittingLaw l A t := by
        refine sum_congr rfl fun c _ => ?_
        rw [completionShare, ← mul_div_assoc, mul_div_mul_left _ _ (hW c), div_mul_cancel₀ _ hz]
    _ = minimalWeight l (boxAll A) := by
        rw [← mul_sum, sum_fiberwise univ (fun t => t j) (splittingLaw l A),
          sum_splittingLaw hl hA hne, mul_one]

/-- For the splittings `t` of a set `U`, let `r i t` be the number of splittings with the same
`i`-th part. Then `∑ t, ∏ i ≠ j, r i t ≤ r ^ (K - 1)`, where `r` is the number of all splittings and
`K` the number of events. -/
theorem sum_prod_ne_card_filter_splittings_le (A : J → Set (ι → Bool)) (U : Finset ι) (j : J) :
    ∑ t ∈ splittings A U, ∏ i : {i // i ≠ j}, #{s ∈ splittings A U | s i = t i} ≤
      #(splittings A U) ^ (Fintype.card J - 1) := by
  classical
  let R := (splittings A U).image fun t (i : {i // i ≠ j}) => t i
  have hinj : Set.InjOn (fun (t : J → Finset ι) (i : {i // i ≠ j}) => t i) (splittings A U) := by
    -- the `j`-th part is what the other parts leave
    have hj {t} (ht : t ∈ splittings A U) : t j = U \ univ.biUnion fun i : {i // i ≠ j} => t i := by
      rw [(mem_splittings.1 (restrict_mem_splittings ht j)).2.1,
        Finset.sdiff_sdiff_eq_self (subset_of_mem_splittings ht j)]
    intro t ht s hs h
    funext i
    by_cases hi : i = j
    · subst hi
      rw [hj ht, hj hs]
      exact congrArg (fun f : {k // k ≠ i} → Finset ι => U \ univ.biUnion f) h
    · exact congrFun h ⟨i, hi⟩
  have h := sum_prod_card_filter_le R
  rw [sum_image hinj, card_image_of_injOn hinj, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at h
  refine le_of_eq_of_le (sum_congr rfl fun t _ => prod_congr rfl fun i _ => ?_) h
  rw [filter_image, card_image_of_injOn (hinj.mono fun s hs => (mem_filter.1 hs).1)]

/-- The logarithmic form of `sum_prod_ne_card_filter_splittings_le`. -/
theorem sum_sum_log_card_filter_splittings_sub_le {n : ℕ} (hJ : Fintype.card J = n + 2)
    (A : J → Set (ι → Bool)) (U : Finset ι) (j : J) :
    ∑ t ∈ splittings A U, (∑ i : {i // i ≠ j}, Real.log #{s ∈ splittings A U | s i = t i} -
      n * Real.log #(splittings A U)) ≤ 0 := by
  rcases (splittings A U).eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
  have hr : (0 : ℝ) < #(splittings A U) := Nat.cast_pos.2 h.card_pos
  have hle : ∀ t ∈ splittings A U, ∑ i : {i // i ≠ j}, Real.log #{s ∈ splittings A U | s i = t i} -
      n * Real.log #(splittings A U) ≤
      (∏ i : {i // i ≠ j}, (#{s ∈ splittings A U | s i = t i} : ℝ)) /
        #(splittings A U) ^ n - 1 := by
    intro t ht
    have hpos (i : {i // i ≠ j}) : (0 : ℝ) < #{s ∈ splittings A U | s i = t i} :=
      Nat.cast_pos.2 (card_pos.2 ⟨t, mem_filter.2 ⟨ht, rfl⟩⟩)
    rw [← Real.log_prod fun i _ => (hpos i).ne', ← Real.log_pow,
      ← Real.log_div (prod_pos fun i _ => hpos i).ne' (pow_pos hr n).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (prod_pos fun i _ => hpos i) (pow_pos hr n))
  refine (sum_le_sum hle).trans ?_
  have h1 := sum_prod_ne_card_filter_splittings_le A U j
  rw [hJ, Nat.add_succ_sub_one] at h1
  have h2 : ∑ t ∈ splittings A U, ∏ i : {i // i ≠ j}, (#{s ∈ splittings A U | s i = t i} : ℝ) ≤
      #(splittings A U) ^ (n + 1) := by exact_mod_cast h1
  rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one, sub_nonpos,
    div_le_iff₀' (pow_pos hr n), ← pow_succ]
  exact h2

/-- For a splitting `t` of a set `U`, the logarithms of the weights of the sets `U \ t i`,
`i ≠ j`, have the sum `log l^(t j) + n log l^U`, where `n + 2` is the number of the events. -/
theorem sum_log_prod_sdiff {n : ℕ} (hJ : Fintype.card J = n + 2) (hl : ∀ i, 0 < l i)
    (ht : t ∈ splittings A U) (j : J) :
    ∑ i : {i // i ≠ j}, Real.log (∏ k ∈ U \ t i, l k) =
      Real.log (∏ k ∈ t j, l k) + n * Real.log (∏ k ∈ U, l k) := by
  have hW (V : Finset ι) : (∏ i ∈ V, l i) ≠ 0 := (prod_pos fun i _ => hl i).ne'
  have h := congrArg Real.log (prod_prod_sdiff_of_mem_splittings ht l)
  rw [Real.log_prod fun i _ => hW _, Real.log_pow, hJ, Nat.add_succ_sub_one,
    ← Fintype.sum_subtype_add_sum_subtype (· ≠ j)] at h
  have h1 : ∑ i : {i // ¬i ≠ j}, Real.log (∏ k ∈ U \ t i, l k) =
      Real.log (∏ k ∈ U \ t j, l k) :=
    Fintype.sum_eq_single (⟨j, not_not.2 rfl⟩ : {i // ¬i ≠ j}) fun i hi =>
      absurd (Subtype.ext (not_not.1 i.property)) hi
  have h2 : Real.log (∏ k ∈ U, l k) =
      Real.log (∏ k ∈ U \ t j, l k) + Real.log (∏ k ∈ t j, l k) := by
    rw [← prod_sdiff (subset_of_mem_splittings ht j), Real.log_mul (hW _) (hW _)]
  rw [h1] at h
  push_cast at h
  linarith

/-- **The reserve.** For `n + 2` increasing events the mean of
`1 - completionShare l A j (t j)` over the random splitting `t` is at most
`∑ i, log z_i - (n + 1) log z`. -/
theorem sum_splittingLaw_mul_one_sub_le {n : ℕ} (hJ : Fintype.card J = n + 2)
    (hl : ∀ i, 0 < l i) (hA : ∀ j, IsUpperSet (A j)) (hne : (boxAll A).Nonempty) (j : J) :
    ∑ t, splittingLaw l A t * (1 - completionShare l A j (t j)) ≤
      ∑ i, Real.log (minimalWeight l (boxAll fun k : {k // k ≠ i} => A k.val)) -
        (n + 1) * Real.log (minimalWeight l (boxAll A)) := by
  classical
  have : Nonempty J := ⟨j⟩
  have hl0 (i) : 0 ≤ l i := (hl i).le
  have hW (V : Finset ι) : 0 < ∏ i ∈ V, l i := prod_pos fun i _ => hl i
  set z := minimalWeight l (boxAll A) with hz
  let z' : J → ℝ := fun i => minimalWeight l (boxAll fun k : {k // k ≠ i} => A k.val)
  have hz0 : 0 < z := minimalWeight_pos hl hne
  have hz' (i) : 0 < z' i := minimalWeight_pos hl (boxAll_ne_nonempty hne i)
  let w := splittingLaw l A
  let S : Finset (J → Finset ι) := {t | 0 < w t}
  have hw0 (t) : 0 ≤ w t := splittingLaw_nonneg hl0 A t
  -- sums over all families are sums over the splittings of minimal sets
  have hS (f : (J → Finset ι) → ℝ) : ∑ t, w t * f t = ∑ t ∈ S, w t * f t := by
    refine (sum_subset (subset_univ S) fun t _ ht => ?_).symm
    rw [((hw0 t).eq_or_lt.resolve_right fun h => ht (mem_filter.2 ⟨mem_univ _, h⟩)).symm, zero_mul]
  have hmem {t} (ht : t ∈ S) :
      univ.biUnion t ∈ minimalSets (boxAll A) ∧ t ∈ splittings A (univ.biUnion t) := by
    by_contra h
    exact (mem_filter.1 ht).2.ne' (ite_eq_right h)
  let q : Finset ι → ℝ := fun c => ∑ s ∈ S with s j = c, w s
  have hq (c) : ∑ t with t j = c, w t = q c := by
    have := hS fun t => if t j = c then 1 else 0
    simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using this
  let E : (J → Finset ι) → ℝ := fun t =>
    ∑ i : {i // i ≠ j}, Real.log #{s ∈ splittings A (univ.biUnion t) | s i = t i} -
      n * Real.log #(splittings A (univ.biUnion t))
  let R : ∀ i : {i // i ≠ j}, ({k // k ≠ i.val} → Finset ι) → ℝ := fun i =>
    splittingLaw l fun k : {k // k ≠ i.val} => A k.val
  have hR1 (i : {i // i ≠ j}) : ∑ s, R i s = 1 :=
    have : Nonempty {k // k ≠ i.val} := ⟨⟨j, i.property.symm⟩⟩
    sum_splittingLaw hl (fun k => hA k) (boxAll_ne_nonempty hne i)
  have hRt {t} (ht : t ∈ S) (i : {i // i ≠ j}) : R i (fun k => t k) =
      (∏ k ∈ univ.biUnion t \ t i, l k) / #{s ∈ splittings A (univ.biUnion t) | s i = t i} /
        z' i := by
    rw [card_filter_splittings_eq (hmem ht).2 i]
    exact splittingLaw_of_mem (sdiff_mem_minimalSets hA (hmem ht).1 (hmem ht).2 i)
      (restrict_mem_splittings (hmem ht).2 i)
  have hcard {t} (ht : t ∈ S) (i : J) :
      (0 : ℝ) < #{s ∈ splittings A (univ.biUnion t) | s i = t i} :=
    Nat.cast_pos.2 (card_pos.2 ⟨t, mem_filter.2 ⟨(hmem ht).2, rfl⟩⟩)
  have hcard' {t} (ht : t ∈ S) : (0 : ℝ) < #(splittings A (univ.biUnion t)) :=
    Nat.cast_pos.2 (card_pos.2 ⟨t, (hmem ht).2⟩)
  have hGibbs := sum_mul_sum_log_sub_le_zero hJ j (S := S) (w := w)
    (fun t ht => (mem_filter.1 ht).2)
    (by simpa using (hS fun _ => 1).symm.trans (by simpa using sum_splittingLaw hl hA hne))
    (R := R) (fun i s => splittingLaw_nonneg hl0 _ s) (fun i => (hR1 i).le) fun t ht i => by
      rw [hRt ht i]
      exact div_pos (div_pos (hW _) (hcard ht i)) (hz' i)
  -- the numbers of splittings
  have hE : ∑ t ∈ S, w t * E t ≤ 0 := by
    rw [← hS, sum_splittingLaw_mul]
    refine div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun U _ => ?_) hz0.le
    refine mul_nonpos_of_nonneg_of_nonpos (hW U).le
      (div_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _))
    refine le_of_eq_of_le (sum_congr rfl fun t ht => ?_)
      (sum_sum_log_card_filter_splittings_sub_le hJ A U j)
    simp only [E, (mem_splittings.1 ht).2.1]
  -- one splitting
  have hterm : ∀ t ∈ S, w t * (1 - completionShare l A j (t j)) ≤
      w t * (∑ i, Real.log (R i fun k => t k) - Real.log (q (t j)) - n * Real.log (w t)) +
        w t * E t + w t * (∑ i, Real.log (z' i) - (n + 1) * Real.log z) := by
    intro t ht
    have hwt : w t = (∏ k ∈ univ.biUnion t, l k) / #(splittings A (univ.biUnion t)) / z :=
      splittingLaw_of_mem (hmem ht).1 (hmem ht).2
    have hqt : 0 < q (t j) := (mem_filter.1 ht).2.trans_le
      (single_le_sum (f := w) (fun s _ => hw0 s) (mem_filter.2 ⟨ht, rfl⟩))
    have hshare : completionShare l A j (t j) = z * q (t j) / ((∏ k ∈ t j, l k) * z' j) := by
      rw [← hq]
      rfl
    have h1 : 1 - completionShare l A j (t j) ≤
        Real.log (∏ k ∈ t j, l k) + Real.log (z' j) - Real.log z - Real.log (q (t j)) := by
      have hpos : 0 < z * q (t j) / ((∏ k ∈ t j, l k) * z' j) :=
        div_pos (mul_pos hz0 hqt) (mul_pos (hW _) (hz' j))
      have := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (mul_pos hz0 hqt).ne' (mul_pos (hW _) (hz' j)).ne',
        Real.log_mul hz0.ne' hqt.ne', Real.log_mul (hW _).ne' (hz' j).ne'] at this
      rw [hshare]
      linarith
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (hw0 t)
    have h2 : ∑ i, Real.log (R i fun k => t k) =
        ∑ i : {i // i ≠ j}, Real.log (∏ k ∈ univ.biUnion t \ t i, l k) -
          ∑ i : {i // i ≠ j}, Real.log #{s ∈ splittings A (univ.biUnion t) | s i = t i} -
          ∑ i : {i // i ≠ j}, Real.log (z' i) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [hRt ht i, Real.log_div (div_pos (hW _) (hcard ht i)).ne' (hz' i).ne',
        Real.log_div (hW _).ne' (hcard ht i).ne']
    have h3 : ∑ i, Real.log (z' i) = ∑ i : {i // i ≠ j}, Real.log (z' i) + Real.log (z' j) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ j)]
      congr 1
      exact Fintype.sum_eq_single (⟨j, not_not.2 rfl⟩ : {i // ¬i ≠ j}) fun i hi =>
        absurd (Subtype.ext (not_not.1 i.property)) hi
    rw [h2, sum_log_prod_sdiff hJ hl (hmem ht).2 j, h3, hwt,
      Real.log_div (div_pos (hW _) (hcard' ht)).ne' hz0.ne',
      Real.log_div (hW _).ne' (hcard' ht).ne']
    simp only [E]
    ring
  rw [hS]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul (f := w)]
  have hw1 : ∑ t ∈ S, w t = 1 := by
    simpa using (hS fun _ => 1).symm.trans (by simpa using sum_splittingLaw hl hA hne)
  rw [hw1, one_mul]
  exact add_le_of_nonpos_left (add_nonpos hGibbs hE)

end BernoulliCube
