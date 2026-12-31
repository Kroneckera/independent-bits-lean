/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DecisionTree

/-!
# Probe rules: transcripts and prefix sets

A *probe rule* reads the coordinates of a word `x : ι → Bool` one at a time: from the answers read
so far it chooses the next coordinate, never one already read, or stops. This file defines the
transcript of a rule and proves that it is read by a decision tree. See `GUIDE.md`, section 20.

* `ProbeRule ι`: the rule `next : List (ι × Bool) → Option ι`. `r.shift a` is the rule after the
  first answer `a`, and `r.Reads i` says that `r` reads `i` after some answers.
* `r.history k x`: the first `k` probes of `r` on `x` with their answers, oldest first
  (`history_succ`). `r.answer j x` is the `j`-th probe with its answer, `none` once `r` has stopped;
  `r.prefixSet k x` is the set of the first `k` probes; `r.probeCount k x` and `r.openCount k x` are
  the numbers of probes and of open answers among them.
* `isStoppingSet_prefixSet`, `isDecisionTree_prefixSet`: the prefix sets are stopping sets read by a
  decision tree. By `history_eq_iff` the history on `y` is that on `x` exactly when `y` agrees with
  `x` on the probes of `x`.
* `prod_answer_elim`, `prod_prefixSet_eq_prod_answer` and their additive forms: products and sums
  over the steps are products and sums over the prefix set.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-- A *probe rule* on the cube `ι → Bool`: from the answers read so far (coordinate and bit, oldest
first) it chooses the next coordinate to read, or stops (`none`). It never chooses a coordinate
that has already been read. -/
structure ProbeRule (ι : Type*) where
  /-- The next coordinate to read after the given answers, or `none` to stop. -/
  next : List (ι × Bool) → Option ι
  /-- A probe rule never reads a coordinate twice. -/
  next_fresh : ∀ h i, next h = some i → i ∉ h.map Prod.fst

namespace ProbeRule

variable (r : ProbeRule ι)

/-- The coordinate `i` is read by `r` after some answers. -/
def Reads (i : ι) : Prop :=
  ∃ h, r.next h = some i

/-- The rule after the first answer `a`: it reads as `r` does after `a`. -/
def shift (a : ι × Bool) : ProbeRule ι where
  next h := r.next (a :: h)
  next_fresh _ i hi hm := r.next_fresh _ i hi (List.mem_cons_of_mem _ hm)

@[simp]
theorem shift_next (a : ι × Bool) (h : List (ι × Bool)) : (r.shift a).next h = r.next (a :: h) :=
  rfl

variable {r}

/-- A coordinate read by a shifted rule is read by the rule. -/
theorem Reads.of_shift {a : ι × Bool} {i : ι} (h : (r.shift a).Reads i) : r.Reads i :=
  let ⟨l, hl⟩ := h
  ⟨a :: l, hl⟩

variable (r)

/-- After the answer at `i`, the rule never reads `i` again. -/
theorem not_reads_shift (i : ι) (b : Bool) : ¬(r.shift (i, b)).Reads i := by
  rintro ⟨_, hh⟩
  exact r.next_fresh _ i hh (List.mem_cons_self ..)

/-- The first `k` probes of the rule `r` on the word `x`, with their answers `x i`, oldest
first. -/
def history : ProbeRule ι → ℕ → (ι → Bool) → List (ι × Bool)
  | _, 0, _ => []
  | r, k + 1, x =>
    match r.next [] with
    | none => []
    | some i => (i, x i) :: (r.shift (i, x i)).history k x

@[simp]
theorem history_zero (x : ι → Bool) : r.history 0 x = [] :=
  rfl

/-- A rule that stops at once reads nothing. -/
theorem history_succ_of_next_eq_none (h : r.next [] = none) (k : ℕ) (x : ι → Bool) :
    r.history (k + 1) x = [] := by
  simp [history, h]

/-- The first probe of a rule, followed by the probes of the shifted rule. -/
theorem history_succ_of_next_eq_some {i : ι} (h : r.next [] = some i) (k : ℕ) (x : ι → Bool) :
    r.history (k + 1) x = (i, x i) :: (r.shift (i, x i)).history k x := by
  simp [history, h]

/-- **One more probe**: the `(k + 1)`-st probe is chosen by the rule from the first `k`
answers. -/
theorem history_succ (k : ℕ) (x : ι → Bool) :
    r.history (k + 1) x =
      r.history k x ++ ((r.next (r.history k x)).map fun i => (i, x i)).toList := by
  induction k generalizing r with
  | zero =>
    rcases h : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r h, h]
    · simp [history_succ_of_next_eq_some r h, h]
  | succ k ih =>
    rcases h : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r h, h]
    · rw [history_succ_of_next_eq_some r h, history_succ_of_next_eq_some r h, ih]
      simp

/-- Every answer of the history is the bit of the word at the probed coordinate. -/
theorem snd_eq_of_mem_history {k : ℕ} {x : ι → Bool} {a : ι × Bool} (h : a ∈ r.history k x) :
    a.2 = x a.1 := by
  induction k generalizing r with
  | zero => simp at h
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r hn] at h
    · rw [history_succ_of_next_eq_some r hn] at h
      rcases List.mem_cons.1 h with rfl | h
      · rfl
      · exact ih _ h

/-- Every probed coordinate is read by the rule. -/
theorem reads_of_mem_history {k : ℕ} {x : ι → Bool} {a : ι × Bool} (h : a ∈ r.history k x) :
    r.Reads a.1 := by
  induction k generalizing r with
  | zero => simp at h
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r hn] at h
    · rw [history_succ_of_next_eq_some r hn] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], hn⟩
      · exact (ih _ h).of_shift

/-- No coordinate is probed twice. -/
theorem nodup_map_fst_history (k : ℕ) (x : ι → Bool) : ((r.history k x).map Prod.fst).Nodup := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r hn]
    · rw [history_succ_of_next_eq_some r hn, List.map_cons, List.nodup_cons]
      refine ⟨fun hi => ?_, ih _⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
      exact r.not_reads_shift a.1 (x a.1) ((r.shift (a.1, x a.1)).reads_of_mem_history ha)

/-- At most `k` probes are made in `k` steps. -/
theorem length_history_le (k : ℕ) (x : ι → Bool) : (r.history k x).length ≤ k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [history_succ_of_next_eq_none r hn]
    · simpa [history_succ_of_next_eq_some r hn] using ih _

/-- The first `k` probes are a prefix of the first `l ≥ k` probes. -/
theorem history_prefix {k l : ℕ} (hkl : k ≤ l) (x : ι → Bool) :
    r.history k x <+: r.history l x := by
  induction l, hkl using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l _ ih => exact ih.trans (r.history_succ l x ▸ List.prefix_append _ _)

/-- A rule that made fewer than `k` probes in `k` steps has stopped. -/
theorem next_history_eq_none {k : ℕ} {x : ι → Bool} (h : (r.history k x).length < k) :
    r.next (r.history k x) = none := by
  induction k generalizing r with
  | zero => simp at h
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simpa [history_succ_of_next_eq_none r hn] using hn
    · rw [history_succ_of_next_eq_some r hn] at h ⊢
      exact ih _ (by simpa using h)

/-- A rule that has stopped makes no more probes. -/
theorem history_eq_of_next_eq_none {k l : ℕ} {x : ι → Bool}
    (h : r.next (r.history k x) = none) (hkl : k ≤ l) : r.history l x = r.history k x := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l _ ih => rw [history_succ, ih, h]; simp

/-- A rule that made fewer than `k` probes in `k` steps makes no more probes. -/
theorem history_eq_of_length_lt {k l : ℕ} (hkl : k ≤ l) {x : ι → Bool}
    (h : (r.history k x).length < k) : r.history l x = r.history k x :=
  r.history_eq_of_next_eq_none (r.next_history_eq_none h) hkl

/-- The history does not read a coordinate that the rule never reads. -/
theorem history_update_of_not_reads {i : ι} (hi : ¬r.Reads i) [DecidableEq ι] (k : ℕ)
    (x : ι → Bool) (b : Bool) : r.history k (Function.update x i b) = r.history k x := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rcases hn : r.next [] with _ | j
    · simp [history_succ_of_next_eq_none r hn]
    · have hj : j ≠ i := fun hji => hi ⟨[], hji ▸ hn⟩
      rw [history_succ_of_next_eq_some r hn, history_succ_of_next_eq_some r hn,
        Function.update_of_ne hj, ih _ fun h => hi h.of_shift]

section Fintype

variable [Fintype ι]

/-- After `Fintype.card ι` steps every rule has stopped. -/
theorem next_history_card (x : ι → Bool) :
    r.next (r.history (Fintype.card ι) x) = none := by
  by_contra h
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h
  have hlen : ¬(r.history (Fintype.card ι) x).length < Fintype.card ι :=
    fun hlt => h (r.next_history_eq_none hlt)
  have hcard := (List.nodup_cons.2
    ⟨r.next_fresh _ i hi, r.nodup_map_fst_history (Fintype.card ι) x⟩).length_le_card
  rw [List.length_cons, List.length_map] at hcard
  omega

/-- The whole transcript is made in `Fintype.card ι` steps. -/
theorem history_eq_history_card {k : ℕ} (hk : Fintype.card ι ≤ k) (x : ι → Bool) :
    r.history k x = r.history (Fintype.card ι) x :=
  r.history_eq_of_next_eq_none (r.next_history_card x) hk

/-- The whole transcript of a rule that has stopped after `k` steps is made in `k` steps. -/
theorem history_card_eq_of_next_eq_none {k : ℕ} {x : ι → Bool}
    (h : r.next (r.history k x) = none) :
    r.history (Fintype.card ι) x = r.history k x := by
  rcases le_total k (Fintype.card ι) with hk | hk
  · exact r.history_eq_of_next_eq_none h hk
  · exact (r.history_eq_history_card hk x).symm

end Fintype

/-! ### Answers, prefix sets and counts -/

/-- The `j`-th probe of `r` on `x` (counting from `0`) with its answer, or `none` if `r` has
stopped before. -/
def answer (j : ℕ) (x : ι → Bool) : Option (ι × Bool) :=
  (r.history (j + 1) x)[j]?

/-- The first answer. -/
theorem answer_zero (x : ι → Bool) : r.answer 0 x = (r.next []).map fun i => (i, x i) := by
  rcases hn : r.next [] with _ | i
  · simp [answer, history_succ_of_next_eq_none r hn]
  · simp [answer, history_succ_of_next_eq_some r hn]

/-- The later answers are those of the shifted rule. -/
theorem answer_succ_of_next_eq_some {i : ι} (h : r.next [] = some i) (j : ℕ) (x : ι → Bool) :
    r.answer (j + 1) x = (r.shift (i, x i)).answer j x := by
  simp [answer, history_succ_of_next_eq_some r h]

/-- A rule that stops at once gives no answers. -/
theorem answer_of_next_eq_none (h : r.next [] = none) (j : ℕ) (x : ι → Bool) :
    r.answer j x = none := by
  simp [answer, history_succ_of_next_eq_none r h]

/-- The answers do not read a coordinate that the rule never reads. -/
theorem answer_update_of_not_reads {i : ι} (hi : ¬r.Reads i) [DecidableEq ι] (j : ℕ)
    (x : ι → Bool) (b : Bool) : r.answer j (Function.update x i b) = r.answer j x := by
  simp [answer, history_update_of_not_reads r hi]

/-- A probed coordinate is read by the rule. -/
theorem reads_of_answer_eq_some {j : ℕ} {x : ι → Bool} {a : ι × Bool}
    (h : r.answer j x = some a) : r.Reads a.1 := by
  exact r.reads_of_mem_history (List.mem_of_getElem? h)

/-- The number of probes among the first `k` steps. -/
def probeCount (k : ℕ) (x : ι → Bool) : ℕ :=
  (r.history k x).length

/-- The number of open answers among the first `k` probes. -/
def openCount (k : ℕ) (x : ι → Bool) : ℕ :=
  (r.history k x).countP fun a => a.2

/-- The number of open answers as a sum over the steps. -/
theorem openCount_eq_sum (k : ℕ) (x : ι → Bool) :
    (r.openCount k x : ℝ) = ∑ j ∈ range k, (r.answer j x).elim 0 fun a => bitInd a.2 := by
  induction k generalizing r with
  | zero => simp [openCount]
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [openCount, history_succ_of_next_eq_none r hn, answer_of_next_eq_none r hn]
    · rw [sum_range_succ']
      simp only [answer_succ_of_next_eq_some r hn, answer_zero, hn, Option.map_some,
        Option.elim_some, ← ih]
      cases hx : x i <;> simp [openCount, history_succ_of_next_eq_some r hn, hx, bitInd]

/-- There are at most as many open answers as probes. -/
theorem openCount_le_probeCount (k : ℕ) (x : ι → Bool) : r.openCount k x ≤ r.probeCount k x :=
  List.countP_le_length

variable [DecidableEq ι]

/-- **Peeling off the first probe** `i`: on a word with the bit `b` at `i`, a product along the
answers is the factor of `(i, b)` times the product along the rule shifted by `(i, b)`. The factor
of a step `j` after the rule has stopped is `c j`. -/
@[to_additive /-- **Peeling off the first probe** `i`: on a word with the bit `b` at `i`, a sum
along the answers is the term of `(i, b)` plus the sum along the rule shifted by `(i, b)`. The
term of a step `j` after the rule has stopped is `c j`. -/]
theorem prod_range_succ_answer_update {M : Type*} [CommMonoid M] {i : ι} (h : r.next [] = some i)
    (c : ℕ → M) (f : ℕ → ι × Bool → M) (k : ℕ) (x : ι → Bool) (b : Bool) :
    ∏ j ∈ range (k + 1), (r.answer j (Function.update x i b)).elim (c j) (f j) =
      f 0 (i, b) * ∏ j ∈ range k, ((r.shift (i, b)).answer j x).elim (c (j + 1)) (f (j + 1)) := by
  rw [prod_range_succ', mul_comm]
  simp only [answer_zero, h, answer_succ_of_next_eq_some r h, Function.update_self,
    Option.map_some, Option.elim_some, answer_update_of_not_reads _ (r.not_reads_shift i b)]

/-- The set of the first `k` probes of `r` on `x`. -/
def prefixSet (k : ℕ) (x : ι → Bool) : Finset ι :=
  ((r.history k x).map Prod.fst).toFinset

/-- A coordinate is among the first `k` probes when it appears in the history, with the bit of the
word as its answer. -/
theorem mem_prefixSet {k : ℕ} {x : ι → Bool} {i : ι} :
    i ∈ r.prefixSet k x ↔ (i, x i) ∈ r.history k x := by
  unfold prefixSet
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← r.snd_eq_of_mem_history ha]
    exact ha
  · intro h
    exact ⟨(i, x i), h, rfl⟩

/-- The prefix set has one element per probe. -/
theorem card_prefixSet (k : ℕ) (x : ι → Bool) : #(r.prefixSet k x) = r.probeCount k x := by
  unfold prefixSet probeCount
  rw [List.toFinset_card_of_nodup (r.nodup_map_fst_history k x), List.length_map]

/-- The prefix sets grow with the number of steps. -/
theorem prefixSet_mono {k l : ℕ} (hkl : k ≤ l) (x : ι → Bool) :
    r.prefixSet k x ⊆ r.prefixSet l x := by
  intro i hi
  rw [mem_prefixSet] at hi ⊢
  exact (r.history_prefix hkl x).subset hi

/-- The probes of `r` are read by `r`. -/
theorem reads_of_mem_prefixSet {k : ℕ} {x : ι → Bool} {i : ι} (h : i ∈ r.prefixSet k x) :
    r.Reads i := by
  rw [mem_prefixSet] at h
  exact r.reads_of_mem_history h

/-- The prefix set after the first probe. -/
theorem prefixSet_succ_of_next_eq_some {i : ι} (h : r.next [] = some i) (k : ℕ) (x : ι → Bool) :
    r.prefixSet (k + 1) x = insert i ((r.shift (i, x i)).prefixSet k x) := by
  unfold prefixSet
  rw [history_succ_of_next_eq_some r h, List.map_cons, List.toFinset_cons]

/-- **The history is decided by the probed coordinates**: a word that agrees with `x` on the first
`k` probes of `x` has the history of `x`, and conversely. -/
theorem history_eq_iff {k : ℕ} {x y : ι → Bool} :
    r.history k y = r.history k x ↔ ∀ i ∈ r.prefixSet k x, y i = x i := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · have h1 : (i, x i) ∈ r.history k y := by
      rw [h]
      exact r.mem_prefixSet.1 hi
    exact (r.snd_eq_of_mem_history h1).symm
  · induction k generalizing r with
    | zero => rfl
    | succ k ih =>
      rcases hn : r.next [] with _ | i
      · simp [history_succ_of_next_eq_none r hn]
      · have hi : i ∈ r.prefixSet (k + 1) x := by
          rw [r.prefixSet_succ_of_next_eq_some hn]
          exact Finset.mem_insert_self _ _
        have hyi : y i = x i := h i hi
        rw [history_succ_of_next_eq_some r hn, history_succ_of_next_eq_some r hn, hyi,
          ih (r.shift (i, x i)) fun j hj => h j (by
            rw [r.prefixSet_succ_of_next_eq_some hn]
            exact Finset.mem_insert_of_mem hj)]

/-- **The first `k` probes form a stopping set.** -/
theorem isStoppingSet_prefixSet (k : ℕ) : IsStoppingSet (r.prefixSet k) := by
  intro x y hxy
  have h : r.history k y = r.history k x :=
    r.history_eq_iff.2 fun i hi => (hxy i hi).symm
  unfold prefixSet
  rw [h]

/-- **The first `k` probes are read by a decision tree.** -/
theorem isDecisionTree_prefixSet (k : ℕ) : IsDecisionTree (r.prefixSet k) := by
  induction k generalizing r with
  | zero =>
    refine (IsDecisionTree.const (∅ : Finset ι)).congr fun x => ?_
    simp [prefixSet]
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · refine (IsDecisionTree.const (∅ : Finset ι)).congr fun x => ?_
      simp [prefixSet, history_succ_of_next_eq_none r hn]
    · refine IsDecisionTree.node i (ih (r.shift (i, false))) (ih (r.shift (i, true))) ?_ ?_ ?_
      · intro x b
        unfold prefixSet
        rw [history_update_of_not_reads _ (r.not_reads_shift i false)]
      · intro x b
        unfold prefixSet
        rw [history_update_of_not_reads _ (r.not_reads_shift i true)]
      · intro x
        rw [r.prefixSet_succ_of_next_eq_some hn]
        cases x i <;> simp

/-- **Products along the answers.** With the factor `c` at every step after the rule has stopped,
the product along the first `k` steps is the product over the prefix set times `c` to the number of
these steps. -/
@[to_additive /-- **Sums along the answers.** With the term `c` at every step after the rule has
stopped, the sum along the first `k` steps is the sum over the prefix set plus `c` times the number
of these steps. -/]
theorem prod_answer_elim {M : Type*} [CommMonoid M] (c : M) (f : ι × Bool → M) (k : ℕ)
    (x : ι → Bool) :
    ∏ j ∈ range k, (r.answer j x).elim c f =
      (∏ i ∈ r.prefixSet k x, f (i, x i)) * c ^ (k - r.probeCount k x) := by
  induction k generalizing r with
  | zero => simp [prefixSet]
  | succ k ih =>
    rcases hn : r.next [] with _ | i
    · simp [prefixSet, probeCount, history_succ_of_next_eq_none r hn, answer_of_next_eq_none r hn]
    · have hnot : i ∉ (r.shift (i, x i)).prefixSet k x := fun h =>
        r.not_reads_shift i (x i) ((r.shift (i, x i)).reads_of_mem_prefixSet h)
      have hcount : r.probeCount (k + 1) x = (r.shift (i, x i)).probeCount k x + 1 := by
        simp [probeCount, history_succ_of_next_eq_some r hn]
      rw [prefixSet_succ_of_next_eq_some r hn, prod_insert hnot, prod_range_succ', hcount,
        Nat.add_sub_add_right, mul_assoc, ← ih (r.shift (i, x i)), mul_comm]
      simp only [answer_succ_of_next_eq_some r hn, answer_zero, hn, Option.map_some,
        Option.elim_some]

/-- The product of a function of the answers over the prefix set is the product over the
steps. -/
@[to_additive /-- The sum of a function of the answers over the prefix set is the sum over the
steps. -/]
theorem prod_prefixSet_eq_prod_answer {M : Type*} [CommMonoid M] (f : ι × Bool → M) (k : ℕ)
    (x : ι → Bool) :
    ∏ i ∈ r.prefixSet k x, f (i, x i) = ∏ j ∈ range k, (r.answer j x).elim 1 f := by
  rw [prod_answer_elim, one_pow, mul_one]

/-- The open answers among the first `k` probes are the open coordinates of the prefix set. -/
theorem card_filter_prefixSet (k : ℕ) (x : ι → Bool) :
    #{i ∈ r.prefixSet k x | x i = true} = r.openCount k x := by
  have h := r.sum_prefixSet_eq_sum_answer (fun a => bitInd a.2) k x
  rw [← r.openCount_eq_sum] at h
  rw [← Nat.cast_inj (R := ℝ), ← h, natCast_card_filter]
  rfl

end ProbeRule

end BernoulliCube
