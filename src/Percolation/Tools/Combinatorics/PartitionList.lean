/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Setoid.Basic

/-!
# An executable list of all partitions of `Fin n`

A partition of `Fin n` is represented by the list `l` of length `n` whose entry number `i` is the
smallest element of the block of `i`. These lists are characterized by `l[i] ≤ i` and
`l[l[i]] = l[i]`, and they can be built entry by entry (`Setoid.blockLists`): a new element joins an
old block or forms a new one. So membership of a partition in a set of partitions can be tested on
these lists, by an algorithm.

* `Setoid.blockLists n`: the list of these lists (`Setoid.mem_blockLists`);
* `Setoid.ofList n l`: the partition of `Fin n` for the list `l`;
* `Setoid.finListOf E`: the partitions of `Fin n` that belong to a decidable set `E`, without
  repetitions (`Setoid.mem_finListOf`, `Setoid.nodup_finListOf`), and `Setoid.finList n`: all of
  them.
-/

@[expose] public section

namespace Setoid

variable {n : ℕ}

/-! ### Lists of smallest elements -/

/-- The lists of length `n` whose entry number `i` is the smallest element of the block of `i`, for
all partitions of the numbers less than `n`. -/
def blockLists : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (blockLists m).flatMap fun l =>
      (((List.range m).filter fun v => l.getD v 0 = v) ++ [m]).map fun v => l ++ [v]

/-- The entries of a list with one more entry. -/
private theorem getD_concat (l : List ℕ) (v i : ℕ) :
    (l ++ [v]).getD i 0 = if i < l.length then l.getD i 0 else if i = l.length then v else 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h₁ h₂
  · rw [List.getElem?_append_left h₁]
  · rw [h₂, List.getElem?_concat_length, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- **Membership in `blockLists`**: the entry number `i` is at most `i`, and it is the smallest
element of its own block. -/
theorem mem_blockLists {m : ℕ} {l : List ℕ} : l ∈ blockLists m ↔
    l.length = m ∧ ∀ i < m, l.getD i 0 ≤ i ∧ l.getD (l.getD i 0) 0 = l.getD i 0 := by
  induction m generalizing l with
  | zero => simp [blockLists]
  | succ m ih =>
    simp only [blockLists, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_singleton]
    constructor
    · rintro ⟨l, hl, v, hv, rfl⟩
      obtain ⟨hlen, h⟩ := ih.1 hl
      refine ⟨by simp [hlen], fun i hi => ?_⟩
      simp only [getD_concat, hlen]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have h₁ := h i hi
        rw [ite_eq_left hi, ite_eq_left (h₁.1.trans_lt hi)]
        exact h₁
      · rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
        rcases hv with ⟨hv, hv'⟩ | rfl
        · rw [ite_eq_left hv]
          exact ⟨hv.le, hv'⟩
        · simp
    · rintro ⟨hlen, h⟩
      obtain ⟨l, v, rfl⟩ : ∃ l' v, l = l' ++ [v] := by
        rcases List.eq_nil_or_concat l with rfl | ⟨l', v, rfl⟩
        · simp at hlen
        · exact ⟨l', v, by simp⟩
      have hlen' : l.length = m := by simpa using hlen
      simp only [getD_concat, hlen'] at h
      refine ⟨l, ih.2 ⟨hlen', fun i hi => ?_⟩, v, ?_, rfl⟩
      · have h₁ := h i (hi.trans (Nat.lt_succ_self m))
        rw [ite_eq_left hi] at h₁
        rwa [ite_eq_left (h₁.1.trans_lt hi)] at h₁
      · have h₁ := h m (Nat.lt_succ_self m)
        rw [ite_eq_right (lt_irrefl m), ite_eq_left rfl] at h₁
        rcases h₁.1.lt_or_eq with hv | hv
        · rw [ite_eq_left hv] at h₁
          exact .inl ⟨hv, h₁.2⟩
        · exact .inr hv

/-- The list `blockLists` has no repetitions. -/
theorem nodup_blockLists (m : ℕ) : (blockLists m).Nodup := by
  induction m with
  | zero => simp [blockLists]
  | succ m ih =>
    refine List.nodup_flatMap.2 ⟨fun l _ => ?_, ih.imp fun {l l'} hne => ?_⟩
    · refine List.Nodup.map (fun v v' h => by simpa using h) ?_
      refine List.nodup_append.2 ⟨List.nodup_range.filter _, List.nodup_singleton m, ?_⟩
      rintro a ha _ hb rfl
      rw [List.mem_singleton] at hb
      have := List.mem_range.1 (List.mem_of_mem_filter ha)
      omega
    · simp only [Function.onFun, List.disjoint_left, List.mem_map, not_exists, not_and]
      rintro _ ⟨v, -, rfl⟩ v' - h
      exact hne (List.append_inj_left' h rfl).symm

/-! ### Partitions -/

/-- The partition of `Fin n` for a list `l`: `i` and `j` are joined if the entries number `i` and
`j` of the list are equal. -/
def ofList (n : ℕ) (l : List ℕ) : Setoid (Fin n) :=
  ker fun i : Fin n => l.getD i 0

/-- The relation of `ofList`. -/
theorem ofList_rel {l : List ℕ} {i j : Fin n} :
    ofList n l i j ↔ l.getD (i : ℕ) 0 = l.getD (j : ℕ) 0 :=
  Iff.rfl

instance instDecidableOfList (l : List ℕ) (i j : Fin n) : Decidable (ofList n l i j) :=
  inferInstanceAs (Decidable (l.getD (i : ℕ) 0 = l.getD (j : ℕ) 0))

/-- Different lists belong to different partitions. -/
theorem eq_of_mem_blockLists {l l' : List ℕ} (hl : l ∈ blockLists n) (hl' : l' ∈ blockLists n)
    (h : ofList n l = ofList n l') : l = l' := by
  obtain ⟨hn, hl⟩ := mem_blockLists.1 hl
  obtain ⟨hn', hl'⟩ := mem_blockLists.1 hl'
  have key {i j : ℕ} (hi : i < n) (hj : j < n) :
      l.getD i 0 = l.getD j 0 ↔ l'.getD i 0 = l'.getD j 0 := by
    have h₁ := @ofList_rel n l ⟨i, hi⟩ ⟨j, hj⟩
    rw [h] at h₁
    exact h₁.symm.trans ofList_rel
  refine List.ext_getElem (hn.trans hn'.symm) fun i hi hi' => ?_
  rw [← List.getD_eq_getElem l 0 hi, ← List.getD_eq_getElem l' 0 hi']
  rw [hn] at hi
  have h₁ := hl i hi
  have h₂ := hl' i hi
  refine le_antisymm ?_ ?_
  · rw [(key hi (h₂.1.trans_lt hi)).2 h₂.2.symm]
    exact (hl _ (h₂.1.trans_lt hi)).1
  · rw [(key hi (h₁.1.trans_lt hi)).1 h₁.2.symm]
    exact (hl' _ (h₁.1.trans_lt hi)).1

/-- Every partition of `Fin n` belongs to a list of `blockLists n`. -/
theorem exists_mem_blockLists (π : Setoid (Fin n)) : ∃ l ∈ blockLists n, ofList n l = π := by
  classical
  have hne (i : Fin n) : (Finset.univ.filter fun j => π i j).Nonempty :=
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, π.refl' i⟩⟩
  let f : Fin n → Fin n := fun i => (Finset.univ.filter fun j => π i j).min' (hne i)
  have hf (i : Fin n) : π i (f i) := (Finset.mem_filter.1 (Finset.min'_mem _ (hne i))).2
  have hle {i j : Fin n} (h : π i j) : f i ≤ j :=
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
  have heq {i j : Fin n} (h : π i j) : f i = f j :=
    le_antisymm (hle (π.trans' h (hf j))) (hle (π.trans' (π.symm' h) (hf i)))
  have hget (i : Fin n) : (List.ofFn fun i => (f i : ℕ)).getD i 0 = f i := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨List.ofFn fun i => (f i : ℕ), mem_blockLists.2 ⟨by simp, fun i hi => ?_⟩,
    Setoid.ext fun i j => ?_⟩
  · have h₁ := hget ⟨i, hi⟩
    dsimp only at h₁
    rw [h₁, hget (f ⟨i, hi⟩)]
    exact ⟨hle (π.refl' _), congrArg Fin.val (heq (hf ⟨i, hi⟩)).symm⟩
  · rw [ofList_rel, hget, hget, ← Fin.ext_iff]
    exact ⟨fun h => π.trans' (hf i) (h ▸ π.symm' (hf j)), heq⟩

/-- **The list of the partitions of `Fin n` in a decidable set.** Membership is tested on the
lists of `blockLists n`. -/
def finListOf (E : Set (Setoid (Fin n))) [∀ l, Decidable (ofList n l ∈ E)] :
    List (Setoid (Fin n)) :=
  ((blockLists n).filter fun l => ofList n l ∈ E).map (ofList n)

/-- The partitions of `Fin n` in the set `E` are the members of `finListOf E`. -/
@[simp]
theorem mem_finListOf {E : Set (Setoid (Fin n))} [∀ l, Decidable (ofList n l ∈ E)]
    {π : Setoid (Fin n)} : π ∈ finListOf E ↔ π ∈ E := by
  simp only [finListOf, List.mem_map, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun ⟨l, ⟨_, hl⟩, h⟩ => h ▸ hl, fun hπ => ?_⟩
  obtain ⟨l, hl, rfl⟩ := exists_mem_blockLists π
  exact ⟨l, ⟨hl, hπ⟩, rfl⟩

/-- The list `finListOf E` has no repetitions. -/
theorem nodup_finListOf (E : Set (Setoid (Fin n))) [∀ l, Decidable (ofList n l ∈ E)] :
    (finListOf E).Nodup :=
  List.Nodup.map_on (fun _ hl _ hl' h => eq_of_mem_blockLists (List.mem_of_mem_filter hl)
    (List.mem_of_mem_filter hl') h) ((nodup_blockLists n).filter _)

/-- **The list of all partitions of `Fin n`.** -/
def finList (n : ℕ) : List (Setoid (Fin n)) :=
  finListOf Set.univ

/-- Every partition of `Fin n` is a member of the list. -/
@[simp]
theorem mem_finList (π : Setoid (Fin n)) : π ∈ finList n :=
  mem_finListOf.2 trivial

/-- The list of all partitions has no repetitions. -/
theorem nodup_finList (n : ℕ) : (finList n).Nodup :=
  nodup_finListOf _

end Setoid
