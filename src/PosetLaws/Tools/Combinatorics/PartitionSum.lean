/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Tactic.Ring

/-!
# Sums over the partitions of a finite set

Mathlib-only tool. Three ways to run through the partitions of a finite set `S`:

* **a marked block** (`Finpartition.sum_sum_parts`): a partition of `S` with one of its blocks is
  the same as a nonempty subset `T` of `S` with a partition of `S \ T`;
* **the block of one element** (`Finpartition.sum_eq_sum_block`): for `i ∈ S`, a partition of `S` is
  the same as a subset `T ∋ i` of `S` with a partition of `S \ T`;
* **insertion of one element** (`Finpartition.sum_univ_insert`): a partition of `S ∪ {x}` arises
  from a partition of `S`, where `x` becomes a block of its own or joins one of the blocks.

The *weighted sum* `Finpartition.weightedSum w a S = ∑ π, w |π| * ∏ B ∈ π, a B` collects products
over the blocks, with a weight that depends on the number of blocks. For it the three rules read
`sum_powerset_mul_weightedSum`, `weightedSum_eq_sum_block`, `weightedSum_insert`; if every block
counts `|B| - q` places for a new element, the last rule is `weightedSum_insert_of_forall`.
-/

@[expose] public section

open Finset

namespace Finpartition

variable {ι : Type*} [DecidableEq ι]

/-! ### Three ways to run through the partitions -/

section Sums

variable {M : Type*} [AddCommMonoid M] {S : Finset ι}

/-- Without one of its blocks `B`, a partition of `S` covers `S \ B`. -/
theorem sup_erase_parts (π : Finpartition S) {B : Finset ι} (hB : B ∈ π.parts) :
    (π.parts.erase B).sup id = S \ B := by
  ext a
  simp only [mem_sup, mem_erase, id, mem_sdiff]
  constructor
  · rintro ⟨C, ⟨hCB, hC⟩, ha⟩
    exact ⟨π.subset hC ha, fun haB => hCB (π.eq_of_mem_parts hC hB ha haB)⟩
  · rintro ⟨ha, haB⟩
    obtain ⟨C, hC, haC⟩ := π.exists_mem ha
    exact ⟨C, ⟨fun h => haB (h ▸ haC), hC⟩, haC⟩

/-- A nonempty set is not a block of a partition of its complement. -/
theorem notMem_parts_sdiff {T : Finset ι} (hT : T.Nonempty) (ρ : Finpartition (S \ T)) :
    T ∉ ρ.parts := fun h => by
  obtain ⟨a, ha⟩ := hT
  exact (mem_sdiff.1 (ρ.subset h ha)).2 ha

/-- **Partitions with a marked block**: a partition of `S` with one of its blocks is a nonempty
subset `T` of `S` with a partition of `S \ T`. -/
theorem sum_sum_parts (S : Finset ι) (F : Finset ι → Finset (Finset ι) → M) :
    ∑ π : Finpartition S, ∑ B ∈ π.parts, F B (π.parts.erase B) =
      ∑ T ∈ S.powerset with T.Nonempty, ∑ ρ : Finpartition (S \ T), F T ρ.parts := by
  rw [sum_sigma', sum_sigma']
  have hT {x : Σ T : Finset ι, Finpartition (S \ T)}
      (hx : x ∈ ({T ∈ S.powerset | T.Nonempty}).sigma fun _ => univ) :
      x.1 ⊆ S ∧ x.1.Nonempty := by simpa using hx
  refine sum_bij'
    (fun x hx => ⟨x.2, x.1.ofSubset (erase_subset x.2 _)
      (x.1.sup_erase_parts (mem_sigma.1 hx).2)⟩)
    (fun x hx => ⟨x.2.extend (hT hx).2.ne_empty sdiff_disjoint
      (sdiff_union_of_subset (hT hx).1), x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨π, B⟩ hx
    have hB : B ∈ π.parts := (mem_sigma.1 hx).2
    simpa using ⟨π.subset hB, π.nonempty_of_mem_parts hB⟩
  · rintro ⟨T, ρ⟩ hx
    simp
  · rintro ⟨π, B⟩ hx
    have hB : B ∈ π.parts := (mem_sigma.1 hx).2
    exact Sigma.ext (Finpartition.ext (insert_erase hB)) HEq.rfl
  · rintro ⟨T, ρ⟩ hx
    exact Sigma.ext rfl
      (heq_of_eq (Finpartition.ext (erase_insert (notMem_parts_sdiff (hT hx).2 ρ))))
  · exact fun _ _ => rfl

/-- **The block of one element**: for `i ∈ S`, a partition of `S` is a subset `T ∋ i` of `S` with a
partition of `S \ T`. -/
theorem sum_eq_sum_block {i : ι} (hi : i ∈ S) (G : Finset (Finset ι) → M) :
    ∑ π : Finpartition S, G π.parts =
      ∑ T ∈ S.powerset with i ∈ T, ∑ ρ : Finpartition (S \ T), G (insert T ρ.parts) := by
  have h := sum_sum_parts S fun B ρ => if i ∈ B then G (insert B ρ) else 0
  have hl : ∀ π : Finpartition S,
      ∑ B ∈ π.parts, (if i ∈ B then G (insert B (π.parts.erase B)) else 0) = G π.parts := by
    intro π
    obtain ⟨B, hB, hiB⟩ := π.exists_mem hi
    rw [sum_eq_single_of_mem B hB fun C hC hCB =>
      ite_eq_right fun hiC => hCB (π.eq_of_mem_parts hC hB hiC hiB), ite_eq_left hiB,
      insert_erase hB]
  rw [sum_congr rfl fun π _ => hl π] at h
  rw [h, sum_filter, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hiT : i ∈ T
  · simp [hiT, show T.Nonempty from ⟨i, hiT⟩]
  · simp [hiT]

/-- **Insertion of one element**: a partition of `S ∪ {x}` arises from a partition of `S`, where `x`
becomes a block of its own or joins one of the blocks. -/
theorem sum_univ_insert {x : ι} (hx : x ∉ S) (G : Finset (Finset ι) → M) :
    ∑ π : Finpartition (insert x S), G π.parts =
      ∑ π : Finpartition S, (G (insert {x} π.parts) +
        ∑ B ∈ π.parts, G (insert (insert x B) (π.parts.erase B))) := by
  have hxT : ∀ T ∈ S.powerset, x ∉ T := fun T hT h => hx (mem_powerset.1 hT h)
  have hs : ∀ T ∈ S.powerset, insert x S \ insert x T = S \ T := fun T hT => by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hx]
  rw [sum_eq_sum_block (mem_insert_self x S), sum_filter, sum_powerset_insert hx,
    sum_eq_zero fun T hT => ite_eq_right (hxT T hT), zero_add, sum_add_distrib,
    sum_sum_parts S fun B ρ => G (insert (insert x B) ρ), sum_filter,
    ← add_sum_erase _ _ (empty_mem_powerset S), ← add_sum_erase _ _ (empty_mem_powerset S)]
  have h0 : ∀ T ∈ S.powerset, ∑ ρ : Finpartition (insert x S \ insert x T),
      G (insert (insert x T) ρ.parts) =
        ∑ ρ : Finpartition (S \ T), G (insert (insert x T) ρ.parts) :=
    fun T hT => by rw [hs T hT]
  have h1 : ∑ ρ : Finpartition (S \ ∅), G (insert (insert x ∅) ρ.parts) =
      ∑ ρ : Finpartition S, G (insert {x} ρ.parts) := by rw [sdiff_empty]; rfl
  rw [ite_eq_left (mem_insert_self _ _), h0 _ (empty_mem_powerset S), h1,
    ite_eq_right Finset.not_nonempty_empty, zero_add]
  refine congrArg _ (sum_congr rfl fun T hT => ?_)
  rw [ite_eq_left (mem_insert_self _ _), h0 _ (mem_of_mem_erase hT),
    ite_eq_left (nonempty_of_ne_empty (ne_of_mem_erase hT))]

/-- The empty set has one partition, without blocks. -/
theorem sum_univ_empty (G : Finset (Finset ι) → M) :
    ∑ π : Finpartition (∅ : Finset ι), G π.parts = G ∅ := by
  have h : ∀ π : Finpartition (∅ : Finset ι), π.parts = ∅ := fun π => π.parts_eq_empty_iff.2 rfl
  have : Unique (Finpartition (∅ : Finset ι)) :=
    ⟨⟨Finpartition.empty _⟩, fun π => Finpartition.ext ((h π).trans (h _).symm)⟩
  rw [Fintype.sum_unique, h]

end Sums

/-! ### Weighted sums -/

section WeightedSum

variable {R : Type*} [CommSemiring R] {S : Finset ι}

/-- The sum of `w |π| * ∏ B ∈ π, a B` over the partitions `π` of `S`: every block `B` brings the
factor `a B`, and `w` is a weight for the number of blocks. -/
def weightedSum (w : ℕ → R) (a : Finset ι → R) (S : Finset ι) : R :=
  ∑ π : Finpartition S, w #π.parts * ∏ B ∈ π.parts, a B

/-- Only the values of `a` at the nonempty subsets of `S` count. -/
theorem weightedSum_congr {w : ℕ → R} {a b : Finset ι → R}
    (h : ∀ B ⊆ S, B.Nonempty → a B = b B) : weightedSum w a S = weightedSum w b S :=
  sum_congr rfl fun π _ => congrArg _ <| prod_congr rfl fun _ hB =>
    h _ (π.subset hB) (π.nonempty_of_mem_parts hB)

/-- Only the weights of at most `|S|` blocks count, and not the weight of no block if `S` is not
empty. -/
theorem weightedSum_congr_weight {v w : ℕ → R} (a : Finset ι → R)
    (h : ∀ k ≤ #S, (S.Nonempty → k ≠ 0) → v k = w k) : weightedSum v a S = weightedSum w a S := by
  refine sum_congr rfl fun π _ => ?_
  rw [h _ π.card_parts_le_card fun hS => card_ne_zero.2 (π.parts_nonempty hS.ne_empty)]

@[simp]
theorem weightedSum_empty (w : ℕ → R) (a : Finset ι → R) : weightedSum w a ∅ = w 0 := by
  rw [weightedSum, sum_univ_empty fun P => w #P * ∏ B ∈ P, a B, card_empty, prod_empty, mul_one]

theorem mul_weightedSum (c : R) (w : ℕ → R) (a : Finset ι → R) :
    c * weightedSum w a S = weightedSum (fun k => c * w k) a S := by
  simp only [weightedSum, mul_sum, mul_assoc]

theorem weightedSum_add (v w : ℕ → R) (a : Finset ι → R) :
    weightedSum (fun k => v k + w k) a S = weightedSum v a S + weightedSum w a S := by
  simp only [weightedSum, add_mul, sum_add_distrib]

/-- A constant factor in every block gives a power that depends on the number of blocks. -/
theorem weightedSum_const_mul (c : R) (w : ℕ → R) (a : Finset ι → R) :
    weightedSum w (fun B => c * a B) S = weightedSum (fun k => c ^ k * w k) a S := by
  simp only [weightedSum, prod_mul_distrib, prod_const]
  exact sum_congr rfl fun _ _ => by ring

/-- Sum over the choice of a nonempty block and of a partition of the rest. -/
theorem sum_powerset_mul_weightedSum (w : ℕ → R) (a : Finset ι → R) (S : Finset ι) :
    ∑ T ∈ S.powerset with T.Nonempty, a T * weightedSum w a (S \ T) =
      weightedSum (fun k => k * w (k - 1)) a S := by
  simp only [weightedSum, mul_sum]
  rw [← sum_sum_parts S fun T P => a T * (w #P * ∏ B ∈ P, a B)]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_congr rfl fun B hB => show _ = w (#π.parts - 1) * ∏ B ∈ π.parts, a B by
    rw [card_erase_of_mem hB, ← mul_prod_erase _ _ hB]; ring, sum_const, nsmul_eq_mul, mul_assoc]

/-- Sum over the block of `i` and over the partitions of the rest. -/
theorem weightedSum_eq_sum_block {i : ι} (hi : i ∈ S) (w : ℕ → R) (a : Finset ι → R) :
    weightedSum w a S =
      ∑ T ∈ S.powerset with i ∈ T, a T * weightedSum (fun k => w (k + 1)) a (S \ T) := by
  rw [weightedSum, sum_eq_sum_block hi fun P => w #P * ∏ B ∈ P, a B]
  refine sum_congr rfl fun T hT => ?_
  have hT' : T.Nonempty := ⟨i, (mem_filter.1 hT).2⟩
  rw [weightedSum, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [card_insert_of_notMem (notMem_parts_sdiff hT' ρ), prod_insert (notMem_parts_sdiff hT' ρ)]
  ring

/-- A weighted sum is linear in the factors `a B` of the blocks `B` that contain a given element
`i`: if `a = r b + s c` for these blocks, and `a = b = c` for all others, then
`∑ (a) = r ∑ (b) + s ∑ (c)`. -/
theorem weightedSum_eq_add_of_mem {i : ι} (hi : i ∈ S) (w : ℕ → R) {a b c : Finset ι → R} (r s : R)
    (h : ∀ B ⊆ S, i ∈ B → a B = r * b B + s * c B) (hb : ∀ B ⊆ S, i ∉ B → b B = a B)
    (hc : ∀ B ⊆ S, i ∉ B → c B = a B) :
    weightedSum w a S = r * weightedSum w b S + s * weightedSum w c S := by
  simp only [weightedSum_eq_sum_block hi, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTS, hiT⟩ := mem_filter.1 hT
  have hn : ∀ B ⊆ S \ T, i ∉ B := fun B hB hiB => (mem_sdiff.1 (hB hiB)).2 hiT
  rw [weightedSum_congr fun B hB _ => hb B (hB.trans sdiff_subset) (hn B hB),
    weightedSum_congr fun B hB _ => hc B (hB.trans sdiff_subset) (hn B hB),
    h T (mem_powerset.1 hTS) hiT]
  ring

/-- Sum over the block of a new element `x` and over the partitions of the rest. -/
theorem weightedSum_insert_eq_sum_block {x : ι} (hx : x ∉ S) (w : ℕ → R) (a : Finset ι → R) :
    weightedSum w a (insert x S) =
      ∑ T ∈ S.powerset, a (insert x T) * weightedSum (fun k => w (k + 1)) a (S \ T) := by
  rw [weightedSum_eq_sum_block (mem_insert_self x S), sum_filter, sum_powerset_insert hx,
    sum_eq_zero fun T hT => ite_eq_right fun h => hx (mem_powerset.1 hT h), zero_add]
  refine sum_congr rfl fun T hT => ?_
  rw [ite_eq_left (mem_insert_self x T), insert_sdiff_insert, sdiff_insert_of_notMem hx]

/-- Insertion of one element `x` into the partitions of `S`. -/
theorem weightedSum_insert {x : ι} (hx : x ∉ S) (w : ℕ → R) (a : Finset ι → R) :
    weightedSum w a (insert x S) = ∑ π : Finpartition S, (w (#π.parts + 1) *
      (a {x} * ∏ B ∈ π.parts, a B) +
        w #π.parts * ∑ B ∈ π.parts, a (insert x B) * ∏ C ∈ π.parts.erase B, a C) := by
  rw [weightedSum, sum_univ_insert hx fun P => w #P * ∏ B ∈ P, a B]
  refine sum_congr rfl fun π _ => ?_
  have hn : ∀ B, x ∈ B → B ∉ π.parts := fun B hB h => hx (π.subset h hB)
  rw [card_insert_of_notMem (hn _ (mem_singleton_self x)),
    prod_insert (hn _ (mem_singleton_self x)), mul_sum]
  refine congrArg _ (sum_congr rfl fun B hB => ?_)
  have hB' : insert x B ∉ π.parts.erase B := fun h =>
    hn _ (mem_insert_self x B) (mem_of_mem_erase h)
  rw [card_insert_of_notMem hB', prod_insert hB', card_erase_add_one hB]

/-- A set with one element has one partition. -/
theorem weightedSum_singleton (w : ℕ → R) (a : Finset ι → R) (i : ι) :
    weightedSum w a {i} = w 1 * a {i} := by
  simpa [mul_comm] using weightedSum_insert_eq_sum_block (notMem_empty i) w a

/-- A set with two elements has two partitions. -/
theorem weightedSum_pair {i j : ι} (hij : i ≠ j) (w : ℕ → R) (a : Finset ι → R) :
    weightedSum w a {i, j} = w 1 * a {i, j} + w 2 * (a {i} * a {j}) := by
  rw [weightedSum_insert_eq_sum_block (notMem_singleton.2 hij), ← insert_empty_eq j,
    sum_powerset_insert (notMem_empty j)]
  simp [weightedSum_singleton]
  ring

/-- A set with three elements has five partitions. -/
theorem weightedSum_triple {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : ℕ → R)
    (a : Finset ι → R) : weightedSum w a {i, j, k} = w 1 * a {i, j, k} +
      w 2 * (a {i, j} * a {k} + a {i, k} * a {j} + a {j, k} * a {i}) +
        w 3 * (a {i} * a {j} * a {k}) := by
  have h1 : ({j, k} : Finset ι) \ {k} = {j} := by grind
  have h2 : ({k} : Finset ι) \ {j} = {k} := by grind
  have h3 : ({k} : Finset ι) \ {j, k} = ∅ := by grind
  rw [weightedSum_insert_eq_sum_block (by simp [hij, hik]),
    sum_powerset_insert (by simpa using hjk), ← insert_empty_eq k,
    sum_powerset_insert (notMem_empty k), sum_powerset_insert (notMem_empty k)]
  simp [weightedSum_singleton, weightedSum_pair hjk, h1, h2, h3]
  ring

/-- If only the sets with one element have nonzero factors, then only the partition into single
elements counts. -/
theorem weightedSum_of_card_ne_one {a : Finset ι → R} (h : ∀ B, 1 < #B → a B = 0) (S : Finset ι) :
    ∀ w : ℕ → R, weightedSum w a S = w #S * ∏ i ∈ S, a {i} := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    intro w
    rw [weightedSum_insert_eq_sum_block hx, sum_eq_single_of_mem ∅ (empty_mem_powerset S),
      sdiff_empty, ih, card_insert_of_notMem hx, prod_insert hx, insert_empty_eq]
    · ring
    · intro T hT hT'
      rw [h, zero_mul]
      rw [card_insert_of_notMem fun hxT => hx (mem_powerset.1 hT hxT)]
      exact Nat.lt_add_of_pos_left (card_pos.2 (nonempty_of_ne_empty hT'))

/-- A weighted sum over the partitions of the image of `S` under an embedding `e` is a weighted sum
over the partitions of `S`. -/
theorem weightedSum_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (a : Finset ι → R) (S : Finset κ) :
    ∀ w : ℕ → R, weightedSum w a (S.map e) = weightedSum w (fun B => a (B.map e)) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro w
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · simp
    rw [← insert_erase hx, map_insert, weightedSum_insert_eq_sum_block (by simp),
      weightedSum_insert_eq_sum_block (notMem_erase x S)]
    symm
    refine sum_nbij (fun T => T.map e) (fun T hT => ?_) ((map_injective e).injOn) (fun T hT => ?_)
      fun T hT => ?_
    · exact mem_powerset.2 (map_subset_map.2 (mem_powerset.1 hT))
    · obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hT)
      exact ⟨U, mem_powerset.2 hU, rfl⟩
    · rw [map_insert, ← map_sdiff, ih _ (sdiff_subset.trans_ssubset (erase_ssubset hx))]

end WeightedSum

section Ring

variable {R : Type*} [CommRing R] {S : Finset ι}

/-- **Insertion of one element that has `|B| - q` places in every block `B`**: together there are
`|S| - k q` places in the `k` blocks. -/
theorem weightedSum_insert_of_forall {x : ι} (hx : x ∉ S) (w : ℕ → R) {a : Finset ι → R} {q : R}
    (h : ∀ B ⊆ S, B.Nonempty → a (insert x B) = (#B - q) * a B) :
    weightedSum w a (insert x S) =
      weightedSum (fun k => a {x} * w (k + 1) + (#S - k * q) * w k) a S := by
  rw [weightedSum_insert hx, weightedSum]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_congr rfl fun B hB => show _ = (#B - q) * ∏ B ∈ π.parts, a B by
      rw [h B (π.subset hB) (π.nonempty_of_mem_parts hB), mul_assoc, mul_prod_erase _ _ hB],
    ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, π.sum_card_parts]
  ring

end Ring

end Finpartition
