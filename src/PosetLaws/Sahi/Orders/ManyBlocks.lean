/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Scale
public import PosetLaws.Tools.Combinatorics.OrderedPartitionSum

/-!
# Partitions into two blocks pay for all others

Let `m` be a set function that behaves like `B ↦ E[∏ j ∈ B, f_j]` for nonnegative increasing
functions of independent bits (`IsBitLike m S`), and let `σ_A = m S - m A * m (S \ A)`
(`twoBlock m S A`). For an exponent `q < 1/2` the functional `sahiPowerSum q m S` is a combination
of the differences `m S - ∏ B ∈ π, m B`, in which only the partitions into two blocks have positive
coefficients. We show that they pay for the others, if `q` is not much smaller than `1/2`.

* `IsBitLike.sub_prod_le_sum`: for blocks `B₁, …, B_j`, `j ≥ 3`, with the unions `P_i` of the blocks
  before `B_i` and `Q_i` of those after it,
  `m S - m B₁ ⋯ m B_j ≤ (4/3) ∑_{1 < i < j} (σ_{P_i} + σ_{B_i} + σ_{Q_i})`.
* `orderedSum_blockWeight_le`: the sum of the weights of all ordered partitions of a set `A` into
  `k` blocks is at most `k q^(-(k - 1))` times the weight of `A` as one block.
* `IsBitLike.sahiPowerSum_nonneg`: for `n ≥ 3` indices and
  `8 (n - 2) / (16 (n - 2) + 3) ≤ q ≤ 1/2` the functional is nonnegative.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition Nat

variable {ι : Type*} [DecidableEq ι]

/-! ### The weights of the ordered partitions -/

/-- The weight of a block, with the value zero for the empty set. -/
def blockWeight' (q : ℝ) (B : Finset ι) : ℝ := if B = ∅ then 0 else blockWeight q #B

theorem blockWeight'_nonneg {q : ℝ} (hq : q ≤ 1) (B : Finset ι) : 0 ≤ blockWeight' q B := by
  rw [blockWeight']
  split_ifs
  exacts [le_rfl, blockWeight_nonneg hq _]

theorem orderedSum_nonneg {a : Finset ι → ℝ} (ha : ∀ B, 0 ≤ a B) (k : ℕ) (S : Finset ι) :
    0 ≤ orderedSum a k S :=
  sum_nonneg fun π _ => mul_nonneg (by dsimp only; split_ifs <;> positivity)
    (prod_nonneg fun B _ => ha B)

/-- **Many blocks weigh little**: for `0 < q ≤ 1/2` the sum of the weights of the ordered partitions
of `A` into `k + 1` blocks is at most `(k + 1) q^(-k)` times the weight of `A` as one block. -/
theorem orderedSum_blockWeight_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (A : Finset ι) (k : ℕ) :
    q ^ k * orderedSum (blockWeight' q) (k + 1) A ≤ (k + 1) * blockWeight' q A := by
  have h0 : blockWeight' q (∅ : Finset ι) = 0 := ite_eq_left rfl
  induction A using Finset.induction_on generalizing k with
  | empty => rw [orderedSum_of_card_lt _ (by simp), h0, mul_zero, mul_zero]
  | insert x A hx ih =>
    have hc := blockWeight'_nonneg (hq.trans (by norm_num)) (insert x A)
    obtain hk | hk := lt_or_ge #(insert x A) (k + 1)
    · rw [orderedSum_of_card_lt _ hk, mul_zero]
      positivity
    obtain rfl | hA := A.eq_empty_or_nonempty
    · obtain rfl : k = 0 := by simpa using hk
      rw [orderedSum_one h0]; simp
    have hw : ∀ B ⊆ A, B.Nonempty → blockWeight' q (insert x B) = (#B - q) * blockWeight' q B := by
      intro B hB hB'
      rw [blockWeight', blockWeight', ite_eq_right (insert_nonempty x B).ne_empty,
        ite_eq_right hB'.ne_empty, card_insert_of_notMem fun h => hx (hB h),
        blockWeight_succ q hB'.card_pos]
    rw [orderedSum_insert hx (by simp [blockWeight']) hw, hw A subset_rfl hA]
    rw [card_insert_of_notMem hx] at hk
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have hk' : (k : ℝ) ≤ #A := by exact_mod_cast Nat.le_of_succ_le_succ hk
    have h2 : 0 ≤ (#A : ℝ) - (k + 1) * q := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left (ih k) h2
    obtain _ | k := k
    · rw [orderedSum_zero, ite_eq_right hA.ne_empty]
      simp only [_root_.pow_zero, one_mul, cast_zero, zero_add, mul_zero] at h3 ⊢
      linarith
    · have h4 := mul_le_mul_of_nonneg_left (ih k) (show 0 ≤ (k + 2) * q by positivity)
      push_cast at h3 h4 ⊢
      rw [_root_.pow_succ] at h3 ⊢
      linarith

/-! ### Two blocks pay for many -/

section Numbers

variable {m : Finset ι → ℝ} {S : Finset ι} {q : ℝ}

/-- The difference `m S - m A * m (S \ A)`; for `m B = E f_B` it is a covariance. -/
def twoBlock (m : Finset ι → ℝ) (S A : Finset ι) : ℝ := m S - m A * m (S \ A)

theorem twoBlock_sdiff {A : Finset ι} (hA : A ⊆ S) : twoBlock m S (S \ A) = twoBlock m S A := by
  rw [twoBlock, twoBlock, Finset.sdiff_sdiff_eq_self hA, mul_comm (m A)]

/-- The set function `m` behaves like `B ↦ E f_B` for nonnegative increasing functions `f_j`,
`j ∈ S`, of independent bits, as far as we need it: products of the numbers of disjoint sets are at
most the number of the union, and for three sets Sahi's inequality holds with a quarter of the
slack. -/
structure IsBitLike (m : Finset ι → ℝ) (S : Finset ι) : Prop where
  nonneg : ∀ B, 0 ≤ m B
  one_le : 1 ≤ m ∅
  mul_le : ∀ ⦃A B⦄, A ⊆ S → B ⊆ S → Disjoint A B → m A * m B ≤ m (A ∪ B)
  quarter : ∀ ⦃A B⦄, A ⊆ S → B ⊆ S \ A → m S - m A * m B * m ((S \ A) \ B) ≤
    4 / 3 * (twoBlock m S A + twoBlock m S B + twoBlock m S ((S \ A) \ B))

/-- The product of the numbers of disjoint sets is at most the number of their union. -/
theorem IsBitLike.prod_le (hm : IsBitLike m S) {α : Type*} [DecidableEq α] {B : α → Finset ι}
    {s : Finset α} (hs : ∀ i ∈ s, B i ⊆ S) (hd : (s : Set α).PairwiseDisjoint B) :
    ∏ i ∈ s, m (B i) ≤ m (s.biUnion B) := by
  induction s using Finset.induction_on with
  | empty => simpa using hm.one_le
  | insert a s ha ih =>
    rw [prod_insert ha, biUnion_insert]
    simp only [forall_mem_insert] at hs
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simpa using ha)] at hd
    refine (mul_le_mul_of_nonneg_left (ih hs.2 hd.1) (hm.nonneg _)).trans ?_
    exact hm.mul_le hs.1 (biUnion_subset.2 hs.2) ((disjoint_biUnion_right _ _ _).2 hd.2)

theorem IsBitLike.twoBlock_nonneg (hm : IsBitLike m S) {A : Finset ι} (hA : A ⊆ S) :
    0 ≤ twoBlock m S A := by
  have h := hm.mul_le hA sdiff_subset disjoint_sdiff
  rw [union_sdiff_of_subset hA] at h
  exact sub_nonneg.2 h

/-- **Two blocks pay for many.** Let `B 0, …, B (j - 1)`, `j ≥ 3`, be disjoint sets with the union
`S`. Then the difference `m S - ∏ i, m (B i)` is at most `4/3` times the sum over the inner sets
`B i` of the three terms `σ`: for the union of the sets before `B i`, for `B i`, and for the union
of the sets after it. -/
theorem IsBitLike.sub_prod_le_sum (hm : IsBitLike m S) {B : ℕ → Finset ι} {j : ℕ} (hj : 3 ≤ j)
    (hd : (range j : Set ℕ).PairwiseDisjoint B) (hS : (range j).biUnion B = S) :
    m S - ∏ i ∈ range j, m (B i) ≤ 4 / 3 * ∑ i ∈ Ico 1 (j - 1),
      (twoBlock m S ((range i).biUnion B) + twoBlock m S (B i) +
        twoBlock m S ((Ico (i + 1) j).biUnion B)) := by
  have hsub : ∀ s ⊆ range j, s.biUnion B ⊆ S := fun s hs =>
    hS ▸ biUnion_subset_biUnion_of_subset_left B hs
  have hdisj : ∀ s ⊆ range j, ∀ t ⊆ range j, Disjoint s t →
      Disjoint (s.biUnion B) (t.biUnion B) := by
    intro s hs t ht hst
    refine (disjoint_biUnion_left _ _ _).2 fun a ha =>
      (disjoint_biUnion_right _ _ _).2 fun b hb => ?_
    exact hd (hs ha) (ht hb) fun h => disjoint_left.1 hst ha (h ▸ hb)
  -- three sets: the union of the first `k` sets, `B k`, and the union of the others
  have three : ∀ k < j, m S - m ((range k).biUnion B) * m (B k) * m ((Ico (k + 1) j).biUnion B) ≤
      4 / 3 * (twoBlock m S ((range k).biUnion B) + twoBlock m S (B k) +
        twoBlock m S ((Ico (k + 1) j).biUnion B)) ∧
      m ((range (k + 1)).biUnion B) * m ((Ico (k + 1) j).biUnion B) ≤ m S ∧
      m ((range k).biUnion B) * m (B k) ≤ m ((range (k + 1)).biUnion B) := by
    intro k hk
    have hP : range k ⊆ range j := range_subset_range.2 hk.le
    have hP' : range (k + 1) ⊆ range j := range_subset_range.2 hk
    have hQ : Ico (k + 1) j ⊆ range j := fun i hi => mem_range.2 (mem_Ico.1 hi).2
    have hB : {k} ⊆ range j := singleton_subset_iff.2 (mem_range.2 hk)
    have hPB : Disjoint ((range k).biUnion B) (B k) := by
      simpa using hdisj _ hP _ hB (by simp)
    have hPQ : Disjoint ((range (k + 1)).biUnion B) ((Ico (k + 1) j).biUnion B) :=
      hdisj _ hP' _ hQ (disjoint_left.2 fun i hi hi' =>
        absurd (mem_range.1 hi) (not_lt.2 (mem_Ico.1 hi').1))
    have hBS : B k ⊆ S := by simpa using hsub _ hB
    have hsucc : (range (k + 1)).biUnion B = (range k).biUnion B ∪ B k := by
      rw [range_add_one, biUnion_insert, union_comm]
    have hall : (range (k + 1)).biUnion B ∪ (Ico (k + 1) j).biUnion B = S := by
      rw [← hS, ← union_biUnion, range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (by omega) hk]
    have hR : (S \ (range k).biUnion B) \ B k = (Ico (k + 1) j).biUnion B := by
      rw [sdiff_sdiff_left, ← hsucc, ← hall, union_sdiff_cancel_left hPQ]
    refine ⟨hR ▸ hm.quarter (hsub _ hP) (subset_sdiff.2 ⟨hBS, hPB.symm⟩), ?_, ?_⟩
    · simpa only [hall] using hm.mul_le (hsub _ hP') (hsub _ hQ) hPQ
    · rw [hsucc]; exact hm.mul_le (hsub _ hP) hBS hPB
  -- the first `k` sets are already united
  have key : ∀ l k, k + l + 2 = j → m S - m ((range k).biUnion B) * ∏ i ∈ Ico k j, m (B i) ≤
      4 / 3 * ∑ i ∈ Ico k (j - 1), (twoBlock m S ((range i).biUnion B) + twoBlock m S (B i) +
        twoBlock m S ((Ico (i + 1) j).biUnion B)) := by
    intro l
    induction l with
    | zero =>
      rintro k rfl
      have h := (three k (by omega)).1
      rw [show k + 0 + 2 - 1 = k + 1 by omega, Nat.Ico_succ_singleton, sum_singleton,
        prod_eq_prod_Ico_succ_bot (by omega)]
      simp only [show k + 0 + 2 = k + 1 + 1 by omega, Nat.Ico_succ_singleton, singleton_biUnion,
        prod_singleton] at h ⊢
      rwa [← mul_assoc]
    | succ l ih =>
      intro k hk
      obtain ⟨h1, h2, h3⟩ := three k (by omega)
      have h4 := ih (k + 1) (by omega)
      have h5 : ∏ i ∈ Ico (k + 1) j, m (B i) ≤ m ((Ico (k + 1) j).biUnion B) :=
        hm.prod_le (fun i hi => by simpa using hsub {i} (by simpa using (mem_Ico.1 hi).2))
          (hd.subset fun i hi => by simpa using (mem_Ico.1 (mem_coe.1 hi)).2)
      rw [prod_eq_prod_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega), mul_add]
      have h6 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h5)
      linarith
  have h1 := key (j - 3) 1 (by omega)
  rw [range_one, singleton_biUnion] at h1
  rwa [range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega)]

/-- The weights of the ordered partitions into `k` blocks. -/
private abbrev H (q : ℝ) (k : ℕ) (A : Finset ι) : ℝ := orderedSum (blockWeight' q) k A

/-- The same weights, with a factor `m B` for every block. -/
private abbrev Hm (q : ℝ) (m : Finset ι → ℝ) (k : ℕ) (A : Finset ι) : ℝ :=
  orderedSum (fun B => blockWeight' q B * m B) k A

/-- The weighted differences for the partitions with the first block `A` and `l` more blocks. -/
private def X (q : ℝ) (m : Finset ι → ℝ) (S : Finset ι) (l : ℕ) (A : Finset ι) : ℝ :=
  m S * H q l (S \ A) - m A * Hm q m l (S \ A)

/-- The weighted differences for three blocks, where the first one is a union of `k` blocks and the
last one of `l` blocks. -/
private def Y (q : ℝ) (m : Finset ι → ℝ) (S : Finset ι) (k l : ℕ) : ℝ :=
  ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, H q k A * blockWeight' q B * H q l ((S \ A) \ B) *
    (m S - m A * m B * m ((S \ A) \ B))

private theorem weight_empty (q : ℝ) : blockWeight' q (∅ : Finset ι) = 0 := ite_eq_left rfl

private theorem weight_mul_empty (q : ℝ) (m : Finset ι → ℝ) :
    (fun B : Finset ι => blockWeight' q B * m B) ∅ = 0 := by
  simp only [weight_empty, zero_mul]

private theorem weightMul_le (hq : q ≤ 1) (hm : IsBitLike m S) {R : Finset ι} (hR : R ⊆ S) (k : ℕ) :
    Hm q m k R ≤ m R * H q k R := by
  rw [Hm, H, orderedSum, orderedSum, weightedSum, weightedSum, mul_sum]
  refine sum_le_sum fun π _ => ?_
  have h1 : ∏ B ∈ π.parts, blockWeight' q B * m B ≤ m R * ∏ B ∈ π.parts, blockWeight' q B := by
    rw [prod_mul_distrib, mul_comm]
    have h := hm.prod_le (B := id) (fun B hB => (π.subset hB).trans hR) π.disjoint
    rw [π.biUnion_parts] at h
    exact mul_le_mul_of_nonneg_right h
      (prod_nonneg fun B _ => blockWeight'_nonneg hq B)
  have h2 : (0 : ℝ) ≤ if #π.parts = k then (k ! : ℝ) else 0 := by split_ifs <;> positivity
  exact (mul_le_mul_of_nonneg_left h1 h2).trans_eq (mul_left_comm _ _ _)

/-- The first step: either `A`, `B` and the rest `R` as three blocks, or `A ∪ B` as the first block
and `R` divided. -/
private theorem firstBlock_succ_le (hq : q ≤ 1) (hm : IsBitLike m S) {A : Finset ι} (hA : A ⊆ S)
    (l : ℕ) : X q m S (l + 1) A ≤ ∑ B ∈ (S \ A).powerset, (blockWeight' q B * H q l ((S \ A) \ B) *
      (m S - m A * m B * m ((S \ A) \ B)) + blockWeight' q B * X q m S l (A ∪ B)) := by
  rw [X, H, Hm, orderedSum_succ (weight_empty q), orderedSum_succ (weight_mul_empty q m), mul_sum,
    mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨hBS, hd⟩ := subset_sdiff.1 (mem_powerset.1 hB)
  have hR : (S \ A) \ B = S \ (A ∪ B) := by rw [sdiff_sdiff_left]
  have hAB : A ∪ B ⊆ S := union_subset hA hBS
  rw [X, hR]
  set R := S \ (A ∪ B)
  have h1 := weightMul_le hq hm (sdiff_subset : R ⊆ S) l
  have h2 : 0 ≤ H q l R := orderedSum_nonneg (blockWeight'_nonneg hq) l R
  have h3 : m A * m B ≤ m (A ∪ B) := hm.mul_le hA hBS hd.symm
  have h4 : m (A ∪ B) * m R ≤ m S := by
    simpa [R, union_sdiff_of_subset hAB] using hm.mul_le hAB sdiff_subset disjoint_sdiff
  have h5 : (m (A ∪ B) - m A * m B) * Hm q m l R ≤ (m (A ∪ B) - m A * m B) * (m R * H q l R) :=
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h3)
  have h6 : m (A ∪ B) * m R * H q l R ≤ m S * H q l R := mul_le_mul_of_nonneg_right h4 h2
  have h7 : m S * H q l R - m A * m B * Hm q m l R ≤
      H q l R * (m S - m A * m B * m R) + (m S * H q l R - m (A ∪ B) * Hm q m l R) := by
    linarith
  calc _ = blockWeight' q B * (m S * H q l R - m A * m B * Hm q m l R) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h7 (blockWeight'_nonneg hq B)).trans_eq (by ring)

private theorem sum_firstBlock_succ_le (hq : q ≤ 1) (hm : IsBitLike m S) (k l : ℕ) :
    ∑ A ∈ S.powerset, H q k A * X q m S (l + 1) A ≤
      Y q m S k l + ∑ A ∈ S.powerset, H q (k + 1) A * X q m S l A := by
  have h : ∑ A ∈ S.powerset, H q (k + 1) A * X q m S l A =
      ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset,
        H q k A * (blockWeight' q B * X q m S l (A ∪ B)) := by
    rw [← sum_powerset_powerset S fun U V _ => H q k U * (blockWeight' q V * X q m S l (U ∪ V))]
    refine sum_congr rfl fun T _ => ?_
    rw [H, orderedSum_add (weight_empty q), sum_mul]
    refine sum_congr rfl fun U hU => ?_
    rw [orderedSum_one (weight_empty q), union_sdiff_of_subset (mem_powerset.1 hU), mul_assoc]
  rw [h, Y, ← sum_add_distrib]
  refine sum_le_sum fun A hA => ?_
  refine (mul_le_mul_of_nonneg_left (firstBlock_succ_le hq hm (mem_powerset.1 hA) l)
    (orderedSum_nonneg (blockWeight'_nonneg hq) k A)).trans_eq ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun B _ => by ring

/-- The term `m S - m A * m (S \ A)` of all partitions into two blocks, with their weights. -/
private def income (q : ℝ) (m : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ A ∈ S.powerset, blockWeight' q A * blockWeight' q (S \ A) * twoBlock m S A

private theorem income_nonneg (hq : q ≤ 1) (hm : IsBitLike m S) : 0 ≤ income q m S :=
  sum_nonneg fun _ hA => mul_nonneg (mul_nonneg (blockWeight'_nonneg hq _)
    (blockWeight'_nonneg hq _)) (hm.twoBlock_nonneg (mem_powerset.1 hA))

/-- Two groups of blocks, `a + 1` blocks in `A` and `b + 1` blocks in the complement. -/
private theorem sum_weight_mul_weight_le (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hm : IsBitLike m S)
    (a b : ℕ) :
    q ^ (a + b) * ∑ A ∈ S.powerset, H q (a + 1) A * H q (b + 1) (S \ A) * twoBlock m S A ≤
      (a + 1) * (b + 1) * income q m S := by
  rw [income, mul_sum, mul_sum]
  refine sum_le_sum fun A hA => ?_
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  have h := mul_le_mul (orderedSum_blockWeight_le hq0 hq A a)
    (orderedSum_blockWeight_le hq0 hq (S \ A) b)
    (mul_nonneg (pow_nonneg hq0.le _) (orderedSum_nonneg (blockWeight'_nonneg hq1) _ _))
    (mul_nonneg (by positivity) (blockWeight'_nonneg hq1 _))
  calc _ = q ^ a * H q (a + 1) A * (q ^ b * H q (b + 1) (S \ A)) * twoBlock m S A := by
        rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (hm.twoBlock_nonneg (mem_powerset.1 hA))).trans_eq
        (by ring)

/-- The cost of three blocks, the first one a union of `a + 1` blocks, the last one of `b + 1`. -/
private theorem threeBlocks_le (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hm : IsBitLike m S) (a b : ℕ) :
    q ^ (a + b + 1) * Y q m S (a + 1) (b + 1) ≤
      4 / 3 * ((a + b + 3) * (a + b + 2)) * income q m S := by
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  have hc := blockWeight'_nonneg (ι := ι) hq1
  -- the three sums
  have h1 : ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, H q (a + 1) A * blockWeight' q B *
      H q (b + 1) ((S \ A) \ B) * twoBlock m S A =
      ∑ A ∈ S.powerset, H q (a + 1) A * H q (b + 1 + 1) (S \ A) * twoBlock m S A := by
    refine sum_congr rfl fun A _ => ?_
    rw [H, H, orderedSum_succ (weight_empty q) (b + 1), mul_sum, sum_mul]
    exact sum_congr rfl fun B _ => by ring
  have h2 : ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, H q (a + 1) A * blockWeight' q B *
      H q (b + 1) ((S \ A) \ B) * twoBlock m S B =
      ∑ B ∈ S.powerset, H q (0 + 1) B * H q (a + b + 1 + 1) (S \ B) * twoBlock m S B := by
    rw [sum_powerset_sdiff_comm S fun A B => H q (a + 1) A * blockWeight' q B *
      H q (b + 1) ((S \ A) \ B) * twoBlock m S B]
    refine sum_congr rfl fun B _ => ?_
    rw [H, H, orderedSum_one (weight_empty q), show a + b + 1 + 1 = a + 1 + (b + 1) by omega,
      orderedSum_add (weight_empty q), mul_sum, sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [sdiff_right_comm]
    ring
  have h3 : ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, H q (a + 1) A * blockWeight' q B *
      H q (b + 1) ((S \ A) \ B) * twoBlock m S ((S \ A) \ B) =
      ∑ T ∈ S.powerset, H q (a + 1 + 1) T * H q (b + 1) (S \ T) * twoBlock m S T := by
    rw [← sum_powerset_powerset S fun A B R => H q (a + 1) A * blockWeight' q B *
      H q (b + 1) R * twoBlock m S R]
    refine sum_congr rfl fun T hT => ?_
    rw [twoBlock_sdiff (mem_powerset.1 hT),
      show H q (a + 1 + 1) T = _ from orderedSum_add (weight_empty q) (a + 1) 1 T, sum_mul, sum_mul]
    exact sum_congr rfl fun A _ => by rw [orderedSum_one (weight_empty q)]
  have hY : Y q m S (a + 1) (b + 1) ≤ 4 / 3 *
      (∑ A ∈ S.powerset, H q (a + 1) A * H q (b + 1 + 1) (S \ A) * twoBlock m S A +
        ∑ B ∈ S.powerset, H q (0 + 1) B * H q (a + b + 1 + 1) (S \ B) * twoBlock m S B +
        ∑ T ∈ S.powerset, H q (a + 1 + 1) T * H q (b + 1) (S \ T) * twoBlock m S T) := by
    rw [← h1, ← h2, ← h3, Y]
    simp only [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    refine (mul_le_mul_of_nonneg_left (hm.quarter (mem_powerset.1 hA) (mem_powerset.1 hB))
      (mul_nonneg (mul_nonneg (orderedSum_nonneg hc _ _) (hc B))
        (orderedSum_nonneg hc _ _))).trans_eq (by ring)
  have e1 := sum_weight_mul_weight_le hq0 hq hm a (b + 1)
  have e2 := sum_weight_mul_weight_le hq0 hq hm 0 (a + b + 1)
  have e3 := sum_weight_mul_weight_le hq0 hq hm (a + 1) b
  rw [show a + (b + 1) = a + b + 1 by omega] at e1
  rw [show 0 + (a + b + 1) = a + b + 1 by omega] at e2
  rw [show a + 1 + b = a + b + 1 by omega] at e3
  have hI := income_nonneg hq1 hm
  refine (mul_le_mul_of_nonneg_left hY (pow_nonneg hq0.le _)).trans ?_
  push_cast at e1 e2 e3
  have hab : 0 ≤ ((a : ℝ) ^ 2 + a + (b ^ 2 + b)) * income q m S := by positivity
  linarith

/-- The cost of all ordered partitions with the first block a union of `a + 1` blocks. -/
private theorem sum_firstBlock_le (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hm : IsBitLike m S) (l : ℕ) :
    ∀ a : ℕ, q ^ (a + l + 1) * ∑ A ∈ S.powerset, H q (a + 1) A * X q m S (l + 1 + 1) A ≤
      4 / 3 * ((l + 1) * ((a + l + 3) * (a + l + 2))) * income q m S := by
  have hq1 : q ≤ 1 := hq.trans (by norm_num)
  induction l with
  | zero =>
    intro a
    have h : ∑ A ∈ S.powerset, H q (a + 1) A * X q m S (0 + 1 + 1) A = Y q m S (a + 1) (0 + 1) := by
      refine sum_congr rfl fun A _ => ?_
      rw [X, H, H, Hm, orderedSum_succ (weight_empty q) (0 + 1),
        orderedSum_succ (weight_mul_empty q m) (0 + 1), mul_sum, mul_sum, ← sum_sub_distrib,
        mul_sum]
      refine sum_congr rfl fun B _ => ?_
      rw [H, orderedSum_one (weight_empty q), orderedSum_one (weight_mul_empty q m)]
      ring
    rw [h]
    refine (threeBlocks_le hq0 hq hm a 0).trans_eq ?_
    push_cast; ring
  | succ l ih =>
    intro a
    have h1 := mul_le_mul_of_nonneg_left (sum_firstBlock_succ_le hq1 hm (a + 1) (l + 1 + 1))
      (pow_nonneg hq0.le (a + (l + 1) + 1))
    have h2 := threeBlocks_le hq0 hq hm a (l + 1)
    have h3 := ih (a + 1)
    rw [show a + 1 + l + 1 = a + (l + 1) + 1 by omega] at h3
    push_cast at h2 h3 ⊢
    linarith

/-- The weights of three and more blocks, for exponents between `1/3` and `1/2`. -/
private theorem countWeight_add_three (h3 : 1 / 3 ≤ q) (hq : q ≤ 1 / 2) (x : ℕ) :
    0 ≤ countWeight q (x + 3) ∧
      countWeight q (x + 3) ≤ (1 - q) * (1 - 2 * q) * (q ^ x * x !) := by
  have h0 : 0 ≤ (1 - q) * (1 - 2 * q) := mul_nonneg (by linarith) (by linarith)
  induction x with
  | zero =>
    have : countWeight q (0 + 3) = (1 - q) * (1 - 2 * q) := by
      rw [zero_add, countWeight_succ, countWeight_two]; push_cast; ring
    rw [this]
    simpa using h0
  | succ x ih =>
    have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have h1 : 0 ≤ (x + 3) * q - 1 := by nlinarith
    have h2 : (x + 3) * q - 1 ≤ q * (x + 1) := by linarith
    have h4 : countWeight q (x + 1 + 3) = ((x + 3) * q - 1) * countWeight q (x + 3) := by
      rw [show x + 1 + 3 = x + 3 + 1 by omega, countWeight_succ]; push_cast; ring
    rw [h4]
    refine ⟨mul_nonneg h1 ih.1, ?_⟩
    refine (mul_le_mul h2 ih.2 ih.1 (by positivity)).trans_eq ?_
    rw [factorial_succ]; push_cast; ring

/-- **Below one half, as a statement about numbers**: the functional is nonnegative for
`8 (n - 2) / (16 (n - 2) + 3) ≤ q ≤ 1/2`, where `n ≥ 3` is the number of indices. -/
theorem IsBitLike.sahiPowerSum_nonneg (hm : IsBitLike m S) {l : ℕ} (hS : #S = l + 3)
    (hql : 8 * (l + 1) ≤ q * (16 * (l + 1) + 3)) (hq : q ≤ 1 / 2) : 0 ≤ sahiPowerSum q m S := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h3 : 1 / 3 ≤ q := by
    by_contra h
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 h) (show (0 : ℝ) < 16 * (l + 1) + 3 by positivity)]
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hS0 : S.Nonempty := card_pos.1 (by omega)
  have hI := income_nonneg hq1 hm
  let V : ℕ → ℝ := fun k => m S * H q k S - Hm q m k S
  have hVsucc : ∀ k, V (k + 1) = ∑ A ∈ S.powerset, H q (0 + 1) A * X q m S k A := by
    intro k
    simp only [V, H, Hm, X]
    rw [orderedSum_succ (weight_empty q), orderedSum_succ (weight_mul_empty q m), mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    rw [orderedSum_one (weight_empty q)]
    ring
  have hV0 : V 0 = 0 := by simp [V, H, Hm, orderedSum_zero, hS0.ne_empty]
  have hV1 : V 1 = 0 := by
    simp only [V, H, Hm]
    rw [orderedSum_one (weight_empty q), orderedSum_one (weight_mul_empty q m)]
    ring
  have hV2 : V 2 = income q m S := by
    rw [show 2 = 1 + 1 from rfl, hVsucc, income]
    refine sum_congr rfl fun A _ => ?_
    rw [X, H, H, Hm, orderedSum_one (weight_empty q), orderedSum_one (weight_empty q),
      orderedSum_one (weight_mul_empty q m), twoBlock]
    ring
  have hVnn : ∀ k, 0 ≤ V k := fun k => sub_nonneg.2 (weightMul_le hq1 hm subset_rfl k)
  -- the functional is a combination of the sums `V k`
  have hE : sahiPowerSum q m S = -∑ k ∈ range (#S + 1), countWeight q k / k ! * V k := by
    have h1 : sahiPowerSum q (fun _ => 1) S = 0 := sahiPowerSum_one q (by omega)
    have h2 : ∀ m' : Finset ι → ℝ, sahiPowerSum q m' S =
        ∑ k ∈ range (#S + 1), countWeight q k / k ! * Hm q m' k S := fun m' => by
      rw [← weightedSum_eq_sum_orderedSum, sahiPowerSum]
      exact weightedSum_congr fun B _ hB => by rw [blockWeight', ite_eq_right hB.ne_empty]
    have h4 : ∀ k, Hm q (fun _ => 1) k S = H q k S := fun k => by simp only [Hm, H, mul_one]
    rw [h2] at h1 ⊢
    simp only [h4] at h1
    have h5 : ∑ k ∈ range (#S + 1), countWeight q k / k ! * V k =
        m S * ∑ k ∈ range (#S + 1), countWeight q k / k ! * H q k S -
          ∑ k ∈ range (#S + 1), countWeight q k / k ! * Hm q m k S := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h5, h1]
    ring
  -- each number of blocks from three on costs at most the same
  have hcost : ∀ x, q * (countWeight q (x + 3) / (x + 3)! * V (x + 3)) ≤
      4 / 3 * ((1 - q) * (1 - 2 * q)) * income q m S := by
    intro x
    have hV := sum_firstBlock_le hq0 hq hm x 0
    rw [← hVsucc] at hV
    have hw := countWeight_add_three h3 hq x
    have hx3 : ((x + 3)! : ℝ) = x ! * ((x + 1) * ((x + 3) * (x + 2))) := by
      rw [factorial_succ, factorial_succ, factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < (x + 3)! := by positivity
    have h0 : 0 ≤ (1 - q) * (1 - 2 * q) := mul_nonneg (by linarith) (by linarith)
    calc q * (countWeight q (x + 3) / (x + 3)! * V (x + 3))
        = countWeight q (x + 3) * (q * V (x + 3) / (x + 3)!) := by ring
      _ ≤ (1 - q) * (1 - 2 * q) * (q ^ x * x !) * (q * V (x + 3) / (x + 3)!) :=
          mul_le_mul_of_nonneg_right hw.2 (div_nonneg (mul_nonneg hq0.le (hVnn _)) hpos.le)
      _ = (1 - q) * (1 - 2 * q) * x ! / (x + 3)! * (q ^ (0 + x + 1) * V (x + 1 + 1 + 1)) := by
          rw [zero_add, _root_.pow_succ]; ring
      _ ≤ (1 - q) * (1 - 2 * q) * x ! / (x + 3)! *
            (4 / 3 * ((x + 1) * ((x + 3) * (x + 2))) * income q m S) := by
          refine mul_le_mul_of_nonneg_left (hV.trans_eq ?_) (by positivity)
          push_cast; ring
      _ = 4 / 3 * ((1 - q) * (1 - 2 * q)) * income q m S := by
          rw [hx3]
          field_simp
  have hsum : q * ∑ x ∈ range (l + 1), countWeight q (3 + x) / (3 + x)! * V (3 + x) ≤
      (l + 1) * (4 / 3 * ((1 - q) * (1 - 2 * q)) * income q m S) := by
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun x _ => by rw [add_comm 3 x]; exact hcost x).trans_eq ?_
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  have hqE : 0 ≤ q * sahiPowerSum q m S := by
    rw [hE, hS, show l + 3 + 1 = 3 + (l + 1) by omega, sum_range_add, sum_range_succ,
      sum_range_succ, sum_range_one, hV0, hV1, hV2, countWeight_two]
    have : 0 ≤ (1 - q) * income q m S * (3 * q - 8 * (l + 1) * (1 - 2 * q)) :=
      mul_nonneg (mul_nonneg (by linarith) hI) (by linarith)
    rw [show ((2 ! : ℕ) : ℝ) = 2 by norm_num [factorial]]
    linarith
  exact nonneg_of_mul_nonneg_right hqE hq0

end Numbers

end PosetLaws.Sahi
