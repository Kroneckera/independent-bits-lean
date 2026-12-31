/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.ManyBlocks
public import PosetLaws.Sahi.Quarter

/-!
# Independent bits: exponents below one half, for every number of functions

Let `f₁, …, fₙ ≥ 0` be increasing functions of independent bits, `n ≥ 3`, and let
`q_n = 8 (n - 2) / (16 (n - 2) + 3)`; this number is less than `1/2`. Then
`Eₙ^(q)(f₁, …, fₙ) ≥ 0` for all `q_n ≤ q ≤ 1` (`sahiPower_bernWeight_nonneg_of_le`).

The input is Harris' inequality and Sahi's inequality for three functions with a quarter of the
Harris slack (`sahi_quarter`): together they say that the numbers `m B = E[∏ j ∈ B, f_j]` satisfy
`IsBitLike` (`isBitLike_bernExp`). The rest is arithmetic (`PosetLaws/Sahi/Orders/ManyBlocks.lean`).
In particular the partitions into two blocks pay for all others (`sub_prod_bernExp_le_sum`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ] {p : κ → ℝ}
  {f : ι → (κ → Bool) → ℝ}

/-- **What the theorem uses about independent bits**: Harris' inequality, and Sahi's inequality for
three functions with a quarter of the slack. -/
theorem isBitLike_bernExp (hp : IsBias p) (hf0 : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Monotone (f i))
    (S : Finset ι) : IsBitLike (fun B => bernExp p (∏ j ∈ B, f j)) S := by
  have h0 : ∀ (B : Finset ι) x, 0 ≤ (∏ j ∈ B, f j) x := fun B x => by
    rw [Finset.prod_apply]; exact prod_nonneg fun i _ => hf0 i x
  have hmono : ∀ B : Finset ι, Monotone (∏ j ∈ B, f j) := fun B x y hxy => by
    rw [Finset.prod_apply, Finset.prod_apply]
    exact prod_le_prod₀ (fun i _ => hf0 i x) fun i _ => hf i hxy
  refine ⟨fun B => bernExp_nonneg hp (h0 B), ?_, fun A B _ _ hd => ?_, fun A B hA hB => ?_⟩
  · rw [prod_empty]
    exact (bernExp_const p 1).ge
  · rw [prod_union hd]
    exact bernExp_mul_bernExp_le_bernExp_mul hp (hmono A) (hmono B)
  · set R := (S \ A) \ B with hR
    obtain ⟨hBS, hBA⟩ := subset_sdiff.1 hB
    have hAR : Disjoint A R := disjoint_sdiff.mono_right sdiff_subset
    have hBR : Disjoint B R := disjoint_sdiff
    have e1 : S \ A = B ∪ R := (union_sdiff_of_subset hB).symm
    have e2 : S \ B = A ∪ R := by
      ext x; simp only [hR, mem_sdiff, mem_union]
      have h1 := @hA x
      have h2 : x ∈ B → x ∉ A := fun h => disjoint_left.1 hBA h
      tauto
    have e3 : S \ R = A ∪ B := by
      ext x; simp only [hR, mem_sdiff, mem_union]
      have h1 := @hA x
      have h2 := @hBS x
      tauto
    have e4 : S = A ∪ B ∪ R := by
      rw [union_assoc, ← e1, union_sdiff_of_subset hA]
    have h := sahi_quarter hp (hmono A) (hmono B) (hmono R) (h0 A) (h0 B) (h0 R)
    simp only [twoBlock]
    rw [e1, e2, e3, prod_union hBR, prod_union hAR, prod_union hBA.symm]
    have e5 : ∏ j ∈ S, f j = (∏ j ∈ A, f j) * (∏ j ∈ B, f j) * ∏ j ∈ R, f j := by
      conv_lhs => rw [e4]
      rw [prod_union (disjoint_union_left.2 ⟨hAR, hBR⟩), prod_union hBA.symm]
    rw [e5]
    linarith

/-- **Two blocks pay for many**, for independent bits. Let `B 0, …, B (j - 1)`, `j ≥ 3`, be the
blocks of a partition of `S`, and write `m A = E[∏ i ∈ A, f_i]` and `σ_A = m S - m A * m (S \ A)`.
Then `m S - ∏ i, m (B i)` is at most `4/3` times the sum over the inner blocks `B i` of the three
terms `σ`: for the union of the blocks before `B i`, for `B i`, and for the union of the blocks
after it. -/
theorem sub_prod_bernExp_le_sum (hp : IsBias p) (hf0 : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Monotone (f i))
    {S : Finset ι} {B : ℕ → Finset ι} {j : ℕ} (hj : 3 ≤ j)
    (hd : (range j : Set ℕ).PairwiseDisjoint B) (hS : (range j).biUnion B = S) :
    bernExp p (∏ i ∈ S, f i) - ∏ i ∈ range j, bernExp p (∏ i ∈ B i, f i) ≤
      4 / 3 * ∑ i ∈ Ico 1 (j - 1),
        (twoBlock (fun B => bernExp p (∏ j ∈ B, f j)) S ((range i).biUnion B) +
          twoBlock (fun B => bernExp p (∏ j ∈ B, f j)) S (B i) +
          twoBlock (fun B => bernExp p (∏ j ∈ B, f j)) S ((Ico (i + 1) j).biUnion B)) :=
  (isBitLike_bernExp hp hf0 hf S).sub_prod_le_sum hj hd hS

/-- **Below one half.** Let `n ≥ 3` be the number of the functions `f_i`, and
`8 (n - 2) / (16 (n - 2) + 3) ≤ q ≤ 1`. Then `Eₙ^(q)(f₁, …, fₙ) ≥ 0` for nonnegative increasing
functions of independent bits. -/
theorem sahiPower_bernWeight_nonneg_of_le [Fintype ι] (hn : 3 ≤ Fintype.card ι) {q : ℝ}
    (hq : 8 * ((Fintype.card ι : ℝ) - 2) / (16 * ((Fintype.card ι : ℝ) - 2) + 3) ≤ q) (hq1 : q ≤ 1)
    (hp : IsBias p) (hf0 : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower q (bernWeight p) f := by
  obtain h | h := le_total (1 / 2) q
  · have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    exact sahiPower_bernWeight_nonneg h hq1 hp hf0 hf
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hn
    refine (isBitLike_bernExp hp hf0 hf univ).sahiPowerSum_nonneg (l := l)
      (by rw [card_univ, hl, add_comm]) ?_ h
    have h3 : (Fintype.card ι : ℝ) - 2 = l + 1 := by rw [hl]; push_cast; ring
    rw [h3] at hq
    exact (div_le_iff₀ (by positivity)).1 hq

end PosetLaws.Sahi
