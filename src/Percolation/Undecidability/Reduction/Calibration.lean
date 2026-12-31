/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import PosetLaws.Tools.Analysis.PowEstimates
public import Percolation.Law.ImageLaws
public import Percolation.Law.Separation

/-!
# Calibrated bits

Outline: `GUIDE.md` §10.7. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
Theorems 6.3, part 2, and 6.4, part 2: linear readings of products.

Let `μ` be a law of the closure of the finite image laws on the partitions of a finite set.
*Calibrated bits* (`IsCalibrated`) are increasing events `X b` with prescribed values `a b`, each
with an increasing companion `X' b`, such that up to `δ`

* the probability of `X b` is `a b`, and that of `X' b` is `1 - a b`;
* the gate `E[(1_{X b} + 1_{X' b} - 1) 1_Y]` vanishes for every other bit `Y`.

These are linear conditions on `μ`. By association they bound covariances: `Cov(X b, Y)` and
`Cov(X' b, Y)` are nonnegative and add up to at most `3 δ` (`IsCalibrated.inter_sub_mul_le`). So the
bits are independent up to `O(δ)` (`IsCalibrated.abs_pattern_sub_le`), also jointly with an
increasing event `H` whose gates vanish up to `δ` (`IsCalibrated.abs_pattern_inter_sub_le`,
`IsCalibrated.abs_forall_inter_sub_le`): no independence of `H` and the bits is assumed.

**Squaring chains.** If the value at the position `r + 1` is the square of the value at `r` up to
`η`, the value at `r` is `z ^ 2 ^ r` up to `(2 ^ r - 1) η`, with `z` the value at the start
(`abs_sub_pow_two_pow_le_of_fin`).
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Calibrated bits -/

section Calibration

variable {T κ : Type*} [Finite T]

/-- **Calibrated bits**: increasing events `X b` with increasing companions `X' b` and values
`a b ∈ [0, 1]`, such that up to `δ` the event `X b` has probability `a b`, its companion has
probability `1 - a b`, and `E[(1_{X b} + 1_{X' b} - 1) 1_{X b'}] = 0` for `b' ≠ b`. -/
structure IsCalibrated (μ : Setoid T → ℝ) (X X' : κ → Set (Setoid T)) (a : κ → ℝ) (δ : ℝ) :
    Prop where
  /-- The bits are increasing. -/
  upper (b : κ) : IsUpperSet (X b)
  /-- The companions are increasing. -/
  upper_compl (b : κ) : IsUpperSet (X' b)
  /-- The values lie in `[0, 1]`. -/
  mem_Icc (b : κ) : a b ∈ Set.Icc (0 : ℝ) 1
  /-- The probability of a bit is its value. -/
  mean (b : κ) : |lawProb μ (X b) - a b| ≤ δ
  /-- The value and the probability of the companion add up to one. -/
  compl (b : κ) : |a b + lawProb μ (X' b) - 1| ≤ δ
  /-- The gate of two different bits vanishes. -/
  gate (b b' : κ) : b ≠ b' →
    |lawProb μ (X b ∩ X b') + lawProb μ (X' b ∩ X b') - lawProb μ (X b')| ≤ δ

variable {μ : Setoid T → ℝ} {X X' : κ → Set (Setoid T)} {a : κ → ℝ} {δ : ℝ}

/-- **A gate bounds a covariance**: `Cov(X b, H) ≤ 3 δ` for an increasing event `H` whose gate with
the bit `b` vanishes up to `δ`. -/
theorem IsCalibrated.inter_sub_mul_le (h : IsCalibrated μ X X' a δ)
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) {H : Set (Setoid T)} (hH : IsUpperSet H) (b : κ)
    (hg : |lawProb μ (X b ∩ H) + lawProb μ (X' b ∩ H) - lawProb μ H| ≤ δ) :
    lawProb μ (X b ∩ H) - lawProb μ (X b) * lawProb μ H ≤ 3 * δ := by
  have hm := abs_le.1 (h.mean b)
  have hc := abs_le.1 (h.compl b)
  have h₁ : |lawProb μ (X b) + lawProb μ (X' b) - 1| ≤ 2 * δ :=
    abs_le.2 ⟨by linarith [hm.1, hc.1], by linarith [hm.2, hc.2]⟩
  exact (lawProb_inter_sub_mul_le_of_compl hμ (h.upper_compl b) hH h₁ hg).trans_eq (by ring)

/-- The constant of the readings of patterns of `n` calibrated bits. -/
def calibrationConst (n : ℕ) : ℝ :=
  3 * 2 ^ n * (n + 1) ^ 2 + 2 * n

/-- The constant of the readings of patterns is nonnegative. -/
theorem calibrationConst_nonneg (n : ℕ) : 0 ≤ calibrationConst n := by
  unfold calibrationConst; positivity

/-- **Patterns of calibrated bits, jointly with an increasing event.** The bits of `J` occur, those
of `K` do not, and `H` occurs with the probability `∏_J a ∏_K (1 - a) P(H)` up to
`calibrationConst n * δ`, `n` the number of bits, if `H` has covariance at most `3 δ` with every
bit. -/
theorem IsCalibrated.abs_pattern_inter_sub_le [Fintype κ] (h : IsCalibrated μ X X' a δ)
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (hδ : 0 ≤ δ) {J K : Finset κ}
    (hJK : Disjoint J K) {H : Set (Setoid T)} (hH : IsUpperSet H)
    (hcov : ∀ b, lawProb μ (X b ∩ H) - lawProb μ (X b) * lawProb μ H ≤ 3 * δ) :
    |lawProb μ ({π | (∀ b ∈ J, π ∈ X b) ∧ ∀ b ∈ K, π ∉ X b} ∩ H) -
      (∏ b ∈ J, a b) * (∏ b ∈ K, (1 - a b)) * lawProb μ H| ≤
        calibrationConst (Fintype.card κ) * δ := by
  classical
  set n := Fintype.card κ
  -- the events `H` and `X b`, indexed by `Option κ`
  have hdisj : Disjoint (insertNone J) (K.map Function.Embedding.some) := by
    rw [disjoint_left]
    rintro (_ | b) hb hb'
    · simp at hb'
    · exact disjoint_left.1 hJK (some_mem_insertNone.1 hb) (by simpa using hb')
  have hpat := abs_lawProb_pattern_sub_le hμ (fun o : Option κ => o.elim H X)
    (by rintro (_ | b); exacts [hH, h.upper b]) hdisj (η := 3 * δ) (by linarith) (by
      rintro (_ | b) - (_ | b') - hne
      · exact absurd rfl hne
      · change lawProb μ (H ∩ X b') - lawProb μ H * lawProb μ (X b') ≤ 3 * δ
        rw [Set.inter_comm, mul_comm]
        exact hcov b'
      · exact hcov b
      · exact h.inter_sub_mul_le hμ (h.upper b') b (h.gate b b' fun e => hne (congrArg _ e)))
  have hset : {π | (∀ o ∈ insertNone J, π ∈ o.elim H X) ∧
      ∀ o ∈ K.map Function.Embedding.some, π ∉ o.elim H X} =
        {π | (∀ b ∈ J, π ∈ X b) ∧ ∀ b ∈ K, π ∉ X b} ∩ H := by
    ext π
    simp only [Set.mem_ofPred_eq, forall_mem_insertNone, forall_mem_map, Set.mem_inter_iff,
      Option.elim_none, Option.elim_some, Function.Embedding.some_apply]
    tauto
  rw [hset, prod_insertNone, prod_map, card_insertNone, card_map] at hpat
  simp only [Option.elim_none, Option.elim_some, Function.Embedding.some_apply] at hpat
  have hcard : J.card + K.card ≤ n := by
    rw [← card_union_of_disjoint hJK]
    exact card_le_univ _
  have hbound : 2 ^ K.card * (((J.card + 1 + K.card : ℕ) : ℝ) ^ 2 * (3 * δ)) ≤
      3 * 2 ^ n * (n + 1) ^ 2 * δ := by
    have h₁ : (2 : ℝ) ^ K.card ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (by omega)
    have h₂ : ((J.card + 1 + K.card : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast (by omega)
    calc _ ≤ 2 ^ n * (((n : ℝ) + 1) ^ 2 * (3 * δ)) := by gcongr
      _ = _ := by ring
  -- from the means to the values
  have hm (b : κ) : 0 ≤ lawProb μ (X b) ∧ lawProb μ (X b) ≤ 1 := lawProb_mem_Icc_of_mem_closure hμ _
  have hH1 := lawProb_mem_Icc_of_mem_closure hμ H
  have hcardδ (S : Finset κ) : ∑ _b ∈ S, δ ≤ n * δ := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hδ
  have hJ : |∏ b ∈ J, lawProb μ (X b) - ∏ b ∈ J, a b| ≤ n * δ :=
    (Finset.abs_prod_sub_prod_le_of_mem_Icc J (fun b _ => hm b) fun b _ => h.mem_Icc b).trans
      ((sum_le_sum fun b _ => h.mean b).trans (hcardδ J))
  have hK : |∏ b ∈ K, (1 - lawProb μ (X b)) - ∏ b ∈ K, (1 - a b)| ≤ n * δ := by
    refine (Finset.abs_prod_sub_prod_le_of_mem_Icc K
      (fun b _ => ⟨by linarith [(hm b).2], by linarith [(hm b).1]⟩)
      fun b _ => ⟨by linarith [(h.mem_Icc b).2], by linarith [(h.mem_Icc b).1]⟩).trans
      ((sum_le_sum fun b _ => ?_).trans (hcardδ K))
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h.mean b
  have hK1 : |∏ b ∈ K, (1 - lawProb μ (X b))| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ =>
      abs_le.2 ⟨by linarith [(hm b).2], by linarith [(hm b).1]⟩
  have hJ1 : |∏ b ∈ J, a b| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ =>
      abs_le.2 ⟨by linarith [(h.mem_Icc b).1], (h.mem_Icc b).2⟩
  have hR := (abs_mul_sub_mul_le_of_abs_le_one (d := ∏ b ∈ K, (1 - a b)) hK1 hJ1).trans
    (add_le_add hJ hK)
  have hRH : |(∏ b ∈ J, lawProb μ (X b)) * (∏ b ∈ K, (1 - lawProb μ (X b))) * lawProb μ H -
      (∏ b ∈ J, a b) * (∏ b ∈ K, (1 - a b)) * lawProb μ H| ≤ n * δ + n * δ := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hH1.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hH1.2).trans hR
  calc _ ≤ _ := abs_sub_le _ (lawProb μ H * (∏ b ∈ J, lawProb μ (X b)) *
        ∏ b ∈ K, (1 - lawProb μ (X b))) _
    _ ≤ 3 * 2 ^ n * (n + 1) ^ 2 * δ + (n * δ + n * δ) := by
        refine add_le_add (hpat.trans hbound) ?_
        rwa [mul_assoc (lawProb μ H), mul_comm (lawProb μ H)]
    _ = _ := by unfold calibrationConst; ring

/-- **Patterns of calibrated bits**: the bits of `J` occur and those of `K` do not with the
probability `∏_J a ∏_K (1 - a)` up to `calibrationConst n * δ`, `n` the number of bits. -/
theorem IsCalibrated.abs_pattern_sub_le [Fintype κ] (h : IsCalibrated μ X X' a δ)
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (hδ : 0 ≤ δ) {J K : Finset κ}
    (hJK : Disjoint J K) :
    |lawProb μ {π | (∀ b ∈ J, π ∈ X b) ∧ ∀ b ∈ K, π ∉ X b} -
      (∏ b ∈ J, a b) * ∏ b ∈ K, (1 - a b)| ≤ calibrationConst (Fintype.card κ) * δ := by
  have hone : lawProb μ Set.univ = 1 := by
    rw [lawProb_univ, PosetLaws.Laws.sum_eq_one_of_mem_closure hμ]
  simpa only [Set.inter_univ, hone, mul_one] using
    h.abs_pattern_inter_sub_le hμ hδ hJK (H := Set.univ) isUpperSet_univ (by simp [hone, hδ])

/-- **Sets of calibrated bits**, jointly with an increasing event whose covariances with the bits
are at most `3 δ`: the case `K = ∅` of `IsCalibrated.abs_pattern_inter_sub_le`. -/
theorem IsCalibrated.abs_forall_inter_sub_le [Fintype κ] (h : IsCalibrated μ X X' a δ)
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (hδ : 0 ≤ δ)
    (J : Finset κ) {H : Set (Setoid T)} (hH : IsUpperSet H)
    (hcov : ∀ b, lawProb μ (X b ∩ H) - lawProb μ (X b) * lawProb μ H ≤ 3 * δ) :
    |lawProb μ ({π | ∀ b ∈ J, π ∈ X b} ∩ H) - (∏ b ∈ J, a b) * lawProb μ H| ≤
      calibrationConst (Fintype.card κ) * δ := by
  have h₁ := h.abs_pattern_inter_sub_le hμ hδ (disjoint_empty_right J) hH hcov
  simpa only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty, mul_one]
    using h₁

/-- **Sets of calibrated bits** occur with the product of the values. -/
theorem IsCalibrated.abs_forall_sub_le [Fintype κ] (h : IsCalibrated μ X X' a δ)
    (hμ : μ ∈ closure (finiteImageLaws (Setoid T))) (hδ : 0 ≤ δ)
    (J : Finset κ) : |lawProb μ {π | ∀ b ∈ J, π ∈ X b} - ∏ b ∈ J, a b| ≤
      calibrationConst (Fintype.card κ) * δ := by
  simpa only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, prod_empty, mul_one]
    using h.abs_pattern_sub_le hμ hδ (disjoint_empty_right J)

end Calibration

/-! ### Squaring chains -/

/-- **An approximate squaring chain** of numbers of the unit interval: the value at the position `r`
is the power `2 ^ r` of the value at the start, up to `2 ^ r - 1` times the error of one step. -/
theorem abs_sub_pow_two_pow_le_of_fin {n : ℕ} {v : Fin (n + 1) → ℝ} {η : ℝ}
    (hv : ∀ r, v r ∈ Set.Icc (0 : ℝ) 1) (h : ∀ r : Fin n, |v r.succ - v r.castSucc ^ 2| ≤ η)
    (r : Fin (n + 1)) : |v r - v 0 ^ 2 ^ (r : ℕ)| ≤ (2 ^ (r : ℕ) - 1) * η := by
  have hseq := PosetLaws.Tools.abs_sub_pow_two_pow_le (n := (r : ℕ)) (η := η)
    (c := fun k => if hk : k < n + 1 then v ⟨k, hk⟩ else 0)
    (fun k _ => by split_ifs; exacts [hv _, ⟨le_rfl, zero_le_one⟩])
    (fun k hk => by
      have hk' : k < n := by omega
      simpa [show k < n + 1 by omega, hk'] using h ⟨k, hk'⟩)
  simp only [r.isLt, Fin.eta, Nat.zero_lt_succ, dite_true] at hseq
  exact hseq

end Percolation
