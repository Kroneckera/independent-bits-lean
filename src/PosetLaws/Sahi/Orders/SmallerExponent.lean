/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Orders.Scale
public import PosetLaws.Tools.Combinatorics.PartitionComposition

/-!
# A smaller exponent says more

Let `E^(q)_B = sahiPowerSum q m B` be the functionals of a set function `m` on the scale between
Harris and Sahi, and let `a_b(q) = (1 - q) (2 - q) ⋯ (b - 1 - q)` (`blockWeight q b`). Suppose that
`E^(q₀)_B ≥ 0` for all nonempty subsets `B` of `S`, where `q₀ < 1`.

* `sahiPowerSum_nonneg_of_le`: then `E^(q)_B ≥ 0` for these `B` and all `q ∈ [0, 1]` with `q₀ ≤ q`.
* `blockWeight_mul_sahiPowerSum_le`, `monotoneOn_sahiPowerSum_div`: more precisely, the quotient
  `E^(q)_S / a_|S|(q)` does not decrease in `q`.
* `sahiPower_nonneg_of_forall`, `sahiPower_bernWeight_nonneg_of_forall`: if `E_n^(q₀) ≥ 0` for all
  nonnegative increasing functions of some independent bits, then the same is true for every
  `q ∈ [q₀, 1]`.

The proof expresses the functionals for `q` by those for `q₀`:
`E^(q)_S = ∑ σ, C_σ ∏ D ∈ σ, E^(q₀)_D` (`sahiPowerSum_eq_sum_transferWeight`), where `C_σ` depends
only on the numbers of elements of the blocks of `σ`. The numbers `C_σ` are nonnegative
(`transferWeight_nonneg`). This is shown by enlarging one block by one element after the other: if
`N` is the number of all elements, then `C_σ` becomes at least `(N - q) / (N - q₀)` times as large,
and at the start, when all blocks have one element, `C_σ` is zero or one.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on more than three
increasing functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition PosetLaws.Laws

variable {ι : Type*} [DecidableEq ι]

/-! ### The means in terms of the functionals -/

section Ring

variable {R : Type*} [CommRing R]

private theorem weightedSum_blockWeight_countWeight (q : R) {S : Finset ι} (hS : S.Nonempty) :
    weightedSum (blockWeight q) (fun T => countWeight q #T) S = if #S = 1 then 1 else 0 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simp [weightedSum_singleton]
  | cons x S hx hS ih =>
    rw [cons_eq_insert, weightedSum_insert_of_forall_affine hx _ (c := q) (d := 1)
      fun B hB hB' => by
        rw [card_insert_of_notMem fun h => hx (hB h), countWeight_succ]; ring]
    have h : weightedSum (fun k => countWeight q #{x} * blockWeight q (k + 1) +
        (q * #S - k * 1) * blockWeight q k) (fun T => countWeight q #T) S =
        q * (#S - 1) * weightedSum (blockWeight q) (fun T => countWeight q #T) S := by
      rw [mul_weightedSum]
      refine weightedSum_congr_weight _ fun k _ hk => ?_
      rw [blockWeight_succ q (Nat.pos_of_ne_zero (hk hS)), card_singleton, countWeight_one]
      ring
    rw [h, ih, card_insert_of_notMem hx]
    have h0 : #S + 1 ≠ 1 := by simpa using hS.ne_empty
    rw [ite_eq_right h0]
    split_ifs with h1
    · simp [h1]
    · simp

/-- Every set function is a weighted sum of its functionals: this inverts the sum with the weights
`countWeight q`. -/
private theorem eq_weightedSum_weightedSum (q : R) (b : Finset ι → R) {S : Finset ι}
    (hS : S.Nonempty) : b S = weightedSum (blockWeight q) (weightedSum (countWeight q) b) S := by
  refine Eq.trans ?_ (weightedSum_sum_finpartition
    (fun P => countWeight q #P * ∏ B ∈ P, b B) S (blockWeight q)).symm
  simp only [weightedSum_mul_prod]
  rw [sum_congr rfl fun σ _ => by
    rw [weightedSum_blockWeight_countWeight q (σ.parts_nonempty hS.ne_empty), ite_mul, one_mul,
      zero_mul], sum_ite_card_parts_eq_one hS fun P => ∏ B ∈ P, b B, prod_singleton]

/-- **The means in terms of the functionals**: with the weights `a_b = (1 - q) ⋯ (b - 1 - q)` the
number `a_|S| m S` is the sum over the partitions `π` of `S` of `a_|π| ∏ B ∈ π, E^(q)_B`. -/
theorem blockWeight_mul_eq_weightedSum (q : R) (m : Finset ι → R) {S : Finset ι}
    (hS : S.Nonempty) :
    blockWeight q #S * m S = weightedSum (blockWeight q) (sahiPowerSum q m) S :=
  eq_weightedSum_weightedSum q (fun B => blockWeight q #B * m B) hS

end Ring

/-! ### The rest of a partition -/

section Rest

variable {q : ℝ} {b : Finset ι → ℝ} {S : Finset ι}

private theorem weightedSum_countWeight_succ_blockWeight_nonpos (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hS : S.Nonempty) :
    weightedSum (fun k => countWeight q (k + 1)) (fun T => blockWeight q #T) S ≤ 0 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i => simpa [weightedSum_singleton] using h1
  | cons x S hx hS ih =>
    rw [cons_eq_insert, weightedSum_insert_of_forall hx _ (q := q) fun B hB hB' => by
      rw [card_insert_of_notMem fun h => hx (hB h), blockWeight_succ q hB'.card_pos]]
    have h : weightedSum (fun k => blockWeight q #{x} * countWeight q (k + 1 + 1) +
        (#S - k * q) * countWeight q (k + 1)) (fun T => blockWeight q #T) S =
        (#S - 1 + q) *
          weightedSum (fun k => countWeight q (k + 1)) (fun T => blockWeight q #T) S := by
      rw [mul_weightedSum]
      refine weightedSum_congr_weight _ fun k _ _ => ?_
      rw [countWeight_succ q (k + 1), card_singleton, blockWeight_one]
      push_cast
      ring
    rw [h]
    have hcard : (1 : ℝ) ≤ #S := by exact_mod_cast hS.card_pos
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) ih

/-- **The rest of a partition has a nonpositive weight.** Take the partitions of a set in which one
block is fixed, and let `S` be the nonempty rest. If the functionals of `b` on the nonempty subsets
of `S` are nonnegative, then the sum over the partitions of `S` is nonpositive. -/
theorem weightedSum_countWeight_succ_nonpos (h0 : 0 ≤ q) (h1 : q ≤ 1) (hS : S.Nonempty)
    (hb : ∀ B ⊆ S, B.Nonempty → 0 ≤ weightedSum (countWeight q) b B) :
    weightedSum (fun k => countWeight q (k + 1)) b S ≤ 0 := by
  rw [weightedSum_congr fun B _ hB => eq_weightedSum_weightedSum q b hB]
  refine (weightedSum_sum_finpartition (fun P => blockWeight q #P *
    ∏ B ∈ P, weightedSum (countWeight q) b B) S fun k => countWeight q (k + 1)).trans_le ?_
  simp only [weightedSum_mul_prod]
  refine sum_nonpos fun σ _ => mul_nonpos_of_nonpos_of_nonneg
    (weightedSum_countWeight_succ_blockWeight_nonpos h0 h1 (σ.parts_nonempty hS.ne_empty))
    (prod_nonneg fun B hB => hb B (σ.subset hB) (σ.nonempty_of_mem_parts hB))

end Rest

/-! ### From one exponent to another -/

section Transfer

variable {q₀ q : ℝ} {n n' : ι → ℕ} {S : Finset ι}

/-- **The transfer weight** `C_σ` of a partition `σ` with the blocks `i ∈ S`, where the block `i`
has `n i` elements: the coefficient of the product of the functionals `E^(q₀)` of the blocks in the
functional for the exponent `q`. A group `T` of blocks has the factor
`a_|T|(q₀) a_M(q) / a_M(q₀)`, where `M = ∑ i ∈ T, n i` and `a_b(q) = (1 - q) ⋯ (b - 1 - q)`. -/
noncomputable def transferWeight (q₀ q : ℝ) (n : ι → ℕ) (S : Finset ι) : ℝ :=
  weightedSum (countWeight q) (fun T => blockWeight q₀ #T *
    (blockWeight q (∑ i ∈ T, n i) / blockWeight q₀ (∑ i ∈ T, n i))) S

theorem blockWeight_pos (h : q < 1) (b : ℕ) : 0 < blockWeight q b :=
  prod_pos fun i hi => sub_pos.2 (h.trans_le (by exact_mod_cast (mem_Ico.1 hi).1))

/-- The transfer weight of a partition with a single block. -/
theorem transferWeight_singleton (q₀ q : ℝ) (n : ι → ℕ) (i : ι) :
    transferWeight q₀ q n {i} = blockWeight q (n i) / blockWeight q₀ (n i) := by
  simp [transferWeight, weightedSum_singleton]

/-- **From the exponent `q₀` to the exponent `q`**: the functional for `q` is a combination of the
products of the functionals for `q₀`. -/
theorem sahiPowerSum_eq_sum_transferWeight (h : q₀ < 1) (q : ℝ) (m : Finset ι → ℝ)
    (S : Finset ι) : sahiPowerSum q m S = ∑ σ : Finpartition S,
      transferWeight q₀ q card σ.parts * ∏ B ∈ σ.parts, sahiPowerSum q₀ m B := by
  simp only [transferWeight, ← weightedSum_mul_prod]
  rw [← weightedSum_sum_finpartition, sahiPowerSum]
  refine weightedSum_congr fun B _ hB => ?_
  have h0 := (blockWeight_pos h #B).ne'
  have h1 := blockWeight_mul_eq_weightedSum q₀ m hB
  have h2 : blockWeight q #B * m B =
      blockWeight q #B / blockWeight q₀ #B * (blockWeight q₀ #B * m B) := by field_simp
  rw [h2, h1, weightedSum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [σ.sum_card_parts]
  ring

/-- If all blocks have one element, then the transfer weight is one for one block, and zero for
more. -/
private theorem transferWeight_of_forall_eq_one (h : q₀ < 1) (hS : S.Nonempty)
    (hn : ∀ i ∈ S, n i = 1) : 0 ≤ transferWeight q₀ q n S := by
  have h1 : transferWeight q₀ q n S = sahiPowerSum q (fun _ => 1) S := by
    refine weightedSum_congr fun T hT _ => ?_
    have : ∑ i ∈ T, n i = #T := by
      rw [sum_congr rfl fun i hi => hn i (hT hi), sum_const, smul_eq_mul, mul_one]
    rw [this, mul_div_cancel₀ _ (blockWeight_pos h _).ne', mul_one]
  rw [h1]
  obtain h2 | h2 := (one_le_card.2 hS).eq_or_lt
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h2.symm
    simp [sahiPowerSum, weightedSum_singleton]
  · exact (sahiPowerSum_one q h2).ge

/-- **One more element in the block `i`** multiplies the transfer weight at least by
`(N - q) / (N - q₀)`, where `N` is the number of all elements. -/
private theorem mul_transferWeight_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hle : q₀ ≤ q) (hlt : q₀ < 1)
    {i : ι} (hi : i ∈ S) (hni : 1 ≤ n i) (hi' : n' i = n i + 1) (hne : ∀ j ≠ i, n' j = n j)
    (hS : ∀ T ⊂ S, T.Nonempty → 0 ≤ transferWeight q₀ q n T) :
    (((∑ j ∈ S, n j : ℕ) : ℝ) - q) / ((∑ j ∈ S, n j : ℕ) - q₀) * transferWeight q₀ q n S ≤
      transferWeight q₀ q n' S := by
  rw [transferWeight, transferWeight, weightedSum_eq_sum_block hi, weightedSum_eq_sum_block hi,
    mul_sum]
  refine sum_le_sum fun T hT => ?_
  obtain ⟨hTS, hiT⟩ := mem_filter.1 hT
  rw [mem_powerset] at hTS
  -- the sum over the partitions of the rest does not change
  have hrest : weightedSum (fun k => countWeight q (k + 1)) (fun T => blockWeight q₀ #T *
      (blockWeight q (∑ i ∈ T, n' i) / blockWeight q₀ (∑ i ∈ T, n' i))) (S \ T) =
      weightedSum (fun k => countWeight q (k + 1)) (fun T => blockWeight q₀ #T *
        (blockWeight q (∑ i ∈ T, n i) / blockWeight q₀ (∑ i ∈ T, n i))) (S \ T) := by
    refine weightedSum_congr fun B hB _ => ?_
    rw [sum_congr rfl fun j hj => hne j fun h => (mem_sdiff.1 (hB (h ▸ hj))).2 hiT]
  have hsum : ∑ j ∈ T, n' j = ∑ j ∈ T, n j + 1 := by
    rw [← add_sum_erase _ _ hiT, ← add_sum_erase _ _ hiT, hi',
      sum_congr rfl fun j hj => hne j (ne_of_mem_erase hj)]
    ring
  have hT1 : 1 ≤ ∑ j ∈ T, n j := hni.trans (single_le_sum (fun _ _ => Nat.zero_le _) hiT)
  rw [hrest, hsum, blockWeight_succ q hT1, blockWeight_succ q₀ hT1]
  have hTN : ∑ j ∈ T, n j ≤ ∑ j ∈ S, n j := sum_le_sum_of_subset hTS
  set N := ∑ j ∈ S, n j
  set M := ∑ j ∈ T, n j
  set W := weightedSum (fun k => countWeight q (k + 1)) (fun T => blockWeight q₀ #T *
    (blockWeight q (∑ i ∈ T, n i) / blockWeight q₀ (∑ i ∈ T, n i))) (S \ T)
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hT1
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast hTN
  have hb : 0 ≤ blockWeight q₀ #T * (blockWeight q M / blockWeight q₀ M) :=
    mul_nonneg (blockWeight_nonneg hlt.le _)
      (div_nonneg (blockWeight_nonneg h1 _) (blockWeight_nonneg hlt.le _))
  have hM0 : 0 < (M : ℝ) - q₀ := by linarith
  have hN0 : 0 < (N : ℝ) - q₀ := by linarith
  have hfac : blockWeight q₀ #T * ((M - q) * blockWeight q M / ((M - q₀) * blockWeight q₀ M)) * W =
      (M - q) / (M - q₀) * (blockWeight q₀ #T * (blockWeight q M / blockWeight q₀ M) * W) := by
    rw [mul_div_mul_comm]; ring
  rw [hfac]
  obtain hTeq | hTne := eq_or_ne T S
  · rw [show M = N from congrArg (fun T => ∑ j ∈ T, n j) hTeq]
  · -- the rest has a nonpositive weight, and the quotient for `T` is smaller
    have hsub : S \ T ⊂ S := sdiff_ssubset hTS ⟨i, hiT⟩
    have hW : W ≤ 0 := weightedSum_countWeight_succ_nonpos h0 h1
      (sdiff_nonempty.2 fun h => hTne (hTS.antisymm h)) fun B hB hB' =>
        hS B (hB.trans_ssubset hsub) hB'
    refine mul_le_mul_of_nonpos_right ?_ (mul_nonpos_of_nonneg_of_nonpos hb hW)
    rw [div_le_div_iff₀ hM0 hN0]
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hMN)]

/-- **The transfer weights are nonnegative**, if `q₀ ≤ q` and `0 ≤ q ≤ 1` and `q₀ < 1`. -/
theorem transferWeight_nonneg (h0 : 0 ≤ q) (h1 : q ≤ 1) (hle : q₀ ≤ q) (hlt : q₀ < 1)
    (hS : S.Nonempty) (hn : ∀ i ∈ S, 1 ≤ n i) : 0 ≤ transferWeight q₀ q n S := by
  induction S using Finset.strongInduction generalizing n with
  | H S ih =>
    -- induction on the number of all elements
    induction hN : ∑ i ∈ S, n i using Nat.strong_induction_on generalizing n with
    | _ N ihN =>
      by_cases hone : ∀ i ∈ S, n i = 1
      · exact transferWeight_of_forall_eq_one hlt hS hone
      push Not at hone
      obtain ⟨i, hi, hni⟩ := hone
      have hni2 : 1 ≤ n i - 1 := by have := hn i hi; omega
      set k : ι → ℕ := Function.update n i (n i - 1) with hk
      have hki : k i = n i - 1 := Function.update_self _ _ _
      have hkj : ∀ j ≠ i, k j = n j := fun j hj => Function.update_of_ne hj _ _
      have hk1 : ∀ j ∈ S, 1 ≤ k j := fun j hj => by
        obtain rfl | hji := eq_or_ne j i
        · rwa [hki]
        · rw [hkj j hji]; exact hn j hj
      have hlt' : ∑ j ∈ S, k j < N := hN ▸ sum_lt_sum
        (fun j hj => by
          obtain rfl | hji := eq_or_ne j i
          · rw [hki]; omega
          · rw [hkj j hji]) ⟨i, hi, by rw [hki]; omega⟩
      have hstep := mul_transferWeight_le (n' := n) h0 h1 hle hlt hi (hki ▸ hni2)
        (by rw [hki]; omega) (fun j hj => (hkj j hj).symm) fun T hT hT' =>
          ih T hT hT' fun j hj => hk1 j (hT.1 hj)
      refine le_trans (mul_nonneg ?_ (ihN _ hlt' hk1 rfl)) hstep
      have : (1 : ℝ) ≤ (∑ j ∈ S, k j : ℕ) := by
        exact_mod_cast (hk1 i hi).trans (single_le_sum (fun _ _ => Nat.zero_le _) hi)
      exact div_nonneg (by linarith) (by linarith)

end Transfer

/-! ### A smaller exponent says more -/

section Main

variable {q₀ q : ℝ} {m : Finset ι → ℝ} {S : Finset ι}

/-- **The quotient by the weight of the undivided set does not decrease**, here without division: if
the functionals for the exponent `q₀ < 1` are nonnegative on all nonempty subsets of `S`, then
`E^(q₀)_S / a_|S|(q₀) ≤ E^(q)_S / a_|S|(q)` for all `q ∈ [0, 1]` with `q₀ ≤ q`. -/
theorem blockWeight_mul_sahiPowerSum_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hle : q₀ ≤ q) (hlt : q₀ < 1)
    (hS : S.Nonempty) (hm : ∀ B ⊆ S, B.Nonempty → 0 ≤ sahiPowerSum q₀ m B) :
    blockWeight q #S * sahiPowerSum q₀ m S ≤ blockWeight q₀ #S * sahiPowerSum q m S := by
  have hpos := blockWeight_pos hlt #S
  have hterm : ∀ σ ∈ (univ : Finset (Finpartition S)),
      0 ≤ transferWeight q₀ q card σ.parts * ∏ B ∈ σ.parts, sahiPowerSum q₀ m B := fun σ _ =>
    mul_nonneg (transferWeight_nonneg h0 h1 hle hlt (σ.parts_nonempty hS.ne_empty) fun B hB =>
      (σ.nonempty_of_mem_parts hB).card_pos)
      (prod_nonneg fun B hB => hm B (σ.subset hB) (σ.nonempty_of_mem_parts hB))
  have h := single_le_sum hterm (mem_univ (Finpartition.indiscrete hS.ne_empty))
  rw [← sahiPowerSum_eq_sum_transferWeight hlt, indiscrete_parts, transferWeight_singleton,
    prod_singleton, div_mul_eq_mul_div, div_le_iff₀ hpos] at h
  rwa [mul_comm (blockWeight q₀ #S)]

/-- **A smaller exponent says more.** If the functionals for the exponent `q₀` are nonnegative on
all nonempty subsets of `S`, then so are those for every exponent `q ∈ [0, 1]` with `q₀ ≤ q`. -/
theorem sahiPowerSum_nonneg_of_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hle : q₀ ≤ q)
    (hm : ∀ B ⊆ S, B.Nonempty → 0 ≤ sahiPowerSum q₀ m B) :
    ∀ B ⊆ S, B.Nonempty → 0 ≤ sahiPowerSum q m B := by
  intro B hBS hB
  obtain hlt | hge := lt_or_ge q₀ 1
  · have h := blockWeight_mul_sahiPowerSum_le h0 h1 hle hlt hB fun D hD => hm D (hD.trans hBS)
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (blockWeight_nonneg h1 _) (hm B hBS hB)).trans h) (blockWeight_pos hlt _)
  · rw [show q = q₀ from le_antisymm (h1.trans hge) hle]
    exact hm B hBS hB

/-- If the functionals for the exponent `q₀ ∈ [0, 1)` are nonnegative on all nonempty subsets of
`S`, then the quotient of `E^(q)_S` by the weight `(1 - q) (2 - q) ⋯ (|S| - 1 - q)` of the undivided
set does not decrease for `q₀ ≤ q < 1`. -/
theorem monotoneOn_sahiPowerSum_div (h0 : 0 ≤ q₀) (hS : S.Nonempty)
    (hm : ∀ B ⊆ S, B.Nonempty → 0 ≤ sahiPowerSum q₀ m B) :
    MonotoneOn (fun q => sahiPowerSum q m S / blockWeight q #S) (Set.Ico q₀ 1) := by
  intro r hr s hs hrs
  have h := blockWeight_mul_sahiPowerSum_le (h0.trans hs.1) hs.2.le hrs hr.2 hS
    (sahiPowerSum_nonneg_of_le (h0.trans hr.1) hr.2.le hr.1 hm)
  refine (div_le_div_iff₀ (blockWeight_pos hr.2 _) (blockWeight_pos hs.2 _)).2 ?_
  rwa [mul_comm, mul_comm (sahiPowerSum s m S)]

/-- Indices that change nothing can be left out: if the functional of a set `B ∪ D` is nonnegative,
where `B` has at least two elements and those of `D` change nothing, then so is that of `B`. -/
private theorem sahiPowerSum_nonneg_of_union {B D : Finset ι} (hB : 1 < #B) (hd : Disjoint B D)
    (h1 : ∀ x ∈ D, m {x} = 1)
    (h : ∀ x ∈ D, ∀ T : Finset ι, x ∉ T → m (insert x T) = m T)
    (hBD : 0 ≤ sahiPowerSum q m (B ∪ D)) : 0 ≤ sahiPowerSum q m B := by
  induction D using Finset.induction_on with
  | empty => rwa [union_empty] at hBD
  | insert x D hx ih =>
    obtain ⟨hxB, hd⟩ := disjoint_insert_right.1 hd
    simp only [forall_mem_insert] at h1 h
    have hxBD : x ∉ B ∪ D := by simp [hxB, hx]
    have hcard : (1 : ℝ) < #(B ∪ D) := by
      exact_mod_cast hB.trans_le (card_le_card subset_union_left)
    rw [union_insert, sahiPowerSum_insert_of_forall hxBD h1.1 fun T hT _ =>
      h.1 T fun hxT => hxBD (hT hxT)] at hBD
    exact ih hd h1.2 h.2 (nonneg_of_mul_nonneg_right hBD (sub_pos.2 hcard))

variable {Ω : Type*} [Fintype Ω] [Fintype ι]

/-- **One mark on the scale is enough.** Let `𝓕` be a class of functions with nonnegative means that
contains the constant function one. If `Eₙ^(q₀)(f₁, …, fₙ) ≥ 0` for all functions `f_j` of the
class, then `Eₙ^(q)(f₁, …, fₙ) ≥ 0` for all these functions and all `q ∈ [0, 1]` with `q₀ ≤ q`. -/
theorem sahiPower_nonneg_of_forall [Nonempty ι] {μ : Ω → ℝ} (hμ : ∑ x, μ x = 1)
    {𝓕 : Set (Ω → ℝ)} (hone : 1 ∈ 𝓕) (hmean : ∀ f ∈ 𝓕, 0 ≤ mean μ f) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hle : q₀ ≤ q) (h : ∀ f : ι → Ω → ℝ, (∀ i, f i ∈ 𝓕) → 0 ≤ sahiPower q₀ μ f) (f : ι → Ω → ℝ)
    (hf : ∀ i, f i ∈ 𝓕) : 0 ≤ sahiPower q μ f := by
  refine sahiPowerSum_nonneg_of_le h0 h1 hle (fun B _ hB => ?_) univ subset_rfl univ_nonempty
  obtain h2 | h2 := (one_le_card.2 hB).eq_or_lt
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h2.symm
    simpa [sahiPowerSum, weightedSum_singleton] using hmean _ (hf i)
  -- replace the functions outside `B` by the constant one
  let g : ι → Ω → ℝ := fun j => if j ∈ B then f j else 1
  have hg1 : ∀ j ∉ B, g j = 1 := fun j hj => ite_eq_right hj
  have hg : ∀ j, g j ∈ 𝓕 := fun j => by
    by_cases hj : j ∈ B
    · rw [show g j = f j from ite_eq_left hj]; exact hf j
    · rw [hg1 j hj]; exact hone
  have hgB : ∀ T ⊆ B, ∏ j ∈ T, f j = ∏ j ∈ T, g j := fun T hT =>
    prod_congr rfl fun j hj => (ite_eq_left (hT hj)).symm
  rw [sahiPowerSum_congr fun T hT _ => by rw [hgB T hT]]
  refine sahiPowerSum_nonneg_of_union (D := Bᶜ) h2 disjoint_compl_right (fun x hx => ?_)
    (fun x hx T hxT => ?_) ?_
  · rw [prod_singleton, hg1 x (mem_compl.1 hx), mean_one hμ]
  · rw [prod_insert hxT, hg1 x (mem_compl.1 hx), one_mul]
  · rw [union_compl]
    exact h g hg

/-- **One mark on the scale is enough, for independent bits.** If `Eₙ^(q₀)(f₁, …, fₙ) ≥ 0` for all
nonnegative increasing functions of some independent bits, then for every `q ∈ [0, 1]` with `q₀ ≤ q`
we have `Eₙ^(q)(f₁, …, fₙ) ≥ 0` for all these functions. -/
theorem sahiPower_bernWeight_nonneg_of_forall [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : κ → ℝ} (hp : BernoulliCube.IsBias p) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hle : q₀ ≤ q)
    (h : ∀ f : ι → (κ → Bool) → ℝ, (∀ i, 0 ≤ f i) → (∀ i, Monotone (f i)) →
      0 ≤ sahiPower q₀ (BernoulliCube.bernWeight p) f)
    {f : ι → (κ → Bool) → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : ∀ i, Monotone (f i)) :
    0 ≤ sahiPower q (BernoulliCube.bernWeight p) f :=
  sahiPower_nonneg_of_forall (BernoulliCube.sum_bernWeight p)
    (𝓕 := {f | 0 ≤ f ∧ Monotone f}) ⟨fun _ => zero_le_one, monotone_const⟩
    (fun _ hf => mean_nonneg (BernoulliCube.bernWeight_nonneg hp) hf.1) h0 h1 hle
    (fun f hf => h f (fun i => (hf i).1) fun i => (hf i).2) f fun i => ⟨hf0 i, hf i⟩

end Main

end PosetLaws.Sahi
