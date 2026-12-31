/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

/-!
# Laws on a chain, and nested events with prescribed probabilities

The initial run of a word `x` of `l` bits is the number of ones before the first zero
(`initialRun`). It is an increasing function with values in the chain `0 < 1 < ⋯ < l`, and its tail
probabilities are products of biases (`bernProb_le_initialRun`). Two consequences:

* `exists_bernProb_initialRun_eq`: every law on a chain with `l + 1` points is the law of an
  increasing function of `l` independent bits;
* `exists_threshold_events`: for every finite set `S` of numbers in `(0, 1)` there are increasing
  events `B θ` of `#S` independent bits with biases in `(0, 1)` which grow with the threshold `θ`
  and have probability `θ` for `θ ∈ S`. They take the place of the events `T < θ` of one uniform
  variable `T`. The event `B θ` is empty for `θ ≤ 0` and certain for `θ ≥ 1`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {l : ℕ}

/-! ### The initial run -/

/-- The length of the initial run of ones of a word with `l` bits. -/
def initialRun (x : Fin l → Bool) : Fin (l + 1) :=
  ⟨Nat.findGreatest (fun j => ∀ i : Fin l, (i : ℕ) < j → x i = true) l,
    Nat.lt_succ_of_le (Nat.findGreatest_le l)⟩

/-- The initial run has length at least `j ≤ l` exactly when the first `j` bits are ones. -/
theorem le_initialRun_iff {x : Fin l → Bool} {j : ℕ} (hj : j ≤ l) :
    j ≤ (initialRun x : ℕ) ↔ ∀ i : Fin l, (i : ℕ) < j → x i = true :=
  ⟨fun h i hi => Nat.findGreatest_spec (P := fun j => ∀ i : Fin l, (i : ℕ) < j → x i = true)
      (m := 0) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _)) i (hi.trans_le h),
    fun h => Nat.le_findGreatest hj h⟩

/-- More ones do not shorten the initial run. -/
theorem monotone_initialRun : Monotone (initialRun (l := l)) := fun x _ hxy =>
  Fin.le_def.2 <| (le_initialRun_iff (Nat.lt_succ_iff.1 (initialRun x).isLt)).2 fun i hi =>
    Bool.le_iff_imp.1 (hxy i)
      ((le_initialRun_iff (Nat.lt_succ_iff.1 (initialRun x).isLt)).1 le_rfl i hi)

/-- The tail probabilities of the initial run: if `s 0 = 1` and the bias of bit `i` multiplies `s i`
to `s (i + 1)`, then the run has length at least `j` with probability `s j`. -/
theorem bernProb_le_initialRun {q : Fin l → ℝ} {s : ℕ → ℝ} (h0 : s 0 = 1)
    (hs : ∀ i : Fin l, q i * s i = s (i + 1)) {j : ℕ} (hj : j ≤ l) :
    bernProb q {x | j ≤ (initialRun x : ℕ)} = s j := by
  have hprod : ∀ j ≤ l, ∏ i ∈ ({i | (i : ℕ) < j} : Finset (Fin l)), q i = s j := by
    intro j
    induction j with
    | zero => simp [h0]
    | succ j ih =>
      intro hj
      have hset : ({i | (i : ℕ) < j + 1} : Finset (Fin l)) =
          insert ⟨j, hj⟩ ({i | (i : ℕ) < j} : Finset (Fin l)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hset, prod_insert (by simp), ih (Nat.le_of_succ_le hj), hs ⟨j, hj⟩]
  rw [← hprod j hj, ← bernProb_forall_mem]
  congr 1
  ext x
  simp [le_initialRun_iff hj]

/-! ### Laws on a chain -/

/-- **Laws on a chain.** Every law `ν` on the chain `0 < 1 < ⋯ < l` is the law of the initial run of
`l` independent bits with suitable biases. -/
theorem exists_bernProb_initialRun_eq {ν : Fin (l + 1) → ℝ} (h0 : ∀ v, 0 ≤ ν v)
    (h1 : ∑ v, ν v = 1) :
    ∃ q : Fin l → ℝ, IsBias q ∧ ∀ v, bernProb q {x | initialRun x = v} = ν v := by
  -- the tails of the law
  set s : ℕ → ℝ := fun j => ∑ v ∈ ({v | j ≤ (v : ℕ)} : Finset (Fin (l + 1))), ν v
  have hs0 : s 0 = 1 := by simpa [s] using h1
  have hsn : ∀ j, 0 ≤ s j := fun j => sum_nonneg fun v _ => h0 v
  have hanti : ∀ j, s (j + 1) ≤ s j := fun j =>
    sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun v _ hv => Nat.le_of_succ_le hv)
      fun v _ _ => h0 v
  set q : Fin l → ℝ := fun i => s (i + 1) / s i
  have hq : IsBias q := fun i =>
    ⟨div_nonneg (hsn _) (hsn _), div_le_one_of_le₀ (hanti _) (hsn _)⟩
  have hqs : ∀ i : Fin l, q i * s i = s (i + 1) := fun i => by
    rcases (hsn i).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact le_antisymm (hsn _) (h ▸ hanti i)
    · exact div_mul_cancel₀ _ h.ne'
  -- the tails of the initial run are the tails of the law
  have htail : ∀ j, bernProb q {x | j ≤ (initialRun x : ℕ)} = s j := fun j => by
    rcases le_or_gt j l with hj | hj
    · exact bernProb_le_initialRun hs0 hqs hj
    · have he : {x : Fin l → Bool | j ≤ (initialRun x : ℕ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx =>
          absurd (hj.trans_le hx) (Nat.lt_succ_iff.1 (initialRun x).isLt).not_gt
      rw [he, bernProb_empty]
      exact (sum_eq_zero fun v hv => absurd (hj.trans_le (mem_filter.1 hv).2)
        (Nat.lt_succ_iff.1 v.isLt).not_gt).symm
  refine ⟨q, hq, fun v => ?_⟩
  have hν : s v = ν v + s (v + 1) := by
    have hset : ({w | (v : ℕ) ≤ (w : ℕ)} : Finset (Fin (l + 1))) =
        insert v ({w | (v : ℕ) + 1 ≤ (w : ℕ)} : Finset (Fin (l + 1))) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    simp only [s]
    rw [hset, sum_insert (by simp)]
  have hsplit := bernProb_union_disjoint q (A := {x : Fin l → Bool | initialRun x = v})
    (B := {x | (v : ℕ) + 1 ≤ (initialRun x : ℕ)}) (Set.disjoint_left.2 fun x hx hx' => by
      rw [Set.mem_ofPred_eq] at hx hx'
      exact absurd (hx ▸ hx') (Nat.not_succ_le_self _))
  have hunion : {x : Fin l → Bool | initialRun x = v} ∪ {x | (v : ℕ) + 1 ≤ (initialRun x : ℕ)} =
      {x | (v : ℕ) ≤ (initialRun x : ℕ)} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.ext_iff]
    omega
  rw [hunion, htail, htail, hν] at hsplit
  linarith

/-! ### Nested events -/

/-- **Nested events with prescribed probabilities.** For a finite set `S` of numbers in `(0, 1)`
there are independent bits, one for each element of `S` and with biases in `(0, 1)`, and increasing
events `B θ` of these bits, one for each real threshold `θ`, that grow with `θ`. The probability of
`B θ` is `θ` for `θ ∈ S`; the event is empty for `θ ≤ 0` and certain for `θ ≥ 1`. -/
theorem exists_threshold_events (S : Finset ℝ) (hS : ∀ θ ∈ S, 0 < θ ∧ θ < 1) :
    ∃ (q : Fin #S → ℝ) (B : ℝ → Set (Fin #S → Bool)), FullSupport q ∧ Monotone B ∧
      (∀ θ, IsUpperSet (B θ)) ∧ (∀ θ ∈ S, bernProb q (B θ) = θ) ∧ (∀ θ ≤ 0, B θ = ∅) ∧
      ∀ θ, 1 ≤ θ → B θ = Set.univ := by
  classical
  -- the thresholds in decreasing order, after the number `1`
  have h1S : (1 : ℝ) ∉ S := fun h => lt_irrefl _ (hS 1 h).2
  have hcard : #(insert 1 S) = #S + 1 := card_insert_of_notMem h1S
  set e := (insert 1 S).orderEmbOfFin hcard
  have hmem : ∀ v, v ∈ insert 1 S ↔ ∃ i, e i = v := fun v => by
    rw [← mem_coe, ← Finset.range_orderEmbOfFin _ hcard, Set.mem_range]
  have hpos : ∀ i, 0 < e i := fun i => by
    rcases mem_insert.1 ((hmem _).2 ⟨i, rfl⟩) with h | h
    exacts [h ▸ one_pos, (hS _ h).1]
  set s : ℕ → ℝ := fun j => e (Fin.rev (Fin.ofNat _ j))
  have hs : ∀ i : Fin (#S + 1), s (Fin.rev i) = e i := fun i => by
    simp only [s, Fin.ofNat_val_eq_self, Fin.rev_rev]
  -- the number of thresholds above `θ`
  set c : ℝ → ℕ := fun θ => #{v ∈ insert 1 S | θ < v}
  have hc : ∀ i, c (e i) = (Fin.rev i : ℕ) := fun i => by
    have himage : ({v ∈ insert 1 S | e i < v} : Finset ℝ) = (Ioi i).map e.toEmbedding := by
      ext v
      simp only [mem_filter, hmem, mem_map, mem_Ioi, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨j, rfl⟩, h⟩
        exact ⟨j, e.lt_iff_lt.1 h, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, e.lt_iff_lt.2 hj⟩
    simp only [c]
    rw [himage, card_map, Fin.card_Ioi, Fin.val_rev]
    omega
  have hs0 : s 0 = 1 := by
    obtain ⟨i, hi⟩ := (hmem 1).1 (mem_insert_self _ _)
    have h0 : c (e i) = 0 := by
      rw [hi]
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => ?_)
      rcases mem_insert.1 hv with rfl | hv
      exacts [lt_irrefl _, (hS v hv).2.not_gt]
    rw [← hi, ← hs i, ← hc i, h0]
  have hq : ∀ i : Fin #S, 0 < s (i + 1) / s i ∧ s (i + 1) / s i < 1 := fun i => by
    refine ⟨div_pos (hpos _) (hpos _), (div_lt_one (hpos _)).2 (e.strictMono ?_)⟩
    rw [Fin.rev_lt_rev, Fin.lt_def, Fin.val_ofNat, Fin.val_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt), Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    exact Nat.lt_succ_self _
  refine ⟨fun i => s (i + 1) / s i, fun θ => {x | c θ ≤ (initialRun x : ℕ)}, hq,
    fun θ θ' h x hx => le_trans (card_le_card (monotone_filter_right _ fun v _ hv => h.trans_lt hv))
      hx, fun θ x y hxy hx => le_trans hx (Fin.le_def.1 (monotone_initialRun hxy)),
    fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · obtain ⟨i, rfl⟩ := (hmem θ).1 (mem_insert_of_mem hθ)
    dsimp only
    rw [hc, bernProb_le_initialRun hs0 (fun j => div_mul_cancel₀ _ (hpos _).ne')
      (Nat.lt_succ_iff.1 (Fin.rev i).isLt), hs]
  · have hall : c θ = #S + 1 := by
      rw [← hcard]
      refine congrArg card (filter_true_of_mem fun v hv => ?_)
      obtain ⟨i, rfl⟩ := (hmem v).1 hv
      exact hθ.trans_lt (hpos i)
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [Set.mem_ofPred_eq, hall] at hx
    exact absurd (initialRun x).isLt hx.not_gt
  · have hnone : c θ = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2 fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      exacts [hθ.not_gt, ((hS v hv).2.trans_le hθ).not_gt]
    exact Set.eq_univ_of_forall fun x => by simp [hnone]

end BernoulliCube
