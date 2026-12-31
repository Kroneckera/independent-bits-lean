/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.MaskPartition

/-!
# Merging blocks in a packed partition

Merging two singleton bits realizes a lattice join and preserves the mask invariant.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace MaskPartition

/-- The validity invariant of the merging loop: disjointness of the output, and validity of its
masks, from the disjointness of the input and the bit bookkeeping of the two merged masks. -/
private theorem valid_mergePairGo (a b : Fin 12) (hab : a.val ≠ b.val) (acc ms : List ℕ) :
    ∀ ma mb : ℕ,
      acc.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) →
      (∀ x ∈ acc, ∀ y ∈ ms, x &&& y = 0) →
      ms.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) →
      (∀ x ∈ acc, x &&& ma = 0 ∧ x &&& mb = 0) →
      (∀ y ∈ ms, y &&& ma = y &&& (1 <<< a.val) ∧ y &&& mb = y &&& (1 <<< b.val)) →
      (∀ x ∈ acc, x < 4096 ∧ x &&& (x - 1) ≠ 0) →
      (∀ y ∈ ms, y < 4096 ∧ y &&& (y - 1) ≠ 0) →
      ma < 4096 → mb < 4096 → ma.testBit a.val = true → mb.testBit b.val = true →
      (mergePairGo (1 <<< a.val) (1 <<< b.val) acc ma mb ms).Pairwise
          (fun m₁ m₂ => m₁ &&& m₂ = 0) ∧
        ∀ x ∈ mergePairGo (1 <<< a.val) (1 <<< b.val) acc ma mb ms,
          x < 4096 ∧ x &&& (x - 1) ≠ 0 := by
  induction ms generalizing acc with
  | nil =>
    intro ma mb hacc _ _ hacc_and _ hacc_valid _ hma hmb ha hb
    have hM : ∀ x ∈ acc, (ma ||| mb) &&& x = 0 := fun x hx =>
      and_eq_zero_comm (and_or_zero (hacc_and x hx).1 (hacc_and x hx).2)
    change (insertMask (ma ||| mb) acc).Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) ∧
      ∀ x ∈ insertMask (ma ||| mb) acc, x < 4096 ∧ x &&& (x - 1) ≠ 0
    refine ⟨pairwise_insertMask hacc hM, fun x hx => ?_⟩
    rcases (mem_insertMask _ _ _).1 hx with h | hxacc
    · rw [h]
      have hM1 : (ma ||| mb).testBit a.val = true := by simp [Nat.testBit_or, ha]
      have hM2 : (ma ||| mb).testBit b.val = true := by simp [Nat.testBit_or, hb]
      exact ⟨or_lt hma hmb, and_sub_one_ne_zero_of_two_bits hab hM1 hM2⟩
    · exact hacc_valid x hxacc
  | cons m ms ih =>
    intro ma mb hacc hacc_ms hms hacc_and hms_and hacc_valid hms_valid hma hmb ha hb
    have hm_valid : m < 4096 ∧ m &&& (m - 1) ≠ 0 := hms_valid m (by simp)
    have hpm : ∀ y ∈ ms, m &&& y = 0 := (List.pairwise_cons.1 hms).1
    have hms' : ms.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) := (List.pairwise_cons.1 hms).2
    have hms_tail_valid : ∀ y ∈ ms, y < 4096 ∧ y &&& (y - 1) ≠ 0 :=
      fun y hy => hms_valid y (List.mem_cons_of_mem _ hy)
    have hms_tail_and : ∀ y ∈ ms, y &&& ma = y &&& (1 <<< a.val) ∧
        y &&& mb = y &&& (1 <<< b.val) := fun y hy => hms_and y (List.mem_cons_of_mem _ hy)
    have hacc_m : ∀ x ∈ acc, m &&& x = 0 :=
      fun x hx => and_eq_zero_comm (hacc_ms x hx m (by simp))
    change (mergePairGo (1 <<< a.val) (1 <<< b.val) acc ma mb (m :: ms)).Pairwise
        (fun m₁ m₂ => m₁ &&& m₂ = 0) ∧
      ∀ x ∈ mergePairGo (1 <<< a.val) (1 <<< b.val) acc ma mb (m :: ms),
        x < 4096 ∧ x &&& (x - 1) ≠ 0
    unfold mergePairGo
    split_ifs with h1 h2
    · have hm_a : m.testBit a.val = true :=
        (and_singleton_ne_zero m a.val).1 (bne_iff_ne.1 h1)
      refine ih acc (ma ||| m) mb hacc (fun x hx y hy => hacc_ms x hx y (List.mem_cons_of_mem _ hy))
        hms' (fun x hx => ⟨and_or_zero (hacc_and x hx).1 (and_eq_zero_comm (hacc_m x hx)),
          (hacc_and x hx).2⟩)
        (fun y hy => ⟨and_or_eq (hms_tail_and y hy).1 (and_eq_zero_comm (hpm y hy)),
          (hms_tail_and y hy).2⟩)
        hacc_valid hms_tail_valid (or_lt hma hm_valid.1) hmb
        (by simp [Nat.testBit_or, ha]) hb
    · have hm_b : m.testBit b.val = true :=
        (and_singleton_ne_zero m b.val).1 (bne_iff_ne.1 h2)
      refine ih acc ma (mb ||| m) hacc (fun x hx y hy => hacc_ms x hx y (List.mem_cons_of_mem _ hy))
        hms' (fun x hx => ⟨(hacc_and x hx).1,
          and_or_zero (hacc_and x hx).2 (and_eq_zero_comm (hacc_m x hx))⟩)
        (fun y hy => ⟨(hms_tail_and y hy).1,
          and_or_eq (hms_tail_and y hy).2 (and_eq_zero_comm (hpm y hy))⟩)
        hacc_valid hms_tail_valid hma (or_lt hmb hm_valid.1)
        ha (by simp [Nat.testBit_or, hb])
    · have hm_a0 : m &&& (1 <<< a.val) = 0 := by
        by_contra hc
        exact h1 (bne_iff_ne.2 hc)
      have hm_b0 : m &&& (1 <<< b.val) = 0 := by
        by_contra hc
        exact h2 (bne_iff_ne.2 hc)
      refine ih (insertMask m acc) ma mb (pairwise_insertMask hacc hacc_m) ?_ hms' ?_
        hms_tail_and ?_ hms_tail_valid hma hmb ha hb
      · intro x hx y hy
        rcases (mem_insertMask _ _ _).1 hx with h | hxacc
        · rw [h]
          exact hpm y hy
        · exact hacc_ms x hxacc y (List.mem_cons_of_mem _ hy)
      · intro x hx
        rcases (mem_insertMask _ _ _).1 hx with h | hxacc
        · rw [h]
          exact ⟨(hms_and m (by simp)).1.trans hm_a0, (hms_and m (by simp)).2.trans hm_b0⟩
        · exact hacc_and x hxacc
      · intro x hx
        rcases (mem_insertMask _ _ _).1 hx with h | hxacc
        · rw [h]
          exact hm_valid
        · exact hacc_valid x hxacc

/-- The length of the output of the merging loop: each untouched mask is kept, the rest merge
into one mask. -/
private theorem length_mergePairGo (ba bb ma mb : ℕ) (acc ms : List ℕ) :
    (mergePairGo ba bb acc ma mb ms).length =
      acc.length + 1 + (ms.filter fun m => ((m &&& ba == 0) && (m &&& bb == 0))).length := by
  induction ms generalizing acc ma mb with
  | nil => simp [mergePairGo, length_insertMask]
  | cons m ms ih =>
    unfold mergePairGo
    split_ifs with h1 h2
    · have h1' : m &&& ba ≠ 0 := bne_iff_ne.1 h1
      have hf : ((m &&& ba == 0) && (m &&& bb == 0)) = false := by simp [h1']
      rw [ih]
      simp [hf]
    · have h2' : m &&& bb ≠ 0 := bne_iff_ne.1 h2
      have hf : ((m &&& ba == 0) && (m &&& bb == 0)) = false := by simp [h2']
      rw [ih]
      simp [hf]
    · have h1' : m &&& ba = 0 := by
        by_contra hc
        exact h1 (bne_iff_ne.2 hc)
      have h2' : m &&& bb = 0 := by
        by_contra hc
        exact h2 (bne_iff_ne.2 hc)
      have ht : ((m &&& ba == 0) && (m &&& bb == 0)) = true := by simp [h1', h2']
      rw [ih, length_insertMask]
      simp only [List.filter_cons, ht, ↓reduceIte, List.length_cons]
      omega

/-- The bit positions of a list of masks. -/
private def alg2_bitPos (U : List ℕ) : Finset ℕ :=
  (Finset.range 12).filter fun i => ∃ u ∈ U, u.testBit i = true

/-- Pairwise disjoint valid masks use at least two bit positions each, so their number is at most
half the number of positions. -/
private theorem alg2_count (U : List ℕ) (hU : U.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0))
    (hv : ∀ u ∈ U, u < 4096 ∧ u &&& (u - 1) ≠ 0) :
    2 * U.length ≤ (alg2_bitPos U).card := by
  induction U with
  | nil => simp [alg2_bitPos]
  | cons u U ih =>
    have hpU := List.pairwise_cons.1 hU
    have ih' := ih hpU.2 (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    have hu := hv u (by simp)
    have hsplit : alg2_bitPos (u :: U) = alg2_bitPos [u] ∪ alg2_bitPos U := by
      ext i
      simp [alg2_bitPos, Finset.mem_union, Finset.mem_filter, and_or_left]
    have hdisj : Disjoint (alg2_bitPos [u]) (alg2_bitPos U) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      simp only [alg2_bitPos, Finset.mem_filter, Finset.mem_range, List.mem_singleton,
        exists_eq_left] at hi hj
      obtain ⟨v, hv', hvi⟩ := hj.2
      have h0 := hpU.1 v hv'
      have hand : (u &&& v).testBit i = true := by
        rw [Nat.testBit_and]
        simp [hi.2, hvi]
      rw [h0, Nat.zero_testBit] at hand
      exact Bool.false_ne_true hand
    have htwo : 2 ≤ (alg2_bitPos [u]).card := by
      obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_bits hu.2
      have hmx : x ∈ alg2_bitPos [u] := by
        simp [alg2_bitPos, bit_lt hu.1 hx, hx]
      have hmy : y ∈ alg2_bitPos [u] := by
        simp [alg2_bitPos, bit_lt hu.1 hy, hy]
      have : 1 < (alg2_bitPos [u]).card := Finset.one_lt_card.2 ⟨x, hmx, y, hmy, hxy⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    simp only [List.length_cons]
    omega

/-- Untouched masks avoid the two positions `a` and `b`, so there are at most ten positions. -/
private theorem alg2_bitPos_card_le (a b : Fin 12) (hab : a.val ≠ b.val) (U : List ℕ)
    (hU : ∀ u ∈ U, u &&& (1 <<< a.val) = 0 ∧ u &&& (1 <<< b.val) = 0) :
    (alg2_bitPos U).card ≤ 10 := by
  have hmemb : b.val ∈ (Finset.range 12).erase a.val :=
    Finset.mem_erase.2 ⟨fun h => hab h.symm, Finset.mem_range.2 b.isLt⟩
  have hcard : (((Finset.range 12).erase a.val).erase b.val).card = 10 := by
    rw [Finset.card_erase_of_mem hmemb, Finset.card_erase_of_mem (Finset.mem_range.2 a.isLt),
      Finset.card_range]
  have hsub : alg2_bitPos U ⊆ ((Finset.range 12).erase a.val).erase b.val := by
    intro i hi
    simp only [alg2_bitPos, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hi12, u, hu, hui⟩ := hi
    have hna : i ≠ a.val := by
      intro h
      rw [h] at hui
      exact (and_singleton_ne_zero u a.val).2 hui (hU u hu).1
    have hnb : i ≠ b.val := by
      intro h
      rw [h] at hui
      exact (and_singleton_ne_zero u b.val).2 hui (hU u hu).2
    exact Finset.mem_erase.2 ⟨hnb, Finset.mem_erase.2 ⟨hna, Finset.mem_range.2 hi12⟩⟩
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- The untouched masks of a valid pairwise disjoint list are at most five in number. -/
private theorem alg2_untouched_le (a b : Fin 12) (hab : a.val ≠ b.val) (l : List ℕ)
    (hpair : l.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0))
    (hvalid : ∀ m ∈ l, m < 4096 ∧ m &&& (m - 1) ≠ 0) :
    (l.filter fun m => ((m &&& (1 <<< a.val) == 0) && (m &&& (1 <<< b.val) == 0))).length ≤ 5 := by
  have hU := alg2_count (l.filter fun m => ((m &&& (1 <<< a.val) == 0) &&
      (m &&& (1 <<< b.val) == 0)))
    (List.Pairwise.sublist (List.filter_sublist ..) hpair)
    (fun u hu => hvalid u (List.mem_of_mem_filter hu))
  have hand : ∀ u ∈ l.filter (fun m => ((m &&& (1 <<< a.val) == 0) && (m &&& (1 <<< b.val) == 0))),
      u &&& (1 <<< a.val) = 0 ∧ u &&& (1 <<< b.val) = 0 := by
    intro u hu
    have hp := (List.mem_filter.1 hu).2
    simpa [Bool.and_eq_true, beq_iff_eq] using hp
  have h2 := alg2_bitPos_card_le a b hab _ hand
  omega

/-- Merge the classes of two vertices without violating the disjoint-mask invariant. -/
theorem listToSetoid_mergePair {l : List ℕ} (hl : ValidMasks l) {a b : Fin 12} (hab : a ≠ b) :
    listToSetoid (mergePair (1 <<< a.val) (1 <<< b.val) l) =
      listToSetoid l ⊔ Setoid.block {a, b} ∧
    ValidMasks (mergePair (1 <<< a.val) (1 <<< b.val) l) := by
  have ha : (1 <<< a.val).testBit a.val = true := by simp
  have hb : (1 <<< b.val).testBit b.val = true := by simp
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  refine ⟨?_, ?_⟩
  · unfold mergePair
    rw [listToSetoid_mergePairGo a b [] l _ _ ha hb]
    have hset : maskBlock ((1 <<< a.val) ||| (1 <<< b.val)) = Setoid.block {a, b} := by
      unfold maskBlock
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.ext_iff]
      omega
    rw [hset]
    simp [listToSetoid]
  · obtain ⟨-, hvalid, hpair⟩ := hl
    have hgo := valid_mergePairGo a b hab' [] l (1 <<< a.val) (1 <<< b.val) List.Pairwise.nil
      (by simp) hpair (by simp) (fun _ _ => ⟨rfl, rfl⟩) (by simp) hvalid
      (one_shl_lt a) (one_shl_lt b) ha hb
    have hU := alg2_untouched_le a b hab' l hpair hvalid
    unfold ValidMasks mergePair
    refine ⟨?_, hgo.2, hgo.1⟩
    rw [length_mergePairGo]
    simp only [List.length_nil]
    omega

end MaskPartition
