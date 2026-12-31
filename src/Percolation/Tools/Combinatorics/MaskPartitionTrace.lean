/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Combinatorics.MaskPartition

/-!
# Restriction of a packed partition

Masking the blocks preserves the induced relation on the retained points.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace MaskPartition

/-- Membership in `restrictGo`: a mask of `acc`, or the restriction of a mask of `l` having at
least two bits. -/
private theorem mem_restrictGo (keep x : ℕ) : ∀ (l acc : List ℕ),
    x ∈ restrictGo keep acc l ↔
      x ∈ acc ∨ ∃ m ∈ l, x = m &&& keep ∧ (x &&& (x - 1)) ≠ 0 := by
  intro l
  induction l with
  | nil =>
    intro acc
    simp [restrictGo]
  | cons m ms ih =>
    intro acc
    simp only [restrictGo]
    split_ifs with h
    · have hP : ¬(x = m &&& keep ∧ (x &&& (x - 1)) ≠ 0) := by
        rintro ⟨rfl, hne⟩
        exact hne (beq_iff_eq.1 h)
      rw [ih acc]
      constructor
      · rintro (h1 | ⟨n, hn, hP'⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_cons_of_mem m hn, hP'⟩
      · rintro (h1 | ⟨n, hn, hP'⟩)
        · exact Or.inl h1
        · rcases List.mem_cons.1 hn with rfl | hn'
          · exact absurd hP' hP
          · exact Or.inr ⟨n, hn', hP'⟩
    · have hP : (x = m &&& keep ∧ (x &&& (x - 1)) ≠ 0) ↔ x = m &&& keep := by
        constructor
        · exact fun h' => h'.1
        · intro h'
          refine ⟨h', ?_⟩
          rw [h']
          intro e
          exact h (beq_iff_eq.2 e)
      rw [ih, mem_insertMask]
      constructor
      · rintro ((h1 | h1) | ⟨n, hn, hP'⟩)
        · exact Or.inr ⟨m, List.mem_cons_self, hP.2 h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n, List.mem_cons_of_mem m hn, hP'⟩
      · rintro (h1 | ⟨n, hn, hP'⟩)
        · exact Or.inl (Or.inr h1)
        · rcases List.mem_cons.1 hn with rfl | hn'
          · exact Or.inl (Or.inl (hP.1 hP'))
          · exact Or.inr ⟨n, hn', hP'⟩

/-- Restriction adds at most one mask for each input mask. -/
private theorem length_restrictGo (keep : ℕ) :
    ∀ (l acc : List ℕ), (restrictGo keep acc l).length ≤ acc.length + l.length := by
  intro l
  induction l with
  | nil =>
    intro acc
    simp [restrictGo]
  | cons m ms ih =>
    intro acc
    simp only [restrictGo]
    split_ifs with h
    · have := ih acc
      simp only [List.length_cons]
      omega
    · have := ih (insertMask (m &&& keep) acc)
      rw [length_insertMask] at this
      simp only [List.length_cons]
      omega

/-- The restricted mask `m &&& keep` stays disjoint from a mask disjoint from `m`. -/
private theorem and_keep (m keep a : ℕ) (h : m &&& a = 0) :
    (m &&& keep) &&& a = 0 := by
  rw [Nat.and_assoc, Nat.and_comm keep a, ← Nat.and_assoc, h, Nat.zero_and]

/-- Restriction keeps a pairwise disjoint list pairwise disjoint, when the accumulated masks are
disjoint from the remaining input. -/
private theorem pairwise_restrictGo (keep : ℕ) :
    ∀ (l acc : List ℕ), l.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) →
      acc.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) →
      (∀ a ∈ acc, ∀ m ∈ l, a &&& m = 0) →
      (restrictGo keep acc l).Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) := by
  intro l
  induction l with
  | nil =>
    intro acc _ hacc _
    simpa [restrictGo] using hacc
  | cons m ms ih =>
    intro acc hl hacc hdisj
    obtain ⟨hm, hms⟩ := List.pairwise_cons.1 hl
    simp only [restrictGo]
    split_ifs with h
    · exact ih acc hms hacc fun a ha n hn => hdisj a ha n (List.mem_cons_of_mem m hn)
    · refine ih (insertMask (m &&& keep) acc) hms
        (pairwise_insertMask (m := m &&& keep) hacc fun a ha =>
          and_keep m keep a ((Nat.and_comm m a).trans (hdisj a ha m List.mem_cons_self)))
        ?_
      intro a ha n hn
      rcases (mem_insertMask _ acc a).1 ha with rfl | ha'
      · exact and_keep m keep n (hm n hn)
      · exact hdisj a ha' n (List.mem_cons_of_mem m hn)

/-- The restriction of a valid list of masks is valid. -/
private theorem validMasks_restrictGo (keep : ℕ) {l : List ℕ} (hl : ValidMasks l) :
    ValidMasks (restrictGo keep [] l) := by
  unfold ValidMasks at hl ⊢
  obtain ⟨hlen, hmask, hpair⟩ := hl
  refine ⟨?_, ?_, ?_⟩
  · have h := length_restrictGo keep l []
    simp only [List.length_nil, Nat.zero_add] at h
    omega
  · intro m hm
    rcases (mem_restrictGo keep m l []).1 hm with h | ⟨n, hn, rfl, hne⟩
    · simp at h
    · exact ⟨lt_of_le_of_lt Nat.and_le_left (hmask n hn).1, hne⟩
  · exact pairwise_restrictGo keep l [] hpair List.Pairwise.nil (by simp)

/-- Every mask of a restriction lies inside `keep`. -/
private theorem and_keep_of_mem (keep : ℕ) {l : List ℕ} {m : ℕ}
    (hm : m ∈ restrictGo keep [] l) : m &&& keep = m := by
  rcases (mem_restrictGo keep m l []).1 hm with h | ⟨n, -, rfl, -⟩
  · simp at h
  · rw [Nat.and_assoc, Nat.and_self]

/-- Two disjoint masks have no common set bit. -/
private theorem bit_disjoint {m n i : ℕ} (h : m &&& n = 0) (hm : m.testBit i = true)
    (hn : n.testBit i = true) : False := by
  have h' := congrArg (fun k => Nat.testBit k i) h
  simp [Nat.testBit_and, hm, hn] at h'

/-- For pairwise disjoint masks, `listToSetoid` relates two points exactly when they are equal
or lie in a common mask. -/
private theorem listToSetoid_iff (L : List ℕ) :
    L.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) → ∀ a b : Fin 12,
      (listToSetoid L a b ↔
        a = b ∨ ∃ m ∈ L, m.testBit a.val = true ∧ m.testBit b.val = true) := by
  induction L with
  | nil =>
    intro _ a b
    rw [listToSetoid.eq_1]
    simp
  | cons m L ih =>
    intro hL a b
    obtain ⟨hm, hLp⟩ := List.pairwise_cons.1 hL
    have hS : ∀ s : Fin 12, m.testBit s.val = true → (listToSetoid L a s ↔ a = s) := by
      intro s hs
      rw [ih hLp a s]
      constructor
      · rintro (h | ⟨n, hn, h1, h2⟩)
        · exact h
        · exact (bit_disjoint (hm n hn) hs h2).elim
      · intro h
        exact Or.inl h
    have hT : ∀ t : Fin 12, m.testBit t.val = true → (listToSetoid L t b ↔ t = b) := by
      intro t ht
      rw [ih hLp t b]
      constructor
      · rintro (h | ⟨n, hn, h1, h2⟩)
        · exact h
        · exact (bit_disjoint (hm n hn) ht h1).elim
      · intro h
        exact Or.inl h
    have hA : (∃ s : Fin 12, m.testBit s.val = true ∧ listToSetoid L a s) ↔
        m.testBit a.val = true := by
      constructor
      · rintro ⟨s, hs, has⟩
        rw [(hS s hs).1 has]
        exact hs
      · intro hb
        exact ⟨a, hb, (ih hLp a a).2 (Or.inl rfl)⟩
    have hB : (∃ t : Fin 12, m.testBit t.val = true ∧ listToSetoid L t b) ↔
        m.testBit b.val = true := by
      constructor
      · rintro ⟨t, ht, htb⟩
        rw [← (hT t ht).1 htb]
        exact ht
      · intro hb
        exact ⟨b, hb, (ih hLp b b).2 (Or.inl rfl)⟩
    rw [listToSetoid.eq_2, maskBlock, sup_comm, Setoid.sup_block_iff, ih hLp a b]
    simp only [Set.mem_ofPred_eq]
    rw [hA, hB]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)

/-- On the points of `keep`, the restricted partition agrees with the original one. -/
private theorem restrictGo_rel_iff (keep : ℕ) {l : List ℕ}
    (hl : l.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0)) (x y : Fin 12)
    (hx : keep.testBit x.val = true) (hy : keep.testBit y.val = true) :
    listToSetoid (restrictGo keep [] l) x y ↔ listToSetoid l x y := by
  have hp := pairwise_restrictGo keep l [] hl List.Pairwise.nil (by simp)
  rw [listToSetoid_iff _ hp x y, listToSetoid_iff _ hl x y]
  by_cases hxy : x = y
  · simp [hxy]
  · have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    simp only [hxy, false_or]
    constructor
    · rintro ⟨m, hm, hbx, hby⟩
      rcases (mem_restrictGo keep m l []).1 hm with h | ⟨n, hn, rfl, -⟩
      · simp at h
      · exact ⟨n, hn, by simpa [Nat.testBit_and, hx] using hbx,
          by simpa [Nat.testBit_and, hy] using hby⟩
    · rintro ⟨n, hn, hbx, hby⟩
      have hbx' : (n &&& keep).testBit x.val = true := by simp [Nat.testBit_and, hbx, hx]
      have hby' : (n &&& keep).testBit y.val = true := by simp [Nat.testBit_and, hby, hy]
      have hnz : (n &&& keep) &&& ((n &&& keep) - 1) ≠ 0 :=
        and_sub_one_ne_zero_of_two_bits hne hbx' hby'
      exact ⟨n &&& keep, (mem_restrictGo keep (n &&& keep) l []).2
        (Or.inr ⟨n, hn, rfl, hnz⟩), hbx', hby'⟩

/-- Restriction preserves validity and gives the correct trace on the retained vertices. -/
theorem comap_codeToSetoid_restrictCode {l : List ℕ} (hl : ValidMasks l) (keep : ℕ) :
    (codeToSetoid (restrictCode keep l)).comap (Subtype.val : {v : Fin 12 // keep.testBit v.val} →
        Fin 12) =
      (listToSetoid l).comap Subtype.val ∧
    ValidMasks (unpack (restrictCode keep l)) ∧
    ∀ m ∈ unpack (restrictCode keep l), (m &&& keep) = m := by
  have hout := validMasks_restrictGo keep hl
  have hu : unpack (restrictCode keep l) = restrictGo keep [] l := by
    rw [restrictCode, unpack_pack hout]
  have hc : codeToSetoid (restrictCode keep l) = listToSetoid (restrictGo keep [] l) := by
    unfold codeToSetoid
    rw [hu]
  have hpair : l.Pairwise (fun m₁ m₂ => m₁ &&& m₂ = 0) := by
    unfold ValidMasks at hl
    exact hl.2.2
  refine ⟨?_, (by rw [hu]; exact hout), fun m hm => ?_⟩
  · rw [hc]
    refine Setoid.ext fun a b => ?_
    simp only [Setoid.comap_rel]
    exact restrictGo_rel_iff keep hpair a.val b.val a.property b.property
  · rw [hu] at hm
    exact and_keep_of_mem keep hm

end MaskPartition
