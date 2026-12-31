/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.SourceSpace

/-!
# Representatives with the values `⊥` and `⊤` of the second and the third set

Let `f` be an increasing map from the subsets of a finite set to the star `Mₖ`. The linear map
`basisMap f` on the functions of a triple consists of passes between the three sets and of two
projections, to the triples whose third set has the value `⊤` and to those whose second set has the
value `⊥`.

Statements in words:
* `basisMap f c` and `c` have the same image under the arrows at the receivers, the triples whose
  first set has the value `⊥` and whose third set has the value `⊤`
  (`act_arrowMatrix_basisMap`);
* `basisMap f c` vanishes outside of the triples whose second set has the value `⊥` and whose third
  set has the value `⊤`, and it has the profile of `c` (`exists_of_basisMap_ne_zero`);
* if `c` lies in the source space, then for every third set `Z` and every face the values of
  `basisMap f c` at the pairs of the face with the values `(⊤, ⊥)` of the first two sets form an
  element of `enlargedPairSubspace` (`basisMap_mem_enlargedPairSubspace`).

See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ} {C L : Type*} [DecidableEq C] [Fintype C] [AddCommGroup L] [Module (ZMod 2) L]
  {f : Finset C → Mk k} {c : Triple C → L}

/-- Two passes into the third set, the projection to the triples whose third set has the value `⊤`,
and the same passes again. -/
def topPart (f : Finset C → Mk k) : (Triple C → L) →ₗ[ZMod 2] Triple C → L :=
  act (pass 0 2 * pass 1 2) ∘ₗ projOn (fun s => f s.2.2 = .top) ∘ₗ act (pass 0 2 * pass 1 2)

/-- A pass from the second set to the first one, the projection to the triples whose second set has
the value `⊥`, and the same pass again. -/
def botPart (f : Finset C → Mk k) : (Triple C → L) →ₗ[ZMod 2] Triple C → L :=
  act (pass 1 0) ∘ₗ projOn (fun s => f s.2.1 = .bot) ∘ₗ act (pass 1 0)

/-- The representative of a function with the same image under the arrows at the receivers. -/
def basisMap (f : Finset C → Mk k) : (Triple C → L) →ₗ[ZMod 2] Triple C → L :=
  botPart f ∘ₗ topPart f

/-! ### The image under the arrows -/

/-- `topPart` does not change the image under the arrows where the third set has the value `⊤`. -/
theorem act_arrowMatrix_topPart (c : Triple C → L) {t : Triple C} (ht : f t.2.2 = .top) :
    act arrowMatrix (topPart f c) t = act arrowMatrix c t := by
  simp only [topPart, LinearMap.comp_apply]
  rw [← act_mul, pass_mul_pass_mul_arrowMatrix]
  trans act (pass 0 1) (act (pass 0 2 * pass 1 2) c) t
  · rw [act_apply, act_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : pass 0 1 s t = 0
    · simp [hs]
    · rw [pass_zero_one_apply] at hs
      simp [(ite_ne_right_iff.1 hs).1.2.2.2, ht]
  · rw [← act_mul, ← pass_mul_pass_mul_arrowMatrix, ← mul_assoc, pass_mul_pass_mul_self, one_mul]

/-- `botPart` does not change the image under the arrows where the first set has the value `⊥`. -/
theorem act_arrowMatrix_botPart (hf : Monotone f) (c : Triple C → L) {t : Triple C}
    (ht : f t.1 = .bot) : act arrowMatrix (botPart f c) t = act arrowMatrix c t := by
  simp only [botPart, LinearMap.comp_apply]
  rw [← act_mul]
  trans act (pass 1 0 * arrowMatrix) (act (pass 1 0) c) t
  · rw [act_apply, act_apply]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : (pass 1 0 * arrowMatrix : TripleMatrix C) s t = 0
    · simp [hs]
    · simp [(le_bot_iff' _).1 (ht ▸ hf (subset_of_pass_mul_arrowMatrix_ne_zero hs))]
  · rw [← act_mul, ← mul_assoc, pass_mul_self (by decide), one_mul]

/-- **The same image at the receivers**: `basisMap` does not change the image under the arrows. -/
theorem act_arrowMatrix_basisMap (hf : Monotone f) (c : Triple C → L) {t : Triple C}
    (h1 : f t.1 = .bot) (h2 : f t.2.2 = .top) :
    act arrowMatrix (basisMap f c) t = act arrowMatrix c t := by
  rw [basisMap, LinearMap.comp_apply, act_arrowMatrix_botPart hf _ h1, act_arrowMatrix_topPart c h2]

/-! ### Triples with a nonzero value -/

/-- A nonzero value of `topPart f c` comes from a nonzero value of `c` with larger first two
sets. -/
theorem exists_of_topPart_ne_zero (hf : Monotone f) {t : Triple C} (ht : topPart f c t ≠ 0) :
    f t.2.2 = .top ∧
      ∃ s, c s ≠ 0 ∧ multiplicity t = multiplicity s ∧ t.1 ⊆ s.1 ∧ t.2.1 ⊆ s.2.1 := by
  simp only [topPart, LinearMap.comp_apply] at ht
  obtain ⟨u, hu, hcu⟩ := exists_of_act_ne_zero ht
  obtain ⟨h1, h2, h3⟩ := subset_of_pass_mul_pass_ne_zero hu
  have hmult : ∀ {s t : Triple C}, (pass 0 2 * pass 1 2 : TripleMatrix C) s t ≠ 0 →
      multiplicity t = multiplicity s := fun {s t} h => by
    rw [Matrix.mul_apply] at h
    obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [multiplicity_eq_of_pass_ne_zero (right_ne_zero_of_mul hv),
      multiplicity_eq_of_pass_ne_zero (left_ne_zero_of_mul hv)]
  by_cases hfu : f u.2.2 = .top
  · rw [projOn_apply, ite_eq_left hfu] at hcu
    obtain ⟨s, hs, hcs⟩ := exists_of_act_ne_zero hcu
    obtain ⟨h4, h5, -⟩ := subset_of_pass_mul_pass_ne_zero hs
    exact ⟨(top_le_iff' _).1 (hfu ▸ hf h3), s, hcs, (hmult hu).trans (hmult hs), h1.trans h4,
      h2.trans h5⟩
  · simp [hfu] at hcu

/-- The value of `topPart f c` at `t` lies in a subspace that contains the values of `c` at the
triples whose first two sets contain those of `t`. -/
theorem topPart_mem {t : Triple C} {W : Submodule (ZMod 2) L}
    (h : ∀ s, c s ≠ 0 → t.1 ⊆ s.1 → t.2.1 ⊆ s.2.1 → c s ∈ W) : topPart f c t ∈ W := by
  simp only [topPart, LinearMap.comp_apply]
  refine act_mem fun u hu _ => ?_
  obtain ⟨h1, h2, -⟩ := subset_of_pass_mul_pass_ne_zero hu
  rw [projOn_apply]
  split_ifs
  · refine act_mem fun s hs hcs => ?_
    obtain ⟨h3, h4, -⟩ := subset_of_pass_mul_pass_ne_zero hs
    exact h s hcs (h1.trans h3) (h2.trans h4)
  · exact Submodule.zero_mem _

/-- **The support of the representative**: a nonzero value of `basisMap f c` is taken at a triple
with the profile of a nonzero value of `c`, whose second set has the value `⊥` and whose third set
has the value `⊤`. -/
theorem exists_of_basisMap_ne_zero (hf : Monotone f) {t : Triple C} (ht : basisMap f c t ≠ 0) :
    f t.2.1 = .bot ∧ f t.2.2 = .top ∧ ∃ s, c s ≠ 0 ∧ multiplicity t = multiplicity s := by
  simp only [basisMap, botPart, LinearMap.comp_apply] at ht
  obtain ⟨u, hu, hcu⟩ := exists_of_act_ne_zero ht
  obtain ⟨-, h2, h3⟩ := subset_of_pass_one_zero_ne_zero hu
  by_cases hfu : f u.2.1 = .bot
  · rw [projOn_apply, ite_eq_left hfu] at hcu
    obtain ⟨v, hv, hcv⟩ := exists_of_act_ne_zero hcu
    obtain ⟨htop, s, hcs, hs, -⟩ := exists_of_topPart_ne_zero hf hcv
    refine ⟨(le_bot_iff' _).1 (hfu ▸ hf h2), ?_, s, hcs, ?_⟩
    · rw [h3, (subset_of_pass_one_zero_ne_zero hv).2.2, htop]
    · rw [multiplicity_eq_of_pass_ne_zero hu, multiplicity_eq_of_pass_ne_zero hv, hs]
  · simp [hfu] at hcu

/-! ### Slices -/

/-- A pass from the second set to the first one, on the pairs of a face: the sum over the pairs with
a larger second set. -/
theorem act_pass_one_zero_face (c : Triple C → L) {D E m Z : Finset C} (hm : m ∈ Icc D E) :
    act (pass 1 0) c (faceCompl D E m, m, Z) =
      ∑ y ∈ Icc D E with m ⊆ y, c (faceCompl D E y, y, Z) := by
  have hDE : ∀ {x y : Finset C}, x ∩ y = faceCompl D E m ∩ m ∧ x ∪ y = faceCompl D E m ∪ m ↔
      y ∈ Icc D E ∧ x = faceCompl D E y := by
    intro x y
    obtain ⟨h1, h2⟩ := inter_eq_and_union_eq_iff.2 ⟨hm, rfl⟩
    rw [inter_comm (faceCompl D E m), union_comm (faceCompl D E m), h1, h2, inter_comm, union_comm,
      inter_eq_and_union_eq_iff]
  have h : ∀ s : Triple C, pass 1 0 s (faceCompl D E m, m, Z) =
      if ∃ y ∈ {y ∈ Icc D E | m ⊆ y}, (faceCompl D E y, y, Z) = s then 1 else 0 := fun s => by
    rw [pass_one_zero_apply]
    refine if_congr ?_ rfl rfl
    rw [← and_assoc, hDE]
    constructor
    · exact fun h => ⟨s.2.1, mem_filter.2 ⟨h.1.1, h.2.1⟩,
        Prod.ext h.1.2.symm (Prod.ext rfl h.2.2.symm)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨(mem_filter.1 hy).1, rfl⟩, (mem_filter.1 hy).2, rfl⟩
  simp only [act_apply, h, ← mem_image, ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter]
  exact sum_image fun y _ y' _ hy => congrArg (fun s : Triple C => s.2.1) hy

/-- The values of `botPart f c` at the pairs of a face with the values `(⊤, ⊥)` are the sum of the
products of the rows of the face with the values of `c`. -/
theorem botPart_face (c : Triple C → L) (D E Z : Finset C) :
    (fun m => if m ∈ pairReceivers f D E then botPart f c (faceCompl D E m, m, Z) else 0) =
      ∑ y ∈ Icc D E, pairGen f D E y (c (faceCompl D E y, y, Z)) := by
  funext m
  rw [Finset.sum_apply]
  simp only [pairGen_apply, pairRow]
  split_ifs with hm
  · have hmI := (mem_filter.1 hm).1
    simp only [botPart, LinearMap.comp_apply]
    rw [act_pass_one_zero_face _ hmI]
    calc ∑ b ∈ Icc D E with m ⊆ b,
          projOn (fun s => f s.2.1 = .bot) (act (pass 1 0) c) (faceCompl D E b, b, Z)
        = ∑ b ∈ Icc D E with m ⊆ b, ∑ y ∈ Icc D E,
            if f b = .bot ∧ b ⊆ y then c (faceCompl D E y, y, Z) else 0 := by
          refine sum_congr rfl fun b hb => ?_
          by_cases hfb : f b = .bot
          · simp only [projOn_apply, hfb, ite_true, true_and]
            rw [act_pass_one_zero_face _ (mem_filter.1 hb).1, sum_filter]
          · simp [hfb]
      _ = ∑ y ∈ Icc D E, (#{b ∈ Icc m y | f b = .bot} : ZMod 2) • c (faceCompl D E y, y, Z) := by
          rw [sum_comm]
          refine sum_congr rfl fun y hy => ?_
          rw [← sum_filter, sum_const, Nat.cast_smul_eq_nsmul]
          congr 2
          ext b
          simp only [mem_filter, mem_Icc] at hmI hy ⊢
          exact ⟨fun h => ⟨⟨h.1.2, h.2.2⟩, h.2.1⟩, fun h => ⟨⟨⟨hmI.1.trans h.1.1,
            h.1.2.trans hy.2⟩, h.1.1⟩, h.2, h.1.2⟩⟩
  · simp

variable {F G : Fin k → Submodule (ZMod 2) L} {ν : C → ℕ}

/-- **Slices of the representative**: for a function in the source space, every third set `Z` and
every face, the values of the representative at the pairs of the face with the values `(⊤, ⊥)` form
an element of `enlargedPairSubspace`. -/
theorem basisMap_mem_enlargedPairSubspace (hf : Monotone f) (hc : c ∈ sourceSubspace F G f ν)
    (D E Z : Finset C) :
    (fun m => if m ∈ pairReceivers f D E then basisMap f c (faceCompl D E m, m, Z) else 0) ∈
      enlargedPairSubspace F f D E := by
  simp only [basisMap, LinearMap.comp_apply]
  rw [botPart_face]
  refine Submodule.sum_mem _ fun y hy => ?_
  set v := topPart f c (faceCompl D E y, y, Z) with hv
  by_cases hv0 : v = 0
  · simp [hv0]
  rw [mem_sourceSubspace] at hc
  obtain ⟨-, s, hcs, -, h1, h2⟩ := exists_of_topPart_ne_zero hf (hv ▸ hv0)
  obtain ⟨j, hj, hYj, -, hY, -⟩ := (hc s hcs).2.1
  have hX : f (faceCompl D E y) ≤ .atom j := hj ▸ hf h1
  have hY' : f y ≠ .top := fun h => hY ((top_le_iff' _).1 (h ▸ hf h2))
  cases hfy : f y with
  | top => exact (hY' hfy).elim
  | bot =>
    -- the row of a set with the value `⊥` vanishes
    suffices h : pairGen f D E y v = 0 by simp [h]
    funext m
    rw [pairGen_apply, pairRow]
    split_ifs with hm
    · have hm := (mem_filter.1 hm).2.2
      rw [filter_true_of_mem fun b hb => (le_bot_iff' _).1 (hfy ▸ hf (mem_Icc.1 hb).2),
        natCast_card_Icc_finset, ite_eq_right, zero_smul, Pi.zero_apply]
      rintro rfl
      rw [hm] at hX
      exact nomatch (top_le_iff' _).1 hX
    · simp
  | atom i =>
    -- the second set of a source below the pair has the color `i` too
    have hs : ∀ s, c s ≠ 0 → y ⊆ s.2.1 → f s.2.1 = .atom i := fun s hs h => by
      obtain ⟨_, _, _, _, hY, _⟩ := (hc s hs).2.1
      exact eq_atom_of_atom_le (hfy ▸ hf h) hY
    have hvi : v ∈ colorSpace F (f y) := by
      rw [hfy]
      refine topPart_mem fun s hcs _ h => ?_
      have := (hc s hcs).2.2.1
      rwa [hs s hcs h] at this
    have hgen := Submodule.mem_map_of_mem (f := pairGen f D E y) hvi
    rcases (le_atom_iff _ _).1 hX with hX | hX
    · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem y
        (Submodule.mem_iSup_of_mem (mem_filter.2 ⟨hy, hX⟩) hgen))
    · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem
        (mem_filter.2 ⟨hy, atomLT_or_atomLT_iff.2 ⟨i, j, ?_, hfy, hX⟩⟩) hgen))
      rintro rfl
      exact hYj (hs s hcs h2)

end PosetLaws.Mk
