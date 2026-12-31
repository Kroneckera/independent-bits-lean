/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.SourceSpace

/-!
# Arrows into the receivers are injective on the source space

Let `f` be an increasing map from the subsets of a finite set to the star `Mₖ`, and let `F i` and
`G i`, `i = 1, …, k`, be subspaces of a vector space over `ZMod 2`. Suppose that different `F i`
meet only in `0`, that different `G i` do, and that `F i` and `G i` do.

Statement in words (`eq_zero_of_isKernelVector`): let `c` be a function in the source space of a
profile. If `act arrowMatrix c` vanishes at all *receivers*, the triples whose first set has the
value `⊥` and whose third set has the value `⊤`, then `c = 0`.

For the proof, call such a function a *kernel vector* (`IsKernelVector`); its dual is a kernel
vector for the dual map. An arrow and its companion are two passes into the first set. This places
the values of `c` at many triples with the color `j` of the first set in `G j`
(`IsKernelVector.act_pass_one_zero_mem`). By duality they also lie in `F j`. In this way the colors
are removed one after the other, the largest first: if `j` is the largest color that is left, then
no source with the color `j` of the first set has three colors, so there are no such sources at all
(`IsKernelVector.eq_zero_of_fst`), and then `j` is not the color of the second or the third set
(`IsKernelVector.eq_zero_of_snd`, `IsKernelVector.eq_zero_of_thd`).
See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset

variable {k : ℕ} {C L : Type*} [DecidableEq C] [Fintype C] [AddCommGroup L] [Module (ZMod 2) L]
  {F G : Fin k → Submodule (ZMod 2) L} {f : Finset C → Mk k} {ν : C → ℕ} {c : Triple C → L}

/-- A function in the source space whose image under the arrows vanishes at the receivers. -/
structure IsKernelVector (F G : Fin k → Submodule (ZMod 2) L) (f : Finset C → Mk k) (ν : C → ℕ)
    (c : Triple C → L) : Prop where
  mem : c ∈ sourceSubspace F G f ν
  act_eq_zero : ∀ t, f t.1 = .bot → f t.2.2 = .top → act arrowMatrix c t = 0

namespace IsKernelVector

/-- The first set of a triple with a nonzero value has a color, the second set does not have the
value `⊤`, and the third set does not have the value `⊥`. -/
theorem values (hc : c ∈ sourceSubspace F G f ν) {s : Triple C} (hs : c s ≠ 0) :
    (∃ j, f s.1 = .atom j) ∧ f s.2.1 ≠ .top ∧ f s.2.2 ≠ .bot :=
  have ⟨j, h1, _, _, h2, h3, _⟩ := (mem_sourceSubspace.1 hc s hs).2.1
  ⟨⟨j, h1⟩, h2, h3⟩

/-- A nonzero value at a triple whose third set has the color `h` lies in `G h`. -/
theorem mem_of_thd (hc : c ∈ sourceSubspace F G f ν) {s : Triple C} (hs : c s ≠ 0) {h : Fin k}
    (hh : f s.2.2 = .atom h) : c s ∈ G h := by
  have := (mem_sourceSubspace.1 hc s hs).2.2.2
  rwa [hh] at this

/-! ### Duality -/

/-- **The dual of a kernel vector** is a kernel vector for the dual map. -/
theorem dual (hf : Monotone f) (hc : IsKernelVector F G f ν c) :
    IsKernelVector G F (dualMap f) (dualProfile ν) (act dualMatrix c) where
  mem := act_dualMatrix_mem_sourceSubspace hf hc.mem
  act_eq_zero t h1 h2 := by
    rw [dualMap_eq_bot_iff] at h1
    rw [dualMap_eq_top_iff] at h2
    rw [← act_mul, ← arrowMatrix_mul_dualArrowMatrix_mul_flipXZMatrix, act_mul, act_flipXZMatrix,
      act_mul]
    refine (Submodule.mem_bot (ZMod 2)).1 (act_mem fun s hs hcs => (hcs ?_).elim)
    obtain ⟨h3, h4⟩ := subset_of_dualArrowMatrix_ne_zero hs
    exact hc.act_eq_zero s ((le_bot_iff' _).1 (h2 ▸ hf h3)) ((top_le_iff' _).1 (h1 ▸ hf h4))

/-- A nonzero value of the dual comes from a nonzero value of the function. -/
theorem exists_of_dual_ne_zero {t : Triple C} (ht : act dualMatrix c t ≠ 0) :
    ∃ s, c s ≠ 0 ∧ s.1 = t.1ᶜ ∧ t.2.2ᶜ ⊆ s.2.1 ∧ s.2.2 ⊆ t.2.1ᶜ := by
  rw [act_dualMatrix] at ht
  obtain ⟨s, hs, hcs⟩ := exists_of_act_ne_zero ht
  obtain ⟨h1, h2, h3⟩ := subset_of_pass_one_two_ne_zero hs
  exact ⟨s, hcs, h1.symm, h2, h3⟩

/-- The values of a function lie in the subspaces that contain the values of its dual. -/
theorem mem_of_dual {s : Triple C} {W : Submodule (ZMod 2) L}
    (h : ∀ t, act dualMatrix c t ≠ 0 → t.1ᶜ = s.1 → s.2.1 ⊆ t.2.2ᶜ → t.2.1ᶜ ⊆ s.2.2 →
      act dualMatrix c t ∈ W) : c s ∈ W := by
  have hc : c = act (pass 1 2) (act (pass 1 2) c) := by
    rw [← act_mul, pass_mul_self (by decide), act_one]
  rw [hc]
  refine act_mem fun u hu hcu => ?_
  obtain ⟨h1, h2, h3⟩ := subset_of_pass_one_two_ne_zero hu
  have hd : act dualMatrix c (u.1ᶜ, u.2.2ᶜ, u.2.1ᶜ) = act (pass 1 2) c u := by
    simp [act_dualMatrix]
  rw [← hd] at hcu ⊢
  exact h _ hcu (by simp [h1]) (by simpa using h2) (by simpa using h3)

/-! ### Values at triples with a given color of the first set -/

/-- **The companion.** Let the set `Y` have the value `⊥`, or a color that is not the color of the
first set of any nonzero value of `c`. Then, after a pass from the second set to the first one, the
values at the triples with the second set `Y` and the color `j` of the first set lie in `G j`. -/
theorem act_pass_one_zero_mem (hf : Monotone f) (hc : IsKernelVector F G f ν c) {j : Fin k}
    {t : Triple C} (hY : f t.2.1 = .bot ∨ ∃ i, f t.2.1 = .atom i ∧ ∀ s, f s.1 = .atom i → c s = 0)
    (ht : f t.1 = .atom j) : act (pass 1 0) c t ∈ G j := by
  refine mem_of_act_pass_zero_mem (i := 2) (P := fun u => u.2.1 = t.2.1 ∧ f u.1 = .atom j)
    (fun s u hu hs hcs => ?_) (fun u ⟨hu, huj⟩ => ?_) t ⟨rfl, ht⟩
  · -- the property is inherited along passes from the third set to the first one
    obtain ⟨h1, h2, -⟩ := subset_of_pass_two_zero_ne_zero hs
    refine ⟨h2.symm.trans hu.1, eq_atom_of_le_atom (hu.2 ▸ hf h1) fun hbot => ?_⟩
    obtain ⟨r, hr, hcr⟩ := exists_of_act_ne_zero hcs
    obtain ⟨⟨a, ha⟩, -⟩ := values hc.mem hcr
    have := hf (subset_of_pass_one_zero_ne_zero hr).1
    rw [ha, hbot] at this
    exact nomatch (le_bot_iff' _).1 this
  · -- both passes together are an arrow and its companion
    rw [← act_mul, ← arrowMatrix_mul_companionMatrix, act_mul]
    refine act_mem fun v hv hcv => ?_
    obtain ⟨h1, h2⟩ := subset_of_companionMatrix_ne_zero hv
    -- the first set of `v` has the value `⊥`
    have hv1 : f v.1 = .bot := by
      have h1 := hf h1
      rw [hu] at h1
      rcases hY with hY | ⟨i, hY, hi⟩
      · exact (le_bot_iff' _).1 (hY ▸ h1)
      · by_contra hne
        obtain ⟨s, hs, hcs⟩ := exists_of_act_ne_zero hcv
        obtain ⟨⟨a, ha⟩, -⟩ := values hc.mem hcs
        have h3 := hf (subset_of_arrowMatrix_ne_zero hs).1
        rw [eq_atom_of_le_atom (hY ▸ h1) hne] at h3
        exact hcs (hi s (eq_atom_of_atom_le h3 (by simp [ha])))
    -- so the third set of `v` has the color `j`
    have hv2 : f v.2.2 = .atom j :=
      eq_atom_of_atom_le (huj ▸ hf h2) fun htop => hcv (hc.act_eq_zero v hv1 htop)
    exact act_mem fun s hs hcs => mem_of_thd hc.mem hcs (eq_atom_of_le_atom
      (hv2 ▸ hf (subset_of_arrowMatrix_ne_zero hs).2) (values hc.mem hcs).2.2)

/-- The values of `c` at a class of triples lie in `G j` if the first set of these triples has the
color `j`, their second set satisfies the condition of `act_pass_one_zero_mem`, and the class is
inherited along passes from the second set to the first one. -/
theorem mem_of_fst (hf : Monotone f) (hc : IsKernelVector F G f ν c) {j : Fin k}
    {P : Triple C → Prop} (hP : ∀ t, P t → f t.1 = .atom j ∧
      (f t.2.1 = .bot ∨ ∃ i, f t.2.1 = .atom i ∧ ∀ s, f s.1 = .atom i → c s = 0))
    (h : ∀ s t, P t → c s ≠ 0 → f s.1 = .atom j → t.2.1 ⊆ s.2.1 → t.2.2 = s.2.2 → P s)
    {t : Triple C} (ht : P t) : c t ∈ G j :=
  mem_of_act_pass_zero_mem (i := 1) (P := P) (fun s u hu hs hcs =>
    have ⟨h1, h2, h3⟩ := subset_of_pass_one_zero_ne_zero hs
    have ⟨⟨_, ha⟩, _⟩ := values hc.mem hcs
    h s u hu hcs (eq_atom_of_le_atom ((hP u hu).1 ▸ hf h1) (by simp [ha])) h2 h3)
    (fun u hu => hc.act_pass_one_zero_mem hf (hP u hu).2 (hP u hu).1) t ht

/-- If no nonzero value has the color `j` of the first set, a color of the second set and the
color `h` of the third set, then no nonzero value has the colors `j` and `h` of the first and the
third set. -/
theorem eq_zero_of_fst_of_thd (hG : Pairwise (Function.onFun Disjoint G)) (hf : Monotone f)
    (hc : IsKernelVector F G f ν c) {j h : Fin k}
    (hno : ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.2 = .atom h → f s.2.1 = .bot) (s : Triple C)
    (hj : f s.1 = .atom j) (hh : f s.2.2 = .atom h) : c s = 0 := by
  by_contra hs
  obtain ⟨j', hj', -, hne, -⟩ := (mem_sourceSubspace.1 hc.mem s hs).2.1
  have hjh : j ≠ h := by
    rintro rfl
    exact hne (hh.trans (hj.symm.trans hj'))
  refine hs (Submodule.disjoint_def.1 (hG hjh) _ ?_ (mem_of_thd hc.mem hs hh))
  exact hc.mem_of_fst hf
    (P := fun t => f t.1 = .atom j ∧ f t.2.1 = .bot ∧ f t.2.2 = .atom h)
    (fun t ht => ⟨ht.1, .inl ht.2.1⟩)
    (fun s t ht hcs hs1 _ hs3 => ⟨hs1, hno s hcs hs1 (hs3 ▸ ht.2.2), hs3 ▸ ht.2.2⟩)
    ⟨hj, hno s hs hj hh, hh⟩

/-! ### Removal of a color -/

/-- If no nonzero value with the color `j` of the first set has three colors, then the dual has the
same property. -/
theorem dual_eq_bot_or_eq_top (hf : Monotone f) {j : Fin k}
    (hno : ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.1 = .bot ∨ f s.2.2 = .top) (t : Triple C)
    (ht : act dualMatrix c t ≠ 0) (hj : dualMap f t.1 = .atom j) :
    dualMap f t.2.1 = .bot ∨ dualMap f t.2.2 = .top := by
  obtain ⟨s, hs, h1, h2, h3⟩ := exists_of_dual_ne_zero ht
  rw [dualMap_eq_atom_iff, ← h1] at hj
  rw [dualMap_eq_bot_iff, dualMap_eq_top_iff]
  rcases hno s hs hj with h | h
  · exact .inr ((le_bot_iff' _).1 (h ▸ hf h2))
  · exact .inl ((top_le_iff' _).1 (h ▸ hf h3))

/-- If no nonzero value with the color `j` of the first set has three colors, then the only nonzero
values with this color have the values `(⊥, ⊤)` of the second and the third set, and they lie in
`G j`. -/
theorem mem_of_no_three_colors (hF : Pairwise (Function.onFun Disjoint F)) (hf : Monotone f)
    (hc : IsKernelVector F G f ν c) {j : Fin k}
    (hno : ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.1 = .bot ∨ f s.2.2 = .top) (s : Triple C)
    (hs : c s ≠ 0) (hj : f s.1 = .atom j) : c s ∈ G j := by
  -- the third set of a nonzero value with the color `j` of the first set has the value `⊤`
  have key : ∀ {F G : Fin k → Submodule (ZMod 2) L} {f : Finset C → Mk k} {ν : C → ℕ}
      {c : Triple C → L}, Pairwise (Function.onFun Disjoint G) → Monotone f →
      IsKernelVector F G f ν c →
      (∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.1 = .bot ∨ f s.2.2 = .top) →
      ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.2 = .top := by
    intro F G f ν c hG hf hc hno s hs hj
    cases hZ : f s.2.2 with
    | bot => exact ((values hc.mem hs).2.2 hZ).elim
    | top => rfl
    | atom h =>
      exact (hs (hc.eq_zero_of_fst_of_thd hG hf (fun s hs hj hh =>
        (hno s hs hj).resolve_right (by simp [hh])) s hj hZ)).elim
  -- by duality the second set has the value `⊥`
  have hbot : ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.1 = .bot := by
    intro s hs hj
    by_contra hY
    refine hs ((Submodule.mem_bot (ZMod 2)).1 (mem_of_dual fun t ht h1 h2 _ => (hY ?_).elim))
    have h := key hF (monotone_dualMap hf) (hc.dual hf) (dual_eq_bot_or_eq_top hf hno) t ht
      (by rw [dualMap_eq_atom_iff, h1, hj])
    exact (le_bot_iff' _).1 (dualMap_eq_top_iff.1 h ▸ hf h2)
  exact hc.mem_of_fst hf (P := fun t => f t.1 = .atom j ∧ f t.2.1 = .bot)
    (fun t ht => ⟨ht.1, .inl ht.2⟩) (fun s _ _ hcs hs1 _ _ => ⟨hs1, hbot s hcs hs1⟩)
    ⟨hj, hbot s hs hj⟩

/-- **The color of the first set**: if no nonzero value with the color `j` of the first set has
three colors, then no nonzero value has the color `j` of the first set. -/
theorem eq_zero_of_fst (hF : Pairwise (Function.onFun Disjoint F))
    (hG : Pairwise (Function.onFun Disjoint G)) (hFG : ∀ i, Disjoint (F i) (G i))
    (hf : Monotone f) (hc : IsKernelVector F G f ν c) {j : Fin k}
    (hno : ∀ s, c s ≠ 0 → f s.1 = .atom j → f s.2.1 = .bot ∨ f s.2.2 = .top) (s : Triple C)
    (hj : f s.1 = .atom j) : c s = 0 := by
  by_contra hs
  refine hs (Submodule.disjoint_def.1 (hFG j) _ (mem_of_dual fun t ht h1 _ _ => ?_)
    (hc.mem_of_no_three_colors hF hf hno s hs hj))
  exact (hc.dual hf).mem_of_no_three_colors hG (monotone_dualMap hf)
    (dual_eq_bot_or_eq_top hf hno) t ht (by rw [dualMap_eq_atom_iff, h1, hj])

/-- If the color `i` is not a color of the first set, then the third set of a nonzero value with
the color `i` of the second set has the value `⊤`. -/
theorem thd_eq_top_of_snd (hG : Pairwise (Function.onFun Disjoint G)) (hf : Monotone f)
    (hc : IsKernelVector F G f ν c) {i : Fin k} (h0 : ∀ s, f s.1 = .atom i → c s = 0)
    (s : Triple C) (hs : c s ≠ 0) (hi : f s.2.1 = .atom i) : f s.2.2 = .top := by
  cases hh : f s.2.2 with
  | bot => exact ((values hc.mem hs).2.2 hh).elim
  | top => rfl
  | atom h =>
    obtain ⟨j, hj, -, hne, -⟩ := (mem_sourceSubspace.1 hc.mem s hs).2.1
    have hjh : j ≠ h := by
      rintro rfl
      exact hne hh
    refine (hs (Submodule.disjoint_def.1 (hG hjh) _ ?_ (mem_of_thd hc.mem hs hh))).elim
    exact hc.mem_of_fst hf (P := fun t => f t.1 = .atom j ∧ f t.2.1 = .atom i)
      (fun t ht => ⟨ht.1, .inr ⟨i, ht.2, h0⟩⟩)
      (fun s t ht hcs hs1 hs2 _ =>
        ⟨hs1, eq_atom_of_atom_le (ht.2 ▸ hf hs2) (values hc.mem hcs).2.1⟩) ⟨hj, hi⟩

/-- If the color `i` is not a color of the first set, then the same holds for the dual. -/
theorem dual_eq_zero_of_fst {i : Fin k} (h0 : ∀ s, f s.1 = .atom i → c s = 0) (t : Triple C)
    (ht : dualMap f t.1 = .atom i) : act dualMatrix c t = 0 := by
  by_contra h
  obtain ⟨s, hs, h1, -⟩ := exists_of_dual_ne_zero h
  exact hs (h0 s (by rw [h1, dualMap_eq_atom_iff.1 ht]))

/-- **The color of the third set**: if the color `i` is not a color of the first set of a nonzero
value, then it is not a color of the third set. -/
theorem eq_zero_of_thd (hF : Pairwise (Function.onFun Disjoint F))
    (hG : Pairwise (Function.onFun Disjoint G)) (hf : Monotone f)
    (hc : IsKernelVector F G f ν c) {i : Fin k} (h0 : ∀ s, f s.1 = .atom i → c s = 0)
    (s : Triple C) (hi : f s.2.2 = .atom i) : c s = 0 := by
  by_contra hs
  obtain ⟨⟨j, hj⟩, -⟩ := values hc.mem hs
  refine hs (hc.eq_zero_of_fst_of_thd hG hf (fun s hs _ hi => ?_) s hj hi)
  by_contra hY
  refine hs ((Submodule.mem_bot (ZMod 2)).1 (mem_of_dual fun t ht _ h2 h3 => (hY ?_).elim))
  have h := (hc.dual hf).thd_eq_top_of_snd hF (monotone_dualMap hf) (dual_eq_zero_of_fst h0) t ht
    (dualMap_eq_atom_iff.2 (eq_atom_of_le_atom (hi ▸ hf h3) fun hbot =>
      (values (hc.dual hf).mem ht).2.1 (dualMap_eq_top_iff.2 hbot)))
  exact (le_bot_iff' _).1 (dualMap_eq_top_iff.1 h ▸ hf h2)

/-- **The color of the second set**: if the color `i` is not a color of the first set of a nonzero
value, then it is not a color of the second set. -/
theorem eq_zero_of_snd (hF : Pairwise (Function.onFun Disjoint F))
    (hG : Pairwise (Function.onFun Disjoint G)) (hf : Monotone f)
    (hc : IsKernelVector F G f ν c) {i : Fin k} (h0 : ∀ s, f s.1 = .atom i → c s = 0)
    (s : Triple C) (hi : f s.2.1 = .atom i) : c s = 0 := by
  refine (Submodule.mem_bot (ZMod 2)).1 (mem_of_dual fun t ht _ h2 _ => (ht ?_).elim)
  exact (hc.dual hf).eq_zero_of_thd hG hF (monotone_dualMap hf) (dual_eq_zero_of_fst h0) t
    (dualMap_eq_atom_iff.2 (eq_atom_of_atom_le (hi ▸ hf h2) fun htop =>
      (values (hc.dual hf).mem ht).2.2 (dualMap_eq_bot_iff.2 htop)))

end IsKernelVector

/-- **Injectivity on the source space**: a function in the source space whose image under the arrows
vanishes at the receivers is zero. -/
theorem eq_zero_of_isKernelVector (hF : Pairwise (Function.onFun Disjoint F))
    (hG : Pairwise (Function.onFun Disjoint G)) (hFG : ∀ i, Disjoint (F i) (G i))
    (hf : Monotone f) (hc : IsKernelVector F G f ν c) : c = 0 := by
  -- the color `j` does not occur, by induction from the largest color to the smallest one
  have key : ∀ j : Fin k, (∀ s, f s.1 = .atom j → c s = 0) ∧ (∀ s, f s.2.1 = .atom j → c s = 0) ∧
      ∀ s, f s.2.2 = .atom j → c s = 0 := by
    intro j
    induction j using WellFoundedGT.induction with
    | _ j ih =>
      have h0 : ∀ s, f s.1 = .atom j → c s = 0 :=
        hc.eq_zero_of_fst hF hG hFG hf fun s hs hj => by
          obtain ⟨j', hj', -, -, htop, hbot, h⟩ := (mem_sourceSubspace.1 hc.mem s hs).2.1
          obtain rfl : j = j' := Mk.atom.inj (hj.symm.trans hj')
          cases hY : f s.2.1 with
          | bot => exact .inl rfl
          | top => exact (htop hY).elim
          | atom i =>
            cases hZ : f s.2.2 with
            | bot => exact (hbot hZ).elim
            | top => exact .inr rfl
            | atom h' =>
              rcases (h i h' hY hZ).2 with hlt | hlt
              · exact (hs ((ih i hlt).2.1 s hY)).elim
              · exact (hs ((ih h' hlt).2.2 s hZ)).elim
      exact ⟨h0, hc.eq_zero_of_snd hF hG hf h0, hc.eq_zero_of_thd hF hG hf h0⟩
  funext s
  by_contra hs
  obtain ⟨⟨j, hj⟩, -⟩ := IsKernelVector.values hc.mem hs
  exact hs ((key j).1 s hj)

end PosetLaws.Mk
