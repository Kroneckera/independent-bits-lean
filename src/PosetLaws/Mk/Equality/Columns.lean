/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.FourEvents
public import PosetLaws.Mk.Equality.Singleton

/-!
# Rows and columns at a minterm

Let `X` be a minterm of the color `i` of an increasing map with the two-sided cubic bounds, and let
`U` be a minimal set that leads from `X` to the top. The elements `d ∈ X` are the *rows*, the sets
`U` the *columns*. In the row `d` the column `U` has a color `j ≠ i`: this is the value of the map
at `X \ {d} ∪ U`, and `U` is a minimal set that leads from `X \ {d}` to a color
(`CubicBounds.exists_column_color`).

If two columns have different colors in one row, then each of them has the same color in all rows
(`CubicBounds.column_eq`). Indeed, the two columns are disjoint, because the map on the words above
`X \ {d}` has disjoint minterms of different colors. Remove one element from each column and the two
rows from `X`, and apply the rigidity on four coordinates.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}
  {X U V : Finset ι} {i : Fin k}

/-- A **column** at `X`: a minimal set that leads from `X` to the top. -/
def IsColumn (f : (ι → Bool) → Mk k) (X U : Finset ι) : Prop :=
  Minimal (fun W => f (onesPoint (X ∪ W)) = .top) U

omit [Fintype ι] in
/-- A proper subset of a column does not lead to the top. -/
theorem IsColumn.ne_top (hU : IsColumn f X U) {W : Finset ι} (hW : W ⊂ U) :
    f (onesPoint (X ∪ W)) ≠ .top :=
  hU.not_prop_of_lt hW

omit [Fintype ι] in
/-- Every set that leads from `X` to the top contains a column. -/
theorem exists_isColumn_subset {W : Finset ι} (hW : f (onesPoint (X ∪ W)) = .top) :
    ∃ U ⊆ W, IsColumn f X U :=
  exists_minimal_le_of_wellFoundedLT _ W hW

omit [Fintype ι] in
/-- A column at `X` is disjoint from `X`. -/
theorem IsColumn.disjoint (hU : IsColumn f X U) : Disjoint X U := by
  refine disjoint_left.2 fun a haX haU => hU.ne_top (erase_ssubset haU) ?_
  have h : X ∪ U.erase a = X ∪ U := subset_antisymm (union_subset_union_right (erase_subset a U)) <|
    union_subset subset_union_left fun g hg => by by_cases hga : g = a <;> simp [hga, haX, hg]
  rw [h]
  exact hU.prop

omit [Fintype ι] in
/-- A column at a set below the top is not empty. -/
theorem IsColumn.nonempty (hU : IsColumn f X U) (hX : f (onesPoint X) ≠ .top) : U.Nonempty := by
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  exact hX (by simpa [h0] using hU.prop)

/-- **The color of a column in a row.** Let `X` have the color `i`, let `X` without `d` be at the
bottom, and let `U` be a minimal set that leads from `X` to the top. Then `U` leads from `X`
without `d` to a color other than `i`, and is minimal with this property. -/
theorem CubicBounds.exists_column_color (hf : Monotone f) (h : CubicBounds f) {d : ι}
    (hd : d ∈ X) (hXd : f (onesPoint (X.erase d)) = .bot) (hXi : f (onesPoint X) = .atom i)
    (hU : IsColumn f X U) :
    ∃ j ≠ i, f (onesPoint (X.erase d ∪ U)) = .atom j ∧
      ∀ W ⊂ U, f (onesPoint (X.erase d ∪ W)) = .bot := by
  -- a set `Z` below the top with a color other than `i` is the union of `X \ {d}` and `U`
  obtain ⟨Z, j, hji, hXZ, hZU, hZ⟩ : ∃ Z, ∃ j ≠ i,
      X.erase d ⊆ Z ∧ Z ⊆ X ∪ U ∧ f (onesPoint Z) = .atom j := by
    obtain ⟨Z, Z', j, j', hj, h1, h2, h1', h2', hZ, hZ'⟩ :=
      h.exists_two_colors ((erase_subset d X).trans subset_union_left) hXd hU.prop
    by_cases hji : j = i
    · exact ⟨Z', j', fun hj' => hj (hji.trans hj'.symm), h1', h2', hZ'⟩
    · exact ⟨Z, j, hji, h1, h2, hZ⟩
  have hdZ : d ∉ Z := fun hdZ => hji ((atom_le_atom_iff i j).1 (hXi ▸ hZ ▸
    hf (monotone_onesPoint (insert_erase hd ▸ insert_subset hdZ hXZ)))).symm
  have hZX : Z ⊆ X.erase d ∪ (U ∩ Z) := fun a ha => (mem_union.1 (hZU ha)).elim
    (fun haX => mem_union_left _ (mem_erase.2 ⟨fun had => hdZ (had ▸ ha), haX⟩))
    fun haU => mem_union_right _ (mem_inter.2 ⟨haU, ha⟩)
  have hUZ : U ∩ Z = U := inter_subset_left.eq_or_ssubset.resolve_right fun hlt =>
    hU.ne_top hlt (eq_top_of_atom_of_atom hf hXi hZ hji.symm subset_union_left
      (hZX.trans (union_subset_union_left (erase_subset d X))))
  have hZeq : Z = X.erase d ∪ U :=
    subset_antisymm (hUZ ▸ hZX) (union_subset hXZ (inter_eq_left.1 hUZ))
  rw [hZeq] at hZ
  refine ⟨j, hji, hZ, fun W hW => ?_⟩
  refine ((le_atom_iff _ j).1 (hZ ▸ hf (monotone_onesPoint
    (union_subset_union_right hW.subset)))).resolve_right fun hWj => hU.ne_top hW ?_
  exact eq_top_of_atom_of_atom hf hXi hWj hji.symm subset_union_left
    (union_subset_union_left (erase_subset d X))

/-- **Two columns without one element each.** If the columns `U` and `V` have different colors in
one row, and one element is removed from each of them, then together they do not lead from `X` to
the top. -/
theorem CubicBounds.union_erase_eq_atom (hf : Monotone f) (h : CubicBounds f) (hX : IsMinterm f X)
    (hXi : f (onesPoint X) = .atom i)
    (hU : IsColumn f X U)
    (hV : IsColumn f X V) {d a b : ι} (hd : d ∈ X) (ha : a ∈ U)
    (hb : b ∈ V) (hsep : f (onesPoint (X.erase d ∪ U)) ≠ f (onesPoint (X.erase d ∪ V))) :
    f (onesPoint (X ∪ (U.erase a ∪ V.erase b))) = .atom i := by
  refine ((atom_le_iff i _).1 (hXi ▸ hf (monotone_onesPoint subset_union_left))).resolve_right
    fun htop => ?_
  have hXd := hX.eq_bot (erase_ssubset hd)
  have hXi' : f (onesPoint (insert d (X.erase d))) = .atom i := by rwa [insert_erase hd]
  -- a third column `W` inside the two is disjoint from one of them, so contained in the other
  obtain ⟨W, hWUV, hW⟩ := exists_isColumn_subset htop
  obtain ⟨u, -, hu, hu'⟩ := h.exists_column_color hf hd hXd hXi hU
  obtain ⟨v, -, hv, hv'⟩ := h.exists_column_color hf hd hXd hXi hV
  obtain ⟨w, -, hw, hw'⟩ := h.exists_column_color hf hd hXd hXi hW
  have huv : u ≠ v := fun huv => hsep (by rw [hu, hv, huv])
  by_cases hwu : w = u
  · have hWV := (h.disjoint_above hf hXd hXi' (hwu ▸ huv) hw hv hw' hv').mono_right
      (erase_subset b V)
    exact hU.ne_top ((hWV.left_le_of_le_sup_right hWUV).trans_ssubset (erase_ssubset ha)) hW.prop
  · have hWU := (h.disjoint_above hf hXd hXi' hwu hw hu hw' hu').mono_right (erase_subset a U)
    exact hV.ne_top ((hWU.left_le_of_le_sup_left hWUV).trans_ssubset (erase_ssubset hb)) hW.prop

/-- **Two columns without one element each, in one row.** If a set `W` is contained in the union of
two columns and leads from `X` to the color `i`, then in every row it leads to the bottom. -/
theorem CubicBounds.row_eq_bot (hf : Monotone f) (h : CubicBounds f) (hX : IsMinterm f X)
    (hXi : f (onesPoint X) = .atom i)
    (hU : IsColumn f X U)
    (hV : IsColumn f X V) {W : Finset ι} (hW : W ⊆ U ∪ V)
    (hWi : f (onesPoint (X ∪ W)) = .atom i) {d : ι} (hd : d ∈ X) :
    f (onesPoint (X.erase d ∪ W)) = .bot := by
  by_contra hne
  have hXd := hX.eq_bot (erase_ssubset hd)
  have hXi' : f (onesPoint (insert d (X.erase d))) = .atom i := by rwa [insert_erase hd]
  -- a minimal set inside `W` with a color has the color `i`, so it is disjoint from both columns
  obtain ⟨W', hWW', hW'⟩ := exists_minimal_le_of_wellFoundedLT
    (fun W => f (onesPoint (X.erase d ∪ W)) ≠ .bot) W hne
  have hWi' : f (onesPoint (X.erase d ∪ W')) = .atom i :=
    ((le_atom_iff _ i).1 (hWi ▸ hf (monotone_onesPoint
      (union_subset_union (erase_subset d X) hWW')))).resolve_left hW'.prop
  obtain ⟨u, hui, hu, hu'⟩ := h.exists_column_color hf hd hXd hXi hU
  obtain ⟨v, hvi, hv, hv'⟩ := h.exists_column_color hf hd hXd hXi hV
  have hm (V' : Finset ι) (hV' : V' ⊂ W') := not_not.1 (hW'.not_prop_of_lt hV')
  have h1 := h.disjoint_above hf hXd hXi' hui.symm hWi' hu hm hu'
  have h2 := h.disjoint_above hf hXd hXi' hvi.symm hWi' hv hm hv'
  have h0 : W' = ∅ := (disjoint_self_iff_empty W').1
    ((disjoint_union_right.2 ⟨h1, h2⟩).mono_right (hWW'.trans hW))
  rw [h0, union_empty, hXd] at hWi'
  exact nomatch hWi'

/-- **Two columns that differ in one row are constant.** Let `X` be a minterm, and let `U` and `V`
be minimal sets that lead from `X` to the top. If their colors differ in the row `d`, then `U` has
in every row `e` the same color as in the row `d`. -/
theorem CubicBounds.column_eq (hf : Monotone f) (h : CubicBounds f) (hX : IsMinterm f X)
    (hXi : f (onesPoint X) = .atom i)
    (hU : IsColumn f X U)
    (hV : IsColumn f X V) {d e : ι} (hd : d ∈ X) (he : e ∈ X)
    (hsep : f (onesPoint (X.erase d ∪ U)) ≠ f (onesPoint (X.erase d ∪ V))) :
    f (onesPoint (X.erase e ∪ U)) = f (onesPoint (X.erase d ∪ U)) := by
  by_cases hed : e = d
  · rw [hed]
  have hXd := hX.eq_bot (erase_ssubset hd)
  have hXe := hX.eq_bot (erase_ssubset he)
  obtain ⟨u, hui, hu, hu'⟩ := h.exists_column_color hf hd hXd hXi hU
  obtain ⟨v, hvi, hv, hv'⟩ := h.exists_column_color hf hd hXd hXi hV
  obtain ⟨x, hxi, hx, -⟩ := h.exists_column_color hf he hXe hXi hU
  obtain ⟨y, hyi, hy, -⟩ := h.exists_column_color hf he hXe hXi hV
  have huv : u ≠ v := fun huv => hsep (by rw [hu, hv, huv])
  have hUV : Disjoint U V :=
    h.disjoint_above hf hXd (by rwa [insert_erase hd]) huv hu hv hu' hv'
  -- one element of each column
  obtain ⟨a, ha⟩ := hU.nonempty (hXi.trans_ne (by simp))
  obtain ⟨b, hb⟩ := hV.nonempty (hXi.trans_ne (by simp))
  let W : Finset ι := U.erase a ∪ V.erase b
  have hi := h.union_erase_eq_atom hf hX hXi hU hV hd ha hb hsep
  have hbot {c : ι} (hc : c ∈ X) : f (onesPoint (X.erase c ∪ W)) = .bot :=
    h.row_eq_bot hf hX hXi hU hV (union_subset_union (erase_subset a U) (erase_subset b V)) hi hc
  -- the face above `T`
  let T : Finset ι := (X.erase d).erase e ∪ W
  have hTe : insert e T = X.erase d ∪ W := by
    rw [← insert_union, insert_erase (mem_erase.2 ⟨hed, he⟩)]
  have hTd : insert d T = X.erase e ∪ W := by
    rw [← insert_union, erase_right_comm, insert_erase (mem_erase.2 ⟨Ne.symm hed, hd⟩)]
  have hcol {c g : ι} {w : Fin k} {S V' : Finset ι} (hS : f (onesPoint S) = .bot)
      (hw : f (onesPoint (X.erase c ∪ V')) = .atom w) (hsub : X.erase c ∪ V' ⊆ insert g S) :
      f (onesPoint (insert g S)) = .atom w :=
    ((atom_le_iff w _).1 (hw ▸ hf (monotone_onesPoint hsub))).resolve_right (h.insert_ne_top hS g)
  have hdT : f (onesPoint (insert d T)) = .bot := hTd ▸ hbot he
  have heT : f (onesPoint (insert e T)) = .bot := hTe ▸ hbot hd
  have hsubU (Y : Finset ι) : Y ∪ U ⊆ insert a (Y ∪ W) :=
    union_subset (subset_union_left.trans (subset_insert _ _)) fun g hg => by
      by_cases hga : g = a <;> simp [W, hga, hg]
  have hsubV (Y : Finset ι) : Y ∪ V ⊆ insert b (Y ∪ W) :=
    union_subset (subset_union_left.trans (subset_insert _ _)) fun g hg => by
      by_cases hgb : g = b <;> simp [W, hgb, hg]
  have haX := disjoint_right.1 hU.disjoint ha
  have hbX := disjoint_right.1 hV.disjoint hb
  have haV := disjoint_left.1 hUV ha
  have hbU := disjoint_right.1 hUV hb
  have hrows := h.rows_eq hf (T := T) (d := d) (e := e) (a := a) (b := b) ?_ ?_ hdT heT
    (by rwa [hTe, ← insert_union, insert_erase hd])
    (hcol heT hu (hTe ▸ hsubU _)) (hcol heT hv (hTe ▸ hsubV _)) (hcol hdT hx (hTd ▸ hsubU _))
    (hcol hdT hy (hTd ▸ hsubV _)) hui hvi hxi hyi huv
  · rw [hx, hu, hrows.1]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hed, fun h => haX (h ▸ he), fun h => hbX (h ▸ he)⟩, ⟨fun h => haX (h ▸ hd),
      fun h => hbX (h ▸ hd)⟩, fun h => haV (h ▸ hb)⟩
  · have hXW (c : ι) (hc : c ∈ X) : c ∉ W := by
      simp [W, disjoint_left.1 hU.disjoint hc, disjoint_left.1 hV.disjoint hc]
    simp only [List.forall_mem_cons, T, mem_union, mem_erase, not_or]
    refine ⟨⟨by simp, hXW e he⟩, ⟨by simp, hXW d hd⟩, ⟨by simp [haX], ?_⟩, ⟨by simp [hbX], ?_⟩,
      by simp⟩
    · simp [W, haV]
    · simp [W, hbU]

end PosetLaws.Mk
