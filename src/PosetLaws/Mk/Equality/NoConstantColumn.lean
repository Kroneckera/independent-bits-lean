/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.MinimalTops

/-!
# Maps without a crossing pair

Let an increasing map `f` with the two-sided cubic bounds lead from the bottom to the top. If `f`
has no crossing pair, then its dual has one (`CubicBounds.exists_isCrossingPair_or_dual`). Indeed,
let `X` be the minterm of the color `i` that consists of the elements of a minimal top with a color
other than `i`, let `d ∈ X`, and let `Q` be a maximal set at the bottom that contains `X \ {d}`. One
more coordinate leads from `Q` to a color. The color `i` occurs for `d`, and some other color occurs
as well. A third color would give two columns at `X` with different colors in the row `d`. By
`CubicBounds.column_eq` they would have the same color in all rows, and `f` would have a crossing
pair. So exactly two colors occur, and the complement of `Q` is a minimal top of the dual map with
exactly two colors.

This gives the structure theorem `CubicBounds.isDisjointJoin_or_isDisjointMeet`.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- **A maximal bottom of two colors.** If there is no crossing pair, then there is a maximal set
`Q` at the bottom such that one more coordinate always leads to one of two colors, and both
occur. -/
theorem CubicBounds.exists_maximal_bot (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top)
    (hno : ∀ X Y i j, ¬IsCrossingPair f X Y i j) :
    ∃ Q i j, i ≠ j ∧ Maximal (fun S => f (onesPoint S) = .bot) Q ∧
      (∀ a ∉ Q, f (onesPoint (insert a Q)) = .atom i ∨ f (onesPoint (insert a Q)) = .atom j) ∧
      (∃ a ∉ Q, f (onesPoint (insert a Q)) = .atom i) ∧
      ∃ a ∉ Q, f (onesPoint (insert a Q)) = .atom j := by
  -- a minimal top `P` with two colors, and the minterm `X` of one of them
  obtain ⟨P, -, hP⟩ : ∃ P ⊆ univ, IsMinimalTop f P := exists_minimal_le_of_wellFoundedLT _ _ h1
  obtain ⟨Z, Z', i, i', hii', -, hZP, -, hZP', hZ, hZ'⟩ :=
    h.exists_two_colors (empty_subset P) h0 hP.prop
  have hcolor {Z : Finset ι} {c : Fin k} (hZP : Z ⊆ P) (hZ : f (onesPoint Z) = .atom c) :
      ∃ e ∈ P, f (onesPoint (P.erase e)) = .atom c := by
    have hne : Z ≠ P := fun hne => by
      rw [hne, hP.prop] at hZ
      exact nomatch hZ
    obtain ⟨e, he, heZ⟩ := exists_of_ssubset (hZP.ssubset_of_ne hne)
    exact ⟨e, he, ((atom_le_iff c _).1 (hZ ▸ hf (monotone_onesPoint
      (subset_erase.2 ⟨hZP, heZ⟩)))).resolve_right (hP.not_prop_of_lt (erase_ssubset he))⟩
  obtain ⟨e, he, hei⟩ := hcolor hZP hZ
  obtain ⟨d, hdP, hdi⟩ := hcolor hZP' hZ'
  obtain ⟨hXi, hX⟩ := h.isMinterm_filter hf hP he hei
  have hd : d ∈ ({a ∈ P | f (onesPoint (P.erase a)) ≠ .atom i} : Finset ι) :=
    mem_filter.2 ⟨hdP, by simpa [hdi] using hii'.symm⟩
  generalize ({a ∈ P | f (onesPoint (P.erase a)) ≠ .atom i} : Finset ι) = X at hXi hX hd
  -- a maximal set `Q` at the bottom that contains `X` without `d`
  have hXd := hX.eq_bot (erase_ssubset hd)
  obtain ⟨Q, hXQ, hQ⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun S => f (onesPoint S) = .bot) _ hXd
  have hXdQ : X ⊆ insert d Q := insert_erase hd ▸ insert_subset_insert d hXQ
  have hdQ : d ∉ Q := fun hdQ => by
    have hle := hf (monotone_onesPoint (insert_eq_of_mem hdQ ▸ hXdQ))
    rw [hXi, hQ.prop, le_bot_iff'] at hle
    exact nomatch hle
  have hatom {a : ι} (ha : a ∉ Q) : ∃ c, f (onesPoint (insert a Q)) = .atom c := by
    cases hv : f (onesPoint (insert a Q)) with
    | bot => exact (hQ.not_prop_of_gt (ssubset_insert ha) hv).elim
    | atom c => exact ⟨c, rfl⟩
    | top => exact (h.insert_ne_top hQ.prop a hv).elim
  have hdi : f (onesPoint (insert d Q)) = .atom i :=
    ((atom_le_iff i _).1 (hXi ▸ hf (monotone_onesPoint hXdQ))).resolve_right
      (h.insert_ne_top hQ.prop d)
  -- another color `j` occurs
  obtain ⟨b, hb, j, hji, hbj⟩ : ∃ b ∉ Q, ∃ j ≠ i, f (onesPoint (insert b Q)) = .atom j := by
    by_contra! hall
    refine h.ne_top_of_forall (subset_univ Q) hQ.prop (c := i) (fun Z l hQZ _ hZ => ?_) h1
    have hne : Q ≠ Z := fun hne => by
      rw [← hne, hQ.prop] at hZ
      exact nomatch hZ
    obtain ⟨a, haZ, ha⟩ := exists_of_ssubset (hQZ.ssubset_of_ne hne)
    obtain ⟨c, hc⟩ := hatom ha
    have hci : c = i := by_contra fun hci => hall a ha c hci hc
    exact ((atom_le_atom_iff i l).1 (hci ▸ hc ▸ hZ ▸
      hf (monotone_onesPoint (insert_subset haZ hQZ)))).symm
  -- a coordinate of a color other than `i` gives a column of this color in the row `d`
  have hcolumn {a : ι} {c : Fin k} (hc : f (onesPoint (insert a Q)) = .atom c) (hci : c ≠ i) :
      ∃ U, IsColumn f X U ∧ f (onesPoint (X.erase d ∪ U)) = .atom c := by
    obtain ⟨U, hUQ, hU⟩ := exists_isColumn_subset (f := f) (X := X) (W := insert a Q)
      (eq_top_of_atom_of_atom hf hXi hc hci.symm subset_union_left subset_union_right)
    obtain ⟨l, -, hl, -⟩ := h.exists_column_color hf hd hXd hXi hU
    have hle := hc ▸ hl ▸ hf (monotone_onesPoint
      (union_subset (hXQ.trans (subset_insert a Q)) hUQ))
    exact ⟨U, hU, hl.trans (congrArg _ ((atom_le_atom_iff l c).1 hle))⟩
  refine ⟨Q, i, j, hji.symm, hQ, fun a ha => ?_, ⟨d, hdQ, hdi⟩, ⟨b, hb, hbj⟩⟩
  obtain ⟨c, hc⟩ := hatom ha
  by_contra! hcij
  have hci : c ≠ i := fun hci => hcij.1 (hci ▸ hc)
  obtain ⟨U, hU, hUc⟩ := hcolumn hc hci
  obtain ⟨V, hV, hVj⟩ := hcolumn hbj hji
  have hsep : f (onesPoint (X.erase d ∪ U)) ≠ f (onesPoint (X.erase d ∪ V)) := by
    rw [hUc, hVj]
    exact fun hcj => hcij.2 (hc.trans hcj)
  exact hno X U i c (h.isCrossingPair_of_isColumn hf h0 hX hXi hU hci.symm fun e he =>
    (h.column_eq hf hX hXi hU hV hd he hsep).trans hUc)

/-- The dual map at a set of ones is read at the complement. -/
theorem dualCubeMap_onesPoint (f : (ι → Bool) → Mk k) (S : Finset ι) :
    dualCubeMap f (onesPoint S) = OrderDual.ofDual (dualIso k (f (onesPoint Sᶜ))) :=
  congrArg (fun x => OrderDual.ofDual (dualIso k (f x))) (funext fun a => by simp)

/-- **There is a crossing pair in the map or in its dual.** -/
theorem CubicBounds.exists_isCrossingPair_or_dual (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top) :
    (∃ X Y i j, IsCrossingPair f X Y i j) ∨
      ∃ X Y i j, IsCrossingPair (dualCubeMap f) X Y i j := by
  refine or_iff_not_imp_left.2 fun hno => ?_
  push Not at hno
  obtain ⟨Q, i, j, hij, hQ, hall, hi, hj⟩ := h.exists_maximal_bot hf h0 h1 hno
  have hval (a : ι) : dualCubeMap f (onesPoint (Qᶜ.erase a)) =
      OrderDual.ofDual (dualIso k (f (onesPoint (insert a Q)))) := by
    rw [dualCubeMap_onesPoint, compl_erase, compl_compl]
  have hatom {a : ι} {c : Fin k} (hc : f (onesPoint (insert a Q)) = .atom c) :
      dualCubeMap f (onesPoint (Qᶜ.erase a)) = .atom c := by
    rw [hval, hc, dualIso_atom]
  have hP : IsMinimalTop (dualCubeMap f) Qᶜ := by
    refine minimal_iff_forall_lt.2 ⟨?_, fun Y hY htop => ?_⟩
    · rw [dualCubeMap_onesPoint, compl_compl, hQ.prop, dualIso_bot]
    · have hY' : f (onesPoint Yᶜ) = .bot := by
        rw [dualCubeMap_onesPoint] at htop
        cases hv : f (onesPoint Yᶜ) <;> simp [hv] at htop ⊢
      exact hQ.not_prop_of_gt (compl_compl Q ▸ compl_ssubset_compl.2 hY : Q ⊂ Yᶜ) hY'
  obtain ⟨X, Y, hXY⟩ := h.dual.exists_isCrossingPair_of_isMinimalTop (monotone_dualCubeMap hf) hP
    hij (fun a ha => (hall a (mem_compl.1 ha)).imp hatom hatom)
    (hi.imp fun a ha => ⟨mem_compl.2 ha.1, hatom ha.2⟩)
    (hj.imp fun a ha => ⟨mem_compl.2 ha.1, hatom ha.2⟩)
  exact ⟨X, Y, i, j, hXY⟩

/-- **The structure theorem**: an increasing map from the bottom to the top with the two-sided cubic
bounds takes at most three colors, and it is a disjoint join or a disjoint meet. -/
theorem CubicBounds.isDisjointJoin_or_isDisjointMeet (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top) :
    #(presentColors f) ≤ 3 ∧ (IsDisjointJoin f ∨ IsDisjointMeet f) := by
  rcases h.exists_isCrossingPair_or_dual hf h0 h1 with ⟨X, Y, i, j, hXY⟩ | ⟨X, Y, i, j, hXY⟩
  · exact (h.isDisjointJoin_of_isCrossingPair hf h0 hXY).imp_right .inl
  · have h0' : dualCubeMap f (onesPoint ∅) = .bot := by
      rw [dualCubeMap_onesPoint, compl_empty, h1, dualIso_top]
    have h2 := h.dual.isDisjointJoin_of_isCrossingPair (monotone_dualCubeMap hf) h0' hXY
    exact ⟨by simpa using h2.1, .inr h2.2⟩

end PosetLaws.Mk
