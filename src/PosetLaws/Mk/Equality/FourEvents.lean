/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import PosetLaws.Mk.Equality.CellAlgebra
public import PosetLaws.Mk.Equality.IntervalCubic

/-!
# Rigidity on four coordinates

Let an increasing map satisfy the two-sided cubic bounds, and consider the face of four coordinates
`d, e, a, b` above a set `T`. Suppose that `d` and `e` alone are at the bottom and have together the
color `i`. Let `a, b` have the colors `u ≠ v` in the row of `e` and the colors `x, y` in the row of
`d`, all different from `i`. Then the two rows agree: `x = u` and `y = v` (`CubicBounds.rows_eq`).

First, the bounds determine the other values on the face, except the one at `T ∪ {a, b}`: on a
square two equal colors do not lead to the top (`CubicBounds.insert_insert_eq`), and two equal
colors below the top do not come from the bottom (`CubicBounds.eq_of_insert_insert_eq_top`). Then
the odds `r` for `d` and `e` to be off and for `a` and `b` to be on give the masses `faceMass`, and
the limit `r → 0+` was computed in `PosetLaws.Mk.Equality.CellAlgebra`.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-! ### Squares -/

/-- **A square above the bottom.** If `S` is at the bottom, and `a` and `b` lead from `S` to the
colors `u` and `v`, then together they lead to `u` if `u = v`, and to the top otherwise. -/
theorem CubicBounds.insert_insert_eq (hf : Monotone f) (h : CubicBounds f) {S : Finset ι} {a b : ι}
    {u v : Fin k} (hS : f (onesPoint S) = .bot) (hu : f (onesPoint (insert a S)) = .atom u)
    (hv : f (onesPoint (insert b S)) = .atom v) :
    f (onesPoint (insert b (insert a S))) = if u = v then .atom u else .top := by
  have ha : insert a S ⊆ insert b (insert a S) := subset_insert b _
  have hb : insert b S ⊆ insert b (insert a S) := insert_subset_insert b (subset_insert a S)
  split_ifs with huv
  · subst huv
    refine ((atom_le_iff u _).1 (hu ▸ hf (monotone_onesPoint ha))).resolve_right
      (h.ne_top_of_forall ((subset_insert a S).trans ha) hS (c := u) fun X j hSX hXT hX => ?_)
    have hle {c : ι} (hc : f (onesPoint (insert c S)) = .atom u) (hcX : c ∈ X) : j = u :=
      ((atom_le_atom_iff u j).1 (hc ▸ hX ▸ hf (monotone_onesPoint (insert_subset hcX hSX)))).symm
    by_cases haX : a ∈ X
    · exact hle hu haX
    by_cases hbX : b ∈ X
    · exact hle hv hbX
    rw [subset_insert_iff_of_notMem hbX, subset_insert_iff_of_notMem haX] at hXT
    rw [subset_antisymm hXT hSX, hS] at hX
    exact nomatch hX
  · exact eq_top_of_atom_of_atom hf hu hv huv ha hb

/-- **A square below the top.** If `S` with `a` and `b` is at the top, and `S` with `a` or `b` alone
has the colors `u` and `v`, then `S` has the color `u` if `u = v`, and is at the bottom
otherwise. -/
theorem CubicBounds.eq_of_insert_insert_eq_top (hf : Monotone f) (h : CubicBounds f)
    {S : Finset ι} {a b : ι} {u v : Fin k} (hu : f (onesPoint (insert a S)) = .atom u)
    (hv : f (onesPoint (insert b S)) = .atom v)
    (hT : f (onesPoint (insert b (insert a S))) = .top) :
    f (onesPoint S) = if u = v then .atom u else .bot := by
  have hSu := (le_atom_iff _ u).1 (hu ▸ hf (monotone_onesPoint (subset_insert a S)))
  have hSv := (le_atom_iff _ v).1 (hv ▸ hf (monotone_onesPoint (subset_insert b S)))
  split_ifs with huv
  · subst huv
    refine hSu.resolve_left fun hS => ?_
    have := h.insert_insert_eq hf hS hu hv
    rw [hT, ite_eq_left rfl] at this
    exact nomatch this
  · refine hSu.resolve_right fun hS => ?_
    rw [hS] at hSv
    simp [huv] at hSv

/-! ### The law on a face -/

/-- The mean of a function of the set of ones, when the coordinates of a list are switched on
independently with the probabilities `ρ`, starting from the set `S`. -/
private def faceMean (ρ : ι → ℝ) (g : Finset ι → ℝ) : List ι → Finset ι → ℝ
  | [], S => g S
  | j :: l, S => (1 - ρ j) * faceMean ρ g l S + ρ j * faceMean ρ g l (insert j S)

/-- The expectation for biases that are `1` on `S`, `ρ` on a list of other coordinates, and `0`
elsewhere. -/
private theorem bernExp_eq_faceMean (ρ : ι → ℝ) (g : (ι → Bool) → ℝ) (l : List ι) (S : Finset ι)
    (hl : l.Nodup) (hS : ∀ j ∈ l, j ∉ S) :
    bernExp (fun c => if c ∈ S then 1 else if c ∈ l then ρ c else 0) g =
      faceMean ρ (fun S => g (onesPoint S)) l S := by
  induction l generalizing S with
  | nil =>
    rw [faceMean, ← bernExp_ite_word g (onesPoint S)]
    exact congrArg (bernExp · g) (funext fun c => by simp)
  | cons j l ih =>
    obtain ⟨hjl, hl⟩ := List.nodup_cons.1 hl
    have hjS := hS j List.mem_cons_self
    have hlS (c) (hc : c ∈ l) := hS c (List.mem_cons_of_mem j hc)
    let q (S : Finset ι) (c : ι) : ℝ := if c ∈ S then 1 else if c ∈ l then ρ c else 0
    have h0 : Function.update (q S) j 0 = q S :=
      Function.update_eq_self_iff.2 (by simp [q, hjS, hjl])
    have h1 : Function.update (q S) j 1 = q (insert j S) := funext fun c => by
      by_cases hc : c = j <;> simp [q, hc]
    have hq : (fun c => if c ∈ S then 1 else if c ∈ j :: l then ρ c else 0) =
        Function.update (q S) j (ρ j) := funext fun c => by
      by_cases hc : c = j <;> simp [q, hc, hjS]
    rw [hq, bernExp_update_bias_eq_endpoints, h0, h1, faceMean, ih S hl hlS,
      ih (insert j S) hl fun c hc => by
        simpa [hlS c hc] using fun hcj : c = j => hjl (hcj ▸ hc)]

/-- **Rigidity on four coordinates.** On the face of the coordinates `d, e, a, b` above `T` let
`d, e` together have the color `i`, let `a, b` have the colors `u ≠ v` in the row of `e` and `x, y`
in the row of `d`, and let `d` and `e` alone be at the bottom. Then the two rows agree. -/
theorem CubicBounds.rows_eq (hf : Monotone f) (h : CubicBounds f) {T : Finset ι} {d e a b : ι}
    (hT : [e, d, a, b].Nodup) (hT' : ∀ c ∈ [e, d, a, b], c ∉ T) {i u v x y : Fin k}
    (hd : f (onesPoint (insert d T)) = .bot) (he : f (onesPoint (insert e T)) = .bot)
    (hi : f (onesPoint (insert d (insert e T))) = .atom i)
    (hu : f (onesPoint (insert a (insert e T))) = .atom u)
    (hv : f (onesPoint (insert b (insert e T))) = .atom v)
    (hx : f (onesPoint (insert a (insert d T))) = .atom x)
    (hy : f (onesPoint (insert b (insert d T))) = .atom y) (hui : u ≠ i) (hvi : v ≠ i) (hxi : x ≠ i)
    (hyi : y ≠ i) (huv : u ≠ v) :
    x = u ∧ y = v := by
  -- the values on the face
  have h0 : f (onesPoint T) = .bot :=
    (le_bot_iff' _).1 (hd ▸ hf (monotone_onesPoint (subset_insert d T)))
  have hda : f (onesPoint (insert a (insert d (insert e T)))) = .top := by
    rw [h.insert_insert_eq hf he hi hu, ite_eq_right hui.symm]
  have hdb : f (onesPoint (insert b (insert d (insert e T)))) = .top := by
    rw [h.insert_insert_eq hf he hi hv, ite_eq_right hvi.symm]
  have hdab : f (onesPoint (insert b (insert a (insert d (insert e T))))) = .top :=
    (top_le_iff' _).1 (hda ▸ hf (monotone_onesPoint (subset_insert b _)))
  have hab : f (onesPoint (insert b (insert a (insert e T)))) = .top := by
    rw [h.insert_insert_eq hf he hu hv, ite_eq_right huv]
  have hab' := h.insert_insert_eq hf hd hx hy
  have ha := h.eq_of_insert_insert_eq_top (S := insert a T) (a := e) (b := d) (u := u) (v := x) hf
    (by rwa [insert_comm]) (by rwa [insert_comm]) (by rwa [insert_comm e, insert_comm d])
  have hb := h.eq_of_insert_insert_eq_top (S := insert b T) (a := e) (b := d) (u := v) (v := y) hf
    (by rwa [insert_comm]) (by rwa [insert_comm]) (by rwa [insert_comm e, insert_comm d])
  refine eq_and_eq_of_faceMass_bounds (z := f (onesPoint (insert b (insert a T)))) hui hvi hxi hyi
    huv fun r hr => ?_
  -- the biases, and the law scaled by `(1 + r) ^ 4`
  have hr1 : 0 < 1 + r := by linarith [hr.1]
  let ρ (c : ι) : ℝ := if c = d ∨ c = e then 1 / (1 + r) else r / (1 + r)
  let q (c : ι) : ℝ := if c ∈ T then 1 else if c ∈ [e, d, a, b] then ρ c else 0
  have hq : IsBias q := fun c => by
    dsimp only [q, ρ]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, ⟨by positivity, (div_le_one hr1).2 (by linarith [hr.1])⟩,
      ⟨div_nonneg hr.1.le hr1.le, (div_le_one hr1).2 (by linarith)⟩, ⟨le_rfl, zero_le_one⟩]
  have hlaw : faceMass i u v x y (f (onesPoint (insert b (insert a T)))) r =
      fun t => (1 + r) ^ 4 * readingLaw q f t := funext fun t => by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hT
    obtain ⟨⟨hed, hea, heb⟩, ⟨hda', hdb'⟩, hab'', -⟩ := hT
    have hρ : ρ e = 1 / (1 + r) ∧ ρ d = 1 / (1 + r) ∧ ρ a = r / (1 + r) ∧ ρ b = r / (1 + r) := by
      simp [ρ, Ne.symm hda', Ne.symm hdb', Ne.symm hea, Ne.symm heb]
    rw [readingLaw, bernExp_eq_faceMean ρ _ _ T
      (by simp [hed, hea, heb, hda', hdb', hab'']) hT']
    simp only [faceMean, hρ, h0, hd, he, hi, hu, hv, hx, hy, hda, hdb, hdab, hab, hab', ha, hb,
      faceMass]
    field_simp
    ring
  have hbounds := h q hq
  have hc : 0 < (1 + r) ^ 4 := pow_pos hr1 4
  have hH : Mk.H (fun t => (1 + r) ^ 4 * readingLaw q f t) =
      ((1 + r) ^ 4) ^ 2 * Mk.H (readingLaw q f) := by
    rw [Mk.H, Mk.H, e_const_mul]
    ring
  rw [hlaw, hH, e_const_mul, ← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le]
  have hc3 : 0 ≤ ((1 + r) ^ 4) ^ 3 := (pow_pos hc 3).le
  refine ⟨?_, ?_⟩
  · convert mul_le_mul_of_nonneg_left hbounds.1 hc3 using 1
    ring
  · convert mul_le_mul_of_nonneg_left hbounds.2 hc3 using 1
    ring

end PosetLaws.Mk
