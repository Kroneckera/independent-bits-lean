/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import PosetLaws.Mk.Equality.JoinLaw
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The two-sided cubic bounds

`CubicBounds f` says that the law of `f` satisfies `min(o, w) H ≤ e₃ ≤ max(o, w) H` for all biases
in `[0, 1]`. Biases `0` and `1` are allowed, so these are bounds on all intervals of the cube. They
pass to the dual map (`CubicBounds.dual`) and to the words above a given word
(`CubicBounds.comp_sup_left`).

**Two colors between the poles** (`CubicBounds.exists_two_colors`): between a set of ones at the
bottom and a larger one at the top there are sets of two different colors. Indeed, otherwise
`e₂ = e₃ = 0` on this interval. The bias on the interval can be chosen such that `o = w`, and there
the lower bound says `o³ ≤ 0`, but `o > 0`.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- The **two-sided cubic bounds** `min(o, w) H ≤ e₃ ≤ max(o, w) H` for the laws of `f` under all
biases in `[0, 1]`. -/
def CubicBounds (f : (ι → Bool) → Mk k) : Prop :=
  ∀ p, IsBias p →
    min (readingLaw p f .bot) (readingLaw p f .top) * Mk.H (readingLaw p f) ≤
        Mk.e 3 (readingLaw p f) ∧
      Mk.e 3 (readingLaw p f) ≤
        max (readingLaw p f .bot) (readingLaw p f .top) * Mk.H (readingLaw p f)

/-- The bounds are symmetric under duality. -/
theorem CubicBounds.dual (h : CubicBounds f) : CubicBounds (dualCubeMap f) := by
  intro p hp
  have h2 := readingLaw_dualCubeMap (fun i => 1 - p i) f
  simp only [sub_sub_cancel] at h2
  rw [h2, e_comp_dualIso, H_comp_dualIso, min_comm, max_comm]
  exact h _ hp.one_sub

/-- The bounds pass to the map on the words above a given word. -/
theorem CubicBounds.comp_sup_left (h : CubicBounds f) (a : ι → Bool) :
    CubicBounds fun x => f (a ⊔ x) := by
  intro p hp
  have h1 : readingLaw p (fun x => f (a ⊔ x)) = readingLaw (fun i => if a i then 1 else p i) f :=
    funext fun v => bernExp_comp_sup_left p a fun x => if f x = v then 1 else 0
  rw [h1]
  exact h _ fun i => by split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hp i]

/-! ### Two colors between the poles -/

/-- A value of nonzero mass is taken at a set of ones that respects the biases `0` and `1`. -/
theorem exists_onesPoint_of_readingLaw_ne_zero {p : ι → ℝ} {v : Mk k}
    (h : readingLaw p f v ≠ 0) :
    ∃ X : Finset ι, f (onesPoint X) = v ∧ ∀ a, (p a = 0 → a ∉ X) ∧ (p a = 1 → a ∈ X) := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero h
  have hfx : f x = v := by
    by_contra hne
    simp [hne] at hx
  have hp := bernWeight_ne_zero_iff.1 (left_ne_zero_of_mul hx)
  refine ⟨openSetEquiv ι x, by rwa [← openSetEquiv_symm_apply, Equiv.symm_apply_apply],
    fun a => ?_⟩
  simpa using hp a

/-- A value taken at a set of ones that respects the biases `0` and `1` has positive mass. -/
theorem readingLaw_pos_of_onesPoint {p : ι → ℝ} (hp : IsBias p) {X : Finset ι}
    (hX : ∀ a, (p a = 0 → a ∉ X) ∧ (p a = 1 → a ∈ X)) :
    0 < readingLaw p f (f (onesPoint X)) := by
  have hw : 0 < bernWeight p (onesPoint X) := (bernWeight_pos_iff hp).2 (by simpa using hX)
  refine sum_pos' (fun x _ => mul_nonneg (bernWeight_nonneg hp x) (ite_nonneg zero_le_one le_rfl))
    ⟨onesPoint X, mem_univ _, by simpa using hw⟩

/-- For a map with the bounds and biases with `o = w > 0`, two colors have nonzero mass. -/
theorem CubicBounds.one_lt_card_support (h : CubicBounds f) {p : ι → ℝ} (hp : IsBias p)
    (heq : readingLaw p f .bot = readingLaw p f .top) (h0 : 0 < readingLaw p f .bot) :
    1 < #{i | readingLaw p f (.atom i) ≠ 0} := by
  by_contra! h1
  have h2 := (h p hp).1
  rw [← heq, min_self, Mk.H, ← heq, e_eq_zero_of_card_support_lt (j := 2) (by omega),
    e_eq_zero_of_card_support_lt (j := 3) (by omega), sub_zero] at h2
  exact h2.not_gt (by positivity)

/-- **Two colors between the poles.** If the bounds hold, then between a set of ones at the bottom
and a larger one at the top there are sets of two different colors. -/
theorem CubicBounds.exists_two_colors (h : CubicBounds f) {S T : Finset ι} (hST : S ⊆ T)
    (hS : f (onesPoint S) = .bot) (hT : f (onesPoint T) = .top) :
    ∃ X Y i j, i ≠ j ∧ S ⊆ X ∧ X ⊆ T ∧ S ⊆ Y ∧ Y ⊆ T ∧
      f (onesPoint X) = .atom i ∧ f (onesPoint Y) = .atom j := by
  -- the biases `1` on `S`, `t` on `T \ S`, and `0` off `T`
  let q (t : ℝ) (a : ι) : ℝ := if a ∈ S then 1 else if a ∈ T then t else 0
  have hq0 : q 0 = fun a => if onesPoint S a then 1 else 0 := funext fun a => by simp [q]
  have hq1 : q 1 = fun a => if onesPoint T a then 1 else 0 := funext fun a => by
    by_cases ha : a ∈ S <;> simp [q, ha, hST _]
  have hqc : Continuous q := continuous_pi fun a =>
    continuous_if_const _ (fun _ => continuous_const) fun _ =>
      continuous_if_const _ (fun _ => continuous_id) fun _ => continuous_const
  have hmass (v : Mk k) : Continuous fun t => readingLaw (q t) f v :=
    (continuous_apply v).comp ((continuous_readingLaw f).comp hqc)
  have hφ : Continuous fun t => readingLaw (q t) f .bot - readingLaw (q t) f .top :=
    (hmass .bot).sub (hmass .top)
  have h0 : readingLaw (q 0) f .bot - readingLaw (q 0) f .top = 1 := by
    simp only [hq0, readingLaw, bernExp_ite_word, hS, reduceCtorEq, ↓reduceIte, sub_zero]
  have h1 : readingLaw (q 1) f .bot - readingLaw (q 1) f .top = -1 := by
    simp only [hq1, readingLaw, bernExp_ite_word, hT, reduceCtorEq, ↓reduceIte, zero_sub]
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one hφ.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by rw [h0, h1]; constructor <;> norm_num)
  have ht0 : t ≠ 0 := fun h => by simp [h, h0] at hφt
  have ht1 : t ≠ 1 := fun h => by simp [h, h1] at hφt
  have hq : IsBias (q t) := fun a => by
    dsimp only [q]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, ht, ⟨le_rfl, zero_le_one⟩]
  have hpos : 0 < readingLaw (q t) f .bot := hS ▸ readingLaw_pos_of_onesPoint hq fun a => by
    by_cases ha : a ∈ S <;> by_cases ha' : a ∈ T <;> simp [q, ha, ha', ht0, ht1]
  -- the sets of nonzero weight lie between `S` and `T`
  have hbetween {i : Fin k} (hi : readingLaw (q t) f (.atom i) ≠ 0) :
      ∃ X, S ⊆ X ∧ X ⊆ T ∧ f (onesPoint X) = .atom i := by
    obtain ⟨X, hX, hXq⟩ := exists_onesPoint_of_readingLaw_ne_zero hi
    refine ⟨X, fun a ha => (hXq a).2 (by simp [q, ha]), fun a ha => ?_, hX⟩
    by_contra ha'
    exact (hXq a).1 (by simp [q, ha', mt (hST ·) ha']) ha
  obtain ⟨i, hi, j, hj, hij⟩ :=
    one_lt_card.1 (h.one_lt_card_support hq (sub_eq_zero.1 hφt) hpos)
  obtain ⟨X, hSX, hXT, hX⟩ := hbetween (mem_filter.1 hi).2
  obtain ⟨Y, hSY, hYT, hY⟩ := hbetween (mem_filter.1 hj).2
  exact ⟨X, Y, i, j, hij, hSX, hXT, hSY, hYT, hX, hY⟩

/-- If all sets between `S` and `T` with a color have the same color, and `S` is at the bottom,
then `T` is not at the top. -/
theorem CubicBounds.ne_top_of_forall (h : CubicBounds f) {S T : Finset ι} (hST : S ⊆ T)
    (hS : f (onesPoint S) = .bot) {c : Fin k}
    (hc : ∀ X i, S ⊆ X → X ⊆ T → f (onesPoint X) = .atom i → i = c) :
    f (onesPoint T) ≠ .top := fun hT => by
  obtain ⟨X, Y, i, j, hij, hSX, hXT, hSY, hYT, hX, hY⟩ := h.exists_two_colors hST hS hT
  exact hij ((hc X i hSX hXT hX).trans (hc Y j hSY hYT hY).symm)

/-- One more coordinate does not lead from the bottom to the top. -/
theorem CubicBounds.insert_ne_top (h : CubicBounds f) {S : Finset ι} (hS : f (onesPoint S) = .bot)
    (a : ι) : f (onesPoint (insert a S)) ≠ .top := fun hT => by
  obtain ⟨X, -, i, -, -, hSX, hXT, -, -, hX, -⟩ :=
    h.exists_two_colors (subset_insert a S) hS hT
  by_cases ha : a ∈ X
  · rw [subset_antisymm hXT (insert_subset ha hSX), hT] at hX
    exact nomatch hX
  · rw [subset_antisymm ((subset_insert_iff_of_notMem ha).1 hXT) hSX, hS] at hX
    exact nomatch hX

end PosetLaws.Mk
