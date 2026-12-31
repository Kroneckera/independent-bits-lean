/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Equality.BlockIndependence
public import PosetLaws.Mk.Equality.SingletonOdds

/-!
# Maps with a coordinate that has a color of its own

Let an increasing map with the two-sided cubic bounds lead from the bottom to the top, and let some
coordinate alone have a color. Then the map takes at most three colors
(`CubicBounds.card_presentColors_le_three`), and minterms of different colors are disjoint
(`CubicBounds.disjoint_minterms`). For small biases the balance `o H - e₃` vanishes, so this follows
from the product form of the law.

These statements are applied to the words above a set `S` of ones at the bottom, for which one more
coordinate leads to a color (`CubicBounds.card_presentColors_above_le_three`,
`CubicBounds.disjoint_above`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k}

/-- For small biases the bottom is more probable than the top. -/
theorem exists_forall_top_lt_bot (h0 : f (onesPoint ∅) = .bot) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ p : ι → ℝ, (∀ a, 0 ≤ p a ∧ p a < ε) →
      readingLaw p f .top < readingLaw p f .bot := by
  have hmass (v : Mk k) : Continuous fun p : ι → ℝ => readingLaw p f v :=
    (continuous_apply v).comp (continuous_readingLaw f)
  have hlaw (v : Mk k) : readingLaw (0 : ι → ℝ) f v = if f (onesPoint ∅) = v then 1 else 0 := by
    have h : (0 : ι → ℝ) = fun a => if onesPoint ∅ a then 1 else 0 := funext fun a => by simp
    rw [h, readingLaw, bernExp_ite_word]
  have hlt : readingLaw (0 : ι → ℝ) f .top < readingLaw (0 : ι → ℝ) f .bot := by
    rw [hlaw, hlaw, h0]
    simp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt (hmass .top) (hmass .bot)) 0 hlt
  refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one,
    fun p hp => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro a
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hp a).1]
  exact (hp a).2.trans_le (min_le_left _ _)

/-- **At most three colors.** If a coordinate alone has a color, then the map takes at most three
colors. -/
theorem CubicBounds.card_presentColors_le_three (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) {e : ι} {i : Fin k} (he : f (onesPoint {e}) = .atom i) :
    #(presentColors f) ≤ 3 := by
  have huniv : onesPoint (univ : Finset ι) = ⊤ := funext fun a => by simp
  by_cases h1 : f (onesPoint univ) = .top
  swap
  · exact (card_presentColors_le_one_of_ne_top hf (huniv ▸ h1)).trans (by norm_num)
  obtain ⟨ε, hε, hε1, hlt⟩ := exists_forall_top_lt_bot h0
  let p : ι → ℝ := fun _ => ε / 2
  have hp : FullSupport p := fun _ => ⟨half_pos hε, (half_lt_self hε).trans hε1⟩
  have h3 := (h.balance_eq_zero hf h0 h1 he hp (hlt _ fun a => by
    by_cases ha : a = e
    · simpa [ha] using hε
    · simpa [ha] using ⟨(hp a).1.le, half_lt_self hε⟩)).2
  have hq : IsBias (Function.update p e 0) := hp.isBias.update e ⟨le_rfl, zero_le_one⟩
  have hcard := card_support_lt_of_e_eq_zero (fun v => by
    rw [Function.update_apply]
    split_ifs
    exacts [le_rfl, readingLaw_nonneg hq f v]) h3
  -- the other colors occur when the coordinate `e` is off
  have hsub : (presentColors f).erase i ⊆ ({j | Function.update
      (readingLaw (Function.update p e 0) f) (.atom i) 0 (.atom j) ≠ 0} : Finset (Fin k)) := by
    intro j hj
    obtain ⟨hji, hj⟩ := mem_erase.1 hj
    obtain ⟨x, hx⟩ := mem_presentColors.1 hj
    obtain ⟨X, rfl⟩ : ∃ X : Finset ι, onesPoint X = x := ⟨_, (openSetEquiv ι).symm_apply_apply x⟩
    have heX : e ∉ X := fun heX => hji ((atom_le_atom_iff i j).1
      (he ▸ hx ▸ hf (monotone_onesPoint (singleton_subset_iff.2 heX)))).symm
    refine mem_filter.2 ⟨mem_univ j, ?_⟩
    rw [Function.update_of_ne (by simpa using hji), ← hx]
    refine (readingLaw_pos_of_onesPoint hq fun a => ?_).ne'
    by_cases ha : a = e
    · simp [ha, heX]
    · simp [ha, (hp a).1.ne', (hp a).2.ne]
  have := card_le_card hsub
  have := pred_card_le_card_erase (s := presentColors f) (a := i)
  omega

/-- **Disjoint minterms.** If a coordinate alone has a color, and the map reaches the top, then
minterms of different colors are disjoint. -/
theorem CubicBounds.disjoint_minterms (hf : Monotone f) (h : CubicBounds f)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top) {e : ι} {c : Fin k}
    (he : f (onesPoint {e}) = .atom c) {X Y : Finset ι} {i j : Fin k} (hX : IsMinterm f X)
    (hY : IsMinterm f Y) (hXi : f (onesPoint X) = .atom i) (hYj : f (onesPoint Y) = .atom j)
    (hij : i ≠ j) : Disjoint X Y := by
  obtain ⟨ε, hε, hε1, hlt⟩ := exists_forall_top_lt_bot h0
  refine disjoint_minterms_of_prod_eq hf hε hε1 (fun p hp => ?_) hX hY hXi hYj hij
  have hpf : FullSupport p := fun a => ⟨(hp a).1, (hp a).2.trans hε1⟩
  refine (bot_mul_H_eq_e_three_iff (sum_readingLaw_eq_one p f) ?_ fun h => ?_).1
    (h.balance_eq_zero hf h0 h1 he hpf (hlt _ fun a => ?_)).1
  · rw [← presentColors_eq_support_readingLaw hpf]
    exact h.card_presentColors_le_three hf h0 he
  · exact (readingLaw_eq_zero_iff hpf).1 h _ h0
  · by_cases ha : a = e
    · simpa [ha] using hε
    · simpa [ha] using ⟨(hp a).1.le, (hp a).2⟩

/-! ### The words above a set -/

omit [Fintype ι] in
/-- The word with the ones `S ∪ T` is the join of the words with the ones `S` and `T`. -/
theorem onesPoint_sup_onesPoint (S T : Finset ι) :
    onesPoint S ⊔ onesPoint T = onesPoint (S ∪ T) :=
  funext fun a => by simp [Bool.decide_or]

/-- **At most three colors above a set.** Let `S` be at the bottom, and let one more coordinate have
a color. Then at most three colors occur above `S`. -/
theorem CubicBounds.card_presentColors_above_le_three (hf : Monotone f) (h : CubicBounds f)
    {S : Finset ι} (hS : f (onesPoint S) = .bot) {d : ι} {c : Fin k}
    (hd : f (onesPoint (insert d S)) = .atom c) :
    #(presentColors fun x => f (onesPoint S ⊔ x)) ≤ 3 := by
  refine (h.comp_sup_left (onesPoint S)).card_presentColors_le_three
    (fun x y hxy => hf (sup_le_sup_left hxy _)) (e := d) (i := c) ?_ ?_
  · simpa only [onesPoint_sup_onesPoint, union_empty] using hS
  · simpa only [onesPoint_sup_onesPoint, union_singleton] using hd

/-- **Disjointness above a set.** Let `S` be at the bottom, and let one more coordinate have a
color. If `W₁` and `W₂` are minimal sets that lead from `S` to different colors, then they are
disjoint. -/
theorem CubicBounds.disjoint_above (hf : Monotone f) (h : CubicBounds f)
    {S : Finset ι} (hS : f (onesPoint S) = .bot) {d : ι} {c : Fin k}
    (hd : f (onesPoint (insert d S)) = .atom c) {W₁ W₂ : Finset ι} {i j : Fin k} (hij : i ≠ j)
    (h1 : f (onesPoint (S ∪ W₁)) = .atom i) (h2 : f (onesPoint (S ∪ W₂)) = .atom j)
    (hm1 : ∀ W ⊂ W₁, f (onesPoint (S ∪ W)) = .bot)
    (hm2 : ∀ W ⊂ W₂, f (onesPoint (S ∪ W)) = .bot) :
    Disjoint W₁ W₂ := by
  have hval (W : Finset ι) : f (onesPoint S ⊔ onesPoint W) = f (onesPoint (S ∪ W)) :=
    congrArg f (onesPoint_sup_onesPoint S W)
  have hmin {W : Finset ι} {l : Fin k} (hW : f (onesPoint (S ∪ W)) = .atom l)
      (hm : ∀ V ⊂ W, f (onesPoint (S ∪ V)) = .bot) :
      IsMinterm (fun x => f (onesPoint S ⊔ x)) W :=
    minimal_iff_forall_lt.2 ⟨((hval W).trans hW).trans_ne (by simp),
      fun V hV => not_not.2 ((hval V).trans (hm V hV))⟩
  refine (h.comp_sup_left (onesPoint S)).disjoint_minterms
    (fun x y hxy => hf (sup_le_sup_left hxy _)) (e := d) (c := c) ?_ ?_ ?_ (hmin h1 hm1)
    (hmin h2 hm2) ((hval _).trans h1) ((hval _).trans h2) hij
  · simpa only [onesPoint_sup_onesPoint, union_empty] using hS
  · exact (hval _).trans (eq_top_of_atom_of_atom hf h1 h2 hij
      (union_subset_union_right (subset_univ _)) (union_subset_union_right (subset_univ _)))
  · simpa only [onesPoint_sup_onesPoint, union_singleton] using hd

end PosetLaws.Mk
