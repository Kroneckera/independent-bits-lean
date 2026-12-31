/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Cubic.RankSplit
public import PosetLaws.Mk.Equality.NoConstantColumn
public import PosetLaws.Mk.Equality.TwoColors

/-!
# Equality in the sharp cubic inequality

For the law of an increasing map `f` of independent bits into the star `Mₖ`, with masses `o` and `w`
of the poles, the sharp cubic inequality is `e₃ ≤ max(o, w) H`. For biases strictly between `0` and
`1` this module characterizes the equality (`e_three_eq_max_mul_H_iff`): `f` takes at most three
colors, and it is a disjoint join with `w ≤ o` or a disjoint meet with `o ≤ w`.

Equality for one choice of the biases gives the bounds `min(o, w) H ≤ e₃ ≤ max(o, w) H` for all
biases (`cubicBounds_of_e_three_eq`), and then the structure theorem
`CubicBounds.isDisjointJoin_or_isDisjointMeet` applies. Conversely, `e₃ = o H` for a disjoint join
and `e₃ = w H` for a disjoint meet of at most three colors.

Two consequences for finite image laws: equality implies that at most three colors have positive
mass (`card_support_le_three_of_e_three_eq`), so the inequality is strict if at least four colors
have positive mass (`e_three_lt_max_mul_H_of_four_le_card_support`).

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Mk k} {p : ι → ℝ}

/-- **Equality at one choice of the biases gives the two-sided bounds for all biases.** -/
theorem cubicBounds_of_e_three_eq (hp : FullSupport p) (hf : Monotone f)
    (h : Mk.e 3 (readingLaw p f) =
      max (readingLaw p f .bot) (readingLaw p f .top) * Mk.H (readingLaw p f)) :
    CubicBounds f := fun _ hq =>
  ⟨min_mul_H_le_e_three_of_e_three_eq hp hq hf h, e_three_le_max_mul_H_readingLaw hq hf⟩

/-- A map with the two-sided bounds from the bottom to the top takes at least two colors. -/
theorem CubicBounds.one_lt_card_presentColors (h : CubicBounds f) (h0 : f (onesPoint ∅) = .bot)
    (h1 : f (onesPoint univ) = .top) : 1 < #(presentColors f) := by
  obtain ⟨X, Y, i, j, hij, -, -, -, -, hX, hY⟩ := h.exists_two_colors (empty_subset _) h0 h1
  exact one_lt_card.2 ⟨i, mem_presentColors.2 ⟨_, hX⟩, j, mem_presentColors.2 ⟨_, hY⟩, hij⟩

/-- If `e₃ = c H = max(o, w) H` with `c ≠ max(o, w)`, then a map with the two-sided bounds from the
bottom to the top takes exactly two colors. -/
private theorem CubicBounds.card_presentColors_eq_two (h : CubicBounds f) (hp : FullSupport p)
    (h0 : f (onesPoint ∅) = .bot) (h1 : f (onesPoint univ) = .top) {c m : ℝ} (hcm : c ≠ m)
    (hc : Mk.e 3 (readingLaw p f) = c * Mk.H (readingLaw p f))
    (hm : Mk.e 3 (readingLaw p f) = m * Mk.H (readingLaw p f)) : #(presentColors f) = 2 := by
  have hH : Mk.H (readingLaw p f) = 0 := by
    by_contra hH
    exact hcm (mul_right_cancel₀ hH (hc.symm.trans hm))
  have h3 := card_support_lt_of_e_eq_zero (readingLaw_nonneg hp.isBias f)
    (hc.trans (by rw [hH, mul_zero]))
  rw [← presentColors_eq_support_readingLaw hp] at h3
  have := h.one_lt_card_presentColors h0 h1
  omega

/-- **Equality in the sharp cubic inequality** `e₃ ≤ max(o, w) H`, for biases strictly between `0`
and `1`: it holds exactly if the map takes at most three colors and is a disjoint join with `w ≤ o`
or a disjoint meet with `o ≤ w`. -/
theorem e_three_eq_max_mul_H_iff (hp : FullSupport p) (hf : Monotone f) :
    Mk.e 3 (readingLaw p f) =
        max (readingLaw p f .bot) (readingLaw p f .top) * Mk.H (readingLaw p f) ↔
      #(presentColors f) ≤ 3 ∧
        (IsDisjointJoin f ∧ readingLaw p f .top ≤ readingLaw p f .bot ∨
          IsDisjointMeet f ∧ readingLaw p f .bot ≤ readingLaw p f .top) := by
  refine ⟨fun heq => ?_, ?_⟩
  swap
  · rintro ⟨h3, ⟨hj, hle⟩ | ⟨hm, hle⟩⟩
    · rw [max_eq_left hle, hj.e_three_eq h3]
    · rw [max_eq_right hle, hm.e_three_eq h3]
  have hempty : onesPoint (∅ : Finset ι) = ⊥ := onesPoint_empty
  have huniv : onesPoint (univ : Finset ι) = ⊤ := funext fun a => by simp
  by_cases h1 : f (onesPoint univ) = .top
  swap
  · -- the map never takes the value `⊤`
    rw [huniv] at h1
    have hw : readingLaw p f .top = 0 := (readingLaw_eq_zero_iff hp).2 fun x hx =>
      h1 ((top_le_iff' _).1 (hx ▸ hf le_top))
    exact ⟨(card_presentColors_le_one_of_ne_top hf h1).trans (by norm_num),
      .inl ⟨isDisjointJoin_of_ne_top hf h1, hw ▸ readingLaw_nonneg hp.isBias f _⟩⟩
  by_cases h0 : f (onesPoint ∅) = .bot
  swap
  · -- the dual map never takes the value `⊤`
    rw [hempty] at h0
    have ho : readingLaw p f .bot = 0 := (readingLaw_eq_zero_iff hp).2 fun x hx =>
      h0 ((le_bot_iff' _).1 (hx ▸ hf bot_le))
    have hd : dualCubeMap f ⊤ ≠ .top := (dualCubeMap_eq_top_iff f ⊤).not.2 h0
    have h3 := card_presentColors_le_one_of_ne_top (monotone_dualCubeMap hf) hd
    rw [presentColors_dualCubeMap] at h3
    exact ⟨h3.trans (by norm_num), .inr ⟨isDisjointJoin_of_ne_top (monotone_dualCubeMap hf) hd,
      ho ▸ readingLaw_nonneg hp.isBias f _⟩⟩
  -- the map leads from the bottom to the top
  have h := cubicBounds_of_e_three_eq hp hf heq
  obtain ⟨h3, hj | hm⟩ := h.isDisjointJoin_or_isDisjointMeet hf h0 h1
  · refine ⟨h3, (le_or_gt (readingLaw p f .top) (readingLaw p f .bot)).imp (⟨hj, ·⟩) fun hlt => ?_⟩
    rw [max_eq_right hlt.le] at heq
    have h2 := h.card_presentColors_eq_two hp h0 h1 hlt.ne (hj.e_three_eq h3 p) heq
    exact ⟨hj.isDisjointMeet_of_card_eq_two h2, hlt.le⟩
  · refine ⟨h3, ((le_or_gt (readingLaw p f .bot) (readingLaw p f .top)).imp (⟨hm, ·⟩)
      fun hlt => ?_).symm⟩
    rw [max_eq_left hlt.le] at heq
    have h2 := h.card_presentColors_eq_two hp h0 h1 hlt.ne (hm.e_three_eq h3 p) heq
    exact ⟨(isDisjointMeet_iff_isDisjointJoin_of_card_eq_two h2).1 hm, hlt.le⟩

/-- **At most three colors at equality**: if a finite image law on `Mₖ` satisfies
`e₃ = max(o, w) H`, then at most three colors have positive mass. -/
theorem card_support_le_three_of_e_three_eq {ν : Mk k → ℝ} (hν : ν ∈ finiteImageLaws (Mk k))
    (h : Mk.e 3 ν = max (ν .bot) (ν .top) * Mk.H ν) : #{i | ν (.atom i) ≠ 0} ≤ 3 := by
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  rw [← presentColors_eq_support_readingLaw hp]
  exact ((e_three_eq_max_mul_H_iff hp hf).1 h).1

/-- **Strict inequality for four or more colors**: if at least four colors have positive mass under
a finite image law on `Mₖ`, then `e₃ < max(o, w) H`. -/
theorem e_three_lt_max_mul_H_of_four_le_card_support {ν : Mk k → ℝ}
    (hν : ν ∈ finiteImageLaws (Mk k)) (h4 : 4 ≤ #{i | ν (.atom i) ≠ 0}) :
    Mk.e 3 ν < max (ν .bot) (ν .top) * Mk.H ν := by
  refine lt_of_le_of_ne ?_ fun h => h4.not_gt
    (Nat.lt_succ_of_le (card_support_le_three_of_e_three_eq hν h))
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  exact e_three_le_max_mul_H_readingLaw hp.isBias hf

end PosetLaws.Mk
