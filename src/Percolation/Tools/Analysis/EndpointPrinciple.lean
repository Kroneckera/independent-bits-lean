/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Deriv

/-!
# An endpoint principle on the unit interval

Outline: `GUIDE.md` §1.10.

A continuous function on `[0, 1]` that is nonnegative at both ends, and whose second derivative is
nonpositive wherever the function is negative, is nonnegative (`nonneg_of_deriv2_nonpos_of_neg`).
On the largest interval around a negative value the function is concave and vanishes at both ends.

This is the scalar step of the inductions over the edges at one terminal: a potential `F ≥ 0` at
the two ends of an edge (deleted and contracted) passes to every probability of the edge as soon
as `F` along the edge has `F'' ≤ 0` where `F < 0`. Along an edge the probabilities move on affine
segments (`hasDerivAt_affineSegment`).
-/

@[expose] public section

/-- The affine segment `y ↦ (1 - y) a + y b` has the derivative `b - a`. -/
theorem hasDerivAt_affineSegment (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y) * a + y * b) (b - a) x :=
  ((((hasDerivAt_id' x).const_sub 1).mul_const a).add ((hasDerivAt_id' x).mul_const b)).congr_deriv
    (by ring)

/-- **Endpoint principle.** A function on `[0, 1]` that is nonnegative at both ends, and whose
second derivative is nonpositive wherever the function is negative, is nonnegative. -/
theorem nonneg_of_deriv2_nonpos_of_neg {f f' f'' : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc 0 1))
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t < 0 → f'' t ≤ 0) (h0 : 0 ≤ f 0) (h1 : 0 ≤ f 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t := by
  intro t ht
  by_contra! hneg
  have ht0 : 0 < t := ht.1.lt_of_ne fun h => by subst h; exact (not_lt.2 h0) hneg
  have ht1 : t < 1 := ht.2.lt_of_ne fun h => by subst h; exact (not_lt.2 h1) hneg
  -- the compact set of points of `[0, 1]` where `f` is nonnegative
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Ici 0) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      Set.inter_subset_left
  -- `a` is the last nonnegative point before `t`, `b` the first one after `t`
  obtain ⟨a, ⟨⟨ha, hfa⟩, hat⟩, ha_max⟩ :=
    ((hK.inter_right (isClosed_Icc (a := 0) (b := t))).exists_isGreatest
      ⟨0, ⟨⟨⟨le_rfl, zero_le_one⟩, h0⟩, le_rfl, ht0.le⟩⟩)
  obtain ⟨b, ⟨⟨hb, hfb⟩, htb⟩, hb_min⟩ :=
    ((hK.inter_right (isClosed_Icc (a := t) (b := 1))).exists_isLeast
      ⟨1, ⟨⟨⟨zero_le_one, le_rfl⟩, h1⟩, ht1.le, le_rfl⟩⟩)
  have hat' : a < t := hat.2.lt_of_ne fun h => by subst h; exact (not_lt.2 hfa) hneg
  have htb' : t < b := htb.1.lt_of_ne fun h => by subst h; exact (not_lt.2 hfb) hneg
  have ha_neg : ∀ s, a < s → s ≤ t → f s < 0 := fun s has hst => by
    by_contra! hs
    have hs0 : 0 ≤ s := (ha.1.trans_lt has).le
    exact not_lt.2 (ha_max ⟨⟨⟨hs0, hst.trans ht.2⟩, hs⟩, hs0, hst⟩) has
  have hb_neg : ∀ s, t ≤ s → s < b → f s < 0 := fun s hts hsb => by
    by_contra! hs
    have hs1 : s ≤ 1 := hsb.le.trans hb.2
    exact not_lt.2 (hb_min ⟨⟨⟨ht0.le.trans hts, hs1⟩, hs⟩, hts, hs1⟩) hsb
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 1 := fun s hs =>
    ⟨ha.1.trans_lt hs.1, hs.2.trans_le hb.2⟩
  -- concavity of `f` on `[a, b]`, which vanishes at neither end
  have hcv : ConcaveOn ℝ (Set.Icc a b) f := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := f') (f'' := f'') (convex_Icc a b)
      (hc.mono (Set.Icc_subset_Icc ha.1 hb.2)) ?_ ?_ ?_ <;> intro x hx <;> rw [interior_Icc] at hx
    · exact (hf x (hsub hx)).hasDerivWithinAt
    · exact (hf' x (hsub hx)).hasDerivWithinAt
    · exact h x (hsub hx) (le_total x t |>.elim (ha_neg x hx.1) (hb_neg x · hx.2))
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (t - a) / (b - a) := ⟨_, rfl⟩
  have hba : 0 < b - a := sub_pos.2 (hat'.trans htb')
  have hθ0 : 0 ≤ θ := hθdef ▸ div_nonneg (sub_nonneg.2 hat.2) hba.le
  have hθ1 : θ ≤ 1 := hθdef ▸ (div_le_one hba).2 (sub_le_sub_right htb'.le a)
  have hθmul : θ * (b - a) = t - a := by rw [hθdef, div_mul_cancel₀ _ hba.ne']
  have hkey : (1 - θ) * a + θ * b = t := by linear_combination hθmul
  have h2 := hcv.2 (⟨le_rfl, (hat'.trans htb').le⟩ : a ∈ Set.Icc a b)
    (⟨(hat'.trans htb').le, le_rfl⟩ : b ∈ Set.Icc a b) (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, hkey] at h2
  have h3 : 0 ≤ (1 - θ) * f a + θ * f b :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hθ1) hfa) (mul_nonneg hθ0 hfb)
  exact (not_lt.2 (h3.trans h2)) hneg
