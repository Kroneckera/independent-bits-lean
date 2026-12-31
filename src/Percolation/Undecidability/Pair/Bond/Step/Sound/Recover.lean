/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.Clipping
public import Percolation.Undecidability.Pair.Bond.Step.CollapsedStars
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Recovery
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# Recovering the background and the collapsed rates

On the zero face the clipped squares and side comparisons expose private paths. Suppressing
the paths gives a single background law and a family of independent stars with controlled
rates. See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw} {d : ℝ}

/-- A realization of the kept marginal by the background and the recovered stars.
The parameter `d` is a lower bound for half of each nominal rate at unit scale. -/
structure RecoveredStep (T : StepTemplate G) (ε : ℚ) (μ : G.PreLaw) (d : ℝ) where
  /-- Fixed chart tests. -/
  checks : T.Checks ε μ
  /-- Uniform positive lower bound. -/
  pos : 0 < d
  /-- The part of the network outside the private paths. -/
  base : Setoid G.KStruct → ℝ
  /-- This background comes from a bond network. -/
  bond : base ∈ bondLaws G.KStruct
  /-- Actual rates after suppressing the private paths. -/
  q : G.PPath → ℝ
  /-- The rates are valid biases. -/
  bias : IsBias q
  /-- Each rate is bounded below at the scale of a whole path. -/
  lower : ∀ a, d * G.tau μ ^ 3 ≤ q a
  /-- No actual rate exceeds twice its nominal value. -/
  upper : ∀ w i, G.armRate q w i ≤ 2 * T.rate w (G.tau μ) i
  /-- The absolute error is proportional to the tolerance. -/
  dist : ∀ w i, |G.armRate q w i - T.rate w (G.tau μ) i| ≤ 108 * T.tolerance ε μ
  /-- The trace is exactly the restored law. -/
  trace : lawComap G.kStructEmb μ = G.without base q ∅

private theorem ratio_lt {x y : ℝ} (hy : 0 < y) (h : (x / y) ^ 2 < 1) : x < y :=
  (div_lt_one hy).mp ((le_abs_self _).trans_lt ((sq_lt_one_iff_abs_lt_one _).mp h))

private theorem side_tests {x y u v s t : ℝ} (hy : 0 < y) (hv : 0 < v) (ht : 0 < t)
    (h : (6 * x / y) ^ 2 + (u / v) ^ 2 + (s / t) ^ 2 < 1) : x < y ∧ u < v ∧ s < t := by
  have h' := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h
  have hx := ratio_lt hy (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h')
  exact ⟨by linarith only [hx, hy], ratio_lt hv (lt_of_le_of_lt
    (le_add_of_nonneg_left (sq_nonneg _)) h'), ratio_lt ht (lt_of_le_of_lt
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))) h)⟩

namespace Checks

variable (h : T.Checks ε μ)
include h

private theorem side_gap (x y : G.Struct) (hne : x ≠ y) :
    0 < 1 - connProb μ (G.structEmb x) (G.structEmb y) ^ 2 := by
  have hp := connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond)
    (G.structEmb x) (G.structEmb y)
  exact sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr
    (by rw [abs_of_nonneg hp.1]; exact h.distinct _ _ hne))

private theorem passes_path (hz : μ ∈ zeroFace G.forbiddenEvent) (a : G.PPath)
    {r : Fin 4 → ℝ} {δ : ℝ}
    (hc : ∀ i j, |connProb (lawComap (G.quad a) μ) i j - connProb (bondSquareLaw r) i j| ≤ δ) :
    PassesPathTests G.endB G.endW (lawComap G.structEmb μ) a r δ := by
  have hz' (E : Set (Setoid (Fin 4)))
      (he : E ⊆ diagBlockEvent 1 3 0 2 ∪ diagBlockEvent 2 0 1 3) :
      lawProb (lawComap (G.quad a) μ) E = 0 := by
    rw [lawProb_lawComap, lawProb_eq_zero_iff
      (nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ h.bond))]
    exact fun π hπ => hz π (Set.mem_iUnion.mpr ⟨a, he hπ⟩)
  have heq : lawComap (quadEmb G.endB G.endW a) (lawComap G.structEmb μ) =
      lawComap (G.quad a) μ := (lawComap_comp _ _ _).symm
  refine ⟨by rw [heq]; exact hc, ?_, ?_, ?_⟩
  · rw [heq]; exact hz' _ Set.subset_union_left
  · rw [heq]; exact hz' _ Set.subset_union_right
  intro k hb hw
  have hk := (G.mem_others (a := a) (k := k)).mpr ⟨hb, hw⟩
  obtain ⟨hy, hv, ht⟩ := h.side a k hk
  have h₀ : 0 < 1 - connProb μ (G.quad a 0) (G.quad a 1) ^ 2 :=
    h.side_gap (.inl (G.endB a)) (.inr (a, 0)) Sum.inl_ne_inr
  have h₁ : 0 < 1 - connProb μ (G.quad a 3) (G.quad a 2) ^ 2 :=
    h.side_gap (.inl (G.endW a)) (.inr (a, 1)) Sum.inl_ne_inr
  have hs := h.side_lt a hk
  unfold StepGeom.sideRatio at hs
  dsimp only at hs
  have htest := side_tests hy (mul_pos h₀ hv) (mul_pos h₁ ht) hs
  simp only [twoAnchorY_def, connProb_lawComap]
  exact htest

private theorem rate_floor (hd : ∀ a, 2 * d ≤ (T.pathD a : ℝ) ^ 3) (a : G.PPath) :
    2 * (d * G.tau μ ^ 3) ≤ T.bias (G.tau μ) a ^ 3 := by
  rw [bias, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd a) (pow_nonneg h.tau_pos.le _)

private theorem dist_le_floor (hsmall : 108 * (ε : ℝ) ≤ d) :
    108 * T.tolerance ε μ ≤ d * G.tau μ ^ 3 := by
  refine (mul_le_mul_of_nonneg_left h.tol_le_cube (by norm_num : (0 : ℝ) ≤ 108)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall (pow_nonneg h.tau_pos.le _)

private theorem path_gap (hd : ∀ a, 2 * d ≤ (T.pathD a : ℝ) ^ 3) (hsmall : 108 * (ε : ℝ) ≤ d)
    (a : G.PPath) : 2 * (18 * Real.sqrt (T.pathError μ)) < T.bias (G.tau μ) a := by
  obtain ⟨h₀, h₁⟩ := T.bias_mem_Icc h.tau_mem a
  have hpow := pow_le_of_le_one h₀ (h₁.trans (by norm_num)) (by decide : (3 : ℕ) ≠ 0)
  linarith only [h.rate_floor hd a, h.dist_le_floor hsmall, h.sqrt_lt, h.tol_pos, hpow]

private theorem paths (hz : μ ∈ zeroFace G.forbiddenEvent)
    (hd : ∀ a, 2 * d ≤ (T.pathD a : ℝ) ^ 3) (hsmall : 108 * (ε : ℝ) ≤ d)
    (hε : (ε : ℝ) ≤ 1 / 1000) :
    ∃ β ∈ bondLaws G.KStruct, ∃ r : G.PPath → Fin 3 → ℝ,
      (∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1 ∧
        |r a i - T.bias (G.tau μ) a| ≤ 36 * T.tolerance ε μ) ∧
      lawComap G.structEmb μ = addPrivatePaths G.endB G.endW r β := by
  choose v hv hf hc using h.clipped
  let δ := 18 * Real.sqrt (T.pathError μ)
  have hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 32) := by
    unfold δ
    exact ⟨by positivity, by linarith only [h.sqrt_lt, h.tol_le, hε]⟩
  have hlt (x y) (hne : x ≠ y) : connProb (lawComap G.structEmb μ) x y < 1 := by
    rw [connProb_lawComap]; exact h.distinct _ _ hne
  have hg (a) (i : Fin 3) : 2 * δ < v a i.castSucc := by
    rw [hf]; exact h.path_gap hd hsmall a
  obtain ⟨β, hβ, r, hr, ht⟩ := PassesPathTests.exists_eq_addPrivatePaths G.endB_ne_endW
    G.endPair_injective (lawComap_mem_bondLaws _ h.bond) hlt hv (fun _ => hδ) hg
    (fun a => h.passes_path hz a (hc a))
  refine ⟨β, hβ, r, fun a i => ⟨(hr a i).1, ?_⟩, ht⟩
  have he := (hr a i).2
  rw [hf] at he
  unfold δ at he
  linarith only [he, h.sqrt_lt]

/-- On the exact face, recover a bond background and all effective arm rates. -/
theorem recover (hz : μ ∈ zeroFace G.forbiddenEvent) (hd₀ : 0 < d)
    (hd : ∀ a, 2 * d ≤ (T.pathD a : ℝ) ^ 3) (hsmall : 108 * (ε : ℝ) ≤ d)
    (hε : (ε : ℝ) ≤ 1 / 1000) : Nonempty (RecoveredStep T ε μ d) := by
  obtain ⟨β, hβ, r, hr, he⟩ := h.paths hz hd hsmall hε
  let q (a : G.PPath) := r a 0 * r a 1 * r a 2
  have hq (a) : q a ∈ Set.Icc (0 : ℝ) 1 := by
    have hf (i) := (hr a i).1
    exact ⟨mul_nonneg (mul_nonneg (hf 0).1 (hf 1).1) (hf 2).1,
      (mul_le_of_le_one_left (hf 2).1
        ((mul_le_of_le_one_left (hf 1).1 (hf 0).2).trans (hf 1).2)).trans (hf 2).2⟩
  have hdist (a) : |q a - T.bias (G.tau μ) a ^ 3| ≤ 108 * T.tolerance ε μ := by
    have hb := T.bias_mem_Icc h.tau_mem a
    exact (three_mul_sub_cube_le ⟨hb.1, hb.2.trans (by norm_num)⟩ (hr a 1).1 (hr a 2).1
      (hr a 0).2 (hr a 1).2 (hr a 2).2).trans_eq (by ring)
  refine ⟨⟨h, hd₀, β, hβ, q, hq, ?_, ?_, fun w i => hdist ⟨w, i⟩, ?_⟩⟩
  · intro a
    linarith only [(abs_le.mp (hdist a)).1, h.rate_floor hd a, h.dist_le_floor hsmall]
  · intro w i
    change q ⟨w, i⟩ ≤ 2 * T.bias (G.tau μ) ⟨w, i⟩ ^ 3
    linarith only [(abs_le.mp (hdist ⟨w, i⟩)).2, h.rate_floor hd ⟨w, i⟩,
      h.dist_le_floor hsmall, h.tol_pos]
  · change lawComap (G.structEmb ∘ Sum.inl) μ = _
    rw [lawComap_comp, he, G.trace_paths]

end Checks

end Percolation.BondPair.StepTemplate
