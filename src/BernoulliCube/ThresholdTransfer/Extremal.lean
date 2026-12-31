/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.BiasPaths
public import BernoulliCube.Variance
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Increasing one mean subject to a bound on another

Follow a path to a word along which the objective stays above its starting value. Either the
word is feasible or the path crosses the constraint. A quadratic test for functions of uniformly
bounded variance follows by taking the constraint to be a bound on the mean. See `GUIDE.md` §17.
-/

@[expose] public section

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A feasible bias vector can be replaced without decreasing the objective by one for which
all coordinates are pinned or the mean constraint is tight. -/
theorem exists_isBias_tight_or_pinned {p : ι → ℝ} (hp : IsBias p) (f g : (ι → Bool) → ℝ)
    {c : ℝ} (hpg : bernExp p g ≤ c) :
    ∃ q : ι → ℝ, IsBias q ∧ bernExp p f ≤ bernExp q f ∧ bernExp q g ≤ c ∧
      (bernExp q g = c ∨ ∀ i, q i = 0 ∨ q i = 1) := by
  obtain ⟨ω, h⟩ := exists_joinedIn_ite hp (f := fun x => -f x) le_rfl
  have hpath (t : unitInterval) : IsBias (h.somePath t) ∧
      bernExp p f ≤ bernExp (h.somePath t) f := by
    obtain ⟨hq, hqf⟩ := h.somePath_mem t
    exact ⟨hq, by simpa only [bernExp_neg, neg_le_neg_iff] using hqf⟩
  rcases le_total (bernExp (h.somePath 1) g) c with hend | hend
  · refine ⟨_, (hpath 1).1, (hpath 1).2, hend, .inr fun i => ?_⟩
    rw [Path.target]
    cases ω i <;> simp
  · have hstart : bernExp (h.somePath 0) g ≤ c := by rwa [Path.source]
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1
      ((continuous_bernExp g).comp h.somePath.continuous)
      (show c ∈ Set.Icc _ _ from ⟨hstart, hend⟩)
    exact ⟨_, (hpath t).1, (hpath t).2, le_of_eq ht, .inl ht⟩

private theorem posPart_quad_le_sub_sq {y a u : ℝ} (hu : 0 ≤ u) :
    max (y - a) 0 ^ 2 - 2 * u * max (y - a) 0 ≤ (y - (a + u)) ^ 2 - u ^ 2 := by
  rw [show y - (a + u) = (y - a) - u by ring]
  rcases le_total (y - a) 0 with h | h
  · rw [max_eq_right h]
    have h2 : ((y - a) - u) ^ 2 - u ^ 2 = (y - a) * ((y - a) - 2 * u) := by ring
    rw [h2]
    have h3 : (y - a) - 2 * u ≤ 0 := by linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h h3]
  · rw [max_eq_left h]
    exact le_of_eq (by ring)

private theorem bernExp_quad_le_of_pinned {q : ι → ℝ} {Y : (ι → Bool) → ℝ} {a u : ℝ}
    (hu : 0 ≤ u) (hq : ∀ i, q i = 0 ∨ q i = 1) (hY : bernExp q Y ≤ a + u) :
    bernExp q (fun ω => max (Y ω - a) 0 ^ 2 - 2 * u * max (Y ω - a) 0) ≤ 0 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ι → Bool, q = fun i => if ω i then 1 else 0 :=
    ⟨fun i => decide (q i = 1), funext fun i => by rcases hq i with h | h <;> simp [h]⟩
  subst hω
  rw [bernExp_ite_word] at hY ⊢
  have hm0 : 0 ≤ max (Y ω - a) 0 := le_max_right _ _
  have hmu : max (Y ω - a) 0 ≤ u := max_le (by linarith) hu
  nlinarith [mul_nonneg hm0 (show (0 : ℝ) ≤ 2 * u - max (Y ω - a) 0 by linarith)]

private theorem bernExp_quad_le_of_tight {q : ι → ℝ} {Y : (ι → Bool) → ℝ} {a u : ℝ}
    (hu : 0 ≤ u) (hq : IsBias q) (hY : bernExp q Y = a + u) (hv : bernCov q Y Y ≤ u ^ 2) :
    bernExp q (fun ω => max (Y ω - a) 0 ^ 2 - 2 * u * max (Y ω - a) 0) ≤ 0 := by
  have hmono := bernExp_mono hq (f := fun ω => max (Y ω - a) 0 ^ 2 - 2 * u * max (Y ω - a) 0)
    (g := fun x => (Y x - (a + u)) ^ 2 - u ^ 2) fun x => posPart_quad_le_sub_sq (y := Y x) hu
  have h2 : bernExp q (fun x => (Y x - (a + u)) ^ 2 - u ^ 2) = bernCov q Y Y - u ^ 2 := by
    rw [bernExp_sub q (fun x => (Y x - (a + u)) ^ 2) (fun _ => u ^ 2), bernExp_const,
      bernExp_sub_sq_eq, hY, sub_self]
    ring
  exact hmono.trans (h2.trans_le (sub_nonpos.mpr hv))

/-- A uniform variance bound controls the second moment of the excess above any level at
most one standard-deviation bound below the mean, in terms of its first moment. -/
theorem bernExp_posPart_quad_le_zero {p : ι → ℝ} (hp : IsBias p) {Y : (ι → Bool) → ℝ}
    {u a : ℝ} (hu : 0 ≤ u) (hY : bernExp p Y ≤ a + u)
    (hvar : ∀ q : ι → ℝ, IsBias q → bernCov q Y Y ≤ u ^ 2) :
    bernExp p (fun ω => max (Y ω - a) 0 ^ 2 - 2 * u * max (Y ω - a) 0) ≤ 0 := by
  obtain ⟨q, hq, hle, hmean, ht | hpinned⟩ := exists_isBias_tight_or_pinned hp
    (fun ω => max (Y ω - a) 0 ^ 2 - 2 * u * max (Y ω - a) 0) Y hY
  · exact hle.trans (bernExp_quad_le_of_tight hu hq ht (hvar q hq))
  · exact hle.trans (bernExp_quad_le_of_pinned hu hpinned hmean)

end BernoulliCube
