/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance

/-!
# An event between two events that keeps their independences

Statement in words: let `F ⊆ L` be increasing events of independent bits with biases in `(0, 1)`.
There is an increasing event `Z` with `F ⊆ Z ⊆ L` that is uncorrelated with every increasing event
that is uncorrelated with `F` or with `L` (`exists_isUpperSet_between`). For two events,
uncorrelated is the same as independent. Proof: set the bits that do not matter for `L` to `1`,
and let `Z` be the event that `F` occurs after this change; a bit that matters for `Z` matters for
`F` and for `L`.

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open Function BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- **Between two events**: between increasing events `F ⊆ L` there is an increasing event `Z`
that is uncorrelated with every increasing event uncorrelated with `F` or with `L`. -/
theorem exists_isUpperSet_between (hp : FullSupport p) {F L : Set (ι → Bool)}
    (hF : IsUpperSet F) (hL : IsUpperSet L) (hFL : F ⊆ L) :
    ∃ Z, IsUpperSet Z ∧ F ⊆ Z ∧ Z ⊆ L ∧ ∀ W, IsUpperSet W →
      (bernCov p (F.indicator 1) (W.indicator 1) = 0 ∨
        bernCov p (L.indicator 1) (W.indicator 1) = 0) →
      bernCov p (Z.indicator 1) (W.indicator 1) = 0 := by
  classical
  -- `c x` is the word `x` with the bits that do not matter for `L` set to `1`
  let c : (ι → Bool) → ι → Bool := fun x i => if ∃ y, IsPivotal L i y then x i else true
  have hc : ∀ x, x ≤ c x := fun x i => by
    dsimp only [c]
    split_ifs
    exacts [le_rfl, Bool.le_true _]
  have hcm : Monotone c := fun x y hxy i => by
    dsimp only [c]
    split_ifs
    exacts [hxy i, le_rfl]
  have hZ : IsUpperSet {x | c x ∈ F} := fun x y hxy hx => hF (hcm hxy) hx
  -- a bit that matters for `Z` matters for `L` and for `F`
  have hpiv : ∀ i x, IsPivotal {x | c x ∈ F} i x →
      (∃ y, IsPivotal L i y) ∧ ∃ y, IsPivotal F i y := fun i x hx => by
    by_cases h : ∃ y, IsPivotal L i y
    · refine ⟨h, c x, ?_⟩
      have hcu : ∀ b, c (update x i b) = update (c x) i b := fun b => by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [c, h]
        · simp [c, hj]
      simpa only [IsPivotal, Set.mem_ofPred_eq, hcu] using hx
    · have hcu : ∀ b, c (update x i b) = c x := fun b => by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [c, h]
        · simp [c, hj]
      simp [IsPivotal, hcu] at hx
  refine ⟨{x | c x ∈ F}, hZ, fun x hx => hF (hc x) hx, fun x hx => ?_, fun W hW h => ?_⟩
  · have h1 := dependsOn_indicator_setOf_isPivotal L (x := x) (y := c x) fun i hi => by
      have hi' : ∃ y, IsPivotal L i y := hi
      simp only [c, hi', ite_true]
    by_contra hxL
    simp [hxL, hFL hx] at h1
  · rw [bernCov_indicator_eq_zero_iff hp hZ hW]
    intro i
    by_contra! hne
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hne
    obtain ⟨h1, h2⟩ := hpiv i x hx
    rcases h with h | h
    · rw [bernCov_indicator_eq_zero_iff hp hF hW] at h
      exact (h i).elim (fun h => h2.elim h) fun h => h y hy
    · rw [bernCov_indicator_eq_zero_iff hp hL hW] at h
      exact (h i).elim (fun h => h1.elim h) fun h => h y hy

end PosetLaws.Tools
