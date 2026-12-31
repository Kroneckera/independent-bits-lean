/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.CrossError

/-!
# Soundness of one arity step

A single rational tolerance works for all input degrees and coefficients. On the exact face
the error of the normalized polynomial is smaller than the positive margin read from the
value leaf. Off the face, the square residual controls the forbidden mass.
See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open PosetLaws Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

namespace StepTemplate

variable {G : StepGeom} {T : StepTemplate G} {μ : G.PreLaw}

private theorem reindex {X Y : Type*} [Finite Y] (e : X ≃ Y) (ν : Setoid Y → ℝ)
    (σ : Setoid X) : lawComap e ν σ = ν (σ.comap e.symm) := by
  rw [lawComap_apply_eq_lawProb, ← lawProb_singleton ν (σ.comap e.symm)]
  congr 1
  ext π
  change π.comap e = σ ↔ π = σ.comap e.symm
  constructor
  · rintro rfl
    exact Setoid.ext fun x y => by simp only [Setoid.comap_rel, Equiv.apply_symm_apply]
  · rintro rfl
    exact Setoid.ext fun x y => by simp only [Setoid.comap_rel, Equiv.symm_apply_apply]

private theorem input_error {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ π, |T.estimate μ π - G.marginal μ π| ≤ δ) (v : MargVar G.msIn) :
    |T.evalMargHat μ v - evalMarg G.msIn (lawComap G.oldEmb μ) v| ≤ δ := by
  have ha : lawComap G.fA (lawComap G.oldEmb μ) = lawComap (finSuccEquiv G.m) (G.marginal μ) := by
    rw [StepGeom.marginal, ← lawComap_comp, ← lawComap_comp]
    congr 1
    funext i
    change G.oldEmb (G.fA i) = G.oldEmb (G.fA ((finSuccEquiv _).symm (finSuccEquiv _ i)))
    rw [Equiv.symm_apply_apply]
  change Setoid (Fin (G.m + 1)) ⊕ MargVar G.rest at v
  rcases v with π | v
  · change |lawComap (finSuccEquiv G.m) (T.estimate μ) π -
      lawComap G.fA (lawComap G.oldEmb μ) π| ≤ δ
    rw [ha, reindex, reindex]
    exact he _
  · change |evalMarg G.rest (lawComap G.oldEmb μ) v - evalMarg G.rest (lawComap G.oldEmb μ) v| ≤ δ
    rwa [sub_self, abs_zero]

private theorem positive_of_close {V : Type*} {P : PolyList V} {D : ℕ} (hd : P.degree ≤ D)
    {x y : V → ℝ} {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i, |x i - y i| ≤ v / 2) (h : v / 2 < P.eval x / normScale D P) : 0 < P.eval y := by
  have hx (i) : |x i| ≤ 2 := by
    have hh := abs_le.mp (he i)
    exact abs_le.mpr ⟨by linarith only [hh.1, (hy i).1, hv.2],
      by linarith only [hh.2, (hy i).2, hv.2]⟩
  have hy' (i) : |y i| ≤ 2 := by rw [abs_of_nonneg (hy i).1]; exact (hy i).2.trans (by norm_num)
  have hdiff := abs_eval_sub_le_normScale hd hx hy' (div_nonneg hv.1 zero_le_two) he
  have hs : 0 < (normScale D P : ℝ) := Nat.cast_pos.mpr (normScale_pos _ _)
  have hh := (lt_div_iff₀ hs).mp h
  linarith only [(abs_le.mp hdiff).2, hh]

private theorem exists_floor (T : StepTemplate G) :
    ∃ d : ℝ, 0 < d ∧ ∀ a, 2 * d ≤ (T.pathD a : ℝ) ^ 3 := by
  rcases isEmpty_or_nonempty G.PPath with h | h
  · exact ⟨1, zero_lt_one, fun a => isEmptyElim a⟩
  obtain ⟨a, -, ha⟩ := univ.exists_min_image (fun a => (T.pathD a : ℝ) ^ 3) univ_nonempty
  exact ⟨_, half_pos (pow_pos (T.pathD_pos a) 3), fun b =>
    (mul_div_cancel₀ _ (two_ne_zero (α := ℝ))).le.trans (ha b (mem_univ _))⟩

private theorem choose_eps {d C : ℝ} (hd : 0 < d) (hC : 0 < C) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) ≤ 1 / 1000 ∧ 108 * (ε : ℝ) ≤ d ∧ C * (ε : ℝ) ≤ 1 / 2 := by
  obtain ⟨ε, hp, hs⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (1 / 1000) (min (d / 108) ((1 / 2) / C)) by positivity)
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hs.le
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h₂
  exact ⟨ε, Rat.cast_pos.mp hp, h₁, (le_div_iff₀' (by norm_num)).mp h₂,
    (le_div_iff₀' hC).mp h₃⟩

/-- On the zero face the estimated input readings are within half a value leaf of the truth. -/
theorem exists_input_bound (T : StepTemplate G) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ {μ : G.PreLaw}, T.Checks ε μ → μ ∈ zeroFace G.forbiddenEvent →
      ∀ v, |T.evalMargHat μ v - evalMarg G.msIn (lawComap G.oldEmb μ) v| ≤ G.valLeaf μ / 2 := by
  obtain ⟨d, hd, hlow⟩ := T.exists_floor
  obtain ⟨C, hC, hc⟩ := T.exists_estimate_bound hd
  obtain ⟨ε, hp, hsmall, hε, hbound⟩ := choose_eps hd hC
  refine ⟨ε, hp, ?_⟩
  intro μ h hz
  obtain ⟨R⟩ := h.recover hz hd hlow hε hsmall
  refine input_error (div_nonneg h.val_pos.le zero_le_two) fun π => (hc R π).trans ?_
  rw [← mul_assoc, div_eq_inv_mul, ← one_div]
  exact mul_le_mul_of_nonneg_right hbound h.val_pos.le

end StepTemplate

/-- A positive chart controls the mass of the forbidden event. If that event is null,
the input polynomial is positive on the original labels of the same network. -/
theorem StepTemplate.exists_step_sound {G : StepGeom} (T : StepTemplate G) :
    ∃ (ε : ℚ) (C : ℝ), 0 < ε ∧ 0 < C ∧
      ∀ (D : ℕ) (P : PolyList (MargVar G.msIn)), P.degree ≤ D →
        ∀ μ ∈ bondLaws (Fin G.n₀), T.PassesChart ε D P μ →
          lawProb μ G.forbiddenEvent ≤ C * Real.sqrt (T.pathError μ) ∧
          (μ ∈ zeroFace G.forbiddenEvent →
            0 < P.eval (evalMarg G.msIn (lawComap G.oldEmb μ))) := by
  obtain ⟨ε, hε, he⟩ := T.exists_input_bound
  refine ⟨ε, 576 + Fintype.card G.PPath * 180, hε, by positivity, ?_⟩
  intro D P hd μ hμ h
  have ht := h.checks hε hμ
  refine ⟨ht.forbidden_le, fun hz => ?_⟩
  have hν := bondLaws_subset_bondClosure _ (lawComap_mem_bondLaws G.oldEmb hμ)
  exact StepTemplate.positive_of_close hd ⟨h.val_pos.le, ht.val_le_one⟩
    (evalMarg_mem_Icc G.msIn hν) (he ht hz) h.half_lt

end Percolation.BondPair
