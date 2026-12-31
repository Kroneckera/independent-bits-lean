/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.Rectangular.FibresDisjoint

/-!
# Full column rank of rectangular star readings

See `GUIDE.md` §10. The first marginal and a rectangular family of paired readings
recover the signed law on `Option B`. Each arm may be sampled in its own infinite subset
of the half-open unit interval. Cubes of small positive rationals give an invertible minor.
-/

@[expose] public section

open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {B : Type*} [Fintype B] [DecidableEq B]

section Evaluation

variable (C : Finset B) {h l : ℕ} (t : Fin h → B → ℝ) (s : Fin l → Option C → ℝ)

/-- The old marginal and all readings on a rectangular grid of pairs of stars. -/
noncomputable def rectEvalMap :
    (Setoid (Option B) → ℝ) →ₗ[ℝ] (Setoid B ⊕ (Fin h × Fin l) → ℝ) where
  toFun μ := Sum.elim (lawComap some μ) fun p => pairedResponse (extB (t p.1)) (extT C (s p.2)) μ
  map_add' μ ν := by
    funext r
    cases r <;> simp only [Sum.elim_inl, Sum.elim_inr, lawComap_add, map_add, Pi.add_apply]
  map_smul' a μ := by
    funext r
    cases r <;> simp only [Sum.elim_inl, Sum.elim_inr, lawComap_smul, map_smul, Pi.smul_apply,
      RingHom.id_apply]

/-- The first group of coordinates is the old marginal. -/
@[simp] theorem rectEvalMap_inl (μ : Setoid (Option B) → ℝ) (σ : Setoid B) :
    rectEvalMap C t s μ (.inl σ) = lawComap some μ σ := rfl

/-- The second group consists of paired responses. -/
@[simp] theorem rectEvalMap_inr (μ : Setoid (Option B) → ℝ) (p : Fin h × Fin l) :
    rectEvalMap C t s μ (.inr p) = pairedResponse (extB (t p.1)) (extT C (s p.2)) μ := rfl

/-- Matrix of the rectangular evaluation map in the standard bases. -/
noncomputable def rectMatrix : Matrix (Setoid B ⊕ (Fin h × Fin l)) (Setoid (Option B)) ℝ :=
  LinearMap.toMatrix' (rectEvalMap C t s)

/-- A column is the reading of a point mass. -/
theorem rectMatrix_apply (r : Setoid B ⊕ (Fin h × Fin l)) (π : Setoid (Option B)) :
    rectMatrix C t s r π = rectEvalMap C t s (Pi.single π 1) r :=
  LinearMap.toMatrix'_apply _ _ _

/-- Marginal rows are the incidence matrix of restriction. -/
@[simp] theorem rectMatrix_inl (σ : Setoid B) (π : Setoid (Option B)) :
    rectMatrix C t s (.inl σ) π = if π.comap some = σ then 1 else 0 := by
  rw [rectMatrix_apply, rectEvalMap_inl, lawComap_apply_eq_lawProb, lawProb_single]
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

/-- A paired row evaluates the corresponding response on each point mass. -/
@[simp] theorem rectMatrix_inr (p : Fin h × Fin l) (π : Setoid (Option B)) :
    rectMatrix C t s (.inr p) π =
      pairedResponse (extB (t p.1)) (extT C (s p.2)) (Pi.single π 1) := by
  rw [rectMatrix_apply, rectEvalMap_inr]

/-- Matrix evaluation computes precisely the rectangular readings. -/
theorem rectMatrix_mulVec (μ : Setoid (Option B) → ℝ) :
    (rectMatrix C t s).mulVec μ = rectEvalMap C t s μ :=
  LinearMap.toMatrix'_mulVec _ _

end Evaluation

variable [Nonempty B]

/-- Samples separating the two kinds of fibres give an injective rectangular map. -/
theorem injective_rectEvalMap_of_separates {C : Finset B} {h l : ℕ} {t : Fin h → B → ℝ}
    {s : Fin l → Option C → ℝ} (ht : Rectangular.SeparatesFibres C t)
    (hs : Rectangular.SeparatesPoints s) : Function.Injective (rectEvalMap C t s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro μ hμ
  exact Rectangular.eq_zero_of_samples ht hs (funext fun σ => congrFun hμ (.inl σ))
    (fun i j => congrFun hμ (.inr (i, j)))

/-- **Full rectangular rank.** The rates are chosen independently in prescribed infinite
coordinate sets in `[0, 1)`. The overlap may be the whole first star. -/
theorem exists_injective_rectEvalMap (C : Finset B) (hC : C.Nonempty)
    {S : B → Set ℝ} (hS : ∀ b, (S b).Infinite) (hS₁ : ∀ b, S b ⊆ Set.Ico 0 1)
    {S' : Option {b // b ∈ C} → Set ℝ} (hS' : ∀ x, (S' x).Infinite)
    (hS₁' : ∀ x, S' x ⊆ Set.Ico 0 1) :
    ∃ (t : Fin (rectH (Fintype.card B) C.card) → B → ℝ)
      (s : Fin (rectL C.card) → Option {b // b ∈ C} → ℝ),
      (∀ i b, t i b ∈ S b) ∧ (∀ j x, s j x ∈ S' x) ∧ Function.Injective (rectEvalMap C t s) := by
  obtain ⟨t, ht, ht'⟩ := Rectangular.exists_fibre_samples C hC hS hS₁
  obtain ⟨s, hs, hs'⟩ := Rectangular.exists_point_samples C hS' hS₁'
  exact ⟨t, s, ht, hs, injective_rectEvalMap_of_separates ht' hs'⟩

private theorem small_rat_cubes {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ U : Set ℝ, U.Infinite ∧ U ⊆ Set.Ico 0 1 ∧
      ∀ x ∈ U, ∃ d : ℚ, (0 < d ∧ (d : ℝ) < δ) ∧ x = (d : ℝ) ^ 3 := by
  obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn hδ0
  have hr : (0 : ℚ) < r := by exact_mod_cast hr0
  have hc : StrictMono fun x : ℝ => x ^ 3 := (show Odd 3 from ⟨1, rfl⟩).strictMono_pow
  let f := fun d : ℚ => (d : ℝ) ^ 3
  have hi : Function.Injective f := hc.injective.comp Rat.cast_injective
  refine ⟨f '' Set.Ioo 0 r, (Set.Ioo_infinite hr).image hi.injOn, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    have hlo : 0 < (d : ℝ) := by exact_mod_cast hd.1
    have hhi := (Rat.cast_lt.mpr hd.2).trans (hrδ.trans hδ1)
    exact ⟨(pow_pos hlo _).le, (hc hhi).trans_eq (one_pow _)⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨d, ⟨hd.1, (Rat.cast_lt.mpr hd.2).trans hrδ⟩, rfl⟩

/-- **Rational-cube minor.** Positive rational biases below `δ` can be chosen so that the
rectangular matrix at their cubes has a nonsingular square row minor of full column size. -/
theorem exists_rectangular_ratCube_minor (C : Finset B) (hC_pos : 1 ≤ C.card)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (dB : Fin (rectH (Fintype.card B) C.card) → B → ℚ)
      (dT : Fin (rectL C.card) → Option {b : B // b ∈ C} → ℚ)
      (rowSel : Setoid (Option B) →
        Setoid B ⊕ (Fin (rectH (Fintype.card B) C.card) × Fin (rectL C.card))),
      (∀ i b, 0 < dB i b ∧ (dB i b : ℝ) < δ) ∧
      (∀ j x, 0 < dT j x ∧ (dT j x : ℝ) < δ) ∧
      ((rectMatrix C (fun i b => (dB i b : ℝ) ^ 3)
        (fun j x => (dT j x : ℝ) ^ 3)).submatrix rowSel id).det ≠ 0 := by
  obtain ⟨U, hU, hU₁, hd⟩ := small_rat_cubes hδ0 hδ1
  obtain ⟨t, s, ht, hs, hi⟩ := exists_injective_rectEvalMap (S := fun _ => U) (S' := fun _ => U)
    C (Finset.card_pos.mp hC_pos) (fun _ => hU) (fun _ => hU₁) (fun _ => hU) (fun _ => hU₁)
  choose dB hdB heB using fun i b => hd _ (ht i b)
  choose dT hdT heT using fun j x => hd _ (hs j x)
  have hm : Function.Injective (rectMatrix C t s).mulVec := by
    rw [show (rectMatrix C t s).mulVec = rectEvalMap C t s from funext (rectMatrix_mulVec C t s)]
    exact hi
  obtain ⟨rows, hdet⟩ := exists_points_det_ne_zero_of_linearIndependent
    (Matrix.mulVec_injective_iff.mp hm)
  refine ⟨dB, dT, rows, hdB, hdT, ?_⟩
  rw [← funext (fun i => funext (heB i)), ← funext (fun j => funext (heT j))]
  exact hdet

end Percolation.BondPair
