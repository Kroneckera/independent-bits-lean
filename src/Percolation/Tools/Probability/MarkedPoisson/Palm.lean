/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Marked

/-!
# Insertion of a marked atom

A sum over distinguished atoms is evaluated by inserting a fresh atom and
integrating its two marks independently.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- A bounded, a.e.-strongly-measurable, nonnegative function on a finite measure is integrable. -/
theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} {C : ℝ} (hg : AEStronglyMeasurable g μ)
    (h0 : ∀ x, 0 ≤ g x) (hC : ∀ x, g x ≤ C) : Integrable g μ :=
  Integrable.of_mem_Icc 0 C hg.aemeasurable (ae_of_all _ fun x => ⟨h0 x, hC x⟩)

/-- Change of variables along a measure-preserving map. -/
private theorem integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν)
    {G : β → ℝ} (hG : AEStronglyMeasurable G ν) :
    ∫ x, G (φ x) ∂μ = ∫ y, G y ∂ν := by
  have hG' : AEStronglyMeasurable G (Measure.map φ μ) := by rw [h.map_eq]; exact hG
  calc ∫ x, G (φ x) ∂μ = ∫ y, G y ∂(Measure.map φ μ) :=
        (integral_map h.measurable.aemeasurable hG').symm
    _ = ∫ y, G y ∂ν := by rw [h.map_eq]

/-- Coordinate permutations of the unit cube preserve its uniform measure. -/
private theorem measurePreserving_perm_cube (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun g : Fin n → ℝ => g ∘ ρ) (unitCubeMeas n) (unitCubeMeas n) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin n => volume.restrict (Set.Ioo (0 : ℝ) 1)) ρ.symm
  have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) ρ.symm) =
      fun g : Fin n → ℝ => g ∘ ρ := by
    funext g i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  rw [hfun] at h
  exact h

/-- Simultaneous coordinate permutation of both cube coordinates preserves the product measure. -/
theorem measurePreserving_perm_pair (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (q.1 ∘ ρ, q.2 ∘ ρ))
      ((unitCubeMeas n).prod (unitCubeMeas n)) ((unitCubeMeas n).prod (unitCubeMeas n)) :=
  (measurePreserving_perm_cube n ρ).prod (measurePreserving_perm_cube n ρ)

/-- Splitting the first coordinate of a unit cube: `(0,1) × (0,1)^m ≃ (0,1)^(m+1)`. -/
private theorem measurePreserving_cons_cube (m : ℕ) :
    MeasurePreserving (fun q : ℝ × (Fin m → ℝ) => (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (unitCubeMeas m)) (unitCubeMeas (m + 1)) := by
  have h := MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) => ℝ) 0)
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0)
  have hfun : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm =
      fun q : ℝ × (Fin m → ℝ) => (Fin.cons q.1 q.2 : Fin (m + 1) → ℝ) := by
    funext q
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp [Fin.insertNthEquiv, Fin.insertNth_zero']
  rw [hfun] at h
  exact h

/-- Swapping the two middle factors of a product of four measures. -/
theorem measurePreserving_shuffle {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 : MeasurePreserving (fun q : (α × β) × (γ × δ) => (q.1.1, q.1.2, q.2))
      ((μa.prod μb).prod (μc.prod μd)) (μa.prod (μb.prod (μc.prod μd))) :=
    measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 : MeasurePreserving (fun p : α × (β × (γ × δ)) => (p.1, (p.2.1, p.2.2.1), p.2.2.2))
      (μa.prod (μb.prod (μc.prod μd))) (μa.prod ((μb.prod μc).prod μd)) :=
    (MeasurePreserving.id μa).prod
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μb μc μd))
  have h3 : MeasurePreserving (fun p : α × ((β × γ) × δ) => (p.1, (p.2.1.2, p.2.1.1), p.2.2))
      (μa.prod ((μb.prod μc).prod μd)) (μa.prod ((μc.prod μb).prod μd)) :=
    (MeasurePreserving.id μa).prod
      ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))
  have h4 : MeasurePreserving (fun p : α × ((γ × β) × δ) => (p.1, (p.2.1.1, p.2.1.2, p.2.2)))
      (μa.prod ((μc.prod μb).prod μd)) (μa.prod (μc.prod (μb.prod μd))) :=
    (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 : MeasurePreserving (fun p : α × (γ × (β × δ)) => ((p.1, p.2.1), (p.2.2.1, p.2.2.2)))
      (μa.prod (μc.prod (μb.prod μd))) ((μa.prod μc).prod (μb.prod μd)) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc μa μc (μb.prod μd))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Cons-splitting of two cube coordinates: `((0,1)×(0,1)) × ((0,1)^m × (0,1)^m)` maps measure
preservingly to `(0,1)^(m+1) × (0,1)^(m+1)`. -/
theorem measurePreserving_cons_pair (m : ℕ) :
    MeasurePreserving
      (fun q : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
        ((Fin.cons q.1.1 q.2.1 : Fin (m + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (m + 1) → ℝ)))
      (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
        ((unitCubeMeas m).prod (unitCubeMeas m)))
      ((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) :=
  ((measurePreserving_cons_cube m).prod (measurePreserving_cons_cube m)).comp
    (measurePreserving_shuffle _ _ _ _)

/-- An integral of a function bounded by `D` on a probability space, and nonnegative, lies in
`[0, D]`; no measurability is needed for the upper bound. -/
theorem integral_bdd_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {D : ℝ} (h0 : ∀ x, 0 ≤ g x) (hD : ∀ x, g x ≤ D) :
    0 ≤ ∫ x, g x ∂μ ∧ ∫ x, g x ∂μ ≤ D := by
  refine ⟨integral_nonneg h0, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := D)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact hD x)
  rw [probReal_univ, mul_one] at h
  calc ∫ x, g x ∂μ = ‖∫ x, g x ∂μ‖ := (Real.norm_of_nonneg (integral_nonneg h0)).symm
    _ ≤ D := h

/-- Reindexing a sum over placements by a coordinate permutation. -/
theorem sum_comp_perm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (f : (Fin n → E) → ℝ) :
    ∑ π : Fin n → E, f (π ∘ ρ) = ∑ π : Fin n → E, f π :=
  Equiv.sum_comp (Equiv.arrowCongr ρ.symm (Equiv.refl E)) f

omit [Fintype E] in
/-- The weight of a placement is invariant under coordinate permutation. -/
private theorem prod_rate_perm (r : E → ℝ) {n : ℕ} (ρ : Equiv.Perm (Fin n)) (π : Fin n → E) :
    ∏ j, r ((π ∘ ρ) j) = ∏ j, r (π j) :=
  Equiv.prod_comp ρ (fun j => r (π j))

omit [Fintype E] in
/-- Symmetry of `F` moves the integral at position `k` to position `ρ.symm k`. -/
private theorem integral_perm_F
    {F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u k,
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    {n : ℕ} (π : Fin n → E) (k : Fin n) (ρ : Equiv.Perm (Fin n)) :
    ∫ p, F n π p.1 p.2 k ∂((unitCubeMeas n).prod (unitCubeMeas n)) =
      ∫ p, F n (π ∘ ρ) p.1 p.2 (ρ.symm k) ∂((unitCubeMeas n).prod (unitCubeMeas n)) := by
  have key : ∫ x, F n (π ∘ ρ) (x.1 ∘ ρ) (x.2 ∘ ρ) (ρ.symm k)
        ∂((unitCubeMeas n).prod (unitCubeMeas n)) =
      ∫ y, F n (π ∘ ρ) y.1 y.2 (ρ.symm k) ∂((unitCubeMeas n).prod (unitCubeMeas n)) :=
    integral_comp_mp (measurePreserving_perm_pair n ρ) (hmeas n (π ∘ ρ) (ρ.symm k))
  rw [← key]
  exact integral_congr_ae (ae_of_all _ fun p => (hsym n ρ π p.1 p.2 k).symm)

/-- Along the sum over placements, the integral at any position equals the one at `0`. -/
private theorem sum_integral_swap (r : E → ℝ)
    {F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u k,
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (n : ℕ) (k : Fin (n + 1)) :
    ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (n + 1) π p.1 p.2 k ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) =
      ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (n + 1) π p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) := by
  have hk : (Equiv.swap (0 : Fin (n + 1)) k).symm k = 0 := by simp
  calc ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (n + 1) π p.1 p.2 k ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1)))
      = ∑ π : Fin (n + 1) → E,
          (fun σ : Fin (n + 1) → E => (∏ j, r (σ j)) *
            ∫ p, F (n + 1) σ p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))))
            (π ∘ Equiv.swap (0 : Fin (n + 1)) k) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        dsimp only
        rw [integral_perm_F hsym hmeas π k (Equiv.swap (0 : Fin (n + 1)) k), hk,
          prod_rate_perm r (Equiv.swap (0 : Fin (n + 1)) k) π]
    _ = ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (n + 1) π p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) :=
        sum_comp_perm (Equiv.swap (0 : Fin (n + 1)) k) (fun σ => (∏ j, r (σ j)) *
            ∫ p, F (n + 1) σ p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))))

/-- Summing the integrals over all positions gives `n + 1` times the one at `0`. -/
private theorem sum_k_swap (r : E → ℝ)
    {F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ}
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u k,
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (n : ℕ) :
    ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∑ k : Fin (n + 1), ∫ p, F (n + 1) π p.1 p.2 k
          ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) =
      ((n + 1 : ℕ) : ℝ) * ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (n + 1) π p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) := by
  calc ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
        ∑ k : Fin (n + 1), ∫ p, F (n + 1) π p.1 p.2 k
          ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1)))
      = ∑ π : Fin (n + 1) → E, ∑ k : Fin (n + 1), (∏ j, r (π j)) *
          ∫ p, F (n + 1) π p.1 p.2 k ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) :=
        Finset.sum_congr rfl fun π _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin (n + 1), ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
          ∫ p, F (n + 1) π p.1 p.2 k ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) :=
        Finset.sum_comm
    _ = ∑ k : Fin (n + 1), ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
          ∫ p, F (n + 1) π p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) :=
        Finset.sum_congr rfl fun k _ => sum_integral_swap r hsym hmeas n k
    _ = ((n + 1 : ℕ) : ℝ) * ∑ π : Fin (n + 1) → E, (∏ j, r (π j)) *
          ∫ p, F (n + 1) π p.1 p.2 0 ∂((unitCubeMeas (n + 1)).prod (unitCubeMeas (n + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Product form of the iterated cube integral -/

/-- The iterated cube integral equals the integral over the product of two cubes. -/
theorem integral_iter_prod {n : ℕ} (G : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hG : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2)
      ((unitCubeMeas n).prod (unitCubeMeas n))) :
    ∫ s, (∫ u, G s u ∂(unitCubeMeas n)) ∂(unitCubeMeas n) =
      ∫ p, G p.1 p.2 ∂((unitCubeMeas n).prod (unitCubeMeas n)) :=
  (integral_prod (fun p : (Fin n → ℝ) × (Fin n → ℝ) => G p.1 p.2) hG).symm

/-- The `n`-atom Poisson term of a sum over atoms, written as a weighted sum of cube integrals. -/
private theorem poissonTerm_sum_eq (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hint : ∀ n (π : Fin n → E) k,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
        ((unitCubeMeas n).prod (unitCubeMeas n)))
    (n : ℕ) :
    poissonTerm r (fun n π s u => ∑ k : Fin n, F n π s u k) n =
      Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ j, r (π j)) *
          ∑ k : Fin n, ∫ p, F n π p.1 p.2 k ∂((unitCubeMeas n).prod (unitCubeMeas n)) := by
  simp only [poissonTerm]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  have hsum : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ∑ k : Fin n, F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)) :=
    integrable_finsetSum _ fun k _ => hint n π k
  calc ∫ s, (∫ u, ∑ k : Fin n, F n π s u k ∂(unitCubeMeas n)) ∂(unitCubeMeas n)
      = ∫ p, ∑ k : Fin n, F n π p.1 p.2 k ∂((unitCubeMeas n).prod (unitCubeMeas n)) :=
        integral_iter_prod (fun s u => ∑ k : Fin n, F n π s u k) hsum
    _ = ∑ k : Fin n, ∫ p, F n π p.1 p.2 k ∂((unitCubeMeas n).prod (unitCubeMeas n)) :=
        integral_finsetSum _ fun k _ => hint n π k

/-! ### Splitting the first atom off a placement -/

omit [Fintype E] in
/-- The integrand of the first atom's split, viewed on the pair of cube coordinates. -/
private theorem aesm_cons_pair
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
        F (m + 1) (Fin.cons e π') (Fin.cons q.1.1 q.2.1) (Fin.cons q.1.2 q.2.2) 0)
      (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
        ((unitCubeMeas m).prod (unitCubeMeas m))) :=
  (hmeas (m + 1) (Fin.cons e π') 0).comp_measurePreserving (measurePreserving_cons_pair m)

omit [Fintype E] in
/-- The joint integrand of the first atom's split is bounded and measurable. -/
private theorem integrable_cons_pair {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    Integrable
      (fun q : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
        F (m + 1) (Fin.cons e π') (Fin.cons q.1.1 q.2.1) (Fin.cons q.1.2 q.2.2) 0)
      (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
        ((unitCubeMeas m).prod (unitCubeMeas m))) :=
  integrable_of_bdd (aesm_cons_pair F hmeas e m π')
    (fun _ => hF0 (m + 1) (Fin.cons e π') _ _ 0) (fun _ => hFD (m + 1) (Fin.cons e π') _ _ 0)

omit [Fintype E] in
/-- The iterated slice integral agrees almost everywhere with the product-form slice integral. -/
private theorem slice_ae_eq {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    (fun z : ℝ × ℝ => ∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∂(unitCubeMeas m)) =ᵐ[(volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))]
      (fun z : ℝ × ℝ => ∫ p, F (m + 1) (Fin.cons e π') (Fin.cons z.1 p.1) (Fin.cons z.2 p.2) 0
          ∂((unitCubeMeas m).prod (unitCubeMeas m))) :=
  (integrable_cons_pair F hF0 hFD hmeas e m π').prod_right_ae.mono fun z hz =>
    integral_iter_prod (fun s u => F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0) hz

omit [Fintype E] in
/-- The slice integral, as a function of the first atom's marks, is AE-strongly measurable. -/
private theorem slice_aesm {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    AEStronglyMeasurable
      (fun z : ℝ × ℝ => ∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∂(unitCubeMeas m))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  (aesm_cons_pair F hmeas e m π').integral_prod_right'.congr
    (slice_ae_eq F hF0 hFD hmeas e m π').symm

omit [Fintype E] in
/-- The slice integral lies in `[0, D]` for every marks of the first atom. -/
private theorem slice_bdd {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (e : E) (m : ℕ) (π' : Fin m → E) (z : ℝ × ℝ) :
    0 ≤ (∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
        ∂(unitCubeMeas m)) ∂(unitCubeMeas m)) ∧
      (∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
        ∂(unitCubeMeas m)) ∂(unitCubeMeas m)) ≤ D := by
  have hin : ∀ s : Fin m → ℝ,
      0 ≤ (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∧
        (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ≤ D :=
    fun s => integral_bdd_of_prob (fun u => hF0 (m + 1) (Fin.cons e π') _ _ 0)
      (fun u => hFD (m + 1) (Fin.cons e π') _ _ 0)
  exact integral_bdd_of_prob (fun s => (hin s).1) (fun s => (hin s).2)

omit [Fintype E] in
/-- The slice integral is integrable on the first atom's marks. -/
private theorem slice_integrable {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    Integrable
      (fun z : ℝ × ℝ => ∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∂(unitCubeMeas m))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
  integrable_of_bdd (slice_aesm F hF0 hFD hmeas e m π')
    (fun z => (slice_bdd F hF0 hFD e m π' z).1) (fun z => (slice_bdd F hF0 hFD e m π' z).2)

omit [Fintype E] in
/-- **First-atom split**: integrating the slice over the first atom's marks gives the
`(m+1)`-atom cube integral with the first atom fixed to `e`. -/
private theorem slice_integral {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) (π' : Fin m → E) :
    ∫ z, (∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∂(unitCubeMeas m))
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) =
      ∫ p, F (m + 1) (Fin.cons e π') p.1 p.2 0
        ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) := by
  calc ∫ z, (∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
          ∂(unitCubeMeas m)) ∂(unitCubeMeas m))
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      = ∫ z, (∫ p, F (m + 1) (Fin.cons e π') (Fin.cons z.1 p.1) (Fin.cons z.2 p.2) 0
          ∂((unitCubeMeas m).prod (unitCubeMeas m)))
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
        integral_congr_ae (slice_ae_eq F hF0 hFD hmeas e m π')
    _ = ∫ q, F (m + 1) (Fin.cons e π') (Fin.cons q.1.1 q.2.1) (Fin.cons q.1.2 q.2.2) 0
          ∂(((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
            ((unitCubeMeas m).prod (unitCubeMeas m))) :=
        (integral_prod (fun q : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) =>
          F (m + 1) (Fin.cons e π') (Fin.cons q.1.1 q.2.1) (Fin.cons q.1.2 q.2.2) 0)
          (integrable_cons_pair F hF0 hFD hmeas e m π')).symm
    _ = ∫ p, F (m + 1) (Fin.cons e π') p.1 p.2 0
          ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) :=
        integral_comp_mp (measurePreserving_cons_pair m) (hmeas (m + 1) (Fin.cons e π') 0)

/-- **Per-placement first-atom integral**: the first atom's marks integrated against the
`m`-atom Poisson term give the `(m+1)`-atom Palm term with the first atom fixed to `e`. -/
private theorem poissonTerm_cons_integral (r : E → ℝ) {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) :
    ∫ z, poissonTerm r (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u)
        0) m
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) =
      Real.exp (-∑ e, r e) / (m.factorial : ℝ) * ∑ π : Fin m → E, (∏ j, r (π j)) *
        ∫ p, F (m + 1) (Fin.cons e π) p.1 p.2 0
          ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) := by
  simp only [poissonTerm]
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun π' _ => ?_
    rw [integral_const_mul, slice_integral F hF0 hFD hmeas e m π']
  · intro π' _
    exact (slice_integrable F hF0 hFD hmeas e m π').const_mul _

/-- Pointwise bounds on the first-atom Poisson term: nonnegative and at most `exp(-M) M^m D / m!`,
with `M = ∑ e, r e`. -/
private theorem poissonTerm_cons_bounds (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (e : E) (m : ℕ) (z : ℝ × ℝ) :
    0 ≤ poissonTerm r (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0)
        m ∧
      poissonTerm r (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0) m
          ≤
        Real.exp (-∑ e, r e) / (m.factorial : ℝ) * ((∑ e, r e) ^ m * D) := by
  simp only [poissonTerm]
  have hc : (0 : ℝ) ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) := by positivity
  have hw : ∀ π' : Fin m → E, 0 ≤ ∏ j, r (π' j) := fun π' => Finset.prod_nonneg fun j _ => hr _
  constructor
  · exact mul_nonneg hc (Finset.sum_nonneg fun π' _ =>
      mul_nonneg (hw π') (slice_bdd F hF0 hFD e m π' z).1)
  · have hsum : ∑ π' : Fin m → E, (∏ j, r (π' j)) *
          (∫ s, (∫ u, F (m + 1) (Fin.cons e π') (Fin.cons z.1 s) (Fin.cons z.2 u) 0
            ∂(unitCubeMeas m)) ∂(unitCubeMeas m)) ≤
        ∑ π' : Fin m → E, (∏ j, r (π' j)) * D :=
      Finset.sum_le_sum fun π' _ => mul_le_mul_of_nonneg_left (slice_bdd F hF0 hFD e m π' z).2
        (hw π')
    rw [← Finset.sum_mul, ← Fintype.sum_pow] at hsum
    exact mul_le_mul_of_nonneg_left hsum hc

/-- The first-atom Poisson term is AE-strongly measurable in the first atom's marks. -/
private theorem aesm_poissonTerm_cons (r : E → ℝ) {D : ℝ}
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hF0 : ∀ n π s u k, 0 ≤ F n π s u k) (hFD : ∀ n π s u k, F n π s u k ≤ D)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (e : E) (m : ℕ) :
    AEStronglyMeasurable
      (fun z : ℝ × ℝ => poissonTerm r
        (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0) m)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  simp only [poissonTerm]
  exact aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun π' _ =>
    (slice_aesm F hF0 hFD hmeas e m π').const_mul _)

/-! ### The Palm term and the vanishing `0`-atom term -/

/-- The `0`-atom term of the sum-over-atoms expectation vanishes. -/
private theorem poissonTerm_sum_zero (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hint : ∀ n (π : Fin n → E) k,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
        ((unitCubeMeas n).prod (unitCubeMeas n))) :
    poissonTerm r (fun n π s u => ∑ k : Fin n, F n π s u k) 0 = 0 := by
  rw [poissonTerm_sum_eq r F hint 0]
  simp

/-- **Palm shift**: the `(m+1)`-atom term of the sum-over-atoms expectation is the first-atom
Palm sum, using the symmetry of `F` and the splitting of placements by the first atom. -/
private theorem poissonTerm_sum_succ (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (hint : ∀ n (π : Fin n → E) k,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
        ((unitCubeMeas n).prod (unitCubeMeas n)))
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u k,
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n)))
    (m : ℕ) :
    poissonTerm r (fun n π s u => ∑ k : Fin n, F n π s u k) (m + 1) =
      Real.exp (-∑ e, r e) / (m.factorial : ℝ) *
        ∑ e : E, r e * ∑ π : Fin m → E, (∏ j, r (π j)) *
          ∫ p, F (m + 1) (Fin.cons e π) p.1 p.2 0
            ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) := by
  rw [poissonTerm_sum_eq r F hint (m + 1)]
  have h1 := sum_k_swap r hsym hmeas m
  have h2 : ∑ π : Fin (m + 1) → E, (∏ j, r (π j)) *
        ∫ p, F (m + 1) π p.1 p.2 0 ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) =
      ∑ e : E, r e * ∑ π : Fin m → E, (∏ j, r (π j)) *
        ∫ p, F (m + 1) (Fin.cons e π) p.1 p.2 0
          ∂((unitCubeMeas (m + 1)).prod (unitCubeMeas (m + 1))) := by
    rw [sum_pi_succ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [prod_cons_rate r e π, mul_assoc]
  rw [h1, h2, Nat.factorial_succ]
  push_cast
  field_simp

/-- The marked Palm identity for bounded symmetric observables. The distinguished atom
is integrated against its label intensity and two independent uniform marks. -/
theorem markedPoissonExp_palm {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    {C : ℝ} (hFbd : ∀ n π s u k, 0 ≤ F n π s u k ∧ F n π s u k ≤ C)
    (hsym : ∀ n (σ : Equiv.Perm (Fin n)) π s u k,
      F n (π ∘ σ) (s ∘ σ) (u ∘ σ) (σ.symm k) = F n π s u k)
    (hmeas : ∀ n π k, AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
      ((unitCubeMeas n).prod (unitCubeMeas n))) :
    markedPoissonExp r (fun n π s u => ∑ k : Fin n, F n π s u k) =
      ∑ e : E, r e *
        ∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1,
          markedPoissonExp r (fun n π s u =>
            F (n + 1) (Fin.cons e π) (Fin.cons s₀ s) (Fin.cons u₀ u) 0) := by
  have hF0 : ∀ n π s u k, 0 ≤ F n π s u k := fun n π s u k => (hFbd n π s u k).1
  have hFD : ∀ n π s u k, F n π s u k ≤ C := fun n π s u k => (hFbd n π s u k).2
  have hint : ∀ n (π : Fin n → E) k,
      Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F n π p.1 p.2 k)
        ((unitCubeMeas n).prod (unitCubeMeas n)) :=
    fun n π k => integrable_of_bdd (hmeas n π k) (fun p => hF0 n π p.1 p.2 k)
      (fun p => hFD n π p.1 p.2 k)
  -- the geometric-type majorant `B m = exp(-M) C M^m / m!`
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, ∀ m, B m =
      Real.exp (-∑ e, r e) / (m.factorial : ℝ) * ((∑ e, r e) ^ m * C) :=
    ⟨_, fun m => rfl⟩
  have hBsum : Summable B := by
    refine ((Real.summable_pow_div_factorial (∑ e, r e)).mul_left
      (Real.exp (-∑ e, r e) * C)).congr fun m => ?_
    rw [hB]
    ring
  -- the first-atom Poisson terms
  obtain ⟨T, hT⟩ : ∃ T : E → ℕ → ℝ × ℝ → ℝ, ∀ e m z, T e m z =
      poissonTerm r (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0) m
          :=
    ⟨_, fun _ _ _ => rfl⟩
  have hT0 : ∀ e m z, 0 ≤ T e m z := fun e m z => by
    rw [hT]; exact (poissonTerm_cons_bounds r hr F hF0 hFD e m z).1
  have hTB : ∀ e m z, T e m z ≤ B m := fun e m z => by
    rw [hT, hB]; exact (poissonTerm_cons_bounds r hr F hF0 hFD e m z).2
  have hTint : ∀ e m, Integrable (fun z => T e m z)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun e m => integrable_of_bdd (by
        simp only [hT]
        exact aesm_poissonTerm_cons r F hF0 hFD hmeas e m)
      (fun z => hT0 e m z) (fun z => hTB e m z)
  have hIT : ∀ e m, 0 ≤ ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
      ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) ≤ B m :=
    fun e m => integral_bdd_of_prob (fun z => hT0 e m z) (fun z => hTB e m z)
  have hnormB : ∀ e m z, ‖T e m z‖ ≤ B m := fun e m z => by
    rw [Real.norm_of_nonneg (hT0 e m z)]; exact hTB e m z
  have hTnorm : ∀ e, Summable fun m => ∫ z, ‖T e m z‖
      ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun e => Summable.of_nonneg_of_le
      (fun m => (integral_bdd_of_prob (fun z => norm_nonneg _) (hnormB e m)).1)
      (fun m => (integral_bdd_of_prob (fun z => norm_nonneg _) (hnormB e m)).2) hBsum
  have hITsum : ∀ e, Summable fun m => ∫ z, T e m z
      ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
    fun e => Summable.of_nonneg_of_le (fun m => (hIT e m).1) (fun m => (hIT e m).2) hBsum
  have hsumT : ∀ e z, Summable fun m => T e m z :=
    fun e z => Summable.of_nonneg_of_le (fun m => hT0 e m z) (fun m => hTB e m z) hBsum
  -- the left-hand side, term by term
  have hLsucc : ∀ m, poissonTerm r (fun n π s u => ∑ k : Fin n, F n π s u k) (m + 1) =
      ∑ e : E, r e * ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    intro m
    rw [poissonTerm_sum_succ r F hint hsym hmeas m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hT, poissonTerm_cons_integral r F hF0 hFD hmeas]
    ring
  have hLsum : Summable fun m =>
      poissonTerm r (fun n π s u => ∑ k : Fin n, F n π s u k) (m + 1) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (hBsum.mul_left (∑ e, r e))
    · rw [hLsucc m]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (hr e) (hIT e m).1
    · rw [hLsucc m]
      calc ∑ e : E, r e * ∫ z, T e m z
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
          ≤ ∑ e : E, r e * B m := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hIT e m).2 (hr e)
        _ = (∑ e, r e) * B m := (Finset.sum_mul _ _ _).symm
  have hLHS : markedPoissonExp r (fun n π s u => ∑ k : Fin n, F n π s u k) =
      ∑' m, ∑ e : E, r e * ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    unfold markedPoissonExp
    rw [tsum_eq_zero_add' (f := fun n => poissonTerm r
      (fun n π s u => ∑ k : Fin n, F n π s u k) n) hLsum, poissonTerm_sum_zero r F hint, zero_add]
    exact tsum_congr hLsucc
  -- the right-hand side, edge by edge
  have hPE : ∀ e z, markedPoissonExp r
      (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0) =
      ∑' m, T e m z := fun e z => by
    unfold markedPoissonExp
    simp only [hT]
  have hRHSe : ∀ e : E, ∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1,
      markedPoissonExp r (fun n π s u => F (n + 1) (Fin.cons e π)
        (Fin.cons s₀ s) (Fin.cons u₀ u) 0) =
      ∑' m, ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    intro e
    have hΦaesm : AEStronglyMeasurable (fun z : ℝ × ℝ => ∑' m, T e m z)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop)
        (f := fun N z => ∑ m ∈ Finset.range N, T e m z)
        (fun N => Finset.aestronglyMeasurable_fun_sum _ fun m _ => (hTint e m).aestronglyMeasurable)
        (ae_of_all _ fun z => (hsumT e z).hasSum.tendsto_sum_nat)
    have hΦint : Integrable (fun z : ℝ × ℝ => ∑' m, T e m z)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      integrable_of_bdd hΦaesm (fun z => tsum_nonneg fun m => hT0 e m z)
        (fun z => Summable.tsum_le_tsum (fun m => hTB e m z) (hsumT e z) hBsum)
    have hΦ' : Integrable (fun z : ℝ × ℝ => markedPoissonExp r
        (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0))
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      simp only [hPE]
      exact hΦint
    calc ∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1, markedPoissonExp r
            (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons s₀ s) (Fin.cons u₀ u) 0)
        = ∫ z : ℝ × ℝ, markedPoissonExp r
            (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons z.1 s) (Fin.cons z.2 u) 0)
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
          (integral_prod _ hΦ').symm
      _ = ∫ z : ℝ × ℝ, ∑' m, T e m z
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
                by
          simp only [hPE]
      _ = ∑' m, ∫ z, T e m z
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
          (integral_tsum_of_summable_integral_norm (fun m => hTint e m) (hTnorm e)).symm
  have hRHS : ∑ e : E, r e * ∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1,
      markedPoissonExp r (fun n π s u => F (n + 1) (Fin.cons e π)
        (Fin.cons s₀ s) (Fin.cons u₀ u) 0) =
      ∑' m, ∑ e : E, r e * ∫ z, T e m z
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    calc ∑ e : E, r e * ∫ s₀ in Set.Ioo (0 : ℝ) 1, ∫ u₀ in Set.Ioo (0 : ℝ) 1, markedPoissonExp r
            (fun n π s u => F (n + 1) (Fin.cons e π) (Fin.cons s₀ s) (Fin.cons u₀ u) 0)
        = ∑ e : E, ∑' m, r e * ∫ z, T e m z
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
          Finset.sum_congr rfl fun e _ => by rw [hRHSe e, tsum_mul_left]
      _ = ∑' m, ∑ e : E, r e * ∫ z, T e m z
            ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
          (Summable.tsum_finsetSum fun e _ => (hITsum e).mul_left (r e)).symm
  exact hLHS.trans hRHS.symm

end ProbabilityTheory
