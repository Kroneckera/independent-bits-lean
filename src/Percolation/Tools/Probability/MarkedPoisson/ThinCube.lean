/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Palm

/-!
# Splitting uniform marks at prescribed thresholds

The law on a cube decomposes over choices of the upper and lower subintervals
of every coordinate.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [Fintype E]

/-- Volume of the preimage of a set under an affine map with nonzero slope. -/
private theorem volume_preimage_affine (c d : ℝ) (hc : c ≠ 0) (B : Set ℝ) :
    volume ((fun v : ℝ => d + c * v) ⁻¹' B) = ENNReal.ofReal |c⁻¹| * volume B := by
  have h1 : (fun v : ℝ => d + c * v) ⁻¹' B = (fun v : ℝ => c * v) ⁻¹' ((fun x : ℝ => x + d) ⁻¹' B)
      := by
    ext v; simp [add_comm]
  rw [h1, Real.volume_preimage_mul_left hc, measure_preimage_add_right]

/-- Splitting `A ∩ (0,1)` at an interior point `τ`. -/
private theorem volume_split_Ioo (A : Set ℝ) (hA : MeasurableSet A) (τ : ℝ) (h0 : 0 < τ)
    (h1 : τ < 1) :
    volume (A ∩ Set.Ioo 0 1) = volume (A ∩ Set.Ioo 0 τ) + volume (A ∩ Set.Ioo τ 1) := by
  have hset : A ∩ Set.Ioo 0 1 = ((A ∩ Set.Ioo 0 τ) ∪ (A ∩ Set.Ioo τ 1)) ∪ (A ∩ {τ}) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hx0, hx1⟩
      rcases lt_trichotomy x τ with h | h | h
      · exact Or.inl (Or.inl ⟨hx, hx0, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h, hx1⟩)
    · rintro ((⟨hx, hx0, hx1⟩ | ⟨hx, hx0, hx1⟩) | ⟨hx, hx'⟩)
      · exact ⟨hx, hx0, by linarith⟩
      · exact ⟨hx, by linarith, hx1⟩
      · exact ⟨hx, by linarith, by linarith⟩
  have hX : MeasurableSet (A ∩ Set.Ioo 0 τ) := hA.inter measurableSet_Ioo
  have hY : MeasurableSet (A ∩ Set.Ioo τ 1) := hA.inter measurableSet_Ioo
  have hZ : MeasurableSet (A ∩ {τ}) := hA.inter (measurableSet_singleton τ)
  have hXY : Disjoint (A ∩ Set.Ioo 0 τ) (A ∩ Set.Ioo τ 1) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have := hx.2.2
    have := hx'.2.1
    linarith
  have hXYZ : Disjoint ((A ∩ Set.Ioo 0 τ) ∪ (A ∩ Set.Ioo τ 1)) (A ∩ {τ}) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have hτx : x = τ := hx'.2
    rcases hx with hx | hx
    · have := hx.2.2
      linarith
    · have := hx.2.1
      linarith
  have hZ0 : volume (A ∩ {τ}) = 0 := measure_mono_null Set.inter_subset_right Real.volume_singleton
  rw [hset, measure_union hXYZ hZ, measure_union hXY hY, hZ0, add_zero]

/-- **One-dimensional thinning**: the uniform measure on `(0,1)` splits into the two affine
images, weighted by `1 - τ` and `τ`. -/
private theorem thin_one_dim (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    volume.restrict (Set.Ioo (0 : ℝ) 1) =
      ENNReal.ofReal (1 - τ) • Measure.map (fun v : ℝ => τ + (1 - τ) * v)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) +
      ENNReal.ofReal τ • Measure.map (fun v : ℝ => τ * v) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
          by
  ext A hA
  have hm1 : Measurable (fun v : ℝ => τ + (1 - τ) * v) := by fun_prop
  have hm0 : Measurable (fun v : ℝ => τ * v) := by fun_prop
  rw [add_apply, smul_apply, smul_apply,
    Measure.map_apply hm1 hA, Measure.map_apply hm0 hA,
    Measure.restrict_apply (hm1 hA), Measure.restrict_apply (hm0 hA),
    Measure.restrict_apply hA, smul_eq_mul, smul_eq_mul]
  rcases h0.eq_or_lt with hτ0 | hτpos
  · subst hτ0
    simp
  rcases h1.eq_or_lt with hτ1 | hτlt
  · subst hτ1
    simp
  -- interior case `0 < τ < 1`
  have hc1 : (1 - τ) ≠ 0 := by linarith
  have hpos1 : (0 : ℝ) < 1 - τ := by linarith
  have e1 : (fun v : ℝ => τ + (1 - τ) * v) ⁻¹' A ∩ Set.Ioo 0 1 =
      (fun v : ℝ => τ + (1 - τ) * v) ⁻¹' (A ∩ Set.Ioo τ 1) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨hv, hv0, hv1⟩
      exact ⟨hv, by nlinarith, by nlinarith⟩
    · rintro ⟨hv, hv0, hv1⟩
      exact ⟨hv, by nlinarith, by nlinarith⟩
  have e0 : (fun v : ℝ => τ * v) ⁻¹' A ∩ Set.Ioo 0 1 =
      (fun v : ℝ => τ * v) ⁻¹' (A ∩ Set.Ioo 0 τ) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨hv, hv0, hv1⟩
      exact ⟨hv, by nlinarith, by nlinarith⟩
    · rintro ⟨hv, hv0, hv1⟩
      exact ⟨hv, by nlinarith, by nlinarith⟩
  have hmeasB1 : MeasurableSet (A ∩ Set.Ioo τ 1) := hA.inter measurableSet_Ioo
  have hmeasB0 : MeasurableSet (A ∩ Set.Ioo 0 τ) := hA.inter measurableSet_Ioo
  rw [e1, e0]
  rw [show (fun v : ℝ => τ + (1 - τ) * v) = fun v : ℝ => τ + (1 - τ) * v from rfl]
  have hv1 : volume ((fun v : ℝ => τ + (1 - τ) * v) ⁻¹' (A ∩ Set.Ioo τ 1)) =
      ENNReal.ofReal |(1 - τ)⁻¹| * volume (A ∩ Set.Ioo τ 1) := by
    have := volume_preimage_affine (1 - τ) τ hc1 (A ∩ Set.Ioo τ 1)
    simpa using this
  have hv0' : volume ((fun v : ℝ => τ * v) ⁻¹' (A ∩ Set.Ioo 0 τ)) =
      ENNReal.ofReal |τ⁻¹| * volume (A ∩ Set.Ioo 0 τ) :=
    Real.volume_preimage_mul_left hτpos.ne' _
  rw [hv1, hv0', abs_of_pos (inv_pos.2 hpos1), abs_of_pos (inv_pos.2 hτpos)]
  rw [volume_split_Ioo A hA τ hτpos hτlt]
  have hp1 : ENNReal.ofReal (1 - τ) * ENNReal.ofReal (1 - τ)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hpos1.le, mul_inv_cancel₀ hpos1.ne', ENNReal.ofReal_one]
  have hp0 : ENNReal.ofReal τ * ENNReal.ofReal τ⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hτpos.le, mul_inv_cancel₀ hτpos.ne', ENNReal.ofReal_one]
  calc volume (A ∩ Set.Ioo 0 τ) + volume (A ∩ Set.Ioo τ 1)
      = ENNReal.ofReal (1 - τ) * (ENNReal.ofReal (1 - τ)⁻¹ * volume (A ∩ Set.Ioo τ 1)) +
          ENNReal.ofReal τ * (ENNReal.ofReal τ⁻¹ * volume (A ∩ Set.Ioo 0 τ)) := by
        rw [← mul_assoc, ← mul_assoc, hp1, hp0, one_mul, one_mul, add_comm]
    _ = _ := by ring

/-! ### Sign patterns of the thinning -/

/-- Weight of an atom with `true` (disclosed, mass `1 - τ`) or `false` (retained, mass `τ`). -/
noncomputable def thinW (β : Bool) (τ : ℝ) : ℝ := _root_.cond β (1 - τ) τ

/-- Rescaled mark of an atom with `true` (into `(τ,1)`) or `false` (into `(0,τ)`). -/
noncomputable def thinV (β : Bool) (τ v : ℝ) : ℝ := _root_.cond β (τ + (1 - τ) * v) (τ * v)

/-- Rescaling of the marks of an `n`-atom configuration by a sign pattern `b`. -/
noncomputable def thinMap {n : ℕ} (t : Fin n → ℝ) (b : Fin n → Bool) :
    (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
  fun p => (p.1, fun k => thinV (b k) (t k) (p.2 k))

/-- The weight of either side of a threshold is nonnegative. -/
theorem thinW_nonneg (β : Bool) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 ≤ thinW β τ := by
  cases β <;> simp only [thinW, Bool.cond_true, Bool.cond_false] <;> linarith

private theorem thinV_measurable (β : Bool) (τ : ℝ) : Measurable (thinV β τ) := by
  have h : Measurable (fun v : ℝ => _root_.cond β (τ + (1 - τ) * v) (τ * v)) := by
    cases β <;> simp only [Bool.cond_true, Bool.cond_false] <;> fun_prop
  exact h

/-- The affine rescaling for a fixed threshold pattern is measurable. -/
theorem thinMap_measurable {n : ℕ} (t : Fin n → ℝ) (b : Fin n → Bool) :
    Measurable (thinMap t b) := by
  unfold thinMap
  refine Measurable.prodMk measurable_fst (measurable_pi_iff.mpr fun k => ?_)
  exact (thinV_measurable _ _).comp ((measurable_pi_apply k).comp measurable_snd)

omit [Fintype E] in
/-- Product of two finite sums of scaled measures, via `Measure.sum`. -/
private theorem prod_sum_smul_sum_univ {α β ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] [MeasurableSpace β] (c : ι → ENNReal) (d : κ → ENNReal)
    (μ : ι → Measure α) (ν : κ → Measure β) [∀ j, SFinite (ν j)] :
    (∑ i, c i • μ i).prod (∑ j, d j • ν j) = ∑ i, ∑ j, (c i * d j) • (μ i).prod (ν j) := by
  rw [← Measure.sum_fintype (fun i => c i • μ i), ← Measure.sum_fintype (fun j => d j • ν j),
    Measure.prod_sum, ← Fintype.sum_prod_type', ← Measure.sum_fintype]
  congr 1
  funext p
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

omit [Fintype E] in
/-- The two-point splitting of the uniform pair measure on `(0,1)²` along the second
coordinate. -/
private theorem thin_pair (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (thinW true τ) •
          Measure.map (Prod.map id (thinV true τ))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) +
        ENNReal.ofReal (thinW false τ) •
          Measure.map (Prod.map id (thinV false τ))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  have hmp : ∀ f : ℝ → ℝ, Measurable f →
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (Measure.map f (volume.restrict (Set.Ioo (0 : ℝ)
          1))) =
        Measure.map (Prod.map id f)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    intro f hf
    have := Measure.map_prod_map (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) measurable_id hf
    rw [Measure.map_id] at this
    exact this
  calc (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))
      = (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (ENNReal.ofReal (thinW true τ) • Measure.map (thinV true τ) (volume.restrict (Set.Ioo (0
              : ℝ) 1)) +
            ENNReal.ofReal (thinW false τ) • Measure.map (thinV false τ) (volume.restrict (Set.Ioo
                (0 : ℝ) 1))) :=
        congrArg (fun μ => (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod μ) (thin_one_dim τ h0 h1)
    _ = _ := by
        rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right, hmp _
            (thinV_measurable true τ),
          hmp _ (thinV_measurable false τ)]

omit [Fintype E] in
/-- Splitting a sum over sign patterns of `n + 1` atoms by the first sign. -/
private theorem sum_pattern_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (G : (Fin (n + 1) → Bool) →
    M) :
    ∑ b : Fin (n + 1) → Bool, G b = ∑ β : Bool, ∑ b' : Fin n → Bool, G (Fin.cons β b') := by
  calc ∑ b : Fin (n + 1) → Bool, G b
      = ∑ x : Bool × (Fin n → Bool), G (Fin.cons x.1 x.2) :=
        (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
          (fun x => G (Fin.cons x.1 x.2)) G (fun _ => rfl)).symm
    _ = ∑ β : Bool, ∑ b' : Fin n → Bool, G (Fin.cons β b') :=
        Fintype.sum_prod_type' (fun β b' => G (Fin.cons β b'))

omit [Fintype E] in
/-- **Cube thinning**: the uniform measure on `(0,1)^n × (0,1)^n` is the sum over sign patterns
of its pushforwards under the rescaling of the marks, weighted by the product of the weights. -/
theorem thin_cube (N : ℕ) : ∀ (t : Fin N → ℝ), (∀ k, 0 ≤ t k ∧ t k ≤ 1) →
    (unitCubeMeas N).prod (unitCubeMeas N) =
      ∑ b : Fin N → Bool, ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
        Measure.map (thinMap t b) ((unitCubeMeas N).prod (unitCubeMeas N)) := by
  induction N with
  | zero =>
    intro t _
    have hid : ∀ b : Fin 0 → Bool, thinMap t b = id := by
      intro b
      funext p
      exact Prod.ext rfl (funext fun k => Fin.elim0 k)
    rw [Fintype.sum_unique, hid, Measure.map_id]
    simp
  | succ N ih =>
    intro t ht
    have ih' := ih (fun k => t k.succ) (fun k => ht k.succ)
    have hI : (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ∑ β : Bool, ENNReal.ofReal (thinW β (t 0)) •
          Measure.map (Prod.map id (thinV β (t 0)))
            ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
      rw [Fintype.sum_bool]
      exact thin_pair (t 0) (ht 0).1 (ht 0).2
    have hX : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ)
        1))).prod
          ((unitCubeMeas N).prod (unitCubeMeas N)) =
        ∑ β : Bool, ∑ b' : Fin N → Bool,
          (ENNReal.ofReal (thinW β (t 0)) * ENNReal.ofReal (∏ k, thinW (b' k) (t k.succ))) •
            (Measure.map (Prod.map id (thinV β (t 0)))
                ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ)
                    1)))).prod
              (Measure.map (thinMap (fun k => t k.succ) b')
                ((unitCubeMeas N).prod (unitCubeMeas N))) := by
      calc ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
              ((unitCubeMeas N).prod (unitCubeMeas N))
          = (∑ β : Bool, ENNReal.ofReal (thinW β (t 0)) •
              Measure.map (Prod.map id (thinV β (t 0)))
                ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
                  (volume.restrict (Set.Ioo (0 : ℝ) 1)))).prod
              ((unitCubeMeas N).prod (unitCubeMeas N)) :=
            congrArg (fun μ => μ.prod ((unitCubeMeas N).prod (unitCubeMeas N))) hI
        _ = (∑ β : Bool, ENNReal.ofReal (thinW β (t 0)) •
              Measure.map (Prod.map id (thinV β (t 0)))
                ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
                  (volume.restrict (Set.Ioo (0 : ℝ) 1)))).prod
              (∑ b' : Fin N → Bool, ENNReal.ofReal (∏ k, thinW (b' k) (t k.succ)) •
                Measure.map (thinMap (fun k => t k.succ) b')
                  ((unitCubeMeas N).prod (unitCubeMeas N))) :=
          congrArg (fun μ => (∑ β : Bool, ENNReal.ofReal (thinW β (t 0)) •
              Measure.map (Prod.map id (thinV β (t 0)))
                ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
                  (volume.restrict (Set.Ioo (0 : ℝ) 1)))).prod μ) ih'
        _ = _ := prod_sum_smul_sum_univ _ _ _ _
    have hΨmeas : Measurable (fun q : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
        ((Fin.cons q.1.1 q.2.1 : Fin (N + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (N + 1) → ℝ))) :=
      (measurePreserving_cons_pair N).measurable
    have hpt : ∀ (β : Bool) (b' : Fin N → Bool),
        (fun q : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            ((Fin.cons q.1.1 q.2.1 : Fin (N + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (N + 1) → ℝ))) ∘
          Prod.map (Prod.map id (thinV β (t 0))) (thinMap (fun k => t k.succ) b') =
        thinMap t (Fin.cons β b') ∘
          (fun q : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            ((Fin.cons q.1.1 q.2.1 : Fin (N + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (N + 1) → ℝ)))
                := by
      intro β b'
      funext q
      refine Prod.ext rfl (funext fun k => ?_)
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [thinMap, thinV]
      · simp [thinMap, thinV]
    have hpart : ∀ (β : Bool) (b' : Fin N → Bool),
        Measure.map (fun q : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            ((Fin.cons q.1.1 q.2.1 : Fin (N + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (N + 1) → ℝ)))
          ((Measure.map (Prod.map id (thinV β (t 0)))
              ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ)
                  1)))).prod
            (Measure.map (thinMap (fun k => t k.succ) b')
              ((unitCubeMeas N).prod (unitCubeMeas N)))) =
        Measure.map (thinMap t (Fin.cons β b'))
          ((unitCubeMeas (N + 1)).prod (unitCubeMeas (N + 1))) := by
      intro β b'
      have hf : Measurable (Prod.map (id : ℝ → ℝ) (thinV β (t 0))) :=
        (measurable_id : Measurable (id : ℝ → ℝ)).prodMap (thinV_measurable _ _)
      have hg : Measurable (thinMap (fun k => t k.succ) b') := thinMap_measurable _ _
      rw [Measure.map_prod_map _ _ hf hg, Measure.map_map hΨmeas (hf.prodMap hg), hpt,
        ← Measure.map_map (thinMap_measurable _ _) hΨmeas, (measurePreserving_cons_pair N).map_eq]
    calc (unitCubeMeas (N + 1)).prod (unitCubeMeas (N + 1))
        = Measure.map (fun q : (ℝ × ℝ) × ((Fin N → ℝ) × (Fin N → ℝ)) =>
            ((Fin.cons q.1.1 q.2.1 : Fin (N + 1) → ℝ), (Fin.cons q.1.2 q.2.2 : Fin (N + 1) → ℝ)))
          (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).prod
            ((unitCubeMeas N).prod (unitCubeMeas N))) :=
          (measurePreserving_cons_pair N).map_eq.symm
      _ = ∑ β : Bool, ∑ b' : Fin N → Bool,
            (ENNReal.ofReal (thinW β (t 0)) * ENNReal.ofReal (∏ k, thinW (b' k) (t k.succ))) •
              Measure.map (thinMap t (Fin.cons β b'))
                ((unitCubeMeas (N + 1)).prod (unitCubeMeas (N + 1))) := by
          rw [hX, Measure.map_finset_sum hΨmeas.aemeasurable]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Measure.map_finset_sum hΨmeas.aemeasurable]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [Measure.map_smul _ hΨmeas.aemeasurable, hpart β b']
      _ = ∑ b : Fin (N + 1) → Bool, ENNReal.ofReal (∏ k, thinW (b k) (t k)) •
            Measure.map (thinMap t b) ((unitCubeMeas (N + 1)).prod (unitCubeMeas (N + 1))) := by
          rw [sum_pattern_succ]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b' _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [ENNReal.ofReal_mul (thinW_nonneg β (ht 0).1 (ht 0).2)]

end ProbabilityTheory
