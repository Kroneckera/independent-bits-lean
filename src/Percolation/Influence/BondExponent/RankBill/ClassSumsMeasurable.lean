/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.ClassSums

/-!
# Averaging signed class sums over ages and placements

The same bound controls integrability and shifts a signed observable above zero. This lets
us apply the nonnegative marked-Poisson interchange without decomposing the observable into
its positive and negative parts. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent.RankBill.AgeBound

variable {E : Type*} {F X Y : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ}
  {C A B : ℝ} {L : ℝ}

private theorem meas_marks (h : AgeBound F C) (L : ℝ) (n : ℕ) (π : Fin n → E) :
    Measurable (F L n π) :=
  (h.meas n π).comp (measurable_const.prodMk measurable_id)

variable [Fintype E] {r : E → ℝ}

private theorem mean_abs_le (h : AgeBound F C) (hr : ∀ e, 0 ≤ r e) (hL : L ∈ Set.Ioi bL0) :
    |markedPoissonExp r (fun n π s _ => F L n π s)| ≤ C := by
  have hc (c : ℝ) : ∀ (n : ℕ) (_ : Fin n → E) (_ : Fin n → ℝ), |c| ≤ |c| :=
    fun _ _ _ => le_rfl
  rw [abs_le]
  constructor
  · rw [← markedPoissonExp_const r (-C)]
    exact markedPoissonExp_mono_s hr (f := fun _ _ _ => -C) (hc _) (h.bound L hL)
      (fun _ _ => measurable_const) (h.meas_marks L) fun n π s => (abs_le.mp (h.bound L hL n π s)).1
  · rw [← markedPoissonExp_const r C]
    exact markedPoissonExp_mono_s hr (g := fun _ _ _ => C) (h.bound L hL) (hc _)
      (h.meas_marks L) (fun _ _ => measurable_const) fun n π s => (abs_le.mp (h.bound L hL n π s)).2

private theorem measurable_mean_on (h : AgeBound F C) (hr : ∀ e, 0 ≤ r e) :
    AEStronglyMeasurable (fun L => markedPoissonExp r fun n π s _ => F L n π s)
      (volume.restrict (Set.Ioi bL0)) := by
  let f := fun L n π s => if bL0 < L then F L n π s else 0
  have hm : Measurable fun L => markedPoissonExp r fun n π s _ => f L n π s := by
    refine measurable_markedPoissonExp_param hr (F := f) (fun n π => ?_)
      (fun L => ⟨C, fun n π s => ?_⟩)
    · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (h.meas n π) measurable_const
    · by_cases hL : bL0 < L
      · simpa only [f, ite_eq_left hL] using h.bound L hL n π s
      · simpa only [f, ite_eq_right hL, abs_zero] using h.nonneg
  refine hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun L hL => ?_)
  simp only [f, ite_eq_left (Set.mem_Ioi.mp hL)]

/-- An age-uniform bound gives integrability of the mean against the reference density. -/
theorem integrable_mean (h : AgeBound F C) (hr : ∀ e, 0 ≤ r e) :
    IntegrableOn (fun L => bDens L * markedPoissonExp r (fun n π s _ => F L n π s))
      (Set.Ioi bL0) :=
  integrable_dens_mul (h.measurable_mean_on hr) fun _ hL => h.mean_abs_le hr hL

private theorem mean_add (h : AgeBound F C) (hx : AgeBound X A) (hr : ∀ e, 0 ≤ r e)
    (hL : L ∈ Set.Ioi bL0) :
    markedPoissonExp r (fun n π s _ => F L n π s + X L n π s) =
      markedPoissonExp r (fun n π s _ => F L n π s) +
        markedPoissonExp r (fun n π s _ => X L n π s) :=
  markedPoissonExp_add_s hr (h.bound L hL) (hx.bound L hL) (h.meas_marks L) (hx.meas_marks L)

/-- Taking the mean commutes with the short-age restriction and both likelihood payments. -/
theorem mean_balance (h : AgeBound F C) (hx : AgeBound X A) (hy : AgeBound Y B)
    (hr : ∀ e, 0 ≤ r e) (d : ℝ) (hL : L ∈ Set.Ioi bL0) :
    markedPoissonExp r (fun n π s _ => RankBill.balance d L (F L n π s) (X L n π s) (Y L n π s)) =
      RankBill.balance d L (markedPoissonExp r (fun n π s _ => F L n π s))
        (markedPoissonExp r (fun n π s _ => X L n π s))
        (markedPoissonExp r (fun n π s _ => Y L n π s)) := by
  unfold RankBill.balance
  rw [((h.cut d).add (hx.const_mul bC)).mean_add (hy.const_mul _) hr hL,
    (h.cut d).mean_add (hx.const_mul bC) hr hL, markedPoissonExp_const_mul,
    markedPoissonExp_const_mul]
  by_cases hd : L ≤ d <;> simp only [hd, ↓reduceIte, markedPoissonExp_const]

private theorem shifted_integral (h : AgeBound F C) (hr : ∀ e, 0 ≤ r e) :
    (∫ L in Set.Ioi bL0, bDens L * markedPoissonExp r (fun n π s _ => F L n π s)) + C =
      markedPoissonExp r fun n π s _ => ∫ L in Set.Ioi bL0, bDens L * (F L n π s + C) := by
  let f := fun L n π s => bDens L * (F L n π s + C)
  have hc : AgeBound (E := E) (fun _ _ _ _ => C) C :=
    ⟨h.nonneg, fun _ _ => measurable_const, fun _ _ _ _ _ => (abs_of_nonneg h.nonneg).le⟩
  have hs := setIntegral_markedPoissonExp_swap_s hr measurableSet_Ioi (F := f)
    ((integrableOn_bDens_Ioi bL0).mul_const (C + C))
    (fun L _ => mul_nonneg (dens_nonneg L) (add_nonneg h.nonneg h.nonneg))
    (fun L hL n π s => mul_nonneg (dens_nonneg L)
      (neg_le_iff_add_nonneg.mp (abs_le.mp (h.bound L hL n π s)).1))
    (fun L hL n π s => mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp (h.bound L hL n π s)).2 le_rfl) (dens_nonneg L))
    (fun n π => (measurable_dens.comp measurable_fst).mul ((h.meas n π).add measurable_const))
  refine Eq.trans ?_ hs
  have he (L : ℝ) (hL : L ∈ Set.Ioi bL0) : markedPoissonExp r (fun n π s _ => f L n π s) =
      bDens L * markedPoissonExp r (fun n π s _ => F L n π s) + bDens L * C := by
    unfold f
    rw [markedPoissonExp_const_mul, h.mean_add hc hr hL, markedPoissonExp_const, mul_add]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add (h.integrable_mean hr) ((integrableOn_bDens_Ioi bL0).mul_const C),
    integral_mul_const, integral_bDens_Ioi, sub_self, mul_zero, Real.exp_zero, one_mul]

/-- A signed inequality proved after age integration on every placement remains valid
when the placement is averaged first. The comparison function needs only occupancy. -/
theorem integral_mean_le [DecidableEq E] (h : AgeBound F C) (hr : ∀ e, 0 ≤ r e)
    (H : (E → Bool) → ℝ)
    (hle : ∀ n π s, (∫ L in Set.Ioi bL0, bDens L * F L n π s) ≤ H (occupied π)) :
    (∫ L in Set.Ioi bL0, bDens L * markedPoissonExp r (fun n π s _ => F L n π s)) ≤
      bernExp (rateBias r) H := by
  let f := fun n (π : Fin n → E) s => ∫ L in Set.Ioi bL0, bDens L * (F L n π s + C)
  have hf (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : f n π s ∈ Set.Icc 0 (H (occupied π) + C) := by
    constructor
    · refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun L hL => ?_)
      exact mul_nonneg (dens_nonneg L) (neg_le_iff_add_nonneg.mp (abs_le.mp (h.bound L hL n π s)).1)
    · unfold f
      simp_rw [mul_add]
      rw [integral_add (h.integrable π s) ((integrableOn_bDens_Ioi bL0).mul_const C),
        integral_mul_const, integral_bDens_Ioi, sub_self, mul_zero, Real.exp_zero, one_mul]
      exact add_le_add (hle n π s) le_rfl
  have hm (n : ℕ) (π : Fin n → E) : Measurable (f n π) := by
    have hm' := (measurable_dens.comp (measurable_fst (β := Fin n → ℝ))).mul
      ((h.meas n π).add (measurable_const (a := C)))
    exact (hm'.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Set.Ioi bL0))).measurable
  obtain ⟨D, hD⟩ := (Set.finite_range (fun ω => |H ω + C|)).bddAbove
  have hb (ω : E → Bool) : |H ω + C| ≤ D := hD (Set.mem_range_self ω)
  have hbd (n : ℕ) (π : Fin n → E) (s : Fin n → ℝ) : |f n π s| ≤ D := by
    rw [abs_of_nonneg (hf n π s).1]
    exact (hf n π s).2.trans ((le_abs_self _).trans (hb _))
  apply le_of_add_le_add_right (a := C)
  rw [h.shifted_integral hr]
  refine (markedPoissonExp_mono_s hr (f := f) (g := fun _ π _ => H (occupied π) + C)
    hbd (fun _ π _ => hb (occupied π)) hm (fun _ _ => measurable_const)
    (fun n π s => (hf n π s).2)).trans_eq ?_
  rw [markedPoissonExp_occupied r (fun ω => H ω + C), bernExp_add, bernExp_const]

end Percolation.Influence.BondExponent.RankBill.AgeBound
