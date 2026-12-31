/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Word
public import Percolation.Tools.Probability.PoissonCounts

/-!
# Integration in either mark coordinate

Swapping independent marks transfers linearity, monotonicity and interchange with
a parameter integral. The count and placement expectations agree on occupancy.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- Tonelli swap between `∫ v in s, ...` and `markedPoissonExp r` for a nonnegative jointly
measurable integrand `F` bounded by an integrable nonnegative function `B v` on `s`. -/
theorem setIntegral_markedPoissonExp_swap {E : Type*} [Fintype E] {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {s : Set ℝ} (hs : MeasurableSet s)
    {F : ℝ → ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ} {B : ℝ → ℝ}
    (hB_int : IntegrableOn B s) (hB0 : ∀ v ∈ s, 0 ≤ B v)
    (hF0 : ∀ v ∈ s, ∀ m π mark, 0 ≤ F v m π mark)
    (hFB : ∀ v ∈ s, ∀ m π mark, F v m π mark ≤ B v)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun p : ℝ × (Fin m → ℝ) => F p.1 m π p.2) :
    (∫ v in s, markedPoissonExp r fun m π _ mark => F v m π mark) =
      markedPoissonExp r fun m π _ mark => ∫ v in s, F v m π mark := by
  have hterm_eq : ∀ (v : ℝ), v ∈ s → ∀ m : ℕ,
      poissonTerm r (fun m π _ mark => F v m π mark) m =
        (ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
          ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
            ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m).toReal := fun v hv m => by
    have hcoeff0 : 0 ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) :=
      div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    have hfin : ∀ π : Fin m → E,
        ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m ≠ ⊤ := fun π =>
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B v))
        ((lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hFB v hv m π u)).trans (by simp))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff0,
      ENNReal.toReal_sum fun π _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin π)]
    unfold poissonTerm; congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hprod0 : 0 ≤ ∏ k : Fin m, r (π k) := Finset.prod_nonneg fun k _ => hr (π k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod0, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]; congr 1
    exact MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => hF0 v hv m π u)
      ((hFm m π).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hRHS_eq : markedPoissonExp r (fun m π _ mark => ∫ v in s, F v m π mark) =
      (∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u, (∫⁻ v in s, ENNReal.ofReal (F v m π u)) ∂unitCubeMeas m).toReal := by
    have hB_fin : ∫⁻ v in s, ENNReal.ofReal (B v) ≠ ⊤ := by
      have := hB_int.2
      have h1 : ∫⁻ v in s, ENNReal.ofReal (B v) = ∫⁻ v in s, ‖B v‖ₑ :=
        setLIntegral_congr_fun hs fun v hv => (Real.eNorm_eq_ofReal (hB0 v hv)).symm
      rw [h1]; exact this.ne
    have hfin : ∀ (m : ℕ) (π : Fin m → E),
        ∫⁻ u, (∫⁻ v in s, ENNReal.ofReal (F v m π u)) ∂unitCubeMeas m ≠ ⊤ := fun m π =>
      ne_top_of_le_ne_top hB_fin ((lintegral_mono fun u => setLIntegral_mono' hs fun v hv =>
        ENNReal.ofReal_le_ofReal (hFB v hv m π u)).trans (by simp))
    rw [ENNReal.tsum_toReal_eq fun m => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.2 fun π _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin m π))]
    unfold markedPoissonExp; congr 1; funext m
    have hcoeff0 : 0 ≤ Real.exp (-∑ e, r e) / (m.factorial : ℝ) :=
      div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff0,
      ENNReal.toReal_sum fun π _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin m π)]
    unfold poissonTerm; congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hprod0 : 0 ≤ ∏ k : Fin m, r (π k) := Finset.prod_nonneg fun k _ => hr (π k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod0, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]; congr 1
    have hint_v : ∀ u : Fin m → ℝ,
        ∫ v in s, F v m π u = (∫⁻ v in s, ENNReal.ofReal (F v m π u)).toReal := fun u =>
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem hs fun v hv => hF0 v hv m π u)
        ((hFm m π).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    have hmeas_v : Measurable fun u : Fin m → ℝ => ∫⁻ v in s, ENNReal.ofReal (F v m π u) :=
      Measurable.lintegral_prod_left' ((hFm m π).ennreal_ofReal)
    have hint_eq : (fun u : Fin m → ℝ => ∫ v in s, F v m π u) =
        fun u => (∫⁻ v in s, ENNReal.ofReal (F v m π u)).toReal := funext hint_v
    rw [hint_eq]
    refine (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hmeas_v.ennreal_toReal.aestronglyMeasurable).trans ?_
    congr 1; refine lintegral_congr fun u => ENNReal.ofReal_toReal ?_
    exact ne_top_of_le_ne_top hB_fin
      (setLIntegral_mono' hs fun v hv => ENNReal.ofReal_le_ofReal (hFB v hv m π u))
  have hLHS_eq : (∫ v in s, markedPoissonExp r fun m π _ mark => F v m π mark) =
      (∫⁻ v in s, ∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m).toReal := by
    have hmeas_m : ∀ m : ℕ, Measurable fun v : ℝ =>
        ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
          ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
            ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m := fun m =>
      measurable_const.mul (Finset.measurable_sum _ fun π _ =>
        measurable_const.mul (Measurable.lintegral_prod_right' (hFm m π).ennreal_ofReal))
    have hmeas_p : Measurable fun v : ℝ =>
        ∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
          ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
            ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m :=
      Measurable.tsum hmeas_m
    have hpeq : ∀ v ∈ s, markedPoissonExp r (fun m π _ mark => F v m π mark) =
        (∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
          ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
            ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m).toReal := fun v hv => by
      have hfin : ∀ m : ℕ,
          ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
            ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
              ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m ≠ ⊤ := fun m =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun π _ =>
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top
            (ENNReal.ofReal_ne_top (r := B v))
            ((lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hFB v hv m π u)).trans (by simp))))
      rw [ENNReal.tsum_toReal_eq hfin]; unfold markedPoissonExp; congr 1; funext m
      exact hterm_eq v hv m
    rw [setIntegral_congr_fun hs hpeq]
    refine (MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      hmeas_p.ennreal_toReal.aestronglyMeasurable).trans ?_
    congr 1; refine setLIntegral_congr_fun hs fun v hv => ENNReal.ofReal_toReal ?_
    have hle : (∑' m : ℕ, ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m) ≤
        poissonLIntegral r (fun _ => ENNReal.ofReal (B v)) := by
      unfold poissonLIntegral
      exact tsum_le_tsum fun m => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
          (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hFB v hv m π u)) bot_le) bot_le
    rw [poissonLIntegral_const hr (ENNReal.ofReal (B v))] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [hLHS_eq, hRHS_eq]; congr 1
  have hmeas_m : ∀ m : ℕ, Measurable fun v : ℝ =>
      ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m := fun m =>
    measurable_const.mul (Finset.measurable_sum _ fun π _ =>
      measurable_const.mul (Measurable.lintegral_prod_right' (hFm m π).ennreal_ofReal))
  rw [lintegral_tsum fun m => (hmeas_m m).aemeasurable]
  congr 1; funext m
  have hmeas_π : ∀ π : Fin m → E, Measurable fun v : ℝ =>
      ENNReal.ofReal (∏ k, r (π k)) *
        ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m := fun π =>
    measurable_const.mul (Measurable.lintegral_prod_right' (hFm m π).ennreal_ofReal)
  have hmeas_s : Measurable fun v : ℝ =>
      ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
        ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m :=
    Finset.measurable_sum _ fun π _ => hmeas_π π
  rw [lintegral_const_mul _ hmeas_s,
    lintegral_finsetSum Finset.univ fun π _ => hmeas_π π]
  congr 1; refine Finset.sum_congr rfl fun π _ => ?_
  have hmeas_u : Measurable fun v : ℝ =>
      ∫⁻ u, ENNReal.ofReal (F v m π u) ∂unitCubeMeas m :=
    Measurable.lintegral_prod_right' (hFm m π).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas_u,
    lintegral_lintegral_swap ((hFm m π).ennreal_ofReal.aemeasurable)]
variable {E : Type*} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
/-- Swapping the two independent uniform mark coordinates inside `markedPoissonExp`. -/
theorem markedPoissonExp_swap_su (r : E → ℝ)
    (G : ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ) :
    markedPoissonExp r (fun m π s _ => G m π s) = markedPoissonExp r (fun m π _ u => G m π u) := by
  unfold markedPoissonExp poissonTerm
  simp only [MeasureTheory.integral_const, probReal_univ, one_smul]
omit [DecidableEq E] in
/-- The `n`-atom term of `markedPoissonExp` for a functional constant in the fourth mark: the inner
`u`-integral is trivial, so the term is `exp (-∑ r) / n! * ∑ π, (∏ r) * ∫ s, F n π s`. -/
theorem poissonTerm_eq_s_integral (r : E → ℝ)
    (F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ) (n : ℕ) :
    poissonTerm r (fun m π s _ => F m π s) n =
      Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ∑ π : Fin n → E, (∏ k, r (π k)) * ∫ s, F n π s ∂unitCubeMeas n := by
  simp only [poissonTerm, integral_const, probReal_univ, one_smul]

/-- A bounded measurable function is integrable for the uniform probability on `(0, 1)^n`. -/
private theorem integrable_cube_of_bdd {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {C : ℝ}
    (hφ : ∀ s, |φ s| ≤ C) (hm : Measurable φ) : Integrable φ (unitCubeMeas n) :=
  (integrable_const (μ := unitCubeMeas n) C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hφ s)

omit [DecidableEq E] in
/-- Binary additivity of one `markedPoissonExp` term for bounded measurable families. -/
theorem poissonTerm_add_s (r : E → ℝ) (n : ℕ)
    {f g : ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ∀ π s, |f n π s| ≤ C₁) (hg : ∀ π s, |g n π s| ≤ C₂)
    (hfm : ∀ π, Measurable (f n π)) (hgm : ∀ π, Measurable (g n π)) :
    poissonTerm r (fun m π s _ => f m π s + g m π s) n =
      poissonTerm r (fun m π s _ => f m π s) n + poissonTerm r (fun m π s _ => g m π s) n := by
  have hsplit : ∀ π : Fin n → E, ∫ s, (f n π s + g n π s) ∂unitCubeMeas n =
      ∫ s, f n π s ∂unitCubeMeas n + ∫ s, g n π s ∂unitCubeMeas n := fun π =>
    integral_add (integrable_cube_of_bdd (hf π) (hfm π)) (integrable_cube_of_bdd (hg π) (hgm π))
  rw [poissonTerm_eq_s_integral, poissonTerm_eq_s_integral, poissonTerm_eq_s_integral]
  simp only [hsplit, mul_add, Finset.sum_add_distrib]

omit [DecidableEq E] in
/-- Summability of the mark-free `markedPoissonExp` terms for a uniformly bounded family. -/
theorem summable_poissonTerm_s (r : E → ℝ) (hr : ∀ e, 0 ≤ r e)
    {F : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C : ℝ}
    (hF : ∀ n π s, |F n π s| ≤ C) :
    Summable fun n : ℕ => poissonTerm r (fun m π s _ => F m π s) n := by
  refine Summable.of_norm_bounded
    (((Real.summable_pow_div_factorial (∑ e, r e)).mul_left (Real.exp (-∑ e, r e))).mul_left C)
    fun n => ?_
  have hJ : ∀ π : Fin n → E, ‖∫ s, F n π s ∂unitCubeMeas n‖ ≤ C := fun π => by
    have h := norm_integral_le_of_norm_le_const (μ := unitCubeMeas n) (f := fun s => F n π s)
      (C := C) (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hF n π s)
    rwa [probReal_univ, mul_one] at h
  have hprod : ∀ π : Fin n → E, 0 ≤ ∏ k, r (π k) := fun π =>
    Finset.prod_nonneg fun k _ => hr (π k)
  have hsumπ : ∑ π : Fin n → E, (∏ k, r (π k)) = (∑ e, r e) ^ n :=
    (Fintype.sum_pow _ _).symm
  have hbound : ‖∑ π : Fin n → E, (∏ k, r (π k)) * ∫ s, F n π s ∂unitCubeMeas n‖ ≤
      C * (∑ e, r e) ^ n := by
    calc ‖∑ π : Fin n → E, (∏ k, r (π k)) * ∫ s, F n π s ∂unitCubeMeas n‖
        ≤ ∑ π : Fin n → E, ‖(∏ k, r (π k)) * ∫ s, F n π s ∂unitCubeMeas n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ π : Fin n → E, (∏ k, r (π k)) * C := Finset.sum_le_sum fun π _ => by
          rw [norm_mul, Real.norm_of_nonneg (hprod π)]
          exact mul_le_mul_of_nonneg_left (hJ π) (hprod π)
      _ = C * (∑ e, r e) ^ n := by rw [← Finset.sum_mul, hsumπ, mul_comm]
  have hc0 : 0 ≤ Real.exp (-∑ e, r e) / (n.factorial : ℝ) := by positivity
  change ‖poissonTerm r (fun m π s _ => F m π s) n‖ ≤
    C * (Real.exp (-∑ e, r e) * ((∑ e, r e) ^ n / (n.factorial : ℝ)))
  rw [poissonTerm_eq_s_integral, norm_mul, Real.norm_of_nonneg hc0]
  calc Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
        ‖∑ π : Fin n → E, (∏ k, r (π k)) * ∫ s, F n π s ∂unitCubeMeas n‖
      ≤ Real.exp (-∑ e, r e) / (n.factorial : ℝ) * (C * (∑ e, r e) ^ n) :=
        mul_le_mul_of_nonneg_left hbound hc0
    _ = C * (Real.exp (-∑ e, r e) * ((∑ e, r e) ^ n / (n.factorial : ℝ))) := by ring

omit [DecidableEq E] in
/-- Additivity for bounded functions of the first marks. -/
theorem markedPoissonExp_add_s {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ∀ n π s, |f n π s| ≤ C₁) (hg : ∀ n π s, |g n π s| ≤ C₂)
    (hfm : ∀ n (π : Fin n → E), Measurable (f n π))
    (hgm : ∀ n (π : Fin n → E), Measurable (g n π)) :
    markedPoissonExp r (fun n π s _ => f n π s + g n π s) =
      markedPoissonExp r (fun n π s _ => f n π s)
        + markedPoissonExp r (fun n π s _ => g n π s) := by
  unfold markedPoissonExp
  refine (tsum_congr fun n => poissonTerm_add_s r n (f := f) (g := g) (fun π s => hf n π s)
    (fun π s => hg n π s) (hfm n) (hgm n)).trans ?_
  exact Summable.tsum_add (summable_poissonTerm_s r hr hf) (summable_poissonTerm_s r hr hg)

omit [DecidableEq E] in
/-- The expectation of a finite sum of bounded first-mark observables is the sum of their
expectations. -/
theorem markedPoissonExp_sum_s {ι : Type*} {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (I : Finset ι)
    {f : ι → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C : ℝ}
    (hf : ∀ i ∈ I, ∀ n π s, |f i n π s| ≤ C)
    (hfm : ∀ i ∈ I, ∀ n (π : Fin n → E), Measurable (f i n π)) :
    markedPoissonExp r (fun n π s _ => ∑ i ∈ I, f i n π s) =
      ∑ i ∈ I, markedPoissonExp r (fun n π s _ => f i n π s) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact markedPoissonExp_const r 0
  | @insert a J haJ ih =>
    have hfa : ∀ n (π : Fin n → E) (s : Fin n → ℝ), |f a n π s| ≤ C := fun n π s =>
      hf a (Finset.mem_insert_self a J) n π s
    have hJb : ∀ n (π : Fin n → E) (s : Fin n → ℝ), |∑ i ∈ J, f i n π s| ≤ (J.card : ℝ) * C :=
      fun n π s => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ J, |f i n π s| ≤ ∑ _i ∈ J, C := Finset.sum_le_sum fun i hi =>
              hf i (Finset.mem_insert_of_mem hi) n π s
          _ = (J.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
    have hJm : ∀ n (π : Fin n → E), Measurable fun s : Fin n → ℝ => ∑ i ∈ J, f i n π s :=
      fun n π => Finset.measurable_sum J fun i hi => hfm i (Finset.mem_insert_of_mem hi) n π
    simp only [Finset.sum_insert haJ]
    rw [markedPoissonExp_add_s hr hfa hJb (hfm a (Finset.mem_insert_self a J)) hJm,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfm i (Finset.mem_insert_of_mem hi))]

omit [DecidableEq E] in
/-- Monotonicity for bounded functions of the first marks. -/
theorem markedPoissonExp_mono_s {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {C₁ C₂ : ℝ}
    (hf : ∀ n π s, |f n π s| ≤ C₁) (hg : ∀ n π s, |g n π s| ≤ C₂)
    (hfm : ∀ n (π : Fin n → E), Measurable (f n π))
    (hgm : ∀ n (π : Fin n → E), Measurable (g n π))
    (hle : ∀ n π s, f n π s ≤ g n π s) :
    markedPoissonExp r (fun n π s _ => f n π s) ≤ markedPoissonExp r (fun n π s _ => g n π s) := by
  have hdiff : ∀ n (π : Fin n → E) (s : Fin n → ℝ), |g n π s - f n π s| ≤ C₂ + C₁ :=
    fun n π s => (abs_sub _ _).trans (add_le_add (hg n π s) (hf n π s))
  have hadd : markedPoissonExp r (fun n π s _ => f n π s + (g n π s - f n π s)) =
      markedPoissonExp r (fun n π s _ => f n π s)
        + markedPoissonExp r (fun n π s _ => g n π s - f n π s) :=
    markedPoissonExp_add_s hr (g := fun n π s => g n π s - f n π s) hf hdiff hfm
      fun n π => (hgm n π).sub (hfm n π)
  have hsame : markedPoissonExp r (fun n π s _ => f n π s + (g n π s - f n π s)) =
      markedPoissonExp r (fun n π s _ => g n π s) := by
    congr 1
    funext n π s u
    ring
  have hnonneg : 0 ≤ markedPoissonExp r (fun n π s _ => g n π s - f n π s) :=
    markedPoissonExp_nonneg hr fun n π s _ => sub_nonneg.2 (hle n π s)
  linarith

omit [DecidableEq E] in
/-- Joint measurability and the stated bound give a measurable expectation in the parameter. -/
theorem measurable_markedPoissonExp_param {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {F : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ}
    (hFm : ∀ n (π : Fin n → E), Measurable fun p : ℝ × (Fin n → ℝ) => F p.1 n π p.2)
    (hFb : ∀ L : ℝ, ∃ C : ℝ, ∀ n π s, |F L n π s| ≤ C) :
    Measurable fun L : ℝ => markedPoissonExp r (fun n π s _ => F L n π s) := by
  have hterm : ∀ n : ℕ, Measurable fun L : ℝ => poissonTerm r (fun m π s _ => F L m π s) n := by
    intro n
    have hint : ∀ π : Fin n → E,
        Measurable fun L : ℝ => ∫ s, F L n π s ∂unitCubeMeas n := fun π =>
      (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := unitCubeMeas n)
        (hFm n π).stronglyMeasurable).measurable
    have heq : (fun L : ℝ => poissonTerm r (fun m π s _ => F L m π s) n) = fun L : ℝ =>
        Real.exp (-∑ e, r e) / (n.factorial : ℝ) *
          ∑ π : Fin n → E, (∏ k, r (π k)) * ∫ s, F L n π s ∂unitCubeMeas n := by
      funext L
      exact poissonTerm_eq_s_integral r (fun m π s => F L m π s) n
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum _ fun π _ => measurable_const.mul (hint π))
  unfold markedPoissonExp
  refine measurable_of_tendsto_metrizable' (Filter.atTop : Filter ℕ)
    (f := fun N (L : ℝ) => ∑ n ∈ Finset.range N, poissonTerm r (fun m π s _ => F L m π s) n)
    (fun N => Finset.measurable_sum _ fun n _ => hterm n) ?_
  rw [tendsto_pi_nhds]
  intro L
  obtain ⟨C, hC⟩ := hFb L
  exact (summable_poissonTerm_s r hr hC).hasSum.tendsto_sum_nat

omit [DecidableEq E] in
/-- Interchange integration over a measurable set with expectation in the first marks. -/
theorem setIntegral_markedPoissonExp_swap_s {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {S : Set ℝ} (hS : MeasurableSet S)
    {F : ℝ → ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {B : ℝ → ℝ}
    (hB : IntegrableOn B S) (hB0 : ∀ v ∈ S, 0 ≤ B v)
    (hF0 : ∀ v ∈ S, ∀ n π s, 0 ≤ F v n π s) (hFB : ∀ v ∈ S, ∀ n π s, F v n π s ≤ B v)
    (hFm : ∀ n (π : Fin n → E), Measurable fun p : ℝ × (Fin n → ℝ) => F p.1 n π p.2) :
    (∫ v in S, markedPoissonExp r (fun n π s _ => F v n π s)) =
      markedPoissonExp r (fun n π s _ => ∫ v in S, F v n π s) := by
  have hL : ∀ v : ℝ, markedPoissonExp r (fun n π s _ => F v n π s) =
      markedPoissonExp r (fun n π _ u => F v n π u) := fun v =>
    markedPoissonExp_swap_su r (fun n π s => F v n π s)
  have hR : markedPoissonExp r (fun n π s _ => ∫ v in S, F v n π s) =
      markedPoissonExp r (fun n π _ u => ∫ v in S, F v n π u) :=
    markedPoissonExp_swap_su r (fun n π s => ∫ v in S, F v n π s)
  simp only [hL]
  rw [hR]
  exact setIntegral_markedPoissonExp_swap hr hS hB hB0 hF0 hFB hFm

/-- The count and marked expectations coincide on functions of the occupied labels. -/
theorem markedPoissonExp_occupied_eq_poissonExp {v : ℝ} (hv : 0 ≤ v) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (F : (E → Bool) → ℝ) :
    markedPoissonExp (fun e => v * r e) (fun _ π _ _ => F (occupied π)) =
      poissonExp v r (fun k => F (openOfCount k)) := by
  rw [markedPoissonExp_occupied, poissonExp_comp_openOfCount hv hr]

end ProbabilityTheory
