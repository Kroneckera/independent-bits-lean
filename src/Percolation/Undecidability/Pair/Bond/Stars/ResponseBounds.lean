/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.Response
public import Percolation.Law.L1
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform bounds for paired readings

On a compact rate box below one, the vector of responses to point masses is continuously
differentiable. Its supremum and Lipschitz bounds control the response to any signed law
in total absolute mass. See `GUIDE.md` §10.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A valid mark has relative weight between zero and one. -/
theorem starPointedVal_mem_Icc {π : Setoid A} {L : Finset A} (hL : L ∈ blockSet π)
    {t : A → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) :
    starPointedVal π L t ∈ Set.Icc (0 : ℝ) 1 := by
  have hu := starPointedVal_num_nonneg ht0 ht1
  have hd := starPointedVal_den_pos (t := t) (fun i => ⟨ht0 i, ht1 i⟩) π
  exact ⟨div_nonneg (hu L) hd.le, (div_le_one hd).mpr
    ((single_le_sum (fun K _ => hu K) hL).trans (le_add_of_nonneg_left zero_le_one))⟩

private theorem smooth_mark {η : ℝ} (hη : η < 1) (π : Setoid A) (L : Finset A) :
    ContDiffOn ℝ 1 (starPointedVal π L) (Set.Icc 0 (fun _ => η)) := by
  have hu (K : Finset A) : ContDiffOn ℝ 1 (fun t : A → ℝ => (∏ i ∈ K, (1 - t i)⁻¹) - 1)
      (Set.Icc 0 (fun _ => η)) := by
    refine ContDiffOn.sub (contDiffOn_prod fun i _ => ?_) contDiffOn_const
    exact (contDiffOn_const.sub (contDiff_apply ℝ (fun _ : A => ℝ) i).contDiffOn).inv
      fun t ht => (sub_pos.mpr ((ht.2 i).trans_lt hη)).ne'
  refine (hu L).div (contDiffOn_const.add (ContDiffOn.sum fun K _ => hu K)) fun t ht => ?_
  exact (starPointedVal_den_pos (t := t) (fun i => ⟨ht.1 i, (ht.2 i).trans_lt hη⟩) π).ne'

private theorem smooth_coeff [Nonempty A] {η : ℝ} (hη : η < 1) (π : Setoid A) :
    ContDiffOn ℝ 1 (fun p : (A → ℝ) × (A → ℝ) => pairedCoeff π p.1 p.2)
      ((Set.Icc 0 (fun _ => η)) ×ˢ (Set.Icc 0 (fun _ => η))) := by
  have h (L K : Finset A) : ContDiffOn ℝ 1 (fun p : (A → ℝ) × (A → ℝ) =>
      starPointedVal π L p.1 * starPointedVal π K p.2)
      ((Set.Icc 0 (fun _ => η)) ×ˢ (Set.Icc 0 (fun _ => η))) :=
    ((smooth_mark hη π L).comp contDiff_fst.contDiffOn Set.mapsTo_fst_prod).mul
      ((smooth_mark hη π K).comp contDiff_snd.contDiffOn Set.mapsTo_snd_prod)
  by_cases hπ : π = ⊤
  · subst π
    simp only [pairedCoeff_top]
    refine ContDiffOn.congr (f := fun p => 1 - (1 - ∏ i, (1 - p.1 i)) *
      (1 - ∏ i, (1 - p.2 i))) (by fun_prop) ?_
    intro p hp
    rw [starPointedVal_top (fun i => ((hp.1.2 i).trans_lt hη).ne),
      starPointedVal_top (fun i => ((hp.2.2 i).trans_lt hη).ne)]
  simp only [pairedCoeff_of_ne_top hπ]
  exact contDiffOn_const.mul (ContDiffOn.sum fun L _ => ContDiffOn.sum fun K _ => h L K)

private theorem abs_linear_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) →ₗ[ℝ] ℝ) {B : ℝ} (h : ∀ i, |F (Pi.single i 1)| ≤ B) (μ : ι → ℝ) :
    |F μ| ≤ B * l1Norm μ := by
  conv_lhs => rw [pi_eq_sum_univ' μ, map_sum]
  rw [l1Norm, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq A] in
private theorem dist_le_mass (t u : A → ℝ) : dist t u ≤ ∑ i, |t i - u i| := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
  exact fun i => (Real.norm_eq_abs _).le.trans
    (single_le_sum (fun j _ => abs_nonneg (t j - u j)) (mem_univ i))

/-- A common bound for the response and its variation in the rates and the signed law. -/
theorem exists_pairedResponse_lipschitz [Nonempty A] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t s : A → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) η) → (∀ i, s i ∈ Set.Icc (0 : ℝ) η) →
        ∀ lam : Setoid A → ℝ, |pairedResponse t s lam| ≤ C * l1Norm lam) ∧
      (∀ t s t' s' : A → ℝ,
        (∀ i, t i ∈ Set.Icc (0 : ℝ) η) → (∀ i, s i ∈ Set.Icc (0 : ℝ) η) →
        (∀ i, t' i ∈ Set.Icc (0 : ℝ) η) → (∀ i, s' i ∈ Set.Icc (0 : ℝ) η) →
        ∀ lam lam' : Setoid A → ℝ,
          |pairedResponse t s lam - pairedResponse t' s' lam'| ≤
            C * ((∑ i : A, |t i - t' i| + ∑ i : A, |s i - s' i|) * l1Norm lam +
              l1Norm (lam - lam'))) := by
  let I : Set (A → ℝ) := Set.Icc 0 (fun _ => η)
  let F (p : (A → ℝ) × (A → ℝ)) (σ : Setoid A) := pairedResponse p.1 p.2 (Pi.single σ 1)
  have hc : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hd : ContDiffOn ℝ 1 F (I ×ˢ I) := by
    refine contDiffOn_pi.mpr fun σ => ?_
    simp only [F, pairedResponse_apply]
    exact ContDiffOn.sum fun π _ => (smooth_coeff hη1 π).mul contDiffOn_const
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨K, hk⟩ := hd.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) hc
  have hmem {t : A → ℝ} (h : ∀ i, t i ∈ Set.Icc 0 η) : t ∈ I :=
    ⟨fun i => (h i).1, fun i => (h i).2⟩
  have h0 : (0 : A → ℝ) ∈ I := hmem fun _ => ⟨le_rfl, hη0⟩
  have hB := (norm_nonneg _).trans (hb (0, 0) ⟨h0, h0⟩)
  let C := max (B + 1) (K : ℝ)
  have hbound (p) (hp : p ∈ I ×ˢ I) := abs_linear_le (pairedResponse p.1 p.2) (B := C)
    fun i => (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (F p) i).trans
      ((hb p hp).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))))
  refine ⟨C, lt_max_of_lt_left (add_pos_of_nonneg_of_pos hB zero_lt_one),
    fun t s ht hs => hbound (t, s) ⟨hmem ht, hmem hs⟩, ?_⟩
  intro t s t' s' ht hs ht' hs' μ ν
  have hp : (t', s') ∈ I ×ˢ I := ⟨hmem ht', hmem hs'⟩
  rw [mul_add, ← mul_assoc]
  refine (abs_sub_le _ (pairedResponse t' s' μ) _).trans (add_le_add ?_ ?_)
  · refine abs_linear_le (pairedResponse t s - pairedResponse t' s') (fun i => ?_) μ
    rw [LinearMap.sub_apply, ← Real.dist_eq]
    refine (dist_le_pi_dist (F (t, s)) (F (t', s')) i).trans
      ((hk.dist_le_mul _ ⟨hmem ht, hmem hs⟩ _ hp).trans ?_)
    refine mul_le_mul (le_max_right _ _) ?_ dist_nonneg (le_trans K.coe_nonneg (le_max_right _ _))
    rw [Prod.dist_eq]
    exact max_le ((dist_le_mass t t').trans (le_add_of_nonneg_right (l1Norm_nonneg (s - s'))))
      ((dist_le_mass s s').trans (le_add_of_nonneg_left (l1Norm_nonneg (t - t'))))
  · rw [← map_sub]
    exact hbound _ hp _

end Percolation.BondPair
