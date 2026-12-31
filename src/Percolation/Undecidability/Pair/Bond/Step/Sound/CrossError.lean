/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.CrossContact
public import Percolation.Undecidability.Pair.Bond.Stars.ResponseBounds

/-!
# Error of the paired response and of the recovered marginal

First isolate the centres, keeping the actual rates, then compare with the nominal rates.
The marginal rows are exact. For the remaining rows the determinant factor in the tolerance
cancels the division in Cramer's rule. See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open BernoulliCube Matrix Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate

private theorem trace_dist {X Y : Type*} [Finite X] [Finite Y] (f : X → Y)
    (α β : Setoid Y → ℝ) : l1Norm (lawComap f α - lawComap f β) ≤ l1Norm (α - β) := by
  have he : lawComap f α - lawComap f β = lawComap f (α - β) := by
    rw [sub_eq_iff_eq_add, ← lawComap_add, sub_add_cancel]
  rw [he]; exact l1Norm_lawComap_le _ _

private theorem join_dist {X : Type*} [Finite X] (α β : Setoid X → ℝ) {γ : Setoid X → ℝ}
    (hn : ∀ π, 0 ≤ γ π) (hs : ∑ π, γ π = 1) :
    l1Norm (lawJoin α γ - lawJoin β γ) ≤ l1Norm (α - β) := by
  have he : lawJoin α γ - lawJoin β γ = lawJoin (α - β) γ := by
    rw [sub_eq_iff_eq_add, lawJoin_comm α, lawJoin_comm β, lawJoin_comm (α - β),
      ← lawJoin_add_right, sub_add_cancel]
  rw [he]; exact l1Norm_lawJoin_le _ hn hs

section Pair

variable {A : Type*} [Fintype A] [DecidableEq A]

private noncomputable def additions (t s : A → ℝ) :=
  lawJoin (lawMap (Option.elim' (.inl (0 : Fin 2)) Sum.inr) (starCenterLaw t))
    (lawMap (Option.elim' (.inl (1 : Fin 2)) Sum.inr) (starCenterLaw s))

private theorem additions_nonneg {t s : A → ℝ} (ht : IsBias t) (hs : IsBias s) (π) :
    0 ≤ additions t s π :=
  lawJoin_nonneg (lawMap_nonneg _ (starCenterLaw_nonneg ht))
    (lawMap_nonneg _ (starCenterLaw_nonneg hs)) π

private theorem sum_additions (t s : A → ℝ) : ∑ π, additions t s π = 1 := by
  rw [additions, sum_lawJoin, sum_lawMap, sum_lawMap, sum_starCenterLaw, sum_starCenterLaw, one_mul]

omit [DecidableEq A] in
private theorem sum_rate_dist {t t' : A → ℝ} {e : ℝ} (h : ∀ u, |t u - t' u| ≤ e) :
    ∑ u, |t u - t' u| ≤ Fintype.card A * e := by
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

private theorem perturb [Nonempty A] :
    ∃ L : ℝ, 0 < L ∧ ∀ (ν : Setoid (Fin 2 ⊕ A) → ℝ) (t s t' s' : A → ℝ) (e b : ℝ),
      (∀ π, 0 ≤ ν π) → (∑ π, ν π = 1) →
      (∀ u, t u ∈ Set.Icc (0 : ℝ) (1 / 4)) → (∀ u, s u ∈ Set.Icc (0 : ℝ) (1 / 4)) →
      (∀ u, t' u ∈ Set.Icc (0 : ℝ) (1 / 4)) → (∀ u, s' u ∈ Set.Icc (0 : ℝ) (1 / 4)) →
      (∀ u, |t u - t' u| ≤ e) → (∀ u, |s u - s' u| ≤ e) →
      l1Norm (ν - lawMap Sum.inr (lawComap Sum.inr ν)) ≤ b →
      let ρ := lawJoin ν (additions t s)
      |(1 - connProb ρ (.inl 0) (.inl 1)) - pairedResponse t' s' (lawComap Sum.inr ρ)| ≤
        b + L * (2 * (Fintype.card A * e) + b) := by
  obtain ⟨L, hL, -, hlip⟩ := exists_pairedResponse_lipschitz (A := A)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  refine ⟨L, hL, ?_⟩
  intro ν t s t' s' e b hn hsum ht hs ht' hs' hdt hds he ρ
  let ν₀ := lawMap (Sum.inr : A → Fin 2 ⊕ A) (lawComap Sum.inr ν)
  let ρ₀ := lawJoin ν₀ (additions t s)
  have hbox : Set.Icc (0 : ℝ) (1 / 4) ⊆ Set.Ico 0 1 :=
    fun _ h => ⟨h.1, h.2.trans_lt (by norm_num)⟩
  have ha := additions_nonneg (t := t) (s := s)
    (fun u => Set.Ico_subset_Icc_self (hbox (ht u)))
    (fun u => Set.Ico_subset_Icc_self (hbox (hs u)))
  have hd : l1Norm (ρ - ρ₀) ≤ b := (join_dist ν ν₀ ha (sum_additions _ _)).trans he
  have hnorm : l1Norm (lawComap Sum.inr ρ) = 1 := by
    refine l1Norm_eq_one_of_nonneg_sum (lawComap_nonneg _ (lawJoin_nonneg hn ha)) ?_
    rw [sum_lawComap, sum_lawJoin, hsum, sum_additions, one_mul]
  refine (abs_sub_le _ (1 - connProb ρ₀ (.inl 0) (.inl 1)) _).trans (add_le_add ?_ ?_)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (abs_lawProb_sub_le_l1Norm ρ ρ₀ _).trans hd
  · have hex : 1 - connProb ρ₀ (.inl 0) (.inl 1) = pairedResponse t s (lawComap Sum.inr ρ₀) :=
      pairedResponse_exact_of_mem_Ico ((sum_lawComap Sum.inr ν).trans hsum)
        (fun u => hbox (ht u)) (fun u => hbox (hs u))
    rw [hex, abs_sub_comm]
    refine (hlip t' s' t s ht' hs' ht hs (lawComap Sum.inr ρ) (lawComap Sum.inr ρ₀)).trans ?_
    rw [hnorm, mul_one, two_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ((trace_dist _ _ _).trans hd)) hL.le
    exact add_le_add (sum_rate_dist fun u => (abs_sub_comm _ _).le.trans (hdt u))
      (sum_rate_dist fun u => (abs_sub_comm _ _).le.trans (hds u))

end Pair

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw} {d : ℝ}

namespace RecoveredStep

variable (R : RecoveredStep T ε μ d)

private def rateBounds (e x y : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ y ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ |x - y| ≤ e

private theorem zero_bounds (he : 0 ≤ Checks.loss T ε μ) :
    rateBounds (108 * Checks.loss T ε μ) 0 0 := by
  unfold rateBounds
  rw [sub_zero, abs_zero]
  exact ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, by positivity⟩

private theorem arm_bounds (w : G.Center) (i : G.Arm w) :
    rateBounds (108 * Checks.loss T ε μ) (G.armRate R.q w i) (T.rate w (G.tau μ) i) := by
  have hq := R.arm_isBias w
  have ht := T.rate_isBias w R.checks.tau_mem
  exact ⟨⟨(hq i).1, (single_le_sum (fun j _ => (hq j).1) (mem_univ i)).trans
    (R.sum_arm_le_quarter w)⟩, ⟨(ht i).1, (single_le_sum (fun j _ => (ht j).1) (mem_univ i)).trans
    (T.sum_rate_le_quarter w R.checks.tau_mem)⟩, (R.dist w i).trans
      (mul_le_mul_of_nonneg_left R.checks.tol_le_loss (by norm_num))⟩

private theorem first_bounds (i : Fin G.h) (u : G.A) :
    rateBounds (108 * Checks.loss T ε μ) (extB (G.armRate R.q (.inl i)) u)
      (extB (T.rate (.inl i) (G.tau μ)) u) := by
  cases u with
  | none => exact zero_bounds R.checks.loss_nonneg
  | some b => exact R.arm_bounds (.inl i) b

private theorem second_bounds (j : Fin G.l) (u : G.A) :
    rateBounds (108 * Checks.loss T ε μ) (extT G.C (G.armRate R.q (.inr j)) u)
      (extT G.C (T.rate (.inr j) (G.tau μ)) u) := by
  cases u with
  | none => exact R.arm_bounds (.inr j) none
  | some b =>
    by_cases hb : b ∈ G.C
    · erw [extT_some, extT_some, dite_eq_left hb, dite_eq_left hb]
      exact R.arm_bounds (.inr j) (some ⟨b, hb⟩)
    · erw [extT_of_notMem _ _ hb, extT_of_notMem _ _ hb]
      exact zero_bounds R.checks.loss_nonneg

private theorem paired_trace (i : Fin G.h) (j : Fin G.l) :
    lawJoin (R.pairBase i j) (additions (extB (G.armRate R.q (.inl i)))
      (extT G.C (G.armRate R.q (.inr j)))) = lawComap (G.kStructEmb ∘ G.pairPlace i j) μ := by
  rw [lawComap_comp, R.trace, G.trace_pair]
  rfl

private theorem isolationCost_pos (G : StepGeom) (hd : 0 < d) : 0 < isolationCost G d := by
  have hc := contactCost_pos G
  unfold isolationCost; positivity

/-- Uniform error in the predicted separation reading of any pair of centres. -/
theorem exists_pair_bound (G : StepGeom) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw}, RecoveredStep T ε μ d →
      ∀ i j, |G.readings μ (.inr (i, j)) - pairedResponse (extB (T.rate (.inl i) (G.tau μ)))
        (extT G.C (T.rate (.inr j) (G.tau μ))) (G.marginal μ)| ≤ C * Checks.loss T ε μ := by
  obtain ⟨L, hL, hl⟩ := perturb (A := G.A)
  have hi := isolationCost_pos G hd
  refine ⟨isolationCost G d + L * (2 * (Fintype.card G.A * 108) + isolationCost G d),
    by positivity, ?_⟩
  intro T ε μ R i j
  have hb := R.first_bounds i
  have ht := R.second_bounds j
  have he := hl (R.pairBase i j) _ _ _ _ _ _ (R.pairBase_nonneg i j) (R.sum_pairBase i j)
    (fun u => (hb u).1) (fun u => (ht u).1) (fun u => (hb u).2.1) (fun u => (ht u).2.1)
    (fun u => (hb u).2.2) (fun u => (ht u).2.2) (R.isolate i j)
  dsimp only at he
  erw [R.paired_trace i j, connProb_lawComap, ← lawComap_comp] at he
  exact he.trans_eq (by ring)

end RecoveredStep

private theorem matrix_read (T : StepTemplate G) (μ : G.PreLaw) (π : Setoid G.A) :
    (T.matrix (G.tau μ) *ᵥ G.marginal μ) π =
      rectEvalMap G.C (fun i => T.rate (.inl i) (G.tau μ)) (fun j => T.rate (.inr j) (G.tau μ))
        (G.marginal μ) (T.rowSel π) := by
  exact congrFun (rectMatrix_mulVec G.C (fun i => T.rate (.inl i) (G.tau μ))
    (fun j => T.rate (.inr j) (G.tau μ)) (G.marginal μ)) (T.rowSel π)

private theorem cramer_bound {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hd : M.det ≠ 0) {B δ : ℝ} (hb : ∀ i j, |M.adjugate i j| ≤ B)
    {x b : I → ℝ} (he : ∀ i, |b i - (M *ᵥ x) i| ≤ δ * |M.det|) (i : I) :
    |(M⁻¹ *ᵥ b) i - x i| ≤ Fintype.card I * (B * δ) := by
  have hc : M.det • (M⁻¹ *ᵥ b - x) = M.adjugate *ᵥ (b - M *ᵥ x) := by
    rw [smul_sub, M.det_smul_inv_mulVec_eq_cramer _ (isUnit_iff_ne_zero.mpr hd),
      cramer_eq_adjugate_mulVec, mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hd)
  rw [← abs_mul]
  change |(M.det • (M⁻¹ *ᵥ b - x)) i| ≤ _
  rw [hc, mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans_eq
    (show ∑ _j : I, B * (δ * |M.det|) = _ by rw [sum_const, card_univ, nsmul_eq_mul]; ring))
  rw [abs_mul]
  exact mul_le_mul (hb i j) (he j) (abs_nonneg _) ((abs_nonneg _).trans (hb i j))

/-- Uniform coordinate error for the missing marginal, after cancellation of the determinant. -/
theorem exists_estimate_bound (T : StepTemplate G) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℚ} {μ : G.PreLaw}, RecoveredStep T ε μ d →
      ∀ π, |T.estimate μ π - G.marginal μ π| ≤ C * ((ε : ℝ) * G.valLeaf μ) := by
  obtain ⟨B, hb, hadj⟩ := T.exists_adjugate_bound
  obtain ⟨K, hk, hp⟩ := RecoveredStep.exists_pair_bound G hd
  refine ⟨Fintype.card (Setoid G.A) * (B * K), by positivity, ?_⟩
  intro ε μ R π
  refine (cramer_bound (δ := K * ((ε : ℝ) * G.valLeaf μ)) R.checks.det_ne
    (hadj _ R.checks.tau_mem)
    (x := G.marginal μ) (b := G.readings μ ∘ T.rowSel) ?_ π).trans_eq (by ring)
  intro ρ
  rw [matrix_read, Function.comp_apply, mul_assoc K]
  cases T.rowSel ρ with
  | inl σ =>
    change |lawComap G.first μ σ - lawComap some (G.marginal μ) σ| ≤ _
    rw [StepGeom.marginal, ← lawComap_comp]
    change |lawComap G.first μ σ - lawComap G.first μ σ| ≤ K * Checks.loss T ε μ
    rw [sub_self, abs_zero]
    exact mul_nonneg hk.le R.checks.loss_nonneg
  | inr p => exact hp R p.1 p.2

end Percolation.BondPair.StepTemplate
