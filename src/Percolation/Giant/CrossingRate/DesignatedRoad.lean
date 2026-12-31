/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterMerge
public import Percolation.Giant.CrossingRate.TruncationLoss

/-!
# Exposures and endpoint tests on a designated edge

Condition on the retained counts. An edge with positive designated weight still crosses
in this configuration, so testing both endpoints suffices for candidacy. The same
single-edge estimate gives integrability in the scale for either test. See `GUIDE.md` §8.
-/

@[expose] public section

/-! ### Exposing the cluster of one endpoint -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Mean designated weight retained by the test at both endpoints. -/
noncomputable def candidateExp (G : Network V E) (r : E → ℝ) (n h L : ℝ) (e : E) : ℝ :=
  open Classical in
  poissonExp (1 - Real.exp (-L)) r fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
    if IsCandidate G (h ^ 2 / Real.exp (-L) ^ 2) e k₁ then desigWeight G r n e (k₁ + k₂) else 0

/-- Mean designated weight retained by the test at one endpoint. -/
noncomputable def endpointExp (G : Network V E) (r : E → ℝ) (n h L : ℝ) (x : V) (e : E) : ℝ :=
  poissonExp (1 - Real.exp (-L)) r fun k₁ => poissonExp (Real.exp (-L)) r fun k₂ =>
    if h ^ 2 / Real.exp (-L) ^ 2 ≤ (clusterAtoms G k₁ ⟦x⟧ : ℝ) then
      desigWeight G r n e (k₁ + k₂) else 0

/-- Network remaining after all edges touching `A` are read. -/
def exterior (G : Network V E) (A : Finset V) : Network V {f // f ∉ incEdges G A} :=
  G.comp Subtype.val

variable [DecidableEq E]

/-- Combine the revealed and unrevealed counts. -/
def glueCounts (G : Network V E) (A : Finset V) (κ : {f // f ∈ incEdges G A} → ℕ)
    (ξ : {f // f ∉ incEdges G A} → ℕ) : E → ℕ :=
  fun f => if h : f ∈ incEdges G A then κ ⟨f, h⟩ else ξ ⟨f, h⟩

/-- The exposed edges connect all of `A` to the root and cannot leave `A`. -/
def IsExposure (G : Network V E) (u : V) (A : Finset V) (κ : {f // f ∈ incEdges G A} → ℕ) : Prop :=
  u ∈ A ∧ (∀ v ∈ A, G.conn (openOfCount (glueCounts G A κ fun _ => 0)) u v) ∧
    ∀ f : {f // f ∈ incEdges G A}, 0 < κ f → G.members f.val ⊆ A

/-- Probability of the counts read in an exposure. -/
noncomputable def exposureWeight (G : Network V E) (r : E → ℝ) (A : Finset V)
    (κ : {f // f ∈ incEdges G A} → ℕ) : ℝ :=
  poissonWeight 1 (fun f : {f // f ∈ incEdges G A} => r f.val) κ

/-- The weight passing the exterior cluster test, averaged over the two thinned fields. -/
noncomputable def exteriorExp (G : Network V E) (r : E → ℝ) (n h L : ℝ) (u : V) (e : E)
    (A : Finset V) (κ : {f // f ∈ incEdges G A} → ℕ) : ℝ :=
  poissonExp (1 - Real.exp (-L)) (fun f : {f // f ∉ incEdges G A} => r f.val) fun ξ₁ =>
    poissonExp (Real.exp (-L)) (fun f : {f // f ∉ incEdges G A} => r f.val) fun ξ₂ =>
      if h ^ 2 / Real.exp (-L) ^ 2 ≤ (clusterAtoms (exterior G A) ξ₁ ⟦u⟧ : ℝ) then
        desigWeight G r n e (glueCounts G A κ (ξ₁ + ξ₂)) else 0

/-- Logarithmic correction for the wait prefix ending at the threshold count. -/
noncomputable def prefixPenalty (h L : ℝ) : ℝ :=
  (⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ : ℝ) * (-Real.log (1 - Real.exp (-L)) - Real.exp (-L))

/-- Score coefficient of a wait before the threshold count. -/
noncomputable def prefixCoeff (h L : ℝ) (k : ℕ) : ℝ :=
  if k < ⌈h ^ 2 / Real.exp (-L) ^ 2⌉₊ then Real.exp (-L) else 0

end Percolation.CrossingRate

/-! ### Endpoint tests on a designated edge -/

open Finset MeasureTheory ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E} {r : E → ℝ}

private theorem abs_desigWeight_le_sum (G : Network V E) (hr : ∀ e, 0 ≤ r e) (n : ℝ)
    (e : E) (k : E → ℕ) : |desigWeight G r n e k| ≤ ∑ f, r f := by
  rw [abs_of_nonneg (desigWeight_nonneg ..)]
  exact (desigWeight_le_edgeCrossingRate G hr n e k).trans (edgeCrossingRate_le_sum G hr _ e)

/-- Averaging over the deleted counts preserves the bound by the total rate. -/
private theorem abs_mean_desigWeight_le_sum (G : Network V E) (hr : ∀ e, 0 ≤ r e) {t : ℝ}
    (ht : 0 ≤ t) (n : ℝ) (e : E) (k : E → ℕ) :
    |poissonExp t r (fun l => desigWeight G r n e (k + l))| ≤ ∑ f, r f := by
  have hs := (hasSum_poissonWeight t r).mul_right (∑ f, r f)
  rw [one_mul] at hs
  rw [← Real.norm_eq_abs, poissonExp_def]
  refine tsum_of_norm_bounded hs fun l => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg ht hr l)]
  exact mul_le_mul_of_nonneg_left (abs_desigWeight_le_sum G hr n e _) (poissonWeight_nonneg ht hr l)

/-- If both endpoint tests pass but the edge is not a candidate, no completion of the
counts can give it positive weight. -/
private theorem desigWeight_eq_zero_of_not_candidate (hr : ∀ e, 0 ≤ r e) {n s : ℝ}
    {e : E} {x y : V} (hm : G.members e = {x, y}) {k : E → ℕ}
    (hx : s ≤ (clusterAtoms G k ⟦x⟧ : ℝ)) (hy : s ≤ (clusterAtoms G k ⟦y⟧ : ℝ))
    (hc : ¬IsCandidate G s e k) (l : E → ℕ) : desigWeight G r n e (k + l) = 0 := by
  refine le_antisymm ((desigWeight_le_edgeCrossingRate G hr n e _).trans_eq
    (Network.edgeCrossingRate_eq_zero r ?_)) (desigWeight_nonneg ..)
  intro h
  obtain ⟨u, hu, v, hv, huv⟩ := (G.exists_crosses_iff ..).mp h
  refine hc ⟨⟨u, hu, v, hv, fun h' => huv (conn_openOfCount_mono G le_self_add h')⟩, ?_⟩
  simpa only [hm, forall_mem_insert, mem_singleton, forall_eq] using And.intro hx hy

open Classical in
/-- The two one-endpoint means, less the unrestricted mean, bound the candidate mean
from below. The test threshold and thinning parameter may be chosen independently. -/
theorem candidateExp_lower (hr : ∀ e, 0 < r e) {n s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {e : E} {x y : V} (hm : G.members e = {x, y}) :
    poissonExp (1 - t) r (fun k₁ => poissonExp t r fun k₂ =>
        if IsCandidate G s e k₁ then desigWeight G r n e (k₁ + k₂) else 0) ≥
      poissonExp (1 - t) r (fun k₁ => poissonExp t r fun k₂ =>
        if s ≤ (clusterAtoms G k₁ ⟦x⟧ : ℝ) then desigWeight G r n e (k₁ + k₂) else 0) +
      poissonExp (1 - t) r (fun k₁ => poissonExp t r fun k₂ =>
        if s ≤ (clusterAtoms G k₁ ⟦y⟧ : ℝ) then desigWeight G r n e (k₁ + k₂) else 0) -
      poissonExp 1 r (desigWeight G r n e) := by
  have hr₀ := fun f => (hr f).le
  have hM : 0 ≤ ∑ f, r f := sum_nonneg fun f _ => hr₀ f
  have hu := sub_nonneg.mpr ht1
  let H (k : E → ℕ) := poissonExp t r (fun l => desigWeight G r n e (k + l))
  have hb (k) : |H k| ≤ ∑ f, r f := abs_mean_desigWeight_le_sum G hr₀ ht0 n e k
  have hthin := poissonExp_thinning hu ht0 hr₀
    (polyGrowth_of_bdd hM (abs_desigWeight_le_sum G hr₀ n e))
  rw [sub_add_cancel] at hthin
  have htest (k : E → ℕ) (p : Prop) [Decidable p] :
      poissonExp t r (fun l => if p then desigWeight G r n e (k + l) else 0) =
        if p then H k else 0 := by
    by_cases hp : p <;> simp only [hp, ↓reduceIte, H, poissonExp_const]
  have hg (P : (E → ℕ) → Prop) [DecidablePred P] :
      PolyGrowth (fun k => if P k then H k else 0) := by
    refine polyGrowth_of_bdd hM fun k => ?_
    split
    · exact hb k
    · rwa [abs_zero]
  have hx := hg (fun k => s ≤ (clusterAtoms G k ⟦x⟧ : ℝ))
  have hy := hg (fun k => s ≤ (clusterAtoms G k ⟦y⟧ : ℝ))
  have hc := hg (IsCandidate G s e)
  have hH := polyGrowth_of_bdd hM hb
  simp_rw [htest]
  rw [ge_iff_le, sub_le_iff_le_add, ← hthin, ← poissonExp_add hu hr₀ hx hy,
    ← poissonExp_add hu hr₀ hc hH]
  refine poissonExp_mono hu hr₀ (hx.add hy) (hc.add hH) fun k => ?_
  have h₀ : 0 ≤ H k := poissonExp_nonneg ht0 hr₀ fun _ => desigWeight_nonneg ..
  have hle : H k ≤ (if IsCandidate G s e k then H k else 0) + H k :=
    le_add_of_nonneg_left (ite_nonneg h₀ le_rfl)
  by_cases h₁ : s ≤ (clusterAtoms G k ⟦x⟧ : ℝ)
  · rw [ite_eq_left h₁]
    by_cases h₂ : s ≤ (clusterAtoms G k ⟦y⟧ : ℝ)
    · rw [ite_eq_left h₂]
      refine add_le_add ?_ le_rfl
      split
      · exact le_rfl
      · next h =>
        simp only [H, desigWeight_eq_zero_of_not_candidate hr₀ hm h₁ h₂ h, poissonExp_const,
          le_refl]
    · rwa [ite_eq_right h₂, add_zero]
  · rw [ite_eq_right h₁, zero_add]
    split
    · exact hle
    · exact h₀.trans hle

/-- A test on the retained counts may jump in the threshold. Monotonicity in that
threshold suffices for measurability, even when the threshold varies with the scale. -/
private theorem intervalIntegrable_designated_test (G : Network V E) (hr : ∀ e, 0 ≤ r e)
    (n : ℝ) (e : E) {s : ℝ → ℝ} (hs : Measurable s) (P : ℝ → (E → ℕ) → Prop)
    [∀ z k, Decidable (P z k)] (hP : ∀ k, Antitone fun z => P z k) (a b : ℝ) :
    IntervalIntegrable (fun L => poissonExp (1 - Real.exp (-L)) r fun k =>
      poissonExp (Real.exp (-L)) r fun l =>
        if P (s L) k then desigWeight G r n e (k + l) else 0) volume a b := by
  have hanti (k l : E → ℕ) :
      Antitone fun z => if P z k then desigWeight G r n e (k + l) else 0 := by
    intro x y hxy
    dsimp only
    by_cases hy : P y k
    · have hx : P x k := hP k hxy hy
      rw [ite_eq_left hy, ite_eq_left hx]
    · rw [ite_eq_right hy]
      exact ite_nonneg (desigWeight_nonneg ..) le_rfl
  -- For a reversed interval the outer intensity may be negative. Compare its absolute
  -- weights with the Poisson law at the absolute intensity, using the scale identity.
  let M := ∑ f, r f
  let c (t : ℝ) := Real.exp ((t - (1 - |1 - t|)) * M)
  have habs (t : ℝ) (k : E → ℕ) :
      |poissonWeight (1 - t) r k| = c t * poissonWeight |1 - t| r k := by
    have h := poissonWeight_one_sub (1 - |1 - t|) r k
    rw [sub_sub_cancel] at h
    unfold c M
    rw [poissonWeight_one_sub t, h, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (poissonWeight_nonneg zero_le_one hr k), ← mul_assoc, ← mul_assoc,
      ← Real.exp_add, ← add_mul, sub_add_cancel]
  have hcont : Continuous fun L : ℝ => c (Real.exp (-L)) * M := by unfold c; fun_prop
  refine (hcont.intervalIntegrable a b).mono_fun' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold poissonExp
    refine Measurable.tsum fun k => Measurable.mul ?_ (Measurable.tsum fun l =>
      Measurable.mul ?_ ((hanti k l).measurable.comp hs))
    all_goals
      apply Continuous.measurable
      unfold poissonWeight
      fun_prop
  · refine ae_of_all _ fun L => ?_
    let t := Real.exp (-L)
    have hsum := ((hasSum_poissonWeight |1 - t| r).mul_left (c t)).mul_right M
    rw [mul_one] at hsum
    dsimp only
    rw [poissonExp_def]
    refine tsum_of_norm_bounded hsum fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, ← habs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hp : P (s L) k
    · simp only [ite_eq_left hp]
      exact abs_mean_desigWeight_le_sum G hr (Real.exp_pos _).le n e k
    · simp only [ite_eq_right hp, poissonExp_const, abs_zero]
      exact sum_nonneg fun f _ => hr f

private theorem intervalIntegrable_weighted_tests {a b D : ℝ} {F : ℝ → E → ℝ}
    (hF : ∀ e, IntervalIntegrable (fun L => F L e) volume a b) :
    IntervalIntegrable (fun L => scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e * F L e))
      volume a b := by
  have hw : Continuous (scaleWeight D) := by unfold scaleWeight; fun_prop
  have hi := IntervalIntegrable.sum univ fun e _ => (hF e).const_mul (r e)
  simpa only [sum_fn] using (hi.const_mul (∑ e, r e)⁻¹).continuousOn_mul hw.continuousOn

/-- The rate-weighted candidate mean is interval integrable in the logarithmic scale. -/
theorem intervalIntegrable_candidateExp (hr : ∀ e, 0 ≤ r e) {n h D L₀ L₁ : ℝ}
    (_hL₀ : 0 ≤ L₀) :
    IntervalIntegrable (fun L => scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e *
      candidateExp G r n h L e)) volume L₀ L₁ := by
  classical
  refine intervalIntegrable_weighted_tests (F := fun L e => candidateExp G r n h L e) fun e => ?_
  exact intervalIntegrable_designated_test G hr n e (s := fun L => h ^ 2 / Real.exp (-L) ^ 2)
    (by fun_prop) (fun z => IsCandidate G z e) (fun _ _ _ hst hc => hc.mono hst) L₀ L₁

/-- The rate-weighted mean for one chosen endpoint per edge is interval integrable. -/
theorem intervalIntegrable_endpointExp (hr : ∀ e, 0 ≤ r e) {n h D L₀ L₁ : ℝ}
    (_hL₀ : 0 ≤ L₀) (σ : E → V) :
    IntervalIntegrable (fun L => scaleWeight D L * ((∑ e, r e)⁻¹ * ∑ e, r e *
      endpointExp G r n h L (σ e) e)) volume L₀ L₁ := by
  refine intervalIntegrable_weighted_tests (F := fun L e => endpointExp G r n h L (σ e) e)
    fun e => ?_
  exact intervalIntegrable_designated_test G hr n e (s := fun L => h ^ 2 / Real.exp (-L) ^ 2)
    (by fun_prop) (fun z k => z ≤ (clusterAtoms G k ⟦σ e⟧ : ℝ))
    (fun _ _ _ hst ht => hst.trans ht) L₀ L₁

end Percolation.CrossingRate
