/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.Algebra.MvPolynomial
public import Percolation.Tools.Analysis.LogCorner
public import Percolation.Undecidability.Pair.Bond.Boundary
public import Tarski.RealAlgebraicGeometry.Semialgebraic.FiniteType

/-!
# Non-semialgebraicity of pair connection matrices

Project four-terminal matrices to the excess and the product of the residuals. The vertical
suprema have unbounded slope but grow at most logarithmically relative to the abscissa.
Projection onto four labels gives the result in every larger arity. Symmetric completion
transfers it to the strict upper triangle. See `GUIDE.md` §10, pair probabilities of bond laws.
-/

@[expose] public section

open Filter MvPolynomial Set
open scoped Percolation.Partitions

namespace Percolation
namespace BondPair

private theorem corner_bound {p y : ℝ} (hy : 0 < y) (hy' : y ≤ Real.exp (-1))
    (he : 0 < p → p ≤ y * (12 + 8 * Real.log (1 / p))) :
    p ≤ 20 * (y * Real.log y⁻¹) := by
  have hlog : 1 ≤ Real.log y⁻¹ := by
    rw [Real.log_inv]
    have h := Real.log_le_log hy hy'
    rw [Real.log_exp] at h
    exact le_neg.mpr h
  rcases le_or_gt p y with h | h
  · exact h.trans ((le_mul_of_one_le_right hy.le hlog).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num)))
  · have hp := hy.trans h
    have hmono := Real.log_le_log (one_div_pos.mpr hp) (one_div_le_one_div_of_le hy h.le)
    rw [one_div y] at hmono
    calc p ≤ y * (12 + 8 * Real.log (1 / p)) := he hp
      _ ≤ y * (20 * Real.log y⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog, hmono]) hy.le
      _ = 20 * (y * Real.log y⁻¹) := by ring

private theorem corner_witness (k : ℕ) :
    ∃ μ ∈ bondLaws (Fin 4),
      0 < twoAnchorY μ 0 2 3 ∧ twoAnchorY μ 0 2 3 ≤ Real.exp (-1) ∧
      (k : ℝ) * twoAnchorY μ 0 2 3 < twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 := by
  let ε := min (Real.exp (-1)) (1 / ((k : ℝ) + 1))
  have hε : 0 < ε := lt_min (Real.exp_pos _) (by positivity)
  obtain ⟨μ, hμ, hp, h⟩ := exists_bondLaws_pairMonitor_ratio_lt hε
  have hcl := bondLaws_subset_bondClosure _ hμ
  have h₂ := twoAnchorX_mem_Icc hcl 1 0 2
  have h₃ := twoAnchorX_mem_Icc hcl 1 0 3
  have hp' := (mul_le_of_le_one_right h₂.1 h₃.2).trans h₂.2
  have hy : 0 < twoAnchorY μ 0 2 3 := by
    have he := pairMonitor_entropy hcl hp
    have hl := Real.log_nonneg ((one_le_div hp).mpr hp')
    exact pos_of_mul_pos_left (hp.trans_le he) (by positivity)
  refine ⟨μ, hμ, hy, (h.le.trans (mul_le_of_le_one_right hε.le hp')).trans (min_le_left _ _), ?_⟩
  have h' := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le)
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h'
  linarith only [hy, h']

private noncomputable def monitorPlane (P : Fin 4 × Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![P (2, 3) - P (2, 0) * P (3, 0),
    (P (2, 1) - P (1, 0) * P (2, 0)) * (P (3, 1) - P (1, 0) * P (3, 0))]

private theorem monitorPlane_connMatrix (μ : Setoid (Fin 4) → ℝ) :
    monitorPlane (connMatrix μ) =
      ![twoAnchorY μ 0 2 3, twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3] := rfl

private theorem semialgebraic_monitorPlane {S : Set (Fin 4 × Fin 4 → ℝ)}
    (hS : IsSemialgebraicSet ℝ S) : IsSemialgebraic ℝ (monitorPlane '' S) := by
  let p : Fin 2 → MvPolynomial (Fin 4 × Fin 4) ℝ :=
    ![X (2, 3) - X (2, 0) * X (3, 0),
      (X (2, 1) - X (1, 0) * X (2, 0)) * (X (3, 1) - X (1, 0) * X (3, 0))]
  have h : monitorPlane = fun P i => aeval P (p i) := by
    funext P i
    fin_cases i <;> simp [monitorPlane, p]
  rw [h]
  exact isSemialgebraicSet_fin_iff.mp (hS.image_aeval p)

private theorem section_le {S : Set (Fin 4 × Fin 4 → ℝ)} (hS : S ⊆ closure (bondPairLaws (Fin 4)))
    {y p : ℝ} (hy : 0 < y) (hy' : y ≤ Real.exp (-1)) (hp : ![y, p] ∈ monitorPlane '' S) :
    p ≤ 20 * (y * Real.log y⁻¹) := by
  obtain ⟨P, hP, e⟩ := hp
  have h := hS hP
  rw [closure_bondPairLaws] at h
  obtain ⟨μ, hμ, rfl⟩ := h
  rw [monitorPlane_connMatrix] at e
  have ey : twoAnchorY μ 0 2 3 = y := congrFun e 0
  have ep : twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 = p := congrFun e 1
  refine corner_bound hy hy' ?_
  rw [← ey, ← ep]
  exact pairMonitor_entropy hμ

/-- No intermediate set of four-terminal bond matrices is semialgebraic, even over the reals. -/
theorem not_isSemialgebraicSet_bondPairLaws_fin_four {X : Set (Fin 4 × Fin 4 → ℝ)}
    (h₁ : bondPairLaws (Fin 4) ⊆ X) (h₂ : X ⊆ closure (bondPairLaws (Fin 4))) :
    ¬IsSemialgebraicSet ℝ X := by
  intro hX
  choose μ hμ hy hy' hk using corner_witness
  let y := fun k => twoAnchorY (μ k) 0 2 3
  let p := fun k => twoAnchorX (μ k) 1 0 2 * twoAnchorX (μ k) 1 0 3
  let S := fun k => {t : ℝ | ![y k, t] ∈ monitorPlane '' X}
  have hm (k) : p k ∈ S k := ⟨connMatrix (μ k), h₁ ⟨_, hμ k, rfl⟩, monitorPlane_connMatrix _⟩
  have hub (k) : 20 * (y k * Real.log (y k)⁻¹) ∈ upperBounds (S k) :=
    fun _ ht => section_le h₂ (hy k) (hy' k) ht
  have hb (k) : BddAbove (S k) := ⟨_, hub k⟩
  have hs (k) : IsLUB (S k) (sSup (S k)) := isLUB_csSup ⟨_, hm k⟩ (hb k)
  refine not_isSemialgebraic_of_isLUB_section (by norm_num : (0 : ℝ) < 20) hy hs ?_
    (fun k => (hs k).2 (hub k)) (semialgebraic_monitorPlane hX)
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  exact (le_div_iff₀ (hy k)).mpr ((hk k).le.trans ((hs k).1 (hm k)))

end BondPair

/-! ### Projection and symmetric completion -/

private theorem not_semialgebraic_of_polynomial_image {ι κ : Type*} [Finite κ]
    {A S : Set (ι → ℝ)} {B : Set (κ → ℝ)} (p : κ → MvPolynomial ι ℝ)
    (hp : (fun x : ι → ℝ => fun j => aeval x (p j)) '' A = B)
    (hB : ∀ Y : Set (κ → ℝ), B ⊆ Y → Y ⊆ closure B → ¬IsSemialgebraicSet ℝ Y)
    (h₁ : A ⊆ S) (h₂ : S ⊆ closure A) : ¬IsSemialgebraicSet ℝ S := by
  intro hS
  have hc : Continuous fun x : ι → ℝ => fun j => aeval x (p j) :=
    continuous_pi fun j => (p j).continuous_eval
  subst B
  exact hB _ (image_mono h₁) ((image_mono h₂).trans (image_closure_subset_closure_image hc))
    (hS.image_aeval p)

private theorem submatrix_bondPairLaws {T : Type*} [Finite T] (ι : Fin 4 ↪ T) :
    (fun x : T × T → ℝ => fun e : Fin 4 × Fin 4 => x (ι e.1, ι e.2)) '' bondPairLaws T =
      bondPairLaws (Fin 4) := by
  have trace (μ : Setoid T → ℝ) :
      (fun e : Fin 4 × Fin 4 => connMatrix μ (ι e.1, ι e.2)) = connMatrix (lawComap ι μ) :=
    funext fun e => (connProb_lawComap ι μ e.1 e.2).symm
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    exact ⟨_, lawComap_mem_bondLaws ι hμ, (trace μ).symm⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, ⟨_, lawMap_mem_bondLaws ι hμ, rfl⟩,
      (trace (lawMap ι μ)).trans (congrArg connMatrix (lawComap_lawMap ι.injective μ))⟩

/-- **Non-semialgebraicity of bond pair matrices.** On any finite type with at least four
labels, no set between the finite-network matrices and their closure is semialgebraic. -/
theorem bondPairLawsNotSemialgebraic.{u} : BondPairLawsNotSemialgebraic.{u} := by
  intro T _ hT S h₁ h₂
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  refine not_semialgebraic_of_polynomial_image (fun e : Fin 4 × Fin 4 => X (ι e.1, ι e.2)) ?_
    (fun _ => BondPair.not_isSemialgebraicSet_bondPairLaws_fin_four) h₁ h₂
  simpa only [aeval_X] using submatrix_bondPairLaws ι

private noncomputable def completeTriangle {n : ℕ} (e : Fin n × Fin n) :
    MvPolynomial {a : Fin n × Fin n // a.1 < a.2} ℝ :=
  if h : e.1 < e.2 then X ⟨e, h⟩ else if h : e.2 < e.1 then X ⟨(e.2, e.1), h⟩ else 1

private theorem completeTriangle_image (n : ℕ) :
    (fun x : {e : Fin n × Fin n // e.1 < e.2} → ℝ => fun e => aeval x (completeTriangle e)) ''
      ((fun (μ : Setoid (Fin n) → ℝ) (e : {e : Fin n × Fin n // e.1 < e.2}) =>
        connProb μ e.val.1 e.val.2) '' bondLaws (Fin n)) = bondPairLaws (Fin n) := by
  rw [image_image]
  apply image_congr
  intro μ hμ
  funext ⟨i, j⟩
  simp only [completeTriangle, connMatrix_apply]
  split_ifs with h₁ h₂
  · rw [aeval_X]
  · rw [aeval_X]
    exact connProb_comm μ j i
  · have hij := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
    subst j
    rw [map_one, connProb_def, show {π : Setoid (Fin n) | π i i} = univ from
      eq_univ_of_forall fun π => π.refl' i, lawProb_univ,
      sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ)]

/-- **Strict upper triangle.** Even after discarding the diagonal and redundant symmetric
entries, the bond pair laws and all intermediate sets fail to be semialgebraic for `4 ≤ n`. -/
theorem not_isSemialgebraicSet_offDiag_bondPairLaws {n : ℕ} (hn : 4 ≤ n)
    {Y : Set ({e : Fin n × Fin n // e.1 < e.2} → ℝ)}
    (h1 : (fun (μ : Setoid (Fin n) → ℝ) (e : {e : Fin n × Fin n // e.1 < e.2}) =>
        connProb μ e.val.1 e.val.2) '' bondLaws (Fin n) ⊆ Y)
    (h2 : Y ⊆ closure ((fun (μ : Setoid (Fin n) → ℝ) (e : {e : Fin n × Fin n // e.1 < e.2}) =>
        connProb μ e.val.1 e.val.2) '' bondLaws (Fin n))) :
    ¬IsSemialgebraicSet ℝ Y :=
  not_semialgebraic_of_polynomial_image completeTriangle (completeTriangle_image n)
    (bondPairLawsNotSemialgebraic (Fin n) (by simpa using hn)) h1 h2

end Percolation
