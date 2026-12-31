/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Star
public import Percolation.Law.Transform
public import Percolation.Tools.Order.LowerSum
public import Percolation.Tools.Analysis.LogConvex

/-!
# The star law and its join operator

With the centre retained the arms are independent. In lower-sum coordinates joining
with the marginal star is diagonal. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The stochastic linear operator `J_t^V`: joining with an independent star of arm rates `t`. -/
noncomputable def starOp (t : V → ℝ) (η : Setoid V → ℝ) : Setoid V → ℝ :=
  lawJoin η (starLaw t)

/-- The matrix representing `starOp t` in the standard basis of `Setoid V`. -/
noncomputable def starMat (t : V → ℝ) : Matrix (Setoid V) (Setoid V) ℝ :=
  fun π σ => ∑ τ : Setoid V, if σ ⊔ τ = π then starLaw t τ else 0

/-- `starMat t *ᵥ η = starOp t η`. -/
theorem starMat_mulVec (t : V → ℝ) (η : Setoid V → ℝ) :
    starMat t *ᵥ η = starOp t η := by
  funext π
  simp only [mulVec, dotProduct, starMat, starOp, lawJoin_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> ring

/-- `starLaw t` is nonnegative for `t : V → [0, 1]`. -/
theorem starLaw_nonneg {t : V → ℝ} (ht : IsBias t) (π : Setoid V) : 0 ≤ starLaw t π := by
  rw [starLaw_apply]
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => (ht i).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.2 (ht i).2)
  · exact le_rfl

/-- For `t : V → [0, 1]`, `∏ i, (1 - t i) ≤ starLaw t ⊥`. -/
theorem prod_one_sub_le_starLaw_bot {t : V → ℝ} (ht : IsBias t) :
    ∏ i : V, (1 - t i) ≤ starLaw t ⊥ := by
  have h1 : (∏ i ∈ (∅ : Finset V), t i) * ∏ i ∈ (∅ : Finset V)ᶜ, (1 - t i) ≤ starLaw t ⊥ := by
    rw [starLaw_apply]
    have hterm := Finset.single_le_sum (f := fun S : Finset V =>
      if Setoid.block (S : Set V) = ⊥ then (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i) else 0)
      (fun S _ => by
        split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => (ht i).1)
            (Finset.prod_nonneg fun i _ => sub_nonneg.2 (ht i).2)
        · exact le_rfl) (Finset.mem_univ ∅)
    simpa [Setoid.block_empty] using hterm
  simp only [Finset.prod_empty, one_mul, Finset.compl_empty] at h1
  exact h1


/-- The lower sum of a star dominates the probability of no open arms. -/
theorem prod_one_sub_le_lowerSum_starLaw {t : V → ℝ} (ht : IsBias t) (π : Setoid V) :
    ∏ i, (1 - t i) ≤ lowerSum π (starLaw t) := by
  refine (prod_one_sub_le_starLaw_bot ht).trans ?_
  rw [lowerSum_apply, ← lawProb_singleton (starLaw t) ⊥]
  exact lawProb_mono (starLaw_nonneg ht) (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr bot_le))

/-- **The star operator is diagonal in the lower sums.** -/
theorem zetaMat_mul_starMat (t : V → ℝ) :
    zetaMat (Setoid V) * starMat t =
      Matrix.diagonal (fun π => lowerSum π (starLaw t)) * zetaMat (Setoid V) := by
  classical
  refine Matrix.ext_of_mulVec_single fun σ => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, starMat_mulVec, zetaMat_mulVec,
    zetaMat_mulVec]
  funext π
  rw [Matrix.mulVec_diagonal, lowerSum_apply, starOp, lawProb_Iic_lawJoin, mul_comm]; rfl

/-- The determinant of the star operator, for every rate vector. -/
theorem det_starMat (t : V → ℝ) : (starMat t).det = ∏ π, lowerSum π (starLaw t) := by
  classical
  have h := congrArg Matrix.det (zetaMat_mul_starMat t)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h
  exact mul_right_cancel₀ det_zetaMat_ne_zero h

/-- Positive determinant for all rates in `[0, 1)`, without a bound on their sum. -/
theorem starMat_det_pos {t : V → ℝ} (h0 : ∀ i, 0 ≤ t i) (h1 : ∀ i, t i < 1) :
    0 < (starMat t).det := by
  have ht : IsBias t := fun i => ⟨h0 i, (h1 i).le⟩
  rw [det_starMat]
  exact Finset.prod_pos fun π _ => (Finset.prod_pos fun i _ => sub_pos.2 (h1 i)).trans_le
    (prod_one_sub_le_lowerSum_starLaw ht π)

open scoped Classical in
/-- The law on `Option V` (`none` = fresh center `w`, `some i` = terminal `i`) of independent arms
from `none` to each `some i` with probability `t i`. -/
noncomputable def starCenterLaw (t : V → ℝ) (π : Setoid (Option V)) : ℝ :=
  ∑ S : Finset V,
    if Setoid.block (insert (none : Option V) (S.image some : Set (Option V))) = π then
      (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i) else 0

/-- `starCenterLaw t` is the law of the independent star edges `{none, some i}` of probabilities
`t i` (expressed as a push-forward of `bernWeight t`). -/
theorem starCenterLaw_eq_pushMass (t : V → ℝ) :
    starCenterLaw t = pushMass
      (fun ω : V → Bool => Setoid.block (insert (none : Option V)
        ((Finset.univ.filter fun i => ω i = true).image some : Set (Option V))))
      (bernWeight t) := by
  funext π
  rw [starCenterLaw, pushMass_eq_sum_ite]
  refine Finset.sum_bij (fun S _ => fun i => decide (i ∈ S))
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => by ext i; have := congrFun h i; simpa using this)
    (fun ω _ => ⟨Finset.univ.filter fun i => ω i = true, Finset.mem_univ _, by funext i; simp⟩)
    (fun S _ => ?_)
  have hf : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by ext i; simp
  rw [hf]
  split_ifs
  · rw [bernWeight, ← Finset.prod_mul_prod_compl S]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
  · rfl

/-- Total mass of `starCenterLaw t` is `1`. -/
theorem sum_starCenterLaw (t : V → ℝ) : ∑ π, starCenterLaw t π = 1 := by
  rw [starCenterLaw_eq_pushMass, sum_pushMass, sum_bernWeight]

/-- `starCenterLaw t` is nonnegative for `IsBias t`. -/
theorem starCenterLaw_nonneg {t : V → ℝ} (ht : IsBias t) (π : Setoid (Option V)) :
    0 ≤ starCenterLaw t π := by
  rw [starCenterLaw_eq_pushMass, pushMass_eq_sum_ite]
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact bernWeight_nonneg ht ω; exact le_rfl]

/-- The trace of `starCenterLaw t` onto `V` (`some`) is `starLaw t`. -/
theorem lawComap_some_starCenterLaw (t : V → ℝ) :
    lawComap (Option.some : V → Option V) (starCenterLaw t) = starLaw t := by
  funext π
  have h1 : ∀ S : Finset V,
      (Setoid.block (insert (none : Option V) (S.image some : Set (Option V)))).comap
        Option.some = Setoid.block (S : Set V) := fun S => by
    ext x y
    simp only [Setoid.comap_rel, Setoid.block_rel, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_image, Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right]
  rw [lawComap_eq_pushMass, starCenterLaw_eq_pushMass, pushMass_pushMass]
  have hstar : starLaw t = pushMass
      (fun ω : V → Bool =>
        Setoid.block ((Finset.univ.filter fun i => ω i = true : Finset V) : Set V))
      (bernWeight t) := by
    funext σ
    rw [starLaw_apply, pushMass_eq_sum_ite]
    refine Finset.sum_bij (fun S _ => fun i => decide (i ∈ S))
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ _ S₂ _ h => by ext i; have := congrFun h i; simpa using this)
      (fun ω _ => ⟨Finset.univ.filter fun i => ω i = true, Finset.mem_univ _, by funext i; simp⟩)
      (fun S _ => ?_)
    have hf : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by ext i; simp
    rw [hf]
    split_ifs
    · rw [bernWeight, ← Finset.prod_mul_prod_compl S]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
      · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
    · rfl
  rw [hstar]
  congr 1
  funext ω
  exact h1 _
/-- The independent arms realize the star law with the centre retained. -/
theorem termLaw_starNetwork_eq_starCenterLaw {V : Type*} [Fintype V] [DecidableEq V]
    (t : V → ℝ) :
    (Network.ofBonds fun i : V => s((none : Option V), some i)).termLaw id t =
      starCenterLaw t := by
  classical
  let Gstar : Network (Option V) V := Network.ofBonds fun i : V => s((none : Option V), some i)
  have hpart (ω : V → Bool) :
      Gstar.termPartition id ω =
        Setoid.block (insert (none : Option V)
          (((Finset.univ.filter fun i : V => ω i = true).image some : Finset (Option V)) :
            Set (Option V))) := by
    set S : Set (Option V) := insert (none : Option V)
      ((Finset.univ.filter fun i : V => ω i = true).image some : Set (Option V))
    refine le_antisymm ?_ ?_
    · refine Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_
      simp only [Gstar, Network.mem_ofBonds, Sym2.mem_iff] at hx hy
      refine Setoid.block_rel.2 (.inr ⟨?_, ?_⟩)
      · rcases hx with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)))
      · rcases hy with rfl | rfl
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)))
    · refine Setoid.block_le_iff.2 fun x hx y hy => ?_
      have hnone (u : Option V) (hu : u ∈ S) : Gstar.termPartition id ω u none := by
        rcases Set.mem_insert_iff.1 hu with rfl | hu'
        · exact (Gstar.termPartition id ω).refl' none
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu')
          exact Network.conn_of_mem_members (e := i) (Finset.mem_filter.1 hi).2
            (by simp [Gstar, Network.mem_ofBonds]) (by simp [Gstar, Network.mem_ofBonds])
      exact (Gstar.termPartition id ω).trans' (hnone x hx)
        ((Gstar.termPartition id ω).symm' (hnone y hy))
  rw [starCenterLaw_eq_pushMass]
  funext π
  rw [Network.termLaw_apply, bernProb_def, bernExp, pushMass_eq_sum_ite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  dsimp only [Gstar] at hpart
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hpart ω]
  split_ifs <;> simp
/-- `1 - ∑ t_i ≤ starCenterLaw t ⊥` for `IsBias t`. -/
theorem one_sub_sum_le_starCenterLaw_bot {t : V → ℝ} (ht : IsBias t) :
    1 - ∑ i : V, t i ≤ starCenterLaw t ⊥ := by
  have hbot_blk : Setoid.block (insert (none : Option V)
      ((∅ : Finset V).image some : Set (Option V))) = ⊥ := by
    ext x y
    change (x = y ∨ x ∈ insert (none : Option V) ((∅ : Finset V).image some : Set (Option V)) ∧
      y ∈ insert (none : Option V) ((∅ : Finset V).image some : Set (Option V))) ↔ x = y
    simp only [Finset.image_empty, Finset.coe_empty, Set.mem_insert_iff,
      Set.mem_empty_iff_false, or_false]
    exact ⟨fun h => h.elim id fun ⟨hx, hy⟩ => hx.trans hy.symm, Or.inl⟩
  have hge : ∏ i : V, (1 - t i) ≤ starCenterLaw t ⊥ := by
    rw [starCenterLaw]
    have h1 := Finset.single_le_sum (f := fun S : Finset V =>
      if Setoid.block (insert (none : Option V) (S.image some : Set (Option V))) = ⊥ then
        (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i) else 0)
      (fun S _ => by
        split_ifs
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => (ht i).1)
            (Finset.prod_nonneg fun i _ => sub_nonneg.2 (ht i).2)
        · exact le_rfl) (Finset.mem_univ ∅)
    simpa [hbot_blk] using h1
  exact (prod_one_sub_ge_one_sub_sum univ t (fun i _ => (ht i).1)
    (fun i _ => (ht i).2)).trans hge

end Percolation
