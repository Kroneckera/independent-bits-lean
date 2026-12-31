/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.EightTerminals

/-!
# Weighted variation on stage records

A weak incidence costs a factor of the reciprocal weak scale. The weight factors over
stages. We express the norms of the intact and erased-pair laws as expectations.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

section
variable (C : SerialChain (Fin 6)) (h : ℝ)

/-- Weak-probe incidence count `b(r)` of a chain record `r` before identifying copies. -/
def recordWeakCount (r : Fin C.len → StageOutcome (Fin 6)) : ℕ :=
  ∑ z : Fin C.len, (r z).incidenceCount weakProbeSet

/-- Single-stage `h`-weighted `ℓ¹` norm `‖f‖_h = ∑_o h^(-b(o)) |f(o)|`. -/
noncomputable def stageHNorm (f : StageOutcome (Fin 6) → ℝ) : ℝ :=
  ∑ o : StageOutcome (Fin 6), h ^ (-((o.incidenceCount weakProbeSet : ℕ) : ℤ)) * |f o|

/-- Chain-level `h`-weighted `ℓ¹` norm `‖M‖_h = ∑_r h^(-b(r)) |M(r)|`. -/
noncomputable def chainHNorm (M : (Fin C.len → StageOutcome (Fin 6)) → ℝ) : ℝ :=
  ∑ r : Fin C.len → StageOutcome (Fin 6), h ^ (-((recordWeakCount C r : ℕ) : ℤ)) * |M r|

/-- Weighted variation of a stage law is nonnegative. -/
theorem stageHNorm_nonneg {h : ℝ} (hh : 0 < h) (f : StageOutcome (Fin 6) → ℝ) :
    0 ≤ stageHNorm h f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_nonneg hh.le _) (abs_nonneg _)

/-- Weighted variation of a record law is nonnegative. -/
theorem chainHNorm_nonneg {h : ℝ} (hh : 0 < h) (M : (Fin C.len → StageOutcome (Fin 6)) → ℝ) :
    0 ≤ chainHNorm C h M :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (zpow_nonneg hh.le _) (abs_nonneg _)

/-- Tensor products multiply the weighted variations, even for signed stage laws. -/
theorem chainHNorm_prod (h : ℝ) (f : Fin C.len → StageOutcome (Fin 6) → ℝ) :
    chainHNorm C h (fun r => ∏ z, f z (r z)) = ∏ z, stageHNorm h (f z) := by
  simp only [chainHNorm, stageHNorm, recordWeakCount, Fintype.prod_sum, zpow_neg, zpow_natCast]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.abs_prod, prod_mul_distrib, prod_inv_distrib, prod_pow_eq_pow_sum]

open scoped Classical in
/-- On events requiring at least `d` weak incidences the scale pays for `d` powers of `h`. -/
theorem abs_sum_le_pow_mul_chainHNorm {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (M : (Fin C.len → StageOutcome (Fin 6)) → ℝ) (E : Set (Fin C.len → StageOutcome (Fin 6)))
    (d : ℕ) (hd : ∀ r ∈ E, d ≤ recordWeakCount C r) :
    |∑ r : Fin C.len → StageOutcome (Fin 6), if r ∈ E then M r else 0| ≤
      h ^ d * chainHNorm C h M := by
  rw [chainHNorm, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← mul_assoc, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  split_ifs with hr
  · exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_div (pow_pos hh0 _)).2
      (pow_le_pow_of_le_one hh0.le hh1 (hd r hr)))
  · rw [abs_zero]; positivity

end

/-- Subadditivity for the stage norm. -/
theorem stageHNorm_add_le {h : ℝ} (hh : 0 < h) (f g : StageOutcome (Fin 6) → ℝ) :
    stageHNorm h (f + g) ≤ stageHNorm h f + stageHNorm h g := by
  simp only [stageHNorm, Pi.add_apply, ← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (zpow_nonneg hh.le _)

/-- Bound a stage norm by a reference norm and the cost of replacement. -/
theorem stageHNorm_le_add_sub {h : ℝ} (hh : 0 < h) (f g : StageOutcome (Fin 6) → ℝ) :
    stageHNorm h f ≤ stageHNorm h g + stageHNorm h (f - g) := by
  simpa only [add_sub_cancel] using stageHNorm_add_le hh g (f - g)

/-- Scaling a signed stage law by a nonnegative number scales its norm. -/
theorem stageHNorm_smul (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (f : StageOutcome (Fin 6) → ℝ) :
    stageHNorm h (t • f) = t * stageHNorm h f := by
  simp only [stageHNorm, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Split a sum over outcomes into intact and broken records. -/
theorem sum_stageOutcome {I : Type*} [Fintype I] (f : StageOutcome I → ℝ) :
    ∑ o, f o = (∑ H, f (.intact H)) + ∑ L, ∑ R, ∑ p, f (.broken L R p) := by
  rw [← Equiv.sum_comp (StageOutcome.equivSum I).symm f, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  exact congrArg (_ + ·) (sum_congr rfl fun L _ =>
    Fintype.sum_prod_type fun p : Finset I × Option (Sym2 I) => f (.broken L p.1 p.2))

/-- Membership in the weak probe set is precisely weight one. -/
theorem mem_weakProbeSet_iff (i : Fin 6) : i ∈ weakProbeSet ↔ weakWeight i = 1 := by
  rcases probe_eq_weak_or_screen i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact iff_of_true (mem_image_of_mem _ (mem_univ k)) (weakWeight_weakProbe k)
  · simp [weakProbeSet, weakProbe_ne_screenProbe]

/-- The number of weak incidences in a set is the sum of the individual weights. -/
theorem card_inter_weakProbeSet (H : Finset (Fin 6)) :
    (H ∩ weakProbeSet).card = ∑ i ∈ H, weakWeight i := by
  have he : H ∩ weakProbeSet = H.filter (· ∈ weakProbeSet) := by ext; simp
  rw [he, ← Nat.cast_id (H.filter (· ∈ weakProbeSet)).card, ← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  simp only [mem_weakProbeSet_iff, weakWeight]; split <;> simp

variable (S : SerialStage (Fin 6))

/-- Independent hits give a product of four affine generating factors. -/
theorem stageHNorm_compIntactWeight_eq (h : ℝ) :
    stageHNorm h S.compIntactWeight =
      ∏ i : Fin 4, (1 + (h⁻¹ - 1) * S.hitProb (weakProbe i)) := by
  let a (i : Fin 6) := (h⁻¹) ^ weakWeight i * S.hitProb i
  rw [stageHNorm, sum_stageOutcome]
  simp only [SerialStage.compIntactWeight, abs_zero, mul_zero, sum_const_zero, add_zero]
  calc _ = ∏ i, (a i + S.missProb i) := by
          rw [Finset.prod_add, powerset_univ]
          refine sum_congr rfl fun H _ => ?_
          have hnn : 0 ≤ (∏ i ∈ H, S.hitProb i) * ∏ i ∈ Hᶜ, S.missProb i :=
            mul_nonneg (prod_nonneg fun _ _ => bernProb_nonneg S.isBias _)
              (prod_nonneg fun _ _ => sub_nonneg.mpr (bernProb_le_one S.isBias _))
          rw [abs_of_nonneg hnn, StageOutcome.incidenceCount, card_inter_weakProbeSet,
            zpow_neg, zpow_natCast, ← inv_pow, ← prod_pow_eq_pow_sum, ← mul_assoc,
            ← prod_mul_distrib]
          rfl
        _ = ∏ i ∈ weakProbeSet, (a i + S.missProb i) := by
          symm; refine prod_subset (subset_univ _) fun i _ hi => ?_
          rcases probe_eq_weak_or_screen i with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact (hi (mem_image_of_mem _ (mem_univ k))).elim
          · simp [a, SerialStage.missProb]
        _ = _ := by
          rw [weakProbeSet, prod_image weakProbe_injective.injOn]
          refine prod_congr rfl fun i _ => ?_
          simp only [a, weakWeight_weakProbe, pow_one, SerialStage.missProb]; ring

open scoped Classical in
/-- The hit record when we disregard the state of the ends. -/
noncomputable def hitRecord (ω : Fin S.numEdges → Bool) : StageOutcome (Fin 6) :=
  .intact (univ.filter fun i => S.hitsEnd i ω)

open scoped Classical in
/-- The oriented record after erasing the free pair. Only used on a break. -/
noncomputable def erasedRecord (ω : Fin S.numEdges → Bool) : StageOutcome (Fin 6) :=
  .broken (univ.filter fun i => ω ∈ S.hitEvent false i)
    (univ.filter fun i => ω ∈ S.hitEvent true i) none

/-- Law of the hit record before imposing intactness. -/
noncomputable def uncondIntactWeight (o : StageOutcome (Fin 6)) : ℝ :=
  bernProb S.bias {ω | hitRecord S ω = o}

/-- The incidence weight of all hits, without a charge for free pairs. -/
noncomputable def stageHitWeight (h : ℝ) (ω : Fin S.numEdges → Bool) : ℝ :=
  h ^ (-((hitRecord S ω).incidenceCount weakProbeSet : ℤ))

/-- The hit weight increases as bonds open. -/
theorem monotone_stageHitWeight {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Monotone (stageHitWeight S h) := by
  classical
  intro ω ω' hle
  simp only [stageHitWeight, hitRecord, StageOutcome.incidenceCount, zpow_neg, zpow_natCast,
    ← inv_pow]
  refine pow_le_pow_right₀ ((one_le_inv₀ hh0).2 hh1) (card_le_card (inter_subset_inter_right ?_))
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, S.isUpperSet_hitsEnd i hle (mem_filter.mp hi).2⟩

/-- Weighted variation of a positive pushforward is the expected weight. -/
theorem stageHNorm_record (h : ℝ) (A : Set (Fin S.numEdges → Bool))
    (X : (Fin S.numEdges → Bool) → StageOutcome (Fin 6)) :
    stageHNorm h (fun o => bernProb S.bias {ω | ω ∈ A ∧ X ω = o}) =
      bernExp S.bias fun ω => h ^ (-((X ω).incidenceCount weakProbeSet : ℤ)) *
        A.indicator 1 ω := by
  classical
  simp only [stageHNorm, abs_of_nonneg (bernProb_nonneg S.isBias _)]
  simp only [bernProb_def,
    ← bernExp_const_mul, ← bernExp_finset_sum]
  refine bernExp_congr _ fun ω => ?_
  rw [sum_eq_single_of_mem (X ω) (mem_univ _)]
  · simp [Set.indicator_apply]
  · intro o _ ho; simp [ho.symm]

/-- The unconditional norm is the expected hit weight. -/
theorem stageHNorm_uncondIntactWeight_eq (h : ℝ) :
    stageHNorm h (uncondIntactWeight S) = bernExp S.bias (stageHitWeight S h) := by
  unfold uncondIntactWeight stageHitWeight
  simpa only [Set.mem_univ, true_and, Set.indicator_univ, Pi.one_apply, mul_one] using
    stageHNorm_record S h Set.univ (hitRecord S)

/-- The comparison break law is the pushforward on the break event with pairs erased. -/
theorem compBreakWeight_eq_record (o : StageOutcome (Fin 6)) :
    S.compBreakWeight o = bernProb S.bias {ω | ω ∈ S.breakEvent ∧ erasedRecord S ω = o} := by
  classical
  rcases o with H | ⟨L, R, _ | p⟩ <;>
    simp [SerialStage.compBreakWeight, erasedRecord]

/-- Erasing a free pair leaves just the hit weight on a break. -/
theorem stageHNorm_compBreakWeight_eq (h : ℝ) :
    stageHNorm h S.compBreakWeight =
      bernExp S.bias (fun ω => stageHitWeight S h ω * S.breakEvent.indicator 1 ω) := by
  classical
  rw [funext (compBreakWeight_eq_record S), stageHNorm_record]
  refine bernExp_congr _ fun ω => ?_
  have hu : (univ.filter fun i => ω ∈ S.hitEvent false i) ∪
      (univ.filter fun i => ω ∈ S.hitEvent true i) = univ.filter fun i => S.hitsEnd i ω := by
    ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; rfl
  simp only [stageHitWeight, hitRecord, erasedRecord, StageOutcome.incidenceCount, hu]

/-- Removing the breaks from the unconditional hit law costs exactly the erased break norm. -/
theorem stageHNorm_trueIntact_sub_uncond_eq (h : ℝ) :
    stageHNorm h (S.trueIntactWeight - uncondIntactWeight S) = stageHNorm h S.compBreakWeight := by
  classical
  have he (o : StageOutcome (Fin 6)) : S.trueIntactWeight o =
      bernProb S.bias ({ω | hitRecord S ω = o} \ S.breakEvent) := by
    cases o with
    | broken L R p => simp [SerialStage.trueIntactWeight, StageOutcome.isBroken, hitRecord]
    | intact H =>
      simp only [SerialStage.trueIntactWeight, StageOutcome.isBroken, Bool.false_eq_true,
        ↓reduceIte]
      congr 1; ext ω
      by_cases hb : ω ∈ S.breakEvent <;>
        simp only [SerialStage.outcome, hb, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_sdiff,
          hitRecord] <;> simp
  rw [stageHNorm_compBreakWeight_eq]
  unfold stageHitWeight
  rw [← stageHNorm_record S h S.breakEvent (hitRecord S)]
  unfold stageHNorm
  refine sum_congr rfl fun o _ => ?_
  rw [Pi.sub_apply, he, uncondIntactWeight]
  have hs := bernProb_inter_add_bernProb_diff S.bias {ω | hitRecord S ω = o} S.breakEvent
  rw [Set.inter_comm] at hs
  rw [← hs, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, abs_neg]
  rfl

end Percolation.BondChain
