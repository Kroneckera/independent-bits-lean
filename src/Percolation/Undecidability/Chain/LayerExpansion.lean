/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.HNorm
public import Percolation.Undecidability.Chain.BreakCost
public import Percolation.Network.Serial.Breaks

/-!
# Break generating weights and reference records

Weight each break by a variable. The resulting product groups by break count. The
anchor and discrete reference masses on the first two comparison layers are evaluated
by identifying the records with no hits.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

variable (C : SerialChain (Fin 6))

/-- Tensor product of stage factors on a full record. -/
noncomputable def recordProduct (f : Fin C.len → StageOutcome (Fin 6) → ℝ)
    (r : Fin C.len → StageOutcome (Fin 6)) : ℝ := ∏ z, f z (r z)

/-- The true stage law with a variable marking breaks. -/
noncomputable def trueFactor (t : ℝ) (z : Fin C.len) :=
  (C.stages z).trueIntactWeight + t • (C.stages z).trueBreakWeight

/-- The analogous stage factor for the comparison law. -/
noncomputable def compFactor (t : ℝ) (z : Fin C.len) :=
  (C.stages z).compIntactWeight + t • (C.stages z).compBreakWeight

/-- Record-wise factorization: each break supplies exactly one power of `t`. -/
theorem recordProduct_marked (t : ℝ) (r : Fin C.len → StageOutcome (Fin 6)) :
    let k := (univ.filter fun z => (r z).isBroken = true).card
    recordProduct C (trueFactor C t) r = t ^ k * C.trueLayer k r ∧
    recordProduct C (compFactor C t) r = t ^ k * C.compLayer k r := by
  intro k
  have ht : t ^ k = ∏ z, if (r z).isBroken then t else 1 := by
    rw [← prod_filter, prod_const]
  rw [ht, SerialChain.trueLayer, SerialChain.compLayer, ite_eq_left (show _ = k from rfl),
    ite_eq_left (show _ = k from rfl), ← prod_mul_distrib, ← prod_mul_distrib]
  constructor <;> refine prod_congr rfl fun z _ => ?_ <;>
    cases ho : r z <;> simp [trueFactor, compFactor, StageOutcome.isBroken,
      SerialStage.trueIntactWeight, SerialStage.trueBreakWeight, SerialStage.compIntactWeight,
      SerialStage.compBreakWeight]

/-- A generating product controls each individual difference on its support. -/
theorem marked_layer_error {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (l : ℕ) :
    t ^ l * chainHNorm C h (C.trueLayer l - C.compLayer l) ≤
      chainHNorm C h (recordProduct C (trueFactor C t) - recordProduct C (compFactor C t)) := by
  rw [chainHNorm, chainHNorm, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hh.le _)
  by_cases hc : (univ.filter fun z => (r z).isBroken = true).card = l
  · subst l
    obtain ⟨ht', hc'⟩ := recordProduct_marked C t r
    rw [Pi.sub_apply, Pi.sub_apply, ht', hc', ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht _)]
  · simp only [Pi.sub_apply, SerialChain.trueLayer, SerialChain.compLayer, hc, ↓reduceIte,
      sub_self, abs_zero, mul_zero, abs_nonneg]

/-- The reciprocal-scale generating product controls every tail, including the empty tail. -/
theorem marked_layer_tail {h ρ : ℝ} (hh : 0 < h) (hr : 0 < ρ) (hr1 : ρ ≤ 1) (k : ℕ) :
    ∑ l ∈ Ico k (C.len + 1), (chainHNorm C h (C.trueLayer l) + chainHNorm C h (C.compLayer l)) ≤
      ρ ^ k * (chainHNorm C h (recordProduct C (trueFactor C ρ⁻¹)) +
        chainHNorm C h (recordProduct C (compFactor C ρ⁻¹))) := by
  simp only [chainHNorm, ← sum_add_distrib]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun r _ => ?_
  let n := (univ.filter fun z => (r z).isBroken = true).card
  have hz (l) (hne : l ≠ n) : C.trueLayer l r = 0 ∧ C.compLayer l r = 0 := by
    unfold SerialChain.trueLayer SerialChain.compLayer
    exact ⟨ite_eq_right hne.symm, ite_eq_right hne.symm⟩
  have hn := zpow_nonneg hh.le (-(recordWeakCount C r : ℤ))
  by_cases hk : n ∈ Ico k (C.len + 1)
  · rw [sum_eq_single_of_mem n hk (fun l _ hl => by rw [(hz l hl).1, (hz l hl).2]; simp)]
    obtain ⟨ht, hc⟩ := recordProduct_marked C ρ⁻¹ r
    rw [ht, hc, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),
      ← mul_add, ← mul_add, ← mul_add, mul_left_comm (ρ ^ k), ← mul_assoc (ρ ^ k)]
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) ?_) hn
    rw [inv_pow, ← div_eq_mul_inv]
    exact (one_le_div (pow_pos hr _)).mpr (pow_le_pow_of_le_one hr.le hr1 (mem_Ico.mp hk).1)
  · rw [sum_eq_zero (fun l hl => by
      obtain ⟨ht, hc⟩ := hz l (fun h => hk (h ▸ hl)); rw [ht, hc]; simp)]
    positivity

/-! ### The reference atoms -/

private theorem intact_projection {r : Fin C.len → StageOutcome (Fin 6)}
    (h0 : (univ.filter fun z => (r z).isBroken = true).card = 0) :
    StageOutcome.projectChain r (.inl false) (.inl true) ∧
      (StageOutcome.projectChain r = serialAnchorBlock (Fin 6) ↔ r = fun _ => .intact ∅) := by
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  have hn (z : Fin C.len) := Bool.eq_false_iff.mpr (h0 (mem_univ z))
  let P := ⨆ z, StageOutcome.stagePart z (r z)
  have hj (k : Fin (C.len + 1)) : P (.inl 0) (.inl k) :=
    iSup_stagePart_intact_range (a := 0) (b := C.len) le_rfl (fun z _ _ => hn z)
      ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, Nat.le_of_lt_succ k.isLt⟩
  have ha : StageOutcome.projectChain r (.inl false) (.inl true) := hj (Fin.last _)
  refine ⟨ha, ?_, ?_⟩
  · intro he; funext z
    cases hz : r z with
    | broken L R p => have := hn z; simp [hz, StageOutcome.isBroken] at this
    | intact H =>
      congr 1
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have hz' : StageOutcome.stagePart z (r z) (.inl z.castSucc) (.inr i) := by
        rw [hz, StageOutcome.stagePart]
        exact .inr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (mem_image_of_mem _ hi))⟩
      have hp : StageOutcome.projectChain r (.inl false) (.inr i) :=
        P.trans' (hj z.castSucc) ((le_iSup (fun w => StageOutcome.stagePart w (r w)) z) hz')
      rw [he] at hp
      rcases hp with h | ⟨_, h⟩
      · exact Sum.inl_ne_inr h
      · simp at h
  · intro he
    have hle : P ≤ Setoid.block
        (Set.range (Sum.inl : Fin (C.len + 1) → Fin (C.len + 1) ⊕ Fin 6)) := by
      refine iSup_le fun z => ?_
      rw [he, StageOutcome.stagePart, image_empty, coe_empty]
      exact Setoid.block_mono (by simp [Set.insert_subset_iff])
    have hi (i) : IsSingleton (StageOutcome.projectChain r) (.inr i) := by
      rintro (b | j) hxy
      · have he' := hle hxy
        cases b <;> simp [Setoid.block_rel] at he'
      · have he' := hle hxy
        simpa [Setoid.block_rel, eq_comm] using he'
    rcases eq_bot_or_anchor_of_isolated hi with h | h
    · rw [h] at ha; exact (Bool.false_ne_true (Sum.inl.inj ha)).elim
    · exact h

/-- The unbroken comparison layer gives exactly the product of all miss probabilities. -/
theorem sum_compLayer_zero_anchorBlock :
    ∑ r, (if StageOutcome.projectChain r = serialAnchorBlock (Fin 6) then C.compLayer 0 r else 0) =
    C.aStar := by
  let u : Fin C.len → StageOutcome (Fin 6) := fun _ => .intact ∅
  have h0 : (univ.filter fun z => (u z).isBroken = true).card = 0 := by
    simp [u, StageOutcome.isBroken]
  rw [sum_eq_single_of_mem u (mem_univ _)]
  · rw [ite_eq_left ((intact_projection C h0).2.mpr rfl), SerialChain.compLayer, ite_eq_left h0]
    simp [u, StageOutcome.isBroken, SerialStage.compIntactWeight, SerialStage.allMissProd,
      SerialChain.aStar]
  · intro r _ hr
    split_ifs with hp
    · exact ite_eq_right (fun h => hr ((intact_projection C h).2.mp hp))
    · rfl

/-- A chain without a break cannot have the discrete terminal partition. -/
theorem sum_trueLayer_zero_bot :
    ∑ r, (if StageOutcome.projectChain r = ⊥ then C.trueLayer 0 r else 0) = 0 := by
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hp
  · unfold SerialChain.trueLayer
    refine ite_eq_right fun h => ?_
    have hc := (intact_projection C h).1
    rw [hp] at hc; exact Bool.false_ne_true (Sum.inl.inj hc)
  · rfl

private def emptyBreak (s z : Fin C.len) : StageOutcome (Fin 6) :=
  if z = s then .broken ∅ ∅ none else .intact ∅

private theorem emptyBreak_filter (s : Fin C.len) :
    (univ.filter fun z => (emptyBreak C s z).isBroken = true) = {s} := by
  ext z; rw [mem_filter, mem_singleton]
  by_cases hz : z = s <;> simp [emptyBreak, hz, StageOutcome.isBroken]

private theorem one_break_discrete {r : Fin C.len → StageOutcome (Fin 6)} {s : Fin C.len}
    (hf : NoFreePairs r) (hb : (univ.filter fun z => (r z).isBroken = true) = {s}) :
    StageOutcome.projectChain r = ⊥ ↔ r = emptyBreak C s := by
  classical
  have hbr (z : Fin C.len) : (r z).isBroken = decide (z = s) := by
    have hh := Finset.ext_iff.mp hb z
    simp only [mem_filter, mem_univ, true_and, mem_singleton] at hh
    by_cases he : z = s
    · rw [decide_eq_true he]; exact hh.mpr he
    · rw [decide_eq_false he]; exact Bool.eq_false_iff.mpr (mt hh.mp he)
  have hp := projectChain_one_break_iff hf hbr (disjoint_empty_left ∅)
  constructor
  · intro hd
    obtain ⟨hl, hr⟩ := hp.mp (by
      rw [hd]
      refine ⟨fun h => Bool.false_ne_true (Sum.inl.inj h), fun i => ?_, fun i => ?_,
        fun _ _ _ _ h => Sum.inr.inj h⟩ <;>
        exact iff_of_false (fun h => Sum.inl_ne_inr h) (notMem_empty _))
    have hL := eq_empty_iff_forall_notMem.mp hl
    have hR := eq_empty_iff_forall_notMem.mp hr
    funext z
    have hz := hbr z
    by_cases he : z = s
    · subst z
      have hfs := hf s
      cases hs : r s with
      | intact H => simp [hs, StageOutcome.isBroken] at hz
      | broken L R p =>
        have h₁ : L = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
          hL i (mem_filter.mpr ⟨mem_univ _, .inr (by simp [hs, hi])⟩)
        have h₂ : R = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
          hR i (mem_filter.mpr ⟨mem_univ _, .inr (by simp [hs, hi])⟩)
        cases p
        · simp [emptyBreak, h₁, h₂]
        · simp [hs] at hfs
    · cases hy : r z with
      | broken L R p => simp [he, hy, StageOutcome.isBroken] at hz
      | intact H =>
        have hH : H = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
          rcases lt_or_gt_of_ne he with h | h
          · exact hL i (mem_filter.mpr ⟨mem_univ _, .inl ⟨z, h, by simp [hy, hi]⟩⟩)
          · exact hR i (mem_filter.mpr ⟨mem_univ _, .inl ⟨z, h, by simp [hy, hi]⟩⟩)
        simp [emptyBreak, he, hH]
  · intro he
    obtain ⟨ha, hl, hr, hj⟩ := hp.mpr (by
      rw [he]; constructor
      · refine filter_eq_empty_iff.mpr fun i _ => ?_
        rintro (⟨z, hz, hi⟩ | hi)
        · simp [emptyBreak, hz.ne] at hi
        · simp [emptyBreak] at hi
      · refine filter_eq_empty_iff.mpr fun i _ => ?_
        rintro (⟨z, hz, hi⟩ | hi)
        · simp [emptyBreak, hz.ne'] at hi
        · simp [emptyBreak] at hi)
    have hi (i) : IsSingleton (StageOutcome.projectChain r) (.inr i) := by
      rintro (b | j) h
      · cases b
        · exact (notMem_empty _ ((hl i).mp ((StageOutcome.projectChain r).symm' h))).elim
        · exact (notMem_empty _ ((hr i).mp ((StageOutcome.projectChain r).symm' h))).elim
      · exact congrArg Sum.inr (hj i j (notMem_empty _) (notMem_empty _) h).symm
    exact (eq_bot_or_anchor_of_isolated hi).resolve_right fun h => ha (by
      rw [h]; exact .inr ⟨Or.inl rfl, Or.inr rfl⟩)

private theorem emptyBreak_value (s : Fin C.len) :
    C.compLayer 1 (emptyBreak C s) = C.aStar * (C.stages s).alpha := by
  have hb (S : SerialStage (Fin 6)) : S.compBreakWeight (.broken ∅ ∅ none) = S.breakNoHitsProb := by
    rw [SerialStage.compBreakWeight, SerialStage.breakNoHitsProb]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, filter_eq_empty_iff, mem_univ, true_implies, SerialStage.hitsEnd,
      not_or, forall_and]
  rw [SerialChain.compLayer, emptyBreak_filter, card_singleton, ite_eq_left rfl,
    ← mul_prod_erase univ _ (mem_univ s), SerialChain.aStar,
    ← mul_prod_erase univ (fun z => (C.stages z).allMissProd) (mem_univ s)]
  simp only [emptyBreak, ↓reduceIte, StageOutcome.isBroken, hb, SerialStage.alpha]
  rw [mul_right_comm _ _ (_ / _), mul_div_cancel₀ _ (C.allMissProd_pos s).ne']
  refine congrArg (_ * ·) (prod_congr rfl fun z hz => ?_)
  simp [(mem_erase.mp hz).1, SerialStage.compIntactWeight,
    SerialStage.allMissProd]

/-- Exactly one break and a discrete projection supply the normalization `A* σ`. -/
theorem sum_compLayer_one_bot :
    ∑ r, (if StageOutcome.projectChain r = ⊥ then C.compLayer 1 r else 0) = C.aStar * C.sigma := by
  classical
  have hinj : Function.Injective (emptyBreak C) := by
    intro s t h
    have he := congrFun h s
    by_contra hn; simp [emptyBreak, hn] at he
  rw [← sum_subset (subset_univ (univ.image (emptyBreak C))), sum_image hinj.injOn,
    SerialChain.sigma, mul_sum]
  · refine sum_congr rfl fun s _ => ?_
    have hf : NoFreePairs (emptyBreak C s) := by
      intro z; by_cases hz : z = s <;> simp [emptyBreak, hz]
    rw [ite_eq_left ((one_break_discrete C hf (emptyBreak_filter C s)).mpr rfl), emptyBreak_value]
  · intro r _ hn
    split_ifs with hp
    · by_contra hne
      have hcard : (univ.filter fun z => (r z).isBroken = true).card = 1 := by
        by_contra h; exact hne (ite_eq_right h)
      obtain ⟨s, hs⟩ := card_eq_one.mp hcard
      have hf : NoFreePairs r := by
        intro z
        cases hz : r z with
        | intact H => trivial
        | broken L R p =>
          cases p
          · trivial
          · apply hne
            rw [SerialChain.compLayer, ite_eq_left hcard]
            exact prod_eq_zero (mem_univ z) (by simp [hz, StageOutcome.isBroken,
              SerialStage.compBreakWeight])
      exact hn (mem_image.mpr ⟨s, mem_univ _, ((one_break_discrete C hf hs).mp hp).symm⟩)
    · rfl

end Percolation.BondChain
