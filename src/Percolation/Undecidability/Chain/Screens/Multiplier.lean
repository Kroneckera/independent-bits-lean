/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Main
public import Percolation.Network.Serial.Allowance

/-!
# Screen permissions at a break

See `GUIDE.md` §10. Each new permission costs at most one inverse miss probability per stage.
On the reverse triangle the affected intervals are disjoint, so the combined multiplier can
only decrease.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

variable (C : SerialChain (Fin 6))

private theorem missProb_le_one {I : Type*} (S : SerialStage I) (i : I) : S.missProb i ≤ 1 :=
  sub_le_self _ (bernProb_nonneg S.isBias _)

private theorem one_le_inv_missProb {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) (z : Fin C.len) (i : I) :
    1 ≤ ((C.stages z).missProb i)⁻¹ :=
  (one_le_inv₀ (C.missProb_pos z i)).2 (missProb_le_one (C.stages z) i)

/-- Right screen-permission multiplier `C_s^R(T) = U_s(∅, T)`. -/
noncomputable def screenMultR (s : Fin C.len) (T : Finset (Fin 2)) : ℝ :=
  C.singleBreakAllowance s ∅ (T.image screenProbe)

/-- Left screen-permission multiplier `C_t^L(T) = U_t(T, ∅)`. -/
noncomputable def screenMultL (t : Fin C.len) (T : Finset (Fin 2)) : ℝ :=
  C.singleBreakAllowance t (T.image screenProbe) ∅

/-- Combined reverse-triangle multiplier `V_T(s, t) = Q̂_T C_s^R(T) C_t^L(T)`. -/
noncomputable def screenMultV (T : Finset (Fin 2)) (s t : Fin C.len) : ℝ :=
  C.qHatSet (T.image screenProbe) * screenMultR C s T * screenMultL C t T

private theorem localBreakRatio_reverse {I : Type*} [Fintype I] [DecidableEq I]
    (D : SerialChain I) (s : Fin D.len) (L R : Finset I) :
    D.reverse.localBreakRatio s.rev L R = D.localBreakRatio s R L := by
  unfold SerialChain.localBreakRatio
  rw [D.reverse_stages, Fin.rev_rev, SerialStage.reverse_breakNoHitsProb, Finset.sum_comm]
  refine congrArg (· / _) (sum_congr rfl fun r _ => sum_congr rfl fun l _ => ?_)
  exact (D.stages s).compBreakWeight_reverse (.broken r l none)

/-- Reversing the stages exchanges the two permissions at a single break. -/
theorem singleBreakAllowance_reverse {I : Type*} [Fintype I] [DecidableEq I]
    (D : SerialChain I) (s : Fin D.len) (L R : Finset I) :
    D.reverse.singleBreakAllowance s.rev L R = D.singleBreakAllowance s R L := by
  have hp (T : Finset I) (p : Fin D.len → Prop) [DecidablePred p] :
      (∏ z ∈ univ.filter p, ∏ i ∈ T, ((D.reverse.stages z).missProb i)⁻¹) =
        ∏ z ∈ univ.filter (fun z => p z.rev), ∏ i ∈ T, ((D.stages z).missProb i)⁻¹ := by
    rw [prod_filter, prod_filter]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun z => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, D.reverse_stages, SerialStage.reverse_missProb]
  unfold SerialChain.singleBreakAllowance
  erw [localBreakRatio_reverse, hp L (· < s.rev), hp R (s.rev < ·), mul_right_comm]
  simp only [Fin.rev_lt_rev]

private theorem sum_compBreakWeight_powerset_eq {I : Type*} [Fintype I]
    (S : SerialStage I) (L R : Finset I) :
    (∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset, S.compBreakWeight (.broken L' R' none)) =
      bernProb S.bias {ω | ω ∈ S.breakEvent ∧
        (∀ i, ω ∈ S.hitEvent false i → i ∈ L) ∧ (∀ i, ω ∈ S.hitEvent true i → i ∈ R)} := by
  classical
  simp only [SerialStage.compBreakWeight, ← bernExp_ite_one, ← bernExp_finset_sum]
  refine bernExp_congr S.bias fun ω => ?_
  set Lw := Finset.univ.filter fun i => ω ∈ S.hitEvent false i
  set Rw := Finset.univ.filter fun i => ω ∈ S.hitEvent true i
  have hLw : Lw ∈ L.powerset ↔ ∀ i, ω ∈ S.hitEvent false i → i ∈ L := by
    simp only [Finset.mem_powerset, Finset.subset_iff, Lw, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hRw : Rw ∈ R.powerset ↔ ∀ i, ω ∈ S.hitEvent true i → i ∈ R := by
    simp only [Finset.mem_powerset, Finset.subset_iff, Rw, Finset.mem_filter, Finset.mem_univ,
      true_and]
  by_cases hF : ω ∈ S.breakEvent
  · simp only [hF, true_and]
    have hsum : (∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
        if Lw = L' ∧ Rw = R' then (1 : ℝ) else 0) =
        (if Lw ∈ L.powerset then (1 : ℝ) else 0) *
        (if Rw ∈ R.powerset then (1 : ℝ) else 0) := by
      simp only [ite_and]
      by_cases h1 : Lw ∈ L.powerset <;> by_cases h2 : Rw ∈ R.powerset <;> simp [h1, h2]
    rw [hsum]
    by_cases h1 : Lw ∈ L.powerset <;> by_cases h2 : Rw ∈ R.powerset
    · simp only [h1, h2, ↓reduceIte, mul_one]
      exact (ite_eq_left ⟨hLw.1 h1, hRw.1 h2⟩).symm
    · simp only [h1, h2, mt hRw.2 h2, and_false, ↓reduceIte, mul_zero]
    · simp only [h1, h2, mt hLw.2 h1, false_and, ↓reduceIte, zero_mul]
    · simp only [h1, h2, mt hLw.2 h1, false_and, ↓reduceIte, zero_mul]
  · simp [hF]

private theorem isLowerSet_breakAllow {I : Type*} (S : SerialStage I) (L R : Finset I) :
    IsLowerSet {ω | ω ∈ S.breakEvent ∧
      (∀ i, ω ∈ S.hitEvent false i → i ∈ L) ∧ (∀ i, ω ∈ S.hitEvent true i → i ∈ R)} := by
  rintro ω ω' hle ⟨hF, hL, hR⟩
  exact ⟨S.isLowerSet_breakEvent hle hF,
    fun i hi => hL i (S.isUpperSet_hitEvent false i hle hi),
    fun i hi => hR i (S.isUpperSet_hitEvent true i hle hi)⟩

/-- The local ratio is the conditional allowance mass divided by the no-hit mass. -/
theorem localBreakRatio_eq_div {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) (s : Fin C.len) (L R : Finset I) :
    C.localBreakRatio s L R =
      bernProb (C.stages s).bias {ω | ω ∈ (C.stages s).breakEvent ∧
        (∀ i, ω ∈ (C.stages s).hitEvent false i → i ∈ L) ∧
        (∀ i, ω ∈ (C.stages s).hitEvent true i → i ∈ R)} / (C.stages s).breakNoHitsProb := by
  rw [SerialChain.localBreakRatio, sum_compBreakWeight_powerset_eq]

private theorem localBreakRatio_empty {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb) :
    C.localBreakRatio s ∅ ∅ = 1 := by
  rw [localBreakRatio_eq_div]
  have hset : {ω | ω ∈ (C.stages s).breakEvent ∧
      (∀ i, ω ∈ (C.stages s).hitEvent false i → i ∈ (∅ : Finset I)) ∧
      (∀ i, ω ∈ (C.stages s).hitEvent true i → i ∈ (∅ : Finset I))} =
      {ω | ω ∈ (C.stages s).breakEvent ∧ ∀ i, ¬(C.stages s).hitsEnd i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.notMem_empty, imp_false, SerialStage.hitsEnd, not_or,
      forall_and]
  rw [hset]
  exact div_self hs.ne'

private theorem localBreakRatio_mono {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    {L₁ L₂ R₁ R₂ : Finset I} (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) :
    C.localBreakRatio s L₁ R₁ ≤ C.localBreakRatio s L₂ R₂ := by
  rw [localBreakRatio_eq_div, localBreakRatio_eq_div]
  refine div_le_div_of_nonneg_right (bernProb_mono (C.stages s).isBias ?_) hs.le
  rintro ω ⟨hF, h1, h2⟩
  exact ⟨hF, fun i hi => hL (h1 i hi), fun i hi => hR (h2 i hi)⟩

private theorem localBreakRatio_insert_right_le {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (R : Finset I) {p : I} (hp : p ∉ R) :
    C.localBreakRatio s ∅ (insert p R) ≤
      C.localBreakRatio s ∅ R * ((C.stages s).missProb p)⁻¹ := by
  set S := C.stages s
  have hq : 0 < S.missProb p := C.missProb_pos s p
  let A : Set (Fin S.numEdges → Bool) :=
    {ω | ω ∈ S.breakEvent ∧ (∀ i, ω ∈ S.hitEvent false i → i ∈ (∅ : Finset I)) ∧
      (∀ i, ω ∈ S.hitEvent true i → i ∈ insert p R)}
  let M : Set (Fin S.numEdges → Bool) := {ω | ¬S.hitsEnd p ω}
  have hinter : A ∩ M =
      {ω | ω ∈ S.breakEvent ∧ (∀ i, ω ∈ S.hitEvent false i → i ∈ (∅ : Finset I)) ∧
        (∀ i, ω ∈ S.hitEvent true i → i ∈ R)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, M, Finset.notMem_empty, imp_false,
      Finset.mem_insert, SerialStage.hitsEnd, not_or]
    constructor
    · rintro ⟨⟨hF, hL, hR⟩, _, hpR⟩
      refine ⟨hF, hL, fun i hi => ?_⟩
      rcases hR i hi with rfl | hiR
      · exact absurd hi hpR
      · exact hiR
    · rintro ⟨hF, hL, hR⟩
      exact ⟨⟨hF, hL, fun i hi => Or.inr (hR i hi)⟩, hL p, fun h => hp (hR p h)⟩
  have hharris : bernProb S.bias A * S.missProb p ≤ bernProb S.bias (A ∩ M) := by
    have hM : bernProb S.bias M = S.missProb p := by
      rw [SerialStage.missProb, SerialStage.hitProb, ← bernProb_compl]
      rfl
    rw [← hM]
    have h := bernCov_nonneg_of_antitone S.isBias
      (isLowerSet_breakAllow S ∅ (insert p R)).antitone_indicator_one
      (S.isUpperSet_hitsEnd p).compl.antitone_indicator_one
    rw [bernCov_indicator_one] at h
    exact sub_nonneg.mp h
  rw [localBreakRatio_eq_div, localBreakRatio_eq_div, ← hinter]
  have h1 : bernProb S.bias A ≤ bernProb S.bias (A ∩ M) * (S.missProb p)⁻¹ :=
    (le_mul_inv_iff₀ hq).2 hharris
  calc bernProb S.bias A / S.breakNoHitsProb
      ≤ (bernProb S.bias (A ∩ M) * (S.missProb p)⁻¹) / S.breakNoHitsProb :=
        div_le_div_of_nonneg_right h1 hs.le
    _ = (bernProb S.bias (A ∩ M) / S.breakNoHitsProb) * (S.missProb p)⁻¹ := by ring

private theorem localBreakRatio_subset_right_le {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    {R₁ R₂ : Finset I} (hR : R₁ ⊆ R₂) :
    C.localBreakRatio s ∅ R₂ ≤
      C.localBreakRatio s ∅ R₁ * ∏ i ∈ R₂ \ R₁, ((C.stages s).missProb i)⁻¹ := by
  classical
  have haux : ∀ D : Finset I, Disjoint R₁ D →
      C.localBreakRatio s ∅ (R₁ ∪ D) ≤
        C.localBreakRatio s ∅ R₁ * ∏ i ∈ D, ((C.stages s).missProb i)⁻¹ := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | insert a D ha ih =>
      intro hdisj
      have haR1 : a ∉ R₁ := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self a D)
      have haU : a ∉ R₁ ∪ D := by simp [haR1, ha]
      have hdisj' : Disjoint R₁ D :=
        hdisj.mono_right (Finset.subset_insert a D)
      have hunion : R₁ ∪ insert a D = insert a (R₁ ∪ D) := by ext x; simp
      rw [hunion, Finset.prod_insert ha]
      calc C.localBreakRatio s ∅ (insert a (R₁ ∪ D))
          ≤ C.localBreakRatio s ∅ (R₁ ∪ D) * ((C.stages s).missProb a)⁻¹ :=
            localBreakRatio_insert_right_le C hs (R₁ ∪ D) haU
        _ ≤ (C.localBreakRatio s ∅ R₁ * ∏ i ∈ D, ((C.stages s).missProb i)⁻¹) *
              ((C.stages s).missProb a)⁻¹ :=
            mul_le_mul_of_nonneg_right (ih hdisj') (inv_nonneg.2 (C.missProb_pos s a).le)
        _ = C.localBreakRatio s ∅ R₁ *
              (((C.stages s).missProb a)⁻¹ *
                ∏ i ∈ D, ((C.stages s).missProb i)⁻¹) := by ring
  simpa only [Finset.union_sdiff_of_subset hR] using haux (R₂ \ R₁) Finset.disjoint_sdiff

private theorem singleBreakAllowance_subset_right_le {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    {R₁ R₂ : Finset I} (hR : R₁ ⊆ R₂) :
    C.singleBreakAllowance s ∅ R₂ ≤
      C.singleBreakAllowance s ∅ R₁ *
        ∏ z ∈ Finset.univ.filter (s ≤ ·),
          ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹ := by
  have hsplit_R : ∀ z : Fin C.len,
      (∏ i ∈ R₂, ((C.stages z).missProb i)⁻¹) =
        (∏ i ∈ R₁, ((C.stages z).missProb i)⁻¹) *
        ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹ :=
    fun z => by rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hR]
  have hge : Finset.univ.filter (s ≤ ·) = insert s (Finset.univ.filter (s < ·)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  have hs_not_gt : s ∉ Finset.univ.filter (s < ·) := by simp
  have hprod_ge :
      (∏ z ∈ Finset.univ.filter (s ≤ ·),
          ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹) =
        (∏ i ∈ R₂ \ R₁, ((C.stages s).missProb i)⁻¹) *
        (∏ z ∈ Finset.univ.filter (s < ·),
          ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹) := by
    rw [hge, Finset.prod_insert hs_not_gt]
  simp only [SerialChain.singleBreakAllowance, Finset.prod_empty, Finset.prod_const_one, mul_one]
  have hgt_split :
      (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R₂, ((C.stages z).missProb i)⁻¹) =
        (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R₁, ((C.stages z).missProb i)⁻¹) *
        (∏ z ∈ Finset.univ.filter (s < ·),
          ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => hsplit_R z
  rw [hgt_split, hprod_ge]
  have hnn : 0 ≤
      (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R₁, ((C.stages z).missProb i)⁻¹) *
      (∏ z ∈ Finset.univ.filter (s < ·),
        ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹) :=
    mul_nonneg (Finset.prod_nonneg fun z _ => Finset.prod_nonneg fun i _ =>
        inv_nonneg.2 (C.missProb_pos z i).le)
      (Finset.prod_nonneg fun z _ => Finset.prod_nonneg fun i _ =>
        inv_nonneg.2 (C.missProb_pos z i).le)
  calc C.localBreakRatio s ∅ R₂ *
        ((∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R₁, ((C.stages z).missProb i)⁻¹) *
          ∏ z ∈ Finset.univ.filter (s < ·),
            ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹)
      ≤ (C.localBreakRatio s ∅ R₁ * ∏ i ∈ R₂ \ R₁, ((C.stages s).missProb i)⁻¹) *
        ((∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R₁, ((C.stages z).missProb i)⁻¹) *
          ∏ z ∈ Finset.univ.filter (s < ·),
            ∏ i ∈ R₂ \ R₁, ((C.stages z).missProb i)⁻¹) :=
        mul_le_mul_of_nonneg_right (localBreakRatio_subset_right_le C hs hR) hnn
    _ = _ := by ring

private theorem singleBreakAllowance_subset_left_le {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {t : Fin C.len} (ht : 0 < (C.stages t).breakNoHitsProb)
    {L₁ L₂ : Finset I} (hL : L₁ ⊆ L₂) :
    C.singleBreakAllowance t L₂ ∅ ≤
      C.singleBreakAllowance t L₁ ∅ *
        ∏ z ∈ Finset.univ.filter (· ≤ t),
          ∏ i ∈ L₂ \ L₁, ((C.stages z).missProb i)⁻¹ := by
  have hs' : 0 < (C.reverse.stages t.rev).breakNoHitsProb := by
    rw [C.reverse_stages, Fin.rev_rev, SerialStage.reverse_breakNoHitsProb]; exact ht
  have hr := singleBreakAllowance_subset_right_le C.reverse hs' hL
  rw [singleBreakAllowance_reverse, singleBreakAllowance_reverse] at hr
  refine hr.trans_eq (congrArg (C.singleBreakAllowance t L₁ ∅ * ·) ?_)
  rw [prod_filter, prod_filter]
  refine Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin C.len)) _ _ fun z => ?_
  change (if t.rev ≤ z then ∏ i ∈ L₂ \ L₁, ((C.reverse.stages z).missProb i)⁻¹ else 1) =
    if z.rev ≤ t then ∏ i ∈ L₂ \ L₁, ((C.stages z.rev).missProb i)⁻¹ else 1
  simp only [C.reverse_stages, SerialStage.reverse_missProb, Fin.rev_le_iff]

/-- Forbidding every probe gives the reference weight one. -/
theorem singleBreakAllowance_empty_empty {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb) :
    C.singleBreakAllowance s ∅ ∅ = 1 := by
  simp only [SerialChain.singleBreakAllowance, localBreakRatio_empty C hs, Finset.prod_empty,
    Finset.prod_const_one, mul_one]

private theorem one_le_singleBreakAllowance {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (L R : Finset I) : 1 ≤ C.singleBreakAllowance s L R := by
  rw [SerialChain.singleBreakAllowance]
  have h1 : 1 ≤ C.localBreakRatio s L R := by
    rw [← localBreakRatio_empty C hs]
    exact localBreakRatio_mono C hs (Finset.empty_subset L) (Finset.empty_subset R)
  have h2 : 1 ≤
      ∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹ :=
    Finset.one_le_prod₀ fun z _ => Finset.one_le_prod₀ fun i _ => one_le_inv_missProb C z i
  have h3 : 1 ≤
      ∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹ :=
    Finset.one_le_prod₀ fun z _ => Finset.one_le_prod₀ fun i _ => one_le_inv_missProb C z i
  have h12 : 1 ≤ C.localBreakRatio s L R *
      ∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹ := by
    simpa using mul_le_mul h1 h2 zero_le_one (zero_le_one.trans h1)
  simpa using mul_le_mul h12 h3 zero_le_one (zero_le_one.trans h12)

private theorem prod_inv_missProb_le_inv_aStar {I : Type*} [Fintype I] [DecidableEq I]
    (C : SerialChain I) (Z : Finset (Fin C.len)) (S : Finset I) :
    (∏ z ∈ Z, ∏ i ∈ S, ((C.stages z).missProb i)⁻¹) ≤ (C.aStar)⁻¹ := by
  have h1 : (∏ z ∈ Z, ∏ i ∈ S, ((C.stages z).missProb i)⁻¹) ≤
      ∏ z : Fin C.len, ∏ i : I, ((C.stages z).missProb i)⁻¹ := by
    calc (∏ z ∈ Z, ∏ i ∈ S, ((C.stages z).missProb i)⁻¹)
        ≤ ∏ z ∈ Z, ∏ i : I, ((C.stages z).missProb i)⁻¹ :=
          Finset.prod_le_prod₀ (fun z _ => Finset.prod_nonneg fun i _ =>
              inv_nonneg.2 (C.missProb_pos z i).le)
            (fun z _ => Finset.prod_mono_of_subset_of_one_le₀ (Finset.subset_univ S)
              (fun i _ => inv_nonneg.2 (C.missProb_pos z i).le)
              (fun _ _ => le_rfl)
              (fun i _ _ => one_le_inv_missProb C z i))
      _ ≤ ∏ z : Fin C.len, ∏ i : I, ((C.stages z).missProb i)⁻¹ :=
          Finset.prod_mono_of_subset_of_one_le₀ (Finset.subset_univ Z)
            (fun z _ => Finset.prod_nonneg fun i _ => inv_nonneg.2 (C.missProb_pos z i).le)
            (fun _ _ => le_rfl)
            (fun z _ _ => Finset.one_le_prod₀ fun i _ => one_le_inv_missProb C z i)
  have h2 : (∏ z : Fin C.len, ∏ i : I, ((C.stages z).missProb i)⁻¹) = (C.aStar)⁻¹ := by
    simp only [SerialChain.aStar, SerialStage.allMissProd, Finset.prod_inv_distrib]
  exact h1.trans_eq h2

private theorem screenMultV_anti_of_lt {s t : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (ht : 0 < (C.stages t).breakNoHitsProb) (hts : t < s)
    {T T' : Finset (Fin 2)} (hTT' : T ⊆ T') :
    screenMultV C T' s t ≤ screenMultV C T s t := by
  set S₁ := T.image screenProbe
  set S₂ := T'.image screenProbe
  have hS : S₁ ⊆ S₂ := Finset.image_subset_image hTT'
  have hQ : C.qHatSet S₂ = C.qHatSet S₁ * ∏ i ∈ S₂ \ S₁, C.qHat i := by
    simp only [SerialChain.qHatSet]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
  have hR := singleBreakAllowance_subset_right_le C hs hS
  have hL := singleBreakAllowance_subset_left_le C ht hS
  have hR0 : 0 ≤ C.singleBreakAllowance s ∅ S₁ :=
    zero_le_one.trans (one_le_singleBreakAllowance C hs ∅ S₁)
  have hL0 : 0 ≤ C.singleBreakAllowance t S₁ ∅ :=
    zero_le_one.trans (one_le_singleBreakAllowance C ht S₁ ∅)
  have hR0' : 0 ≤ C.singleBreakAllowance s ∅ S₂ :=
    zero_le_one.trans (one_le_singleBreakAllowance C hs ∅ S₂)
  have hL0' : 0 ≤ C.singleBreakAllowance t S₂ ∅ :=
    zero_le_one.trans (one_le_singleBreakAllowance C ht S₂ ∅)
  have hQ0 : 0 ≤ C.qHatSet S₁ := (C.qHatSet_pos S₁).le
  have hQ0' : 0 ≤ C.qHatSet S₂ := (C.qHatSet_pos S₂).le
  have hfac_le :
      (∏ i ∈ S₂ \ S₁, C.qHat i) *
        (∏ z ∈ Finset.univ.filter (s ≤ ·),
          ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹) *
        (∏ z ∈ Finset.univ.filter (· ≤ t),
          ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹) ≤ 1 := by
    rw [Finset.prod_comm (s := Finset.univ.filter (s ≤ ·)),
      Finset.prod_comm (s := Finset.univ.filter (· ≤ t)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
    · exact mul_nonneg (mul_nonneg (C.qHat_pos i).le
        (Finset.prod_nonneg fun z _ => inv_nonneg.2 (C.missProb_pos z i).le))
        (Finset.prod_nonneg fun z _ => inv_nonneg.2 (C.missProb_pos z i).le)
    · have hdisj : Disjoint (Finset.univ.filter (s ≤ ·)) (Finset.univ.filter (· ≤ t)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
        exact not_le_of_gt hts (hz1.trans hz2)
      set U := Finset.univ.filter (s ≤ ·) ∪ Finset.univ.filter (· ≤ t)
      have hUprod :
          (∏ z ∈ Finset.univ.filter (s ≤ ·), ((C.stages z).missProb i)⁻¹) *
          (∏ z ∈ Finset.univ.filter (· ≤ t), ((C.stages z).missProb i)⁻¹) =
          (∏ z ∈ U, (C.stages z).missProb i)⁻¹ := by
        rw [← Finset.prod_union hdisj, Finset.prod_inv_distrib]
      have hqsplit : C.qHat i =
          (∏ z ∈ U, (C.stages z).missProb i) * ∏ z ∈ Uᶜ, (C.stages z).missProb i := by
        rw [SerialChain.qHat, Finset.prod_mul_prod_compl U]
      have hUne : (∏ z ∈ U, (C.stages z).missProb i) ≠ 0 :=
        (Finset.prod_pos fun z _ => C.missProb_pos z i).ne'
      rw [mul_assoc, hUprod, hqsplit, mul_right_comm, mul_inv_cancel₀ hUne, one_mul]
      exact Finset.prod_le_one₀ (fun z _ => (C.missProb_pos z i).le)
        (fun z _ => missProb_le_one (C.stages z) i)
  have hmul : screenMultV C T' s t ≤
      screenMultV C T s t *
        ((∏ i ∈ S₂ \ S₁, C.qHat i) *
          (∏ z ∈ Finset.univ.filter (s ≤ ·),
            ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹) *
          (∏ z ∈ Finset.univ.filter (· ≤ t),
            ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹)) := by
    simp only [screenMultV, screenMultR, screenMultL]
    have h1 := mul_le_mul hR hL hL0' (mul_nonneg hR0 (Finset.prod_nonneg fun z _ =>
      Finset.prod_nonneg fun i _ => inv_nonneg.2 (C.missProb_pos z i).le))
    have h2 := mul_le_mul_of_nonneg_left h1 hQ0'
    have heq_l :
        C.qHatSet S₂ * C.singleBreakAllowance s ∅ S₂ * C.singleBreakAllowance t S₂ ∅ =
        C.qHatSet S₂ *
          (C.singleBreakAllowance s ∅ S₂ * C.singleBreakAllowance t S₂ ∅) := by ring
    have heq_r : C.qHatSet S₂ *
        ((C.singleBreakAllowance s ∅ S₁ *
            ∏ z ∈ Finset.univ.filter (s ≤ ·),
              ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹) *
          (C.singleBreakAllowance t S₁ ∅ *
            ∏ z ∈ Finset.univ.filter (· ≤ t),
              ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹)) =
        C.qHatSet S₁ * C.singleBreakAllowance s ∅ S₁ * C.singleBreakAllowance t S₁ ∅ *
          ((∏ i ∈ S₂ \ S₁, C.qHat i) *
            (∏ z ∈ Finset.univ.filter (s ≤ ·),
              ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹) *
            (∏ z ∈ Finset.univ.filter (· ≤ t),
              ∏ i ∈ S₂ \ S₁, ((C.stages z).missProb i)⁻¹)) := by
      rw [hQ]; ring
    exact (heq_l ▸ h2).trans_eq heq_r
  have hV0 : 0 ≤ screenMultV C T s t := mul_nonneg (mul_nonneg hQ0 hR0) hL0
  calc screenMultV C T' s t
      ≤ screenMultV C T s t * _ := hmul
    _ ≤ screenMultV C T s t * 1 := mul_le_mul_of_nonneg_left hfac_le hV0
    _ = screenMultV C T s t := mul_one _

/-- **Multiplier bounds**:
`1 ≤ C_s^R(T), C_t^L(T) ≤ 1 / A_*`, and on the strict reverse triangle `s > t`,
`0 ≤ V_{T'}(s, t) ≤ V_T(s, t) ≤ 1` for `T ⊆ T'`. -/
theorem screenMultV_bounds {s t : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (ht : 0 < (C.stages t).breakNoHitsProb) (T T' : Finset (Fin 2)) (hTT' : T ⊆ T') :
    1 ≤ screenMultR C s T ∧ screenMultR C s T ≤ (C.aStar)⁻¹ ∧
    1 ≤ screenMultL C t T ∧ screenMultL C t T ≤ (C.aStar)⁻¹ ∧
    (t < s → 0 ≤ screenMultV C T' s t ∧ screenMultV C T' s t ≤ screenMultV C T s t ∧
      screenMultV C T s t ≤ 1) := by
  have hR_lo : 1 ≤ screenMultR C s T := one_le_singleBreakAllowance C hs ∅ (T.image screenProbe)
  have hL_lo : 1 ≤ screenMultL C t T := one_le_singleBreakAllowance C ht (T.image screenProbe) ∅
  have hR_hi : screenMultR C s T ≤ (C.aStar)⁻¹ := by
    have h1 := singleBreakAllowance_subset_right_le C hs (Finset.empty_subset (T.image screenProbe))
    rw [singleBreakAllowance_empty_empty C hs, one_mul, Finset.sdiff_empty] at h1
    exact h1.trans (prod_inv_missProb_le_inv_aStar C _ _)
  have hL_hi : screenMultL C t T ≤ (C.aStar)⁻¹ := by
    have h1 := singleBreakAllowance_subset_left_le C ht (Finset.empty_subset (T.image screenProbe))
    rw [singleBreakAllowance_empty_empty C ht, one_mul, Finset.sdiff_empty] at h1
    exact h1.trans (prod_inv_missProb_le_inv_aStar C _ _)
  refine ⟨hR_lo, hR_hi, hL_lo, hL_hi, fun hts => ?_⟩
  have hV_nn : 0 ≤ screenMultV C T' s t := by
    refine mul_nonneg (mul_nonneg (C.qHatSet_pos _).le ?_) ?_
    · exact zero_le_one.trans (one_le_singleBreakAllowance C hs ∅ _)
    · exact zero_le_one.trans (one_le_singleBreakAllowance C ht _ ∅)
  have hV_anti : screenMultV C T' s t ≤ screenMultV C T s t :=
    screenMultV_anti_of_lt C hs ht hts hTT'
  have hV_le1 : screenMultV C T s t ≤ 1 := by
    have h0 := screenMultV_anti_of_lt C hs ht hts (Finset.empty_subset T)
    have hempty : screenMultV C ∅ s t = 1 := by
      simp only [screenMultV, screenMultR, screenMultL, Finset.image_empty, SerialChain.qHatSet,
        Finset.prod_empty, singleBreakAllowance_empty_empty C hs,
        singleBreakAllowance_empty_empty C ht, mul_one]
    exact h0.trans_eq hempty
  exact ⟨hV_nn, hV_anti, hV_le1⟩

/-- The right permission costs at most the inverse all-miss product. -/
theorem screenMultR_le_inv_aStar (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (T : Finset (Fin 2)) :
    screenMultR C s T ≤ (C.aStar)⁻¹ := by
  have h1 := singleBreakAllowance_subset_right_le C hs (Finset.empty_subset (T.image screenProbe))
  rw [singleBreakAllowance_empty_empty C hs, one_mul, Finset.sdiff_empty] at h1
  exact h1.trans (prod_inv_missProb_le_inv_aStar C _ _)

/-- The left permission costs at most the inverse all-miss product. -/
theorem screenMultL_le_inv_aStar (C : SerialChain (Fin 6)) {t : Fin C.len}
    (ht : 0 < (C.stages t).breakNoHitsProb) (T : Finset (Fin 2)) :
    screenMultL C t T ≤ (C.aStar)⁻¹ := by
  have h1 := singleBreakAllowance_subset_left_le C ht (Finset.empty_subset (T.image screenProbe))
  rw [singleBreakAllowance_empty_empty C ht, one_mul, Finset.sdiff_empty] at h1
  exact h1.trans (prod_inv_missProb_le_inv_aStar C _ _)

/-- Relaxing the right permission retains the all-miss contribution. -/
theorem one_le_screenMultR (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (T : Finset (Fin 2)) :
    1 ≤ screenMultR C s T :=
  one_le_singleBreakAllowance C hs ∅ (T.image screenProbe)

/-- Relaxing the left permission retains the all-miss contribution. -/
theorem one_le_screenMultL (C : SerialChain (Fin 6)) {t : Fin C.len}
    (ht : 0 < (C.stages t).breakNoHitsProb) (T : Finset (Fin 2)) :
    1 ≤ screenMultL C t T :=
  one_le_singleBreakAllowance C ht (T.image screenProbe) ∅

/-- A product of stage miss probabilities is at most one. -/
theorem qHat_le_one (C : SerialChain (Fin 6)) (i : Fin 6) : C.qHat i ≤ 1 :=
  Finset.prod_le_one₀ (fun z _ => (C.missProb_pos z i).le) (fun _ _ => missProb_le_one _ _)

/-- The comparison miss product for a family of probes is at most one. -/
theorem qHatSet_le_one (C : SerialChain (Fin 6)) (S : Finset (Fin 6)) :
    C.qHatSet S ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => (C.qHat_pos i).le) (fun i _ => qHat_le_one C i)

end Percolation.BondChain.Screens
