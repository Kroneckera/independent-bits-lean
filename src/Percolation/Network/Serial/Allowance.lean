/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.Serial.Outcome

/-!
# Comparison layers and allowances

Reversing all records and the chain preserves each comparison layer. Summing with two
prescribed breaks gives a product of normalized allowances.

See `GUIDE.md`, “Bond networks: the serial face and midpoint profiles”.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

namespace SerialStage

variable {I : Type*} [Fintype I] [DecidableEq I] (S : SerialStage I)

/-- The independent intact comparison is invariant under reversal. -/
@[simp] theorem compIntactWeight_reverse (o : StageOutcome I) :
    S.reverse.compIntactWeight o.swap = S.compIntactWeight o := by
  cases o <;> simp only [StageOutcome.swap, compIntactWeight, reverse_hitProb, reverse_missProb]

/-- Swapping the two recorded sets preserves the comparison probability of a break. -/
@[simp] theorem compBreakWeight_reverse (o : StageOutcome I) :
    S.reverse.compBreakWeight o.swap = S.compBreakWeight o := by
  classical
  rcases o with H | ⟨L, R, _ | e⟩
  · rfl
  · simp only [StageOutcome.swap, compBreakWeight, reverse_breakEvent, reverse_hitEvent,
      Bool.not_true, Bool.not_false]
    apply congrArg (bernProb S.bias)
    ext ω
    exact and_congr_right fun _ => and_comm
  · rfl

end SerialStage

namespace SerialChain

variable {I : Type*} [Fintype I] [DecidableEq I] (C : SerialChain I)

/-- The comparison layer is unchanged when the records and the chain are reversed together. -/
theorem compLayer_reverse (k : ℕ) (r : Fin C.len → StageOutcome I) :
    C.reverse.compLayer k (fun z => (r z.rev).swap) = C.compLayer k r := by
  have hcard : (Finset.univ.filter fun z : Fin C.len => (r z.rev).isBroken = true).card =
      (Finset.univ.filter fun z => (r z).isBroken = true).card := by
    apply Finset.card_bij (fun z _ => z.rev)
    · exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ h => Fin.rev_injective h
    · intro z hz
      exact ⟨z.rev, by simpa only [Finset.mem_filter, Finset.mem_univ, Fin.rev_rev] using hz,
        Fin.rev_rev z⟩
  unfold compLayer
  simp only [StageOutcome.isBroken_swap]
  erw [hcard]
  split_ifs with h
  case neg => rfl
  apply Fintype.prod_equiv (Fin.revPerm : Equiv.Perm (Fin C.len))
  intro z
  change (if (r z.rev).isBroken then
      (C.stages z.rev).reverse.compBreakWeight (r z.rev).swap
    else (C.stages z.rev).reverse.compIntactWeight (r z.rev).swap) = _
  rw [SerialStage.compBreakWeight_reverse, SerialStage.compIntactWeight_reverse]
  rfl

/-- Product of all `D_z`: `A_* = ∏_z D_z`. -/
noncomputable def aStar : ℝ := ∏ z : Fin C.len, (C.stages z).allMissProd

/-- Product of miss probabilities across all stages for probe `i`: `Q̂_i = ∏_z q_{zi}`. -/
noncomputable def qHat (i : I) : ℝ := ∏ z : Fin C.len, (C.stages z).missProb i

/-- Product `Q̂_J = ∏_{i ∈ J} Q̂_i`. -/
noncomputable def qHatSet (J : Finset I) : ℝ := ∏ i ∈ J, C.qHat i

/-- Total normalized break weight `σ = ∑_z α_z`. -/
noncomputable def sigma : ℝ := ∑ z : Fin C.len, (C.stages z).alpha

/-- The reference product is positive. -/
theorem aStar_pos : 0 < C.aStar := Finset.prod_pos fun z _ => C.allMissProd_pos z

/-- Every probe has a positive probability of missing all stages. -/
theorem qHat_pos (i : I) : 0 < C.qHat i := Finset.prod_pos fun z _ => C.missProb_pos z i

/-- The reference probability product on a set of probes is positive. -/
theorem qHatSet_pos (J : Finset I) : 0 < C.qHatSet J := Finset.prod_pos fun i _ => C.qHat_pos i

/-- Interchange the products over stages and probes. -/
theorem aStar_eq_prod_qHat : C.aStar = ∏ i : I, C.qHat i := by
  simp only [aStar, SerialStage.allMissProd, qHat]
  exact Finset.prod_comm

/-- Local break allowance ratio `b_s(L, R)` for stage `s` (divided by `B_s`): total comparison
break weight of outcomes with `L' ⊆ L` and `R' ⊆ R`, divided by `B_s`. -/
noncomputable def localBreakRatio (s : Fin C.len) (L R : Finset I) : ℝ :=
  (∑ L' ∈ L.powerset, ∑ R' ∈ R.powerset,
    (C.stages s).compBreakWeight (.broken L' R' none)) / (C.stages s).breakNoHitsProb

/-- Normalized single-break allowance `U_s(L, R)`: comparison weight at single break `s` allowing
hits only of `L` on the left segment (`z ≤ s`) and of `R` on the right segment (`z ≥ s`), divided
by `A_* α_s`. -/
noncomputable def singleBreakAllowance (s : Fin C.len) (L R : Finset I) : ℝ :=
  C.localBreakRatio s L R *
    (∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹) *
    (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹)

open scoped Classical in
/-- Unnormalized two-break allowance at `s < t`: comparison weight allowing only `L` on `z ≤ s`,
`J` on `s ≤ z ≤ t`, and `R` on `z ≥ t`. -/
noncomputable def twoBreakAllowance (s t : Fin C.len) (L J R : Finset I) : ℝ :=
  (∑ r : Fin C.len → StageOutcome I,
    if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧
       (∀ z < s, match r z with | .intact H => H ⊆ L | _ => False) ∧
       (∀ z, s < z → z < t → match r z with | .intact H => H ⊆ J | _ => False) ∧
       (∀ z, t < z → match r z with | .intact H => H ⊆ R | _ => False) ∧
       (match r s with | .broken Ls Rs none => Ls ⊆ L ∧ Rs ⊆ J | _ => False) ∧
       (match r t with | .broken Lt Rt none => Lt ⊆ J ∧ Rt ⊆ R | _ => False) then
      C.compLayer 2 r
    else 0)

/-- Sum intact comparison weights over all subsets of the allowed hits. -/
lemma sum_compIntactWeight_powerset (z : Fin C.len) (A : Finset I) :
    ∑ H ∈ A.powerset, (C.stages z).compIntactWeight (.intact H) =
      (C.stages z).allMissProd * ∏ i ∈ A, ((C.stages z).missProb i)⁻¹ := by
  set S := C.stages z
  have hterm : ∀ H ∈ A.powerset, S.compIntactWeight (.intact H) =
      ((∏ i ∈ H, S.hitProb i) * ∏ i ∈ A \ H, S.missProb i) *
        ∏ i ∈ Aᶜ, S.missProb i := by
    intro H hH
    have hHA : H ⊆ A := Finset.mem_powerset.1 hH
    have hcompl : Hᶜ = (A \ H) ∪ Aᶜ := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      by_cases hi : i ∈ A
      · simp [hi]
      · exact ⟨fun _ => Or.inr hi, fun _ hiH => hi (hHA hiH)⟩
    have hdisj : Disjoint (A \ H) Aᶜ :=
      Finset.disjoint_left.2 fun i hi hic => Finset.mem_compl.1 hic (Finset.mem_sdiff.1 hi).1
    rw [SerialStage.compIntactWeight, hcompl, Finset.prod_union hdisj, mul_assoc]
  have hsum :
      ∑ H ∈ A.powerset, S.compIntactWeight (.intact H) = ∏ i ∈ Aᶜ, S.missProb i := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.prod_add]
    have hone : ∏ i ∈ A, (S.hitProb i + S.missProb i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [SerialStage.missProb]
    rw [hone, one_mul]
  rw [hsum, SerialStage.allMissProd, ← Finset.prod_mul_prod_compl A]
  have hne : (∏ i ∈ A, S.missProb i) ≠ 0 :=
    (Finset.prod_pos fun i _ => C.missProb_pos z i).ne'
  rw [Finset.prod_inv_distrib, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

private noncomputable def twoBreakStageFactor (s t : Fin C.len) (L J R : Finset I)
    (z : Fin C.len) (o : StageOutcome I) : ℝ :=
  if z < s then
    match o with
    | .intact H => if H ⊆ L then (C.stages z).compIntactWeight (.intact H) else 0
    | .broken _ _ _ => 0
  else if z = s then
    match o with
    | .broken Ls Rs none =>
        if Ls ⊆ L ∧ Rs ⊆ J then (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
    | _ => 0
  else if z < t then
    match o with
    | .intact H => if H ⊆ J then (C.stages z).compIntactWeight (.intact H) else 0
    | .broken _ _ _ => 0
  else if z = t then
    match o with
    | .broken Lt Rt none =>
        if Lt ⊆ J ∧ Rt ⊆ R then (C.stages z).compBreakWeight (.broken Lt Rt none) else 0
    | _ => 0
  else
    match o with
    | .intact H => if H ⊆ R then (C.stages z).compIntactWeight (.intact H) else 0
    | .broken _ _ _ => 0

open scoped Classical in
private lemma twoBreakAllowance_term_eq_prod {s t : Fin C.len} (hst : s < t)
    (L J R : Finset I) (r : Fin C.len → StageOutcome I) :
    (if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧
        (∀ z < s, match r z with | .intact H => H ⊆ L | _ => False) ∧
        (∀ z, s < z → z < t → match r z with | .intact H => H ⊆ J | _ => False) ∧
        (∀ z, t < z → match r z with | .intact H => H ⊆ R | _ => False) ∧
        (match r s with | .broken Ls Rs none => Ls ⊆ L ∧ Rs ⊆ J | _ => False) ∧
        (match r t with | .broken Lt Rt none => Lt ⊆ J ∧ Rt ⊆ R | _ => False) then
      C.compLayer 2 r
    else 0) = ∏ z : Fin C.len, C.twoBreakStageFactor s t L J R z (r z) := by
  classical
  split_ifs with hcond
  · obtain ⟨hbrk, hL, hM, hR, hs_ok, ht_ok⟩ := hcond
    have hcard : (Finset.univ.filter fun z => (r z).isBroken = true).card = 2 := by
      have hfilt : (Finset.univ.filter fun z => (r z).isBroken = true) = {s, t} := by
        ext z; simp [hbrk]
      rw [hfilt, Finset.card_pair hst.ne]
    simp only [compLayer, hcard, ↓reduceIte]
    refine Finset.prod_congr rfl fun z _ => ?_
    simp only [twoBreakStageFactor]
    rcases lt_trichotomy z s with hzs | hzeqs | hsz
    · have hz := hL z hzs
      cases hrz : r z with
      | intact H => rw [hrz] at hz; simp [hzs, hz, StageOutcome.isBroken]
      | broken _ _ _ => rw [hrz] at hz; exact hz.elim
    · subst z
      cases hrs : r s with
      | intact _ => rw [hrs] at hs_ok; exact hs_ok.elim
      | broken Ls Rs fp =>
        cases fp with
        | none => rw [hrs] at hs_ok; simp [hs_ok.1, hs_ok.2, StageOutcome.isBroken]
        | some _ => rw [hrs] at hs_ok; exact hs_ok.elim
    · have hnlt : ¬z < s := not_lt_of_gt hsz
      have hnes : z ≠ s := hsz.ne'
      rcases lt_trichotomy z t with hzt | hzeqt | htz
      · have hz := hM z hsz hzt
        cases hrz : r z with
        | intact H => rw [hrz] at hz; simp [hnlt, hnes, hzt, hz, StageOutcome.isBroken]
        | broken _ _ _ => rw [hrz] at hz; exact hz.elim
      · subst z
        cases hrt : r t with
        | intact _ => rw [hrt] at ht_ok; exact ht_ok.elim
        | broken Lt Rt fp =>
          cases fp with
          | none => rw [hrt] at ht_ok; simp [hnlt, hnes, ht_ok.1, ht_ok.2, StageOutcome.isBroken]
          | some _ => rw [hrt] at ht_ok; exact ht_ok.elim
      · have hz := hR z htz
        have hnlt' : ¬z < t := not_lt_of_gt htz
        have hnet : z ≠ t := htz.ne'
        cases hrz : r z with
        | intact H => rw [hrz] at hz; simp [hnlt, hnes, hnlt', hnet, hz, StageOutcome.isBroken]
        | broken _ _ _ => rw [hrz] at hz; exact hz.elim
  · symm
    refine Finset.prod_eq_zero_iff.2 ?_
    by_contra hnz
    push Not at hnz
    refine hcond ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      have hne := hnz z (Finset.mem_univ z)
      simp only [twoBreakStageFactor] at hne
      rcases lt_trichotomy z s with hzs | hzeqs | hsz
      · simp only [hzs, ↓reduceIte] at hne
        cases hrz : r z with
        | intact H => simp [StageOutcome.isBroken, hzs.ne, (hzs.trans hst).ne]
        | broken _ _ _ => simp [hrz] at hne
      · subst z
        simp only [lt_irrefl, ↓reduceIte] at hne
        cases hrs : r s with
        | intact _ => simp [hrs] at hne
        | broken _ _ _ => simp [StageOutcome.isBroken]
      · have hnlt : ¬z < s := not_lt_of_gt hsz
        have hnes : z ≠ s := hsz.ne'
        rcases lt_trichotomy z t with hzt | hzeqt | htz
        · simp only [hnlt, hnes, hzt, ↓reduceIte] at hne
          cases hrz : r z with
          | intact H => simp [StageOutcome.isBroken, hnes, hzt.ne]
          | broken _ _ _ => simp [hrz] at hne
        · subst z
          simp only [hnlt, hnes, lt_irrefl, ↓reduceIte] at hne
          cases hrt : r t with
          | intact _ => simp [hrt] at hne
          | broken _ _ _ => simp [StageOutcome.isBroken]
        · have hnlt' : ¬z < t := not_lt_of_gt htz
          have hnet : z ≠ t := htz.ne'
          simp only [hnlt, hnes, hnlt', hnet, ↓reduceIte] at hne
          cases hrz : r z with
          | intact H => simp [StageOutcome.isBroken, hnes, hnet]
          | broken _ _ _ => simp [hrz] at hne
    · intro z hzs
      have hne := hnz z (Finset.mem_univ z)
      simp only [twoBreakStageFactor, hzs, ↓reduceIte] at hne
      cases hrz : r z with
      | intact H => rw [hrz] at hne; by_contra hsub; simp [hsub] at hne
      | broken _ _ _ => simp [hrz] at hne
    · intro z hsz hzt
      have hne := hnz z (Finset.mem_univ z)
      simp only [twoBreakStageFactor, not_lt_of_gt hsz, hsz.ne', hzt, ↓reduceIte] at hne
      cases hrz : r z with
      | intact H => rw [hrz] at hne; by_contra hsub; simp [hsub] at hne
      | broken _ _ _ => simp [hrz] at hne
    · intro z htz
      have hne := hnz z (Finset.mem_univ z)
      have hsz : s < z := hst.trans htz
      simp only [twoBreakStageFactor, not_lt_of_gt hsz, hsz.ne', not_lt_of_gt htz, htz.ne',
        ↓reduceIte] at hne
      cases hrz : r z with
      | intact H => rw [hrz] at hne; by_contra hsub; simp [hsub] at hne
      | broken _ _ _ => simp [hrz] at hne
    · have hne := hnz s (Finset.mem_univ s)
      simp only [twoBreakStageFactor, lt_irrefl, ↓reduceIte] at hne
      cases hrs : r s with
      | intact _ => simp [hrs] at hne
      | broken Ls Rs fp =>
        cases fp with
        | none => rw [hrs] at hne; by_contra hsub; simp [hsub] at hne
        | some _ => simp [hrs] at hne
    · have hne := hnz t (Finset.mem_univ t)
      simp only [twoBreakStageFactor, not_lt_of_gt hst, hst.ne', lt_irrefl, ↓reduceIte] at hne
      cases hrt : r t with
      | intact _ => simp [hrt] at hne
      | broken Lt Rt fp =>
        cases fp with
        | none => rw [hrt] at hne; by_contra hsub; simp [hsub] at hne
        | some _ => simp [hrt] at hne

/-- Evaluate an intact restriction as a sum over all outcomes. -/
lemma sum_stageOutcome_intact_subset (z : Fin C.len) (A : Finset I) :
    ∑ o : StageOutcome I,
      (match o with
       | .intact H => if H ⊆ A then (C.stages z).compIntactWeight (.intact H) else 0
       | .broken _ _ _ => 0) =
    (C.stages z).allMissProd * ∏ i ∈ A, ((C.stages z).missProb i)⁻¹ := by
  rw [← C.sum_compIntactWeight_powerset z A]
  have h1 : ∑ o : StageOutcome I,
      (match o with
       | .intact H => if H ⊆ A then (C.stages z).compIntactWeight (.intact H) else 0
       | .broken _ _ _ => 0) =
      ∑ H : Finset I, if H ⊆ A then (C.stages z).compIntactWeight (.intact H) else 0 := by
    rw [← (StageOutcome.equivSum I).symm.sum_comp, Fintype.sum_sum_type]
    simp [StageOutcome.equivSum]
  refine h1.trans ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext H; simp

/-- Evaluate a broken restriction as a sum over all outcomes. -/
lemma sum_stageOutcome_broken_subset (z : Fin C.len) (A B : Finset I)
    (hBpos : 0 < (C.stages z).breakNoHitsProb) :
    ∑ o : StageOutcome I,
      (match o with
       | .broken Ls Rs none =>
           if Ls ⊆ A ∧ Rs ⊆ B then (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
       | _ => 0) =
    (C.stages z).allMissProd * (C.stages z).alpha * C.localBreakRatio z A B := by
  have h1 : ∑ o : StageOutcome I,
      (match o with
       | .broken Ls Rs none =>
           if Ls ⊆ A ∧ Rs ⊆ B then (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
       | _ => 0) =
      ∑ Ls ∈ A.powerset, ∑ Rs ∈ B.powerset,
        (C.stages z).compBreakWeight (.broken Ls Rs none) := by
    rw [← (StageOutcome.equivSum I).symm.sum_comp, Fintype.sum_sum_type]
    simp only [StageOutcome.equivSum, Equiv.coe_fn_symm_mk, Finset.sum_const_zero, zero_add]
    rw [Fintype.sum_prod_type]
    simp only
    calc ∑ Ls : Finset I, ∑ p : Finset I × Option (Sym2 I),
            (match StageOutcome.broken Ls p.1 p.2 with
             | .broken Ls Rs none => if Ls ⊆ A ∧ Rs ⊆ B then
                 (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
             | _ => 0)
        = ∑ Ls : Finset I, ∑ Rs : Finset I,
            if Ls ⊆ A ∧ Rs ⊆ B then
              (C.stages z).compBreakWeight (.broken Ls Rs none) else 0 := by
          refine Finset.sum_congr rfl fun Ls _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun Rs _ => by rw [Fintype.sum_option]; simp
      _ = ∑ Ls ∈ A.powerset, ∑ Rs ∈ B.powerset,
            (C.stages z).compBreakWeight (.broken Ls Rs none) := by
          have hA : Finset.univ.filter (· ⊆ A) = A.powerset := by ext H; simp
          have hB : Finset.univ.filter (· ⊆ B) = B.powerset := by ext H; simp
          rw [← hA, ← hB]
          calc ∑ Ls : Finset I, ∑ Rs : Finset I,
                  (if Ls ⊆ A ∧ Rs ⊆ B then
                    (C.stages z).compBreakWeight (.broken Ls Rs none) else 0)
              = ∑ Ls : Finset I, if Ls ⊆ A then
                  ∑ Rs : Finset I, if Rs ⊆ B then
                    (C.stages z).compBreakWeight (.broken Ls Rs none) else 0
                else 0 := by
                refine Finset.sum_congr rfl fun Ls _ => ?_
                by_cases hLs : Ls ⊆ A <;> simp [hLs]
            _ = ∑ Ls ∈ Finset.univ.filter (· ⊆ A),
                  ∑ Rs ∈ Finset.univ.filter (· ⊆ B),
                    (C.stages z).compBreakWeight (.broken Ls Rs none) := by
                rw [← Finset.sum_filter]
                exact Finset.sum_congr rfl fun Ls _ => (Finset.sum_filter _ _).symm
  refine h1.trans ?_
  rw [SerialStage.alpha, localBreakRatio]
  have hD : (C.stages z).allMissProd ≠ 0 := (C.allMissProd_pos z).ne'
  have hBne : (C.stages z).breakNoHitsProb ≠ 0 := hBpos.ne'
  field_simp [hD, hBne]

/-- **Comparison allowance formula (1)**: at two breaks `s < t` with
`B_s > 0` and `B_t > 0`, the two-break allowance equals
`A_* α_s α_t Q̂_J U_s(L, J) U_t(J, R)`. -/
theorem twoBreakAllowance_eq {s t : Fin C.len} (hst : s < t)
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb)
    (L J R : Finset I) :
    C.twoBreakAllowance s t L J R =
      C.aStar * (C.stages s).alpha * (C.stages t).alpha * C.qHatSet J *
        C.singleBreakAllowance s L J * C.singleBreakAllowance t J R := by
  classical
  have hlhs : C.twoBreakAllowance s t L J R =
      ∏ z : Fin C.len, (C.stages z).allMissProd *
        (if z < s then ∏ i ∈ L, ((C.stages z).missProb i)⁻¹
         else if z = s then (C.stages s).alpha * C.localBreakRatio s L J
         else if z < t then ∏ i ∈ J, ((C.stages z).missProb i)⁻¹
         else if z = t then (C.stages t).alpha * C.localBreakRatio t J R
         else ∏ i ∈ R, ((C.stages z).missProb i)⁻¹) := by
    rw [twoBreakAllowance]
    calc (∑ r : Fin C.len → StageOutcome I, _)
        = ∑ r : Fin C.len → StageOutcome I,
            ∏ z : Fin C.len, C.twoBreakStageFactor s t L J R z (r z) :=
          Finset.sum_congr rfl fun r _ => C.twoBreakAllowance_term_eq_prod hst L J R r
      _ = ∏ z : Fin C.len, ∑ o : StageOutcome I, C.twoBreakStageFactor s t L J R z o :=
          (Fintype.prod_sum (C.twoBreakStageFactor s t L J R)).symm
      _ = _ := by
          refine Finset.prod_congr rfl fun z _ => ?_
          simp only [twoBreakStageFactor]
          split_ifs with hzs hzeqs hzt hzeqt
          · exact C.sum_stageOutcome_intact_subset z L
          · subst hzeqs; rw [← mul_assoc]; exact C.sum_stageOutcome_broken_subset z L J hs
          · exact C.sum_stageOutcome_intact_subset z J
          · subst hzeqt; rw [← mul_assoc]; exact C.sum_stageOutcome_broken_subset z J R ht
          · exact C.sum_stageOutcome_intact_subset z R
  rw [hlhs, Finset.prod_mul_distrib]
  change C.aStar * _ = _
  set qJ : Fin C.len → ℝ := fun z => ∏ i ∈ J, (C.stages z).missProb i
  have hqJ_ne : ∀ z, qJ z ≠ 0 := fun z =>
    (Finset.prod_pos fun i _ => C.missProb_pos z i).ne'
  have hqHatJ : C.qHatSet J = ∏ z : Fin C.len, qJ z := by
    simp only [qHatSet, qHat, qJ]; exact Finset.prod_comm
  have hinv_s :
      (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ J, ((C.stages z).missProb i)⁻¹) =
      ∏ z : Fin C.len, if s < z then (qJ z)⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_inv_distrib _
  have hinv_t :
      (∏ z ∈ Finset.univ.filter (· < t), ∏ i ∈ J, ((C.stages z).missProb i)⁻¹) =
      ∏ z : Fin C.len, if z < t then (qJ z)⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_inv_distrib _
  have hL_prod :
      (∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹) =
      ∏ z : Fin C.len, if z < s then ∏ i ∈ L, ((C.stages z).missProb i)⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hR_prod :
      (∏ z ∈ Finset.univ.filter (t < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹) =
      ∏ z : Fin C.len, if t < z then ∏ i ∈ R, ((C.stages z).missProb i)⁻¹ else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hs_prod : (C.stages s).alpha * C.localBreakRatio s L J =
      ∏ z : Fin C.len, if z = s then (C.stages s).alpha * C.localBreakRatio s L J else 1 := by
    simp
  have ht_prod : (C.stages t).alpha * C.localBreakRatio t J R =
      ∏ z : Fin C.len, if z = t then (C.stages t).alpha * C.localBreakRatio t J R else 1 := by
    simp
  have hrhs_rearr :
      C.aStar * (C.stages s).alpha * (C.stages t).alpha * C.qHatSet J *
        C.singleBreakAllowance s L J * C.singleBreakAllowance t J R =
      C.aStar *
        (((C.stages s).alpha * C.localBreakRatio s L J) *
         ((C.stages t).alpha * C.localBreakRatio t J R) *
         (∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹) *
         (∏ z ∈ Finset.univ.filter (t < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹) *
         (C.qHatSet J *
          (∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ J, ((C.stages z).missProb i)⁻¹) *
          (∏ z ∈ Finset.univ.filter (· < t),
            ∏ i ∈ J, ((C.stages z).missProb i)⁻¹))) := by
    simp only [singleBreakAllowance]; ring
  conv_rhs =>
    rw [hrhs_rearr, hs_prod, ht_prod, hL_prod, hR_prod, hqHatJ, hinv_s, hinv_t]
    simp only [← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  have hqne := hqJ_ne z
  rcases lt_trichotomy z s with hzs | hzeqs | hsz
  · have hzt : z < t := hzs.trans hst
    have hnsz : ¬s < z := not_lt_of_gt hzs
    have hntz : ¬t < z := not_lt_of_gt hzt
    simp only [hzs, hzs.ne, hzt.ne, hzt, hnsz, hntz, ↓reduceIte, mul_one, one_mul]
    rw [mul_inv_cancel₀ hqne, mul_one]
  · subst z
    have hntz : ¬t < s := not_lt_of_gt hst
    simp only [lt_irrefl, hst.ne, hst, hntz, ↓reduceIte, mul_one]
    rw [mul_inv_cancel₀ hqne, mul_one]
  · have hnzs : ¬z < s := not_lt_of_gt hsz
    have hnes : z ≠ s := hsz.ne'
    rcases lt_trichotomy z t with hzt | hzeqt | htz
    · have hntz : ¬t < z := not_lt_of_gt hzt
      simp only [hnzs, hnes, hzt, hzt.ne, hsz, hntz, ↓reduceIte, mul_one, one_mul]
      rw [mul_inv_cancel₀ hqne, one_mul, Finset.prod_inv_distrib]
    · subst z
      simp only [hnzs, hnes, lt_irrefl, hst, ↓reduceIte, mul_one, one_mul]
      rw [mul_inv_cancel₀ hqne, mul_one]
    · have hnzt : ¬z < t := not_lt_of_gt htz
      have hnet : z ≠ t := htz.ne'
      simp only [hnzs, hnes, hnzt, hnet, hsz, htz, ↓reduceIte, mul_one, one_mul]
      rw [mul_inv_cancel₀ hqne, mul_one]

end SerialChain

end Percolation
