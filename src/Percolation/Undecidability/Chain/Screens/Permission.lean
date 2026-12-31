/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.Multiplier
public import Percolation.Network.Serial.ParallelStage

/-!
# Conditional hits with screen permissions

See `GUIDE.md` §10. The probability of the conditioning event dominates the no-hit mass.
The product law for probe states cancels every factor except the requested weak probe in a
parallel stage.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- An isolated probe cannot reach either specified end. -/
theorem not_hit_of_no_edges {I : Type*} (S : SerialStage I) (b : Bool) {k : I}
    (hk : ∀ e, Sum.inr (Sum.inl k) ∉ S.net.members e) (ω : Fin S.numEdges → Bool) :
    ω ∉ S.hitEvent b k := by
  intro h
  cases isolated_of_no_incident_edges S.net ω hk h

/-- An isolated probe misses with probability one. -/
theorem missProb_eq_one_of_no_edges (S : SerialStage (Fin 6)) {k : Fin 6}
    (hk : ∀ e, Sum.inr (Sum.inl k) ∉ S.net.members e) : S.missProb k = 1 := by
  rw [SerialStage.missProb, SerialStage.hitProb]
  have hempty : {ω | S.hitsEnd k ω} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ω hω => (stage_not_hitsEnd_of_not_mem S k hk ω).2.2 hω
  rw [hempty, bernProb_empty, sub_zero]

private theorem breakScreenPermProb_empty (C : SerialChain (Fin 6)) (s : Fin C.len) (side : Bool) :
    breakScreenPermProb C s side ∅ = breakNoScreensProb C s :=
  congrArg (bernProb (C.stages s).bias) (Set.ext (stagePerm_empty_iff (C.stages s) side))

/-- In a parallel stage the weak marginal is independent of the screen permission. -/
theorem isParallel_screenPerm_hit_eq (C : SerialChain (Fin 6)) {s : Fin C.len}
    (hP : (C.stages s).IsParallel) (hs : 0 < (C.stages s).breakNoHitsProb)
    (side : Bool) (T : Finset (Fin 2)) (j : Fin 4) (b : Bool) :
    bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
        ω ∈ (C.stages s).hitEvent b (weakProbe j)} / breakScreenPermProb C s side T =
      (C.stages s).stateWeight (weakProbe j) (some b) /
        ∑ o, (C.stages s).stateWeight (weakProbe j) o := by
  classical
  let S := C.stages s
  let P (i : Fin 6) (o : Option Bool) := ∀ sc : Fin 2, i = screenProbe sc →
    o ≠ some (!side) ∧ (sc ∉ T → o ≠ some side)
  let Q (i : Fin 6) (o : Option Bool) := P i o ∧ (i = weakProbe j → o = some b)
  have hp (ω) : stagePerm S side T ω ↔
      ω ∈ S.breakEvent ∧ ∀ i, P i (S.probeState ω i) := by
    refine and_congr_right fun hb => ?_
    have h (sc : Fin 2) := S.probeState_eq_some hb (screenProbe sc)
    constructor
    · intro he i sc hi
      subst i
      rw [ne_eq, h sc, ne_eq, h sc]
      cases side <;> exact he sc
    · intro he sc
      have hsc := he (screenProbe sc) sc rfl
      rw [ne_eq, h sc, ne_eq, h sc] at hsc
      cases side <;> exact hsc
  have hq (ω) : (stagePerm S side T ω ∧ ω ∈ S.hitEvent b (weakProbe j)) ↔
      ω ∈ S.breakEvent ∧ ∀ i, Q i (S.probeState ω i) := by
    rw [hp, and_assoc]
    refine and_congr_right fun hb => ?_
    rw [← S.probeState_eq_some hb]
    simp only [Q, forall_and, forall_eq]
  have hd : breakScreenPermProb C s side T = S.breakNoHitsProb *
      ∏ i, ∑ o, if P i o then S.stateWeight i o else 0 :=
    (congrArg (bernProb S.bias) (Set.ext hp)).trans (hP.bernProb_forall_probeState hs P)
  have hn : bernProb S.bias {ω | stagePerm S side T ω ∧ ω ∈ S.hitEvent b (weakProbe j)} =
      S.breakNoHitsProb * ∏ i, ∑ o, if Q i o then S.stateWeight i o else 0 :=
    (congrArg (bernProb S.bias) (Set.ext hq)).trans (hP.bernProb_forall_probeState hs Q)
  have hpj (o) : P (weakProbe j) o := fun sc h => (weakProbe_ne_screenProbe j sc h).elim
  have hrest : (∏ i ∈ univ.erase (weakProbe j), ∑ o, if Q i o then S.stateWeight i o else 0) =
      ∏ i ∈ univ.erase (weakProbe j), ∑ o, if P i o then S.stateWeight i o else 0 := by
    refine prod_congr rfl fun i hi => ?_
    simp only [Q, (mem_erase.mp hi).1, false_implies, and_true]
  rw [← mul_prod_erase _ _ (mem_univ (weakProbe j)), hrest, mul_left_comm] at hn
  rw [← mul_prod_erase _ _ (mem_univ (weakProbe j)), mul_left_comm] at hd
  have hpos : 0 < breakScreenPermProb C s side T := stagePerm_pos hs side T
  rw [hd] at hpos
  have hnz := (mul_ne_zero_iff.mp hpos.ne').2
  rw [hn, hd, mul_div_mul_right _ _ hnz]
  simp [Q, hpj, S]

/-- Oriented conditional rate under a permission, measured in units of `h`. -/
noncomputable def permRate (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (side : Bool) (T : Finset (Fin 2)) (i : Fin 4) (b : Bool) : ℝ :=
  bernProb (C.stages s).bias {ω | stagePerm (C.stages s) side T ω ∧
    ω ∈ (C.stages s).hitEvent b (weakProbe i)} / (breakScreenPermProb C s side T * h)

/-- Forbidding all screens recovers the neutral oriented rate. -/
theorem permRate_empty (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (side : Bool) (i : Fin 4) (b : Bool) :
    permRate C h s side ∅ i b = localOrientRate C h s i b := by
  rw [permRate, breakScreenPermProb_empty, localOrientRate]
  congr 2
  ext ω
  cases b <;> simp only [Set.mem_ofPred_eq, stagePerm_empty_iff, and_assoc,
    Bool.false_eq_true, ↓reduceIte]

/-- The conditional rate is nonnegative on positive-weight stages. -/
theorem permRate_nonneg (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    (i : Fin 4) (b : Bool) : 0 ≤ permRate C h s side T i b :=
  div_nonneg (bernProb_nonneg (C.stages s).isBias _)
    (mul_pos (stagePerm_pos hs side T) hh).le

/-- Harris bounds the conditional oriented rate by the unconditional hit rate. -/
theorem permRate_le (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb) (side : Bool) (T : Finset (Fin 2))
    (i : Fin 4) (b : Bool) : permRate C h s side T i b ≤ stageRateM C h s i := by
  let S := C.stages s
  have hc := bernCov_nonpos S.isBias (S.isUpperSet_hitsEnd (weakProbe i)).monotone_indicator_one
    (isLowerSet_stagePerm (C.stages s) side T).antitone_indicator_one
  rw [bernCov_indicator_one] at hc
  rw [permRate, ← div_div, stageRateM]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (stagePerm_pos hs side T)).2
    ((bernProb_mono S.isBias ?_).trans (sub_nonpos.mp hc))) hh.le
  rintro ω ⟨hp, hi⟩
  exact ⟨(S.hitsEnd_iff_break_hit_or_hit b _ ω).2 (.inl ⟨hp.1, hi⟩), hp⟩

/-- Cumulative right rate with the screens in `T` permitted on the right. -/
noncomputable def cumYScreenR (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (s : Fin C.len)
    (T : Finset (Fin 2)) : ℝ :=
  (∑ z ∈ univ.filter (s < ·), stageRateM C h z j) + permRate C h s true T j true

/-- Cumulative left rate with the screens in `T` permitted on the left. -/
noncomputable def cumXScreenL (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (t : Fin C.len)
    (T : Finset (Fin 2)) : ℝ :=
  (∑ z ∈ univ.filter (· < t), stageRateM C h z j) + permRate C h t false T j false

variable (C : SerialChain (Fin 6)) (h : ℝ)

/-- Screen-permitted increment `D_T(s, t) = λ_j - Y_j^R(s, T) - X_j^L(t, T)`. -/
noncomputable def screenIncD (j : Fin 4) (T : Finset (Fin 2)) (s t : Fin C.len) : ℝ :=
  chainLambda C h j - cumYScreenR C h j s T - cumXScreenL C h j t T

/-- Empty right permission gives the neutral right rate. -/
theorem cumYScreenR_empty (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (s : Fin C.len) :
    cumYScreenR C h j s ∅ = cumY C h j s := by
  rw [cumYScreenR, permRate_empty]; rfl

/-- Empty left permission gives the neutral left rate. -/
theorem cumXScreenL_empty (C : SerialChain (Fin 6)) (h : ℝ) (j : Fin 4) (t : Fin C.len) :
    cumXScreenL C h j t ∅ = cumX C h j t := by
  rw [cumXScreenL, permRate_empty]; rfl

end Percolation.BondChain.Screens
