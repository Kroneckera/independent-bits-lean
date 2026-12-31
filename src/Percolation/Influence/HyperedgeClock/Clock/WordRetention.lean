/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Clock.Survival
public import Percolation.Influence.HyperedgeClock.Ordinary.AgeDensity
public import Percolation.Tools.Probability.MarkedPoisson.Word

/-!
# What the first disclosure determines

The exposed subword uses a strict comparison, so ties remain hidden. Permuting atoms or
appending a suffix below the first threshold preserves qualification, the retained fractions
and the clock path through the observation age. See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} {m : ℕ}

/-- The subword strictly above the specified per-edge cutoffs. -/
noncomputable def wordAbove (T : E → ℝ) (w : List (E × ℝ)) : List (E × ℝ) :=
  w.filter fun p => decide (T p.1 < p.2)

/-- Ties are excluded from the disclosure. -/
@[simp] theorem mem_wordAbove {T : E → ℝ} {w : List (E × ℝ)} {p : E × ℝ} :
    p ∈ wordAbove T w ↔ p ∈ w ∧ T p.1 < p.2 := by simp [wordAbove]

/-- Disclosure commutes with permutations, up to a permutation of the exposed atoms. -/
theorem wordAbove_perm (T : E → ℝ) {w z : List (E × ℝ)} (h : w.Perm z) :
    (wordAbove T w).Perm (wordAbove T z) := h.filter _

/-- A suffix below the cutoffs is invisible. -/
theorem wordAbove_append_le (T : E → ℝ) (w z : List (E × ℝ)) (hz : ∀ p ∈ z, p.2 ≤ T p.1) :
    wordAbove T (w ++ z) = wordAbove T w := by
  have he : wordAbove T z = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp =>
    (hz p (mem_wordAbove.mp hp).1).not_gt (mem_wordAbove.mp hp).2
  rw [wordAbove, List.filter_append, ← wordAbove, ← wordAbove, he, List.append_nil]

variable [DecidableEq E]

/-- The occupation of a cut subword agrees with the indexed disclosure. -/
@[simp] theorem wordOccupied_wordAbove_ofFn (T : E → ℝ) (π : Fin m → E) (u : Fin m → ℝ) :
    wordOccupied (wordAbove T (List.ofFn fun k => (π k, u k))) =
      fun e => discOpen π u (T e) e := by
  funext e
  rw [Bool.eq_iff_iff, discOpen_eq_true]
  simp only [wordOccupied, decide_eq_true_eq, mem_wordAbove]
  constructor
  · rintro ⟨p, ⟨hp, ht⟩, rfl⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨k, rfl, ht⟩
  · rintro ⟨k, rfl, hk⟩
    exact ⟨_, ⟨List.mem_ofFn.mpr ⟨k, rfl⟩, hk⟩, rfl⟩

section Qualification

variable (G : Network V E) (eqv : Setoid V) (a b : V)

/-- Component test applied to a word that has already been cut to its visible atoms. -/
def visiblePass (w : List (E × ℝ)) (d : ℝ) (v : V) : Prop := by
  classical
  let P := eqv ⊔ G.conn (wordOccupied w)
  exact (P v a ∨ P v b) ∨ d ≤ (w.countP fun p => decide (∃ x ∈ G.members p.1, P v x) : ℝ)

/-- Reordering exposed atoms does not change the component test. -/
theorem visiblePass_perm {w z : List (E × ℝ)} (h : w.Perm z) (d : ℝ) (v : V) :
    visiblePass G eqv a b w d v ↔ visiblePass G eqv a b z d v := by
  unfold visiblePass
  rw [wordOccupied_perm h]
  simp only [List.countP_eq_length_filter, (h.filter _).length_eq]

/-- The component test on the cut word is the original mass-or-terminal test. -/
theorem visiblePass_ofFn (π : Fin m → E) (u : Fin m → ℝ) (t d : ℝ) (v : V) :
    visiblePass G eqv a b (wordAbove (fun _ => t) (List.ofFn fun k => (π k, u k))) d v ↔
      compPasses G eqv a b π u t d v := by
  classical
  unfold visiblePass
  rw [wordOccupied_wordAbove_ofFn]
  unfold compPasses compHasTerm compMass discPart
  dsimp only
  rw [wordAbove, List.countP_eq_length_filter, List.filter_filter,
    ← List.countP_eq_length_filter, List.countP_ofFn]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- Qualification expressed entirely on a marked word. -/
def wordIsQualified (w : List (E × ℝ)) (t d : ℝ) (e : E) : Prop :=
  let z := wordAbove (fun _ => t) w
  ∃ x ∈ G.members e, ∃ y ∈ G.members e, ¬(eqv ⊔ G.conn (wordOccupied z)) x y ∧
    visiblePass G eqv a b z d x ∧ visiblePass G eqv a b z d y

/-- The word test is exactly the ordinary qualification test. -/
@[simp] theorem wordIsQualified_ofFn (π : Fin m → E) (u : Fin m → ℝ) (t d : ℝ) (e : E) :
    wordIsQualified G eqv a b (List.ofFn fun k => (π k, u k)) t d e ↔
      isQualified G eqv a b π u t d e := by
  simp only [wordIsQualified, visiblePass_ofFn, isQualified]
  rw [wordOccupied_wordAbove_ofFn]
  rfl

/-- Qualification does not depend on the order of the atoms. -/
theorem wordIsQualified_perm {w z : List (E × ℝ)} (h : w.Perm z) (t d : ℝ) (e : E) :
    wordIsQualified G eqv a b w t d e ↔ wordIsQualified G eqv a b z t d e := by
  have hp := wordAbove_perm (fun _ => t) h
  simp only [wordIsQualified, visiblePass_perm G eqv a b hp]
  rw [wordOccupied_perm hp]

/-- Qualification does not depend on the initially hidden suffix. -/
theorem wordIsQualified_append_le (w z : List (E × ℝ)) {t : ℝ} (hz : ∀ p ∈ z, p.2 ≤ t)
    (d : ℝ) (e : E) :
    wordIsQualified G eqv a b (w ++ z) t d e ↔ wordIsQualified G eqv a b w t d e := by
  dsimp only [wordIsQualified]
  rw [wordAbove_append_le (fun _ => t) w z hz]

end Qualification

variable (G : Network V E) (a b : V) (eqv : Setoid V) (n L : ℝ) (c : Bool)

open scoped Classical in
/-- The first disclosure alone chooses the retained fraction. -/
theorem wordExposure_keep (w : List (E × ℝ)) (e : E) :
    (wordExposure G a b eqv n L c w).keep e =
      if wordIsQualified G eqv a b w (Real.exp (-L)) (stepThresh n L c) e then Real.exp (-L)
      else if c then Real.exp (-2 * L) else 0 := by
  induction w using List.ofFnRec with
  | _ m f =>
    have h := wordExposure_ofFn G a b eqv n L c (fun k => (f k).1) (fun k => (f k).2)
    rw [h, wordIsQualified_ofFn G eqv a b (fun k => (f k).1) (fun k => (f k).2)]
    rfl

/-- After both disclosures, the exposed occupancy is obtained by cutting at the chosen rates. -/
theorem wordExposure_opened (w : List (E × ℝ)) :
    (wordExposure G a b eqv n L c w).opened =
      wordOccupied (wordAbove (wordExposure G a b eqv n L c w).keep w) := by
  induction w using List.ofFnRec with
  | _ m f =>
    have h := wordExposure_ofFn G a b eqv n L c (fun k => (f k).1) (fun k => (f k).2)
    rw [h, wordOccupied_wordAbove_ofFn _ (fun k => (f k).1) (fun k => (f k).2)]
    rfl

/-- Permutation invariance of the retained fractions. -/
theorem wordExposure_keep_perm {w z : List (E × ℝ)} (h : w.Perm z) :
    (wordExposure G a b eqv n L c w).keep = (wordExposure G a b eqv n L c z).keep := by
  funext e
  rw [wordExposure_keep, wordExposure_keep, wordIsQualified_perm G eqv a b h]

/-- Appending atoms at or below the first cutoff cannot change the retention rule. -/
theorem wordExposure_keep_append_le (w z : List (E × ℝ)) (hz : ∀ p ∈ z, p.2 ≤ Real.exp (-L)) :
    (wordExposure G a b eqv n L c (w ++ z)).keep = (wordExposure G a b eqv n L c w).keep := by
  funext e
  rw [wordExposure_keep, wordExposure_keep, wordIsQualified_append_le G eqv a b w z hz]

/-- On the support of the placement law the ordinary exposure is valid, even for zero rates. -/
theorem stepExposure_valid (s : ClockState V E) (hL : 0 ≤ L) (π : Fin m → E) (u : Fin m → ℝ)
    (hπ : ∀ k, s.rate (π k) ≠ 0) : (stepExposure G a b s.eqv n L c π u).Valid s := by
  refine ⟨fun e => ⟨retFrac_nonneg G a b s.eqv n L c π u e,
    (retFrac_le_exp_neg G a b s.eqv n hL c π u e).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))⟩, ?_⟩
  intro e he
  rw [← Bool.not_eq_true, stepExposure_opened]
  rintro ⟨k, rfl, _⟩
  exact hπ k he

/-- Measurability of the final open configuration in both the age and the marks. -/
theorem measurable_stepExposure_opened (π : Fin m → E) :
    Measurable fun p : ℝ × (Fin m → ℝ) => (stepExposure G a b eqv n p.1 c π p.2).opened := by
  refine Measurable.of_eval fun e => measurable_to_bool ?_
  simp only [Set.preimage, Set.mem_singleton_iff, stepExposure_opened, measurableSet_setOfPred]
  exact Measurable.exists fun k => measurable_const.and (measurable_lt.comp
    ((measurable_retFrac G a b eqv n c π e).prodMk ((measurable_pi_apply k).comp measurable_snd)))

/-! ### The stopped clock as a function of the first disclosure -/

variable (j : PortLabel V E)

/-- Clock speed on a list, evaluated by the original indexed clock. -/
noncomputable def wordClockSpeed (w : List (E × ℝ)) : ℝ → ℝ :=
  List.ofFnRec (C := fun _ => ℝ → ℝ) (fun _ f =>
    clockSpeed G a b eqv j (fun k => (f k).1) (fun k => (f k).2)) w

/-- The word speed agrees with the indexed speed at every age. -/
@[simp] theorem wordClockSpeed_ofFn (π : Fin m → E) (u : Fin m → ℝ) :
    wordClockSpeed G a b eqv j (List.ofFn fun k => (π k, u k)) = clockSpeed G a b eqv j π u := by
  rw [wordClockSpeed, List.ofFnRec_ofFn]

/-- Survival on words integrates the same speed from the same offset. -/
noncomputable def wordClockSurv (w : List (E × ℝ)) (b₀ L : ℝ) : ℝ :=
  Real.exp (-(∫ l in Set.Ioo b₀ L, wordClockSpeed G a b eqv j w l) / hW)

/-- The word survival agrees with the indexed survival. -/
@[simp] theorem wordClockSurv_ofFn (π : Fin m → E) (u : Fin m → ℝ) (b₀ L : ℝ) :
    wordClockSurv G a b eqv j (List.ofFn fun k => (π k, u k)) b₀ L =
      clockSurv G a b eqv j π u b₀ L := by
  rw [wordClockSurv, wordClockSpeed_ofFn, clockSurv, clockCumul]

open scoped Classical in
private theorem wordClockSpeed_eq (w : List (E × ℝ)) (l : ℝ) :
    wordClockSpeed G a b eqv j w l = 4 * ∫ ξ in Set.Ioo (1 : ℝ) (5 / 4),
      let z := wordAbove (fun _ => ξ * Real.exp (-l)) w
      if visiblePass G eqv a b z (hThresh ^ 2 * Real.exp (2 * l)) j.portA ∧
         visiblePass G eqv a b z (hThresh ^ 2 * Real.exp (2 * l)) j.portB then (1 : ℝ) else 0 := by
  induction w using List.ofFnRec with
  | _ m f =>
    let π := fun k => (f k).1
    let u := fun k => (f k).2
    rw [wordClockSpeed_ofFn G a b eqv j π u, clockSpeed]
    refine congrArg (4 * ·) (setIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_)
    dsimp only
    rw [visiblePass_ofFn G eqv a b π u, visiblePass_ofFn G eqv a b π u]

/-- The speed path is invariant under a simultaneous permutation of the atoms and marks. -/
theorem wordClockSpeed_perm {w z : List (E × ℝ)} (h : w.Perm z) :
    wordClockSpeed G a b eqv j w = wordClockSpeed G a b eqv j z := by
  funext l
  rw [wordClockSpeed_eq, wordClockSpeed_eq]
  refine congrArg (4 * ·) (setIntegral_congr_fun measurableSet_Ioo fun ξ _ => ?_)
  dsimp only
  rw [visiblePass_perm G eqv a b (wordAbove_perm _ h),
    visiblePass_perm G eqv a b (wordAbove_perm _ h)]

/-- All speeds up through age `L` are known at the first disclosure at `L`. -/
theorem wordClockSpeed_append_le (w z : List (E × ℝ)) {l L : ℝ} (hl : l ≤ L)
    (hz : ∀ p ∈ z, p.2 ≤ Real.exp (-L)) :
    wordClockSpeed G a b eqv j (w ++ z) l = wordClockSpeed G a b eqv j w l := by
  rw [wordClockSpeed_eq, wordClockSpeed_eq]
  refine congrArg (4 * ·) (setIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_)
  have hle := (Real.exp_le_exp.mpr (neg_le_neg hl)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hξ.1.le)
  rw [wordAbove_append_le _ w z (fun p hp => (hz p hp).trans hle)]

/-- The survival path is invariant under permutation of the word. -/
theorem wordClockSurv_perm {w z : List (E × ℝ)} (h : w.Perm z) :
    wordClockSurv G a b eqv j w = wordClockSurv G a b eqv j z := by
  funext b₀ L
  rw [wordClockSurv, wordClockSurv, wordClockSpeed_perm G a b eqv j h]

/-- The survival weight is known at the first disclosure, before any further screening. -/
theorem wordClockSurv_append_le (w z : List (E × ℝ)) {b₀ L : ℝ}
    (hz : ∀ p ∈ z, p.2 ≤ Real.exp (-L)) :
    wordClockSurv G a b eqv j (w ++ z) b₀ L = wordClockSurv G a b eqv j w b₀ L := by
  unfold wordClockSurv
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ hl =>
    wordClockSpeed_append_le G a b eqv j w z hl.2.le hz]

end Percolation.Influence.HyperedgeClock
