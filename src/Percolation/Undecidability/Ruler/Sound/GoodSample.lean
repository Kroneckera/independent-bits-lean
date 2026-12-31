/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Ruler.Sound.Samples
public import Percolation.Undecidability.Ruler.Sound.BoxAgreement

/-!
# Reliable samples of the word graph

See `GUIDE.md` §10. Specify the properties of the sampled views and bound the failure
probability for a fixed index tuple, opponent assignment or output.
-/

@[expose] public section

open Finset Real

namespace Percolation.SiteRuler

open scoped Classical in
/-- Indices at the centre whose selected comparison with the opponent is a tie. -/
noncomputable def fiberSet {L : Type*} {t : Fin 18 → ℝ} {ce : ContactExperiment 18 L t}
    {n : ℕ} {z : ce.Env} (S : SampleTuple ce n z) (idx : Port18 → Fin n)
    (x : Port18) (R : Fin 3) : Finset (Fin n) :=
  univ.filter fun k =>
    selectSign (wordGraph ce z (Function.update (pickTuple S idx) (port18Equiv x)
      (S (port18Equiv x) k))) x R = 0

/-- In the singleton view the sampled port connects to the given output. -/
def singlePortHits {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (z : ce.Env) (l : L) (x : Port18)
    (w : Finset (Fin (ce.numSites z (port18Equiv x)))) : Prop :=
  (ce.viewObs z {port18Equiv x}
    (Function.update (fun _ => ∅) (port18Equiv x) w)).2 (.inl l) (.inr (port18Equiv x))

open scoped Classical in
/-- Sample indices at which a port hits a specified output. -/
noncomputable def hitSet {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    {n : ℕ} (z : ce.Env) (S : SampleTuple ce n z) (l : L) (x : Port18) : Finset (Fin n) :=
  univ.filter fun k => singlePortHits ce z l x (S (port18Equiv x) k)

/-- Simultaneous graph, agreement and frequency conditions on the word table. -/
def GoodSample {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (n : ℕ) (s w : ℝ) (z : ce.Env) (S : SampleTuple ce n z) : Prop :=
  (∀ idx : Port18 → Fin n,
    GoodGraph (wordGraph ce z (pickTuple S idx)) ∧
    (∀ X : Fin 3,
      (fullAgreeEvent (wordGraph ce z (pickTuple S idx)) ↔
        (oppMatchEvent (wordGraph ce z (pickTuple S idx)) X ∧
          ∀ x ∈ groupPorts X,
            selectSign (wordGraph ce z (pickTuple S idx)) x (opponents X).1 = 0)) ∧
      (fullAgreeEvent (wordGraph ce z (pickTuple S idx)) ↔
        (oppMatchEvent (wordGraph ce z (pickTuple S idx)) X ∧
          ∀ x ∈ groupPorts X,
            selectSign (wordGraph ce z (pickTuple S idx)) x (opponents X).2 = 0)))) ∧
  (∀ (idx : Port18 → Fin n) (x : Port18),
    oppMatchEvent (wordGraph ce z (pickTuple S idx)) x.1 →
      |((fiberSet S idx x (opponents x.1).1).card : ℝ) / (n : ℝ) - s| ≤ 2 * w ∧
      |((fiberSet S idx x (opponents x.1).2).card : ℝ) / (n : ℝ) - s| ≤ 2 * w)

/-- Additional accuracy conditions for the two distinguished output readings. -/
def GoodOutputSample {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (n : ℕ) (s w : ℝ) (l : L) (x₀ y₀ : Port18) (z : ce.Env) (S : SampleTuple ce n z) : Prop :=
  GoodSample ce n s w z S ∧
  |((hitSet ce z S l x₀).card : ℝ) / (n : ℝ) - condOutputHit ce l x₀ z| ≤ w ∧
  |((hitSet ce z S l y₀).card : ℝ) / (n : ℝ) - condOutputHit ce l y₀ z| ≤ w

open scoped Classical in
/-- Express a singleton output reading by the marginal law of its active word. -/
lemma condOutputHit_eq_sum {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (l : L) (x : Port18) (z : ce.Env) :
    condOutputHit ce l x z =
      ∑ u : Finset (Fin (ce.numSites z (port18Equiv x))),
        ce.activeWordProb z (port18Equiv x) u * (if singlePortHits ce z l x u then 1 else 0) := by
  have hobs : ∀ W : ActiveTuple ce z,
      ce.viewObs z {port18Equiv x} W =
      ce.viewObs z {port18Equiv x}
        (Function.update (fun _ => ∅) (port18Equiv x) (W (port18Equiv x))) := fun W => by
    unfold ContactExperiment.viewObs ContactExperiment.viewConfig
    congr 1; funext ⟨i, s⟩
    by_cases hi : i = port18Equiv x
    · subst hi; simp
    · simp [hi]
  unfold condOutputHit ContactExperiment.condPatternExp
  change ∑ W : ActiveTuple ce z, tupleProb ce z W *
      (if (ce.viewObs z {port18Equiv x} W).2 (.inl l) (.inr (port18Equiv x)) then 1 else 0) = _
  conv_lhs => rw [← sum_tupleProb_update_eq ce ht z (port18Equiv x)]
  have hinner : ∀ W : ActiveTuple ce z,
      (∑ u, ce.activeWordProb z (port18Equiv x) u *
        (if (ce.viewObs z {port18Equiv x} (Function.update W (port18Equiv x) u)).2
            (.inl l) (.inr (port18Equiv x)) then (1 : ℝ) else 0)) =
      ∑ u, ce.activeWordProb z (port18Equiv x) u * (if singlePortHits ce z l x u then 1 else 0) :=
    fun W => sum_congr rfl fun u _ => by
      rw [hobs (Function.update W (port18Equiv x) u), Function.update_self]; rfl
  simp_rw [hinner, ← sum_mul, sum_tupleProb ce ht z, one_mul]

/-- A conditional output reading lies in the unit interval. -/
lemma condOutputHit_mem_Icc {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (ht : ∀ i, 0 < t i) (l : L) (x : Port18) (z : ce.Env) :
    condOutputHit ce l x z ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [condOutputHit_eq_sum ce ht l x z]
  refine ⟨sum_nonneg fun u _ => mul_nonneg (ce.activeWordProb_nonneg z _ (ht _).le u)
    (by split_ifs <;> norm_num), ?_⟩
  calc _ ≤ ∑ u, ce.activeWordProb z (port18Equiv x) u * 1 :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
          (ce.activeWordProb_nonneg z _ (ht _).le u)
    _ = 1 := by simp [ce.sum_activeWordProb z _ (ht _)]

open scoped Classical in
/-- Extend an assignment of opponent indices by a fixed index on the centre group. -/
def extOppIdx {n : ℕ} (hn : 0 < n) {X : Fin 3}
    (idxO : {p : Port18 // p.1 ≠ X} → Fin n) : Port18 → Fin n :=
  fun p => if hp : p.1 ≠ X then idxO ⟨p, hp⟩ else ⟨0, hn⟩

/-- There are twelve ports outside a fixed group. -/
lemma card_oppPorts (X : Fin 3) : Fintype.card {p : Port18 // p.1 ≠ X} = 12 := by
  have h1 := Fintype.card_subtype_compl (fun p : Port18 => p.1 = X)
  have h2 : Fintype.card {p : Port18 // p.1 = X} = 6 := by
    rw [← card_groupPorts X, ← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun p : {p : Port18 // p.1 = X} =>
      (⟨p.val, mem_groupPorts.2 p.property⟩ : groupPorts X)) ⟨?_, ?_⟩
    · intro a b hab; exact Subtype.ext (congrArg (fun q : groupPorts X => q.val) hab)
    · rintro ⟨p, hp⟩; exact ⟨⟨p, mem_groupPorts.1 hp⟩, rfl⟩
  rw [card_port18, h2] at h1
  exact h1

/-- Graph and factorization conditions on a single assignment of sample indices. -/
def GoodTuple {L : Type*} {t : Fin 18 → ℝ} (ce : ContactExperiment 18 L t)
    (z : ce.Env) (W : ActiveTuple ce z) : Prop :=
  GoodGraph (wordGraph ce z W) ∧
  ∀ X : Fin 3,
    (fullAgreeEvent (wordGraph ce z W) ↔
      (oppMatchEvent (wordGraph ce z W) X ∧
        ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x (opponents X).1 = 0)) ∧
    (fullAgreeEvent (wordGraph ce z W) ↔
      (oppMatchEvent (wordGraph ce z W) X ∧
        ∀ x ∈ groupPorts X, selectSign (wordGraph ce z W) x (opponents X).2 = 0))

open scoped Classical in
/-- Bound the probability that a fixed assignment violates a graph condition. -/
lemma badSample_B1_one_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {n : ℕ} (idx : Port18 → Fin n) :
    sampExp ce n (fun z S => if GoodTuple ce z (pickTuple S idx) then 0 else 1) ≤
      (2 : ℝ) ^ 35 * √a := by
  have hp := h.params
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => hp.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  rw [sampExp_pickTuple ce htp idx (fun z W => if GoodTuple ce z W then 0 else 1)]
  have hpt : ∀ z W,
      (if GoodTuple ce z W then (0 : ℝ) else 1) ≤
      (if GoodGraph (wordGraph ce z W) then 0 else 1) +
      ∑ X : Fin 3,
        ((if fullAgreeEvent (wordGraph ce z W) ↔
            (oppMatchEvent (wordGraph ce z W) X ∧
              ∀ x ∈ groupPorts X,
                selectSign (wordGraph ce z W) x (opponents X).1 = 0) then (0 : ℝ) else 1) +
         (if fullAgreeEvent (wordGraph ce z W) ↔
            (oppMatchEvent (wordGraph ce z W) X ∧
              ∀ x ∈ groupPorts X,
                selectSign (wordGraph ce z W) x (opponents X).2 = 0) then (0 : ℝ) else 1)) :=
    fun z W => by
      have hnnG : (0 : ℝ) ≤ if GoodGraph (wordGraph ce z W) then 0 else 1 := by
        split_ifs <;> norm_num
      have hnnS : (0 : ℝ) ≤ ∑ X : Fin 3,
          ((if fullAgreeEvent (wordGraph ce z W) ↔
              (oppMatchEvent (wordGraph ce z W) X ∧
                ∀ x ∈ groupPorts X,
                  selectSign (wordGraph ce z W) x (opponents X).1 = 0) then (0 : ℝ) else 1) +
           (if fullAgreeEvent (wordGraph ce z W) ↔
              (oppMatchEvent (wordGraph ce z W) X ∧
                ∀ x ∈ groupPorts X,
                  selectSign (wordGraph ce z W) x (opponents X).2 = 0) then (0 : ℝ) else 1)) :=
        sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      by_cases hall : GoodTuple ce z W
      · rw [ite_eq_left hall]; linarith only [hnnG, hnnS]
      · rw [ite_eq_right hall]
        by_cases hG : GoodGraph (wordGraph ce z W)
        · have hex : ∃ X : Fin 3,
              ¬(fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X ∧
                  ∀ x ∈ groupPorts X,
                    selectSign (wordGraph ce z W) x (opponents X).1 = 0)) ∨
              ¬(fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X ∧
                  ∀ x ∈ groupPorts X,
                    selectSign (wordGraph ce z W) x (opponents X).2 = 0)) := by
            by_contra hno; push Not at hno; exact hall ⟨hG, hno⟩
          obtain ⟨X₀, hX₀⟩ := hex
          have hle := single_le_sum (f := fun X : Fin 3 =>
            (if fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X ∧
                  ∀ x ∈ groupPorts X,
                    selectSign (wordGraph ce z W) x (opponents X).1 = 0) then (0 : ℝ) else 1) +
             (if fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X ∧
                  ∀ x ∈ groupPorts X,
                    selectSign (wordGraph ce z W) x (opponents X).2 = 0) then (0 : ℝ) else 1))
            (fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
            (mem_univ X₀)
          have h1 : (1 : ℝ) ≤ (if fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X₀ ∧
                  ∀ x ∈ groupPorts X₀,
                    selectSign (wordGraph ce z W) x (opponents X₀).1 = 0) then (0 : ℝ) else 1) +
              (if fullAgreeEvent (wordGraph ce z W) ↔
                (oppMatchEvent (wordGraph ce z W) X₀ ∧
                  ∀ x ∈ groupPorts X₀,
                    selectSign (wordGraph ce z W) x (opponents X₀).2 = 0) then (0 : ℝ) else 1) := by
            rcases hX₀ with hf | hf <;> (rw [ite_eq_right hf]; split_ifs <;> norm_num)
          linarith only [hnnG, hle, h1]
        · rw [ite_eq_right hG]; linarith only [hnnS]
  have hstep := rulerExp_mono ce ht hpt
  rw [rulerExp_add, rulerExp_finset_sum] at hstep
  have hsum3 : (∑ X : Fin 3, rulerExp ce (fun z W =>
      (if fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X,
              selectSign (wordGraph ce z W) x (opponents X).1 = 0) then (0 : ℝ) else 1) +
       (if fullAgreeEvent (wordGraph ce z W) ↔
          (oppMatchEvent (wordGraph ce z W) X ∧
            ∀ x ∈ groupPorts X,
              selectSign (wordGraph ce z W) x (opponents X).2 = 0) then (0 : ℝ) else 1))) ≤
      6 * (2 : ℝ) ^ 32 * √a := by
    have hX : ∀ X : Fin 3, rulerExp ce (fun z W =>
        (if fullAgreeEvent (wordGraph ce z W) ↔
            (oppMatchEvent (wordGraph ce z W) X ∧
              ∀ x ∈ groupPorts X,
                selectSign (wordGraph ce z W) x (opponents X).1 = 0) then (0 : ℝ) else 1) +
         (if fullAgreeEvent (wordGraph ce z W) ↔
            (oppMatchEvent (wordGraph ce z W) X ∧
              ∀ x ∈ groupPorts X,
                selectSign (wordGraph ce z W) x (opponents X).2 = 0) then (0 : ℝ) else 1)) ≤
        2 * ((2 : ℝ) ^ 32 * √a) := fun X => by
      rw [rulerExp_add]
      have hb := ruler_box_agreement_le h X
      linarith only [hb.1, hb.2]
    calc _ ≤ ∑ _ : Fin 3, (2 * ((2 : ℝ) ^ 32 * √a)) := sum_le_sum fun X _ => hX X
      _ = 6 * (2 : ℝ) ^ 32 * √a := by simp [Finset.card_univ]; ring
  have hG1 : (2 : ℝ) ^ 24 * a ^ 3 ≤ √a := by
    have h1 := rulerParams_delta_le_a hp
    have h2 : a ≤ √a := by
      calc a = √a * √a := (Real.mul_self_sqrt hp.a_pos.le).symm
        _ ≤ √a * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 hp.a_lt_one.le)
            (Real.sqrt_nonneg a)
        _ = √a := mul_one _
    linarith only [h1, h2]
  have hG := (ruler_graph_forcing h).1
  have hcoef : (1 + 6 * (2 : ℝ) ^ 32 : ℝ) ≤ (2 : ℝ) ^ 35 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 32 := one_le_pow₀ (by norm_num)
    have h2 : (7 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    calc 1 + 6 * (2 : ℝ) ^ 32 ≤ (2 : ℝ) ^ 32 + 6 * (2 : ℝ) ^ 32 := add_le_add h1 le_rfl
      _ = 7 * (2 : ℝ) ^ 32 := by ring
      _ ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ 35 := by rw [← pow_add]
  have htot : rulerExp ce (fun z W => if GoodTuple ce z W then 0 else 1) ≤
      (1 + 6 * (2 : ℝ) ^ 32) * √a := by linarith only [hstep, hG, hG1, hsum3]
  exact htot.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg a))

open scoped Classical in
/-- Bound the exceptional probability for a fixed conditional tie estimate. -/
lemma badSample_B2a_one_le {L : Type*} {a s : ℝ}
    {ce : ContactExperiment 18 L (fun _ => a ^ 2)} (h : RulerHyp (s := s) ce)
    {n : ℕ} (hn : 0 < n) {w : ℝ} (hw0 : 0 < w)
    (x : Port18) (idxO : {p : Port18 // p.1 ≠ x.1} → Fin n) :
    sampExp ce n (fun z S =>
      if oppMatchEvent (wordGraph ce z (pickTuple S (extOppIdx hn idxO))) x.1 ∧
         (w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).1 - s| ∨
          w ≤ |tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x (opponents x.1).2 - s|)
      then 1 else 0) ≤ (2 : ℝ) ^ 40 * a / w ^ 2 := by
  have htp : ∀ _ : Fin 18, 0 < a ^ 2 := fun _ => h.params.t_pos
  have ht : ∀ _ : Fin 18, 0 ≤ a ^ 2 := fun _ => sq_nonneg a
  rw [sampExp_pickTuple ce htp (extOppIdx hn idxO) (fun z W =>
    if oppMatchEvent (wordGraph ce z W) x.1 ∧
       (w ≤ |tieProbAt ce z W x (opponents x.1).1 - s| ∨
        w ≤ |tieProbAt ce z W x (opponents x.1).2 - s|)
    then 1 else 0)]
  have hpt : ∀ z W,
      (if oppMatchEvent (wordGraph ce z W) x.1 ∧
          (w ≤ |tieProbAt ce z W x (opponents x.1).1 - s| ∨
           w ≤ |tieProbAt ce z W x (opponents x.1).2 - s|) then (1 : ℝ) else 0) ≤
      (1 / w ^ 2) * (if oppMatchEvent (wordGraph ce z W) x.1 then
        (tieProbAt ce z W x (opponents x.1).1 - s) ^ 2 +
          (tieProbAt ce z W x (opponents x.1).2 - s) ^ 2 else 0) := fun z W => by
    have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw0
    by_cases hc : oppMatchEvent (wordGraph ce z W) x.1 ∧
        (w ≤ |tieProbAt ce z W x (opponents x.1).1 - s| ∨
         w ≤ |tieProbAt ce z W x (opponents x.1).2 - s|)
    · rw [ite_eq_left hc, ite_eq_left hc.1, one_div, inv_mul_eq_div, le_div_iff₀ hw2, one_mul]
      rcases hc.2 with h1 | h2
      · have hsq : w ^ 2 ≤ (tieProbAt ce z W x (opponents x.1).1 - s) ^ 2 := by
          rw [← sq_abs (tieProbAt ce z W x (opponents x.1).1 - s)]
          exact pow_le_pow_left₀ hw0.le h1 2
        linarith only [hsq, sq_nonneg (tieProbAt ce z W x (opponents x.1).2 - s)]
      · have hsq : w ^ 2 ≤ (tieProbAt ce z W x (opponents x.1).2 - s) ^ 2 := by
          rw [← sq_abs (tieProbAt ce z W x (opponents x.1).2 - s)]
          exact pow_le_pow_left₀ hw0.le h2 2
        linarith only [hsq, sq_nonneg (tieProbAt ce z W x (opponents x.1).1 - s)]
    · rw [ite_eq_right hc]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · positivity
      · exact le_rfl
  refine (rulerExp_mono ce ht hpt).trans ?_
  rw [rulerExp_const_mul, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (ruler_tie_variance_le h x) (sq_nonneg w)

open scoped Classical in
/-- Bound the sampling deviation for a fixed opponent assignment. -/
lemma badSample_B2b_one_le {L : Type*} {t : Fin 18 → ℝ}
    (ce : ContactExperiment 18 L t) (htp : ∀ i, 0 < t i) {n : ℕ} (hn : 0 < n)
    {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1)
    (x : Port18) (R : Fin 3) (hRx : R ≠ x.1) (idxO : {p : Port18 // p.1 ≠ x.1} → Fin n) :
    sampExp ce n (fun z S =>
      if w ≤ |((fiberSet S (extOppIdx hn idxO) x R).card : ℝ) / (n : ℝ) -
          tieProbAt ce z (pickTuple S (extOppIdx hn idxO)) x R|
      then 1 else 0) ≤ 2 * Real.exp (-(n : ℝ) * w ^ 2 / 4) := by
  let b : (z : ce.Env) → SampleTuple ce n z →
      Finset (Fin (ce.numSites z (port18Equiv x))) → ℝ := fun z S u =>
    if selectSign (wordGraph ce z (Function.update (pickTuple S (extOppIdx hn idxO))
        (port18Equiv x) u)) x R = 0 then 1 else 0
  have hb_Icc : ∀ z S u, b z S u ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => by
    dsimp [b]; split_ifs <;> norm_num
  have hb_indep : ∀ z (S S' : SampleTuple ce n z), (∀ i ≠ port18Equiv x, S i = S' i) →
      ∀ u, b z S u = b z S' u := fun z S S' hSS u => by
    dsimp only [b]
    have hsel : selectSign (wordGraph ce z (Function.update (pickTuple S (extOppIdx hn idxO))
          (port18Equiv x) u)) x R =
        selectSign (wordGraph ce z (Function.update (pickTuple S' (extOppIdx hn idxO))
          (port18Equiv x) u)) x R := by
      refine selectSign_eq_of_eq ce z (by simp) fun p hp => ?_
      have hpx : port18Equiv p ≠ port18Equiv x :=
        port18Equiv.injective.ne fun he =>
          hRx ((mem_groupPorts.1 hp).symm.trans (congrArg Prod.fst he))
      simp only [Function.update, hpx, ↓reduceDIte, pickTuple, hSS (port18Equiv p) hpx]
    rw [hsel]
  have hch := sampExp_single_port_chernoff ce htp hn hw0 hw1 (port18Equiv x) b hb_Icc hb_indep
  refine le_of_eq_of_le ?_ hch
  congr 1; funext z S
  have hcard_eq : ((fiberSet S (extOppIdx hn idxO) x R).card : ℝ) =
      ∑ k : Fin n, b z S (S (port18Equiv x) k) := by
    unfold fiberSet
    rw [Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp [b]; split_ifs <;> simp
  rw [hcard_eq]; rfl

/-- Control the exponential sampling tail by a power of the scale. -/
lemma badSample_exp_tail_le {a s : ℝ} (hp : RulerParams a s) :
    let n : ℕ := ⌈a ^ (-(1 : ℝ) / 64)⌉₊
    let w : ℝ := a ^ ((1 : ℝ) / 512)
    Real.exp (-(n : ℝ) * w ^ 2 / 4) ≤ (2 : ℝ) ^ 224 * a ^ ((3 : ℝ) / 8) := by
  classical
  intro n w
  have ha_neg64_ge1 : (1 : ℝ) ≤ a ^ (-(1 : ℝ) / 64) := by
    rw [show -(1 : ℝ) / 64 = -((1 : ℝ) / 64) by ring, Real.rpow_neg hp.a_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp.a_pos _)).2
      (Real.rpow_le_one hp.a_pos.le hp.a_lt_one.le (by norm_num))
  have hn_pos : 0 < n := Nat.ceil_pos.2 (by linarith only [ha_neg64_ge1])
  have hn_ge : a ^ (-(1 : ℝ) / 64) ≤ (n : ℝ) := Nat.le_ceil _
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp.a_pos _
  have harg_pos : 0 < (n : ℝ) * w ^ 2 / 4 := by positivity
  have hnw : a ^ (-(3 : ℝ) / 256) ≤ (n : ℝ) * w ^ 2 := by
    have hw2 : w ^ 2 = a ^ ((1 : ℝ) / 256) := by
      dsimp [w]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp.a_pos.le]; congr 1; norm_num
    rw [hw2]
    calc a ^ (-(3 : ℝ) / 256) = a ^ (-(1 : ℝ) / 64) * a ^ ((1 : ℝ) / 256) := by
          rw [← Real.rpow_add hp.a_pos]; congr 1; norm_num
      _ ≤ (n : ℝ) * a ^ ((1 : ℝ) / 256) :=
          mul_le_mul_of_nonneg_right hn_ge (Real.rpow_nonneg hp.a_pos.le _)
  have hdiv : (32 : ℝ) / ((n : ℝ) * w ^ 2 / 4) ≤ (2 : ℝ) ^ 7 * a ^ ((3 : ℝ) / 256) := by
    have h128 : (32 : ℝ) / ((n : ℝ) * w ^ 2 / 4) = (2 : ℝ) ^ 7 / ((n : ℝ) * w ^ 2) := by
      norm_num; ring
    rw [h128, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 7 = (2 : ℝ) ^ 7 * (a ^ ((3 : ℝ) / 256) * a ^ (-(3 : ℝ) / 256)) := by
          rw [← Real.rpow_add hp.a_pos,
            show (3 : ℝ) / 256 + -(3 : ℝ) / 256 = 0 by norm_num, Real.rpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ 7 * (a ^ ((3 : ℝ) / 256) * ((n : ℝ) * w ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnw (Real.rpow_nonneg hp.a_pos.le _)) (by norm_num)
      _ = (2 : ℝ) ^ 7 * a ^ ((3 : ℝ) / 256) * ((n : ℝ) * w ^ 2) := by ring
  have h32 := exp_neg_le_div_pow harg_pos (m := 32) (by decide)
  rw [show -((n : ℝ) * w ^ 2 / 4) = -(n : ℝ) * w ^ 2 / 4 by ring] at h32
  calc Real.exp (-(n : ℝ) * w ^ 2 / 4)
      ≤ ((32 : ℝ) / ((n : ℝ) * w ^ 2 / 4)) ^ 32 := h32
    _ ≤ ((2 : ℝ) ^ 7 * a ^ ((3 : ℝ) / 256)) ^ 32 :=
        pow_le_pow_left₀ (by positivity) hdiv 32
    _ = (2 : ℝ) ^ 224 * a ^ ((3 : ℝ) / 8) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (a ^ _) 32, ← Real.rpow_mul hp.a_pos.le,
          show (7 * 32 : ℕ) = 224 by decide]
        congr 2; norm_num

end Percolation.SiteRuler
