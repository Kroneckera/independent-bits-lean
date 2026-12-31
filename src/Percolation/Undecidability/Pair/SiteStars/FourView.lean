/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.MergedView

/-!
# Four coupled configurations of one arm

We freeze the environment and the remaining sites. The two selected active words give four
configurations according to which words are present, and their mixture is the original law. See
`GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteStars

variable {m h lL lR N : ℕ} {T L : Type*}

/-- Reassemble a site configuration from remaining ports `σR` and site sets `WM, WH` on two
distinct ports `iM ≠ iH`. -/
def putTwo {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (_hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM)))
    (WH : Finset (Fin (ce.numSites z iH))) : ce.SiteIdx z → Bool
  | ⟨i, s⟩ =>
    if hM : i = iM then decide (s ∈ hM ▸ WM)
    else if hH : i = iH then decide (s ∈ hH ▸ WH)
    else σR ⟨⟨i, s⟩, hM, hH⟩

/-- The first restored word determines the sites at the first port. -/
lemma putTwo_iM {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH)))
    (s : Fin (ce.numSites z iM)) :
    putTwo z hne σR WM WH ⟨iM, s⟩ = decide (s ∈ WM) := by
  simp [putTwo]

/-- The second restored word determines the sites at the second port. -/
lemma putTwo_iH {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH)))
    (s : Fin (ce.numSites z iH)) :
    putTwo z hne σR WM WH ⟨iH, s⟩ = decide (s ∈ WH) := by
  simp [putTwo, hne.symm]

/-- Restoring the two words leaves every other site unchanged. -/
lemma putTwo_other {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH)))
    (i : Fin m) (s : Fin (ce.numSites z i)) (hM : i ≠ iM) (hH : i ≠ iH) :
    putTwo z hne σR WM WH ⟨i, s⟩ = σR ⟨⟨i, s⟩, hM, hH⟩ := by
  simp [putTwo, hM, hH]

/-- The first restored guard is on exactly for a nonempty first word. -/
lemma obs_guard_putTwo_iM {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH))) :
    (ce.obs z (putTwo z hne σR WM WH)).fst iM = decide WM.Nonempty := by
  simp only [ContactExperiment.obs, putTwo_iM, decide_eq_true_eq]
  exact decide_eq_decide.2 Iff.rfl

/-- The second restored guard is on exactly for a nonempty second word. -/
lemma obs_guard_putTwo_iH {t : Fin m → ℝ} {ce : ContactExperiment m L t} (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH)
    (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH))) :
    (ce.obs z (putTwo z hne σR WM WH)).fst iH = decide WH.Nonempty := by
  simp only [ContactExperiment.obs, putTwo_iH, decide_eq_true_eq]
  exact decide_eq_decide.2 Iff.rfl

/-- Four-view coupled expectation over `(z, σR, WM, WH)` with independent active words `WM, WH`
on ports `iM, iH`. -/
noncomputable def fourViewExp {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (iM iH : Fin m)
    (F : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ) : ℝ :=
  ce.envExp fun z =>
    bernExp (fun u : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} => ce.siteBias z u.val) fun σR =>
      ∑ WM : Finset (Fin (ce.numSites z iM)),
        lawExp (fun WH => ce.activeWordProb z iM WM * ce.activeWordProb z iH WH) (F z σR WM)

/-- Monotonicity on the support of both active words. -/
lemma fourViewExp_mono {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (htM : 0 ≤ t iM) (htH : 0 ≤ t iH)
    {F G : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ}
    (hFG : ∀ z σR WM WH, WM.Nonempty → WH.Nonempty → F z σR WM WH ≤ G z σR WM WH) :
    fourViewExp ce iM iH F ≤ fourViewExp ce iM iH G := by
  unfold fourViewExp
  simp only [lawExp_apply]
  refine ce.envExp_mono fun z => bernExp_mono (fun u => ce.isBias_siteBias z u.val) fun σR =>
    sum_le_sum fun WM _ => sum_le_sum fun WH _ => ?_
  by_cases hM : WM.Nonempty
  · by_cases hH : WH.Nonempty
    · exact mul_le_mul_of_nonneg_left (hFG z σR WM WH hM hH)
        (mul_nonneg (ce.activeWordProb_nonneg z iM htM WM) (ce.activeWordProb_nonneg z iH htH WH))
    · simp [ContactExperiment.activeWordProb, hH]
  · simp [ContactExperiment.activeWordProb, hM]

/-- Only values on nonempty active words affect the coupled expectation. -/
lemma fourViewExp_congr {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m}
    {F G : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ}
    (hFG : ∀ z σR WM WH, WM.Nonempty → WH.Nonempty → F z σR WM WH = G z σR WM WH) :
    fourViewExp ce iM iH F = fourViewExp ce iM iH G := by
  unfold fourViewExp
  simp only [lawExp_apply]
  refine congrArg ce.envExp (funext fun z => bernExp_congr _ fun σR =>
    sum_congr rfl fun WM _ => sum_congr rfl fun WH _ => ?_)
  by_cases hM : WM.Nonempty
  · by_cases hH : WH.Nonempty
    · rw [hFG z σR WM WH hM hH]
    · simp [ContactExperiment.activeWordProb, hH]
  · simp [ContactExperiment.activeWordProb, hM]

/-- The four-view expectation preserves addition. -/
lemma fourViewExp_add {t : Fin m → ℝ} (ce : ContactExperiment m L t) {iM iH : Fin m}
    (F G : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ) :
    fourViewExp ce iM iH (fun z σR WM WH => F z σR WM WH + G z σR WM WH) =
      fourViewExp ce iM iH F + fourViewExp ce iM iH G := by
  unfold fourViewExp
  rw [← ce.envExp_add]
  refine congrArg ce.envExp (funext fun z => ?_)
  rw [← bernExp_add]
  refine bernExp_congr _ fun σR => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun WM _ => map_add (lawExp _) _ _

/-- The four-view expectation preserves subtraction. -/
lemma fourViewExp_sub {t : Fin m → ℝ} (ce : ContactExperiment m L t) {iM iH : Fin m}
    (F G : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ) :
    fourViewExp ce iM iH (fun z σR WM WH => F z σR WM WH - G z σR WM WH) =
      fourViewExp ce iM iH F - fourViewExp ce iM iH G := by
  unfold fourViewExp
  rw [← ce.envExp_sub]
  refine congrArg ce.envExp (funext fun z => ?_)
  rw [← bernExp_sub]
  refine bernExp_congr _ fun σR => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun WM _ => map_sub (lawExp _) _ _

/-- The coupled expectation of zero vanishes. -/
lemma fourViewExp_zero {t : Fin m → ℝ} (ce : ContactExperiment m L t) (iM iH : Fin m) :
    fourViewExp ce iM iH (fun _ _ _ _ => (0 : ℝ)) = 0 := by
  unfold fourViewExp
  simp only [lawExp_apply, mul_zero, sum_const_zero, bernExp_const, ContactExperiment.envExp_const]

/-- Nonnegativity on active words implies a nonnegative expectation. -/
lemma fourViewExp_nonneg {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (htM : 0 ≤ t iM) (htH : 0 ≤ t iH)
    {F : (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ}
    (hF : ∀ z σR WM WH, WM.Nonempty → WH.Nonempty → 0 ≤ F z σR WM WH) :
    0 ≤ fourViewExp ce iM iH F :=
  (fourViewExp_zero ce iM iH).ge.trans (fourViewExp_mono ce htM htH hF)

/-- The contact expectation preserves addition of observables. -/
lemma ce_exp_add {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (f g : PortObs m L → ℝ) :
    ce.exp (fun y => f y + g y) = ce.exp f + ce.exp g := by
  unfold ContactExperiment.exp ContactExperiment.condExp
  rw [← ce.envExp_add]
  exact congrArg ce.envExp (funext fun z => bernExp_add ..)

/-- The contact expectation preserves differences of observables. -/
lemma ce_exp_sub {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (f g : PortObs m L → ℝ) :
    ce.exp (fun y => f y - g y) = ce.exp f - ce.exp g := by
  unfold ContactExperiment.exp ContactExperiment.condExp
  rw [← ce.envExp_sub]
  exact congrArg ce.envExp (funext fun z => bernExp_sub ..)

/-- The four-view expectation commutes with finite sums. -/
lemma fourViewExp_sum {ι : Type*} {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (s : Finset ι)
    (F : ι → (z : ce.Env) → ({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) →
      Finset (Fin (ce.numSites z iM)) → Finset (Fin (ce.numSites z iH)) → ℝ) :
    fourViewExp ce iM iH (fun z σR WM WH => ∑ a ∈ s, F a z σR WM WH) =
      ∑ a ∈ s, fourViewExp ce iM iH (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, fourViewExp_zero]
  | insert a s ha ih => simp only [sum_insert ha, fourViewExp_add, ih]

/-- Weight factorization of `putTwo z hne σR WM WH` into rest-sites and port-`iM`/`iH` words. -/
private lemma bernWeight_putTwo {t : Fin m → ℝ} (ce : ContactExperiment m L t) (z : ce.Env)
    {iM iH : Fin m} (hne : iM ≠ iH) (σR : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool)
    (WM : Finset (Fin (ce.numSites z iM))) (WH : Finset (Fin (ce.numSites z iH))) :
    bernWeight (ce.siteBias z) (putTwo z hne σR WM WH) =
      bernWeight (fun u : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} => ce.siteBias z u.val) σR *
        ce.wordWeight z iM WM * ce.wordWeight z iH WH := by
  rw [bernWeight]
  have hsplit1 := (Fintype.prod_subtype_mul_prod_subtype
    (fun u : ce.SiteIdx z => u.fst ≠ iM ∧ u.fst ≠ iH)
    (fun u => if putTwo z hne σR WM WH u = true
      then ce.siteBias z u else 1 - ce.siteBias z u)).symm
  rw [hsplit1]
  have hrest : (∏ u : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH},
      if putTwo z hne σR WM WH u.val = true then ce.siteBias z u.val else 1 - ce.siteBias z u.val) =
      bernWeight (fun u : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} =>
        ce.siteBias z u.val) σR :=
    prod_congr rfl fun ⟨⟨i, s⟩, hM, hH⟩ _ => by rw [putTwo_other z hne σR WM WH i s hM hH]
  rw [hrest, mul_assoc]
  congr 1
  let eqvMH : (Fin (ce.numSites z iM) ⊕ Fin (ce.numSites z iH)) ≃
      {u : ce.SiteIdx z // ¬(u.fst ≠ iM ∧ u.fst ≠ iH)} :=
    { toFun := Sum.elim (fun s => ⟨⟨iM, s⟩, by simp⟩) (fun s => ⟨⟨iH, s⟩, by simp⟩)
      invFun := fun ⟨⟨i, s⟩, hi⟩ =>
        if hM : i = iM then .inl (hM ▸ s)
        else .inr ((by push Not at hi; exact hi hM) ▸ s)
      left_inv := fun x => by rcases x with s | s <;> simp [hne.symm]
      right_inv := fun ⟨⟨i, s⟩, hi⟩ => by
        by_cases hM : i = iM
        · subst hM; simp
        · have hH : i = iH := by push Not at hi; exact hi hM
          subst hH; simp [hM] }
  rw [← Fintype.prod_equiv eqvMH _ _ (fun _ => rfl), Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun s _ => ?_
    simp [eqvMH, putTwo_iM, ContactExperiment.siteBias]
  · refine prod_congr rfl fun s _ => ?_
    simp [eqvMH, putTwo_iH, ContactExperiment.siteBias]

/-- Exact four-view decomposition of any expectation in `ce` along two distinct ports `iM ≠ iH`. -/
lemma ce_envExp_bernExp_eq_fourView {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) (htM : 0 < t iM) (htH : 0 < t iH)
    (g : (z : ce.Env) → (ce.SiteIdx z → Bool) → ℝ) :
    ce.envExp (fun z => bernExp (ce.siteBias z) (g z)) =
      (1 - t iM) * (1 - t iH) * fourViewExp ce iM iH (fun z σR _ _ => g z (putTwo z hne σR ∅ ∅)) +
      t iM * (1 - t iH) * fourViewExp ce iM iH (fun z σR WM _ => g z (putTwo z hne σR WM ∅)) +
      (1 - t iM) * t iH * fourViewExp ce iM iH (fun z σR _ WH => g z (putTwo z hne σR ∅ WH)) +
      t iM * t iH * fourViewExp ce iM iH (fun z σR WM WH => g z (putTwo z hne σR WM WH)) := by
  unfold fourViewExp
  simp only [lawExp_apply]
  simp only [← ce.envExp_const_mul, ← ce.envExp_add]
  refine congrArg ce.envExp (funext fun z => ?_)
  set restP : {u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → ℝ := fun u => ce.siteBias z u.val
  simp only [← bernExp_const_mul, ← bernExp_add]
  let eqv : (({u : ce.SiteIdx z // u.fst ≠ iM ∧ u.fst ≠ iH} → Bool) ×
        (Finset (Fin (ce.numSites z iM)) × Finset (Fin (ce.numSites z iH)))) ≃
      (ce.SiteIdx z → Bool) :=
    { toFun := fun ⟨σR, WM, WH⟩ => putTwo z hne σR WM WH
      invFun := fun σ =>
        (fun u => σ u.val,
          univ.filter (fun s => σ ⟨iM, s⟩ = true),
          univ.filter (fun s => σ ⟨iH, s⟩ = true))
      left_inv := fun ⟨σR, WM, WH⟩ => by
        refine Prod.ext (funext fun ⟨⟨i, s⟩, hM, hH⟩ => putTwo_other z hne σR WM WH i s hM hH)
          (Prod.ext ?_ ?_)
        · ext s; simp [putTwo_iM]
        · ext s; simp [putTwo_iH]
      right_inv := fun σ => funext fun ⟨i, s⟩ => by
        by_cases hM : i = iM
        · subst hM; simp [putTwo_iM]
        · by_cases hH : i = iH
          · subst hH; simp [putTwo_iH]
          · exact putTwo_other z hne _ _ _ i s hM hH }
  have hwt := bernWeight_putTwo ce z hne
  rw [bernExp, ← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  rw [bernExp]
  refine sum_congr rfl fun σR _ => ?_
  rw [Fintype.sum_prod_type]
  have hsumM := ce.sum_activeWordProb z iM htM
  have hsumH := ce.sum_activeWordProb z iH htH
  have hsplitW : ∀ (i : Fin m) (ht : 0 < t i) (f : Finset (Fin (ce.numSites z i)) → ℝ),
      ∑ W : Finset (Fin (ce.numSites z i)), ce.wordWeight z i W * f W =
        (1 - t i) * f ∅ + t i * ∑ W, ce.activeWordProb z i W * f W := fun i ht f => by
    rw [← sum_filter_add_sum_filter_not univ Finset.Nonempty]
    have h1 : ∑ W ∈ univ.filter (fun W : Finset (Fin (ce.numSites z i)) => ¬W.Nonempty),
        ce.wordWeight z i W * f W = (1 - t i) * f ∅ := by
      simp only [not_nonempty_iff_eq_empty, filter_eq', mem_univ, ite_true, sum_singleton,
        ContactExperiment.wordWeight_empty]
    have h2 : ∑ W ∈ univ.filter Finset.Nonempty, ce.wordWeight z i W * f W =
        t i * ∑ W, ce.activeWordProb z i W * f W := by
      rw [mul_sum, ← sum_filter_add_sum_filter_not univ Finset.Nonempty]
      have h0 : ∑ W ∈ univ.filter (fun W : Finset (Fin (ce.numSites z i)) => ¬W.Nonempty),
          t i * (ce.activeWordProb z i W * f W) = 0 :=
        sum_eq_zero fun W hW => by
          have hn : ¬W.Nonempty := (mem_filter.1 hW).2
          simp [ContactExperiment.activeWordProb, hn]
      rw [h0, add_zero]
      refine sum_congr rfl fun W hW => ?_
      have hn : W.Nonempty := (mem_filter.1 hW).2
      simp only [ContactExperiment.activeWordProb, ite_eq_left hn]
      field_simp [ht.ne']
    rw [h1, h2, add_comm]
  have hLHS : ∑ WM, ∑ WH, bernWeight (ce.siteBias z) (eqv (σR, WM, WH)) * g z (eqv (σR, WM, WH)) =
      bernWeight restP σR *
        ((1 - t iM) * (1 - t iH) * g z (putTwo z hne σR ∅ ∅) +
         t iM * (1 - t iH) * (∑ WM, ce.activeWordProb z iM WM * g z (putTwo z hne σR WM ∅)) +
         (1 - t iM) * t iH * (∑ WH, ce.activeWordProb z iH WH * g z (putTwo z hne σR ∅ WH)) +
         t iM * t iH * (∑ WM, ∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
           g z (putTwo z hne σR WM WH))) := by
    have h1 : ∀ WM, ∑ WH, bernWeight (ce.siteBias z) (eqv (σR, WM, WH)) * g z (eqv (σR, WM, WH)) =
        bernWeight restP σR * (ce.wordWeight z iM WM *
          ((1 - t iH) * g z (putTwo z hne σR WM ∅) +
            t iH * ∑ WH, ce.activeWordProb z iH WH * g z (putTwo z hne σR WM WH))) := fun WM => by
      have he1 : ∀ WH, bernWeight (ce.siteBias z) (eqv (σR, WM, WH)) * g z (eqv (σR, WM, WH)) =
          bernWeight restP σR * (ce.wordWeight z iM WM *
            (ce.wordWeight z iH WH * g z (putTwo z hne σR WM WH))) := fun WH => by
        dsimp only [eqv, Equiv.coe_fn_mk]; rw [hwt]; ring
      simp_rw [he1, ← mul_sum, hsplitW iH htH]
    simp_rw [h1, ← mul_sum]
    congr 1
    rw [hsplitW iM htM]
    simp only [mul_add, sum_add_distrib]
    have h2 : ∑ WM, ce.activeWordProb z iM WM * ((1 - t iH) * g z (putTwo z hne σR WM ∅)) =
        (1 - t iH) * ∑ WM, ce.activeWordProb z iM WM * g z (putTwo z hne σR WM ∅) := by
      rw [mul_sum]; refine sum_congr rfl fun WM _ => by ring
    have h4 : ∑ WM, ce.activeWordProb z iM WM *
        (t iH * ∑ WH, ce.activeWordProb z iH WH * g z (putTwo z hne σR WM WH)) =
        t iH * ∑ WM, ∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
          g z (putTwo z hne σR WM WH) := by
      rw [mul_sum]
      refine sum_congr rfl fun WM _ => ?_
      rw [mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun WH _ => by ring
    rw [h2, h4]; ring
  rw [hLHS]
  congr 1
  have r00 : ∑ WM, ∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
      g z (putTwo z hne σR ∅ ∅) = g z (putTwo z hne σR ∅ ∅) := by
    simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hsumM, hsumH, one_mul]
  have r10 : ∑ WM, ∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
      g z (putTwo z hne σR WM ∅) =
      ∑ WM, ce.activeWordProb z iM WM * g z (putTwo z hne σR WM ∅) := by
    refine sum_congr rfl fun WM _ => ?_
    rw [show (∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
        g z (putTwo z hne σR WM ∅)) =
        (∑ WH, ce.activeWordProb z iH WH) *
          (ce.activeWordProb z iM WM * g z (putTwo z hne σR WM ∅)) by
      rw [sum_mul]; refine sum_congr rfl fun WH _ => by ring, hsumH, one_mul]
  have r01 : ∑ WM, ∑ WH, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
      g z (putTwo z hne σR ∅ WH) =
      ∑ WH, ce.activeWordProb z iH WH * g z (putTwo z hne σR ∅ WH) := by
    rw [sum_comm]
    refine sum_congr rfl fun WH _ => ?_
    rw [show (∑ WM, ce.activeWordProb z iM WM * ce.activeWordProb z iH WH *
        g z (putTwo z hne σR ∅ WH)) =
        (∑ WM, ce.activeWordProb z iM WM) *
          (ce.activeWordProb z iH WH * g z (putTwo z hne σR ∅ WH)) by
      rw [sum_mul]; refine sum_congr rfl fun WM _ => by ring, hsumM, one_mul]
  rw [r00, r10, r01]

open Classical in
/-- Exact factorization for muting a subset `mutSet` of half-ports in a contact experiment. -/
lemma bernExp_muteSet_factor {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    (z : ce.Env) (mutSet : Finset (Fin m)) (g : (ce.SiteIdx z → Bool) → ℝ) :
    (∏ i ∈ mutSet, (1 - t i)) *
        bernExp (ce.siteBias z) (fun σ => g (fun u => if u.fst ∈ mutSet then false else σ u)) =
      bernExp (ce.siteBias z) (fun σ =>
        if ∀ i ∈ mutSet, (ce.obs z σ).fst i = false then g σ else 0) := by
  let eqv : (ce.SiteIdx z → Bool) ≃
      ({u : ce.SiteIdx z // u.fst ∈ mutSet} → Bool) ×
        ({u : ce.SiteIdx z // u.fst ∉ mutSet} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun u : ce.SiteIdx z => u.fst ∈ mutSet) (fun _ => Bool)
  let pIn : {u : ce.SiteIdx z // u.fst ∈ mutSet} → ℝ := fun u => ce.siteBias z u.val
  let pOut : {u : ce.SiteIdx z // u.fst ∉ mutSet} → ℝ := fun u => ce.siteBias z u.val
  have hwt : ∀ σIn σOut,
      bernWeight (ce.siteBias z) (eqv.symm (σIn, σOut)) =
        bernWeight pIn σIn * bernWeight pOut σOut := fun σIn σOut => by
    rw [bernWeight, bernWeight, bernWeight,
      ← Fintype.prod_subtype_mul_prod_subtype (fun u : ce.SiteIdx z => u.fst ∈ mutSet)]
    congr 1
    · refine prod_congr rfl fun u _ => by
        simp [eqv, Equiv.piEquivPiSubtypeProd_symm_apply, u.property, pIn]
    · refine prod_congr rfl fun u _ => by
        simp [eqv, Equiv.piEquivPiSubtypeProd_symm_apply, u.property, pOut]
  have hprod_off : bernWeight pIn (fun _ => false) = ∏ i ∈ mutSet, (1 - t i) := by
    rw [bernWeight]
    simp only [Bool.false_eq_true, ↓reduceIte, pIn, ContactExperiment.siteBias]
    let eqvIn : (Σ i : mutSet, Fin (ce.numSites z i.val)) ≃ {u : ce.SiteIdx z // u.fst ∈ mutSet} :=
      { toFun := fun ⟨⟨i, hi⟩, s⟩ => ⟨⟨i, s⟩, hi⟩
        invFun := fun ⟨⟨i, s⟩, hi⟩ => ⟨⟨i, hi⟩, s⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.prod_equiv eqvIn _ _ (fun _ => rfl), Fintype.prod_sigma]
    rw [← prod_coe_sort mutSet]
    exact prod_congr rfl fun i _ => ce.prod_one_sub_siteP z i.val
  have hmute_eq : ∀ σIn σOut,
      (fun u => if u.fst ∈ mutSet then false else eqv.symm (σIn, σOut) u) =
        eqv.symm (fun _ => false, σOut) := fun σIn σOut => funext fun u => by
    by_cases hu : u.fst ∈ mutSet
    · simp [hu, eqv, Equiv.piEquivPiSubtypeProd_symm_apply]
    · simp [hu, eqv, Equiv.piEquivPiSubtypeProd_symm_apply]
  have hcond_iff : ∀ σIn σOut,
      (∀ i ∈ mutSet, (ce.obs z (eqv.symm (σIn, σOut))).fst i = false) ↔
        σIn = fun _ => false := fun σIn σOut => by
    constructor
    · intro hall
      funext ⟨⟨i, s⟩, hi⟩
      have h1 := hall i hi
      simp only [ContactExperiment.obs, decide_eq_false_iff_not, not_exists] at h1
      have h2 := h1 s
      simp only [eqv, Equiv.piEquivPiSubtypeProd_symm_apply, hi, ↓reduceDIte] at h2
      exact Bool.eq_false_iff.2 h2
    · intro hEq i hi
      subst hEq
      simp only [ContactExperiment.obs, decide_eq_false_iff_not, not_exists]
      intro s
      simp [eqv, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  -- Compute LHS and RHS via `eqv.symm`
  rw [bernExp, bernExp, ← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_comm]
  have hL : (∏ i ∈ mutSet, (1 - t i)) *
        ∑ σOut, ∑ σIn, bernWeight (ce.siteBias z) (eqv.symm (σIn, σOut)) *
          g (fun u => if u.fst ∈ mutSet then false else eqv.symm (σIn, σOut) u) =
      (∏ i ∈ mutSet, (1 - t i)) *
        ∑ σOut, bernWeight pOut σOut * g (eqv.symm (fun _ => false, σOut)) := by
    congr 1
    refine sum_congr rfl fun σOut _ => ?_
    simp_rw [hwt, hmute_eq, mul_assoc, ← sum_mul, sum_bernWeight, one_mul]
  rw [hL, mul_sum]
  symm
  rw [sum_eq_single (fun _ => false)]
  · refine sum_congr rfl fun σOut _ => ?_
    rw [hwt, hprod_off, ite_eq_left ((hcond_iff (fun _ => false) σOut).2 rfl)]
    ring
  · intro σIn _ hne
    refine sum_eq_zero fun σOut _ => ?_
    rw [ite_eq_right (fun h => hne ((hcond_iff σIn σOut).1 h)), mul_zero]
  · intro h; exact absurd (mem_univ _) h

open Classical in
/-- Extract the `10`-view miss probability bound on port `iM` from an unconditional active-miss
bound in `ce`. -/
lemma fourViewExp_miss_M_le {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) (htM : 0 < t iM) (htH : 0 < t iH)
    (htM1 : t iM ≤ 1) (htH1 : t iH ≤ 1) (l : L) {B : ℝ}
    (hce : ce.exp (fun o => if o.fst iM = true ∧ ¬o.snd (.inr iM) (.inl l) then 1 else 0) ≤ B) :
    t iM * (1 - t iH) * fourViewExp ce iM iH (fun z σR WM _ =>
      if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl l) then 1 else 0) ≤ B := by
  have hdec := ce_envExp_bernExp_eq_fourView ce hne htM htH
    (fun z σ => if (ce.obs z σ).fst iM = true ∧ ¬(ce.obs z σ).snd (.inr iM) (.inl l)
      then (1 : ℝ) else 0)
  have h10 : fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).fst iM = true ∧
          ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0) =
      fourViewExp ce iM iH (fun z σR WM _ =>
        if ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iM) (.inl l) then 1 else 0) :=
    fourViewExp_congr ce fun z σR WM _ hWM _ => by simp [obs_guard_putTwo_iM, hWM]
  have hnn00 : 0 ≤ (1 - t iM) * (1 - t iH) * fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).fst iM = true ∧
          ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 htM1) (sub_nonneg.2 htH1))
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  have hnn01 : 0 ≤ (1 - t iM) * t iH * fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).fst iM = true ∧
          ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 htM1) htH.le)
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  have hnn11 : 0 ≤ t iM * t iH * fourViewExp ce iM iH (fun z σR WM WH =>
      if (ce.obs z (putTwo z hne σR WM WH)).fst iM = true ∧
          ¬(ce.obs z (putTwo z hne σR WM WH)).snd (.inr iM) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg htM.le htH.le)
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  change ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => _) ≤ B at hce
  rw [hdec, h10] at hce
  linarith only [hce, hnn00, hnn01, hnn11]

open Classical in
/-- Extract the `01`-view miss probability bound on port `iH` from an unconditional active-miss
bound in `ce`. -/
lemma fourViewExp_miss_H_le {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {iM iH : Fin m} (hne : iM ≠ iH) (htM : 0 < t iM) (htH : 0 < t iH)
    (htM1 : t iM ≤ 1) (htH1 : t iH ≤ 1) (l : L) {B : ℝ}
    (hce : ce.exp (fun o => if o.fst iH = true ∧ ¬o.snd (.inr iH) (.inl l) then 1 else 0) ≤ B) :
    (1 - t iM) * t iH * fourViewExp ce iM iH (fun z σR _ WH =>
      if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl l) then 1 else 0) ≤ B := by
  have hdec := ce_envExp_bernExp_eq_fourView ce hne htM htH
    (fun z σ => if (ce.obs z σ).fst iH = true ∧ ¬(ce.obs z σ).snd (.inr iH) (.inl l)
      then (1 : ℝ) else 0)
  have h01 : fourViewExp ce iM iH (fun z σR _ WH =>
      if (ce.obs z (putTwo z hne σR ∅ WH)).fst iH = true ∧
          ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0) =
      fourViewExp ce iM iH (fun z σR _ WH =>
        if ¬(ce.obs z (putTwo z hne σR ∅ WH)).snd (.inr iH) (.inl l) then 1 else 0) :=
    fourViewExp_congr ce fun z σR _ WH _ hWH => by simp [obs_guard_putTwo_iH, hWH]
  have hnn00 : 0 ≤ (1 - t iM) * (1 - t iH) * fourViewExp ce iM iH (fun z σR _ _ =>
      if (ce.obs z (putTwo z hne σR ∅ ∅)).fst iH = true ∧
          ¬(ce.obs z (putTwo z hne σR ∅ ∅)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 htM1) (sub_nonneg.2 htH1))
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  have hnn10 : 0 ≤ t iM * (1 - t iH) * fourViewExp ce iM iH (fun z σR WM _ =>
      if (ce.obs z (putTwo z hne σR WM ∅)).fst iH = true ∧
          ¬(ce.obs z (putTwo z hne σR WM ∅)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg htM.le (sub_nonneg.2 htH1))
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  have hnn11 : 0 ≤ t iM * t iH * fourViewExp ce iM iH (fun z σR WM WH =>
      if (ce.obs z (putTwo z hne σR WM WH)).fst iH = true ∧
          ¬(ce.obs z (putTwo z hne σR WM WH)).snd (.inr iH) (.inl l) then (1 : ℝ) else 0) :=
    mul_nonneg (mul_nonneg htM.le htH.le)
      (fourViewExp_nonneg ce htM.le htH.le fun _ _ _ _ _ _ => by split_ifs <;> norm_num)
  change ce.envExp (fun z => bernExp (ce.siteBias z) fun σ => _) ≤ B at hce
  rw [hdec, h01] at hce
  linarith only [hce, hnn00, hnn10, hnn11]

end Percolation.SiteStars
