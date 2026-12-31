/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.Views
public import BernoulliCube.Influence
public import BernoulliCube.Pinned
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Changing the guard rates of a contact experiment

See `GUIDE.md` §10. For rates in the interval from zero to two thirds, one extra site at each
port suffices. When all extra sites are closed the observation is unchanged, so a change of
biases controls the error.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

namespace ContactExperiment

variable {m : ℕ} {L : Type*} {t : Fin m → ℝ} (ce : ContactExperiment m L t)

/-- Perturbing the independent biases changes the mean of a function bounded by one in
absolute value by at most twice the sum of the changes. -/
theorem abs_bernExp_sub_bernExp_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ι → ℝ}
    (hp : IsBias p) (hq : IsBias q) {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |bernExp p f - bernExp q f| ≤ 2 * ∑ i, |p i - q i| := by
  -- flip coordinates one by one along a `Finset` induction
  suffices ∀ s : Finset ι,
      |bernExp (fun i => if i ∈ s then q i else p i) f - bernExp p f| ≤
        2 * ∑ i ∈ s, |p i - q i| by
    simpa [abs_sub_comm] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let r₁ : ι → ℝ := fun i => if i ∈ insert a s then q i else p i
    let r₀ : ι → ℝ := fun i => if i ∈ s then q i else p i
    have hr₀ : IsBias r₀ := fun i => by dsimp [r₀]; split_ifs <;> [exact hq i; exact hp i]
    have hstep : bernExp r₁ f - bernExp r₀ f = (q a - p a) * influence r₀ f a := by
      have hupdate : r₁ = Function.update r₀ a (q a) := by
        funext i
        by_cases hi : i = a <;> simp [r₁, r₀, hi]
      rw [hupdate, bernExp_update_bias_eq_add, add_sub_cancel_left]
      simp only [r₀, ha, ↓reduceIte]
    have hbound (b : Bool) : |bernExp r₀ (fun x => f (Function.update x a b))| ≤ 1 :=
      (abs_bernExp_le hr₀ (g := fun _ => 1) (fun x => hf _)).trans_eq (bernExp_const _ _)
    have hinf : |influence r₀ f a| ≤ 2 := by
      rw [influence_eq_sub]
      exact (abs_sub _ _).trans
        ((add_le_add (hbound true) (hbound false)).trans_eq one_add_one_eq_two)
    have habs_step : |bernExp r₁ f - bernExp r₀ f| ≤ 2 * |p a - q a| := by
      rw [hstep, abs_mul, abs_sub_comm (q a), mul_comm]
      exact mul_le_mul_of_nonneg_right hinf (abs_nonneg _)
    rw [sum_insert ha, mul_add]
    exact (abs_sub_le (bernExp r₁ f) (bernExp r₀ f) (bernExp p f)).trans (add_le_add habs_step ih)

/-- Telescoping bound for monotone reduction of probabilities `q_s ≤ p_s ≤ 1`:
`(∏ (1 - p_s)) * ∑ (p_s - q_s) ≤ ∏ (1 - q_s) - ∏ (1 - p_s)`. -/
theorem prod_one_sub_mul_sum_sub_le {κ : Type*} [Fintype κ] {p q : κ → ℝ}
    (hp : IsBias p) (hle : ∀ s, q s ≤ p s) :
    (∏ s, (1 - p s)) * ∑ s, (p s - q s) ≤ (∏ s, (1 - q s)) - ∏ s, (1 - p s) := by
  classical
  suffices ∀ S : Finset κ, (∏ s ∈ S, (1 - p s)) * ∑ s ∈ S, (p s - q s) ≤
      (∏ s ∈ S, (1 - q s)) - ∏ s ∈ S, (1 - p s) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have h1 : 0 ≤ 1 - p a := sub_nonneg.2 (hp a).2
    have h2 : 0 ≤ p a - q a := sub_nonneg.2 (hle a)
    have h3 : ∏ s ∈ S, (1 - p s) ≤ ∏ s ∈ S, (1 - q s) := by
      exact prod_le_prod₀ (fun s _ => sub_nonneg.2 (hp s).2) (fun s _ => sub_le_sub_left (hle s) 1)
    have h4 : 0 ≤ ∏ s ∈ S, (1 - p s) := prod_nonneg fun s _ => sub_nonneg.2 (hp s).2
    have h5 : (1 - p a) * ((∏ s ∈ S, (1 - p s)) * ∑ s ∈ S, (p s - q s)) ≤
        (1 - p a) * ((∏ s ∈ S, (1 - q s)) - ∏ s ∈ S, (1 - p s)) :=
      mul_le_mul_of_nonneg_left ih h1
    have h6 : (1 - p a) * (∏ s ∈ S, (1 - p s)) * (p a - q a) ≤
        (p a - q a) * ∏ s ∈ S, (1 - q s) := by
      have h7 : (1 - p a) * (∏ s ∈ S, (1 - p s)) ≤ 1 * (∏ s ∈ S, (1 - q s)) :=
        mul_le_mul (by linarith [(hp a).1]) h3 h4 zero_le_one
      nlinarith
    nlinarith

/-- One-port monotone site-rate adjustment: given `n` sites with bias `p` satisfying
`∏ (1 - p s) = 1 - u` and a target `v ∈ [0, 1]` with `u ≤ 2/3` and `v ≤ 2/3`, there exists a
site bias `q` on `Fin (n + 1)` (the last site being a fresh dummy site) such that
`∏ (1 - q s) = 1 - v` and `∑_{s < n} |p s - q s| + q n ≤ 3 |u - v|`. -/
theorem exists_port_rate_adjust {n : ℕ} {p : Fin n → ℝ} (hp : IsBias p) {u v : ℝ}
    (hu : ∏ s, (1 - p s) = 1 - u) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 / 3)
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2 / 3) :
    ∃ q : Fin (n + 1) → ℝ, IsBias q ∧ (∏ s, (1 - q s) = 1 - v) ∧
      (∑ s : Fin n, |p s - q s.castSucc|) + q (Fin.last n) ≤ 3 * |u - v| := by
  by_cases huv : v ≤ u
  · -- shrink existing rates via `1 - q s = (1 - p s) ^ θ`, dummy rate `0`
    by_cases hu0' : u = 0
    · have hvz : v = 0 := le_antisymm (huv.trans hu0'.le) hv0
      refine ⟨Fin.snoc p 0, ?_, ?_, ?_⟩
      · intro s; refine Fin.lastCases ?_ (fun i => ?_) s
        · simp [Fin.snoc_last]
        · simpa [Fin.snoc_castSucc] using hp i
      · rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hu, hu0', hvz]
      · simp [Fin.snoc_castSucc, Fin.snoc_last, hu0', hvz]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
      have h1u_pos : 0 < 1 - u := by linarith
      have h1v_pos : 0 < 1 - v := by linarith
      have hlog_neg : Real.log (1 - u) < 0 := Real.log_neg h1u_pos (by linarith)
      let θ : ℝ := Real.log (1 - v) / Real.log (1 - u)
      have hθ0 : 0 ≤ θ :=
        div_nonneg_of_nonpos (Real.log_nonpos h1v_pos.le (by linarith)) hlog_neg.le
      have hθ1 : θ ≤ 1 := by
        rw [div_le_iff_of_neg hlog_neg, one_mul]
        exact Real.log_le_log h1u_pos (by linarith)
      have h1p_pos : ∀ s : Fin n, 0 < 1 - p s := fun s => by
        by_contra h
        have h0 : 1 - p s = 0 := le_antisymm (not_lt.1 h) (sub_nonneg.2 (hp s).2)
        have := prod_eq_zero (f := fun s => 1 - p s) (mem_univ s) h0
        linarith
      let q₀ : Fin n → ℝ := fun s => 1 - (1 - p s) ^ θ
      have hq₀ : IsBias q₀ := fun s => by
        have h1 := (h1p_pos s).le
        have h2 : 1 - p s ≤ 1 := by linarith [(hp s).1]
        have hr1 : 0 ≤ (1 - p s) ^ θ := Real.rpow_nonneg h1 θ
        have hr2 : (1 - p s) ^ θ ≤ 1 := Real.rpow_le_one h1 h2 hθ0
        exact ⟨by linarith, by linarith⟩
      have hqle : ∀ s : Fin n, q₀ s ≤ p s := fun s => by
        have h1 : (1 - p s) ^ (1 : ℝ) ≤ (1 - p s) ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge (h1p_pos s) (by linarith [(hp s).1]) hθ1
        rw [Real.rpow_one] at h1
        dsimp [q₀]; linarith
      have hprod_rpow : ∀ (S : Finset (Fin n)),
          (∏ s ∈ S, (1 - p s)) ^ θ = ∏ s ∈ S, (1 - p s) ^ θ := fun S => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [prod_insert ha, prod_insert ha,
            Real.mul_rpow (h1p_pos a).le (prod_nonneg fun s _ => (h1p_pos s).le), ih]
      have hprod_q₀ : ∏ s : Fin n, (1 - q₀ s) = 1 - v := by
        simp only [q₀, sub_sub_cancel]
        rw [← hprod_rpow univ, hu]
        rw [Real.rpow_def_of_pos h1u_pos, mul_div_cancel₀ _ hlog_neg.ne, Real.exp_log h1v_pos]
      refine ⟨Fin.snoc q₀ 0, ?_, ?_, ?_⟩
      · intro s; refine Fin.lastCases ?_ (fun i => ?_) s
        · simp [Fin.snoc_last]
        · simpa [Fin.snoc_castSucc] using hq₀ i
      · rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hprod_q₀]
      · simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
        have htel := prod_one_sub_mul_sum_sub_le hp hqle
        rw [hu, hprod_q₀] at htel
        have habs_eq : ∑ s : Fin n, |p s - q₀ s| = ∑ s : Fin n, (p s - q₀ s) :=
          sum_congr rfl fun s _ => abs_of_nonneg (sub_nonneg.2 (hqle s))
        rw [habs_eq, abs_of_nonneg (sub_nonneg.2 huv)]
        nlinarith
  · -- `u < v`: keep existing rates, add dummy site of rate `(v - u) / (1 - u)`
    push Not at huv
    have h1u_pos : 0 < 1 - u := by linarith
    let d : ℝ := (v - u) / (1 - u)
    have hd0 : 0 ≤ d := div_nonneg (by linarith) h1u_pos.le
    have hd1 : d ≤ 1 := (div_le_one h1u_pos).2 (by linarith)
    refine ⟨Fin.snoc p d, ?_, ?_, ?_⟩
    · intro s; refine Fin.lastCases ?_ (fun i => ?_) s
      · simpa [Fin.snoc_last] using ⟨hd0, hd1⟩
      · simpa [Fin.snoc_castSucc] using hp i
    · rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hu]
      dsimp [d]; field_simp; ring
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, abs_zero, sum_const_zero, zero_add]
      rw [abs_of_neg (by linarith : u - v < 0)]
      dsimp [d]
      rw [div_le_iff₀ h1u_pos]
      nlinarith

/-- Auxiliary lifted graph adding one isolated dummy site `Fin.last (ce.numSites z i)` per port.
-/
def liftGraph (z : ce.Env) :
    SimpleGraph (L ⊕ Σ i : Fin m, Fin (ce.numSites z i + 1)) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl l₁, .inl l₂ => (ce.graph z).Adj (.inl l₁) (.inl l₂)
    | .inl l, .inr ⟨i, s⟩ =>
        ∃ h : s.val < ce.numSites z i, (ce.graph z).Adj (.inl l) (.inr ⟨i, ⟨s.val, h⟩⟩)
    | .inr ⟨i, s₁⟩, .inr ⟨j, s₂⟩ =>
        ∃ (h₁ : s₁.val < ce.numSites z i) (h₂ : s₂.val < ce.numSites z j),
          (ce.graph z).Adj (.inr ⟨i, ⟨s₁.val, h₁⟩⟩) (.inr ⟨j, ⟨s₂.val, h₂⟩⟩)
    | _, _ => False

/-- Chosen per-port adjusted site bias on `Fin (ce.numSites z i + 1)`. -/
noncomputable def adjustedSiteP {t' : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3))
    (z : ce.Env) (i : Fin m) : Fin (ce.numSites z i + 1) → ℝ :=
  (exists_port_rate_adjust (ce.siteP_mem z i) (ce.prod_one_sub_siteP z i)
    (ht i).1 (ht i).2 (ht' i).1 (ht' i).2).choose

/-- The adjusted biases have the required rate and bounded total displacement. -/
theorem adjustedSiteP_spec {t' : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3))
    (z : ce.Env) (i : Fin m) :
    IsBias (ce.adjustedSiteP ht ht' z i) ∧
      (∏ s, (1 - ce.adjustedSiteP ht ht' z i s) = 1 - t' i) ∧
      (∑ s : Fin (ce.numSites z i),
        |ce.siteP z i s - ce.adjustedSiteP ht ht' z i s.castSucc|) +
        ce.adjustedSiteP ht ht' z i (Fin.last (ce.numSites z i)) ≤ 3 * |t i - t' i| :=
  (exists_port_rate_adjust (ce.siteP_mem z i) (ce.prod_one_sub_siteP z i)
    (ht i).1 (ht i).2 (ht' i).1 (ht' i).2).choose_spec

/-- **Rate adjustment for a contact experiment**: given `ce : ContactExperiment m L t` and target
guard rates `t'` with `t i, t' i ∈ [0, 2/3]`, construct a contact experiment with the exact same
environment space `ce.Env` and weights `ce.envW` and exact guard rates `t'`. -/
noncomputable def adjustRates {t' : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    ContactExperiment m L t' where
  Env := ce.Env
  fintypeEnv := ce.fintypeEnv
  decEqEnv := ce.decEqEnv
  envW := ce.envW
  envW_nonneg := ce.envW_nonneg
  sum_envW := ce.sum_envW
  numSites := fun z i => ce.numSites z i + 1
  siteP := ce.adjustedSiteP ht ht'
  siteP_mem := fun z i => (ce.adjustedSiteP_spec ht ht' z i).1
  prod_one_sub_siteP := fun z i => (ce.adjustedSiteP_spec ht ht' z i).2.1
  graph := ce.liftGraph

private lemma liftGraph_inl (z : ce.Env) (l l' : L) :
    (ce.liftGraph z).Adj (.inl l) (.inl l') ↔ (ce.graph z).Adj (.inl l) (.inl l') := by
  rw [liftGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨_, h⟩ => h.elim id SimpleGraph.Adj.symm, fun h =>
    ⟨fun e => h.ne (congrArg Sum.inl (Sum.inl.inj e)), Or.inl h⟩⟩

private lemma liftGraph_inl_inr (z : ce.Env) (l : L) (i : Fin m) (s : Fin (ce.numSites z i)) :
    (ce.liftGraph z).Adj (.inl l) (.inr ⟨i, s.castSucc⟩) ↔
      (ce.graph z).Adj (.inl l) (.inr ⟨i, s⟩) := by
  simp [liftGraph, SimpleGraph.fromRel_adj, s.isLt]

private lemma liftGraph_inr (z : ce.Env) (i j : Fin m)
    (s : Fin (ce.numSites z i)) (r : Fin (ce.numSites z j)) :
    (ce.liftGraph z).Adj (.inr ⟨i, s.castSucc⟩) (.inr ⟨j, r.castSucc⟩) ↔
      (ce.graph z).Adj (.inr ⟨i, s⟩) (.inr ⟨j, r⟩) := by
  rw [liftGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨?_, Or.inl ⟨s.isLt, r.isLt, h⟩⟩
    intro he
    have he' := Sum.inr.inj he
    have hij : i = j := congrArg Sigma.fst he'
    subst j
    have hsr := Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj he').2)
    subst r
    exact h.ne rfl

private lemma obs_adjustRates_of_last_closed {t' : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3))
    (z : ce.Env) (σ : (Σ i : Fin m, Fin (ce.numSites z i + 1)) → Bool)
    (hσ : ∀ i, σ ⟨i, Fin.last (ce.numSites z i)⟩ = false) :
    (ce.adjustRates ht ht').obs z σ = ce.obs z (fun ⟨i, s⟩ => σ ⟨i, s.castSucc⟩) := by
  let V := fun i => univ.filter (fun s : Fin (ce.numSites z i + 1) => σ ⟨i, s⟩ = true)
  let W := fun i => univ.filter (fun s : Fin (ce.numSites z i) => σ ⟨i, s.castSucc⟩ = true)
  let ce' := ce.adjustRates ht ht'
  have hv : ce'.viewConfig z univ V = σ := by
    change (fun u : Σ i : Fin m, Fin (ce.numSites z i + 1) =>
      decide (u.1 ∈ (univ : Finset (Fin m)) ∧ u.2 ∈ V u.1)) = σ
    funext ⟨i, s⟩; simp [V]
  have hw : ce.viewConfig z univ W = (fun ⟨i, s⟩ => σ ⟨i, s.castSucc⟩) := by
    funext ⟨i, s⟩; simp [viewConfig, W]
  have hg : ce'.contactGraph z V = ce.contactGraph z W := by
    let g : SimpleGraph (L ⊕ Fin m) := SimpleGraph.fromRel fun u v => match u, v with
      | .inl l, .inl l' => (ce.liftGraph z).Adj (.inl l) (.inl l')
      | .inl l, .inr i => ∃ s ∈ V i, (ce.liftGraph z).Adj (.inl l) (.inr ⟨i, s⟩)
      | .inr i, .inr j => i ≠ j ∧ ∃ s ∈ V i, ∃ r ∈ V j,
          (ce.liftGraph z).Adj (.inr ⟨i, s⟩) (.inr ⟨j, r⟩)
      | _, _ => False
    change g = _
    ext u v
    rcases u with l | i <;> rcases v with l' | j <;>
      simp only [g, contactGraph, SimpleGraph.fromRel_adj, V, W, mem_filter,
        mem_univ, true_and, Fin.exists_fin_succ', hσ, Bool.false_eq_true, false_and, or_false,
        false_or, liftGraph_inl, liftGraph_inl_inr, liftGraph_inr]
  refine Prod.ext (funext fun i => ?_) ?_
  · simp [obs, adjustRates, Fin.exists_fin_succ', hσ]
  · ext x y
    rw [← hw, ← hv]
    exact (ce'.viewObs_rel_iff z univ V x y).trans (by rw [hg, ← ce.viewObs_rel_iff]; rfl)

/-- Per-environment expectation shift under `adjustRates` is at most `6 ∑ |t i - t' i|`. -/
theorem abs_condExp_adjustRates_sub_le {t' : Fin m → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (ht' : ∀ i, t' i ∈ Set.Icc (0 : ℝ) (2 / 3))
    {f : PortObs m L → ℝ} (hf : ∀ y, |f y| ≤ 1) (z : ce.Env) :
    |ce.condExp f z - (ce.adjustRates ht ht').condExp f z| ≤ 6 * ∑ i, |t i - t' i| := by
  classical
  let q := ce.adjustedSiteP ht ht'
  have hq_bias : ∀ z i, IsBias (q z i) := fun z i => (ce.adjustedSiteP_spec ht ht' z i).1
  have hq_dist : ∀ z i,
      (∑ s : Fin (ce.numSites z i), |ce.siteP z i s - q z i s.castSucc|) +
        q z i (Fin.last (ce.numSites z i)) ≤ 3 * |t i - t' i| :=
    fun z i => (ce.adjustedSiteP_spec ht ht' z i).2.2
  -- work directly with the concrete index type `SiteIdx' := Σ i, Fin (ce.numSites z i + 1)`
  let SiteIdx' := Σ i : Fin m, Fin (ce.numSites z i + 1)
  let p₀ : SiteIdx' → ℝ := fun ⟨i, s⟩ =>
    if h : s.val < ce.numSites z i then ce.siteP z i ⟨s.val, h⟩ else 0
  have hp₀ : IsBias p₀ := fun ⟨i, s⟩ => by
    dsimp [p₀]; split_ifs with h
    · exact ce.siteP_mem z i _
    · exact ⟨le_rfl, zero_le_one⟩
  let e : ce.SiteIdx z ↪ SiteIdx' :=
    ⟨fun s => ⟨s.1, s.2.castSucc⟩, by
      rintro ⟨i, s⟩ ⟨j, r⟩ h
      have hij : i = j := congrArg Sigma.fst h
      subst j
      have hsr : s = r := Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj h).2)
      rw [hsr]⟩
  have hmid : bernExp p₀ (fun σ => f ((ce.adjustRates ht ht').obs z σ)) = ce.condExp f z := by
    refine Eq.trans (bernExp_congr_of_pinned (g := fun σ => f (ce.obs z (fun u => σ (e u))))
      (fun σ h₀ _ => congrArg f (ce.obs_adjustRates_of_last_closed ht ht' z σ
        (fun i => h₀ ⟨i, Fin.last _⟩ (by simp [p₀]))))) ?_
    rw [bernExp_comp_embedding e p₀ (fun σ => f (ce.obs z σ))]
    have hpe : (fun u => p₀ (e u)) = ce.siteBias z := by
      funext ⟨i, s⟩
      change p₀ ⟨i, s.castSucc⟩ = ce.siteP z i s
      simp [p₀, s.isLt]
    rw [hpe]; rfl
  rw [← hmid]
  have hq'_bias : IsBias (fun u : SiteIdx' => q z u.1 u.2) := fun u => hq_bias z u.1 u.2
  refine (abs_bernExp_sub_bernExp_le hp₀ hq'_bias fun σ => hf _).trans ?_
  have hsum_eq : ∑ u : SiteIdx', |p₀ u - q z u.1 u.2| =
      ∑ i : Fin m, ((∑ s : Fin (ce.numSites z i), |ce.siteP z i s - q z i s.castSucc|) +
        q z i (Fin.last (ce.numSites z i))) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine sum_congr rfl fun s _ => ?_
      simp [p₀, s.isLt]
    · simp only [p₀, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        zero_sub, abs_neg, abs_of_nonneg (hq_bias z i _).1]
  rw [hsum_eq]
  calc 2 * ∑ i, ((∑ s, |ce.siteP z i s - q z i s.castSucc|) + q z i (Fin.last _))
      ≤ 2 * ∑ i, 3 * |t i - t' i| :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hq_dist z i) zero_le_two
    _ = 6 * ∑ i, |t i - t' i| := by
        rw [mul_sum, mul_sum]; refine sum_congr rfl fun i _ => by ring

end ContactExperiment

end Percolation
