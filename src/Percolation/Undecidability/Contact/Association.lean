/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.Views

/-!
# Association of responses to guard patterns

See `GUIDE.md` §10. An upper extension compares pattern responses using unconditional monotone
tests. For an increasing graph with fixed site biases, Harris gives nonnegative covariance of
antitone responses.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {L : Type*} {t : Fin m → ℝ}

/-- Guard-pattern upper-extension observable `φ_S`: equals `φ y` when the guard pattern is
exactly `S`, equals `1` when all of `S` is on and some port outside `S` is on, and `0`
otherwise. -/
def patternExtObs (S : Finset (Fin m)) (φ : PortObs m L → ℝ) (y : PortObs m L) : ℝ :=
  if ∀ i ∈ S, y.1 i = true then
    if ∃ i, i ∉ S ∧ y.1 i = true then 1 else φ y
  else 0

/-- Upper extension preserves monotonicity for unit interval observables. -/
theorem patternExtObs_mono {S : Finset (Fin m)} {φ : PortObs m L → ℝ}
    (hφ_mono : Monotone φ) (hφ_mem : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (patternExtObs S φ) := by
  intro y₁ y₂ hle
  unfold patternExtObs
  have hg : ∀ i, y₁.1 i = true → y₂.1 i = true := fun i h => Bool.le_iff_imp.1 (hle.1 i) h
  by_cases hS1 : ∀ i ∈ S, y₁.1 i = true
  · have hS2 : ∀ i ∈ S, y₂.1 i = true := fun i hi => hg i (hS1 i hi)
    rw [ite_eq_left hS1, ite_eq_left hS2]
    by_cases hO1 : ∃ i, i ∉ S ∧ y₁.1 i = true
    · obtain ⟨i, hi, h1⟩ := hO1
      rw [ite_eq_left ⟨i, hi, h1⟩, ite_eq_left ⟨i, hi, hg i h1⟩]
    · rw [ite_eq_right hO1]
      by_cases hO2 : ∃ i, i ∉ S ∧ y₂.1 i = true
      · rw [ite_eq_left hO2]; exact (hφ_mem y₁).2
      · rw [ite_eq_right hO2]; exact hφ_mono hle
  · rw [ite_eq_right hS1]
    split_ifs
    · exact zero_le_one
    · exact (hφ_mem y₂).1
    · exact le_rfl

/-- The extension still takes values in the unit interval. -/
theorem patternExtObs_mem_Icc {S : Finset (Fin m)} {φ : PortObs m L → ℝ}
    (hφ_mem : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (y : PortObs m L) :
    patternExtObs S φ y ∈ Set.Icc (0 : ℝ) 1 := by
  unfold patternExtObs
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hφ_mem y
  · exact ⟨le_rfl, zero_le_one⟩

/-- In any `ContactExperiment m L t`, `ce.condExp (patternExtObs S φ) z` equals
`ce.condExp (1_{guards = S} φ) z` plus a constant independent of `z`. -/
theorem condExp_patternExtObs (ce : ContactExperiment m L t) (ht : ∀ i, 0 < t i)
    (S : Finset (Fin m)) (φ : PortObs m L → ℝ) (z : ce.Env) :
    ce.condExp (patternExtObs S φ) z =
      patternProb t S * ce.condPatternExp S φ z +
        ((∏ i ∈ S, t i) - patternProb t S) := by
  have hsplit : ∀ y : PortObs m L,
      patternExtObs S φ y =
        (if y.1 = (fun i => decide (i ∈ S)) then φ y else 0) +
        ((if ∀ i ∈ S, y.1 i = true then (1 : ℝ) else 0) -
          if y.1 = (fun i => decide (i ∈ S)) then (1 : ℝ) else 0) := fun y => by
    unfold patternExtObs
    by_cases hS : ∀ i ∈ S, y.1 i = true
    · by_cases hO : ∃ i, i ∉ S ∧ y.1 i = true
      · have hne : y.1 ≠ fun i => decide (i ∈ S) := by
          obtain ⟨i, hi, hyi⟩ := hO
          intro hEq
          have := congrFun hEq i
          simp [hi, hyi] at this
        simp [hO, hne]
      · have heq : y.1 = fun i => decide (i ∈ S) := funext fun i => by
          by_cases hi : i ∈ S
          · simp [hi, hS i hi]
          · have hf : y.1 i = false := Bool.eq_false_iff.2 fun h => hO ⟨i, hi, h⟩
            simp [hi, hf]
        simp [heq]
    · have hne : y.1 ≠ fun i => decide (i ∈ S) := by
        intro hEq; apply hS; intro i hi
        have := congrFun hEq i; simpa [hi] using this
      simp [hS, hne]
  rw [ContactExperiment.condExp]
  simp_rw [hsplit]
  rw [bernExp_add, bernExp_sub]
  have h1 : bernExp (ce.siteBias z)
      (fun σ => if (ce.obs z σ).1 = (fun i => decide (i ∈ S)) then φ (ce.obs z σ) else 0) =
      patternProb t S * ce.condPatternExp S φ z :=
    ce.condExp_pattern_eq ht S φ z
  have h2 : bernExp (ce.siteBias z)
      (fun σ => if (ce.obs z σ).1 = (fun i => decide (i ∈ S)) then (1 : ℝ) else 0) =
      patternProb t S := by
    have h := ce.condExp_pattern_eq ht S (fun _ => 1) z
    have hc : ce.condPatternExp S (fun _ => 1) z = 1 := by
      unfold ContactExperiment.condPatternExp
      simp only [mul_one]
      rw [← Fintype.prod_sum]
      exact prod_eq_one fun i _ => ce.sum_activeWordProb z i (ht i)
    rw [hc, mul_one] at h; exact h
  have h3 : bernExp (ce.siteBias z)
      (fun σ => if ∀ i ∈ S, (ce.obs z σ).1 i = true then (1 : ℝ) else 0) = ∏ i ∈ S, t i := by
    let eqv0 : (ce.SiteIdx z → Bool) ≃ ((i : Fin m) → Fin (ce.numSites z i) → Bool) :=
      { toFun := fun σ i s => σ ⟨i, s⟩
        invFun := fun τ u => τ u.1 u.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [bernExp, ← Equiv.sum_comp eqv0.symm]
    have hterm : ∀ τ : (i : Fin m) → Fin (ce.numSites z i) → Bool,
        bernWeight (ce.siteBias z) (eqv0.symm τ) *
          (if ∀ i ∈ S, (ce.obs z (eqv0.symm τ)).1 i = true then (1 : ℝ) else 0) =
        ∏ i : Fin m, (bernWeight (ce.siteP z i) (τ i) *
          if i ∈ S then (if ∃ s, τ i s = true then (1 : ℝ) else 0) else 1) := fun τ => by
      rw [bernWeight, Fintype.prod_sigma, prod_mul_distrib]
      congr 1
      · by_cases hall : ∀ i ∈ S, ∃ s, τ i s = true
        · have hobs : ∀ i ∈ S, (ce.obs z (eqv0.symm τ)).1 i = true := fun i hi => by
            simp [ContactExperiment.obs, eqv0, hall i hi]
          rw [ite_eq_left hobs]
          symm; refine prod_eq_one fun i _ => ?_
          by_cases hi : i ∈ S
          · simp [hi, hall i hi]
          · simp [hi]
        · have hobs : ¬∀ i ∈ S, (ce.obs z (eqv0.symm τ)).1 i = true := fun h =>
            hall fun i hi => by simpa [ContactExperiment.obs, eqv0] using h i hi
          rw [ite_eq_right hobs]
          push Not at hall
          obtain ⟨i₀, hi₀, hnone⟩ := hall
          symm; refine prod_eq_zero (mem_univ i₀) ?_
          have hno : ¬∃ s, τ i₀ s = true := fun ⟨s, hs⟩ => hnone s hs
          simp [hi₀, hno]
    rw [Finset.sum_congr rfl fun τ _ => hterm τ,
      ← Fintype.prod_sum (fun i τi => bernWeight (ce.siteP z i) τi *
        if i ∈ S then (if ∃ s, τi s = true then (1 : ℝ) else 0) else 1)]
    have hfac : ∀ i : Fin m,
        ∑ τi : Fin (ce.numSites z i) → Bool,
          bernWeight (ce.siteP z i) τi *
            (if i ∈ S then (if ∃ s, τi s = true then (1 : ℝ) else 0) else 1) =
        if i ∈ S then t i else 1 := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hsum1 := sum_bernWeight (ce.siteP z i)
        have hall_f : ∑ τi : Fin (ce.numSites z i) → Bool,
            bernWeight (ce.siteP z i) τi * (if ∃ s, τi s = true then (1 : ℝ) else 0) +
            bernWeight (ce.siteP z i) (fun _ => false) = 1 := by
          rw [← sum_erase_add _ _ (mem_univ (fun _ => false))]
          have hz : bernWeight (ce.siteP z i) (fun _ => false) *
              (if ∃ s : Fin (ce.numSites z i), false = true then (1 : ℝ) else 0) = 0 := by simp
          rw [hz, add_zero]
          have h1 : ∑ τi ∈ univ.erase (fun _ => false),
              bernWeight (ce.siteP z i) τi * (if ∃ s, τi s = true then (1 : ℝ) else 0) =
              ∑ τi ∈ univ.erase (fun _ => false), bernWeight (ce.siteP z i) τi :=
            sum_congr rfl fun τi hτi => by
              have hex : ∃ s, τi s = true := by
                by_contra h; push Not at h
                exact (mem_erase.1 hτi).1 (funext fun s => Bool.eq_false_iff.2 (h s))
              rw [ite_eq_left hex, mul_one]
          rw [h1, sum_erase_add _ _ (mem_univ (fun _ => false)), hsum1]
        have hbf : bernWeight (ce.siteP z i) (fun _ => false) = 1 - t i := by
          simpa [bernWeight] using ce.prod_one_sub_siteP z i
        linarith
      · simp [hi, sum_bernWeight]
    simp_rw [hfac, prod_ite_mem, univ_inter]
  rw [h1, h2, h3]

/-- Conditioning on guard patterns preserves association up to the pattern factors. -/
theorem envCov_condPatternExp_ge_of_assoc (ce : ContactExperiment m L t) (ht : ∀ i, 0 < t i)
    {c : ℝ}
    (hassoc : ∀ φ ψ : PortObs m L → ℝ, Monotone φ → Monotone ψ →
      (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
      -c ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ))
    (S₁ S₂ : Finset (Fin m)) {φ ψ : PortObs m L → ℝ}
    (hφ_mono : Monotone φ) (hψ_mono : Monotone ψ)
    (hφ_mem : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (hψ_mem : ∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) :
    -c ≤ patternProb t S₁ * patternProb t S₂ *
      ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ) := by
  have h := hassoc (patternExtObs S₁ φ) (patternExtObs S₂ ψ)
    (patternExtObs_mono hφ_mono hφ_mem) (patternExtObs_mono hψ_mono hψ_mem)
    (patternExtObs_mem_Icc hφ_mem) (patternExtObs_mem_Icc hψ_mem)
  have h1 : ce.condExp (patternExtObs S₁ φ) =
      fun z => patternProb t S₁ * ce.condPatternExp S₁ φ z +
        ((∏ i ∈ S₁, t i) - patternProb t S₁) :=
    funext fun z => condExp_patternExtObs ce ht S₁ φ z
  have h2 : ce.condExp (patternExtObs S₂ ψ) =
      fun z => patternProb t S₂ * ce.condPatternExp S₂ ψ z +
        ((∏ i ∈ S₂, t i) - patternProb t S₂) :=
    funext fun z => condExp_patternExtObs ce ht S₂ ψ z
  rw [h1, h2, ce.envCov_add_const_left, ce.envCov_add_const_right,
    ce.envCov_const_mul_left, ce.envCov_const_mul_right, ← mul_assoc] at h
  exact h

end Percolation.SiteTrigger

namespace Percolation.SmallDefinable

/-- A `ContactExperiment` is *uniform-monotone* if
`envCov (condPatternExp S₁ f₁) (condPatternExp S₂ f₂) ≥ 0` for all guard patterns `S₁, S₂` and all
antitone observables `f₁, f₂`. -/
def HasPosPatternCov {m : ℕ} {t : Fin m → ℝ} (ce : ContactExperiment m Empty t) : Prop :=
  ∀ (S₁ S₂ : Finset (Fin m)) (f₁ f₂ : PortObs m Empty → ℝ),
    Antitone f₁ → Antitone f₂ →
      0 ≤ ce.envCov (ce.condPatternExp S₁ f₁) (ce.condPatternExp S₂ f₂)

/-- Any `ContactExperiment m Empty r` whose environment is a Bernoulli cube `E₀ → Bool` with
bias `p₀`, whose site counts and site biases are independent of `z`, and whose contact graph is
monotone in `z`, satisfies `HasPosPatternCov`. -/
theorem hasPosPatternCov_of_bernCube_mono {m : ℕ} {E₀ : Type} [Fintype E₀] [DecidableEq E₀]
    {p₀ : E₀ → ℝ} (hp₀ : IsBias p₀) {r : Fin m → ℝ} {n : Fin m → ℕ}
    (siteP_fn : (E₀ → Bool) → (i : Fin m) → Fin (n i) → ℝ)
    (hsiteP_mem : ∀ z i s, siteP_fn z i s ∈ Set.Icc (0 : ℝ) 1)
    (hsiteP_indep : ∀ z₁ z₂ i s, siteP_fn z₁ i s = siteP_fn z₂ i s)
    (hprod : ∀ z i, ∏ s, (1 - siteP_fn z i s) = 1 - r i)
    (g : (E₀ → Bool) → SimpleGraph (Empty ⊕ Σ i : Fin m, Fin (n i)))
    (hg : ∀ ⦃z₁ z₂ : E₀ → Bool⦄, z₁ ≤ z₂ → ∀ u v, (g z₁).Adj u v → (g z₂).Adj u v) :
    HasPosPatternCov
      ({ Env := E₀ → Bool
         fintypeEnv := inferInstance
         decEqEnv := inferInstance
         envW := bernWeight p₀
         envW_nonneg := bernWeight_nonneg hp₀
         sum_envW := sum_bernWeight p₀
         numSites := fun _ => n
         siteP := siteP_fn
         siteP_mem := hsiteP_mem
         prod_one_sub_siteP := hprod
         graph := g } : ContactExperiment m Empty r) := by
  let ce : ContactExperiment m Empty r :=
    { Env := E₀ → Bool
      fintypeEnv := inferInstance
      decEqEnv := inferInstance
      envW := bernWeight p₀
      envW_nonneg := bernWeight_nonneg hp₀
      sum_envW := sum_bernWeight p₀
      numSites := fun _ => n
      siteP := siteP_fn
      siteP_mem := hsiteP_mem
      prod_one_sub_siteP := hprod
      graph := g }
  have hr_nn : ∀ i, 0 ≤ r i := fun i => by
    have h1 : ∏ s, (1 - siteP_fn (fun _ => false) i s) ≤ 1 :=
      prod_le_one₀ (fun s _ => sub_nonneg.2 (hsiteP_mem (fun _ => false) i s).2)
        (fun s _ => by linarith [(hsiteP_mem (fun _ => false) i s).1])
    rw [hprod (fun _ => false) i] at h1
    linarith
  have hactive_eq : ∀ z₁ z₂ i W, ce.activeWordProb z₁ i W = ce.activeWordProb z₂ i W :=
    fun z₁ z₂ i W => by
      dsimp only [ContactExperiment.activeWordProb, ContactExperiment.wordWeight, bernWeight]
      split_ifs
      · congr 1
        exact prod_congr rfl fun s _ => by simp [ce, hsiteP_indep z₁ z₂ i s]
      · rfl
  have hfull_mono : ∀ ⦃z₁ z₂ : E₀ → Bool⦄, z₁ ≤ z₂ →
      ∀ a b, (ce.fullGraph z₁).Adj a b → (ce.fullGraph z₂).Adj a b := by
    intro z₁ z₂ hle a b hab
    obtain ⟨hne, hrel | hrel⟩ := (SimpleGraph.fromRel_adj ..).1 hab
    · refine (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inl ?_⟩
      rcases a with (e | i) | s₁ <;> rcases b with (e' | j) | s₂
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e'
      · exact hrel
      · exact hrel
      · exact Empty.elim e'
      · exact hrel
      · exact hg hle _ _ hrel
    · refine (SimpleGraph.fromRel_adj ..).2 ⟨hne, .inr ?_⟩
      rcases b with (e | i) | s₁ <;> rcases a with (e' | j) | s₂
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e'
      · exact hrel
      · exact hrel
      · exact Empty.elim e'
      · exact hrel
      · exact hg hle _ _ hrel
  have hview_mono : ∀ (S : Finset (Fin m)) (W : (i : Fin m) → Finset (Fin (n i)))
      ⦃z₁ z₂ : E₀ → Bool⦄, z₁ ≤ z₂ → ce.viewObs z₁ S W ≤ ce.viewObs z₂ S W :=
    fun S W z₁ z₂ hle =>
      ⟨le_rfl, fun _ _ hxy =>
        Setoid.eqvGen_mono (fun a b ⟨hab, ha, hb⟩ => ⟨hfull_mono hle a b hab, ha, hb⟩) hxy⟩
  have hanti : ∀ S (f : PortObs m Empty → ℝ), Antitone f →
      Antitone (ce.condPatternExp S f) := by
    intro S f hf z₁ z₂ hle
    dsimp only [ContactExperiment.condPatternExp]
    refine sum_le_sum fun W _ => ?_
    have hp_eq : ∏ i, ce.activeWordProb z₂ i (W i) = ∏ i, ce.activeWordProb z₁ i (W i) :=
      prod_congr rfl fun i _ => hactive_eq z₂ z₁ i (W i)
    rw [hp_eq]
    exact mul_le_mul_of_nonneg_left (hf (hview_mono S W hle))
      (prod_nonneg fun i _ => ce.activeWordProb_nonneg z₁ i (hr_nn i) (W i))
  intro S₁ S₂ f₁ f₂ hf₁ hf₂
  exact bernCov_nonneg_of_antitone hp₀ (hanti S₁ f₁ hf₁) (hanti S₂ f₂ hf₂)

end Percolation.SmallDefinable
