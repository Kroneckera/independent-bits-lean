/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.BaseNet.Monitors

/-!
# Calibration with the monitors muted

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-- Marginalization of a function of `(sites, switch)` under an arbitrary `BaseE K` bias vector
constant on `.site`. Keeping `pN`, `tS` and `q` symbolic prevents kernel unfolding of large powers
in `exactA`. -/
private lemma bernExp_baseE_ports {K : ℕ} (pN : BaseE K → ℝ) (tS q : ℝ)
    (hsite : ∀ u, pN (.site u) = tS) (hsw : pN .switch = q)
    (F : ((Σ _i : Fin 18, Fin K) → Bool) → Bool → ℝ) :
    bernExp pN (fun ω => F (fun u => ω (.site u)) (ω .switch)) =
      q * bernExp (fun _ : Σ _i : Fin 18, Fin K => tS) (fun σ => F σ true) +
      (1 - q) * bernExp (fun _ : Σ _i : Fin 18, Fin K => tS) (fun σ => F σ false) := by
  let : DecidableEq (Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars) := Classical.decEq _
  let e : ((Σ _i : Fin 18, Fin K) ⊕ Unit) ⊕ (Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars) ≃ BaseE K :=
    { toFun
        | .inl (.inl u) => .site u
        | .inl (.inr ()) => .switch
        | .inr (.inl p) => .monPort p
        | .inr (.inr (.inl ())) => .monSwitch
        | .inr (.inr (.inr k)) => .scalar k
      invFun
        | .site u => .inl (.inl u)
        | .switch => .inl (.inr ())
        | .monPort p => .inr (.inl p)
        | .monSwitch => .inr (.inr (.inl ()))
        | .scalar k => .inr (.inr (.inr k))
      left_inv := fun y => by rcases y with (u | ⟨⟩) | (p | (⟨⟩ | k)) <;> rfl
      right_inv := fun y => by cases y <;> rfl }
  have h1 : bernExp pN (fun ω => F (fun u => ω (.site u)) (ω .switch)) =
      bernExp (pN ∘ e) (fun τ => F (fun u => τ (.inl (.inl u))) (τ (.inl (.inr ())))) :=
    bernExp_comp_equiv e pN (fun τ => F (fun u => τ (.inl (.inl u))) (τ (.inl (.inr ()))))
  have hp_split : pN ∘ e =
      Sum.elim (Sum.elim (fun _ : Σ _i : Fin 18, Fin K => tS) (fun _ : Unit => q))
        (fun r : Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars => pN (e (.inr r))) :=
    funext fun z => by
      rcases z with (u | ⟨⟩) | (p | (⟨⟩ | k))
      · exact hsite u
      · exact hsw
      · rfl
      · rfl
      · rfl
  rw [h1, hp_split]
  have h2 := bernExp_comp_inl
    (p := Sum.elim (fun _ : Σ _i : Fin 18, Fin K => tS) (fun _ : Unit => q))
    (q := fun r : Port18 ⊕ Unit ⊕ Fin siteMainUsedScalars => pN (e (.inr r)))
    (f := fun τ => F (fun u => τ (.inl u)) (τ (.inr ())))
  refine h2.trans ?_
  rw [bernExp_sumElim]
  have hunit : ∀ σ : (Σ _i : Fin 18, Fin K) → Bool,
      bernExp (fun _ : Unit => q) (fun z =>
        F (fun u => Sum.elim σ z (.inl u)) (Sum.elim σ z (.inr ()))) =
      q * F σ true + (1 - q) * F σ false := fun σ => by
    unfold bernExp bernWeight
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
    simp
  simp_rw [hunit, bernExp_add, bernExp_const_mul]

/-- Marginalization of a function of `(sites, switch)` under `baseBiasNoMon`. -/
private lemma bernExp_baseBiasNoMon_ports (g : ℕ) (H : ℤ) (K : ℕ) (x : ℝ)
    (F : ((Σ _i : Fin 18, Fin K) → Bool) → Bool → ℝ) :
    bernExp (baseBiasNoMon g H K x)
      (fun ω => F (fun u => ω (.site u)) (ω .switch)) =
    let t := (exactA g H ((K : ℝ)⁻¹) x) ^ 2
    let q := (exactA g H ((K : ℝ)⁻¹) x) ^ 128
    q * bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t) (fun σ => F σ true) +
    (1 - q) * bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t) (fun σ => F
      σ false) :=
  bernExp_baseE_ports (baseBiasNoMon g H K x) _ _ (fun _ => rfl) rfl F

/-- Product-of-ports helper: probability that port `p` is active is `t`, and that two distinct
ports `p₁ ≠ p₂` are both inactive is `(1 - t) ^ 2`. -/
private lemma bernExp_sites_port_probs {K : ℕ} (hK : 1 ≤ K) {t : ℝ} (ht1 : t ≤ 1) :
    let pS := fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t
    (∀ i : Fin 18,
      bernExp pS (fun σ => if ∃ c : Fin K, σ ⟨i, c⟩ = true then (1 : ℝ) else 0) = t) ∧
    (∀ i j : Fin 18, i ≠ j →
      bernExp pS (fun σ =>
        if (∀ c : Fin K, σ ⟨i, c⟩ = false) ∧ (∀ c : Fin K, σ ⟨j, c⟩ = false)
        then (1 : ℝ) else 0) = (1 - t) ^ 2) := by
  dsimp only
  set pS := fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t
  let eqv : ((Σ _i : Fin 18, Fin K) → Bool) ≃ ((i : Fin 18) → Fin K → Bool) :=
    { toFun := fun σ i c => σ ⟨i, c⟩
      invFun := fun τ u => τ u.1 u.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hwt : ∀ τ : (i : Fin 18) → Fin K → Bool,
      bernWeight pS (eqv.symm τ) = ∏ i : Fin 18, bernWeight (fun _ : Fin K => SiteRegister.siteProb
        K t) (τ i) :=
    fun τ => by rw [bernWeight, Fintype.prod_sigma]; rfl
  have hfalse_wt : bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) (fun _ => false) =
      1 - t := by
    simp only [bernWeight, Bool.false_eq_true, ↓reduceIte]
    rw [prod_const, card_univ, Fintype.card_fin, SiteRegister.one_sub_siteProb_pow hK ht1]
  have hsum_all : ∑ τi : Fin K → Bool, bernWeight (fun _ : Fin K => SiteRegister.siteProb
      K t) τi = 1 :=
    sum_bernWeight _
  have hsum_act : ∑ τi : Fin K → Bool,
      bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τi *
        (if ∃ c : Fin K, τi c = true then (1 : ℝ) else 0) = t := by
    have h1 : ∑ τi : Fin K → Bool, bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τi *
          (if ∃ c : Fin K, τi c = true then (1 : ℝ) else 0) +
        bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) (fun _ => false) = 1 := by
      conv_rhs => rw [← hsum_all, ← sum_erase_add _ _ (mem_univ (fun _ : Fin K => false))]
      conv_lhs =>
        arg 1
        rw [← sum_erase_add _ _ (mem_univ (fun _ : Fin K => false))]
      have h0 : bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) (fun _ => false) *
          (if ∃ c : Fin K, (fun _ : Fin K => false) c = true then (1 : ℝ) else 0) = 0 := by simp
      rw [h0, add_zero]; congr 1
      refine sum_congr rfl fun τi hτi => ?_
      have hex : ∃ c : Fin K, τi c = true := by
        by_contra hn'; push Not at hn'
        exact (mem_erase.1 hτi).1 (funext fun c => Bool.eq_false_iff.2 (hn' c))
      simp [hex]
    linarith only [h1, hfalse_wt]
  have hsum_inact : ∑ τi : Fin K → Bool,
      bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τi *
        (if ∀ c : Fin K, τi c = false then (1 : ℝ) else 0) = 1 - t := by
    rw [sum_eq_single (fun _ : Fin K => false)]
    · simp [hfalse_wt]
    · intro τi _ hne
      have hnot : ¬∀ c : Fin K, τi c = false := fun h => hne (funext h)
      simp [hnot]
    · intro h; exact absurd (mem_univ _) h
  constructor
  · intro i
    let fi : Fin 18 → (Fin K → Bool) → ℝ := fun r τr =>
      if r = i then (if ∃ c : Fin K, τr c = true then 1 else 0) else 1
    rw [bernExp, ← Equiv.sum_comp eqv.symm]
    have hfac : ∀ τ : (r : Fin 18) → Fin K → Bool,
        bernWeight pS (eqv.symm τ) * (if ∃ c : Fin K, (eqv.symm τ) ⟨i, c⟩ =
          true then (1 : ℝ) else 0) =
        ∏ r : Fin 18, bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) (τ r) * fi r (τ r) :=
          fun τ => by
      rw [hwt, prod_mul_distrib]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ i)]
      have hrest : ∏ r ∈ univ.erase i, fi r (τ r) = 1 :=
        prod_eq_one fun r hr => by simp [fi, (mem_erase.1 hr).1]
      rw [hrest, mul_one]; simp [fi, eqv]
    simp_rw [hfac]
    have hps := Fintype.prod_sum (fun (r : Fin 18) (τr : Fin K → Bool) =>
      bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τr * fi r τr)
    rw [← hps, ← mul_prod_erase univ _ (mem_univ i)]
    have hrest : ∏ r ∈ univ.erase i, ∑ τr : Fin K → Bool,
        bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τr * fi r τr = 1 :=
      prod_eq_one fun r hr => by
        simp [fi, (mem_erase.1 hr).1, hsum_all]
    rw [hrest, mul_one]; simp only [fi, ↓reduceIte, hsum_act]
  · intro i j hij
    let fi : Fin 18 → (Fin K → Bool) → ℝ := fun r τr =>
      if r = i ∨ r = j then (if ∀ c : Fin K, τr c = false then 1 else 0) else 1
    rw [bernExp, ← Equiv.sum_comp eqv.symm]
    have hfac : ∀ τ : (r : Fin 18) → Fin K → Bool,
        bernWeight pS (eqv.symm τ) *
          (if (∀ c : Fin K, (eqv.symm τ) ⟨i, c⟩ = false) ∧
              (∀ c : Fin K, (eqv.symm τ) ⟨j, c⟩ = false) then (1 : ℝ) else 0) =
        ∏ r : Fin 18, bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) (τ r) * fi r (τ r) :=
          fun τ => by
      rw [hwt, prod_mul_distrib]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
      have hrest : ∏ r ∈ (univ.erase i).erase j, fi r (τ r) = 1 :=
        prod_eq_one fun r hr => by
          simp [fi, (mem_erase.1 hr).1, (mem_erase.1 (mem_erase.1 hr).2).1]
      rw [hrest, mul_one]
      simp only [fi, eqv, Equiv.coe_fn_symm_mk, true_or, or_true, ↓reduceIte]
      by_cases h1 : ∀ c : Fin K, τ i c = false <;> by_cases h2 : ∀ c : Fin K, τ j c = false <;>
        simp [h1, h2]
    simp_rw [hfac]
    have hps := Fintype.prod_sum (fun (r : Fin 18) (τr : Fin K → Bool) =>
      bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τr * fi r τr)
    rw [← hps, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    have hrest : ∏ r ∈ (univ.erase i).erase j, ∑ τr : Fin K → Bool,
        bernWeight (fun _ : Fin K => SiteRegister.siteProb K t) τr * fi r τr = 1 :=
      prod_eq_one fun r hr => by
        simp [fi, (mem_erase.1 hr).1, (mem_erase.1 (mem_erase.1 hr).2).1, hsum_all]
    rw [hrest, mul_one]
    simp only [fi, true_or, or_true, ↓reduceIte, hsum_inact, sq]

/-- Exact monitor-free calibration and alternating-sum identities in `baseNet`. -/
theorem baseNet_noMon_cal_exact {n b g K : ℕ} (hn : b + siteMainOverhead ≤ n)
    (thresh : Fin b → Fin (K + 1)) (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H) (hK : 1 ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    let μN := (baseNet hn thresh).termLaw baseEmb (baseBiasNoMon g H K x)
    let a := exactA g H ((K : ℝ)⁻¹) x
    let t := a ^ 2
    let q := a ^ 128
    (∀ p : Port18,
      let bP : Fin n := ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      let aP : Fin n := ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      let cP : Fin n := ⟨coreC p, (coreC_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
      let uV : Fin n := ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
      connProb μN bP aP = t ∧ connProb μN bP cP = t ∧ connProb μN aP cP = t ∧
      connProb μN uV aP = q ∧ connProb μN uV bP = q * t) ∧
    (∀ i j : Fin 18, i < j →
      let xi := port18Equiv.symm i; let xj := port18Equiv.symm j
      let aᵢ : Fin n := ⟨coreA xi, (coreA_lt xi).trans (by unfold siteMainOverhead at hn; omega)⟩
      let bᵢ : Fin n := ⟨coreB xi, (coreB_lt xi).trans (by unfold siteMainOverhead at hn; omega)⟩
      let aⱼ : Fin n := ⟨coreA xj, (coreA_lt xj).trans (by unfold siteMainOverhead at hn; omega)⟩
      let bⱼ : Fin n := ⟨coreB xj, (coreB_lt xj).trans (by unfold siteMainOverhead at hn; omega)⟩
      connProb μN aᵢ aⱼ - connProb μN aᵢ bⱼ - connProb μN bᵢ aⱼ + connProb μN bᵢ bⱼ =
        q * (1 - t) ^ 2) := by
  classical
  dsimp only
  set G₀ := baseNet hn thresh
  set pN := baseBiasNoMon g H K x
  set a := exactA g H ((K : ℝ)⁻¹) x
  set t := a ^ 2
  set q := a ^ 128
  have hs0 : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hK)
  have hs1 : (K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  have ha_sm : a ≤ 1 / 1000000 := exactA_le_small hg hH ⟨hs0.le, hs1⟩ ⟨hx0.le, hx1⟩
  have ht1 : t ≤ 1 := by
    have ha0 : 0 ≤ a := exactA_nonneg hH hs0.le hx0.le
    nlinarith only [ha_sm, ha0]
  have hpr := bernExp_sites_port_probs hK ht1
  dsimp only at hpr
  have hmon_of_zero : ∀ ω : BaseE K → Bool, (∀ e, pN e = 0 → ω e = false) →
      (∀ p, ω (.monPort p) = false) ∧ ω .monSwitch = false := fun ω h0 =>
    ⟨fun p => h0 (.monPort p) rfl, h0 .monSwitch rfl⟩
  have htot1 : bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t)
      (fun _ => (1 : ℝ)) = 1 :=
    bernExp_const _ 1
  constructor
  · intro p
    set bP : Fin n := ⟨coreB p, (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    set aP : Fin n := ⟨coreA p, (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    set cP : Fin n := ⟨coreC p, (coreC_lt p).trans (by unfold siteMainOverhead at hn; omega)⟩
    set uV : Fin n := ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
    have hact_prob : ∀ (u v : Fin n),
        (∀ ω, ((∀ r, ω (.monPort r) = false) ∧ ω .monSwitch = false) →
          (G₀.conn ω (.inl u) (.inl v) ↔ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true)) →
        connProb (G₀.termLaw baseEmb pN) u v = t := fun u v hiff => by
      rw [connProb_termLaw, bernProb_def]
      rw [bernExp_congr_of_pinned (p := pN)
        (g := fun ω => if ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true then (1 : ℝ) else 0)
        fun ω h0 _ => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb]
          by_cases h : ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true
          · rw [ite_eq_left ((hiff ω (hmon_of_zero ω h0)).2 h), ite_eq_left h]
          · rw [ite_eq_right (mt (hiff ω (hmon_of_zero ω h0)).1 h), ite_eq_right h]]
      have hm := bernExp_baseBiasNoMon_ports g H K x
        (fun σ _ => if ∃ c : Fin K, σ ⟨port18Equiv p, c⟩ = true then (1 : ℝ) else 0)
      dsimp only at hm; rw [hm, hpr.1 (port18Equiv p)]; ring
    refine ⟨hact_prob bP aP fun ω h => (port_active_of_noMon hn thresh h p).1,
      hact_prob bP cP fun ω h => (port_active_of_noMon hn thresh h p).2.1,
      hact_prob aP cP fun ω h => (port_active_of_noMon hn thresh h p).2.2.1, ?_, ?_⟩
    · rw [connProb_termLaw, bernProb_def]
      rw [bernExp_congr_of_pinned (p := pN)
        (g := fun ω => if ω .switch = true then (1 : ℝ) else 0) fun ω h0 _ => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb]
          have hiff := ((switch_noMon_exact hn thresh (hmon_of_zero ω h0)).1 p).1
          by_cases h : ω .switch = true
          · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]]
      have hm := bernExp_baseBiasNoMon_ports g H K x (fun _ b => if b = true then (1 : ℝ) else 0)
      dsimp only at hm
      rw [hm, bernExp_const, bernExp_const]; simp; ring
    · rw [connProb_termLaw, bernProb_def]
      rw [bernExp_congr_of_pinned (p := pN)
        (g := fun ω => if ω .switch = true ∧ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true
          then (1 : ℝ) else 0) fun ω h0 _ => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb]
          have hiff := ((switch_noMon_exact hn thresh (hmon_of_zero ω h0)).1 p).2
          by_cases h : ω .switch = true ∧ ∃ c : Fin K, ω (.site ⟨port18Equiv p, c⟩) = true
          · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]]
      have hm := bernExp_baseBiasNoMon_ports g H K x
        (fun σ b => if b = true ∧ ∃ c : Fin K, σ ⟨port18Equiv p, c⟩ = true then (1 : ℝ) else 0)
      dsimp only at hm
      have h0f : bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t)
          (fun σ => if false = true ∧ ∃ c : Fin K, σ ⟨port18Equiv p, c⟩ =
            true then (1 : ℝ) else 0) = 0 := by
        simp [bernExp_const]
      have h1t : bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t)
          (fun σ => if true = true ∧ ∃ c : Fin K, σ ⟨port18Equiv p, c⟩ = true then (1 : ℝ) else 0) =
            t := by
        simpa using hpr.1 (port18Equiv p)
      rw [hm, h1t, h0f]; ring
  · intro i j hij
    set xi := port18Equiv.symm i; set xj := port18Equiv.symm j
    set aᵢ : Fin n := ⟨coreA xi, (coreA_lt xi).trans (by unfold siteMainOverhead at hn; omega)⟩
    set bᵢ : Fin n := ⟨coreB xi, (coreB_lt xi).trans (by unfold siteMainOverhead at hn; omega)⟩
    set aⱼ : Fin n := ⟨coreA xj, (coreA_lt xj).trans (by unfold siteMainOverhead at hn; omega)⟩
    set bⱼ : Fin n := ⟨coreB xj, (coreB_lt xj).trans (by unfold siteMainOverhead at hn; omega)⟩
    have hne : xi ≠ xj := fun h => hij.ne (port18Equiv.symm.injective h)
    simp only [connProb_termLaw, bernProb_def, ← bernExp_sub, ← bernExp_add]
    rw [bernExp_congr_of_pinned (p := pN)
      (g := fun ω => if ω .switch = true ∧
          (∀ c : Fin K, ω (.site ⟨i, c⟩) = false) ∧ (∀ c : Fin K, ω (.site ⟨j, c⟩) = false)
        then (1 : ℝ) else 0) fun ω h0 _ => by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, baseEmb]
        have hsw := (switch_noMon_exact hn thresh (hmon_of_zero ω h0)).2 xi xj hne
        have hi_eq : port18Equiv xi = i := Equiv.apply_symm_apply _ _
        have hj_eq : port18Equiv xj = j := Equiv.apply_symm_apply _ _
        rw [hi_eq, hj_eq] at hsw
        convert hsw using 1]
    have hm := bernExp_baseBiasNoMon_ports g H K x
      (fun σ b => if b = true ∧ (∀ c : Fin K, σ ⟨i, c⟩ = false) ∧
        (∀ c : Fin K, σ ⟨j, c⟩ = false) then (1 : ℝ) else 0)
    dsimp only at hm
    have h0f : bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t)
        (fun σ => if false = true ∧ (∀ c : Fin K, σ ⟨i, c⟩ = false) ∧
          (∀ c : Fin K, σ ⟨j, c⟩ = false) then (1 : ℝ) else 0) = 0 := by
      simp [bernExp_const]
    have h1t : bernExp (fun _ : Σ _i : Fin 18, Fin K => SiteRegister.siteProb K t)
        (fun σ => if true = true ∧ (∀ c : Fin K, σ ⟨i, c⟩ = false) ∧
          (∀ c : Fin K, σ ⟨j, c⟩ = false) then (1 : ℝ) else 0) = (1 - t) ^ 2 := by
      simpa using hpr.2 i j hij.ne
    rw [hm, h1t, h0f]; ring

end Percolation.SiteMain
