/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Sound.Roles

/-!
# Approximating an output connection by a conditional hit

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-- A calibrated output connection approximates the corresponding scaled hit probability. -/
lemma abs_connProb_out_sub_t_mul_outputHit_le {n : ℕ} (hn : siteMainOverhead ≤ n)
    {o : Fin n} (ho : siteMainCoreCount ≤ o.val) {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) (f : Fin n → V) {p : E → ℝ} (hp_bias : IsBias p)
    {a s : ℝ} (hp : RulerParams a s)
    (ce₀ : ContactExperiment 18
      (siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).L
      (fun i : Fin 18 => connProb (G.termLaw f p)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).B i)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).A i)))
    (ht_close : ∀ i : Fin 18,
      |connProb (G.termLaw f p)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).B i)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).A i) - a ^ 2| ≤
        a ^ 480 / 500)
    (ht : ∀ i : Fin 18,
      connProb (G.termLaw f p)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).B i)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).A i) ∈
        Set.Icc (0 : ℝ) (2 / 3))
    (ht' : ∀ _ : Fin 18, a ^ 2 ∈ Set.Icc (0 : ℝ) (2 / 3))
    (hleak : lawProb (G.termLaw f p)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).toPortTriple.leakEvent
          (port18Equiv outPortX0)) ≤ (a ^ 80) ^ 4 ∧
      lawProb (G.termLaw f p)
        ((siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).toPortTriple.leakEvent
          (port18Equiv outPortY0)) ≤ (a ^ 80) ^ 4)
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs 18
        (siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).L,
        |(siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)).toPortTriple.obsLaw
          G f p y - ce₀.obsLaw y| ≤ 10000 * (18 : ℝ) ^ 2 * a ^ 80)
    {x : Port18} (hx : x = outPortX0 ∨ x = outPortY0) :
    let pm := siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)
    let ce := ce₀.adjustRates ht ht'
    let oL : pm.L := ⟨o, by simp [pm, siteMainCoreData]⟩
    |connProb (G.termLaw f p) (pm.B (port18Equiv x)) o - a ^ 2 * outputHit ce oL x| ≤
      40 * a ^ 4 := by
  classical
  dsimp only
  let pm := siteMainCoreData n hn (some o) (fun o' h => by cases h; exact ho)
  let μ := G.termLaw f p
  let ce := ce₀.adjustRates ht ht'
  set k : Fin 18 := port18Equiv x
  let oL : pm.L := ⟨o, by simp [pm, siteMainCoreData]⟩
  have ha_sm := a_le_inv_million hp
  have ha2_sm : a ^ 2 ≤ (1000000 : ℝ)⁻¹ := a_pow_le_inv_million hp (by omega)
  have hleak_k : lawProb μ (pm.toPortTriple.leakEvent k) ≤ a ^ 320 := by
    have hpow : (a ^ 80) ^ 4 = a ^ 320 := by rw [← pow_mul]
    rcases hx with rfl | rfl
    · exact hleak.1.trans_eq hpow
    · exact hleak.2.trans_eq hpow
  let φ_on : PortObs 18 pm.L → ℝ := fun y =>
    if y.1 k = true ∧ y.2 (.inl oL) (.inr k) then 1 else 0
  have hstep1 : |connProb μ (pm.B k) o - ∑ y, pm.toPortTriple.obsLaw G f p y * φ_on y| ≤
      a ^ 320 := by
    rw [connProb_termLaw, bernProb_def, PortTriple.sum_obsLaw_mul, ← bernExp_sub]
    have hsub_le : ∀ ω, |({ω' | G.conn ω' (f (pm.B k)) (f o)}.indicator (1 : (E → Bool) → ℝ) ω) -
        φ_on (pm.toPortTriple.obs G f ω)| ≤
        ({ω' | G.termPartition f ω' ∈ pm.toPortTriple.leakEvent k}.indicator
          (1 : (E → Bool) → ℝ) ω) := fun ω => by
      have ho_conn : (pm.toPortTriple.obs G f ω).2 (.inl oL) (.inr k) ↔
          G.conn ω (f (pm.B k)) (f o) := by
        change G.conn ω (f o) (f (pm.B k)) ↔ G.conn ω (f (pm.B k)) (f o)
        exact ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩
      have hg_conn : (pm.toPortTriple.obs G f ω).1 k = true ↔
          G.conn ω (f (pm.B k)) (f (pm.A k)) := by
        change decide (G.conn ω (f (pm.B k)) (f (pm.A k))) = true ↔ _
        exact decide_eq_true_iff
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, φ_on]
      by_cases hc : G.conn ω (f (pm.B k)) (f o)
      · by_cases hg : G.conn ω (f (pm.B k)) (f (pm.A k))
        · have h1 : (pm.toPortTriple.obs G f ω).1 k = true ∧
              (pm.toPortTriple.obs G f ω).2 (.inl oL) (.inr k) := ⟨hg_conn.2 hg, ho_conn.2 hc⟩
          rw [ite_eq_left hc, ite_eq_left h1, sub_self, abs_zero]
          split_ifs <;> norm_num
        · have h1 : ¬((pm.toPortTriple.obs G f ω).1 k = true ∧
              (pm.toPortTriple.obs G f ω).2 (.inl oL) (.inr k)) := fun h => hg (hg_conn.1 h.1)
          have hlk : G.termPartition f ω ∈ pm.toPortTriple.leakEvent k :=
            ⟨hg, .inr ⟨o, oL.property, hc⟩⟩
          rw [ite_eq_left hc, ite_eq_right h1, ite_eq_left hlk, sub_zero, abs_one]
      · have h1 : ¬((pm.toPortTriple.obs G f ω).1 k = true ∧
            (pm.toPortTriple.obs G f ω).2 (.inl oL) (.inr k)) := fun h => hc (ho_conn.1 h.2)
        rw [ite_eq_right hc, ite_eq_right h1, sub_self, abs_zero]
        split_ifs <;> norm_num
    have habs_be : ∀ g : (E → Bool) → ℝ, |bernExp p g| ≤ bernExp p (fun ω => |g ω|) := fun g =>
      (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun ω _ => by
        rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hp_bias ω)])
    calc |bernExp p _| ≤ bernExp p (fun ω => |({ω' | G.conn ω' (f (pm.B k)) (f o)}.indicator
            (1 : (E → Bool) → ℝ) ω) - φ_on (pm.toPortTriple.obs G f ω)|) := habs_be _
      _ ≤ bernExp p ({ω' | G.termPartition f ω' ∈ pm.toPortTriple.leakEvent k}.indicator 1) :=
          bernExp_mono hp_bias hsub_le
      _ = lawProb μ (pm.toPortTriple.leakEvent k) := by rw [lawProb_termLaw, bernProb_def]
      _ ≤ a ^ 320 := hleak_k
  have hφ_abs : ∀ y, |φ_on y| ≤ 1 := fun y => by dsimp [φ_on]; split_ifs <;> norm_num
  have hstep2a := abs_sum_obsLaw_sub_ce_exp_le pm.toPortTriple G f p ce₀ hTV hφ_abs
  have hstep2b : |ce₀.exp φ_on - ce.exp φ_on| ≤ 6 * (18 * (a ^ 480 / 500)) := by
    have hsub : ce₀.exp φ_on - ce.exp φ_on =
        ce₀.envExp (fun z : ce₀.Env => ce₀.condExp φ_on z -
          (ce₀.adjustRates ht ht').condExp φ_on z) :=
      (ce₀.envExp_sub (ce₀.condExp φ_on) ((ce₀.adjustRates ht ht').condExp φ_on)).symm
    rw [hsub]
    refine (ce₀.abs_envExp_le _).trans ?_
    calc ce₀.envExp (fun z => |ce₀.condExp φ_on z - (ce₀.adjustRates ht ht').condExp φ_on z|)
        ≤ ce₀.envExp (fun _ => 6 * (18 * (a ^ 480 / 500))) := ce₀.envExp_mono fun z =>
          (ce₀.abs_condExp_adjustRates_sub_le ht ht' hφ_abs z).trans
            (mul_le_mul_of_nonneg_left
              ((sum_le_sum fun i _ => ht_close i).trans_eq (by simp)) (by norm_num))
      _ = 6 * (18 * (a ^ 480 / 500)) := ce₀.envExp_const _
  have hstep3 : |ce.exp φ_on - a ^ 2 * outputHit ce oL x| ≤ 34 * a ^ 4 :=
    abs_ce_exp_out_sub_t_mul_outputHit_le hp.a_pos ha2_sm ce oL x
  have hsmall : a ^ 320 + 2 * (10000 * (18 : ℝ) ^ 2 * a ^ 80) + 6 * (18 * (a ^ 480 / 500)) ≤
      6 * a ^ 4 := by
    have h320 : a ^ 320 ≤ a ^ 4 := a_pow_le_pow hp (by omega)
    have h480 : a ^ 480 ≤ a ^ 4 := a_pow_le_pow hp (by omega)
    have h80 : 2 * (10000 * (18 : ℝ) ^ 2 * a ^ 80) ≤ a ^ 4 := by
      have hsp : a ^ 80 = a ^ 4 * a ^ 76 := by rw [← pow_add]
      have ha76 : a ^ 76 ≤ ((1000000 : ℝ)⁻¹) ^ 2 :=
        (a_pow_le_pow hp (by omega : 2 ≤ 76)).trans (pow_le_pow_left₀ hp.a_pos.le ha_sm 2)
      rw [hsp]; nlinarith only [ha76, pow_nonneg hp.a_pos.le 4]
    nlinarith only [h320, h480, h80, pow_nonneg hp.a_pos.le 4]
  have t1 := abs_sub_le (connProb μ (pm.B k) o)
    (∑ y, pm.toPortTriple.obsLaw G f p y * φ_on y) (a ^ 2 * outputHit ce oL x)
  have t2 := abs_sub_le (∑ y, pm.toPortTriple.obsLaw G f p y * φ_on y)
    (ce₀.exp φ_on) (a ^ 2 * outputHit ce oL x)
  have t3 := abs_sub_le (ce₀.exp φ_on) (ce.exp φ_on) (a ^ 2 * outputHit ce oL x)
  linarith only [t1, t2, t3, hstep1, hstep2a, hstep2b, hstep3, hsmall]

end Percolation.SiteMain
