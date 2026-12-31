/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Clock.WordRetention
public import Percolation.Tools.Probability.MarkedPoisson.Superpose
public import Percolation.Influence.Clock.Step.Reference
public import Percolation.Influence.HyperedgeClock.Clock.Swap
public import Percolation.Influence.Clock.Step.Screen

/-!
# Freshness of the two-stage hyperedge disclosure

At a fixed age the first disclosure chooses one of finitely many vectors of cutoffs. On each
fibre the choice and any weight read at the first disclosure ignore all marks below those
cutoffs. Splitting once at the fixed vector therefore gives an independent residual word.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {E V : Type*} [Fintype E] [DecidableEq E] {r T : E → ℝ}

/-! ### One fixed vector of cutoffs -/

omit [Fintype E] in
private theorem measurable_above_test [Finite E] (T : E → ℝ) (F : (E → Bool) → ℝ)
    (m : ℕ) (π : Fin m → E) : Measurable fun u : Fin m → ℝ =>
      F (wordOccupied (wordAbove T (List.ofFn fun k => (π k, u k)))) := by
  simp_rw [wordOccupied_wordAbove_ofFn]
  refine (measurable_of_countable F).comp (Measurable.of_eval fun e => measurable_to_bool ?_)
  simp only [Set.preimage, Set.mem_singleton_iff, discOpen_eq_true, measurableSet_setOfPred]
  exact Measurable.exists fun k => measurable_const.and
    (measurable_lt.comp (measurable_const.prodMk (measurable_pi_apply k)))

omit [Fintype E] [DecidableEq E] in
private theorem above_split {x y : List (E × ℝ)}
    (hx : ∀ p ∈ x, T p.1 < p.2) (hy : ∀ p ∈ y, p.2 ≤ T p.1) :
    wordAbove T (x ++ y) = x := by
  rw [wordAbove_append_le T x y hy, wordAbove, List.filter_eq_self]
  exact fun p hp => decide_eq_true (hx p hp)

private theorem integral_fixed_cut (hr : ∀ e, 0 ≤ r e) (ht : ∀ e, T e ∈ Set.Icc 0 1)
    {g : List (E × ℝ) → ℝ≥0∞} (hgf : ∀ w, g w ≠ ⊤)
    (hgp : ∀ w z, w.Perm z → g w = g z)
    (hgd : ∀ w z, (∀ p ∈ z, p.2 ≤ T p.1) → g (w ++ z) = g w)
    (hgm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (List.ofFn fun k => (π k, u k)))
    {Ψ : (E → Bool) → ℝ} (hΨ : ∀ ω, 0 ≤ Ψ ω) :
    (poissonLIntegral r fun w => g w * ENNReal.ofReal
      (bernExp (rateBias fun e => T e * r e) fun ω => Ψ (wordOccupied (wordAbove T w) ⊔ ω))) =
    poissonLIntegral r fun w => g w * ENNReal.ofReal (Ψ (wordOccupied w)) := by
  let F (x : E → Bool) := bernExp (rateBias fun e => T e * r e) fun ω => Ψ (x ⊔ ω)
  have left := poissonLIntegral_split_marks hr (fun e => (ht e).1) (fun e => (ht e).2)
    (F := fun w => g w * ENNReal.ofReal (F (wordOccupied (wordAbove T w))))
    (fun w z h => by rw [hgp w z h, wordOccupied_perm (wordAbove_perm T h)])
    (fun m π => (hgm m π).mul (measurable_above_test T F m π).ennreal_ofReal)
  have right := poissonLIntegral_split_marks hr (fun e => (ht e).1) (fun e => (ht e).2)
    (F := fun w => g w * ENNReal.ofReal (Ψ (wordOccupied w)))
    (fun w z h => by rw [hgp w z h, wordOccupied_perm h])
    (fun m π => by simp_rw [wordOccupied_ofFn]; exact (hgm m π).mul measurable_const)
  refine left.trans (Eq.trans ?_ right.symm)
  refine poissonLIntegral_congr_ae_pos _ fun m π hπ => ?_
  filter_upwards [ae_unitCubeMeas_mem_Ioo m] with u hu
  let x := (List.ofFn fun k => (π k, u k)).map fun p => (p.1, T p.1 + (1 - T p.1) * p.2)
  have hx : ∀ p ∈ x, T p.1 < p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hp := lt_of_le_of_ne (ht (π i)).2 (fun h => hπ i (by simp [h]))
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hp) (hu i).1)
  have hlow (l : ℕ) (ρ : Fin l → E) (v : Fin l → ℝ) (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1) :
      ∀ p ∈ (List.ofFn fun k => (ρ k, v k)).map (fun q => (q.1, T q.1 * q.2)), p.2 ≤ T p.1 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact mul_le_of_le_one_right (ht (ρ i)).1 (hv i).2.le
  have hr' (e : E) : 0 ≤ T e * r e := mul_nonneg (ht e).1 (hr e)
  calc
    _ = poissonLIntegral (fun e => T e * r e) (fun _ =>
        g x * ENNReal.ofReal (F (wordOccupied x))) := by
      refine poissonLIntegral_congr_ae _ fun l ρ => ?_
      filter_upwards [ae_unitCubeMeas_mem_Ioo l] with v hv
      rw [hgd x _ (hlow l ρ v hv), above_split hx (hlow l ρ v hv)]
    _ = g x * ENNReal.ofReal (F (wordOccupied x)) := poissonLIntegral_const hr' _
    _ = poissonLIntegral (fun e => T e * r e) (fun w =>
        g x * ENNReal.ofReal (Ψ (wordOccupied x ⊔ wordOccupied w))) := by
      rw [poissonLIntegral_const_mul _ (hgf x), poissonLIntegral_occupied_eq_bernExp hr'
        (Ψ := fun ω => Ψ (wordOccupied x ⊔ ω)) (fun _ => hΨ _)]
    _ = _ := by
      refine poissonLIntegral_congr_ae _ fun l ρ => ?_
      filter_upwards [ae_unitCubeMeas_mem_Ioo l] with v hv
      rw [hgd x _ (hlow l ρ v hv), wordOccupied_append, wordOccupied_map_snd (fun e t => T e * t)]
      rfl

private theorem marked_fixed_cut (hr : ∀ e, 0 ≤ r e) (ht : ∀ e, T e ∈ Set.Icc 0 1)
    {g : List (E × ℝ) → ℝ} {B : ℝ} (hg : ∀ w, g w ∈ Set.Icc 0 B)
    (hgp : ∀ w z, w.Perm z → g w = g z)
    (hgd : ∀ w z, (∀ p ∈ z, p.2 ≤ T p.1) → g (w ++ z) = g w)
    (hgm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (List.ofFn fun k => (π k, u k)))
    {Ψ : (E → Bool) → ℝ} {C : ℝ} (hΨ : ∀ ω, Ψ ω ∈ Set.Icc 0 C) :
    (markedPoissonExp r fun _ π _ u =>
      let w := List.ofFn fun k => (π k, u k)
      g w * bernExp (rateBias fun e => T e * r e) (fun ω => Ψ (wordOccupied (wordAbove T w) ⊔ ω))) =
    markedPoissonExp r fun _ π _ u => g (List.ofFn fun k => (π k, u k)) * Ψ (occupied π) := by
  have hB := (hg []).1.trans (hg []).2
  have hC := (hΨ ⊥).1.trans (hΨ ⊥).2
  let F (x : E → Bool) := bernExp (rateBias fun e => T e * r e) fun ω => Ψ (x ⊔ ω)
  have hp := isBias_rateBias (fun e => mul_nonneg (ht e).1 (hr e))
  have hF (x) : F x ∈ Set.Icc 0 C := ⟨bernExp_nonneg hp (fun _ => (hΨ _).1),
    (bernExp_mono hp (g := fun _ => C) fun _ => (hΨ _).2).trans_eq (bernExp_const _ _)⟩
  have h := integral_fixed_cut hr ht (g := fun w => ENNReal.ofReal (g w))
    (fun _ => ENNReal.ofReal_ne_top) (fun w z hp => congrArg _ (hgp w z hp))
    (fun w z hz => congrArg _ (hgd w z hz)) (fun m π => (hgm m π).ennreal_ofReal)
    (Ψ := Ψ) (fun ω => (hΨ ω).1)
  have bridge (f : List (E × ℝ) → ℝ) (hf : ∀ w, f w ∈ Set.Icc 0 C)
      (hm : ∀ (m : ℕ) (π : Fin m → E),
        Measurable fun u : Fin m → ℝ => f (List.ofFn fun k => (π k, u k))) :
      (markedPoissonExp r fun _ π _ u =>
        let w := List.ofFn fun k => (π k, u k)
        g w * f w) =
      (poissonLIntegral r fun w => ENNReal.ofReal (g w) * ENNReal.ofReal (f w)).toReal := by
    simp_rw [← ENNReal.ofReal_mul (hg _).1]
    exact markedPoissonExp_eq_toReal_poissonLIntegral hr (F := fun w => g w * f w)
      (mul_nonneg hB hC) (fun w => mul_nonneg (hg w).1 (hf w).1)
      (fun w => mul_le_mul (hg w).2 (hf w).2 (hf w).1 hB) (fun m π => (hgm m π).mul (hm m π))
  have hleft := bridge (fun w => F (wordOccupied (wordAbove T w))) (fun _ => hF _)
    (measurable_above_test T F)
  have hright := bridge (fun w => Ψ (wordOccupied w)) (fun _ => hΨ _)
    (fun _ _ => by simp_rw [wordOccupied_ofFn]; exact measurable_const)
  simp only [wordOccupied_ofFn] at hright
  exact hleft.trans ((congrArg ENNReal.toReal h).trans hright.symm)

/-! ### A finite partition by the chosen cutoffs -/

omit [DecidableEq E] in
private theorem exp_by_keep (hr : ∀ e, 0 ≤ r e) (S : Finset (E → ℝ))
    (K : List (E × ℝ) → E → ℝ) (hk : ∀ w, K w ∈ S)
    (hkm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => K (List.ofFn fun k => (π k, u k)))
    {g : List (E × ℝ) → ℝ} {B : ℝ} (hB : 0 ≤ B) (hg : ∀ w, g w ∈ Set.Icc 0 B)
    (hgm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (List.ofFn fun k => (π k, u k)))
    (F : (E → ℝ) → List (E × ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ T ∈ S, ∀ w, F T w ∈ Set.Icc 0 C)
    (hFm : ∀ T ∈ S, ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F T (List.ofFn fun k => (π k, u k))) :
    open scoped Classical in
    (markedPoissonExp r fun _ π _ u =>
      let w := List.ofFn fun k => (π k, u k)
      g w * F (K w) w) =
    ∑ T ∈ S, markedPoissonExp r fun _ π _ u =>
      let w := List.ofFn fun k => (π k, u k)
      (if K w = T then g w else 0) * F T w := by
  classical
  let f (T : E → ℝ) (m : ℕ) (π : Fin m → E) (u : Fin m → ℝ) :=
    let w := List.ofFn fun k => (π k, u k)
    (if K w = T then g w else 0) * F T w
  have hf (T) (ht : T ∈ S) (m) (π : Fin m → E) (u) : |f T m π u| ≤ B * C := by
    let w := List.ofFn fun k => (π k, u k)
    dsimp only [f]
    split
    · rw [abs_of_nonneg (mul_nonneg (hg w).1 (hF T ht w).1)]
      exact mul_le_mul (hg w).2 (hF T ht w).2 (hF T ht w).1 hB
    · rw [zero_mul, abs_zero]; exact mul_nonneg hB hC
  have hm (T) (ht : T ∈ S) (m) (π : Fin m → E) : Measurable (f T m π) :=
    (Measurable.ite (measurableSet_eq_fun (hkm m π) (measurable_const (a := T)))
      (hgm m π) measurable_const).mul (hFm T ht m π)
  have h := markedPoissonExp_sum_s hr S hf hm
  simp_rw [markedPoissonExp_swap_su] at h
  refine Eq.trans ?_ h
  apply congrArg (markedPoissonExp r)
  funext m π _ u
  simp only [f, ite_mul, zero_mul, sum_ite_eq, hk, ↓reduceIte]

variable (G : Network V E) (a b : V) (eqv : Setoid V)

/-- **Fixed-age freshness.** Given a bounded nonnegative weight determined by the first
observation, completing the final disclosure with independent bits at the retained rates
has the same weighted law as the original occupation. The rates may vanish, and either
censoring convention is allowed. -/
theorem markedPoissonExp_hcRetFrac_fresh_or (hr : ∀ e, 0 ≤ r e) (n : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (cens : Bool) {g : List (E × ℝ) → ℝ} {Bg : ℝ} (hBg : 0 ≤ Bg)
    (hg0 : ∀ w, 0 ≤ g w) (hgB : ∀ w, g w ≤ Bg) (hg_perm : ∀ w z, w.Perm z → g w = g z)
    (hg_dep : ∀ w z, (∀ p ∈ z, p.2 ≤ Real.exp (-L)) → g (w ++ z) = g w)
    (hg_meas : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => g (List.ofFn fun k => (π k, u k)))
    {Ψ : (E → Bool) → ℝ} (hΨ : ∀ ω, 0 ≤ Ψ ω) :
    (markedPoissonExp r fun _ π _ u =>
      g (List.ofFn fun k => (π k, u k)) *
        bernExp (rateBias fun e => retFrac G a b eqv n L cens π u e * r e)
          (fun ω => Ψ ((stepExposure G a b eqv n L cens π u).opened ⊔ ω))) =
    markedPoissonExp r fun _ π _ u => g (List.ofFn fun k => (π k, u k)) * Ψ (occupied π) := by
  classical
  let K (w : List (E × ℝ)) := (wordExposure G a b eqv n L cens w).keep
  let S := univ.image (fun (x : E → Bool) (e : E) =>
    if x e then Real.exp (-L) else if cens then Real.exp (-2 * L) else 0)
  have hk (w) : K w ∈ S := by
    refine mem_image.mpr ⟨fun e => decide (wordIsQualified G eqv a b w (Real.exp (-L))
      (stepThresh n L cens) e), mem_univ _, ?_⟩
    funext e
    simp only [K, wordExposure_keep, decide_eq_true_eq]
  have hkm (m) (π : Fin m → E) :
      Measurable fun u : Fin m → ℝ => K (List.ofFn fun k => (π k, u k)) := by
    simp only [K, wordExposure_ofFn]
    exact Measurable.of_eval fun e => (measurable_retFrac G a b eqv n cens π e).comp
      ((measurable_const (a := L)).prodMk measurable_id)
  have ht (T) (hT : T ∈ S) (e : E) : T e ∈ Set.Icc 0 (Real.exp (-L)) := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hT
    dsimp only
    split_ifs
    · exact ⟨(Real.exp_pos _).le, le_rfl⟩
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith only [hL])⟩
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  let C := univ.sup' univ_nonempty Ψ
  have hΨC (x) : Ψ x ∈ Set.Icc 0 C := ⟨hΨ x, le_sup' Ψ (mem_univ x)⟩
  have hC := (hΨ ⊥).trans (hΨC ⊥).2
  let F (T : E → ℝ) (w : List (E × ℝ)) := bernExp (rateBias fun e => T e * r e)
    fun ω => Ψ (wordOccupied (wordAbove T w) ⊔ ω)
  have hF (T) (hT : T ∈ S) (w) : F T w ∈ Set.Icc 0 C := by
    have hp := isBias_rateBias (fun e => mul_nonneg (ht T hT e).1 (hr e))
    exact ⟨bernExp_nonneg hp fun _ => hΨ _,
      (bernExp_mono hp (g := fun _ => C) fun _ => (hΨC _).2).trans_eq (bernExp_const _ _)⟩
  have split := exp_by_keep hr S K hk hkm hBg (fun w => ⟨hg0 w, hgB w⟩) hg_meas
  have lhs := split F hC hF (fun T _ => measurable_above_test T fun x =>
    bernExp (rateBias fun e => T e * r e) fun ω => Ψ (x ⊔ ω))
  have rhs := split (fun _ w => Ψ (wordOccupied w)) hC (fun _ _ w => hΨC _)
    (fun _ _ _ _ => by simp_rw [wordOccupied_ofFn]; exact measurable_const)
  simp only [wordOccupied_ofFn] at rhs
  refine Eq.trans ?_ (lhs.trans (Eq.trans ?_ rhs.symm))
  · apply congrArg (markedPoissonExp r)
    funext m π _ u
    dsimp only [F, K]
    rw [← wordExposure_opened, wordExposure_ofFn]
    rfl
  · refine sum_congr rfl fun T hT => ?_
    have ht1 (e) : T e ∈ Set.Icc 0 1 := ⟨(ht T hT e).1,
      (ht T hT e).2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))⟩
    refine marked_fixed_cut hr ht1 (g := fun w => if K w = T then g w else 0)
      (B := Bg) ?_ ?_ ?_ ?_ hΨC
    · intro w
      split
      · exact ⟨hg0 w, hgB w⟩
      · exact ⟨le_rfl, hBg⟩
    · intro w z h
      have he : K w = K z := wordExposure_keep_perm G a b eqv n L cens h
      rw [he, hg_perm w z h]
    · intro w z hz
      have h (p) (hp : p ∈ z) := (hz p hp).trans (ht T hT p.1).2
      have he : K (w ++ z) = K w := wordExposure_keep_append_le G a b eqv n L cens w z h
      rw [he, hg_dep w z h]
    · exact fun m π => Measurable.ite (measurableSet_eq_fun (hkm m π) measurable_const)
        (hg_meas m π) measurable_const

end Percolation.Influence.HyperedgeClock

/-! ### Sampling the observation and accounting for its cost -/

open BernoulliCube Finset ProbabilityTheory Percolation.Influence.Clock
open Real (exp log)

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*}

/-- Uniform initial offset followed by an exponential clock with a finite cutoff. -/
noncomputable def timing (n : ℝ) : Timing :=
  ⟨offsetLaw 12 32, hAlpha, hW, some (stepCutoff n)⟩

/-- Parameters of the reference experiment. -/
theorem timing_def (n : ℝ) : timing n = ⟨offsetLaw 12 32, hAlpha, hW, some (stepCutoff n)⟩ := rfl

/-- The ordinary exponential rate is strictly positive. -/
theorem hAlpha_pos : 0 < hAlpha := by unfold hAlpha; positivity

/-- There is no stopping loss in the first-port experiment. -/
def loss (_ : Sample E) : ℝ := 0

/-- The loss vanishes on every observation. -/
@[simp] theorem loss_apply (x : Sample E) : loss x = 0 := rfl

variable [DecidableEq E]

section Speed

variable (G : Network V E) (a b : V) (eqv : Setoid V) (j : PortLabel V E)

/-- The two-port test on the completed word, in the common clock interface. -/
noncomputable abbrev speed : Speed E := wordClockSpeed G a b eqv j

/-- On indexed placements the speed is the ordinary two-port test. -/
theorem speed_ofFn {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    speed G a b eqv j (List.ofFn fun k => (π k, u k)) = clockSpeed G a b eqv j π u :=
  wordClockSpeed_ofFn G a b eqv j π u

/-- The clock speed is in the unit interval on every word, even off the label event. -/
theorem speed_mem (w : List (E × ℝ)) (l : ℝ) : speed G a b eqv j w l ∈ Set.Icc 0 1 := by
  rw [← Placement.word_ofWord w, Placement.word, speed_ofFn]
  exact ⟨clockSpeed_nonneg .., clockSpeed_le_one ..⟩

/-- Joint measurability of speed in physical age and placement. -/
theorem measurable_speed [Countable E] : Measurable fun z : ℝ × Placement E =>
    speed G a b eqv j z.2.word z.1 := by
  refine Placement.measurable_prod_iff.mpr fun m π => ?_
  simp only [Placement.word_mk, speed_ofFn]
  exact measurable_clockSpeed_joint G a b eqv j π

end Speed

variable [Fintype V] [LinearOrder V] [Fintype E] {G : Network V E} {a b : V} {n : ℝ}
  (nd : ClockNode (hyperedgeModel G a b n) G a b)

/-- Outgoing volume is the total intensity retained by the disclosure. -/
noncomputable def outgoingVolume (x : Sample E) : ℝ :=
  ((wordExposure G a b nd.state.eqv n x.1.age x.1.2.2 x.2.word).child G nd.state).totalRate

open scoped Classical in
/-- The log charge beyond physical age. A censored, unqualified label pays the extra age
corresponding to its smaller retained interval. -/
noncomputable def cost (x : Sample E) (j : PortLabel V E) : ℝ :=
  hAlpha * x.1.2.1 - spent (speed G a b nd.state.eqv j) x.2.word x.1.1 x.1.age / hW -
    (if x.1.2.2 then 0 else log (hAlpha * hW)) +
    if x.1.2.2 then
      if wordIsQualified G nd.state.eqv a b x.2.word (exp (-x.1.age))
        (stepThresh n x.1.age true) j.edge then 0 else x.1.age
    else 0

/-- The first-port experiment at a public node. -/
noncomputable def step : Experiment (PortLabel V E) E (Sample E) :=
  experiment (timing n) (hyperedgeModel G a b n) nd.state (speed G a b nd.state.eqv)
    (outgoingVolume nd) loss (cost nd)

/-- Expansion in the common reference experiment. -/
theorem step_def : step nd =
    experiment (timing n) (hyperedgeModel G a b n) nd.state (speed G a b nd.state.eqv)
      (outgoingVolume nd) loss (cost nd) := rfl

/-- The exposure reads only the age, censoring bit and placement. -/
theorem step_exposure (x : Sample E) : ((step nd).obs x).exposure =
    stepExposure G a b nd.state.eqv n x.1.age x.1.2.2 x.2.2.1 x.2.2.2 := by
  change wordExposure G a b nd.state.eqv n x.1.age x.1.2.2 x.2.word = _
  rw [Placement.word, wordExposure_ofFn]

/-- Likelihood multiplier as a ratio of indexed clock weight to reference density. -/
theorem step_factor (x : Sample E) (j : PortLabel V E) : ((step nd).obs x).factor j =
    clockWeight G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.1 x.1.age x.1.2.2 /
      refDensity hAlpha x.1 := by
  change endpointWeight (timing n) (speed G a b nd.state.eqv j) x.1 x.2.word / _ = _
  simp only [endpointWeight, survival, spent, Placement.word, speed_ofFn]
  rfl

/-- The common residual state agrees with the ordinary step. -/
theorem step_residual (x : Sample E) : nd.residual ((step nd).obs x) =
    nextState G a b nd.state n x.1.age x.1.2.2 x.2.2.1 x.2.2.2 := by
  rw [ClockNode.residual, step_exposure, nextState]

/-- The volume is exactly the residual total rate. -/
theorem step_volume (x : Sample E) : (step nd).volume x =
    (nd.residual ((step nd).obs x)).totalRate := rfl

/-- No loss is deducted at a stop. -/
@[simp] theorem step_loss (x : Sample E) : (step nd).loss x = 0 := rfl

open scoped Classical in
/-- The indexed formula for the charge, with the same miss test as at the censoring atom. -/
theorem step_cost (x : Sample E) (j : PortLabel V E) : (step nd).cost x j =
    hAlpha * x.1.2.1 -
      clockCumul G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.1 x.1.age / hW -
      (if x.1.2.2 then 0 else log (hAlpha * hW)) +
      if x.1.2.2 then
        if isQualified G nd.state.eqv a b x.2.2.1 x.2.2.2 (exp (-x.1.age))
          (stepThresh n x.1.age true) j.edge then 0 else x.1.age
      else 0 := by
  change cost nd x j = _
  simp only [cost, spent, Placement.word, speed_ofFn, wordIsQualified_ofFn, clockCumul]

/-! ### Supported labels -/

/-- The multiplier is nonnegative for every placement, regardless of its support. -/
theorem step_factor_nonneg (x : Sample E) (j : PortLabel V E) :
    0 ≤ ((step nd).obs x).factor j := by
  rw [step_factor]
  refine div_nonneg (clockWeight_mem ..).1 (mul_nonneg ?_ (Real.exp_pos _).le)
  exact ite_nonneg zero_le_one hAlpha_pos.le

private theorem keep_pos_of_completion {x : Sample E} {j : PortLabel V E}
    (hL : 0 ≤ x.1.age) (hf : ((step nd).obs x).factor j ≠ 0) {ω : E → Bool}
    (hj : (hyperedgeModel G a b n).labelEvent G (nd.residual ((step nd).obs x)) j ω) :
    0 < ((step nd).obs x).exposure.keep j.edge := by
  rw [step_residual] at hj
  rw [step_factor] at hf
  rw [step_exposure]
  change 0 < retFrac G a b nd.state.eqv n x.1.age x.1.2.2 x.2.2.1 x.2.2.2 j.edge
  cases hc : x.1.2.2 with
  | false =>
    rw [hc] at hj hf
    rw [clockWeight_false] at hf
    have hu := left_ne_zero_of_mul (div_ne_zero_iff.mp (div_ne_zero_iff.mp hf).1).1
    have hp := (clockSpeed_nonneg G a b nd.state.eqv j _ _ _).lt_of_ne hu.symm
    rw [retFrac_eq_of_labelEvent G a b j _ _ nd.state n hL hj hp]
    exact Real.exp_pos _
  | true =>
    unfold retFrac
    split <;> exact Real.exp_pos _

/-- On a supported placement every label of positive mass retains a positive rate.
No restriction on the mark values or on the duration is needed beyond nonnegative age. -/
theorem step_admissible {x : Sample E} (hL : 0 ≤ x.1.age)
    (hπ : ∀ k, 0 < nd.state.rate (x.2.2.1 k)) : nd.Admissible ((step nd).obs x) := by
  classical
  have hv : ((step nd).obs x).exposure.Valid nd.state := by
    rw [step_exposure]
    exact stepExposure_valid G a b n _ _ nd.state hL _ _ fun k => (hπ k).ne'
  refine ⟨hv, step_factor_nonneg nd x, ?_⟩
  intro j hj
  have hdf := left_ne_zero_of_mul hj.ne'
  have hd := (nd.density_nonneg j).lt_of_ne (left_ne_zero_of_mul hdf).symm
  have hp := right_ne_zero_of_mul hj.ne'
  rw [ClockModel.labelProb, bernProb_setOf_eq_sum] at hp
  obtain ⟨ω, hω, hw⟩ := exists_ne_zero_of_sum_ne_zero hp
  have hjω := (mem_filter.mp hω).2
  have hr : ∀ e, 0 ≤ (nd.residual ((step nd).obs x)).rate e := hv.nonneg nd.rate_nonneg
  have hpin := (bernWeight_rateBias_pos_iff hr).mp
    ((bernWeight_nonneg (isBias_rateBias hr) ω).lt_of_ne hw.symm)
  refine mul_pos (keep_pos_of_completion nd hL (right_ne_zero_of_mul hdf) hjω)
    (nd.support j (mul_pos hd ?_))
  exact bernProb_pos_of_mem (isBias_rateBias nd.rate_nonneg)
    ((ClockModel.labelEvent_child _ _ _ _ _ _).mp hjω)
    ((bernWeight_rateBias_pos_iff nd.rate_nonneg).mpr (hv.support (G := G) hpin))

/-- Every residual total rate is nonnegative. -/
theorem step_volume_nonneg (x : Sample E) : 0 ≤ (step nd).volume x := by
  rw [step_volume, step_residual, ClockState.totalRate_def]
  exact sum_nonneg fun e _ => mul_nonneg (retFrac_nonneg ..) (nd.rate_nonneg e)

/-- The outgoing volume is positive on the starred support. -/
theorem step_volume_pos {x : Sample E} (h : nd.Admissible ((step nd).obs x))
    (hm : 0 < nd.mass ((step nd).obs x)) : 0 < (step nd).volume x := by
  rw [ClockNode.mass_eq_sum] at hm
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hm.ne'
  rw [step_volume, ClockState.totalRate_def]
  exact (h.keep j ((h.labelMass_nonneg j).lt_of_ne hj.symm)).trans_le
    (single_le_sum (fun e _ => h.valid.nonneg nd.rate_nonneg e) (mem_univ _))

/-- The volume contracts by at least the exponential age factor. -/
theorem step_volume_le {x : Sample E} (hL : 0 ≤ x.1.age) :
    (step nd).volume x ≤ exp (-x.1.age) * nd.state.totalRate := by
  rw [step_volume, step_residual]
  exact nextState_totalRate_le G a b nd.state nd.rate_nonneg n hL _ _ _

/-! ### The logarithmic charge -/

open scoped Classical in
private theorem censored_penalty (x : Sample E) (j : PortLabel V E) :
    (if isQualified G nd.state.eqv a b x.2.2.1 x.2.2.2 (exp (-x.1.age))
      (stepThresh n x.1.age true) j.edge then 0 else x.1.age) =
    -log (retFrac G a b nd.state.eqv n x.1.age true x.2.2.1 x.2.2.2 j.edge) - x.1.age := by
  unfold retFrac
  split <;> simp only [ite_true, Real.log_exp] <;> ring

private theorem cost_eq_log_keep (x : Sample E) (j : PortLabel V E) :
    (step nd).cost x j = hAlpha * x.1.2.1 -
      clockCumul G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.1 x.1.age / hW -
      (if x.1.2.2 then 0 else log (hAlpha * hW)) +
      if x.1.2.2 then -log (((step nd).obs x).exposure.keep j.edge) - x.1.age else 0 := by
  rw [step_cost, censored_penalty, step_exposure]
  cases x.1.2.2 <;> rfl

private theorem log_factor_le (x : Sample E) (j : PortLabel V E)
    (hf : ((step nd).obs x).factor j ≠ 0) :
    log (((step nd).obs x).factor j) ≤ hAlpha * x.1.2.1 -
      clockCumul G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.1 x.1.age / hW -
      (if x.1.2.2 then 0 else log (hAlpha * hW)) := by
  rw [step_factor] at hf ⊢
  have hw := (div_ne_zero_iff.mp hf).1
  rw [Real.log_div hw (div_ne_zero_iff.mp hf).2, refDensity]
  cases hc : x.1.2.2 with
  | false =>
    rw [hc, clockWeight_false] at hw
    have hmul := (div_ne_zero_iff.mp hw).1
    have hu := left_ne_zero_of_mul hmul
    simp only [clockWeight_false, Bool.false_eq_true, ite_false]
    rw [Real.log_div hmul hW_pos.ne', Real.log_mul hu (right_ne_zero_of_mul hmul),
      clockSurv, Real.log_exp, Real.log_mul hAlpha_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hAlpha_pos.ne' hW_pos.ne', neg_div, neg_mul]
    have hU := Real.log_nonpos
      (clockSpeed_nonneg G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.age) (clockSpeed_le_one ..)
    linarith only [hU]
  | true =>
    simp only [clockWeight_true, clockSurv, Real.log_exp, ite_true, one_mul, sub_zero]
    exact le_of_eq (by ring)

/-- The pointwise logarithmic comparison in the payment account. Only labels with positive
posterior mass need a comparison. -/
theorem step_cost_le {x : Sample E} (h : nd.Admissible ((step nd).obs x)) (j : PortLabel V E)
    (hj : 0 < nd.labelMass ((step nd).obs x) j) :
    log (((step nd).obs x).factor j / ((step nd).obs x).exposure.keep
      ((hyperedgeModel G a b n).edge j)) ≤ (step nd).age x + (step nd).cost x j := by
  have hf := right_ne_zero_of_mul (left_ne_zero_of_mul hj.ne')
  have hk : ((step nd).obs x).exposure.keep j.edge ≠ 0 := left_ne_zero_of_mul (h.keep j hj).ne'
  rw [hyperedgeModel_edge, Real.log_div hf hk, cost_eq_log_keep]
  refine (sub_le_sub (log_factor_le nd x j hf) le_rfl).trans_eq ?_
  change _ = x.1.age + _
  cases hc : x.1.2.2 with
  | true => simp only [ite_true]; ring
  | false =>
    rw [step_exposure] at hk ⊢
    simp only [hc, stepExposure, retFrac, Bool.false_eq_true, ite_false] at hk ⊢
    split at hk <;> rename_i hq
    · rw [ite_eq_left hq, Real.log_exp]; ring
    · exact (hk rfl).elim

/-! ### Measurability on the full sample space -/

omit [Fintype E] [DecidableEq E] in
private theorem measurable_sample [Countable E] {Y : Type*} [MeasurableSpace Y] {f : Sample E → Y}
    (h : ∀ (c : Bool) (m : ℕ) (π : Fin m → E),
      Measurable fun z : (ℝ × ℝ) × (Fin m → ℝ) => f ((z.1.1, z.1.2, c), ⟨m, π, z.2⟩)) :
    Measurable f := by
  have hg : Measurable fun z : ((ℝ × ℝ) × Placement E) × Bool =>
      f ((z.1.1.1, z.1.1.2, z.2), z.1.2) :=
    measurable_from_prod_countable_left fun c => Placement.measurable_prod_iff.mpr (h c)
  have hx : Measurable fun x : Sample E => ((x.1.1, x.1.2.1), x.2) := by fun_prop
  exact hg.comp (hx.prodMk measurable_fst.snd.snd)

private theorem measurable_age_marks (m : ℕ) :
    Measurable fun z : (ℝ × ℝ) × (Fin m → ℝ) => (z.1.1 + z.1.2, z.2) := by fun_prop

/-- Joint measurability of the likelihood multipliers of all designations. -/
theorem measurable_step_factor : Measurable fun x => ((step nd).obs x).factor := by
  refine Measurable.of_eval fun j => measurable_sample fun c m π => ?_
  simp only [step_factor, clockWeight, refDensity, Tick.age]
  have hs := measurable_clockSurv_joint G a b nd.state.eqv j π measurable_fst.fst
    (measurable_age_marks m).fst measurable_snd
  have hu := (measurable_clockSpeed_joint G a b nd.state.eqv j π).comp (measurable_age_marks m)
  refine (Measurable.ite (MeasurableSet.const _) hs ((hu.mul hs).div_const hW)).div ?_
  exact ((measurable_fst.snd.const_mul (-hAlpha)).exp).const_mul (if c then 1 else hAlpha)

/-- The open coordinates exposed in either branch are jointly measurable. -/
theorem measurable_step_opened : Measurable fun x => ((step nd).obs x).exposure.opened := by
  refine measurable_sample fun c m π => ?_
  simp only [step_exposure, Tick.age]
  simpa only [Function.comp_def] using
    (measurable_stepExposure_opened G a b nd.state.eqv n c π).comp (measurable_age_marks m)

/-- All retention fractions are jointly measurable. -/
theorem measurable_step_keep : Measurable fun x => ((step nd).obs x).exposure.keep := by
  refine Measurable.of_eval fun e => measurable_sample fun c m π => ?_
  simp only [step_exposure, Tick.age, stepExposure]
  simpa only [Function.comp_def] using
    (measurable_retFrac G a b nd.state.eqv n c π e).comp (measurable_age_marks m)

/-- Measurability of the residual intensity sum. -/
theorem measurable_step_volume : Measurable (step nd).volume := by
  change Measurable fun x => (step nd).volume x
  simp only [step_volume, ClockState.totalRate_def, ClockNode.residual, Exposure.child_rate]
  exact Finset.measurable_sum univ fun e _ =>
    ((measurable_pi_apply e).comp (measurable_step_keep nd)).mul_const _

/-- Measurability of the zero loss. -/
theorem measurable_step_loss : Measurable (step nd).loss := measurable_const

/-- The charge is jointly measurable, including when the two censoring fractions coincide. -/
theorem measurable_step_cost : Measurable (step nd).cost := by
  refine Measurable.of_eval fun j => ?_
  simp only [cost_eq_log_keep]
  have hL : Measurable fun x : Sample E => x.1.age := measurable_fst.fst.add measurable_fst.snd.fst
  have hc : MeasurableSet {x : Sample E | x.1.2.2 = true} :=
    measurable_fst.snd.snd (measurableSet_singleton true)
  have hs : Measurable fun x : Sample E =>
      clockCumul G a b nd.state.eqv j x.2.2.1 x.2.2.2 x.1.1 x.1.age := by
    refine Placement.measurable_prod_iff.mpr fun m π => ?_
    exact measurable_clockCumul G a b nd.state.eqv j π measurable_fst.fst
      (measurable_fst.fst.add measurable_fst.snd.fst) measurable_snd
  have hk := (measurable_pi_apply j.edge).comp (measurable_step_keep nd)
  exact (((measurable_const.mul measurable_fst.snd.fst).sub (hs.div_const hW)).sub
    (Measurable.ite hc measurable_const measurable_const)).add
      (Measurable.ite hc (hk.log.neg.sub hL) measurable_const)

end Percolation.Influence.HyperedgeClock

/-! ### Displacement of the two visible atom tests -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [DecidableEq E] (G : Network V E) (π : Setoid V) (a b : V)
  {u : ℝ} {pre lo rem : List (E × ℝ)}

/-- Projection of the atoms above a threshold, retaining only the edge names. -/
noncomputable def visibleNames (v : ℝ) (w : List (E × ℝ)) : List E :=
  (wordAbove (fun _ => v) w).map Prod.fst

/-- Filtering a list by a predicate that is pointwise dominated on its members preserves the
sublist relation between the filtered lists. -/
private theorem filter_sublist_of_mem {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hx := h x List.mem_cons_self
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (hx hp)]
      exact ih'.cons_cons x
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q x = true
      · rw [List.filter_cons_of_pos hq]
        exact ih'.cons x
      · rw [List.filter_cons_of_neg hq]
        exact ih'

omit [DecidableEq E] in
/-- Previously visible names stay visible when marks are promoted. -/
theorem visibleNames_sublist_promoted (hu : 0 ≤ u) (hpre : ∀ p ∈ pre, p.2 ≤ 1) (v : ℝ) :
    (visibleNames v (pre ++ rem)).Sublist (visibleNames v (promoted u pre lo rem)) := by
  have hmono : ∀ a ∈ pre, decide (v < a.2) = true →
      decide (v < u + (1 - u) * a.2) = true := by
    intro a ha hp
    simp only [decide_eq_true_eq] at hp ⊢
    have h1 : 0 ≤ u * (1 - a.2) := mul_nonneg hu (by linarith [hpre a ha])
    have h2 : u + (1 - u) * a.2 = a.2 + u * (1 - a.2) := by ring
    linarith
  have hA : ((pre.filter fun p => decide (v < p.2)).map Prod.fst).Sublist
      (((pre.map fun z => (z.1, u + (1 - u) * z.2)).filter fun p => decide (v < p.2)).map
        Prod.fst) := by
    rw [List.filter_map, List.map_map]
    exact (filter_sublist_of_mem pre (fun a => decide (v < a.2))
      (fun a => decide (v < u + (1 - u) * a.2)) hmono).map Prod.fst
  simp only [visibleNames, wordAbove, promoted, List.filter_append, List.map_append]
  exact (hA.trans (List.sublist_append_left _ _)).append (List.Sublist.refl _)

omit [DecidableEq E] in
/-- A newly visible atom above the shift was visible at the shifted level. -/
theorem promoted_visibleNames_sublist (hu : 0 ≤ u) (hpre : ∀ p ∈ pre, 0 ≤ p.2)
    (hlo : ∀ p ∈ lo, p.2 ≤ 1) {v : ℝ} (hv : u ≤ v) :
    (visibleNames v (promoted u pre lo rem)).Sublist (visibleNames (v - u) (pre ++ rem)) := by
  have hmono : ∀ a ∈ pre, decide (v < u + (1 - u) * a.2) = true →
      decide (v - u < a.2) = true := by
    intro a ha hp
    simp only [decide_eq_true_eq] at hp ⊢
    have h1 : 0 ≤ u * a.2 := mul_nonneg hu (hpre a ha)
    have h2 : u + (1 - u) * a.2 = a.2 + (u - u * a.2) := by ring
    linarith
  have hpre_sub : ((pre.map fun z => (z.1, u + (1 - u) * z.2)).filter
      fun p => decide (v < p.2)).map Prod.fst |>.Sublist
      ((pre.filter fun p => decide (v - u < p.2)).map Prod.fst) := by
    rw [List.filter_map, List.map_map]
    exact (filter_sublist_of_mem pre (fun a => decide (v < u + (1 - u) * a.2))
      (fun a => decide (v - u < a.2)) hmono).map Prod.fst
  have hrem : ((rem.filter fun p => decide (v < p.2)).map Prod.fst).Sublist
      ((rem.filter fun p => decide (v - u < p.2)).map Prod.fst) :=
    (filter_sublist_of_mem rem (fun a => decide (v < a.2)) (fun a => decide (v - u < a.2))
      fun a _ hp => by
        simp only [decide_eq_true_eq] at hp ⊢
        linarith).map Prod.fst
  have hlo0 : (lo.map fun z => (z.1, u * z.2)).filter (fun p => decide (v < p.2)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have h1 : u * z.2 ≤ u := mul_le_of_le_one_right hu (hlo z hz)
    simp only [decide_eq_true_eq, not_lt]
    linarith
  simp only [visibleNames, wordAbove, promoted, List.filter_append, List.map_append, hlo0,
    List.append_nil]
  exact hpre_sub.append hrem

/-- Replacing all marks by zero after disclosure preserves the pass event. -/
private theorem visiblePass_erase_marks (w : List (E × ℝ)) (d : ℝ) (v : V) :
    visiblePass G π a b w d v ↔ visiblePass G π a b (w.map fun q => (q.1, 0)) d v := by
  have hocc := wordOccupied_map_snd (fun (_ : E) (_ : ℝ) => (0 : ℝ)) w
  unfold visiblePass
  rw [hocc]
  simp only [List.countP_map, Function.comp_def]

/-- The port test increases under inclusion of visible names with multiplicity. -/
theorem visiblePass_of_sublist {x y : List (E × ℝ)} {d : ℝ} {v : V}
    (h : (x.map Prod.fst).Sublist (y.map Prod.fst)) (hp : visiblePass G π a b x d v) :
    visiblePass G π a b y d v := by
  have h' : (x.map fun q => (q.1, (0 : ℝ))).Sublist (y.map fun q => (q.1, (0 : ℝ))) := by
    simpa [List.map_map, Function.comp_def] using h.map (fun e : E => (e, (0 : ℝ)))
  exact (visiblePass_erase_marks G π a b y d v).2
    (visiblePass_mono G π a b h' ((visiblePass_erase_marks G π a b x d v).1 hp))

end Percolation.Influence.HyperedgeClock

end
