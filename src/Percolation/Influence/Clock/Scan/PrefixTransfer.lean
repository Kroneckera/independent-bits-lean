/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Scan.PrefixLaw
public import Percolation.Tools.Probability.HybridExpLaw

/-!
# Hybrid completion and monotone transfer

Run the prefix at rate `1 - u` and move the observed marks into `(u, 1)`. Only the scanned
lengths need an extra word with marks in `(0, u)`: over the remaining lengths the two mark
ranges recombine into the original law. For the comparison inequality, only the unpromoted
conditional expectation needs to be measurable.

See `GUIDE.md` §11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {E : Type*}

private abbrev highMark (u : ℝ) : E × ℝ → E × ℝ := fun p => (p.1, u + (1 - u) * p.2)
private abbrev lowMark (u : ℝ) : E × ℝ → E × ℝ := fun p => (p.1, u * p.2)

private theorem measurable_fixed_prefix {F : List (E × ℝ) → ℝ≥0∞}
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i)))
    (a : List (E × ℝ)) (n : ℕ) (π : Fin n → E) :
    Measurable fun u : Fin n → ℝ => F (a ++ List.ofFn fun i => (π i, u i)) := by
  induction a generalizing F with
  | nil => exact hm n π
  | cons p a ih => exact ih (F := fun b => F (p :: b)) (measurable_marks_cons hm p.1 p.2)

/-- Joint measurability after moving two blocks of marks above and below a threshold. -/
theorem measurable_mark_blocks {F : List (E × ℝ) → ℝ≥0∞}
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i)))
    (u : ℝ) (m n : ℕ) (π : Fin m → E) (ρ : Fin n → E) :
    Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      F ((List.ofFn fun i => (π i, p.1 i)).map (fun x => (x.1, u + (1 - u) * x.2)) ++
        (List.ofFn fun i => (ρ i, p.2 i)).map (fun x => (x.1, u * x.2))) := by
  simp only [List.map_ofFn]
  refine measurable_marks_append hm π ρ ?_ ?_ <;> fun_prop

variable [Fintype E]

private theorem residual_law {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {r q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ r e) {F : List (E × ℝ) → ℝ≥0∞}
    (hp : ∀ a b, List.Perm a b → F a = F b)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u : Fin n → ℝ => F (List.ofFn fun i => (π i, u i))) :
    (poissonLIntegral (fun e => (1 - u) * q e) fun a =>
      poissonLIntegral (fun e => u * r e) fun b => F (a.map (highMark u) ++ b.map (lowMark u))) =
    poissonLIntegral (fun e => u * (r e - q e)) fun c =>
      poissonLIntegral q fun d => F (c.map (lowMark u) ++ d) := by
  let H := fun a b : List (E × ℝ) => F (a.map (highMark u) ++ b.map (lowMark u))
  let t := fun e => (1 - u) * q e
  have hsplit : (fun e => u * r e) = fun e => u * (r e - q e) + u * q e := by
    funext e; rw [← mul_add, sub_add_cancel]
  have h₁ := fun e => mul_nonneg hu (sub_nonneg.mpr (hq e).2)
  have h₂ := fun e => mul_nonneg hu (hq e).1
  have hperm : ∀ b b', List.Perm b b' →
      poissonLIntegral t (fun a => H a b) = poissonLIntegral t (fun a => H a b') := by
    intro b b' h
    exact congrArg _ (funext fun a => hp _ _ ((h.map _).append_left _))
  have hmeas : ∀ (n : ℕ) (π : Fin n → E), Measurable fun x : Fin n → ℝ =>
      poissonLIntegral t (fun a => H a (List.ofFn fun i => (π i, x i))) := by
    intro n π
    exact measurable_poissonLIntegral measurable_const fun m ρ =>
      (measurable_mark_blocks hm u m n ρ π).comp measurable_swap
  rw [poissonLIntegral_swap _ _ (H := H) (measurable_mark_blocks hm u), hsplit,
    poissonLIntegral_superpose h₁ h₂ hperm hmeas]
  refine congrArg _ (funext fun c => ?_)
  let F' := fun d => F (c.map (lowMark u) ++ d)
  have hm' := measurable_fixed_prefix hm (c.map (lowMark u))
  have hp' : ∀ a b, List.Perm a b → F' a = F' b := fun _ _ h => hp _ _ (h.append_left _)
  rw [poissonLIntegral_split_marks (t := fun _ => u) (fun e => (hq e).1)
    (fun _ => hu) (fun _ => hu') hp' hm']
  rw [poissonLIntegral_swap _ _ (H := fun a b => F' (a.map (highMark u) ++ b.map (lowMark u)))
    (measurable_mark_blocks hm' u)]
  refine congrArg _ (funext fun b => congrArg _ (funext fun a => ?_))
  simp only [H, F', List.map_append, ← List.append_assoc]
  exact hp _ _ (List.perm_append_comm.append_right _)

/-- After a fixed prefix, promoting the residual high word and adding low marks on all
lengths is equivalent to adding low marks on the scanned lengths alone and completing
at unit rate on the remainder. -/
theorem poissonLIntegral_promote_append {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) {r q : E → ℝ}
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ r e) (a : List (E × ℝ)) {F : List (E × ℝ) → ℝ≥0∞}
    (hp : ∀ w z, List.Perm w z → F w = F z)
    (hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun x : Fin n → ℝ => F (List.ofFn fun i => (π i, x i))) :
    (poissonLIntegral (fun e => (1 - u) * q e) fun b =>
      poissonLIntegral (fun e => u * r e) fun c =>
        F ((a ++ b).map (fun p => (p.1, u + (1 - u) * p.2)) ++
          c.map (fun p => (p.1, u * p.2)))) =
    poissonLIntegral (fun e => u * (r e - q e)) fun c =>
      poissonLIntegral q fun d => F (a.map (fun p => (p.1, u + (1 - u) * p.2)) ++
        c.map (fun p => (p.1, u * p.2)) ++ d) := by
  have h := residual_law hu hu' hq (F := fun d => F (a.map (highMark u) ++ d))
    (fun _ _ h => hp _ _ (h.append_left _)) (measurable_fixed_prefix hm _)
  simpa only [List.map_append, List.append_assoc, highMark, lowMark] using h

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
  (G : Network V E) (eqv : Setoid V) (chooseNext : Finset V → Finset E → Option E)
  (allAtoms : Bool) (maxSteps k : ℕ)

/-- Promoting a slowed prefix, inserting low marks over the lengths already scanned and
completing the remaining lengths at unit rate restores the full marked Poisson law. -/
theorem scanPrefix_hybrid_full_law {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (reached : Finset V) (done : Finset E)
    {F : List (E × ℝ) → ℝ≥0∞} (hFperm : ∀ a b, List.Perm a b → F a = F b)
    (hFm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun u' : Fin n → ℝ => F (List.ofFn fun i => (π i, u' i))) :
    poissonLIntegral r F =
      ∫⁻ W, ∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral (fun f => u * (r f - res.2.1 f)) (fun w_lo =>
          poissonLIntegral res.2.1 (fun w_rem =>
            F (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
              w_lo.map (fun p => (p.1, u * p.2)) ++ w_rem)))
      ∂unitSeqLaw ∂expSeqLaw (1 - u) := by
  let T := fun a : List (E × ℝ) => poissonLIntegral (fun e => u * r e) fun b =>
    F (a.map (highMark u) ++ b.map (lowMark u))
  have hp : ∀ a b, List.Perm a b → T a = T b := fun _ _ h =>
    congrArg (poissonLIntegral (fun e => u * r e)) (funext fun b =>
      hFperm _ _ ((h.map (highMark u)).append_right (b.map (lowMark u))))
  have hm : ∀ (n : ℕ) (π : Fin n → E),
      Measurable fun x : Fin n → ℝ => T (List.ofFn fun i => (π i, x i)) := fun n π =>
    measurable_poissonLIntegral measurable_const fun m ρ => measurable_mark_blocks hFm u n m π ρ
  have hv := sub_pos.mpr hu1
  refine (poissonLIntegral_split_marks (t := fun _ => u) hr (fun _ => hu0)
    (fun _ => hu1.le) hFperm hFm).trans ?_
  refine (scanPrefix_poisson_law G eqv chooseNext allAtoms maxSteps k hv hr reached done
    hp hm).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [ae_expSeqLaw_pos hv] with W hW
  refine lintegral_congr fun M => ?_
  let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
  have hq := scanPrefix_r_rem_bounds G eqv chooseNext allAtoms maxSteps k r reached done W M
    hr (fun i => (hW i).le)
  exact poissonLIntegral_promote_append hu0 hu1.le hq res.1 hFperm hFm


/-! ### Likelihood and transfer -/

private theorem ae_unit_marks : ∀ᵐ M ∂unitSeqLaw, ∀ i, M i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  refine (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioo).mp ?_
  unfold unitSeqLaw
  rw [Measure.infinitePi_map_eval]
  exact ae_restrict_mem measurableSet_Ioo

private theorem ae_hybrid_nonneg {u : ℝ} (hu : u < 1) (n : ℕ) :
    ∀ᵐ W ∂hybridExpLaw u n, ∀ i, 0 ≤ W i := by
  have hA : MeasurableSet {W : ℕ → ℝ | ¬∀ i, 0 ≤ W i} := by
    change MeasurableSet {W : ℕ → ℝ | ∀ i, 0 ≤ W i}ᶜ
    apply MeasurableSet.compl
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hm : Measurable (1 : (ℕ → ℝ) → ℝ≥0∞) := measurable_const
  rw [ae_iff, ← lintegral_indicator_one hA, lintegral_hybridExpLaw_eq hu n (hm.indicator hA)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_expSeqLaw_pos one_pos] with W hW
  rw [Set.indicator_of_notMem (show W ∉ {W : ℕ → ℝ | ¬∀ i, 0 ≤ W i} from
    fun h => h fun i => (hW i).le), zero_mul, Pi.zero_apply]

omit [DecidableEq E] in
private theorem poisson_mono_on_support {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {f g : List (E × ℝ) → ℝ≥0∞}
    (h : ∀ w, (∀ p ∈ w, 0 < r p.1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) → f w ≤ g w) :
    poissonLIntegral r f ≤ poissonLIntegral r g := by
  refine le_trans (b := poissonLIntegral r (fun w => min (f w) (g w))) ?_
    (poissonLIntegral_mono fun _ => min_le_right _ _)
  refine le_of_eq (poissonLIntegral_congr_ae_pos r fun n π hπ => ?_)
  filter_upwards [ae_unitCubeMeas_mem_Ioo n] with u hu
  refine (min_eq_left (h _ ?_)).symm
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨lt_of_le_of_ne (hr _) (hπ i).symm, hu i⟩

/-- Change the first `k` waits to rate `1 - u` by the prefix likelihood. -/
theorem scanPrefix_hybrid_rn_eq {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u < 1)
    (r : E → ℝ) (reached : Finset V) (done : Finset E)
    {Φ : (ℕ → ℝ) → List (E × ℝ) → ℝ≥0∞}
    (hΦm : Measurable fun W : ℕ → ℝ => ∫⁻ M,
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      poissonLIntegral res.2.1 (fun w => Φ W (res.1 ++ w)) ∂unitSeqLaw) :
    (∫⁻ W, ∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral res.2.1 (fun w => Φ W (res.1 ++ w))
      ∂unitSeqLaw ∂hybridExpLaw u k) =
    ∫⁻ W, ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) *
      (∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral res.2.1 (fun w => Φ W (res.1 ++ w))
      ∂unitSeqLaw) ∂expSeqLaw 1 := by
  rw [lintegral_hybridExpLaw_eq hu1 k hΦm]
  exact lintegral_congr fun _ => mul_comm _ _

/-- Transfer a pointwise comparison through the scan. The promoted test `Φ` may be
nonmeasurable: its dependence on just the first `k` waits suffices to change the tail law. -/
theorem scanPrefix_transfer_on_support {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (reached : Finset V) (done : Finset E)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {Ψ Φ : (ℕ → ℝ) → List (E × ℝ) → ℝ≥0∞}
    (hΨm : Measurable fun W : ℕ → ℝ => ∫⁻ M,
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      poissonLIntegral res.2.1 (fun w => Ψ W (res.1 ++ w)) ∂unitSeqLaw)
    (hΦ_dep : ∀ W₁ W₂ : ℕ → ℝ, (∀ i < k, W₁ i = W₂ i) → ∀ w, Φ W₁ w = Φ W₂ w)
    (hpt : ∀ (W M : ℕ → ℝ), (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      ∀ (w_lo w_rem : List (E × ℝ)),
        (∀ p ∈ w_lo, 0 < u * (r p.1 - res.2.1 p.1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ p ∈ w_rem, 0 < res.2.1 p.1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) →
        Ψ W (res.1 ++ w_rem) ≤ C * Φ W (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
          w_lo.map (fun p => (p.1, u * p.2)) ++ w_rem)) :
    (∫⁻ W, ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) *
      (∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral res.2.1 (fun w => Ψ W (res.1 ++ w))
      ∂unitSeqLaw) ∂expSeqLaw 1) ≤
    C * ∫⁻ W, ∫⁻ M,
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      poissonLIntegral (fun f => u * (r f - res.2.1 f)) (fun w_lo =>
        poissonLIntegral res.2.1 (fun w_rem =>
          Φ W (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
            w_lo.map (fun p => (p.1, u * p.2)) ++ w_rem)))
      ∂unitSeqLaw ∂expSeqLaw (1 - u) := by
  rw [← scanPrefix_hybrid_rn_eq G eqv chooseNext allAtoms maxSteps k hu0 hu1 r reached done hΨm,
    lintegral_expSeqLaw_eq_hybridExpLaw hu1 k]
  · rw [← lintegral_const_mul' _ _ hC]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_hybrid_nonneg hu1 k] with W hW
    rw [← lintegral_const_mul' _ _ hC]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_unit_marks] with M hM
    have hq := scanPrefix_r_rem_bounds G eqv chooseNext allAtoms maxSteps k r reached done W M hr hW
    have hlow := fun f => mul_nonneg hu0 (sub_nonneg.mpr (hq f).2)
    rw [← poissonLIntegral_const_mul _ hC]
    refine (poissonLIntegral_const hlow _).symm.le.trans (poisson_mono_on_support hlow ?_)
    intro a ha
    rw [← poissonLIntegral_const_mul _ hC]
    exact poisson_mono_on_support (fun f => (hq f).1) fun b hb =>
      hpt W M hW hM a b ha hb
  · intro W₁ W₂ hw
    refine lintegral_congr fun M => ?_
    rw [scanPrefix_eq_of_agree_lt G eqv chooseNext allAtoms maxSteps k r reached done W₁ W₂ M hw,
      funext (hΦ_dep W₁ W₂ hw)]

/-- The comparison also holds for tests that only need the mark range on the low word. -/
theorem scanPrefix_monotone_transfer {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (reached : Finset V) (done : Finset E)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {Ψ Φ : (ℕ → ℝ) → List (E × ℝ) → ℝ≥0∞}
    (hΨm : Measurable fun W : ℕ → ℝ => ∫⁻ M,
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      poissonLIntegral res.2.1 (fun w => Ψ W (res.1 ++ w)) ∂unitSeqLaw)
    (hΦ_dep : ∀ W₁ W₂ : ℕ → ℝ, (∀ i < k, W₁ i = W₂ i) → ∀ w, Φ W₁ w = Φ W₂ w)
    (hpt : ∀ (W M : ℕ → ℝ), (∀ i, 0 ≤ W i) → (∀ i, M i ∈ Set.Ioo (0 : ℝ) 1) →
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      ∀ (w_lo w_rem : List (E × ℝ)),
        (∀ p ∈ w_lo, p.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ p ∈ w_rem, 0 < res.2.1 p.1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) →
        Ψ W (res.1 ++ w_rem) ≤ C * Φ W (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
          w_lo.map (fun p => (p.1, u * p.2)) ++ w_rem)) :
    (∫⁻ W, ENNReal.ofReal (prefixLikelihood u (waitSum k W) k) *
      (∫⁻ M,
        let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
        poissonLIntegral res.2.1 (fun w => Ψ W (res.1 ++ w))
      ∂unitSeqLaw) ∂expSeqLaw 1) ≤
    C * ∫⁻ W, ∫⁻ M,
      let res := scanPrefix G eqv chooseNext allAtoms maxSteps k r reached done W M
      poissonLIntegral (fun f => u * (r f - res.2.1 f)) (fun w_lo =>
        poissonLIntegral res.2.1 (fun w_rem =>
          Φ W (res.1.map (fun p => (p.1, u + (1 - u) * p.2)) ++
            w_lo.map (fun p => (p.1, u * p.2)) ++ w_rem)))
      ∂unitSeqLaw ∂expSeqLaw (1 - u) :=
  scanPrefix_transfer_on_support G eqv chooseNext allAtoms maxSteps k hu0 hu1 hr reached done hC
    hΨm hΦ_dep fun W M hW hM lo rem hlo => hpt W M hW hM lo rem fun p hp => (hlo p hp).2

end Percolation.Influence.Clock
