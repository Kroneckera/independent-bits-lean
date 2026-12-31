/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ChargeRemainder

/-!
# From the charge inequality to the atom sum

Extend the nonnegative upper bound to the full age ray, then integrate each atom's
likelihood excess at fixed placement. See `GUIDE.md` §11.6, equation (5).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock
open Real (exp)

namespace Percolation.Influence.HyperedgeClock

private theorem measurable_kernel : Measurable hKernel := by
  unfold hKernel
  refine Measurable.add (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)
  exact measurableSet_le measurable_const measurable_id

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (G : Network V E) (s : ClockState V E) {m : ℕ}

/-- The jump at the threshold is measurable in the age variable. -/
theorem measurable_ordinaryAtomLoss (π : Fin m → E) (k : Fin m) :
    Measurable fun L => ordinaryAtomLoss G s L π k := by
  unfold ordinaryAtomLoss
  split_ifs
  · refine Measurable.mul (measurable_kernel.comp (by fun_prop)) ?_
    unfold edgeCompLikelihood
    fun_prop
  · exact measurable_const

/-- Integrating the positive excess at a fixed atom gives its Mellin bill, also for
an atom on an empty hyperedge. -/
theorem atomMellinBill_eq_integral (π : Fin m → E) (k : Fin m) :
    atomMellinBill G s π k = ∫ L in Set.Ioi 12, hDens L * ordinaryAtomLoss G s L π k := by
  by_cases h : (G.members (π k)).Nonempty
  · simp only [atomMellinBill, ordinaryAtomLoss, h, ite_true, mul_assoc]
  · simp only [atomMellinBill, ordinaryAtomLoss, h, ite_false, mul_zero, integral_zero]

/-- The bill per atom is nonnegative and bounded independently of the placement size. -/
theorem atomMellinBill_bounds (hs : ∀ e, 0 ≤ s.rate e) (π : Fin m → E) (k : Fin m) :
    0 ≤ atomMellinBill G s π k ∧
      atomMellinBill G s π k ≤ exp (3 / 100) * (1100 * exp s.totalRate) := by
  rw [atomMellinBill_eq_integral]
  exact (hDens_mul_bounds (measurable_ordinaryAtomLoss G s π k)
    (fun _ hL => ordinaryAtomLoss_bounds G s hs hL π k)).2

private theorem integrate_atom_loss (hs : ∀ e, 0 ≤ s.rate e) :
    let F := fun L => hDens L * markedPoissonExp s.rate
      (fun n π _ _ => ∑ k : Fin n, ordinaryAtomLoss G s L π k)
    IntegrableOn F (Set.Ioi 12) ∧ (∫ L in Set.Ioi 12, F L) =
      markedPoissonExp s.rate (fun n π _ _ => ∑ k : Fin n, atomMellinBill G s π k) := by
  simp only [atomMellinBill_eq_integral]
  exact integral_hDens_atomSum (f := fun L _ π k => ordinaryAtomLoss G s L π k) hs
    (by positivity : 0 ≤ 1100 * exp s.totalRate)
    (fun _ π k => measurable_ordinaryAtomLoss G s π k)
    (fun _ hL _ π k => ordinaryAtomLoss_bounds G s hs hL π k)

private theorem integrate_charge_bound {B M : ℝ} (hM : 0 < M) {P F : ℝ → ℝ}
    (hp : IntegrableOn P (Set.Icc 12 B)) (hf : IntegrableOn F (Set.Ioi 12))
    (h₀ : ∀ L, 12 < L → 0 ≤ F L)
    (hle : ∀ L ∈ Set.Ioo 12 B, P L ≤ chargeRemainder L + 1 / M * F L) :
    (∫ L in Set.Ioo 12 B, P L) ≤ 1 / 100000 + 1 / M * ∫ L in Set.Ioi 12, F L := by
  obtain ⟨hr, hb⟩ := chargeRemainder_integral
  have hu : IntegrableOn (fun L => chargeRemainder L + 1 / M * F L) (Set.Ioi 12) :=
    hr.add (hf.const_mul _)
  have hsub : Set.Ioo 12 B ⊆ Set.Ioi (12 : ℝ) := fun _ h => h.1
  refine (setIntegral_mono_on (hp.mono_set Set.Ioo_subset_Icc_self) (hu.mono_set hsub)
    measurableSet_Ioo hle).trans ((setIntegral_mono_set hu ?_
      (Filter.Eventually.of_forall fun _ hx => hsub hx)).trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    exact add_nonneg (chargeRemainder_nonneg L) (mul_nonneg (by positivity) (h₀ L hL))
  · rw [integral_add hr (hf.const_mul _), integral_const_mul]
    exact add_le_add hb le_rfl

/-- The uncensored ordinary step pays the mean sum of the full-intensity Mellin bills,
normalized by the total rate, plus at most `10⁻⁵`. -/
theorem uncensoredBill_le_atomSum (G : Network V E) (a b : V) (s : ClockState V E)
    (hs : ∀ e, 0 ≤ s.rate e) {n : ℝ} (hn : 10 ^ 5 ≤ n)
    (hM : stopThreshold n ≤ s.totalRate) :
    uncensoredBill G a b s n ≤ 1 / 100000 + 1 / s.totalRate *
      markedPoissonExp s.rate (fun m π _ _ => ∑ k : Fin m, atomMellinBill G s π k) := by
  have hm := (stopThreshold_pos n).trans_le hM
  obtain ⟨hi, he⟩ := integrate_atom_loss G s hs
  rw [← he]
  refine (uncensoredBill_le_ibp G a b s hs hn hM).trans (integrate_charge_bound hm
    (integrableOn_ordinaryIBPBound G a b s hs hm _) hi ?_
    (fun _ hL => uncensored_charge_pointwise_le G a b s hs hM hL))
  exact fun L hL => mul_nonneg (hDens_pos L).le (markedPoissonExp_nonneg hs
    fun _ π _ _ => sum_nonneg fun k _ => (ordinaryAtomLoss_bounds G s hs hL π k).1)

end Percolation.Influence.HyperedgeClock
