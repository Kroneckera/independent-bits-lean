/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Algebra.ProductEstimates
public import Percolation.Undecidability.Pair.SiteMain.CutBounds.Assignments
public import Percolation.Undecidability.Pair.SiteMain.SignedCut.Indicator

/-!
# Transferring role events to the observation law

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws PosetLaws.Laws
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-- The change in a guard-pattern probability is bounded by the total rate change. -/
lemma abs_patternProb_sub_le {m : ℕ} {t t' : Fin m → ℝ}
    (ht : IsBias t) (ht' : IsBias t') (S : Finset (Fin m)) :
    |patternProb t S - patternProb t' S| ≤ ∑ i : Fin m, |t i - t' i| := by
  unfold patternProb
  have h1 : ∀ i, |t i| ≤ 1 := fun i => by rw [abs_of_nonneg (ht i).1]; exact (ht i).2
  have h1' : ∀ i, |t' i| ≤ 1 := fun i => by rw [abs_of_nonneg (ht' i).1]; exact (ht' i).2
  have h2 : ∀ i, |1 - t i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (sub_nonneg.2 (ht i).2)]; linarith only [(ht i).1]
  have h2' : ∀ i, |1 - t' i| ≤ 1 := fun i => by
    rw [abs_of_nonneg (sub_nonneg.2 (ht' i).2)]; linarith only [(ht' i).1]
  have hpS : |∏ i ∈ S, t i| ≤ 1 := by
    rw [abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => h1 i)
  have hpSc : |∏ i ∈ Sᶜ, (1 - t' i)| ≤ 1 := by
    rw [abs_prod]; exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => h2' i)
  have hsplit : (∏ i ∈ S, t i) * (∏ i ∈ Sᶜ, (1 - t i)) -
      (∏ i ∈ S, t' i) * (∏ i ∈ Sᶜ, (1 - t' i)) =
      (∏ i ∈ S, t i) * ((∏ i ∈ Sᶜ, (1 - t i)) - ∏ i ∈ Sᶜ, (1 - t' i)) +
      ((∏ i ∈ S, t i) - ∏ i ∈ S, t' i) * (∏ i ∈ Sᶜ, (1 - t' i)) := by ring
  rw [hsplit]
  have ha : |(∏ i ∈ S, t i) * ((∏ i ∈ Sᶜ, (1 - t i)) - ∏ i ∈ Sᶜ, (1 - t' i))| ≤
      ∑ i ∈ Sᶜ, |t i - t' i| := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hpS).trans ?_
    have h := Finset.abs_prod_sub_prod_le Sᶜ (fun i _ => h2 i) (fun i _ => h2' i)
    rw [one_pow, one_mul] at h
    refine h.trans_eq ?_
    refine sum_congr rfl fun i _ => by rw [show (1 - t i) - (1 - t' i) = -(t i -
      t' i) by ring, abs_neg]
  have hb : |((∏ i ∈ S, t i) - ∏ i ∈ S, t' i) * (∏ i ∈ Sᶜ, (1 - t' i))| ≤
      ∑ i ∈ S, |t i - t' i| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hpSc).trans
      (by simpa only [one_pow, one_mul] using
        Finset.abs_prod_sub_prod_le S (fun i _ => h1 i) (fun i _ => h1' i))
  calc _ ≤ ∑ i ∈ Sᶜ, |t i - t' i| + ∑ i ∈ S, |t i - t' i| :=
    (abs_add_le _ _).trans (add_le_add ha hb)
    _ = ∑ i ∈ S, |t i - t' i| + ∑ i ∈ Sᶜ, |t i - t' i| := add_comm _ _
    _ = ∑ i : Fin m, |t i - t' i| := sum_add_sum_compl S _

private lemma roleMatchesCut_iff_obsMatchesRole {n : ℕ} (hn : siteMainOverhead ≤ n)
    {outOpt : Option (Fin n)} (hout : ∀ o, outOpt = some o → siteMainCoreCount ≤ o.val)
    {V E : Type*} (G : Network V E) (f : Fin n → V) (ω : E → Bool) (role : Port18 → PortRole) :
    roleMatchesCut hn role ((G.conn ω).comap fun v : coreV n => f v.val) ↔
      obsMatchesRole role ((siteMainCoreData n hn outOpt hout).toPortTriple.obs G f ω) := by
  classical
  have hact : ∀ x : Port18,
      portActiveInV hn ((G.conn ω).comap fun v : coreV n => f v.val) x ↔
        ((siteMainCoreData n hn outOpt hout).toPortTriple.obs G f ω).1 (port18Equiv x) = true := by
    intro x
    change G.conn ω (f (coreBInV hn x).val) (f (coreAInV hn x).val) ↔
      decide (G.conn ω (f ⟨coreB (port18Equiv.symm (port18Equiv x)), (coreB_lt _).trans
        (by unfold siteMainOverhead at hn; omega)⟩)
        (f ⟨coreA (port18Equiv.symm (port18Equiv x)), (coreA_lt _).trans
          (by unfold siteMainOverhead at hn; omega)⟩)) = true
    simp [coreBInV, coreAInV]
  have hconn : ∀ x y' : Port18,
      ((G.conn ω).comap fun v : coreV n => f v.val) (coreBInV hn x) (coreBInV hn y') ↔
        ((siteMainCoreData n hn outOpt hout).toPortTriple.obs G f ω).2
          (.inr (port18Equiv x)) (.inr (port18Equiv y')) := by
    intro x y'
    change G.conn ω (f (coreBInV hn x).val) (f (coreBInV hn y').val) ↔
      G.conn ω (f ⟨coreB (port18Equiv.symm (port18Equiv x)), (coreB_lt _).trans
        (by unfold siteMainOverhead at hn; omega)⟩)
        (f ⟨coreB (port18Equiv.symm (port18Equiv y')), (coreB_lt _).trans
          (by unfold siteMainOverhead at hn; omega)⟩)
    simp [coreBInV]
  unfold roleMatchesCut obsMatchesRole
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨fun x hx => (hact x).1 (h1 x hx),
      fun x hx => Bool.eq_false_iff.2 fun ht => h2 x hx ((hact x).2 ht),
      fun x y' hx hy hc => h3 x y' hx hy ((hconn x y').2 hc)⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun x hx => (hact x).2 (h1 x hx),
      fun x hx ha => by have := (hact x).1 ha; rw [h2 x hx] at this; exact Bool.false_ne_true this,
      fun x y' hx hy hc => h3 x y' hx hy ((hconn x y').1 hc)⟩⟩

/-- Compute a role-event probability by summing the observation law. -/
lemma lawProb_roleMatchesCut_eq_sum_obsLaw {n : ℕ} (hn : siteMainOverhead ≤ n)
    {outOpt : Option (Fin n)} (hout : ∀ o, outOpt = some o → siteMainCoreCount ≤ o.val)
    {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (f : Fin n → V) (p : E → ℝ)
    (role : Port18 → PortRole) :
    let pm := siteMainCoreData n hn outOpt hout
    lawProb (G.termLaw f p) {π | roleMatchesCut hn role (π.comap Subtype.val)} =
      ∑ y, pm.toPortTriple.obsLaw G f p y *
        (@ite ℝ (obsMatchesRole role y) (Classical.propDecidable _) 1 0) := by
  classical
  dsimp only
  rw [lawProb_termLaw, bernProb_def, PortTriple.sum_obsLaw_mul]
  refine bernExp_congr p fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hiff : roleMatchesCut hn role ((G.termPartition f ω).comap Subtype.val) ↔
      obsMatchesRole role ((siteMainCoreData n hn outOpt hout).toPortTriple.obs G f ω) := by
    exact roleMatchesCut_iff_obsMatchesRole hn hout G f ω role
  by_cases h : obsMatchesRole role ((siteMainCoreData n hn outOpt hout).toPortTriple.obs G f ω)
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h1 => h (hiff.1 h1)), ite_eq_right h]

/-- Every pair reading of a network with admissible biases is nonnegative. -/
lemma connProb_termLaw_nonneg {T V E : Type*} [Finite T] [Fintype E] [DecidableEq E]
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p) (x y : T) :
    0 ≤ connProb (G.termLaw f p) x y := by
  rw [connProb_termLaw, bernProb_def]
  exact bernExp_nonneg hp fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

/-- Control the error of a bounded observable by the observation-law variation. -/
lemma abs_sum_obsLaw_sub_ce_exp_le {m : ℕ} {T V E : Type*} [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) {t : Fin m → ℝ}
    (ce : ContactExperiment m pt.L t) {e : ℝ}
    (hTV : (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| ≤ e)
    {φ : PortObs m pt.L → ℝ} (hφ : ∀ y, |φ y| ≤ 1) :
    |∑ y, pt.obsLaw G f p y * φ y - ce.exp φ| ≤ 2 * e := by
  rw [← ce.sum_obsLaw_mul, ← sum_sub_distrib]
  calc |∑ y, (pt.obsLaw G f p y * φ y - ce.obsLaw y * φ y)|
      ≤ ∑ y, |pt.obsLaw G f p y - ce.obsLaw y| * |φ y| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun y _ => ?_))
          rw [← sub_mul, abs_mul]
    _ ≤ ∑ y, |pt.obsLaw G f p y - ce.obsLaw y| :=
          sum_le_sum fun y _ => mul_le_of_le_one_right (abs_nonneg _) (hφ y)
    _ ≤ 2 * e := by linarith only [hTV]

end Percolation.SiteMain
