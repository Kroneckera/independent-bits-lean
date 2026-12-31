/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.RateTracking
public import Percolation.Undecidability.Pair.SiteTrigger.LeafErrors
public import Percolation.Undecidability.Contact.Association

/-!
# Existence of a contact experiment from pair tests

We combine the leaf coupling with the rate estimate. The adjusted observations approximate the
network in total variation, with a lower bound on the environment covariance for monotone
observables and their pattern restrictions. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {T V E : Type*} [Finite T] [Finite V] [Fintype E] [DecidableEq E]

omit [Finite V] in
/-- Expectation shift bound from total-variation distance for `[0, 1]`-valued observables. -/
theorem abs_exp_obs_sub_ce_exp_le (pt : PortTriple m T) (G : Network V E) (f : T → V)
    (p : E → ℝ) {t : Fin m → ℝ} (ce : ContactExperiment m pt.L t)
    {φ : PortObs m pt.L → ℝ} (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) :
    |bernExp p (fun ω => φ (pt.obs G f ω)) - ce.exp φ| ≤
      (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| := by
  have := Fintype.ofFinite pt.L
  rw [← pt.sum_obsLaw_mul G f p φ, ← ce.sum_obsLaw_mul φ]
  have hshift : ∑ y : PortObs m pt.L, pt.obsLaw G f p y * φ y -
      ∑ y : PortObs m pt.L, ce.obsLaw y * φ y =
      ∑ y : PortObs m pt.L, (pt.obsLaw G f p y - ce.obsLaw y) * (φ y - 1 / 2) := by
    have hsum_diff : ∑ y : PortObs m pt.L, (pt.obsLaw G f p y - ce.obsLaw y) = 0 := by
      rw [sum_sub_distrib, pt.sum_obsLaw, ce.sum_obsLaw, sub_self]
    calc _ = ∑ y, (pt.obsLaw G f p y - ce.obsLaw y) * φ y := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun y _ => by ring
      _ = ∑ y, (pt.obsLaw G f p y - ce.obsLaw y) * (φ y - 1 / 2) +
          (1 / 2) * ∑ y, (pt.obsLaw G f p y - ce.obsLaw y) := by
          rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hsum_diff, mul_zero, add_zero]
  rw [hshift]
  calc |∑ y, (pt.obsLaw G f p y - ce.obsLaw y) * (φ y - 1 / 2)|
      ≤ ∑ y, |(pt.obsLaw G f p y - ce.obsLaw y) * (φ y - 1 / 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |pt.obsLaw G f p y - ce.obsLaw y| * (1 / 2) := by
        refine sum_le_sum fun y _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact abs_le.2 ⟨by linarith [(hφ y).1], by linarith [(hφ y).2]⟩
    _ = (1 / 2 : ℝ) * ∑ y, |pt.obsLaw G f p y - ce.obsLaw y| := by
        rw [← sum_mul, mul_comm]

/-- Chosen rate-adjusted site bias at a single suppressed leaf `r` and port `i`. -/
private noncomputable def leafAdjSiteP {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r)
    {t : Fin m → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (i : Fin m) :
    Fin ((portEdges r i).length + 1) → ℝ :=
  (ContactExperiment.exists_port_rate_adjust
    (p := fun s => p (rawSiteEdge r ⟨i, s⟩)) (fun _ => hp _)
    (by rw [prod_one_sub_rawSiteEdge]; unfold portHitProb; ring)
    (portHitProb_mem_Icc hp _ i).1
    ((portHitProb_le_largeWeightSum hp _ i).trans (by linarith [hr.largeWeight_lt]))
    (ht i).1 (ht i).2).choose

private lemma leafAdjSiteP_spec {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {pt : PortTriple m T} {G : Network V E} {f : T → V} {p : E → ℝ}
    (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r)
    {t : Fin m → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) (i : Fin m) :
    IsBias (leafAdjSiteP hp hr ht i) ∧
      (∏ s, (1 - leafAdjSiteP hp hr ht i s) = 1 - t i) ∧
      (∑ s : Fin (portEdges r i).length,
          |p (rawSiteEdge r ⟨i, s⟩) - leafAdjSiteP hp hr ht i s.castSucc|) +
        leafAdjSiteP hp hr ht i (Fin.last (portEdges r i).length) ≤
        3 * |portHitProb p r.supList i - t i| :=
  (ContactExperiment.exists_port_rate_adjust
    (p := fun s => p (rawSiteEdge r ⟨i, s⟩)) (fun _ => hp _)
    (by rw [prod_one_sub_rawSiteEdge]; unfold portHitProb; ring)
    (portHitProb_mem_Icc hp _ i).1
    ((portHitProb_le_largeWeightSum hp _ i).trans (by linarith [hr.largeWeight_lt]))
    (ht i).1 (ht i).2).choose_spec

/-- Rate-adjusted `ContactExperiment` built from an abstract leaf list `leaves`. -/
private noncomputable def leavesContactExperiment {m : ℕ} {T V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E)
    (f : T → V) {p : E → ℝ} (hp : IsBias p) (leaves : List (SupLeafRec m E))
    (hleaves_inv : ∀ z : Fin leaves.length, LeafInv pt G f p leaves[z])
    (hsum_one : ∑ z : Fin leaves.length, leaves[z].weight = 1)
    {t : Fin m → ℝ} (ht_mem : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    ContactExperiment m pt.L t where
  Env := Fin leaves.length
  fintypeEnv := inferInstance
  decEqEnv := inferInstance
  envW := fun z => leaves[z].weight
  envW_nonneg := fun z => (hleaves_inv z).weight_nonneg
  sum_envW := hsum_one
  numSites := fun z i => (portEdges leaves[z] i).length + 1
  siteP := fun z i => leafAdjSiteP hp (hleaves_inv z) ht_mem i
  siteP_mem := fun z i => (leafAdjSiteP_spec hp (hleaves_inv z) ht_mem i).1
  prod_one_sub_siteP := fun z i => (leafAdjSiteP_spec hp (hleaves_inv z) ht_mem i).2.1
  graph := fun z => leafLiftGraph pt G f leaves[z]

open Classical in
/-- Total-variation bound from per-environment conditional-expectation error. -/
private lemma tv_le_of_condErr_le {m : ℕ} {T V E : Type*} [Finite T]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V)
    (p : E → ℝ) {t : Fin m → ℝ} (ce : ContactExperiment m pt.L t)
    (F0 : (PortObs m pt.L → ℝ) → ce.Env → ℝ)
    (hsum_F0 : ∀ φ, ce.envExp (F0 φ) = bernExp p (fun ω => φ (pt.obs G f ω)))
    {e : ℝ}
    (hcond_err : ∀ φ : PortObs m pt.L → ℝ, (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) →
      ce.envExp (fun z => |F0 φ z - ce.condExp φ z|) ≤ e) :
    (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| ≤ e := by
  have := Fintype.ofFinite pt.L
  let φ_tv : PortObs m pt.L → ℝ := fun y => if ce.obsLaw y ≤ pt.obsLaw G f p y then 1 else 0
  have hφ_tv : ∀ y, φ_tv y ∈ Set.Icc (0 : ℝ) 1 := fun y => by
    dsimp [φ_tv]; split_ifs <;> norm_num
  have hsum_eq : (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| =
      bernExp p (fun ω => φ_tv (pt.obs G f ω)) - ce.exp φ_tv := by
    rw [← pt.sum_obsLaw_mul G f p φ_tv, ← ce.sum_obsLaw_mul φ_tv, ← sum_sub_distrib]
    have hsum0 : ∑ y : PortObs m pt.L, (pt.obsLaw G f p y - ce.obsLaw y) = 0 := by
      rw [sum_sub_distrib, pt.sum_obsLaw, ce.sum_obsLaw, sub_self]
    have hpos_neg : ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| =
        2 * ∑ y : PortObs m pt.L, (pt.obsLaw G f p y * φ_tv y - ce.obsLaw y * φ_tv y) := by
      have h1 : ∀ y : PortObs m pt.L,
          |pt.obsLaw G f p y - ce.obsLaw y| + (pt.obsLaw G f p y - ce.obsLaw y) =
          2 * (pt.obsLaw G f p y * φ_tv y - ce.obsLaw y * φ_tv y) := fun y => by
        dsimp [φ_tv]
        by_cases h : ce.obsLaw y ≤ pt.obsLaw G f p y
        · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
        · rw [ite_eq_right h, abs_of_neg (sub_neg.2 (lt_of_not_ge h))]; ring
      have h2 : ∑ y : PortObs m pt.L, (|pt.obsLaw G f p y - ce.obsLaw y| +
          (pt.obsLaw G f p y - ce.obsLaw y)) =
          ∑ y, 2 * (pt.obsLaw G f p y * φ_tv y - ce.obsLaw y * φ_tv y) :=
        sum_congr rfl fun y _ => h1 y
      rw [sum_add_distrib, hsum0, add_zero, ← mul_sum] at h2
      exact h2
    linarith only [hpos_neg]
  rw [hsum_eq, ← hsum_F0 φ_tv, ContactExperiment.exp, ← ce.envExp_sub]
  exact (le_abs_self _).trans ((ce.abs_envExp_le _).trans (hcond_err φ_tv hφ_tv))

/-- Approximate monotone environment association from `L¹` conditional error. -/
private lemma envCov_ge_of_condErr_le {m : ℕ} {L : Type*} {t : Fin m → ℝ}
    (ce : ContactExperiment m L t) (F0 : (PortObs m L → ℝ) → ce.Env → ℝ)
    (hF0_mem : ∀ φ, (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → ∀ z, F0 φ z ∈ Set.Icc (0 : ℝ) 1)
    (hcov0 : ∀ φ ψ, Monotone φ → Monotone ψ → 0 ≤ ce.envCov (F0 φ) (F0 ψ))
    {e : ℝ}
    (hcond_err : ∀ φ : PortObs m L → ℝ, (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) →
      ce.envExp (fun z => |F0 φ z - ce.condExp φ z|) ≤ e)
    {φ ψ : PortObs m L → ℝ} (hφ_mono : Monotone φ) (hψ_mono : Monotone ψ)
    (hφ_mem : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (hψ_mem : ∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) :
    -4 * e ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ) := by
  have hF₁_mem : ∀ z, ce.condExp φ z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨bernExp_nonneg (ce.isBias_siteBias z) fun σ => (hφ_mem _).1,
      (bernExp_mono (ce.isBias_siteBias z) fun σ => (hφ_mem _).2).trans_eq (bernExp_const _ 1)⟩
  have hdiff := abs_envCov_sub_le ce (F₁ := F0 φ) (G₂ := ce.condExp ψ)
    (hF0_mem ψ hψ_mem) hF₁_mem
  have h0 := hcov0 φ ψ hφ_mono hψ_mono
  have he1 := hcond_err φ hφ_mem
  have he2 := hcond_err ψ hψ_mem
  have := (abs_le.1 hdiff).2
  linarith only [h0, this, he1, he2]

open Classical in
private theorem leaves_disagreement_le {m : ℕ} {T V E : Type*} [Finite T]
  [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 32)
    (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (leaves : List (SupLeafRec m E))
    (hleaves_inv : ∀ z : Fin leaves.length, LeafInv pt G f p leaves[z])
    (hsum_one : ∑ z : Fin leaves.length, leaves[z].weight = 1)
    (hsum_condOn : ∀ F : (E → Bool) → ℝ,
      ∑ z : Fin leaves.length, leaves[z].weight *
        condOn p leaves[z].ordSet F leaves[z].baseVal = bernExp p F)
    (hsum_largeFail : ∑ z : Fin leaves.length, leaves[z].weight *
      largeFailSum pt G f p leaves[z].ordSet leaves[z].baseVal leaves[z].supList ≤ 2 * τ)
    (hsum_rate : ∑ i : Fin m, ∑ z : Fin leaves.length, leaves[z].weight *
      |portHitProb p leaves[z].supList i - connProb (G.termLaw f p) (pt.B i) (pt.A i)| ≤
      500 * (m : ℝ) ^ 2 * τ)
    (ht_mem : ∀ i, connProb (G.termLaw f p) (pt.B i) (pt.A i) ∈ Set.Icc (0 : ℝ) (2 / 3)) :
    let ce := leavesContactExperiment pt G f hp leaves hleaves_inv hsum_one ht_mem
    ce.envExp (fun z : Fin leaves.length =>
      bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
        (fun σ => if pt.obs G f (recon (hleaves_inv z) σ) ≠ leafBaseObs pt G f leaves[z] σ
          then (1 : ℝ) else 0)) ≤ 500 * (m : ℝ) ^ 2 * τ + 5 * τ := by
  intro ce
  let t : Fin m → ℝ := fun i => connProb (G.termLaw f p) (pt.B i) (pt.A i)
  have ht_eq : ∀ i : Fin m, t i = bernExp p (indGuard pt G f i) := fun i => by
    dsimp only [t]; rw [connProb_termLaw, bernProb_def]
    refine bernExp_congr p fun ω => by unfold indGuard indTripleGuard; simp [Set.indicator_apply]
  have hswap : ∀ (F : Fin leaves.length → Fin m → ℝ),
      ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, F z i) =
        ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length => F z i) :=
    fun F => by
      change (∑ z : Fin leaves.length, leaves[z].weight * ∑ i, F z i) =
        ∑ i, ∑ z : Fin leaves.length, leaves[z].weight * F z i
      simp_rw [mul_sum]
      rw [sum_comm]
  let disProb (z : Fin leaves.length) : ℝ :=
    bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
      (fun σ => if pt.obs G f (recon (hleaves_inv z) σ) ≠ leafBaseObs pt G f leaves[z] σ
        then (1 : ℝ) else 0)
  let f1 : Fin leaves.length → Fin m → ℝ := fun z i =>
    bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
      (fun σ => if (∃ s, σ ⟨i, s⟩ = true) ∧
          ¬G.conn (recon (hleaves_inv z) σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0)
  let f2 : Fin leaves.length → Fin m → ℝ := fun z i =>
    bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
      (fun σ => if ¬(∃ s, σ ⟨i, s⟩ = true) ∧
          G.conn (recon (hleaves_inv z) σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0)
  let fl : Fin leaves.length → Fin m → ℝ := fun z i =>
    condOn p leaves[z].ordSet
      (fun ω => if G.termPartition f ω ∈ pt.leakEvent i then (1 : ℝ) else 0) leaves[z].baseVal
  have hdis_bound : ce.envExp disProb ≤ 500 * (m : ℝ) ^ 2 * τ + 5 * τ := by
    have hfail1 : ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, f1 z i) ≤ 2 * τ :=
      (ce.envExp_mono fun z : Fin leaves.length =>
        rawFail1_le_largeFailSum pt G f hp (hleaves_inv z)).trans hsum_largeFail
    have hfail2 : ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, f2 z i) ≤
        500 * (m : ℝ) ^ 2 * τ + 2 * τ := by
      rw [hswap f2]
      have hid : ∀ i : Fin m, ce.envExp (fun z : Fin leaves.length => f2 z i) =
          (t i - ce.envExp (fun z : Fin leaves.length => portHitProb p leaves[z].supList i)) +
          ce.envExp (fun z : Fin leaves.length => f1 z i) := fun i => by
        let gG : Fin leaves.length → ℝ := fun z =>
          condOn p leaves[z].ordSet (indGuard pt G f i) leaves[z].baseVal
        let gP : Fin leaves.length → ℝ := fun z => portHitProb p leaves[z].supList i
        have hpt : (fun z : Fin leaves.length => f2 z i) =
            fun z => (gG z - gP z) + f1 z i :=
          funext fun z => rawFail2_eq_sub_add pt G f p (hleaves_inv z) i
        have hgi : ce.envExp gG = t i := by rw [ht_eq i]; exact hsum_condOn _
        calc ce.envExp (fun z : Fin leaves.length => f2 z i)
            = ce.envExp (fun z : Fin leaves.length => (gG z - gP z) + f1 z i) :=
              congrArg ce.envExp hpt
          _ = ce.envExp (fun z : Fin leaves.length => gG z - gP z) +
              ce.envExp (fun z : Fin leaves.length => f1 z i) :=
              ce.envExp_add (fun z : Fin leaves.length => gG z - gP z)
                (fun z : Fin leaves.length => f1 z i)
          _ = (ce.envExp gG - ce.envExp gP) +
              ce.envExp (fun z : Fin leaves.length => f1 z i) :=
              congrArg (· + _) (ce.envExp_sub gG gP)
          _ = (t i - ce.envExp gP) + ce.envExp (fun z : Fin leaves.length => f1 z i) :=
              congrArg (fun x => (x - ce.envExp gP) + _) hgi
      simp_rw [hid, sum_add_distrib]
      have hsub_le : ∑ i : Fin m,
            (t i - ce.envExp (fun z : Fin leaves.length => portHitProb p leaves[z].supList i)) ≤
          ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length =>
            |portHitProb p leaves[z].supList i - t i|) :=
        sum_le_sum fun i _ =>
          calc t i - ce.envExp (fun z : Fin leaves.length => portHitProb p leaves[z].supList i)
              = ce.envExp (fun _ : Fin leaves.length => t i) -
                  ce.envExp (fun z : Fin leaves.length => portHitProb p leaves[z].supList i) :=
                congrArg (· - _) (ce.envExp_const (t i)).symm
            _ = ce.envExp (fun z : Fin leaves.length =>
                  t i - portHitProb p leaves[z].supList i) :=
                (ce.envExp_sub (fun _ : Fin leaves.length => t i)
                  (fun z : Fin leaves.length => portHitProb p leaves[z].supList i)).symm
            _ ≤ ce.envExp (fun z : Fin leaves.length =>
                  |portHitProb p leaves[z].supList i - t i|) :=
                ce.envExp_mono fun z : Fin leaves.length => by
                  rw [abs_sub_comm]; exact le_abs_self _
      have hfail1' : ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length => f1 z i) ≤ 2 * τ := by
        rwa [← hswap f1]
      have hrate' : ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length =>
          |portHitProb p leaves[z].supList i - t i|) ≤ 500 * (m : ℝ) ^ 2 * τ := hsum_rate
      linarith only [hsub_le, hrate', hfail1']
    have hleak_sum : ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, fl z i) ≤ τ := by
      rw [hswap fl]
      have heq : ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length => fl z i) =
          ∑ i : Fin m, lawProb (G.termLaw f p) (pt.leakEvent i) :=
        sum_congr rfl fun i _ => by
          change ∑ z : Fin leaves.length, leaves[z].weight * _ = _
          rw [hsum_condOn, lawProb_termLaw, bernProb_def]
          exact bernExp_congr p fun ω => by simp [Set.indicator_apply]
      rw [heq]
      have hsplit_nn : 0 ≤ ∑ i : Fin m, lawProb (G.termLaw f p) (pt.splitEvent i) :=
        sum_nonneg fun i _ => lawProb_nonneg (G.termLaw_nonneg f hp) _
      have hcov_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m with i < j, pt.guardCov (G.termLaw f p) i j :=
        sum_nonneg fun i _ => sum_nonneg fun j _ => by
          rw [PortTriple.guardCov_termLaw]
          exact bernCov_nonneg hp (monotone_indGuard pt G f i) (monotone_indGuard pt G f j)
      unfold PortTriple.ContactHyp at hhyp
      rw [sum_add_distrib] at hhyp
      have hτ4 : τ ^ 4 ≤ τ := by
        calc τ ^ 4 = τ * τ ^ 3 := by ring
          _ ≤ τ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hτ0.le (by linarith)) hτ0.le
          _ = τ := mul_one τ
      linarith only [hhyp, hsplit_nn, hcov_nn, hτ4]
    have hmono : ce.envExp disProb ≤
        ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, f1 z i) +
        ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, f2 z i) +
        ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, fl z i) := by
      have h1 := ce.envExp_mono fun z : Fin leaves.length =>
        rawDisProb_le_sum pt G f hp (hleaves_inv z)
      have hadd1 := ce.envExp_add
        (fun z : Fin leaves.length => (∑ i : Fin m, f1 z i) + ∑ i : Fin m, f2 z i)
        (fun z : Fin leaves.length => ∑ i : Fin m, fl z i)
      have hadd2 := ce.envExp_add
        (fun z : Fin leaves.length => ∑ i : Fin m, f1 z i)
        (fun z : Fin leaves.length => ∑ i : Fin m, f2 z i)
      exact h1.trans_eq (hadd1.trans (congrArg (· + _) hadd2))
    linarith only [hmono, hfail1, hfail2, hleak_sum]
  exact hdis_bound

open Classical in
private lemma leaves_condExp_error {m : ℕ} {T V E : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E)
    (f : T → V) {p : E → ℝ} (hp : IsBias p) (leaves : List (SupLeafRec m E))
    (hleaves_inv : ∀ z : Fin leaves.length, LeafInv pt G f p leaves[z])
    (hsum_one : ∑ z : Fin leaves.length, leaves[z].weight = 1)
    {t : Fin m → ℝ} (ht_mem : ∀ i, t i ∈ Set.Icc (0 : ℝ) (2 / 3))
    {φ : PortObs m pt.L → ℝ} (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) (z : Fin leaves.length) :
    let ce := leavesContactExperiment pt G f hp leaves hleaves_inv hsum_one ht_mem
    |condOn p leaves[z].ordSet (fun ω => φ (pt.obs G f ω)) leaves[z].baseVal - ce.condExp φ z| ≤
      (bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
        (fun σ => if pt.obs G f (recon (hleaves_inv z) σ) ≠ leafBaseObs pt G f leaves[z] σ
          then (1 : ℝ) else 0)) + 3 * ∑ i : Fin m, |portHitProb p leaves[z].supList i - t i| := by
  intro ce
  have hraw := rawCondErr_le pt G f hp (hleaves_inv z) (fun i => ce.siteP z i)
    (fun i => ce.siteP_mem z i)
    (fun i => (leafAdjSiteP_spec hp (hleaves_inv z) ht_mem i).2.2)
    (ce.fullGraph z)
    (by
      ext u v
      simp only [ContactExperiment.fullGraph, SimpleGraph.fromRel_adj]
      rcases u with (l₁ | i₁) | s₁ <;> rcases v with (l₂ | i₂) | s₂ <;> exact Iff.rfl) hφ
  have hce_eq : ce.condExp φ z =
      bernExp (fun u : Σ i : Fin m, Fin ((portEdges leaves[z] i).length + 1) =>
          ce.siteP z u.1 u.2)
        (fun σ => φ ((fun i => decide (∃ s : Fin ((portEdges leaves[z] i).length + 1),
            σ ⟨i, s⟩ = true),
          (siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ)).comap Sum.inl))) := by
    unfold ContactExperiment.condExp ContactExperiment.siteBias ContactExperiment.obs
    refine bernExp_congr _ fun σ => congrArg φ (Prod.ext (funext fun i => ?_) rfl)
    simp only [decide_eq_decide]; exact Iff.rfl
  rw [hce_eq]; exact hraw

open Classical in
/-- Build the rate-adjusted `ContactExperiment` from any abstract leaf list `leaves` satisfying
`LeafInv` and the five summary bounds (keeping `leaves` opaque so `exploreTree` is never unfolded
inside `ContactExperiment` proofs). -/
private theorem exists_ce_of_leaves {m : ℕ} {T V E : Type*} [Finite T] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (hm : 0 < m) (pt : PortTriple m T)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 32)
    (ht_sum : ∑ i : Fin m, connProb (G.termLaw f p) (pt.B i) (pt.A i) ≤ 1 / 16)
    (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (leaves : List (SupLeafRec m E))
    (hleaves_inv : ∀ z : Fin leaves.length, LeafInv pt G f p leaves[z])
    (hsum_one : ∑ z : Fin leaves.length, leaves[z].weight = 1)
    (hsum_condOn : ∀ F : (E → Bool) → ℝ,
      ∑ z : Fin leaves.length, leaves[z].weight *
        condOn p leaves[z].ordSet F leaves[z].baseVal = bernExp p F)
    (hsum_largeFail : ∑ z : Fin leaves.length, leaves[z].weight *
      largeFailSum pt G f p leaves[z].ordSet leaves[z].baseVal leaves[z].supList ≤ 2 * τ)
    (hsum_rate : ∑ i : Fin m, ∑ z : Fin leaves.length, leaves[z].weight *
      |portHitProb p leaves[z].supList i - connProb (G.termLaw f p) (pt.B i) (pt.A i)| ≤
      500 * (m : ℝ) ^ 2 * τ)
    (hsum_cov : ∀ φ ψ : PortObs m pt.L → ℝ, Monotone φ → Monotone ψ →
      (∑ z : Fin leaves.length, leaves[z].weight *
        condOn p leaves[z].ordSet (fun ω => φ (pt.obs G f ω)) leaves[z].baseVal) *
      (∑ z : Fin leaves.length, leaves[z].weight *
        condOn p leaves[z].ordSet (fun ω => ψ (pt.obs G f ω)) leaves[z].baseVal) ≤
      ∑ z : Fin leaves.length, leaves[z].weight *
        (condOn p leaves[z].ordSet (fun ω => φ (pt.obs G f ω)) leaves[z].baseVal *
          condOn p leaves[z].ordSet (fun ω => ψ (pt.obs G f ω)) leaves[z].baseVal)) :
    let t : Fin m → ℝ := fun i => connProb (G.termLaw f p) (pt.B i) (pt.A i)
    let e : ℝ := 10000 * (m : ℝ) ^ 2 * τ
    ∃ ce : ContactExperiment m pt.L t,
      (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| ≤ e ∧
      (∀ φ ψ : PortObs m pt.L → ℝ, Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ)) ∧
      ((∀ i, 0 < t i) → ∀ (S₁ S₂ : Finset (Fin m)) (φ ψ : PortObs m pt.L → ℝ),
        Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ patternProb t S₁ * patternProb t S₂ *
          ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ)) := by
  have := Fintype.ofFinite pt.L
  dsimp only
  set t : Fin m → ℝ := fun i => connProb (G.termLaw f p) (pt.B i) (pt.A i)
  set e : ℝ := 10000 * (m : ℝ) ^ 2 * τ
  have ht_mem : ∀ i : Fin m, t i ∈ Set.Icc (0 : ℝ) (2 / 3) := fun i => by
    have hnn : ∀ j : Fin m, 0 ≤ t j := fun _ => lawProb_nonneg (G.termLaw_nonneg f hp) _
    exact ⟨hnn i, by linarith [(single_le_sum (fun j _ => hnn j) (mem_univ i)).trans ht_sum]⟩
  set ce : ContactExperiment m pt.L t :=
    leavesContactExperiment pt G f hp leaves hleaves_inv hsum_one ht_mem
  have hswap : ∀ (F : Fin leaves.length → Fin m → ℝ),
      ce.envExp (fun z : Fin leaves.length => ∑ i : Fin m, F z i) =
        ∑ i : Fin m, ce.envExp (fun z : Fin leaves.length => F z i) :=
    fun F => by
      change (∑ z : Fin leaves.length, leaves[z].weight * ∑ i, F z i) =
        ∑ i, ∑ z : Fin leaves.length, leaves[z].weight * F z i
      simp_rw [mul_sum]
      rw [sum_comm]
  let disProb (z : Fin leaves.length) : ℝ :=
    bernExp (fun u : RawSiteIdx leaves[z] => p (rawSiteEdge leaves[z] u))
      (fun σ => if pt.obs G f (recon (hleaves_inv z) σ) ≠ leafBaseObs pt G f leaves[z] σ
        then (1 : ℝ) else 0)
  have hdis_bound : ce.envExp disProb ≤ 500 * (m : ℝ) ^ 2 * τ + 5 * τ :=
    leaves_disagreement_le pt G f hp hτ0 hτ hhyp leaves hleaves_inv hsum_one hsum_condOn
      hsum_largeFail hsum_rate ht_mem
  let F0 : (PortObs m pt.L → ℝ) → Fin leaves.length → ℝ := fun φ z =>
    condOn p leaves[z].ordSet (fun ω => φ (pt.obs G f ω)) leaves[z].baseVal
  have hcond_err : ∀ (φ : PortObs m pt.L → ℝ), (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) →
      ce.envExp (fun z => |F0 φ z - ce.condExp φ z|) ≤ e := fun φ hφ => by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; nlinarith only [this]
    have hpt_z : ∀ z : Fin leaves.length,
        |F0 φ z - ce.condExp φ z| ≤
          disProb z + 3 * ∑ i : Fin m, |portHitProb p leaves[z].supList i - t i| := fun z => by
      exact leaves_condExp_error pt G f hp leaves hleaves_inv hsum_one ht_mem hφ z
    let rateSum : Fin leaves.length → ℝ := fun z =>
      ∑ i : Fin m, |portHitProb p leaves[z].supList i - t i|
    have hrate_env : ce.envExp rateSum ≤ 500 * (m : ℝ) ^ 2 * τ := by
      rw [show ce.envExp rateSum = ∑ i : Fin m,
          ce.envExp (fun z : Fin leaves.length => |portHitProb p leaves[z].supList i - t i|) from
        hswap _]
      exact hsum_rate
    calc ce.envExp (fun z : Fin leaves.length => |F0 φ z - ce.condExp φ z|)
        ≤ ce.envExp (fun z : Fin leaves.length => disProb z + 3 * rateSum z) :=
          ce.envExp_mono hpt_z
      _ = ce.envExp disProb + 3 * ce.envExp rateSum :=
          (ce.envExp_add disProb (fun z : Fin leaves.length => 3 * rateSum z)).trans
            (congrArg (ce.envExp disProb + ·) (ce.envExp_const_mul 3 rateSum))
      _ ≤ e := by dsimp [e]; nlinarith only [hdis_bound, hrate_env, hm1, hτ0]
  have hTV : (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| ≤ e :=
    tv_le_of_condErr_le pt G f p ce F0 (fun φ => hsum_condOn _) hcond_err
  have hassoc : ∀ φ ψ : PortObs m pt.L → ℝ, Monotone φ → Monotone ψ →
      (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
      -4 * e ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ) := fun φ ψ hφm hψm hφi hψi =>
    envCov_ge_of_condErr_le ce F0
      (fun φ' hφ' z => by
        dsimp [F0]; rw [condOn_eq_bernExp_condBias]
        exact ⟨bernExp_nonneg (isBias_condBias hp _ _) fun ω => (hφ' _).1,
          (bernExp_mono (isBias_condBias hp _ _) fun ω => (hφ' _).2).trans_eq (bernExp_const _ 1)⟩)
      (fun φ' ψ' h1 h2 => sub_nonneg.2 (hsum_cov φ' ψ' h1 h2))
      hcond_err hφm hψm hφi hψi
  exact ⟨ce, hTV, hassoc, fun ht_pos S₁ S₂ φ ψ hφm hψm hφi hψi => by
    have h := envCov_condPatternExp_ge_of_assoc ce ht_pos (c := 4 * e)
      (fun φ' ψ' h1 h2 h3 h4 => by simpa only [neg_mul] using hassoc φ' ψ' h1 h2 h3 h4)
      S₁ S₂ hφm hψm hφi hψi
    simpa only [neg_mul] using h⟩

/-- **Quantitative contact approximation**:
given a finite hyperedge network `G` with port triples `pt` (`m ≥ 1`), total guard mass
`∑ t_i ≤ 1 / 16`, `0 < τ ≤ 1 / 32`, and `pt.ContactHyp (G.termLaw f p) τ`, there exists a
`ContactExperiment m pt.L t` achieving total-variation distance `≤ 10000 m² τ` together with
monotone environment association `(2)` and pattern-conditioned association `(3)`. -/
theorem exists_contactExperiment_of_contactHyp (hm : 0 < m) (pt : PortTriple m T)
    (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 32)
    (ht_sum : ∑ i : Fin m, connProb (G.termLaw f p) (pt.B i) (pt.A i) ≤ 1 / 16)
    (hhyp : pt.ContactHyp (G.termLaw f p) τ) :
    let t : Fin m → ℝ := fun i => connProb (G.termLaw f p) (pt.B i) (pt.A i)
    let e : ℝ := 10000 * (m : ℝ) ^ 2 * τ
    ∃ ce : ContactExperiment m pt.L t,
      (1 / 2 : ℝ) * ∑ y : PortObs m pt.L, |pt.obsLaw G f p y - ce.obsLaw y| ≤ e ∧
      (∀ φ ψ : PortObs m pt.L → ℝ, Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ)) ∧
      ((∀ i, 0 < t i) → ∀ (S₁ S₂ : Finset (Fin m)) (φ ψ : PortObs m pt.L → ℝ),
        Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ patternProb t S₁ * patternProb t S₂ *
          ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ)) := by
  classical
  have := Fintype.ofFinite V
  set t₀ := exploreTree pt G f p τ
  set t_full := completeTree (detSet p) t₀
  have ht₀_val : t₀.Valid (detSet p) := exploreTree_valid pt G f p τ
  have ht_full_val : t_full.Valid (detSet p) := completeTree_valid ht₀_val
  have ht_eq : ∀ i : Fin m,
      connProb (G.termLaw f p) (pt.B i) (pt.A i) = bernExp p (indGuard pt G f i) := fun i => by
    rw [connProb_termLaw, bernProb_def]
    refine bernExp_congr p fun ω => by unfold indGuard indTripleGuard; simp [Set.indicator_apply]
  have hsum_guard : ∑ i : Fin m, bernExp p (indGuard pt G f i) ≤ 1 / 16 := by
    simpa only [← ht_eq] using ht_sum
  refine exists_ce_of_leaves hm pt G f hp hτ0 hτ ht_sum hhyp
    (supLeaves p (detSet p) (detVal p) [] 1 t_full) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    exact supLeaves_exploreAux_inv pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
      (detSet p) (detSet p) (detVal p) [] 1 0 0 zero_le_one Subset.rfl List.nodup_nil
      (fun e he => .inl he) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
      rfl (by norm_num) _ (List.getElem_mem _)
  · have h := sum_supLeaves_fin p (fun _ _ _ => (1 : ℝ)) (detSet p) (detSet p) (detVal p) [] t_full
    simpa only [mul_one, ExpTree.supExp_const] using h
  · intro F
    rw [sum_supLeaves_fin p (fun S' v' _ => condOn p S' F v')
      (detSet p) (detSet p) (detVal p) [] t_full,
      supExp_condOn_eq_condOn p F Subset.rfl (detVal p) [] ht_full_val, condOn_detSet]
  · rw [sum_supLeaves_fin p (fun S' v' U' => largeFailSum pt G f p S' v' U')
      (detSet p) (detSet p) (detVal p) [] t_full]
    have hlin : ∀ (S' : Finset E) (v' : E → Bool) (U' : List (E × Fin m)),
        largeFailSum pt G f p S' v' U' =
        condOn p S' (fun ω => (U'.map fun x =>
          if ω x.1 = true ∧ ¬G.conn ω (f (pt.B x.2)) (f (pt.A x.2)) then (1 : ℝ) else 0).sum) v' :=
      fun S' v' U' => by
      unfold largeFailSum
      induction U' with
      | nil => simp [condOn_eq_bernExp_condBias, bernExp_const]
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, condOn_eq_bernExp_condBias, bernExp_add]
    simp_rw [hlin]
    rw [supExp_condOn_completeTree p _ (detVal p) [] ht₀_val Subset.rfl]
    simp_rw [← hlin]
    exact supExp_largeFail_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
  · have hbridge : ∀ i : Fin m,
        ∑ z : Fin (supLeaves p (detSet p) (detVal p) [] 1 t_full).length,
          (supLeaves p (detSet p) (detVal p) [] 1 t_full)[z].weight *
            |portHitProb p (supLeaves p (detSet p) (detVal p) [] 1 t_full)[z].supList i -
              connProb (G.termLaw f p) (pt.B i) (pt.A i)| =
        ExpTree.supExp p (fun _ _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
          (detSet p) (detSet p) (detVal p) [] t₀ := fun i => by
      rw [ht_eq i, sum_supLeaves_fin p
        (fun _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
        (detSet p) (detSet p) (detVal p) [] t_full]
      exact supExp_U_only_completeTree p _ (detVal p) [] ht₀_val Subset.rfl
    simp_rw [hbridge]
    exact sum_supExp_abs_portHit_sub_guard_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
      hhyp hsum_guard
  · intro φ ψ hφ hψ
    rw [sum_supLeaves_fin p (fun S' v' _ => condOn p S' (fun ω => φ (pt.obs G f ω)) v'),
      sum_supLeaves_fin p (fun S' v' _ => condOn p S' (fun ω => ψ (pt.obs G f ω)) v'),
      sum_supLeaves_fin p (fun S' v' _ => condOn p S' (fun ω => φ (pt.obs G f ω)) v' *
        condOn p S' (fun ω => ψ (pt.obs G f ω)) v')]
    exact ExpTree.supExp_condOn_mul_ge hp (hφ.comp (pt.obs_mono G f)) (hψ.comp (pt.obs_mono G f))
      Subset.rfl (detVal p) [] ht_full_val

/-- **Contact approximation from pair tests**:
on any finite hyperedge network `G`, the pair-probability tests `pm.PairTests hm (G.termLaw f p) δ`
with `∑ t_i ≤ 1 / 16`, `0 < τ ≤ 1 / 32`, and `0 < δ ≤ q τ⁴ / (40 n²)` yield a
`ContactExperiment m pm.L t` with TV error `≤ 10000 m² τ` and monotone association `(2)`–`(3)`. -/
theorem exists_contactExperiment_of_pairTests [DecidableEq T] (hm : 0 < m)
    (pm : PortMonitorData m T) (G : Network V E) (f : T → V) {p : E → ℝ} (hp : IsBias p)
    {τ δ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 32)
    (ht_sum : ∑ i : Fin m, connProb (G.termLaw f p) (pm.B i) (pm.A i) ≤ 1 / 16)
    (hδ0 : 0 < δ)
    (hδ : δ ≤ connProb (G.termLaw f p) pm.U (pm.A ⟨0, hm⟩) * τ ^ 4 /
      (40 * ((4 * m + 2 + pm.L.card : ℕ) : ℝ) ^ 2))
    (hpt : pm.PairTests hm (G.termLaw f p) δ) :
    let t : Fin m → ℝ := fun i => connProb (G.termLaw f p) (pm.B i) (pm.A i)
    let e : ℝ := 10000 * (m : ℝ) ^ 2 * τ
    ∃ ce : ContactExperiment m pm.L t,
      (1 / 2 : ℝ) * ∑ y : PortObs m pm.L, |pm.toPortTriple.obsLaw G f p y - ce.obsLaw y| ≤ e ∧
      (∀ φ ψ : PortObs m pm.L → ℝ, Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ ce.envCov (ce.condExp φ) (ce.condExp ψ)) ∧
      ((∀ i, 0 < t i) → ∀ (S₁ S₂ : Finset (Fin m)) (φ ψ : PortObs m pm.L → ℝ),
        Monotone φ → Monotone ψ →
        (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) → (∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) →
        -4 * e ≤ patternProb t S₁ * patternProb t S₂ *
          ce.envCov (ce.condPatternExp S₁ φ) (ce.condPatternExp S₂ ψ)) := by
  have hmem : G.termLaw f p ∈ closure (hyperLaws T) :=
    subset_closure (G.termLaw_mem_hyperLaws f hp)
  have hhyp := pm.contactHyp_of_pairTests hm hmem hδ0.le hδ hpt
  exact exists_contactExperiment_of_contactHyp hm pm.toPortTriple G f hp hτ0 hτ ht_sum hhyp

end Percolation.SiteTrigger
