/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Contact.PortObs

/-!
# Random contact experiments

See `GUIDE.md` §10. Conditionally on a finite environment, each port has an independent set of
open sites. The environment may change the graph and the site biases, but not the success rate
of a port.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

/-- A **contact experiment** on `m` ports with exterior terminals `L` and fixed guard rates
`t : Fin m → ℝ`. -/
structure ContactExperiment (m : ℕ) (L : Type*) (t : Fin m → ℝ) where
  /-- The finite environment space. -/
  Env : Type
  /-- Finiteness of the environment space. -/
  fintypeEnv : Fintype Env
  /-- Decidable equality on environments. -/
  decEqEnv : DecidableEq Env
  /-- Environment probabilities. -/
  envW : Env → ℝ
  /-- Environment probabilities are nonnegative. -/
  envW_nonneg : ∀ z, 0 ≤ envW z
  /-- Environment probabilities sum to one. -/
  sum_envW : ∑ z, envW z = 1
  /-- Number of independent sites at port `i` in environment `z`. -/
  numSites : Env → Fin m → ℕ
  /-- Opening probability of site `s` at port `i` in environment `z`. -/
  siteP : (z : Env) → (i : Fin m) → Fin (numSites z i) → ℝ
  /-- Every site probability lies in `[0, 1]`. -/
  siteP_mem : ∀ z i s, siteP z i s ∈ Set.Icc (0 : ℝ) 1
  /-- In every environment, port `i` has guard probability exactly `t i`. -/
  prod_one_sub_siteP : ∀ z i, ∏ s, (1 - siteP z i s) = 1 - t i
  /-- Per-environment deterministic contact graph on `L` and all port sites. -/
  graph : (z : Env) → SimpleGraph (L ⊕ Σ i : Fin m, Fin (numSites z i))

attribute [instance] ContactExperiment.fintypeEnv ContactExperiment.decEqEnv

namespace ContactExperiment

variable {m : ℕ} {L : Type*} {t : Fin m → ℝ} (ce : ContactExperiment m L t)

/-- The index type of all port sites in environment `z`. -/
abbrev SiteIdx (z : ce.Env) : Type :=
  Σ i : Fin m, Fin (ce.numSites z i)

/-- The site biases in environment `z`. -/
def siteBias (z : ce.Env) : ce.SiteIdx z → ℝ :=
  fun u => ce.siteP z u.1 u.2

/-- The site biases form a valid bias vector. -/
theorem isBias_siteBias (z : ce.Env) : IsBias (ce.siteBias z) :=
  fun u => ce.siteP_mem z u.1 u.2

/-- The full site-percolation graph in environment `z`: terminals `L ⊕ Fin m` together with all port
sites, where mark `i` is adjacent precisely to the sites of port `i`, and edges among `L` and the
sites come from `ce.graph z`. -/
def fullGraph (z : ce.Env) : SimpleGraph ((L ⊕ Fin m) ⊕ ce.SiteIdx z) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl (.inl l₁), .inl (.inl l₂) => (ce.graph z).Adj (.inl l₁) (.inl l₂)
    | .inl (.inl l), .inr s => (ce.graph z).Adj (.inl l) (.inr s)
    | .inl (.inr i), .inr s => s.1 = i
    | .inr s₁, .inr s₂ => (ce.graph z).Adj (.inr s₁) (.inr s₂)
    | _, _ => False

/-- The observation produced by environment `z` and site configuration `σ`. -/
def obs (z : ce.Env) (σ : ce.SiteIdx z → Bool) : PortObs m L :=
  (fun i => decide (∃ s : Fin (ce.numSites z i), σ ⟨i, s⟩ = true),
    (siteConn (ce.fullGraph z) (Sum.elim (fun _ => true) σ)).comap Sum.inl)

/-- In a fixed environment, `obs` is monotone in the site configuration `σ`. -/
theorem obs_mono (z : ce.Env) : Monotone (ce.obs z) := by
  intro σ σ' hσ
  refine ⟨fun i => ?_, fun x y hxy => ?_⟩
  · dsimp [obs]
    by_cases h : ∃ s, σ ⟨i, s⟩ = true
    · obtain ⟨s, hs⟩ := h
      simp [show ∃ s, σ ⟨i, s⟩ = true from ⟨s, hs⟩,
        show ∃ s, σ' ⟨i, s⟩ = true from ⟨s, Bool.le_iff_imp.1 (hσ ⟨i, s⟩) hs⟩]
    · simp [h]
  · refine siteConn_mono (ce.fullGraph z) (fun v => ?_) hxy
    rcases v with a | s
    · exact le_rfl
    · exact hσ s

/-- Conditional expectation of `f(Y*)` given environment `z`. -/
noncomputable def condExp (f : PortObs m L → ℝ) (z : ce.Env) : ℝ :=
  bernExp (ce.siteBias z) fun σ => f (ce.obs z σ)

/-- Expectation over the environment `z`. -/
noncomputable def envExp (F : ce.Env → ℝ) : ℝ := lawExp ce.envW F

/-- The environment average as a weighted sum. -/
theorem envExp_apply (F : ce.Env → ℝ) : ce.envExp F = ∑ z, ce.envW z * F z :=
  lawExp_apply _ _

/-- Covariance of two environment functions. -/
noncomputable def envCov (F G : ce.Env → ℝ) : ℝ :=
  ce.envExp (fun z => F z * G z) - ce.envExp F * ce.envExp G

/-- Unconditional expectation of `f(Y*)`. -/
noncomputable def exp (f : PortObs m L → ℝ) : ℝ :=
  ce.envExp (ce.condExp f)

open scoped Classical in
/-- The marginal law of `Y*` on `PortObs m L`. -/
noncomputable def obsLaw (y : PortObs m L) : ℝ :=
  ce.exp fun y' => if y' = y then 1 else 0

/-- The normalization of the environment weights makes constant averages exact. -/
theorem envExp_const (c : ℝ) : ce.envExp (fun _ => c) = c := by
  rw [envExp_apply, ← sum_mul, ce.sum_envW, one_mul]

/-- Environment expectation preserves addition. -/
theorem envExp_add (F G : ce.Env → ℝ) :
    ce.envExp (fun z => F z + G z) = ce.envExp F + ce.envExp G :=
  map_add (lawExp ce.envW) F G

/-- Environment expectation preserves subtraction. -/
theorem envExp_sub (F G : ce.Env → ℝ) :
    ce.envExp (fun z => F z - G z) = ce.envExp F - ce.envExp G :=
  map_sub (lawExp ce.envW) F G

/-- A constant factor can be taken outside the environment expectation. -/
theorem envExp_const_mul (c : ℝ) (F : ce.Env → ℝ) :
    ce.envExp (fun z => c * F z) = c * ce.envExp F :=
  map_smul (lawExp ce.envW) c F

/-- Environment expectation preserves pointwise inequalities. -/
theorem envExp_mono {F G : ce.Env → ℝ} (h : ∀ z, F z ≤ G z) :
    ce.envExp F ≤ ce.envExp G := lawExp_mono ce.envW_nonneg h

/-- A nonnegative response has nonnegative expectation. -/
theorem envExp_nonneg {F : ce.Env → ℝ} (h : ∀ z, 0 ≤ F z) : 0 ≤ ce.envExp F :=
  (ce.envExp_const 0).symm.le.trans (ce.envExp_mono h)

/-- Absolute environment mean is bounded by mean absolute value. -/
theorem abs_envExp_le (F : ce.Env → ℝ) : |ce.envExp F| ≤ ce.envExp (fun z => |F z|) :=
  abs_lawExp_le ce.envW_nonneg F

/-- Adding a constant to either argument does not change `envCov`. -/
theorem envCov_add_const_left (c : ℝ) (F G : ce.Env → ℝ) :
    ce.envCov (fun z => F z + c) G = ce.envCov F G := by
  simp only [envCov, add_mul, envExp_add, envExp_const_mul, envExp_const]
  ring

/-- Adding a constant to the second response preserves covariance. -/
theorem envCov_add_const_right (c : ℝ) (F G : ce.Env → ℝ) :
    ce.envCov F (fun z => G z + c) = ce.envCov F G := by
  simp only [envCov, mul_add, envExp_add, envExp_const]
  have h : (fun z => F z * c) = fun z => c * F z := funext fun z => mul_comm _ _
  rw [h, envExp_const_mul]
  ring

/-- Covariance is homogeneous in the first argument. -/
theorem envCov_const_mul_left (c : ℝ) (F G : ce.Env → ℝ) :
    ce.envCov (fun z => c * F z) G = c * ce.envCov F G := by
  simp only [envCov, mul_assoc, envExp_const_mul]
  ring

/-- Covariance is homogeneous in the second argument. -/
theorem envCov_const_mul_right (c : ℝ) (F G : ce.Env → ℝ) :
    ce.envCov F (fun z => c * G z) = c * ce.envCov F G := by
  simp only [envCov, mul_left_comm _ c, envExp_const_mul]
  ring

/-- Negating both responses preserves covariance. -/
theorem envCov_neg_both (F G : ce.Env → ℝ) :
    ce.envCov (fun z => -F z) (fun z => -G z) = ce.envCov F G := by
  have h1 : (fun z => -F z) = fun z => (-1 : ℝ) * F z := funext fun z => by ring
  have h2 : (fun z => -G z) = fun z => (-1 : ℝ) * G z := funext fun z => by ring
  rw [h1, h2, envCov_const_mul_left, envCov_const_mul_right]
  ring

/-- The mean under the observation law is the iterated expectation. -/
theorem sum_obsLaw_mul [Finite L] (f : PortObs m L → ℝ) :
    ∑ y, ce.obsLaw y * f y = ce.exp f := by
  classical
  have := Fintype.ofFinite L
  simp only [obsLaw, exp, envExp_apply, condExp, bernExp, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_eq_single (ce.obs z σ)]
  · simp [mul_assoc]
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (mem_univ _) h

/-- Each observation has nonnegative mass. -/
theorem obsLaw_nonneg (y : PortObs m L) : 0 ≤ ce.obsLaw y := by
  classical
  refine ce.envExp_nonneg fun z => bernExp_nonneg (ce.isBias_siteBias z) fun σ => ?_
  dsimp only
  split_ifs <;> norm_num

/-- The observation law has total mass one. -/
theorem sum_obsLaw [Finite L] : ∑ y, ce.obsLaw y = 1 := by
  have h := ce.sum_obsLaw_mul (fun _ => 1)
  have hc : ce.condExp (fun _ => 1) = fun _ => 1 := funext fun z => bernExp_const (ce.siteBias z) 1
  simp only [mul_one, exp] at h
  rw [hc, envExp_const] at h
  exact h

/-- Evaluate the bias at an individual site of a given port. -/
theorem siteBias_apply (z : ce.Env) (u : ce.SiteIdx z) :
    ce.siteBias z u = ce.siteP z u.1 u.2 := rfl

/-- A guard is on exactly when at least one of its sites is open. -/
theorem obs_guard_iff (z : ce.Env) (σ : ce.SiteIdx z → Bool) (i : Fin m) :
    (ce.obs z σ).1 i = true ↔ ∃ s, σ ⟨i, s⟩ = true := decide_eq_true_iff

/-- Evaluate a conditional mean at a fixed environment. -/
theorem condExp_apply (f : PortObs m L → ℝ) (z : ce.Env) :
    ce.condExp f z = bernExp (ce.siteBias z) fun σ => f (ce.obs z σ) := rfl

/-- The environment covariance is the mixed moment less the product of the means. -/
theorem envCov_def (F G : ce.Env → ℝ) :
    ce.envCov F G = ce.envExp (fun z => F z * G z) - ce.envExp F * ce.envExp G := rfl

/-- Average the conditional mean over all environments. -/
theorem exp_def (f : PortObs m L → ℝ) : ce.exp f = ce.envExp (ce.condExp f) := rfl

/-- The conditional expectation of a constant is independent of the environment. -/
@[simp] theorem condExp_const (c : ℝ) (z : ce.Env) : ce.condExp (fun _ => c) z = c :=
  bernExp_const _ _

/-- Constant observables have the same expectation under every experiment. -/
@[simp] theorem exp_const (c : ℝ) : ce.exp (fun _ => c) = c := by
  rw [exp_def, show ce.condExp (fun _ => c) = fun _ => c from funext (ce.condExp_const c),
    envExp_const]

end ContactExperiment

end Percolation
