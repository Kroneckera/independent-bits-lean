/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import Percolation.Elimination.Defs
public import Percolation.Network.FreshExterior
public import Percolation.Tools.Markov.Oscillation

/-!
# Monotone covariance transfer and conditional association of an avoiding cluster

Outline: `GUIDE.md` §4.2.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, and let `U`
and `B` be finite sets of vertices. On the event `U ≁ B`, the double exploration kernel
`G.avoidKernel p U B` explores the cluster `W = K_B(ω - S)` and then `K_U(ω - W)` in the same
configuration `ω`.

* `Network.rootedLaw_le_avoidKernel`: from every state `S`, the row `avoidKernel p U B S` dominates
  the unnormalized law `rootedLaw p U B` of `C_U` on `{U ≁ B}`, because when `U ≁ B` in `ω` the
  double exploration returns `C_U(ω)` regardless of `S`.
* `Network.exists_potential`: when `P(U ≁ B) > 0` and `f` is monotone, the Neumann potential `h` of
  `avoidKernel p U B` is monotone and rewrites the conditional covariance of `f(C_U)` and any
  `J(C_U)` given `U ≁ B` as `E[(h(C_U) - response p U h (C_B)) * J(C_U); U ≁ B]`.
* `Network.exists_transfer`: shifting `h` by `h ∅` yields a nonnegative monotone `h` such that the
  conditional covariance is the expectation on `{U ≁ B}` of the unconditional covariance of `h` and
  `J` in the fresh exterior `ω' - C_B(ω)`.
* `Network.exists_avoidCov_eq_avoidCondCov`: the same in conditional form (the headline
  `CovarianceTransfer`): `Cov_ν(f(C_U), J(C_U)) = E_ν[Cov_ν(h(C_U), J(C_U) | C_B)]` under the law
  `ν` conditioned on `U ≁ B`, because given `C_B = W` the cluster of `U` is that of the fresh
  exterior `ω - W` (`Network.clusterWeight_eq_mul_response`, `Network.avoidCondCov_eq_bernExp`).
* `Network.rootedWeight_mul_le`: applying unconditional Harris (`bernCov_nonneg`) in each fresh
  exterior proves conditional positive association (`BHK06` Theorem 1.3) of `C_U` given `U ≁ B`,
  stated without division for all `IsBias p`.
-/

@[expose] public section

open BernoulliCube Finset Matrix Percolation.Markov

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Two alternating explorations via `response` -/

/-- On `{A ≁ B}`, integrating `φ(C_B) * g(C_A)` replaces `g(C_A)` by `G.response p A g (C_B)`. -/
theorem bernExp_two_clusters_response (p : E → ℝ) (A B : Finset V) (φ g : Finset V → ℝ) :
    bernExp p (fun ω => if Disjoint A (G.cluster ω B) then
        φ (G.cluster ω B) * g (G.cluster ω A) else 0) =
      bernExp p (fun ω => if Disjoint A (G.cluster ω B) then
        φ (G.cluster ω B) * G.response p A g (G.cluster ω B) else 0) :=
  G.bernExp_two_clusters p A B φ g

/-- On `A ≁ B`, the mean of `F(C_A) * H(C_B)` is the mean of a function of `C_B` alone: given
`C_B = W`, the factor `F(C_A)` may be replaced by its mean `G.response p A F W`. -/
theorem bernExp_mul_eq_rootedWeight_response (p : E → ℝ) (A B : Finset V) (F H : Finset V → ℝ) :
    (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
        F (G.cluster ω A) * H (G.cluster ω B) else 0) =
      G.rootedWeight p B A fun S => G.response p A F S * H S := by
  simp only [rootedWeight_apply, G.disjoint_cluster_comm (U := B), mul_comm _ (H _)]
  exact G.bernExp_two_clusters_response p A B H F

/-- On `A ≁ B`, the function `F(C_A)` and its mean given `C_B` have the same mean. -/
theorem rootedWeight_response_swap (p : E → ℝ) (A B : Finset V) (H : Finset V → ℝ) :
    G.rootedWeight p B A (G.response p A H) = G.rootedWeight p A B H := by
  have h := G.bernExp_mul_eq_rootedWeight_response p A B H fun _ => 1
  simp only [mul_one] at h
  rw [← h, rootedWeight_apply]

/-- **The fresh exterior of a cluster that avoids a set.** On `U ≁ B`, a mean over a fresh
configuration off the cluster `C` of `U` may be replaced by the value at `ω - C` itself. -/
theorem rootedWeight_mul_fresh (p : E → ℝ) (U B : Finset V) (φ : Finset V → ℝ)
    (H : Finset V → (E → Bool) → ℝ) :
    G.rootedWeight p U B (fun C => φ C * bernExp p fun ω => H C (G.avoid C ω)) =
      bernExp p fun ω => if Disjoint U (G.cluster ω B) then
        φ (G.cluster ω U) * H (G.cluster ω U) (G.avoid (G.cluster ω U) ω) else 0 := by
  have h := G.bernExp_cluster_fresh p ∅ U (fun C => if Disjoint B C then φ C else 0) H
  simp only [avoid_empty, ite_mul, zero_mul] at h
  simpa only [rootedWeight_apply, G.disjoint_cluster_comm (U := U)] using h.symm

/-! ### Basic properties of `rootedLaw` and `avoidKernel` -/

/-- Integrating `g` against `G.rootedLaw p U B` gives `G.rootedWeight p U B g`. -/
theorem rootedLaw_dotProduct (p : E → ℝ) (U B : Finset V) (g : Finset V → ℝ) :
    G.rootedLaw p U B ⬝ᵥ g = G.rootedWeight p U B g :=
  (sum_bernExp_ite_mul p (fun ω => G.cluster ω U) _ g).trans
    (bernExp_congr p fun ω => by split_ifs <;> simp)

/-- The total mass of `G.rootedLaw p U B` is `G.avoidProb p U B`. -/
theorem sum_rootedLaw (p : E → ℝ) (U B : Finset V) :
    ∑ S, G.rootedLaw p U B S = G.avoidProb p U B :=
  (sum_congr rfl fun _ _ => (mul_one _).symm).trans (G.rootedLaw_dotProduct p U B fun _ => 1)

/-- The weights of `G.rootedLaw p U B` are nonnegative for `IsBias p`. -/
theorem rootedLaw_nonneg {p : E → ℝ} (hp : IsBias p) (U B S : Finset V) :
    0 ≤ G.rootedLaw p U B S :=
  bernExp_nonneg hp fun _ => by split_ifs <;> simp

/-- The mean of `g` after one step of `G.avoidKernel p U B`, written in a single configuration. -/
theorem avoidKernel_mulVec_apply (p : E → ℝ) (U B : Finset V) (g : Finset V → ℝ) (S : Finset V) :
    (G.avoidKernel p U B *ᵥ g) S =
      bernExp p fun ω => g (G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U) := by
  have h := sum_bernExp_ite_mul p
    (fun ω => G.cluster (G.avoid (G.cluster (G.avoid S ω) B) ω) U) (fun _ => 1) g
  simpa [mulVec, dotProduct, avoidKernel_apply] using h

/-- One step of `G.avoidKernel p U B` is the composition of two deletion responses. -/
theorem avoidKernel_mulVec (p : E → ℝ) (U B : Finset V) (g : Finset V → ℝ) :
    G.avoidKernel p U B *ᵥ g = G.response p B (G.response p U g) := by
  funext S
  rw [avoidKernel_mulVec_apply]
  simpa [response_apply] using
    G.bernExp_cluster_fresh p S B (fun _ => 1) (fun _ ω => g (G.cluster ω U))

/-- Every row of `G.avoidKernel p U B` sums to one. This needs no condition on `p`. -/
theorem avoidKernel_mulVec_one (p : E → ℝ) (U B : Finset V) : G.avoidKernel p U B *ᵥ 1 = 1 := by
  funext S
  simp [avoidKernel_mulVec_apply, bernExp_const]

/-- `G.avoidKernel p U B` is a stochastic matrix for `IsBias p`. -/
theorem avoidKernel_mem_rowStochastic {p : E → ℝ} (hp : IsBias p) (U B : Finset V) :
    G.avoidKernel p U B ∈ rowStochastic ℝ (Finset V) :=
  ⟨fun _ _ => bernExp_nonneg hp fun _ => by split_ifs <;> simp, G.avoidKernel_mulVec_one p U B⟩

/-- **Kernel regeneration.** Every row of `G.avoidKernel p U B` dominates `G.rootedLaw p U B`. -/
theorem rootedLaw_le_avoidKernel {p : E → ℝ} (hp : IsBias p) (U B S S' : Finset V) :
    G.rootedLaw p U B S' ≤ G.avoidKernel p U B S S' :=
  bernExp_mono hp fun ω => by
    by_cases hd : Disjoint U (G.cluster ω B)
    · rw [G.cluster_avoid_cluster_avoid S hd]
      simp [hd]
    · simp only [hd, ite_false, ite_self]
      split_ifs <;> simp

/-- `G.avoidKernel p U B` preserves monotone functions of vertex sets. -/
theorem monotone_avoidKernel_mulVec {p : E → ℝ} (hp : IsBias p) (U B : Finset V)
    ⦃g : Finset V → ℝ⦄ (hg : Monotone g) : Monotone (G.avoidKernel p U B *ᵥ g) := fun _ _ h => by
  rw [avoidKernel_mulVec]
  exact bernExp_mono hp fun ω => G.response_antitone hp U hg (G.cluster_avoid_anti h ω B)

/-- Pairing `φ(C_U)` with `(T g)(C_U)` on `{U ≁ B}` equals pairing `φ(C_U)` with
`response p U g (C_B)`. -/
theorem rootedWeight_mul_avoidKernel_mulVec (p : E → ℝ) (U B : Finset V) (φ g : Finset V → ℝ) :
    G.rootedWeight p U B (fun S => φ S * (G.avoidKernel p U B *ᵥ g) S) =
      bernExp p fun ω => if Disjoint U (G.cluster ω B) then
        φ (G.cluster ω U) * G.response p U g (G.cluster ω B) else 0 := by
  have h := G.bernExp_two_clusters_response p B U φ (G.response p U g)
  simp only [G.disjoint_cluster_comm (U := B)] at h
  simp only [rootedWeight_apply, avoidKernel_mulVec]
  exact h.symm

/-- `G.rootedLaw p U B` is invariant under `G.avoidKernel p U B`. -/
theorem rootedLaw_vecMul_avoidKernel (p : E → ℝ) (U B : Finset V) :
    G.rootedLaw p U B ᵥ* G.avoidKernel p U B = G.rootedLaw p U B :=
  dotProduct_eq _ _ fun g => by
    have h1 := G.rootedWeight_mul_avoidKernel_mulVec p U B (fun _ => 1) g
    have h2 := G.bernExp_two_clusters_response p U B (fun _ => 1) g
    simp only [one_mul] at h1 h2
    rw [← dotProduct_mulVec, rootedLaw_dotProduct, rootedLaw_dotProduct]
    exact h1.trans h2.symm

/-! ### Poisson potential, covariance transfer, and association -/

/-- **Potential representation of conditional covariance.** When `P(U ≁ B) > 0` and `f` is
monotone, there exists a monotone `h` such that the conditional covariance of `f(C_U)` and any
`J(C_U)` given `U ≁ B` equals `E[(h(C_U) - response p U h (C_B)) * J(C_U); U ≁ B]`. -/
theorem exists_potential {p : E → ℝ} (hp : IsBias p) {U B : Finset V}
    (hq : 0 < G.avoidProb p U B) {f : Finset V → ℝ} (hf : Monotone f) :
    ∃ h : Finset V → ℝ, Monotone h ∧ ∀ J : Finset V → ℝ,
      G.avoidProb p U B * G.rootedWeight p U B (fun S => f S * J S) -
          G.rootedWeight p U B f * G.rootedWeight p U B J =
        G.avoidProb p U B * bernExp p fun ω => if Disjoint U (G.cluster ω B) then
          (h (G.cluster ω U) - G.response p U h (G.cluster ω B)) * J (G.cluster ω U) else 0 := by
  set T := G.avoidKernel p U B
  set q := G.avoidProb p U B
  have hT : T ∈ rowStochastic ℝ (Finset V) := G.avoidKernel_mem_rowStochastic hp U B
  -- a state of positive mass is reached from every state
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, 0 < G.rootedLaw p U B S₀ := by
    by_contra! hcon
    exact hq.not_ge ((G.sum_rootedLaw p U B).symm.trans_le (sum_nonpos fun S _ => hcon S))
  have hz : ∀ S, G.rootedLaw p U B S₀ ≤ T S S₀ := fun S => G.rootedLaw_le_avoidKernel hp U B S S₀
  -- the conditional law of `C_U` is invariant, so the potential `h` solves the Poisson equation
  set h := neumannPotential T S₀ f
  have hpois : ∀ S, h S - (T *ᵥ h) S = f S - q⁻¹ * G.rootedWeight p U B f := fun S => by
    rw [← rootedLaw_dotProduct, ← smul_eq_mul, ← smul_dotProduct]
    refine neumannPotential_sub_mulVec hT hz hS₀ ?_ ?_ f S
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_rootedLaw]
      exact inv_mul_cancel₀ hq.ne'
    · rw [smul_vecMul, rootedLaw_vecMul_avoidKernel]
  refine ⟨h, neumannPotential_mono hT hz hS₀ (G.monotone_avoidKernel_mulVec hp U B) hf,
    fun J => ?_⟩
  have hfJ : (fun S => f S * J S) = fun S =>
      h S * J S - J S * (T *ᵥ h) S + q⁻¹ * G.rootedWeight p U B f * J S := funext fun S => by
    rw [eq_add_of_sub_eq (hpois S).symm]
    ring
  rw [hfJ, rootedWeight_add, rootedWeight_sub, rootedWeight_const_mul,
    rootedWeight_mul_avoidKernel_mulVec, rootedWeight_apply, ← bernExp_sub, mul_add, mul_assoc q⁻¹,
    mul_inv_cancel_left₀ hq.ne', add_sub_cancel_right]
  refine congrArg _ (bernExp_congr p fun _ => ?_)
  split_ifs <;> ring

/-- **Monotone covariance transfer.** When `P(U ≁ B) > 0` and `f` is monotone, there exists a
nonnegative monotone `h` transferring the conditional covariance of `f(C_U)` and any `J(C_U)` given
`U ≁ B` to the expectation of unconditional covariances in the fresh exterior `ω' - C_B(ω)`. -/
theorem exists_transfer {p : E → ℝ} (hp : IsBias p) {U B : Finset V}
    (hq : 0 < G.avoidProb p U B) {f : Finset V → ℝ} (hf : Monotone f) :
    ∃ h : Finset V → ℝ, Monotone h ∧ (∀ S, 0 ≤ h S) ∧ ∀ J : Finset V → ℝ,
      G.avoidProb p U B * G.rootedWeight p U B (fun S => f S * J S) -
          G.rootedWeight p U B f * G.rootedWeight p U B J =
        G.avoidProb p U B * bernExp p fun ω => if Disjoint U (G.cluster ω B) then
          bernCov p (fun ω' => h (G.cluster (G.avoid (G.cluster ω B) ω') U))
            (fun ω' => J (G.cluster (G.avoid (G.cluster ω B) ω') U)) else 0 := by
  obtain ⟨h, hh, hJ⟩ := G.exists_potential hp hq hf
  refine ⟨fun S => h S - h ∅, fun _ _ hS => sub_le_sub_right (hh hS) _,
    fun S => sub_nonneg.2 (hh (empty_subset S)), fun J => (hJ J).trans (congrArg _ ?_)⟩
  have h1 := G.bernExp_two_clusters_response p U B (fun _ => 1) fun S => h S * J S
  have h2 := G.bernExp_two_clusters_response p U B (fun W => G.response p U h W) J
  simp only [one_mul] at h1
  have key : ∀ W, bernCov p (fun ω' => h (G.cluster (G.avoid W ω') U) - h ∅)
      (fun ω' => J (G.cluster (G.avoid W ω') U)) =
      G.response p U (fun S => h S * J S) W - G.response p U h W * G.response p U J W := fun _ => by
    rw [bernCov_sub_left, bernCov_const_left, sub_zero]
    simp only [bernCov, response_apply]
  simp only [key]
  have h3 := congrArg₂ (· - ·) h1 h2
  simp only [← bernExp_sub] at h3
  refine Eq.trans (bernExp_congr p fun _ => ?_) (h3.trans (bernExp_congr p fun _ => ?_)) <;>
    split_ifs <;> ring

/-! ### The transfer in conditional form -/

/-- **Restoration of the fresh exterior**: given that the cluster of `B` is a set `W` with `U ≁ W`,
the mean of `g(C_U)` is the mean of `g` after the hyperedges at `W` have been deleted,
`E[g(C_U); C_B = W] = P(C_B = W) E[g(K_U(ω - W))]`. -/
theorem clusterWeight_eq_mul_response (p : E → ℝ) {U W : Finset V} (B : Finset V)
    (hUW : Disjoint U W) (g : Finset V → ℝ) :
    G.clusterWeight p U B W g = G.clusterWeight p U B W (fun _ => 1) * G.response p U g W := by
  calc G.clusterWeight p U B W g
      = bernExp p (fun ω => if Disjoint U (G.cluster ω B) then
          (if G.cluster ω B = W then 1 else 0) * g (G.cluster ω U) else 0) := by
        rw [clusterWeight_apply]
        refine bernExp_congr p fun ω => ?_
        by_cases hW : G.cluster ω B = W <;> simp [hW, hUW]
    _ = bernExp p (fun ω => if Disjoint U (G.cluster ω B) then
          (if G.cluster ω B = W then 1 else 0) * G.response p U g (G.cluster ω B) else 0) :=
        G.bernExp_two_clusters_response p U B (fun S => if S = W then 1 else 0) g
    _ = G.response p U g W * G.clusterWeight p U B W (fun _ => 1) := by
        rw [clusterWeight_apply, ← bernExp_const_mul]
        refine bernExp_congr p fun ω => ?_
        by_cases hW : G.cluster ω B = W <;> simp [hW, hUW]
    _ = _ := mul_comm _ _

/-- The mean of a function of the cluster of `B` is the sum, over its values `W`, of
`P(C_B = W)` times the value at `W`. -/
theorem bernExp_eq_sum_clusterWeight (p : E → ℝ) (U B : Finset V) (k : Finset V → ℝ) :
    (bernExp p fun ω => k (G.cluster ω B)) = ∑ W, G.clusterWeight p U B W (fun _ => 1) * k W := by
  have h : ∀ W, G.clusterWeight p U B W (fun _ => 1) * k W =
      bernExp p fun ω => if G.cluster ω B = W then k W else 0 := fun W => by
    rw [clusterWeight_apply, mul_comm, ← bernExp_const_mul]
    exact bernExp_congr p fun ω => by split_ifs <;> simp
  simp only [h, ← bernExp_finset_sum]
  exact bernExp_congr p fun ω => by simp

/-- **The mean conditional covariance in the fresh exterior**: under the law `ν` conditioned on
`U ≁ B`, the mean of the conditional covariance of `F(C_U)` and `H(C_U)` given `C_B` is the mean,
on `U ≁ B` and divided by `P(U ≁ B)`, of the covariance of `F` and `H` of the cluster of `U` in the
fresh exterior `ω' - C_B(ω)`. -/
theorem avoidCondCov_eq_bernExp (p : E → ℝ) (U B : Finset V) (F H : Finset V → ℝ) :
    G.avoidCondCov p U B F H = (bernExp p fun ω => if Disjoint U (G.cluster ω B) then
        bernCov p (fun ω' => F (G.cluster (G.avoid (G.cluster ω B) ω') U))
          (fun ω' => H (G.cluster (G.avoid (G.cluster ω B) ω') U)) else 0) /
      G.avoidProb p U B := by
  have hgroup := G.bernExp_eq_sum_clusterWeight p U B fun W => if Disjoint U W then
    bernCov p (fun ω' => F (G.cluster (G.avoid W ω') U))
      (fun ω' => H (G.cluster (G.avoid W ω') U)) else 0
  rw [hgroup, avoidCondCov_apply, sum_div]
  simp only [mul_ite, mul_zero, ite_div, zero_div]
  rw [← sum_filter]
  refine sum_congr rfl fun W hW => ?_
  have hUW : Disjoint U W := (mem_filter.1 hW).2
  rw [G.clusterWeight_eq_mul_response p B hUW (fun S => F S * H S),
    G.clusterWeight_eq_mul_response p B hUW F, G.clusterWeight_eq_mul_response p B hUW H]
  simp only [bernCov, response_apply]
  rcases eq_or_ne (G.clusterWeight p U B W fun _ => 1) 0 with hm | hm
  · simp [hm]
  · field_simp

/-- **Monotone covariance transfer, conditional form**: let `ν` be the law conditioned on `U ≁ B`,
with `P(U ≁ B) > 0`, and let `f` be monotone. There is a nonnegative monotone `h` such that
`Cov_ν(f(C_U), J(C_U)) = E_ν[Cov_ν(h(C_U), J(C_U) | C_B)]` for every real function `J` of the
cluster. It is `exists_transfer` with the fresh-exterior covariance identified with the conditional
covariance given `C_B` (`avoidCondCov_eq_bernExp`). -/
theorem exists_avoidCov_eq_avoidCondCov {p : E → ℝ} (hp : IsBias p) {U B : Finset V}
    (hq : 0 < G.avoidProb p U B) {f : Finset V → ℝ} (hf : Monotone f) :
    ∃ h : Finset V → ℝ, Monotone h ∧ (∀ S, 0 ≤ h S) ∧ ∀ J : Finset V → ℝ,
      G.avoidCov p U B f J = G.avoidCondCov p U B h J := by
  obtain ⟨h, hh, hh0, hJ⟩ := G.exists_transfer hp hq hf
  have key : ∀ {q a b c X : ℝ}, q ≠ 0 → q * a - b * c = q * X → a / q - b / q * (c / q) = X / q :=
    fun {q a b c X} hq hX => by
      rw [div_mul_div_comm, div_sub_div _ _ hq (mul_ne_zero hq hq), div_eq_div_iff
        (mul_ne_zero hq (mul_ne_zero hq hq)) hq]
      linear_combination q ^ 2 * hX
  exact ⟨h, hh, hh0, fun J => by
    rw [avoidCondCov_eq_bernExp, avoidCov_apply]
    exact key hq.ne' (hJ J)⟩

/-- **Conditional positive association of an avoiding cluster** (`BHK06` Theorem 1.3), stated
without division for all `IsBias p` and signed monotone `f, g`: `Cov_ν(f(C_U), g(C_U)) ≥ 0` under
the law `ν` conditioned on `U ≁ B`. For nonnegative `f, g` it is the case `X = Y = B` of `BHK06`
Theorem 1.1 (the headline `BHKTwoSet`, applied to `f` and `g` of the vertex set of the open
cluster), and a shift by constants gives signed `f, g`; so it is not a separate headline. -/
theorem rootedWeight_mul_le {p : E → ℝ} (hp : IsBias p) (U B : Finset V) {f g : Finset V → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    G.rootedWeight p U B f * G.rootedWeight p U B g ≤
      G.avoidProb p U B * G.rootedWeight p U B fun S => f S * g S := by
  rcases (G.avoidProb_nonneg hp U B).eq_or_lt with hq | hq
  · simp [G.rootedWeight_eq_zero hp hq.symm, ← hq]
  · obtain ⟨h, hh, -, hJ⟩ := G.exists_transfer hp hq hf
    rw [← sub_nonneg, hJ g]
    refine mul_nonneg hq.le (bernExp_nonneg hp fun ω => ?_)
    split_ifs
    · exact bernCov_nonneg hp
        (fun _ _ h' => hh (G.cluster_mono (G.avoid_mono _ h') U))
        (fun _ _ h' => hg (G.cluster_mono (G.avoid_mono _ h') U))
    · exact le_rfl

/-- Cauchy–Schwarz bound for `rootedWeight`: the unnormalized conditional variance is
nonnegative. -/
theorem sq_rootedWeight_le {p : E → ℝ} (hp : IsBias p) (U B : Finset V) (F : Finset V → ℝ) :
    G.rootedWeight p U B F ^ 2 ≤ G.avoidProb p U B * G.rootedWeight p U B fun S => F S ^ 2 := by
  simp only [rootedWeight_apply, avoidProb_apply]
  have h := bernExp_mul_sq_le hp (fun ω => if Disjoint U (G.cluster ω B) then 1 else 0)
    (fun ω => if Disjoint U (G.cluster ω B) then F (G.cluster ω U) else 0)
  refine le_of_eq_of_le (congrArg (· ^ 2) (bernExp_congr p fun _ => ?_))
    (h.trans_eq (congrArg₂ (· * ·) (bernExp_congr p fun _ => ?_) (bernExp_congr p fun _ => ?_))) <;>
    split_ifs <;> simp

end Network

end Percolation
