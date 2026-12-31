/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import BernoulliCube.Product
public import Percolation.Elimination.Transfer
public import Percolation.Network.Executable
public import Percolation.Tools.Markov.L2Contraction

/-!
# Regeneration contraction for two separated clusters

Outline: `GUIDE.md` §5.4.

Let the hyperedges of a finite network `G` be open independently with probabilities `p`, let `A` and
`B` be root sets, and write `q = P(A ≁ B)`. On the event `A ≁ B` the clusters `C_A` and `C_B` are
separated. The results of this file bound the dependence of the two clusters given this event, for
arbitrary real functions `F` of `C_A` and `H` of `C_B`. No function is assumed to be monotone. All
statements are multiplied by a power of `q`, so that no conditional mean appears and `q = 0` is
allowed.

* `Network.regeneration_variance`: the conditional variance of `E[F(C_A) | C_B]` is at most `1 - q`
  times the conditional variance of `F(C_A)`. Exploring `C_B` and then `C_A` again is one step of
  the kernel `G.avoidKernel p A B`. Its rows dominate `q` times its invariant law
  (`Network.rootedLaw_le_avoidKernel`), so it contracts centred functions by the factor `1 - q`
  (`Markov.sum_mul_mul_mulVec_le`).
* `Network.regeneration_sq_le`: the squared conditional covariance of `F(C_A)` and `H(C_B)` is at
  most `1 - q` times the product of the two conditional variances.
* `exists_regeneration_sq_eq`: the constant `1 - q` is sharp for every `q ∈ (0, 1)`, with equality
  at the two ends of the path `0 — 1 — 2` (`regeneration_sq_eq_pathThree`).
* `Network.regeneration_quadForm_nonneg`: the same bound as a nonnegative quadratic form in the pair
  `(F, H)`, in which the variance of `F(C_A)` has the coefficient `1 - q`.
-/

@[expose] public section

open BernoulliCube Finset Matrix Percolation.Markov

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### Second moments and the Cauchy–Schwarz inequality -/

/-- The second moment about a constant `M`, expanded. -/
theorem rootedWeight_sub_const_sq (p : E → ℝ) (U W : Finset V) (H : Finset V → ℝ) (M : ℝ) :
    G.rootedWeight p U W (fun S => (H S - M) ^ 2) =
      G.rootedWeight p U W (fun S => H S ^ 2) - 2 * M * G.rootedWeight p U W H +
        M ^ 2 * G.avoidProb p U W := by
  have hfun : (fun S => (H S - M) ^ 2) = fun S => (H S ^ 2 - 2 * M * H S) + M ^ 2 :=
    funext fun S => by ring
  rw [hfun, rootedWeight_add, rootedWeight_sub, rootedWeight_const_mul, rootedWeight_const]

/-- **Cauchy–Schwarz inequality** for the conditional covariance of two functions of one cluster,
stated without division. -/
theorem sq_rootedWeight_mul_sub_le {p : E → ℝ} (hp : IsBias p) (U B : Finset V)
    (F H : Finset V → ℝ) :
    (G.avoidProb p U B * G.rootedWeight p U B (fun S => F S * H S) -
        G.rootedWeight p U B F * G.rootedWeight p U B H) ^ 2 ≤
      (G.avoidProb p U B * G.rootedWeight p U B (fun S => F S ^ 2) - G.rootedWeight p U B F ^ 2) *
        (G.avoidProb p U B * G.rootedWeight p U B (fun S => H S ^ 2) -
          G.rootedWeight p U B H ^ 2) := by
  -- the variance of `F + t * H` is a nonnegative quadratic polynomial in `t`
  have h := discrim_le_zero fun t : ℝ => (sub_nonneg.2 (G.sq_rootedWeight_le hp U B fun S =>
    F S + t * H S)).trans_eq (show _ =
      (G.avoidProb p U B * G.rootedWeight p U B (fun S => H S ^ 2) -
          G.rootedWeight p U B H ^ 2) * (t * t) +
        2 * (G.avoidProb p U B * G.rootedWeight p U B (fun S => F S * H S) -
          G.rootedWeight p U B F * G.rootedWeight p U B H) * t +
        (G.avoidProb p U B * G.rootedWeight p U B (fun S => F S ^ 2) -
          G.rootedWeight p U B F ^ 2) by
    have hsq : ∀ S, (F S + t * H S) ^ 2 = F S ^ 2 + (2 * t * (F S * H S) + t ^ 2 * H S ^ 2) :=
      fun S => by ring
    simp only [hsq, rootedWeight_add, rootedWeight_const_mul]
    ring)
  rw [discrim, mul_pow, sub_nonpos, mul_assoc] at h
  exact (le_of_mul_le_mul_left (h.trans_eq (by ring)) (by norm_num : (0 : ℝ) < 2 ^ 2))

/-! ### Regeneration -/

/-- **Regeneration contraction, variance form.** Given `A ≁ B`, the variance of the conditional mean
of `F(C_A)` given `C_B` is at most `P(A ∼ B)` times the variance of `F(C_A)`, for every real
function `F`. -/
theorem regeneration_variance {p : E → ℝ} (hp : IsBias p) (A B : Finset V) (F : Finset V → ℝ) :
    G.avoidProb p A B * G.rootedWeight p B A (fun S => G.response p A F S ^ 2) -
        G.rootedWeight p A B F ^ 2 ≤
      (1 - G.avoidProb p A B) *
        (G.avoidProb p A B * G.rootedWeight p A B (fun S => F S ^ 2) -
          G.rootedWeight p A B F ^ 2) := by
  rcases (G.avoidProb_nonneg hp A B).eq_or_lt with hq | hq
  · simp [G.rootedWeight_eq_zero hp hq.symm, ← hq]
  have hcomm := G.avoidProb_comm p B A
  set q := G.avoidProb p A B with hqdef
  have hq0 : q ≠ 0 := hq.ne'
  -- the conditional mean `M` of `F(C_A)`
  obtain ⟨M, hM⟩ : ∃ M, G.rootedWeight p A B F = M * q := ⟨_, (div_mul_cancel₀ _ hq0).symm⟩
  -- the conditional law of `C_A`
  have hlaw : ∀ g : Finset V → ℝ,
      (q⁻¹ • G.rootedLaw p A B) ⬝ᵥ g = q⁻¹ * G.rootedWeight p A B g := fun g => by
    rw [smul_dotProduct, rootedLaw_dotProduct, smul_eq_mul]
  have hcontr : q⁻¹ * G.rootedWeight p A B (fun S =>
      (F S - M) * (G.avoidKernel p A B *ᵥ fun S => F S - M) S) ≤
        (1 - q) * (q⁻¹ * G.rootedWeight p A B fun S => (F S - M) ^ 2) := by
    rw [← hlaw, ← hlaw]
    refine sum_mul_mul_mulVec_le (π := q⁻¹ • G.rootedLaw p A B)
      (fun S => mul_nonneg (inv_nonneg.2 hq.le) (G.rootedLaw_nonneg hp A B S)) ?_
      (G.avoidKernel_mulVec_one p A B) ?_ (fun S S' => ?_) ?_
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_rootedLaw]
      exact inv_mul_cancel₀ hq0
    · rw [smul_vecMul, rootedLaw_vecMul_avoidKernel]
    · rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq0]
      exact G.rootedLaw_le_avoidKernel hp A B S S'
    · rw [hlaw, rootedWeight_sub, rootedWeight_const, hM, sub_self, mul_zero]
  -- one step of the kernel is the response to `C_B`
  have hresp : G.response p A (fun S => F S - M) = fun S => G.response p A F S - M := by
    funext S
    rw [response_apply, bernExp_sub, bernExp_const, response_apply]
  have hstep : G.rootedWeight p A B (fun S =>
      (F S - M) * (G.avoidKernel p A B *ᵥ fun S => F S - M) S) =
        G.rootedWeight p B A fun S => (G.response p A F S - M) ^ 2 := by
    rw [G.rootedWeight_mul_avoidKernel_mulVec, G.bernExp_mul_eq_rootedWeight_response p A B
      (fun S => F S - M), hresp]
    simp only [sq]
  rw [mul_left_comm, mul_le_mul_iff_right₀ (inv_pos.2 hq), hstep,
    rootedWeight_sub_const_sq, rootedWeight_sub_const_sq, rootedWeight_response_swap, hcomm,
    ← hqdef, hM] at hcontr
  rw [hM]
  calc q * G.rootedWeight p B A (fun S => G.response p A F S ^ 2) - (M * q) ^ 2
      = q * (G.rootedWeight p B A (fun S => G.response p A F S ^ 2) - 2 * M * (M * q) +
          M ^ 2 * q) := by ring
    _ ≤ q * ((1 - q) * (G.rootedWeight p A B (fun S => F S ^ 2) - 2 * M * (M * q) +
          M ^ 2 * q)) := mul_le_mul_of_nonneg_left hcontr hq.le
    _ = (1 - q) * (q * G.rootedWeight p A B (fun S => F S ^ 2) - (M * q) ^ 2) := by ring

/-- **Regeneration contraction, covariance form.** Given `A ≁ B`, the squared covariance of `F(C_A)`
and `H(C_B)` is at most `P(A ∼ B)` times the product of the two variances, for all real functions
`F` and `H`. -/
theorem regeneration_sq_le {p : E → ℝ} (hp : IsBias p) (A B : Finset V) (F H : Finset V → ℝ) :
    (G.avoidProb p A B * (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
        F (G.cluster ω A) * H (G.cluster ω B) else 0) -
          G.rootedWeight p A B F * G.rootedWeight p B A H) ^ 2 ≤
      (1 - G.avoidProb p A B) *
        (G.avoidProb p A B * G.rootedWeight p A B (fun S => F S ^ 2) - G.rootedWeight p A B F ^ 2) *
          (G.avoidProb p A B * G.rootedWeight p B A (fun S => H S ^ 2) -
            G.rootedWeight p B A H ^ 2) := by
  have hCS := G.sq_rootedWeight_mul_sub_le hp B A (G.response p A F) H
  have hvar := sub_nonneg.2 (G.sq_rootedWeight_le hp B A H)
  rw [G.avoidProb_comm p B A] at hCS hvar
  rw [rootedWeight_response_swap, ← G.bernExp_mul_eq_rootedWeight_response] at hCS
  exact hCS.trans (mul_le_mul_of_nonneg_right (G.regeneration_variance hp A B F) hvar)

/-- **Regeneration as a nonnegative quadratic form** in the pair `(F, H)`: given `A ≁ B`, the
variance of `F(C_A)` with the coefficient `P(A ∼ B)`, twice the covariance of `F(C_A)` and `H(C_B)`,
and the variance of `H(C_B)` have a nonnegative sum. -/
theorem regeneration_quadForm_nonneg {p : E → ℝ} (hp : IsBias p) (A B : Finset V)
    (F H : Finset V → ℝ) :
    0 ≤ (1 - G.avoidProb p A B) *
        (G.avoidProb p A B * G.rootedWeight p A B (fun S => F S ^ 2) -
          G.rootedWeight p A B F ^ 2) +
      2 * (G.avoidProb p A B * (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
          F (G.cluster ω A) * H (G.cluster ω B) else 0) -
        G.rootedWeight p A B F * G.rootedWeight p B A H) +
      (G.avoidProb p A B * G.rootedWeight p B A (fun S => H S ^ 2) -
        G.rootedWeight p B A H ^ 2) := by
  have hF := mul_nonneg (sub_nonneg.2 (G.avoidProb_le_one hp A B))
    (sub_nonneg.2 (G.sq_rootedWeight_le hp A B F))
  have hH := sub_nonneg.2 (G.sq_rootedWeight_le hp B A H)
  rw [G.avoidProb_comm p B A] at hH
  linarith [two_mul_le_add_of_sq_le_mul hF hH
    ((neg_sq _).trans_le (G.regeneration_sq_le hp A B F H))]

end Network

/-! ### The constant is sharp: the two ends of a path with three vertices -/

/-- The path `0 — 1 — 2`: the edge `0` joins `0` and `1`, the edge `1` joins `1` and `2`. -/
def pathThree : Network (Fin 3) (Fin 2) :=
  ⟨![{0, 1}, {1, 2}]⟩

/-- In the path `0 — 1 — 2` the end `0` is not joined to the end `2` exactly when one of the two
edges is closed. -/
theorem disjoint_zero_cluster_two_pathThree (ω : Fin 2 → Bool) :
    Disjoint {0} (pathThree.cluster ω {2}) ↔ ¬(ω 0 = true ∧ ω 1 = true) := by
  rw [Finset.disjoint_singleton_left, Network.mem_cluster]
  revert ω
  decide

/-- In the path `0 — 1 — 2` the end `2` is not joined to the end `0` exactly when one of the two
edges is closed. -/
theorem disjoint_two_cluster_zero_pathThree (ω : Fin 2 → Bool) :
    Disjoint {2} (pathThree.cluster ω {0}) ↔ ¬(ω 0 = true ∧ ω 1 = true) := by
  rw [Finset.disjoint_singleton_left, Network.mem_cluster]
  revert ω
  decide

/-- The middle vertex of the path lies in the cluster of the end `0` exactly when the edge `0` is
open. -/
theorem one_mem_cluster_zero_pathThree (ω : Fin 2 → Bool) :
    1 ∈ pathThree.cluster ω {0} ↔ ω 0 = true := by
  rw [Network.mem_cluster]
  revert ω
  decide

/-- The middle vertex of the path lies in the cluster of the end `2` exactly when the edge `1` is
open. -/
theorem one_mem_cluster_two_pathThree (ω : Fin 2 → Bool) :
    1 ∈ pathThree.cluster ω {2} ↔ ω 1 = true := by
  rw [Network.mem_cluster]
  revert ω
  decide

/-- The indicator that the middle vertex `1` of the path `0 — 1 — 2` lies in a set of vertices. -/
noncomputable def middleIndicator (S : Finset (Fin 3)) : ℝ :=
  if 1 ∈ S then 1 else 0

/-- The mean of a product of functions of the two edges of the path. -/
private theorem bernExp_mul_fin_two (p : Fin 2 → ℝ) (g₀ g₁ : Bool → ℝ) :
    (bernExp p fun ω => g₀ (ω 0) * g₁ (ω 1)) =
      (p 0 * g₀ true + (1 - p 0) * g₀ false) * (p 1 * g₁ true + (1 - p 1) * g₁ false) := by
  have h := bernExp_prod_apply p ![g₀, g₁]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- **The regeneration contraction is an equality on the path `0 — 1 — 2`.** Let the edges be
open with probabilities `p 0`, `p 1`, let `A = {0}` and `B = {2}` be the two ends, and let
`F = H = 1[1 ∈ ·]` (`middleIndicator`) record whether the middle vertex is in the cluster. Then
`P(A ≁ B) = 1 - p 0 p 1` and the inequality `regeneration_sq_le` holds with equality. -/
theorem regeneration_sq_eq_pathThree (p : Fin 2 → ℝ) :
    let F := middleIndicator
    pathThree.avoidProb p {0} {2} = 1 - p 0 * p 1 ∧
      pathThree.avoidProb p {0} {2} * pathThree.rootedWeight p {0} {2} (fun S => F S ^ 2) -
          pathThree.rootedWeight p {0} {2} F ^ 2 = p 0 * (1 - p 1) * (1 - p 0) ∧
      pathThree.avoidProb p {0} {2} * pathThree.rootedWeight p {2} {0} (fun S => F S ^ 2) -
          pathThree.rootedWeight p {2} {0} F ^ 2 = p 1 * (1 - p 0) * (1 - p 1) ∧
      (pathThree.avoidProb p {0} {2} * (bernExp p fun ω =>
          if Disjoint {0} (pathThree.cluster ω {2}) then
            F (pathThree.cluster ω {0}) * F (pathThree.cluster ω {2}) else 0) -
          pathThree.rootedWeight p {0} {2} F * pathThree.rootedWeight p {2} {0} F) ^ 2 =
        (1 - pathThree.avoidProb p {0} {2}) *
          (pathThree.avoidProb p {0} {2} * pathThree.rootedWeight p {0} {2} (fun S => F S ^ 2) -
            pathThree.rootedWeight p {0} {2} F ^ 2) *
          (pathThree.avoidProb p {0} {2} * pathThree.rootedWeight p {2} {0} (fun S => F S ^ 2) -
            pathThree.rootedWeight p {2} {0} F ^ 2) := by
  intro F
  have hq : pathThree.avoidProb p {0} {2} = 1 - p 0 * p 1 := by
    have h := bernExp_mul_fin_two p (fun b => if b then 1 else 0) (fun b => if b then 1 else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero] at h
    calc pathThree.avoidProb p {0} {2}
        = bernExp p (fun ω => 1 - (if ω 0 = true then 1 else 0) *
            (if ω 1 = true then 1 else 0)) := by
          rw [Network.avoidProb_apply]
          refine bernExp_congr p fun ω => ?_
          simp only [disjoint_zero_cluster_two_pathThree]
          cases ω 0 <;> cases ω 1 <;> simp
      _ = 1 - p 0 * p 1 := by simp only [bernExp_sub, bernExp_const, h]
  have hA : ∀ k : ℕ, k ≠ 0 → pathThree.rootedWeight p {0} {2} (fun S => F S ^ k) =
      p 0 * (1 - p 1) := fun k hk => by
    have h := bernExp_mul_fin_two p (fun b => if b then 1 else 0) (fun b => if b then 0 else 1)
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
    rw [Network.rootedWeight_apply, ← h]
    refine bernExp_congr p fun ω => ?_
    simp only [F, middleIndicator, disjoint_zero_cluster_two_pathThree,
      one_mem_cluster_zero_pathThree]
    cases ω 0 <;> cases ω 1 <;> simp [hk]
  have hB : ∀ k : ℕ, k ≠ 0 → pathThree.rootedWeight p {2} {0} (fun S => F S ^ k) =
      (1 - p 0) * p 1 := fun k hk => by
    have h := bernExp_mul_fin_two p (fun b => if b then 0 else 1) (fun b => if b then 1 else 0)
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
    rw [Network.rootedWeight_apply, ← h]
    refine bernExp_congr p fun ω => ?_
    simp only [F, middleIndicator, disjoint_two_cluster_zero_pathThree,
      one_mem_cluster_two_pathThree]
    cases ω 0 <;> cases ω 1 <;> simp [hk]
  have hAB : (bernExp p fun ω => if Disjoint {0} (pathThree.cluster ω {2}) then
      F (pathThree.cluster ω {0}) * F (pathThree.cluster ω {2}) else 0) = 0 := by
    refine (bernExp_congr p fun ω => ?_).trans (bernExp_const p 0)
    simp only [F, middleIndicator, disjoint_zero_cluster_two_pathThree,
      one_mem_cluster_zero_pathThree, one_mem_cluster_two_pathThree]
    cases ω 0 <;> cases ω 1 <;> simp
  have hA1 := hA 1 one_ne_zero
  have hB1 := hB 1 one_ne_zero
  simp only [pow_one] at hA1 hB1
  rw [hq, hA 2 two_ne_zero, hB 2 two_ne_zero, hA1, hB1, hAB]
  exact ⟨rfl, by ring, by ring, by ring⟩

/-- **The constant `1 - q` of the regeneration contraction is sharp**: for every `q ∈ (0, 1)` the
two ends of the path `0 — 1 — 2`, with both edges open with probability `√(1 - q)`, have
`P(A ≁ B) = q`, and the functions `F = H = 1[1 ∈ ·]` (`middleIndicator`) have positive
conditional variances and attain equality in `regeneration_sq_le`. -/
theorem exists_regeneration_sq_eq {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    ∃ (G : Network (Fin 3) (Fin 2)) (p : Fin 2 → ℝ) (A B : Finset (Fin 3))
      (F H : Finset (Fin 3) → ℝ), IsBias p ∧ G.avoidProb p A B = q ∧
      0 < G.avoidProb p A B * G.rootedWeight p A B (fun S => F S ^ 2) -
        G.rootedWeight p A B F ^ 2 ∧
      0 < G.avoidProb p A B * G.rootedWeight p B A (fun S => H S ^ 2) -
        G.rootedWeight p B A H ^ 2 ∧
      (G.avoidProb p A B * (bernExp p fun ω => if Disjoint A (G.cluster ω B) then
          F (G.cluster ω A) * H (G.cluster ω B) else 0) -
          G.rootedWeight p A B F * G.rootedWeight p B A H) ^ 2 =
        (1 - G.avoidProb p A B) *
          (G.avoidProb p A B * G.rootedWeight p A B (fun S => F S ^ 2) -
            G.rootedWeight p A B F ^ 2) *
          (G.avoidProb p A B * G.rootedWeight p B A (fun S => H S ^ 2) -
            G.rootedWeight p B A H ^ 2) := by
  set s := √(1 - q)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith [hq.2])
  have hss : s * s = 1 - q := Real.mul_self_sqrt (by linarith [hq.2])
  have hs1 : s < 1 := by nlinarith [hq.1]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := regeneration_sq_eq_pathThree fun _ => s
  refine ⟨pathThree, fun _ => s, {0}, {2}, middleIndicator, middleIndicator,
    fun _ => ⟨hs0.le, hs1.le⟩, ?_, ?_, ?_, h₄⟩
  · rw [h₁, hss]
    ring
  · rw [h₂]
    exact mul_pos (mul_pos hs0 (by linarith)) (by linarith)
  · rw [h₃]
    exact mul_pos (mul_pos hs0 (by linarith)) (by linarith)

end Percolation
