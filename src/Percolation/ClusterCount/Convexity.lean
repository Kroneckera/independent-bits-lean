/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Deriv
public import Percolation.ClusterCount.Basic
public import BernoulliCube.Rates

/-!
# The mean number of open clusters is convex in the rates

Outline: `GUIDE.md` §12.7.

Open the bond `e` of a finite network with probability `1 - exp (-r e)`, independently of the other
bonds, and let `F r` be the mean number of open clusters (`Network.meanClusters` at the biases
`rateBias r`).

* `Network.IsBond.hasDerivAt_meanClusters_update`: the derivative of `F` in the rate of `e` is
  `P(the ends of e are joined) - 1`; `Network.IsBond.hasDerivAt_meanClusters` is the form for a
  differentiable path of rates.
* `Network.IsBond.hasDerivAt_bernProb_linked`: the second partial derivative in the rates of `e` and
  `f` is the probability that `e` and `f` join the same two different clusters.
* `Network.IsBond.hasDerivAt_sum_mul_linked`: the second derivative of `F` in the direction `a` is
  the mean of `Network.pairForm`, the sum over the pairs of different clusters of `(∑ a e)²`, where
  `e` runs over the bonds between them.
* `Network.IsBond.convexOn_meanClusters`: `F` is convex on the nonnegative rates. This fails for
  hyperedges with three members (`Network.exists_not_convexOn_meanClusters` in
  `ClusterCount/HyperedgeExample`).
* `Network.sum_sq_mul_exp_le_pairForm`: the second derivative is at least
  `∑ e, (a e)² exp (r e - R_u - R_v)`, where `u` and `v` are the ends of `e` and `R_v` is the sum of
  the rates at `v` (`Network.vertexRate`). Parallel bonds are allowed when `a` does not have
  opposite signs on them.
* `Network.IsBond.sum_mul_linked_add_le_meanClusters_sub`: the resulting strong convexity in the
  form of a first-order inequality between two vectors of rates.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} (G : Network V E)

section Definitions

variable [Fintype E] [DecidableEq E]

/-- The mean number of open clusters when the hyperedge `e` is open with probability `p e`. -/
noncomputable def meanClusters (p : E → ℝ) : ℝ :=
  bernExp p fun ω => (G.numClusters ω : ℝ)

/-- Unfolding of `Network.meanClusters`. -/
theorem meanClusters_def (p : E → ℝ) :
    G.meanClusters p = bernExp p fun ω => (G.numClusters ω : ℝ) :=
  rfl

end Definitions

section VertexRate

variable [Fintype E] [DecidableEq V]

/-- The sum of the rates of the hyperedges at the vertex `v`. -/
noncomputable def vertexRate (r : E → ℝ) (v : V) : ℝ :=
  ∑ e with v ∈ G.members e, r e

/-- Unfolding of `Network.vertexRate`. -/
theorem vertexRate_def (r : E → ℝ) (v : V) :
    G.vertexRate r v = ∑ e with v ∈ G.members e, r e :=
  rfl

/-- The sum of the rates at a vertex is linear in the rates. -/
theorem vertexRate_add_smul (r a : E → ℝ) (t : ℝ) (v : V) :
    G.vertexRate (r + t • a) v = G.vertexRate r v + t * G.vertexRate a v := by
  simp only [vertexRate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, mul_sum]

/-- Let `e` have two members. The sum of the rates of the hyperedges that meet `e`, with `r e`
counted twice, is at most the sum of the rates at the two members of `e`. -/
theorem sum_not_disjoint_add_le_sum_vertexRate {r : E → ℝ} (hr : 0 ≤ r) {e : E}
    (he : #(G.members e) = 2) :
    ∑ f with ¬Disjoint (G.members f) (G.members e), r f + r e ≤
      ∑ v ∈ G.members e, G.vertexRate r v := by
  classical
  have h1 : ∑ v ∈ G.members e, G.vertexRate r v = ∑ f, r f * #(G.members f ∩ G.members e) := by
    simp only [vertexRate, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, inter_comm]
  have h2 : ∑ f with ¬Disjoint (G.members f) (G.members e), r f + r e =
      ∑ f, r f * ((if ¬Disjoint (G.members f) (G.members e) then 1 else 0) +
        if f = e then 1 else 0) := by
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_filter, sum_ite_eq',
      mem_univ, ite_true]
  rw [h1, h2]
  refine sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (hr f)
  by_cases hfe : f = e
  · subst hfe
    have hne : ¬Disjoint (G.members f) (G.members f) := fun h => by
      rw [disjoint_self_iff_empty] at h
      simp [h] at he
    rw [inter_self, he, ite_eq_left hne, ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hfe, add_zero]
    split_ifs with h
    · exact Nat.cast_nonneg _
    · exact_mod_cast card_pos.2 (not_disjoint_iff_nonempty_inter.1 h)

end VertexRate

variable [Fintype E] [DecidableEq E]

/-! ### Derivatives in the rates -/

section Derivatives

variable {G}

open Classical in
/-- **The first derivative**: along a differentiable path of rates, the derivative of the mean
number of clusters is `∑ e, r' e * (P(e is linked) - 1)`. -/
theorem IsBond.hasDerivAt_meanClusters [Finite V] (hG : G.IsBond) {r : ℝ → E → ℝ} {r' : E → ℝ}
    {t : ℝ} (hr : ∀ e, HasDerivAt (fun s => r s e) (r' e) t) :
    HasDerivAt (fun s => G.meanClusters (rateBias (r s)))
      (∑ e, r' e * (bernProb (rateBias (r t)) {ω | G.Linked ω e} - 1)) t := by
  refine (hasDerivAt_bernExp_rateBias hr _).congr_deriv ?_
  simp only [hG.numClusters_update_true_sub]
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [bernExp_const_mul, bernExp_sub, bernExp_const, bernExp_ite_one]

/-- **The first partial derivatives**: the derivative of the mean number of clusters in the rate of
the bond `e` is the probability that the ends of `e` are joined, minus one. -/
theorem IsBond.hasDerivAt_meanClusters_update [Finite V] (hG : G.IsBond) (r : E → ℝ) (e : E) :
    HasDerivAt (fun s => G.meanClusters (rateBias (Function.update r e s)))
      (bernProb (rateBias r) {ω | G.Linked ω e} - 1) (r e) := by
  refine (hG.hasDerivAt_meanClusters fun i =>
    hasDerivAt_pi.1 (hasDerivAt_update r e (r e)) i).congr_deriv ?_
  rw [sum_eq_single_of_mem e (mem_univ e) fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul],
    Pi.single_eq_same, one_mul, Function.update_eq_self]

/-- **The second partial derivatives**: the derivative of `P(e is linked)` in the rate of `f` is the
probability that `e` and `f` join the same two different clusters. -/
theorem IsBond.hasDerivAt_bernProb_linked (hG : G.IsBond) (r : E → ℝ) (e f : E) :
    HasDerivAt (fun s => bernProb (rateBias (Function.update r f s)) {ω | G.Linked ω e})
      (bernProb (rateBias r)
        {ω | #(G.metClusters ω e) = 2 ∧ G.metClusters ω f = G.metClusters ω e}) (r f) := by
  classical
  have h := hasDerivAt_bernExp_rateBias (r := fun s => Function.update r f s)
    (r' := Pi.single f 1) (t := r f) (fun i => hasDerivAt_pi.1 (hasDerivAt_update r f (r f)) i)
    fun ω => if G.Linked ω e then 1 else 0
  simp only [bernExp_ite_one] at h
  refine h.congr_deriv ?_
  rw [Function.update_eq_self, ← bernExp_ite_one]
  refine bernExp_congr _ fun ω => ?_
  rw [sum_eq_single_of_mem f (mem_univ f) fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul],
    Pi.single_eq_same, one_mul, ← if_congr hG.not_linked_and_linked_update_true_iff rfl rfl]
  by_cases h : G.Linked ω e
  · simp [h, h.mono (le_update_iff.2 ⟨Bool.le_true _, fun _ _ => le_rfl⟩ :
      ω ≤ Function.update ω f true)]
  · simp [h]

variable [Fintype V]

omit [Fintype E] [DecidableEq E] in
/-- A line of rates has the derivative `a`. -/
private theorem hasDerivAt_line (r a : E → ℝ) (t : ℝ) (e : E) :
    HasDerivAt (fun s : ℝ => (r + s • a) e) (a e) t := by
  simpa using ((hasDerivAt_id t).mul_const (a e)).const_add (r e)

/-- **The second derivative** in the direction `a`: the derivative of the first derivative
`∑ e, a e * (P(e is linked) - 1)` is the mean of the sum over the pairs of different clusters of the
squares `(∑ a e)²`, where `e` runs over the bonds between the two clusters. -/
theorem IsBond.hasDerivAt_sum_mul_linked (hG : G.IsBond) (r a : E → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑ e, a e * (bernProb (rateBias (r + s • a)) {ω | G.Linked ω e} - 1))
      (bernExp (rateBias (r + t • a)) (G.pairForm a)) t := by
  classical
  have h := hasDerivAt_bernExp_rateBias (hasDerivAt_line r a t) fun ω =>
    ∑ e, a e * ((if G.Linked ω e then 1 else 0) - 1)
  simp only [hG.sum_mul_linked_update_true_sub] at h
  refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
  beta_reduce
  rw [bernExp_finset_sum]
  exact sum_congr rfl fun e _ => by
    rw [bernExp_const_mul, bernExp_sub, bernExp_const, bernExp_ite_one]

/-- The second derivative of the mean number of clusters along a line of rates. -/
theorem IsBond.iteratedDeriv_two_meanClusters (hG : G.IsBond) (r a : E → ℝ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => G.meanClusters (rateBias (r + s • a))) t =
      bernExp (rateBias (r + t • a)) (G.pairForm a) := by
  have h1 : deriv (fun s : ℝ => G.meanClusters (rateBias (r + s • a))) = fun s : ℝ =>
      ∑ e, a e * (bernProb (rateBias (r + s • a)) {ω | G.Linked ω e} - 1) :=
    funext fun s => (hG.hasDerivAt_meanClusters (hasDerivAt_line r a s)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact (hG.hasDerivAt_sum_mul_linked r a t).deriv

end Derivatives

/-! ### Lower bounds of the second derivative -/

section LowerBound

variable [Fintype V] [DecidableEq V]

/-- **The pairs of isolated vertices.** The second derivative is at least the sum over the pairs `s`
of vertices of `(∑ a e)²`, where `e` runs over the hyperedges with the members `s`, times the
probability that all hyperedges that meet `s` are closed. -/
theorem sum_sq_sum_mul_exp_le_pairForm {r : E → ℝ} (hr : 0 ≤ r) (a : E → ℝ) :
    ∑ s ∈ (univ : Finset V).powersetCard 2, (∑ e with G.members e = s, a e) ^ 2 *
      Real.exp (-∑ f with ¬Disjoint (G.members f) s, r f) ≤
        bernExp (rateBias r) (G.pairForm a) := by
  classical
  refine le_trans (le_of_eq ?_) (bernExp_mono (isBias_rateBias hr) (G.sum_isolated_le_pairForm a))
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← bernProb_rateBias_forall_mem_false, ← bernExp_ite_one, ← bernExp_const_mul]
  refine bernExp_congr _ fun ω => ?_
  simp only [mem_filter, mem_univ, true_and, mul_ite, mul_one, mul_zero]
  congr!

omit [Fintype E] [DecidableEq E] in
/-- For numbers with nonnegative pairwise products, the sum of the squares is at most the square of
the sum. -/
private theorem sum_sq_le_sq_sum_of_mul_nonneg {s : Finset E} {a : E → ℝ}
    (h : ∀ e ∈ s, ∀ f ∈ s, 0 ≤ a e * a f) : ∑ e ∈ s, a e ^ 2 ≤ (∑ e ∈ s, a e) ^ 2 := by
  rw [sq (∑ e ∈ s, a e), sum_mul_sum]
  exact sum_le_sum fun e he => by
    rw [sq]
    exact single_le_sum (f := fun f => a e * a f) (fun f hf => h e he f hf) he

/-- **The lower bound of the second derivative** by single bonds: if `a` does not have opposite
signs on parallel bonds, the second derivative in the direction `a` is at least
`∑ e, (a e)² exp (r e - R_u - R_v)`, where `u` and `v` are the ends of `e`. -/
theorem sum_sq_mul_exp_le_pairForm {r a : E → ℝ} (hr : 0 ≤ r)
    (ha : ∀ e f, #(G.members e) = 2 → G.members e = G.members f → 0 ≤ a e * a f) :
    ∑ e with #(G.members e) = 2, a e ^ 2 *
      Real.exp (r e - ∑ v ∈ G.members e, G.vertexRate r v) ≤
        bernExp (rateBias r) (G.pairForm a) := by
  refine le_trans ?_ (G.sum_sq_sum_mul_exp_le_pairForm hr a)
  have hfib : ∑ e with #(G.members e) = 2, a e ^ 2 *
      Real.exp (-∑ f with ¬Disjoint (G.members f) (G.members e), r f) =
      ∑ s ∈ (univ : Finset V).powersetCard 2, (∑ e with G.members e = s, a e ^ 2) *
        Real.exp (-∑ f with ¬Disjoint (G.members f) s, r f) := by
    simp only [← mem_powersetCard_univ]
    rw [← sum_fiberwise_eq_sum_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2]
  refine le_trans (sum_le_sum fun e he => ?_) (hfib.le.trans (sum_le_sum fun s hs => ?_))
  · have h := G.sum_not_disjoint_add_le_sum_vertexRate hr (mem_filter.1 he).2
    gcongr
    linarith
  · gcongr
    refine sum_sq_le_sq_sum_of_mul_nonneg fun e he f hf => ?_
    obtain ⟨he, hf⟩ := (mem_filter.1 he).2, (mem_filter.1 hf).2
    exact ha e f (he ▸ mem_powersetCard_univ.1 hs) (he.trans hf.symm)

/-- The lower bound of the second derivative in a network without parallel bonds, such as a simple
graph, in an arbitrary direction `a`. -/
theorem sum_sq_mul_exp_le_pairForm_of_injOn {r : E → ℝ} (hr : 0 ≤ r)
    (hG : Set.InjOn G.members {e | #(G.members e) = 2}) (a : E → ℝ) :
    ∑ e with #(G.members e) = 2, a e ^ 2 *
      Real.exp (r e - ∑ v ∈ G.members e, G.vertexRate r v) ≤
        bernExp (rateBias r) (G.pairForm a) :=
  G.sum_sq_mul_exp_le_pairForm hr fun e f he hef => by
    rw [hG he (show #(G.members f) = 2 from hef ▸ he) hef]
    exact mul_self_nonneg _

end LowerBound

/-! ### Convexity -/

section Convexity

variable {G} [Finite V]

/-- **The mean number of open clusters is a convex function of the rates** `-log (1 - p e)`, for
bonds. -/
theorem IsBond.convexOn_meanClusters (hG : G.IsBond) :
    ConvexOn ℝ (Set.Ici 0) fun r : E → ℝ => G.meanClusters (rateBias r) := by
  have := Fintype.ofFinite V
  refine ⟨convex_Ici 0, fun r₀ h₀ r₁ h₁ α β hα hβ hαβ => ?_⟩
  set a := r₁ - r₀
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r₀ + t • a := fun t ht =>
    (convex_Ici (𝕜 := ℝ) (0 : E → ℝ)).add_smul_sub_mem h₀ h₁ ht
  have hd := fun t => hG.hasDerivAt_meanClusters (hasDerivAt_line r₀ a t)
  have hconv : ConvexOn ℝ (Set.Icc 0 1) fun t : ℝ => G.meanClusters (rateBias (r₀ + t • a)) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t _ => (hG.hasDerivAt_sum_mul_linked r₀ a t).hasDerivWithinAt)
      fun t ht => bernExp_nonneg (isBias_rateBias (hnn t (interior_subset ht)))
        (G.pairForm_nonneg a)
  have h := hconv.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) hα hβ hαβ
  have hline : r₀ + β • a = α • r₀ + β • r₁ := by
    rw [← eq_sub_iff_add_eq] at hαβ
    simp only [a, hαβ, smul_sub, sub_smul, one_smul]
    abel
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul, hline,
    show r₀ + a = r₁ from add_sub_cancel r₀ r₁] using h

/-- **Strong convexity, in the form of a first-order inequality.** Let the sums of the rates at
every vertex be at most `R`, for the rates `r₀` and for the rates `r₁`, and let `r₁ - r₀` not have
opposite signs on parallel bonds. Then the mean number of clusters at `r₁` exceeds its first-order
approximation at `r₀` by at least
`exp (-2 R) ∑ e, (exp (r₁ e) - exp (r₀ e) - (r₁ e - r₀ e) exp (r₀ e))`, where every term is
nonnegative. -/
theorem IsBond.sum_mul_linked_add_le_meanClusters_sub [DecidableEq V] (hG : G.IsBond)
    {r₀ r₁ : E → ℝ} {R : ℝ} (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (hR₀ : ∀ v, G.vertexRate r₀ v ≤ R)
    (hR₁ : ∀ v, G.vertexRate r₁ v ≤ R)
    (ha : ∀ e f, #(G.members e) = 2 → G.members e = G.members f →
      0 ≤ (r₁ e - r₀ e) * (r₁ f - r₀ f)) :
    ∑ e, (r₁ e - r₀ e) * (bernProb (rateBias r₀) {ω | G.Linked ω e} - 1) +
      Real.exp (-(2 * R)) * ∑ e with #(G.members e) = 2,
        (Real.exp (r₁ e) - Real.exp (r₀ e) - (r₁ e - r₀ e) * Real.exp (r₀ e)) ≤
      G.meanClusters (rateBias r₁) - G.meanClusters (rateBias r₀) := by
  have := Fintype.ofFinite V
  set a := r₁ - r₀
  set c := Real.exp (-(2 * R))
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r₀ + t • a := fun t ht =>
    (convex_Ici (𝕜 := ℝ) (0 : E → ℝ)).add_smul_sub_mem h₀ h₁ ht
  have hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, G.vertexRate (r₀ + t • a) v ≤ R := fun t ht v => by
    have h : G.vertexRate a v = G.vertexRate r₁ v - G.vertexRate r₀ v := by
      simp only [vertexRate, a, Pi.sub_apply, sum_sub_distrib]
    rw [vertexRate_add_smul, h]
    exact (convex_Iic R).add_smul_sub_mem (hR₀ v) (hR₁ v) ht
  -- the comparison function and its two derivatives
  have hexp : ∀ e t, HasDerivAt (fun s : ℝ => Real.exp ((r₀ + s • a) e))
      (a e * Real.exp ((r₀ + t • a) e)) t := fun e t =>
    (hasDerivAt_line r₀ a t e).exp.congr_deriv (mul_comm _ _)
  have hh := fun t : ℝ => (HasDerivAt.fun_sum fun e
    (_ : e ∈ ({e | #(G.members e) = 2} : Finset E)) => hexp e t).const_mul c
  have hh' := fun t : ℝ => (HasDerivAt.fun_sum fun e
    (_ : e ∈ ({e | #(G.members e) = 2} : Finset E)) => (hexp e t).const_mul (a e)).const_mul c
  have hd := fun t => (hG.hasDerivAt_meanClusters (hasDerivAt_line r₀ a t)).sub (hh t)
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) _ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t _ => ((hG.hasDerivAt_sum_mul_linked r₀ a t).sub (hh' t)).hasDerivWithinAt)
      fun t ht => by
        have ht' := interior_subset ht
        refine sub_nonneg.2 (le_trans ?_ (G.sum_sq_mul_exp_le_pairForm (hnn t ht') ha))
        rw [mul_sum]
        refine sum_le_sum fun e he => ?_
        have hv : ∑ v ∈ G.members e, G.vertexRate (r₀ + t • a) v ≤ 2 * R :=
          (sum_le_card_nsmul _ _ R fun v _ => hR t ht' v).trans_eq (by
            rw [(mem_filter.1 he).2, nsmul_eq_mul, Nat.cast_ofNat])
        calc c * (a e * (a e * Real.exp ((r₀ + t • a) e)))
            = a e ^ 2 * Real.exp ((r₀ + t • a) e - 2 * R) := by
              rw [sub_eq_add_neg, Real.exp_add]
              ring
          _ ≤ _ := by gcongr
  have h := hconv.le_slope_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one) zero_lt_one (hd 0)
  simp only [slope_def_field, sub_zero, div_one, zero_smul, add_zero, one_smul, Pi.sub_apply,
    show r₀ + a = r₁ from add_sub_cancel r₀ r₁] at h
  simp only [sum_sub_distrib, mul_sub]
  simp only [a, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub] at h ⊢
  linarith

end Convexity

end Percolation.Network
