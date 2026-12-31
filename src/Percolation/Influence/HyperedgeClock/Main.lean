/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Conditioning
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Percolation.FourPoint.FairRestriction
public import Percolation.Influence.Reduction
public import Percolation.Influence.HyperedgeClock.Step.Closing

/-!
# Weighted influence on a subset of hyperedges

Pinning the complement reduces a subset estimate to an estimate for all coordinates. Fair
restriction then allows any concave majorant of the total influence on the unpinned bits.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open Finset BernoulliCube Percolation

namespace BernoulliCube

/-- A concave bound for fair bits with all other bits pinned extends to the weighted
influences of any subset, regardless of the biases on its complement. -/
theorem sum_two_mul_min_mul_influence_le_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) (f : (ι → Bool) → ℝ) {M : ℝ → ℝ}
    (hM : ConcaveOn ℝ (Set.Ici 0) M)
    (h : ∀ q : ι → ℝ, (∀ i, q i = 0 ∨ q i = 1 / 2 ∨ q i = 1) →
      ∑ i ∈ randomEdges q, influence q f i ≤ M #(randomEdges q)) (S : Finset ι) :
    ∑ i ∈ S, 2 * min (p i) (1 - p i) * influence p f i ≤
      M (∑ i ∈ S, 2 * min (p i) (1 - p i)) := by
  let q (x : ι → Bool) := Sᶜ.piecewise (fun i => bitInd (x i)) p
  have hin (x : ι → Bool) (i : ι) (hi : i ∈ S) : q x i = p i :=
    piecewise_eq_of_notMem _ _ _ (by simpa using hi)
  have hout (x : ι → Bool) (i : ι) (hi : i ∉ S) : q x i = bitInd (x i) :=
    piecewise_eq_of_mem _ _ _ (by simpa using hi)
  have hq (x : ι → Bool) : IsBias (q x) := by
    intro i
    by_cases hi : i ∈ S
    · rw [hin x i hi]; exact hp i
    · rw [hout x i hi]; cases x i <;> simp
  have restrict (x : ι → Bool) (g : ι → ℝ) :
      ∑ i, 2 * min (q x i) (1 - q x i) * g i = ∑ i ∈ S, 2 * min (p i) (1 - p i) * g i := by
    rw [← sum_subset (subset_univ S) fun i _ hi => ?_]
    · exact sum_congr rfl fun i hi => by rw [hin x i hi]
    · rw [hout x i hi]; cases x i <;> simp
  calc
    _ = bernExp p fun x => ∑ i ∈ S, 2 * min (p i) (1 - p i) * influence (q x) f i := by
      rw [bernExp_finset_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [bernExp_const_mul, influence, ← bernExp_condOn p Sᶜ]
      exact congrArg (_ * ·) (bernExp_congr _ fun x => condOn_eq_bernExp_piecewise _ _ _ _)
    _ ≤ bernExp p (fun _ => M (∑ i ∈ S, 2 * min (p i) (1 - p i))) := by
      refine bernExp_mono hp fun x => ?_
      have hs := restrict x (fun _ => 1)
      simp only [mul_one] at hs
      rw [← restrict x (influence (q x) f), ← hs]
      apply sum_two_mul_min_mul_influence_le_of_concaveOn (hq x) f hM
      intro r hr
      have eq : randomEdges r = ({i | r i = 1 / 2} : Finset ι) := by
        ext i
        rw [mem_randomEdges, mem_filter, and_iff_right (mem_univ i)]
        rcases hr i with hi | hi | hi <;> norm_num [hi]
      simpa only [eq] using h r hr
    _ = _ := bernExp_const _ _

end BernoulliCube

namespace Percolation.Network

/-- Interpolate a power bound with the square-root bound, retaining a prefactor of `3/2`. -/
private theorem interpolate_fair_sum {m x : ℝ} (hm : 1 ≤ m)
    (h₁ : x ≤ Real.exp 60 * m ^ (49975 / 100000 : ℝ)) (h₂ : x ≤ √m) :
    x ≤ 3 / 2 * m ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
  have hm₀ := zero_lt_one.trans_le hm
  have he : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h := Real.add_one_le_exp (-(1 / 3) : ℝ)
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
    norm_num at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hm₀.le _))
  rw [Real.rpow_def_of_pos hm₀, ← Real.exp_add]
  rcases le_total (Real.log m) (10 ^ 6 / 3) with h | h
  · refine h₂.trans ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm₀, Real.exp_le_exp]
    linarith only [h]
  · refine h₁.trans ?_
    rw [Real.rpow_def_of_pos hm₀, ← Real.exp_add, Real.exp_le_exp]
    linarith only [h]

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

omit [Finite V] in
/-- A bound on the random edges when all of them are fair gives the corresponding weighted
estimate on arbitrary subsets. -/
theorem sum_two_mul_min_mul_influence_le_mul_rpow_of_pinned {C α : ℝ} (hC : 0 ≤ C)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : V)
    (h : ∀ q : E → ℝ, (∀ i, q i = 0 ∨ q i = 1 / 2 ∨ q i = 1) →
      ∑ i ∈ randomEdges q, influence q ({ω | G.conn ω x y}.indicator 1) i ≤
        C * (#(randomEdges q) : ℝ) ^ α) {p : E → ℝ} (hp : IsBias p) (S : Finset E) :
    ∑ e ∈ S, 2 * min (p e) (1 - p e) * influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      C * (∑ e ∈ S, 2 * min (p e) (1 - p e)) ^ α :=
  sum_two_mul_min_mul_influence_le_of_subset hp _ (M := fun x => C * x ^ α)
    ((Real.concaveOn_rpow hα.1 hα.2).smul hC) h S

/-- Interpolation with prefactor `3/2` on fair subsets, given the stronger asymptotic bound
on networks with all nonrandom coordinates pinned. -/
theorem sum_influence_le_three_halves_mul_rpow_of_pinned (x y : V)
    (h : ∀ q : E → ℝ, (∀ i, q i = 0 ∨ q i = 1 / 2 ∨ q i = 1) →
      ∑ i ∈ randomEdges q, influence q ({ω | G.conn ω x y}.indicator 1) i ≤
        Real.exp 60 * (#(randomEdges q) : ℝ) ^ (49975 / 100000 : ℝ))
    {p : E → ℝ} (hp : IsBias p) {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) :
    ∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      3 / 2 * (#S : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) := by
  have bound := G.sum_two_mul_min_mul_influence_le_mul_rpow_of_pinned
    (C := 3 / 2) (α := 1 / 2 - 1 / 10 ^ 6) (by norm_num) (by constructor <;> norm_num) x y
    (fun q hq => by
      rcases (randomEdges q).eq_empty_or_nonempty with he | hn
      · rw [he, sum_empty]; positivity
      exact interpolate_fair_sum (by exact_mod_cast hn.card_pos) (h q hq)
        (G.sum_influence_le_sqrt hq x y le_rfl)) hp S
  have hw : ∀ e ∈ S, 2 * min (p e) (1 - p e) = 1 := fun e he => by
    rw [hS e he]; norm_num
  simpa only [sum_congr rfl (fun e he => congrArg (· * influence p
    ({ω | G.conn ω x y}.indicator 1) e) (hw e he)), sum_congr rfl hw, one_mul, sum_const,
    nsmul_eq_mul, mul_one] using bound

end Percolation.Network

/-! ### Contraction of the pinned coordinates -/

section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.HyperedgeClock

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- A vertex type with a finite enumeration can be ordered. -/
private theorem exists_vertex_order (V : Type*) [Finite V] : Nonempty (LinearOrder V) := by
  have := Fintype.ofFinite V
  exact ⟨LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective⟩

omit [Finite V] in
/-- The fair power bound on every contraction gives the same bound on each pinned pattern. -/
private theorem pinned_of_fair
    (h : ∀ {F : Type v} [Fintype F] [DecidableEq F] (K : Network V F) (x y : V),
    (∑ e, influence (fun _ => 1 / 2) ({ω | K.conn ω x y}.indicator 1) e) ≤
      Real.exp 60 * (Fintype.card F : ℝ) ^ (49975 / 100000 : ℝ))
    (x y : V) (q : E → ℝ) (hq : ∀ e, q e = 0 ∨ q e = 1 / 2 ∨ q e = 1) :
    ∑ e ∈ randomEdges q, influence q ({ω | G.conn ω x y}.indicator 1) e ≤
      Real.exp 60 * (#(randomEdges q) : ℝ) ^ (49975 / 100000 : ℝ) := by
  classical
  rw [G.sum_influence_conn_eq_contract hq (by norm_num) (by norm_num) x y]
  refine (h (G.contract (sureConfig q) (randomEdges q)) (G.clusterRep (sureConfig q) x)
    (G.clusterRep (sureConfig q) y)).trans (le_of_eq ?_)
  rw [Fintype.card_coe]

end Percolation.Influence.HyperedgeClock

end

namespace Percolation

universe u v

open Influence.HyperedgeClock

variable {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E)

/-- Fair coordinates of a pattern with deterministic pins satisfy the all-fair power bound. -/
private theorem pinned_power (x y : V) (q : E → ℝ) (hq : ∀ e, q e = 0 ∨ q e = 1 / 2 ∨ q e = 1) :
    ∑ e ∈ randomEdges q, influence q ({ω | G.conn ω x y}.indicator 1) e ≤
      Real.exp 60 * (#(randomEdges q) : ℝ) ^ (49975 / 100000 : ℝ) := by
  let := (exists_vertex_order V).some
  exact pinned_of_fair G (fun K => sum_influence_le_of_fair K) x y q hq

/-- **Weighted influence of a subset of hyperedges.** The sum of the weights, rather than
an upper bound on the number of random edges, determines the scale. -/
theorem Network.sum_two_mul_min_mul_influence_le_mul_rpow {p : E → ℝ} (hp : IsBias p)
    (S : Finset E) (x y : V) :
    ∑ e ∈ S, 2 * min (p e) (1 - p e) * influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      Real.exp 60 * (∑ e ∈ S, 2 * min (p e) (1 - p e)) ^ (49975 / 100000 : ℝ) :=
  G.sum_two_mul_min_mul_influence_le_mul_rpow_of_pinned (Real.exp_pos _).le
    (by constructor <;> norm_num) x y (pinned_power G x y) hp S

/-- **Fair hyperedges with arbitrary biases elsewhere.** Interpolation with the square-root
estimate gives prefactor `3/2` and exponent `1/2 - 10⁻⁶`. -/
theorem Network.sum_influence_le_three_halves_mul_rpow {p : E → ℝ} (hp : IsBias p)
    {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) (x y : V) :
    ∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      3 / 2 * (#S : ℝ) ^ (1 / 2 - 1 / 10 ^ 6 : ℝ) :=
  G.sum_influence_le_three_halves_mul_rpow_of_pinned x y (pinned_power G x y) hp hS

end Percolation
