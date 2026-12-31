/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.Basic
public import Percolation.Giant.Defs
public import Percolation.Giant.Merger.ReserveFunction

/-!
# The weighted merger gap and its derivative

Subtract the expected reserve-weighted merger energy, times the Poincaré constant, from
variance. Differentiating one rate changes the product law as if the edge were forced open.
This gives the gap on a contraction, a squared difference of means, and one explicit
energy derivative: a bond can cross only one pair of classes. See `GUIDE.md` §8.
-/

@[expose] public section

open BernoulliCube Finset Function

namespace Setoid

variable {V W : Type*} (π : Setoid W) (q : V → W)

/-- Pulling back a partition commutes with merging two classes in its trace. -/
@[simp]
theorem comap_mergePair_map (P : Sym2 (Quotient (π.comap q))) :
    (π.mergePair (P.map (Quotient.map' q fun _ _ h => h))).comap q =
      (π.comap q).mergePair P := by
  obtain ⟨A, B⟩ := P
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨b, rfl⟩ := Quotient.exists_rep B
  change (π.mergePair s(⟦q a⟧, ⟦q b⟧)).comap q = _
  rw [mergePair_mk, mergePair_mk]
  ext x y
  simp only [comap_rel, sup_block_pair_iff]

end Setoid

namespace Percolation.Network

variable {V W E : Type*} [Finite V] [Fintype E] (G : Network V E) (F : Setoid V → ℝ)

/-- The merger energy of a partition, weighted by the reserve spent at each crossing rate. -/
noncomputable def weightedMergerEnergy (r : E → ℝ) (π : Setoid V) : ℝ :=
  ∑ P ∈ π.classPairs, poincareF (G.crossingRate r π P) * (F (π.mergePair P) - F π) ^ 2

/-- With no rates, the merger energy vanishes on every partition. -/
@[simp]
theorem weightedMergerEnergy_zero (π : Setoid V) : G.weightedMergerEnergy F 0 π = 0 := by
  simp only [weightedMergerEnergy, crossingRate_def, Pi.zero_apply, sum_const_zero,
    poincareF_zero, zero_mul]

/-- Mapping vertices onto a smaller set preserves the energy of a pulled-back observable. -/
theorem weightedMergerEnergy_map [Finite W] [DecidableEq W] (r : E → ℝ) {q : V → W}
    (hq : Surjective q) (π : Setoid W) :
    (G.map q).weightedMergerEnergy (fun σ => F (σ.comap q)) r π =
      G.weightedMergerEnergy F r (π.comap q) := by
  rw [weightedMergerEnergy, ← π.sum_classPairs_comap q hq, weightedMergerEnergy]
  exact sum_congr rfl fun P _ => by rw [crossingRate_map, Setoid.comap_mergePair_map]

variable [DecidableEq E]

/-- Variance minus `10 ^ 6` times the expected reserve-weighted merger energy. -/
noncomputable def weightedGap (r : E → ℝ) : ℝ :=
  bernCov (rateBias r) (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) -
    (10 : ℝ) ^ 6 * bernExp (rateBias r) (fun ω => G.weightedMergerEnergy F r (G.conn ω))

/-- At the origin the law is deterministic and no reserve is spent. -/
@[simp]
theorem weightedGap_zero : G.weightedGap F 0 = 0 := by
  have hmean (f : (E → Bool) → ℝ) : bernExp (rateBias (0 : E → ℝ)) f = f (fun _ => false) := by
    rw [show rateBias (0 : E → ℝ) = fun _ => 0 from funext fun _ => rateBias_eq_zero rfl]
    exact bernExp_ite_word f (fun _ => false)
  simp only [weightedGap, bernCov, hmean, weightedMergerEnergy_zero, mul_zero, sub_self]

/-- The gap is continuous in all rates, including at zero. -/
theorem continuous_weightedGap : Continuous (G.weightedGap F) := by
  have hb : Continuous (rateBias : (E → ℝ) → E → ℝ) :=
    continuous_pi fun e => continuous_const.sub (continuous_apply e).neg.rexp
  have hmean (f : (E → Bool) → ℝ) : Continuous fun r => bernExp (rateBias r) f :=
    (continuous_bernExp f).comp hb
  have hw (ω : E → Bool) : Continuous fun r => bernWeight (rateBias r) ω := by
    simpa only [bernExp_ite_eq] using hmean (fun x => if x = ω then 1 else 0)
  unfold weightedGap bernCov
  refine ((hmean _).sub ((hmean _).mul (hmean _))).sub (continuous_const.mul ?_)
  refine continuous_finsetSum _ fun ω _ => (hw ω).mul ?_
  refine continuous_finsetSum _ fun P _ => Continuous.mul ?_ continuous_const
  exact continuous_poincareF.comp (continuous_finsetSum _ fun e _ => continuous_apply e)

/-! ### Differentiating a moving observable under a rate update -/

private theorem hasDerivAt_mean_update (r : E → ℝ) (e : E)
    (φ : ℝ → (E → Bool) → ℝ) (d : (E → Bool) → ℝ)
    (hφ : ∀ ω, HasDerivAt (fun t => φ t ω) (d ω) (r e)) :
    HasDerivAt (fun t => bernExp (rateBias (update r e t)) (φ t))
      (bernExp (rateBias r) (fun ω => φ (r e) (update ω e true)) -
        bernExp (rateBias r) (φ (r e)) + bernExp (rateBias r) d) (r e) := by
  have hb (t : ℝ) : rateBias (update r e t) = update (rateBias r) e (1 - Real.exp (-t)) :=
    comp_update (fun x => 1 - Real.exp (-x)) r e t
  have hmean : HasDerivAt (fun t => bernExp (rateBias r) (φ t))
      (bernExp (rateBias r) d) (r e) :=
    HasDerivAt.fun_sum fun ω _ => (hφ ω).const_mul _
  have hinf : HasDerivAt (fun t => influence (rateBias r) (φ t) e)
      (influence (rateBias r) d e) (r e) :=
    HasDerivAt.fun_sum fun ω _ => ((hφ (update ω e true)).sub (hφ (update ω e false))).const_mul _
  have hrate : HasDerivAt (fun t => 1 - Real.exp (-t) - rateBias r e)
      (1 - rateBias r e) (r e) := by
    refine (((hasDerivAt_neg (r e)).exp.const_sub 1).sub_const _).congr_deriv ?_
    rw [one_sub_rateBias, mul_neg_one, neg_neg]
  simp only [hb, bernExp_update_bias_eq_add]
  refine (hmean.add (hrate.mul hinf)).congr_deriv ?_
  rw [← rateBias_apply r e, sub_self, zero_mul, add_zero, add_comm, influence_eq_sub,
    bernExp_split (rateBias r) (φ (r e)) e]
  ring

private theorem hasDerivAt_variance_update (r : E → ℝ) (e : E) (f : (E → Bool) → ℝ) :
    let g := fun ω => f (update ω e true)
    HasDerivAt (fun t => bernCov (rateBias (update r e t)) f f)
      (bernCov (rateBias r) g g - bernCov (rateBias r) f f +
        (bernExp (rateBias r) (fun ω => g ω - f ω)) ^ 2) (r e) := by
  intro g
  have hd (u : (E → Bool) → ℝ) := hasDerivAt_mean_update r e (fun _ => u) (fun _ => 0)
    (fun _ => hasDerivAt_const _ _)
  refine ((hd (fun ω => f ω * f ω)).sub ((hd f).mul (hd f))).congr_deriv ?_
  simp only [update_eq_self, bernExp_const, add_zero, bernCov, bernExp_sub, g]
  ring

/-! ### Explicit derivative of the energy at a fixed partition -/

open Classical in
omit [Finite V] in
private theorem hasDerivAt_reserve_update (r : E → ℝ) (e : E) (π : Setoid V)
    (P : Sym2 (Quotient π)) :
    HasDerivAt (fun t => poincareF (G.crossingRate (update r e t) π P))
      (if G.Crosses π e P then poincareC⁻¹ * poincareG (G.crossingRate r π P) else 0) (r e) := by
  let S := univ.filter fun f => G.Crosses π f P
  by_cases he : G.Crosses π e P
  · have heS : e ∈ S := mem_filter.2 ⟨mem_univ _, he⟩
    have hR : HasDerivAt (fun t => G.crossingRate (update r e t) π P) 1 (r e) := by
      have h (t) : G.crossingRate (update r e t) π P = t + ∑ f ∈ S \ {e}, r f :=
        sum_update_of_mem heS r t
      simp only [h]
      exact (hasDerivAt_id' (r e)).add_const _
    have hd : HasDerivAt poincareF (poincareC⁻¹ * poincareG (G.crossingRate r π P))
        (G.crossingRate r π P) :=
      (continuous_poincareG.integral_hasStrictDerivAt 0 _).hasDerivAt.const_mul _
    exact (HasDerivAt.comp_of_eq _ hd hR (by rw [update_eq_self])).congr_deriv
      (by rw [mul_one, ite_eq_left he])
  · have heS : e ∉ S := fun h => he (mem_filter.1 h).2
    have h (t) : G.crossingRate (update r e t) π P = G.crossingRate r π P :=
      sum_update_of_notMem heS r t
    simp only [h, ite_eq_right he]
    exact hasDerivAt_const _ _

variable {G}

private theorem hasDerivAt_energy_update (hG : G.IsBond) (r : E → ℝ) (e : E) (ω : E → Bool) :
    HasDerivAt (fun t => G.weightedMergerEnergy F (update r e t) (G.conn ω))
      (poincareC⁻¹ * poincareG (G.edgeCrossingRate r (G.conn ω) e) *
        (F (G.conn (update ω e true)) - F (G.conn ω)) ^ 2) (r e) := by
  classical
  let π := G.conn ω
  have hd (P : Sym2 (Quotient π)) (_ : P ∈ π.classPairs) :=
    (G.hasDerivAt_reserve_update r e π P).mul_const ((F (π.mergePair P) - F π) ^ 2)
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  by_cases h : ∃ P ∈ π.classPairs, G.Crosses π e P
  · obtain ⟨P, hP, he⟩ := h
    rw [sum_eq_single_of_mem P hP]
    · rw [ite_eq_left he, hG.edgeCrossingRate_eq r hP he]
      obtain ⟨x, hx, y, hy, rfl⟩ := he
      rw [Setoid.mergePair_mk, hG.conn_update_true hx hy
        (fun hxy => Setoid.mk_mem_classPairs.1 hP (Quotient.sound hxy))]
    · intro Q hQ hne
      have hn : ¬G.Crosses π e Q := fun hq => hne (hG.crosses_unique
        (Setoid.mem_classPairs.1 hQ) (Setoid.mem_classPairs.1 hP) hq he)
      rw [ite_eq_right hn, zero_mul]
  · have hconn : G.conn (update ω e true) = G.conn ω :=
      G.conn_update_true_of_conn fun x hx y hy => by
        by_contra hxy
        exact h ((G.exists_crosses_iff π e).2 ⟨x, hx, y, hy, hxy⟩)
    rw [hconn, sub_self, sq, zero_mul, mul_zero]
    exact sum_eq_zero fun P hP => by rw [ite_eq_right (fun he => h ⟨P, hP, he⟩), zero_mul]

/-- Differentiating the weighted gap along a bond gives the gap after contracting that
bond minus the old gap, plus the squared change of mean minus the marginal energy cost.
The formula also holds when the bond is a loop or has rate zero. -/
theorem IsBond.hasDerivAt_weightedGap_update [Finite W] [DecidableEq W] (hG : G.IsBond)
    (r : E → ℝ) (e : E) {q : V → W} (hq : Surjective q)
    (hker : Setoid.ker q = Setoid.block (G.members e : Set V)) :
    let g := fun ω => F (G.conn (update ω e true)) - F (G.conn ω)
    HasDerivAt (fun t => G.weightedGap F (update r e t))
      ((G.map q).weightedGap (fun π => F (π.comap q)) r - G.weightedGap F r +
        (bernExp (rateBias r) g) ^ 2 - (10 : ℝ) ^ 6 * bernExp (rateBias r) (fun ω =>
          poincareC⁻¹ * poincareG (G.edgeCrossingRate r (G.conn ω) e) * g ω ^ 2)) (r e) := by
  intro g
  have hconn (ω) : ((G.map q).conn ω).comap q = G.conn (update ω e true) := by
    rw [conn_map, Setoid.comap_map_eq_sup_ker, hker, conn_update_true_eq_sup]
  have hv := hasDerivAt_variance_update r e (fun ω => F (G.conn ω))
  have hd := hasDerivAt_mean_update r e
    (fun t ω => G.weightedMergerEnergy F (update r e t) (G.conn ω)) _
    (hasDerivAt_energy_update F hG r e)
  refine (hv.sub (hd.const_mul ((10 : ℝ) ^ 6))).congr_deriv ?_
  simp only [weightedGap, update_eq_self, weightedMergerEnergy_map _ _ _ hq, hconn, g]
  rw [mul_add, mul_sub]
  abel

end Percolation.Network
