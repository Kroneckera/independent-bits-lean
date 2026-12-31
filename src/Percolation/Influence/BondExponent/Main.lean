/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Cayley
public import Percolation.FourPoint.PowerRate
public import Percolation.Giant.CrossingRate
public import Percolation.Influence.BondExponent.Clock.Closing
public import Percolation.Influence.LowerBound.Main
public import Percolation.Influence.Norm

/-!
# The bond influence exponent and the four-point inequality

Outline: `GUIDE.md` §11.6 and §9.7.

Contracting sure edges reduces `FairInfluenceBound` to networks in which every edge is fair.
Relabelling transports the norm bound obtained by substitution to any finite vertex and edge
types. For a power bound of exponent `499 / 1000`, the norm has order `1000 / 501`, and the
four-point covariance has a power bound of exponent `1 / 1001` independent of the prefactor.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

universe u v

/-- The general crossing-rate estimate at zero shift supplies the bond-clock input. -/
theorem Influence.BondExponent.crossingRateSecondMomentZero :
    Influence.BondExponent.CrossingRateSecondMomentZero.{u, v} :=
  fun hG _ hr => hG.bernExp_sum_sq_crossingRate_le_mul_sum hr

/-- Adjoining loops does not change the influence of any original edge. -/
private theorem influence_union_inl_of_card_le_one {V E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (G : Network V E) {H : Network V F}
    (hH : ∀ i, #(H.members i) ≤ 1) (p : E ⊕ F → ℝ) (x y : V) (e : E) :
    influence p ({ω | (G.union H).conn ω x y}.indicator 1) (.inl e) =
      influence (p ∘ Sum.inl) ({ω | G.conn ω x y}.indicator 1) e := by
  refine (bernExp_congr p fun ω => ?_).trans
    (bernExp_comp_embedding .inl p (coordDeriv ({ω | G.conn ω x y}.indicator 1) e))
  have hc (b : Bool) : (G.union H).conn (Function.update ω (.inl e) b) =
      G.conn (Function.update (ω ∘ Sum.inl) e b) := by
    rw [Network.conn_union, H.conn_eq_bot_of_card_le_one hH, sup_bot_eq]
    exact congrArg G.conn (Function.update_comp_eq_of_injective ω Sum.inl_injective e b)
  let A : Setoid V → ℝ := {π | π x y}.indicator 1
  exact congrArg₂ (· - ·) (congrArg A (hc true)) (congrArg A (hc false))

/-- A bound for networks with exactly `m ≥ 1` fair edges and no other edges suffices. Contract
sure edges, drop closed edges and pad to the budget with loops. No monotonicity of `M` is needed. -/
theorem FairInfluenceBound.of_fair {M : ℕ → ℝ}
    (h : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {G : Network V E}, G.IsBond → 1 ≤ Fintype.card E → ∀ x y : V,
        ∑ e, influence (fun _ => 1 / 2) ({ω | G.conn ω x y}.indicator 1) e ≤ M (Fintype.card E)) :
    FairInfluenceBound M := by
  intro k j G p hG hp x y m hm hcard
  rw [G.sum_influence_conn_eq_contract hp (by norm_num) (by norm_num) x y]
  let K := G.contract (sureConfig p) (randomEdges p)
  let D : Network (Fin k) (Fin (m - #(randomEdges p))) := ⟨fun _ => {x}⟩
  have hK : K.IsBond := fun e => card_image_le.trans (hG e)
  have hD : ∀ e, #(D.members e) ≤ 1 := fun e => (card_singleton x).le
  have hB := Network.isBond_union hK (show D.IsBond from fun e => (hD e).trans one_le_two)
  have hsize : Fintype.card (↥(randomEdges p) ⊕ Fin (m - #(randomEdges p))) = m := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Nat.add_sub_of_le hcard]
  have hu := h hB (hm.trans_eq hsize.symm) (G.clusterRep (sureConfig p) x)
    (G.clusterRep (sureConfig p) y)
  rw [hsize, Fintype.sum_sum_type] at hu
  refine le_trans (le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun e _ => ?_)) ?_) hu
  · exact (influence_union_inl_of_card_le_one K hD (fun _ => 1 / 2) _ _ e).symm
  · exact sum_nonneg fun _ _ => influence_nonneg (fun _ => by norm_num)
      ((K.union D).isUpperSet_setOf_conn _ _).monotone_indicator_one _

/-- A relabelling preserving incidences preserves the influence of each edge on a connection. -/
theorem Network.influence_relabel {V V' E E' : Type*} [Fintype E] [DecidableEq E] [Fintype E']
    [DecidableEq E'] {G : Network V E} {G' : Network V' E'} (f : V ≃ V') (g : E ≃ E')
    (h : ∀ e v, f v ∈ G'.members (g e) ↔ v ∈ G.members e) (p : E' → ℝ) (x y : V) (e : E) :
    influence p ({ω | G'.conn ω (f x) (f y)}.indicator 1) (g e) =
      influence (p ∘ g) ({ω | G.conn ω x y}.indicator 1) e := by
  rw [← influence_comp_equiv g p]
  congr 1
  funext ω
  have hω := Network.conn_relabel f g h (ω ∘ g.symm) x y
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at hω
  classical
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr hω rfl rfl

/-- The norm estimate for a fair subset of a bond network on arbitrary finite types. The
remaining edges may have arbitrary biases. -/
theorem FairInfluenceBound.sum_influence_rpow_le_of_finite {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ : γ < 1)
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) (x y : V) :
    (∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ^ (1 / (1 - γ))) ^ (1 - γ) ≤
      2 * max (bernProb p {ω | G.conn ω x y}) (1 - bernProb p {ω | G.conn ω x y}) := by
  let : Fintype V := Fintype.ofFinite V
  let f := Fintype.equivFin V
  let g := Fintype.equivFin E
  let H := (G.map f).comp g.symm
  have hH : H.IsBond := Network.isBond_comp (Network.isBond_map hG f) g.symm
  have hmem (e v) : f.symm v ∈ G.members (g.symm e) ↔ v ∈ H.members e := by
    simp only [H, Network.members_comp, Network.members_map, mem_image, ← f.eq_symm_apply,
      exists_eq_right]
  have hS' : ∀ i ∈ S.map g.toEmbedding, (p ∘ g.symm) i = 1 / 2 :=
    fun i hi => hS _ (mem_map_equiv.mp hi)
  have h := hM.sum_influence_rpow_le hγ hH (p := p ∘ g.symm) (fun i => hp _) hS' (f x) (f y)
  simpa only [sum_map, ← Network.influence_relabel f.symm g.symm hmem p,
    ← Network.bernProb_conn_relabel f.symm g.symm hmem p, Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply] using h

/-- Any power bound of exponent `0 ≤ γ < 1` gives the same bound with prefactor two. -/
theorem FairInfluenceBound.with_two {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    FairInfluenceBound fun m => 2 * (m : ℝ) ^ γ := by
  apply FairInfluenceBound.of_fair
  intro V E _ _ _ _ G hG _ x y
  have hp : IsBias (fun _ : E => 1 / 2) := fun _ => by norm_num
  have h := hM.sum_influence_le_mul_rpow hγ₀ hγ₁ hG hp (S := univ) (fun _ _ => rfl) x y
  rw [card_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
    (max_le (bernProb_le_one hp _) (sub_le_self _ (bernProb_nonneg hp _)))) (by positivity))

/-- The bond influence exponent is the infimum of the exponents admitting a finite prefactor. -/
noncomputable def bondInfluenceExponent : ℝ :=
  sInf {γ | ∃ C : ℝ, FairInfluenceBound fun m => C * (m : ℝ) ^ γ}

/-- Unfolding of `bondInfluenceExponent`. -/
theorem bondInfluenceExponent_def :
    bondInfluenceExponent = sInf {γ | ∃ C : ℝ, FairInfluenceBound fun m => C * (m : ℝ) ^ γ} :=
  rfl

/-- The lower-bound construction and any admissible power bound bracket the bond exponent. -/
theorem bondInfluenceExponent_mem_Icc_of_bound {C γ : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ γ) :
    bondInfluenceExponent ∈ Set.Icc (851 / 2500 : ℝ) γ := by
  rw [bondInfluenceExponent_def]
  exact ⟨le_csInf ⟨γ, C, hM⟩ fun _ ⟨_, h⟩ => h.le_exponent,
    csInf_le ⟨851 / 2500, fun _ ⟨_, h⟩ => h.le_exponent⟩ ⟨C, hM⟩⟩

/-- At exponent `499 / 1000` the fair-edge influences have a bound in the norm of order
`1000 / 501`, independent of the prefactor in the power bound. -/
theorem FairInfluenceBound.sum_influence_rpow_le_two_mul_max {C : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ (499 / 1000 : ℝ))
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) (x y : V) :
    (∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ^ (1000 / 501 : ℝ)) ^
        (501 / 1000 : ℝ) ≤
      2 * max (bernProb p {ω | G.conn ω x y}) (1 - bernProb p {ω | G.conn ω x y}) := by
  simpa only [show (1 : ℝ) - 499 / 1000 = 501 / 1000 by norm_num,
    show (1 : ℝ) / (501 / 1000) = 1000 / 501 by norm_num] using
    hM.sum_influence_rpow_le_of_finite (by norm_num) hG hp hS x y

/-- A bond influence bound of exponent `499 / 1000` gives a power rate for the four-point
covariance throughout the closed bond law space. -/
theorem fourPointPowerRate_of_bound {C : ℝ}
    (hM : FairInfluenceBound fun m => C * (m : ℝ) ^ (499 / 1000 : ℝ)) :
    ∀ μ ∈ bondClosure (Fin 4), 0 ≤ fourCov μ ∧ fourCov μ ≤ 1018 * crossProb μ ^ (1 / 1001 : ℝ) := by
  intro μ hμ
  refine ⟨fourCov_nonneg_of_mem_bondClosure hμ, ?_⟩
  have h := fourCov_le_rpow_of_fairInfluenceBound (by norm_num) (by norm_num)
    (hM.with_two (by norm_num) (by norm_num)) hμ
  norm_num at h ⊢
  exact h

open Influence.BondExponent

/-- The bond clock supplies a power bound with a finite prefactor. -/
private theorem fairInfluenceBound_of_clock :
    FairInfluenceBound fun m => Real.exp 58 * (m : ℝ) ^ (499 / 1000 : ℝ) :=
  FairInfluenceBound.of_fair fun hG _ x y =>
    sum_influence_le_of_fair crossingRateSecondMomentZero hG x y

/-- **Power bound for fair bonds.** Substitution removes the clock prefactor. -/
theorem fairInfluenceBound_two_bond :
    FairInfluenceBound fun m => 2 * (m : ℝ) ^ (499 / 1000 : ℝ) :=
  fairInfluenceBound_of_clock.with_two (by norm_num) (by norm_num)

/-- **Bond connection norm bound.** The other edges may have arbitrary biases. The estimate
holds for independently chosen universes of vertices and edges. -/
theorem Network.IsBond.sum_influence_rpow_le_two_mul_max {V : Type u} {E : Type v} [Finite V]
    [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    {S : Finset E} (hS : ∀ e ∈ S, p e = 1 / 2) (x y : V) :
    (∑ e ∈ S, influence p ({ω | G.conn ω x y}.indicator 1) e ^ (1000 / 501 : ℝ)) ^
        (501 / 1000 : ℝ) ≤
      2 * max (bernProb p {ω | G.conn ω x y}) (1 - bernProb p {ω | G.conn ω x y}) :=
  fairInfluenceBound_of_clock.sum_influence_rpow_le_two_mul_max hG hp hS x y

/-- **Four-point power rate** on the closure of the laws of finite bond networks. -/
theorem fourCov_le_mul_rpow_of_mem_bondClosure {μ : Setoid (Fin 4) → ℝ}
    (hμ : μ ∈ bondClosure (Fin 4)) :
    0 ≤ fourCov μ ∧ fourCov μ ≤ 1018 * crossProb μ ^ (1 / 1001 : ℝ) :=
  fourPointPowerRate_of_bound fairInfluenceBound_of_clock μ hμ

/-- The best possible bond exponent lies between the construction and the clock estimate. -/
theorem bondInfluenceExponent_mem_Icc :
    bondInfluenceExponent ∈ Set.Icc (851 / 2500 : ℝ) (499 / 1000) :=
  bondInfluenceExponent_mem_Icc_of_bound fairInfluenceBound_of_clock

end Percolation
