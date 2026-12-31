/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Biases
public import BernoulliCube.Jensen
public import BernoulliCube.Pinned
public import Percolation.FourPoint.Defs

/-!
# The fair restriction of influences

Outline: `GUIDE.md` §9.7.

Let `p` be a vector of biases. Independently for every coordinate `i`, make it fair with
probability `2 min (pᵢ, 1 - pᵢ)` (`fairProb`), and otherwise give it its likelier value, `1` if
`pᵢ > 1 / 2` and `0` if not: the pattern `σ` of fair coordinates gives the biases `fairBias p σ`.
The mean of `fairBias p σ i` is `p i`, an expectation is multilinear in the biases
(`BernoulliCube.bernExp_bernExp_bias`), and the influence of `i` does not depend on the bias of `i`
(`BernoulliCube.influence_update_bias`). Hence:

* `sum_fairProb_mul_influence`: `∑ᵢ 2 min (pᵢ, 1 - pᵢ) Iᵢ(p) = E_σ[∑_{i fair} Iᵢ(fairBias p σ)]`,
  for every function on the cube and every real vector `p`.
* `sum_two_mul_min_mul_influence_le_of_concaveOn`: let `M` be concave on `[0, ∞)`, and for a
  function `f` let the influences of the fair coordinates sum to at most `M m` whenever `m`
  coordinates are fair and the others are pinned to `0` or `1`. Then `∑ᵢ 2 min (pᵢ, 1 - pᵢ) Iᵢ ≤ M
  (∑ᵢ 2 min (pᵢ, 1 - pᵢ))` for all biases, by Jensen's inequality for the number of the fair
  coordinates. For values in `[0, 1]`, `M m = √m` is allowed.
* `FairInfluenceBound.sum_influence_le`: the bound `FairInfluenceBound M` for bond networks on any
  finite types of vertices and edges.
* `FairInfluenceBound.sum_min_mul_influence_le`: in a bond network with at most `m` random edges,
  `∑ₑ min (pₑ, 1 - pₑ) Iₑ ≤ M m / 2` for the influences on the connection of two vertices.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

/-! ### Fair patterns -/

section Fair

variable {ι : Type*}

/-- The probability `2 min (pᵢ, 1 - pᵢ)` that the coordinate `i` is made fair. -/
noncomputable def fairProb (p : ι → ℝ) (i : ι) : ℝ :=
  2 * min (p i) (1 - p i)

/-- Unfolding of `fairProb`. -/
theorem fairProb_apply (p : ι → ℝ) (i : ι) : fairProb p i = 2 * min (p i) (1 - p i) :=
  rfl

/-- The biases after the pattern `σ`: `1 / 2` on the coordinates made fair, and on the others the
likelier value, `1` if `pᵢ > 1 / 2` and `0` if not. -/
noncomputable def fairBias (p : ι → ℝ) (σ : ι → Bool) (i : ι) : ℝ :=
  if σ i then 1 / 2 else if 1 / 2 < p i then 1 else 0

/-- Unfolding of `fairBias`. -/
theorem fairBias_apply (p : ι → ℝ) (σ : ι → Bool) (i : ι) :
    fairBias p σ i = if σ i then 1 / 2 else if 1 / 2 < p i then 1 else 0 :=
  rfl

/-- A coordinate made fair has bias `1 / 2`. -/
@[simp]
theorem fairBias_of_true {p : ι → ℝ} {σ : ι → Bool} {i : ι} (h : σ i = true) :
    fairBias p σ i = 1 / 2 := by
  simp [fairBias, h]

/-- The probabilities of being made fair lie in `[0, 1]`. -/
theorem isBias_fairProb {p : ι → ℝ} (hp : IsBias p) : IsBias (fairProb p) := fun i => by
  obtain ⟨h0, h1⟩ := hp i
  have hl : 0 ≤ min (p i) (1 - p i) := le_min h0 (by linarith)
  have hr1 := min_le_left (p i) (1 - p i)
  have hr2 := min_le_right (p i) (1 - p i)
  constructor <;> unfold fairProb <;> linarith

/-- The biases after a pattern are `0`, `1 / 2` or `1`. -/
theorem fairBias_eq {p : ι → ℝ} (σ : ι → Bool) (i : ι) :
    fairBias p σ i = 0 ∨ fairBias p σ i = 1 / 2 ∨ fairBias p σ i = 1 := by
  unfold fairBias
  split_ifs <;> simp

/-- The biases after a pattern lie in `[0, 1]`. -/
theorem isBias_fairBias (p : ι → ℝ) (σ : ι → Bool) : IsBias (fairBias p σ) := fun i => by
  rcases fairBias_eq (p := p) σ i with h | h | h <;> rw [h] <;> norm_num

/-- **The mean bias** of a coordinate after a random pattern is its original bias. -/
theorem fairProb_mul_add (p : ι → ℝ) (i : ι) :
    fairProb p i * fairBias p (fun _ => true) i +
      (1 - fairProb p i) * fairBias p (fun _ => false) i = p i := by
  unfold fairProb fairBias
  by_cases h : 1 / 2 < p i
  · rw [min_eq_right (by linarith)]
    simp only [h, ite_true, Bool.false_eq_true, ite_false]
    ring
  · rw [min_eq_left (by linarith [not_lt.1 h])]
    simp only [h, ite_true, Bool.false_eq_true, ite_false]
    ring

/-- A coordinate that can be made fair is random. -/
theorem mem_randomEdges_of_fairProb_ne_zero [Fintype ι] {p : ι → ℝ} {i : ι}
    (h : fairProb p i ≠ 0) : i ∈ randomEdges p := by
  rw [mem_randomEdges]
  refine ⟨fun h0 => h ?_, fun h1 => h ?_⟩
  · simp [fairProb, h0]
  · simp [fairProb, h1]

/-- The random coordinates after a pattern are those made fair. -/
theorem randomEdges_fairBias [Fintype ι] (p : ι → ℝ) (σ : ι → Bool) :
    randomEdges (fairBias p σ) = ({i | σ i = true} : Finset ι) := by
  ext i
  rw [mem_randomEdges]
  cases h : σ i <;> simp [fairBias, h]

end Fair

/-! ### The fair restriction -/

section Restriction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The influence of `i` at the biases of a pattern does not read the pattern at `i`. -/
theorem dependsOn_influence_fairBias (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    DependsOn (fun σ => influence (fairBias p σ) f i) ({i}ᶜ : Set ι) := by
  intro σ τ h
  have hfun : fairBias p σ = Function.update (fairBias p τ) i (fairBias p σ i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, fairBias_apply, fairBias_apply,
        h j (Set.mem_compl_singleton_iff.2 hj)]
  change influence (fairBias p σ) f i = influence (fairBias p τ) f i
  rw [hfun, influence_update_bias]

/-- The mean influence of `i` at the biases of a random pattern is its influence at `p`. -/
theorem bernExp_influence_fairBias (p : ι → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    bernExp (fairProb p) (fun σ => influence (fairBias p σ) f i) = influence p f i := by
  have h := bernExp_bernExp_bias (fairProb p) (fun j b => fairBias p (fun _ => b) j)
    (coordDeriv f i)
  simp only [fairProb_mul_add] at h
  exact h

/-- **Fair restriction.** Make each coordinate `i` fair with probability `2 min (pᵢ, 1 - pᵢ)`,
independently, and give it its likelier value otherwise. The influences weighted by
`2 min (pᵢ, 1 - pᵢ)` sum to the mean of the sum of the influences of the fair coordinates, at the
biases of the pattern. This holds for every function and every real vector `p`. -/
theorem sum_fairProb_mul_influence (p : ι → ℝ) (f : (ι → Bool) → ℝ) :
    ∑ i, fairProb p i * influence p f i =
      bernExp (fairProb p) fun σ => ∑ i with σ i = true, influence (fairBias p σ) f i := by
  have hbit : ∀ i, DependsOn (fun σ : ι → Bool => bitInd (σ i)) ({i} : Set ι) :=
    fun i σ τ h => congrArg bitInd (h i (Set.mem_singleton i))
  have key : ∀ i, bernExp (fairProb p) (fun σ => bitInd (σ i) * influence (fairBias p σ) f i) =
      fairProb p i * influence p f i := fun i => by
    rw [bernExp_mul_of_dependsOn _ disjoint_compl_right (hbit i)
      (dependsOn_influence_fairBias p f i), bernExp_bit, bernExp_influence_fairBias]
  have hsum : ∀ σ : ι → Bool, ∑ i with σ i = true, influence (fairBias p σ) f i =
      ∑ i, bitInd (σ i) * influence (fairBias p σ) f i := fun σ => by
    simp only [sum_filter, bitInd, ite_mul, one_mul, zero_mul]
  simp only [hsum, bernExp_finset_sum, key]

/-- **Fair restriction of a bound**: if for every pattern `σ` that makes only random coordinates
fair the influences of the random coordinates at the biases `fairBias p σ` sum to at most `M`, then
`∑ᵢ min (pᵢ, 1 - pᵢ) Iᵢ(p) ≤ M / 2`. -/
theorem sum_min_mul_influence_le_of_forall_fairBias {p : ι → ℝ} (hp : IsBias p)
    (f : (ι → Bool) → ℝ) {M : ℝ}
    (h : ∀ σ : ι → Bool, (∀ i, σ i = true → i ∈ randomEdges p) →
      ∑ i ∈ randomEdges (fairBias p σ), influence (fairBias p σ) f i ≤ M) :
    ∑ i, min (p i) (1 - p i) * influence p f i ≤ M / 2 := by
  -- a pattern of positive weight makes only random coordinates fair
  have h2 := bernExp_le_of_bernWeight_ne_zero (isBias_fairProb hp)
    (f := fun σ => ∑ i with σ i = true, influence (fairBias p σ) f i) (c := M) fun σ hσ =>
      randomEdges_fairBias p σ ▸ h σ fun i hi => mem_randomEdges_of_fairProb_ne_zero fun h0 =>
        hσ (prod_eq_zero (mem_univ i) (by simp [hi, h0]))
  rw [← sum_fairProb_mul_influence] at h2
  simp only [fairProb_apply, mul_assoc, ← mul_sum] at h2
  linarith

/-- **From fair coins to all coins.** Let `M` be concave on `[0, ∞)`. If the influences of the fair
bits on `f` sum to at most `M m` whenever `m` bits are fair and all others are pinned to `0` or `1`,
then for all biases `∑ᵢ 2 min (pᵢ, 1 - pᵢ) Iᵢ(f) ≤ M (∑ᵢ 2 min (pᵢ, 1 - pᵢ))`. -/
theorem sum_two_mul_min_mul_influence_le_of_concaveOn {p : ι → ℝ} (hp : IsBias p)
    (f : (ι → Bool) → ℝ) {M : ℝ → ℝ} (hM : ConcaveOn ℝ (Set.Ici 0) M)
    (h : ∀ q : ι → ℝ, (∀ i, q i = 0 ∨ q i = 1 / 2 ∨ q i = 1) →
      ∑ i with q i = 1 / 2, influence q f i ≤ M #{i | q i = 1 / 2}) :
    ∑ i, 2 * min (p i) (1 - p i) * influence p f i ≤ M (∑ i, 2 * min (p i) (1 - p i)) := by
  -- the fair bits of a pattern
  have hσ : ∀ σ : ι → Bool, ({i | fairBias p σ i = 1 / 2} : Finset ι) =
      ({i | σ i = true} : Finset ι) := fun σ => filter_congr fun i _ => by
    refine ⟨fun h' => ?_, fun h' => fairBias_of_true h'⟩
    by_contra h0
    rw [fairBias_apply, ite_eq_right h0] at h'
    split_ifs at h' <;> norm_num at h'
  have hmean := bernExp_mono (isBias_fairProb hp) fun σ => h _ (fairBias_eq (p := p) σ)
  simp only [hσ] at hmean
  have hjensen := hM.le_map_bernExp (isBias_fairProb hp)
    (f := fun σ : ι → Bool => (#{i | σ i = true} : ℝ)) fun σ => Set.mem_Ici.2 (Nat.cast_nonneg _)
  have hcard : bernExp (fairProb p) (fun σ : ι → Bool => (#{i | σ i = true} : ℝ)) =
      ∑ i, fairProb p i := by
    have hsum : ∀ σ : ι → Bool, (#{i | σ i = true} : ℝ) = ∑ i, bitInd (σ i) := fun σ => by
      simp [bitInd, sum_boole]
    simp only [hsum, bernExp_finset_sum, bernExp_bit]
  rw [hcard] at hjensen
  exact (sum_fairProb_mul_influence p f).trans_le (hmean.trans hjensen)

end Restriction

/-! ### Bond networks -/

section Network

/-- **`FairInfluenceBound` on any finite types.** If `FairInfluenceBound M` holds, then in every
bond network on finite types of vertices and edges, with probabilities `0`, `1 / 2` or `1` and at
most `m ≥ 1` random edges, the influences of the random edges on the connection of two vertices
sum to at most `M m`. -/
theorem FairInfluenceBound.sum_influence_le {M : ℕ → ℝ} (hM : FairInfluenceBound M)
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : ∀ e, p e = 0 ∨ p e = 1 / 2 ∨ p e = 1) (x y : V) {m : ℕ} (hm : 1 ≤ m)
    (hcard : (randomEdges p).card ≤ m) :
    ∑ e ∈ randomEdges p, influence p ({ω | G.conn ω x y}.indicator 1) e ≤ M m := by
  let : Fintype V := Fintype.ofFinite V
  set eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  set eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  set G' : Network (Fin (Fintype.card V)) (Fin (Fintype.card E)) := (G.map eV).comp eE.symm
    with hG'def
  set p' : Fin (Fintype.card E) → ℝ := fun b => p (eE.symm b) with hp'def
  set A : (E → Bool) → ℝ := {ω | G.conn ω x y}.indicator 1 with hAdef
  set A' : (Fin (Fintype.card E) → Bool) → ℝ :=
    {ω | G'.conn ω (eV x) (eV y)}.indicator 1 with hA'def
  have hG' : G'.IsBond := Network.isBond_comp (Network.isBond_map hG eV) eE.symm
  have hp' : ∀ b, p' b = 0 ∨ p' b = 1 / 2 ∨ p' b = 1 := fun b => hp (eE.symm b)
  -- the connection of the image network is the connection of `G`
  have hconn : ∀ ω' : Fin (Fintype.card E) → Bool,
      G'.conn ω' (eV x) (eV y) ↔ G.conn (ω' ∘ eE) x y := by
    intro ω'
    have h1 : G'.conn ω' = (G.conn (ω' ∘ eE)).map eV := by
      have h := (G.map eV).conn_comp eE.symm (ω' ∘ eE)
      rw [show (ω' ∘ eE) ∘ eE.symm = ω' from by ext i; simp, Network.conn_map] at h
      exact h
    rw [h1, Setoid.map_equiv_eq_comap_symm, Setoid.comap_rel]
    simp only [Equiv.symm_apply_apply]
  have hA2 : A' = fun y => A (fun i => y (eE.symm.symm i)) :=
    funext fun ω' => by simp only [hA'def, hAdef, hconn]; rfl
  -- influences and random edges transport along the relabelling
  have hI : ∀ b, influence p' A' b = influence p A (eE.symm b) := fun b => by
    rw [hA2]
    exact influence_comp_equiv eE.symm p A b
  have hset : randomEdges p' = (randomEdges p).map eE.toEmbedding := by
    ext b
    rw [Finset.mem_map_equiv]
    simp [mem_randomEdges, hp'def]
  have hM' := hM (Fintype.card V) (Fintype.card E) G' p' hG' hp' (eV x) (eV y) m hm
    (by rw [hset, card_map]; exact hcard)
  have hre : ∑ b ∈ randomEdges p', influence p' A' b =
      ∑ e ∈ randomEdges p, influence p A e := by
    rw [hset, sum_map]
    exact sum_congr rfl fun a _ => by
      rw [Equiv.coe_toEmbedding, hI, Equiv.symm_apply_apply]
  rw [← hre]
  exact hM'

/-- **Fair restriction in bond networks.** If `FairInfluenceBound M` holds, then in every bond
network with at most `m ≥ 1` random edges the influences on the connection of two vertices
satisfy `∑ₑ min (pₑ, 1 - pₑ) Iₑ ≤ M m / 2`, the sum over the random edges. -/
theorem FairInfluenceBound.sum_min_mul_influence_le {M : ℕ → ℝ} (hM : FairInfluenceBound M)
    {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} (hG : G.IsBond)
    {p : E → ℝ} (hp : IsBias p) (x y : V) {m : ℕ} (hm : 1 ≤ m)
    (hcard : (randomEdges p).card ≤ m) :
    ∑ e ∈ randomEdges p, min (p e) (1 - p e) * influence p ({ω | G.conn ω x y}.indicator 1) e ≤
      M m / 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => mul_nonneg
    (le_min (hp e).1 (sub_nonneg.2 (hp e).2)) (influence_nonneg hp
      (G.isUpperSet_setOf_conn x y).monotone_indicator_one e)).trans
    (sum_min_mul_influence_le_of_forall_fairBias hp _ fun σ hσ =>
      hM.sum_influence_le hG (fairBias_eq σ) x y hm (le_trans (card_le_card ?_) hcard))
  rw [randomEdges_fairBias]
  exact fun i hi => hσ i (mem_filter.1 hi).2

end Network

end Percolation
