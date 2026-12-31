/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import Percolation.ThreePoint.Laws.PathLaw

/-!
# Replacing two adjacent edges by a law on three terminals

Outline: `GUIDE.md` §7.8. Source: the closure gap for three terminals, Proof §2.

Let `e = {v, x}` and `e' = {v, y}` be two edges of a network. Replace them by a network with the
terminals `v`, `x`, `y`: the new law of the terminal partition depends on the replacing network
only through its law `μ` on three terminals, and it is linear in `μ`.

* `edgePairLaw α β` is the law of the two independent edges `{0, 1}` and `{0, 2}` of probabilities
  `α` and `β`. A law `γ` of three terminals is `edgePairLaw α β + κ • edgePairCov +
  η • edgePairDefect`, where `α`, `β` are the probabilities that `0` is joined to `1` and to `2`,
  `κ` is their covariance, and `η` is the probability that `1` and `2` are joined without `0`
  (`eq_edgePairLaw_add_smul`, formula (1) of the source).
* `lawGlue ρ ι t` is the linear map `μ ↦ lawComap t (lawJoin ρ (lawMap ι μ))`: glue a law `μ` on
  the vertices `ι` into a law `ρ` on all vertices, and read off the terminals `t`. It maps laws of
  bond networks to laws of bond networks (`lawGlue_mem_bondLaws`).
* **Replacing two edges** (`termLaw_update_update_eq_lawGlue`): with `ρ` the law of the network
  with `e` and `e'` closed, `lawGlue ρ ![v, x, y] t (edgePairLaw α β)` is the law of the network
  with the probabilities `α` and `β` of `e` and `e'`.
* Thinning a terminal multiplies the probabilities of its connections by the probability of the new
  edge and keeps the others (`connProb_lawThin_left`, `connProb_lawThin_of_ne`); for three terminals
  it multiplies the root covariance (`rootCov_lawThin_one`, `rootCov_lawThin_two`).
-/

@[expose] public section

open BernoulliCube Finset Function
open scoped Percolation.Partitions

namespace Percolation

/-! ### Two edges at a common vertex -/

/-- The law of the two independent edges `{0, 1}` and `{0, 2}` of three terminals, with the
probabilities `α` and `β`. -/
noncomputable def edgePairLaw (α β : ℝ) : Setoid (Fin 3) → ℝ :=
  pathLaw 0 1 2 α β

/-- The mean of `φ` under the law of the two edges. -/
theorem sum_edgePairLaw_mul (α β : ℝ) (φ : Setoid (Fin 3) → ℝ) :
    ∑ π, edgePairLaw α β π * φ π = ∑ a : Bool, ∑ b : Bool,
      (if a then α else 1 - α) * (if b then β else 1 - β) * φ (edgePairPartition a b) := by
  simp only [edgePairLaw, pathLaw, sum_lawJoin_mul, mul_assoc, ← mul_sum, hyperedgeLaw_def,
    sum_coinLaw_mul, edgePairPartition, Fintype.sum_bool, Finset.coe_pair, ite_true,
    Bool.false_eq_true, ite_false]
  ring

section Values

variable (α β : ℝ)

/-- The two edges join all terminals with probability `α β`. -/
@[simp]
theorem edgePairLaw_top : edgePairLaw α β ⊤ = α * β :=
  pathLaw_top (by decide) (by decide) (by decide) α β

/-- Only the first edge is open with probability `α (1 - β)`. -/
@[simp]
theorem edgePairLaw_alone_two : edgePairLaw α β (alone 2) = α * (1 - β) :=
  pathLaw_alone_right (by decide) (by decide) (by decide) α β

/-- Only the second edge is open with probability `(1 - α) β`. -/
@[simp]
theorem edgePairLaw_alone_one : edgePairLaw α β (alone 1) = (1 - α) * β :=
  pathLaw_alone_left (by decide) (by decide) (by decide) α β

/-- The two edges never join `1` and `2` without `0`. -/
@[simp]
theorem edgePairLaw_alone_zero : edgePairLaw α β (alone 0) = 0 :=
  pathLaw_alone_self (by decide) (by decide) α β

/-- Both edges are closed with probability `(1 - α) (1 - β)`. -/
@[simp]
theorem edgePairLaw_bot : edgePairLaw α β ⊥ = (1 - α) * (1 - β) :=
  pathLaw_bot (by decide) (by decide) α β

end Values

/-- The mixed second difference of the law of two edges: `δ_⊤ - δ_{alone 2} - δ_{alone 1} + δ_⊥`.
It is the change of a law when the covariance of the two edges grows by one. -/
noncomputable def edgePairCov : Setoid (Fin 3) → ℝ :=
  edgePairLaw 1 1 - edgePairLaw 1 0 - edgePairLaw 0 1 + edgePairLaw 0 0

/-- The change of a law when `1` and `2` are joined without `0` with one more unit of probability,
taken from the partition `⊥`. -/
noncomputable def edgePairDefect : Setoid (Fin 3) → ℝ :=
  Pi.single (alone 0) 1 - Pi.single ⊥ 1

/-- **Formula (1).** A law of three terminals is the law of two independent edges with the same
connection probabilities of `0`, corrected by the covariance `κ` of the two connections and by
the probability `η` that `1` and `2` are joined without `0`. -/
theorem eq_edgePairLaw_add_smul (γ : Setoid (Fin 3) → ℝ) (hγ : ∑ π, γ π = 1) :
    γ = edgePairLaw (connProb γ 0 1) (connProb γ 0 2) + rootCov γ 0 1 2 • edgePairCov +
      γ (alone 0) • edgePairDefect := by
  rw [sum_setoid_fin_three, Fin.sum_univ_three] at hγ
  have hα : connProb γ 0 1 = γ ⊤ + γ (alone 2) :=
    connProb_fin_three γ (by decide) (by decide) (by decide)
  have hβ : connProb γ 0 2 = γ ⊤ + γ (alone 1) :=
    connProb_fin_three γ (by decide) (by decide) (by decide)
  funext π
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · simp [edgePairCov, edgePairDefect, rootCov_def, hα, hβ, (alone_fin_three_ne_bot 0).symm]
    linarith
  · simp [edgePairCov, edgePairDefect, rootCov_def, hα, hβ, (alone_fin_three_ne_top 0).symm,
      top_ne_bot]
  · fin_cases i <;> simp [edgePairCov, edgePairDefect, rootCov_def, hα, hβ,
      alone_fin_three_ne_bot, alone_fin_three_injective.eq_iff] <;> ring

/-! ### Gluing a law into a network -/

section Glue

variable {V S T : Type*} [Finite V] [Finite S]

/-- Glue the law `μ` on the vertices `ι` into the law `ρ` on all vertices, and read off the
terminals `t`: the linear map `μ ↦ lawComap t (lawJoin ρ (lawMap ι μ))`. -/
noncomputable def lawGlue (ρ : Setoid V → ℝ) (ι : S → V) (t : T → V) :
    (Setoid S → ℝ) →ₗ[ℝ] Setoid T → ℝ where
  toFun μ := lawComap t (lawJoin ρ (lawMap ι μ))
  map_add' μ ν := by
    rw [lawMap_add, lawJoin_add_right, lawComap_add]
  map_smul' c μ := by
    rw [RingHom.id_apply, lawMap_smul, lawJoin_smul_right, lawComap_smul]

/-- Unfolding of `lawGlue`. -/
theorem lawGlue_apply (ρ : Setoid V → ℝ) (ι : S → V) (t : T → V) (μ : Setoid S → ℝ) :
    lawGlue ρ ι t μ = lawComap t (lawJoin ρ (lawMap ι μ)) :=
  rfl

/-- Gluing a law of a bond network into a law of a bond network gives a law of a bond
network. -/
theorem lawGlue_mem_bondLaws [Finite T] {ρ : Setoid V → ℝ} (hρ : ρ ∈ bondLaws V) (ι : S → V)
    (t : T → V) {μ : Setoid S → ℝ} (hμ : μ ∈ bondLaws S) : lawGlue ρ ι t μ ∈ bondLaws T :=
  lawComap_mem_bondLaws t (lawJoin_mem_bondLaws hρ (lawMap_mem_bondLaws ι hμ))

end Glue

/-! ### Replacing two edges -/

namespace Network

variable {V E T : Type*} [DecidableEq V] [DecidableEq E]

/-- The clusters of a network with two edges `{ι 0, ι 1}` and `{ι 0, ι 2}`: the clusters with the
two edges closed, joined with the image of the partition of the two edges. -/
theorem conn_eq_sup_map_edgePairPartition (G : Network V E) {e e' : E} (hee' : e ≠ e')
    (ι : Fin 3 → V) (he : G.members e = {ι 0, ι 1}) (he' : G.members e' = {ι 0, ι 2})
    (ω : E → Bool) :
    G.conn ω = G.conn (update (update ω e false) e' false) ⊔
      (edgePairPartition (ω e) (ω e')).map ι := by
  have h1 := G.conn_eq_sup_ite ω e
  have h2 := G.conn_eq_sup_ite (update ω e false) e'
  rw [update_of_ne hee'.symm] at h2
  rw [h1, h2, map_edgePairPartition, he, he', Finset.coe_pair, Finset.coe_pair, sup_assoc]
  congr 1
  exact sup_comm _ _

variable [Fintype E]

omit [DecidableEq V] in
/-- With the bias `0` at `i`, the coordinate `i` may be closed. -/
private theorem bernExp_update_false_of_eq_zero {p : E → ℝ} {i : E} (hp : p i = 0)
    (f : (E → Bool) → ℝ) : bernExp p (fun ω => f (update ω i false)) = bernExp p f := by
  rw [bernExp_split p f i, hp, zero_mul, zero_add, sub_zero, one_mul]

omit [DecidableEq V] in
/-- Splitting an expectation along two coordinates. -/
private theorem bernExp_split_two (q : E → ℝ) (F : (E → Bool) → ℝ) (e e' : E) :
    bernExp q F = ∑ a : Bool, ∑ b : Bool, (if a then q e else 1 - q e) *
      (if b then q e' else 1 - q e') * bernExp q (fun ω => F (update (update ω e' b) e a)) := by
  rw [bernExp_split q F e, bernExp_split q (fun x => F (update x e true)) e',
    bernExp_split q (fun x => F (update x e false)) e']
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The mean of a function of the clusters of a network with two edges `{ι 0, ι 1}` and
`{ι 0, ι 2}` of probabilities `α` and `β`: the two edges are independent of the rest. -/
theorem bernExp_conn_update_update [Finite V] (G : Network V E) {e e' : E} (hee' : e ≠ e')
    (ι : Fin 3 → V) (he : G.members e = {ι 0, ι 1}) (he' : G.members e' = {ι 0, ι 2})
    (p : E → ℝ) (α β : ℝ) (φ : Setoid V → ℝ) :
    bernExp (update (update p e α) e' β) (fun ω => φ (G.conn ω)) =
      ∑ σ, G.termLaw id (update (update p e 0) e' 0) σ *
        ∑ π, edgePairLaw α β π * φ (σ ⊔ π.map ι) := by
  classical
  set q := update (update p e α) e' β with hq
  set p₀ := update (update p e 0) e' 0 with hp₀
  have hqe : q e = α := by rw [hq, update_of_ne hee', update_self]
  have hqe' : q e' = β := by rw [hq, update_self]
  have hp₀e : p₀ e = 0 := by rw [hp₀, update_of_ne hee', update_self]
  have hp₀e' : p₀ e' = 0 := by rw [hp₀, update_self]
  have key : ∀ a b : Bool, bernExp q (fun ω => φ (G.conn (update (update ω e' b) e a))) =
      ∑ σ, G.termLaw id p₀ σ * φ (σ ⊔ (edgePairPartition a b).map ι) := by
    intro a b
    have hconn : ∀ ω : E → Bool, G.conn (update (update ω e' b) e a) =
        G.conn (update (update ω e false) e' false) ⊔ (edgePairPartition a b).map ι := by
      intro ω
      rw [G.conn_eq_sup_map_edgePairPartition hee' ι he he' (update (update ω e' b) e a),
        update_self, update_of_ne hee'.symm, update_self, update_idem,
        update_comm hee' (f := update ω e' b) false false, update_idem,
        update_comm hee'.symm (f := ω) false false]
    simp only [hconn]
    rw [bernExp_congr_bias (s := {i | i ≠ e ∧ i ≠ e'}) (q := p₀)
      (fun x y hxy => by
        have hxy' : update (update x e false) e' false = update (update y e false) e' false := by
          funext i
          by_cases hie' : i = e'
          · rw [hie', update_self, update_self]
          by_cases hie : i = e
          · rw [update_of_ne hie', update_of_ne hie', hie, update_self, update_self]
          rw [update_of_ne hie', update_of_ne hie', update_of_ne hie, update_of_ne hie]
          exact hxy i ⟨hie, hie'⟩
        simp only [hxy'])
      (fun i ⟨hie, hie'⟩ => by rw [hq, hp₀, update_of_ne hie', update_of_ne hie',
        update_of_ne hie, update_of_ne hie])]
    rw [bernExp_update_false_of_eq_zero hp₀e
      (fun ω => φ (G.conn (update ω e' false) ⊔ (edgePairPartition a b).map ι)),
      bernExp_update_false_of_eq_zero hp₀e'
        (fun ω => φ (G.conn ω ⊔ (edgePairPartition a b).map ι))]
    exact (G.sum_termLaw_mul id p₀ fun σ => φ (σ ⊔ (edgePairPartition a b).map ι)).symm
  rw [bernExp_split_two q _ e e', hqe, hqe']
  simp only [key, sum_edgePairLaw_mul, Finset.mul_sum, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **Replacing two edges.** The law of a network in which the edges `{ι 0, ι 1}` and `{ι 0, ι 2}`
have the probabilities `α` and `β` is the law of the two edges glued into the law of the network
with these edges closed. -/
theorem termLaw_update_update_eq_lawGlue [Finite V] (G : Network V E) (t : T → V)
    (p : E → ℝ) {e e' : E} (hee' : e ≠ e') (ι : Fin 3 → V) (he : G.members e = {ι 0, ι 1})
    (he' : G.members e' = {ι 0, ι 2}) (α β : ℝ) :
    G.termLaw t (update (update p e α) e' β) =
      lawGlue (G.termLaw id (update (update p e 0) e' 0)) ι t (edgePairLaw α β) := by
  classical
  funext π
  set φ : Setoid V → ℝ := fun σ => if σ.comap t = π then 1 else 0 with hφ
  have hL : G.termLaw t (update (update p e α) e' β) π =
      bernExp (update (update p e α) e' β) (fun ω => φ (G.conn ω)) := by
    rw [termLaw_apply, bernProb_def]
    exact bernExp_congr _ fun ω => by simp [hφ, Set.indicator_apply, termPartition]
  have hR : lawGlue (G.termLaw id (update (update p e 0) e' 0)) ι t (edgePairLaw α β) π =
      ∑ σ, G.termLaw id (update (update p e 0) e' 0) σ *
        ∑ π', edgePairLaw α β π' * φ (σ ⊔ π'.map ι) := by
    rw [lawGlue_apply, lawComap_apply]
    have h1 : ∀ L : Setoid V → ℝ, (∑ σ', if σ'.comap t = π then L σ' else 0) =
        ∑ σ', L σ' * φ σ' := fun L =>
      Finset.sum_congr rfl fun σ' _ => by simp [hφ]
    rw [h1, sum_lawJoin_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 := sum_lawMap_mul ι (edgePairLaw α β) (fun τ => φ (σ ⊔ τ))
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [hL, hR, G.bernExp_conn_update_update hee' ι he he' p α β φ]

end Network

/-! ### Thinning a terminal -/

section Thin

variable {T : Type*} [Finite T] (q : ℝ) (μ : Setoid T → ℝ)

/-- For three terminals, thinning `1` multiplies the root covariance at `0` by the probability of
the new edge. -/
theorem rootCov_lawThin_one (μ : Setoid (Fin 3) → ℝ) :
    rootCov (lawThin 1 q μ) 0 1 2 = q * rootCov μ 0 1 2 := by
  have h1 : connProb (lawThin 1 q μ) 0 1 = q * connProb μ 0 1 :=
    connProb_lawThin_right (by decide) q μ
  have h2 : connProb (lawThin 1 q μ) 0 2 = connProb μ 0 2 :=
    connProb_lawThin_of_ne (by decide) (by decide) q μ
  simp only [rootCov_def]
  rw [lawThin_apply_top, h1, h2]
  ring

/-- For three terminals, thinning `2` multiplies the root covariance at `0` by the probability of
the new edge. -/
theorem rootCov_lawThin_two (μ : Setoid (Fin 3) → ℝ) :
    rootCov (lawThin 2 q μ) 0 1 2 = q * rootCov μ 0 1 2 := by
  have h1 : connProb (lawThin 2 q μ) 0 2 = q * connProb μ 0 2 :=
    connProb_lawThin_right (by decide) q μ
  have h2 : connProb (lawThin 2 q μ) 0 1 = connProb μ 0 1 :=
    connProb_lawThin_of_ne (by decide) (by decide) q μ
  simp only [rootCov_def]
  rw [lawThin_apply_top, h1, h2]
  ring

end Thin

end Percolation
