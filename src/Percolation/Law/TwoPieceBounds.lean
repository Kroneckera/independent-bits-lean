/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Network.SplitEdges
public import Percolation.Law.TwoPiece

/-!
# Two-piece bounds for separated pairs

The exact two-piece identities give necessary inequalities for edge-separated networks.
See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {V E T : Type*}

/-! ### Two-piece inequality `(2)` and weak-side bound `(3)` -/

/-- **Two-piece inequality**: if a finite network splits into edge sets `S` and
`Sᶜ` sharing no vertex outside `{t x, t y}`, with `t i` touching no edge of `Sᶜ` and `t z`
touching no edge of `S` (and `t x, t y, t i, t z` pairwise distinct), then
`(1 - P_{xy}^2) * X^x_{iz} ≤ X^x_{iy} * X^x_{zy}` (where `X^x_{ab} = twoAnchorY μ x a b`). -/
theorem twoPiece_split_ineq [Finite V] [Fintype E] [DecidableEq E] [Finite T]
    (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (x y i z : T) (hxy : t x ≠ t y) (hxi : t x ≠ t i) (hxz : t x ≠ t z)
    (hyi : t y ≠ t i) (hyz : t y ≠ t z) (hiz : t i ≠ t z)
    (S : Finset E)
    (hsep : ∀ v : V, v ≠ t x → v ≠ t y →
      ∀ e₁ ∈ S, v ∈ G.members e₁ → ∀ e₂ ∉ S, v ∉ G.members e₂)
    (hi : ∀ e ∉ S, t i ∉ G.members e) (hz : ∀ e ∈ S, t z ∉ G.members e) :
    let μ := G.termLaw t p
    (1 - connProb μ x y ^ 2) * twoAnchorY μ x i z ≤
      twoAnchorY μ x i y * twoAnchorY μ x z y := by
  classical
  intro μ
  let emb : Fin 4 → T := ![x, y, i, z]
  let t4 : Fin 4 → V := t ∘ emb
  have ht4_inj : Function.Injective t4 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp only [t4, emb, Function.comp_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at hab
    all_goals first | rfl | exact absurd hab hxy | exact absurd hab.symm hxy |
      exact absurd hab hxi | exact absurd hab.symm hxi |
      exact absurd hab hxz | exact absurd hab.symm hxz |
      exact absurd hab hyi | exact absurd hab.symm hyi |
      exact absurd hab hyz | exact absurd hab.symm hyz |
      exact absurd hab hiz | exact absurd hab.symm hiz
  have hsep4 : ∀ v : V, v ∉ Set.range t4 →
      ∀ e₁ ∈ S, v ∈ G.members e₁ → ∀ e₂ ∉ S, v ∉ G.members e₂ := fun v hv =>
    hsep v (fun h => hv ⟨0, h.symm⟩) (fun h => hv ⟨1, h.symm⟩)
  let G₁ := G.comp (Subtype.val : {e : E // e ∈ S} → _)
  let G₂ := G.comp (Subtype.val : {e : E // e ∉ S} → _)
  let p₁ : {e : E // e ∈ S} → ℝ := fun e => p e.val
  let p₂ : {e : E // e ∉ S} → ℝ := fun e => p e.val
  have hsplit := termLaw_split_edges G t4 p S hsep4
  have h1_map : G₁.termLaw t4 p₁ = lawMap (![0, 1, 2] : Fin 3 → Fin 4)
      (G₁.termLaw (t4 ∘ ![0, 1, 2]) p₁) :=
    termLaw_eq_lawMap_of_isolated G₁ ht4_inj (by decide) p₁ fun a ha e => by
      have ha3 : a = 3 := by
        fin_cases a
        · exact absurd ⟨0, rfl⟩ ha
        · exact absurd ⟨1, rfl⟩ ha
        · exact absurd ⟨2, rfl⟩ ha
        · rfl
      subst ha3; exact hz e.val e.property
  have h2_map : G₂.termLaw t4 p₂ = lawMap (![0, 1, 3] : Fin 3 → Fin 4)
      (G₂.termLaw (t4 ∘ ![0, 1, 3]) p₂) :=
    termLaw_eq_lawMap_of_isolated G₂ ht4_inj (by decide) p₂ fun a ha e => by
      have ha2 : a = 2 := by
        fin_cases a
        · exact absurd ⟨0, rfl⟩ ha
        · exact absurd ⟨1, rfl⟩ ha
        · rfl
        · exact absurd ⟨2, rfl⟩ ha
      subst ha2; exact hi e.val e.property
  set ν := G.termLaw t4 p
  have hν_eq : ν = lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) (G₁.termLaw (t4 ∘ ![0, 1, 2]) p₁))
      (lawMap (![0, 1, 3] : Fin 3 → Fin 4) (G₂.termLaw (t4 ∘ ![0, 1, 3]) p₂)) := by
    rw [hsplit]
    exact congrArg₂ lawJoin h1_map h2_map
  have h2p := (twoAnchor_twoPiece_eq (G₁.sum_termLaw_eq_one (t4 ∘ ![0, 1, 2]) p₁)
    (G₂.sum_termLaw_eq_one (t4 ∘ ![0, 1, 3]) p₂)).2.2
  rw [← hν_eq] at h2p
  have hν_hyp := subset_closure (hyperLaws_subset_finiteImageLaws _ (G.termLaw_mem_hyperLaws t4 hp))
  have hU_nn (k : Fin 4) : 0 ≤ twoAnchorU ν 1 0 k := twoAnchorU_nonneg hν_hyp 1 0 k
  have hineq_ν : (1 - connProb ν 1 0 ^ 2) * twoAnchorY ν 0 2 3 ≤
      twoAnchorX ν 1 0 2 * twoAnchorX ν 1 0 3 := by
    have hprod := mul_nonneg (hU_nn 2) (hU_nn 3)
    linarith only [h2p, hprod]
  have hcomap : ν = lawComap emb μ := (G.lawComap_termLaw emb t p).symm
  have hcp (a b : Fin 4) : connProb ν a b = connProb μ (emb a) (emb b) := by
    rw [hcomap, connProb_def, connProb_def, lawProb_lawComap]; rfl
  simp only [twoAnchorY_def, twoAnchorX_def, hcp, emb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hineq_ν ⊢
  rw [connProb_comm μ y x] at hineq_ν ⊢
  convert hineq_ν using 2 <;> ring

/-- **Weak-side bound**: under the hypotheses of `twoPiece_split_ineq`, if
`P_{xy}, P_{xz}, P_{yz} ≤ 1 / 8`, then `P_{iz} ≤ (P_{ix} + P_{iy}) / 6`. -/
theorem twoPiece_weakSide_bound [Finite V] [Fintype E] [DecidableEq E] [Finite T]
    (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (x y i z : T) (hxy : t x ≠ t y) (hxi : t x ≠ t i) (hxz : t x ≠ t z)
    (hyi : t y ≠ t i) (hyz : t y ≠ t z) (hiz : t i ≠ t z)
    (S : Finset E)
    (hsep : ∀ v : V, v ≠ t x → v ≠ t y →
      ∀ e₁ ∈ S, v ∈ G.members e₁ → ∀ e₂ ∉ S, v ∉ G.members e₂)
    (hi : ∀ e ∉ S, t i ∉ G.members e) (hz : ∀ e ∈ S, t z ∉ G.members e)
    (hPxy : connProb (G.termLaw t p) x y ≤ 1 / 8)
    (hPxz : connProb (G.termLaw t p) x z ≤ 1 / 8)
    (hPyz : connProb (G.termLaw t p) y z ≤ 1 / 8) :
    connProb (G.termLaw t p) i z ≤
      (connProb (G.termLaw t p) i x + connProb (G.termLaw t p) i y) / 6 := by
  set μ := G.termLaw t p
  have h2 := twoPiece_split_ineq G t hp x y i z hxy hxi hxz hyi hyz hiz S hsep hi hz
  change (1 - connProb μ x y ^ 2) * twoAnchorY μ x i z ≤
    twoAnchorY μ x i y * twoAnchorY μ x z y at h2
  have hμ_fi := subset_closure (hyperLaws_subset_finiteImageLaws _ (G.termLaw_mem_hyperLaws t hp))
  have hnn := PosetLaws.Laws.nonneg_of_mem_closure hμ_fi
  have hXiy_nn : 0 ≤ twoAnchorY μ x i y := twoAnchorY_nonneg hμ_fi x i y
  have hXzy_nn : 0 ≤ twoAnchorY μ x z y := twoAnchorY_nonneg hμ_fi x z y
  have hXiy_le : twoAnchorY μ x i y ≤ connProb μ i y := by
    rw [twoAnchorY_def]
    have : 0 ≤ connProb μ i x * connProb μ y x :=
      mul_nonneg (lawProb_nonneg hnn _) (lawProb_nonneg hnn _)
    linarith
  have hXzy_le : twoAnchorY μ x z y ≤ 1 / 8 := by
    rw [twoAnchorY_def]
    have h1 : connProb μ z y ≤ 1 / 8 := by rwa [connProb_comm]
    have h2' : 0 ≤ connProb μ z x * connProb μ y x :=
      mul_nonneg (lawProb_nonneg hnn _) (lawProb_nonneg hnn _)
    linarith
  have hprod_le : twoAnchorY μ x i y * twoAnchorY μ x z y ≤ connProb μ i y * (1 / 8) :=
    mul_le_mul hXiy_le hXzy_le hXzy_nn (lawProb_nonneg hnn _)
  have h1t2 : (63 / 64 : ℝ) ≤ 1 - connProb μ x y ^ 2 := by
    have : 0 ≤ connProb μ x y := lawProb_nonneg hnn _
    nlinarith
  have hY_nn : 0 ≤ twoAnchorY μ x i z := twoAnchorY_nonneg hμ_fi x i z
  have hY_le : (63 / 64 : ℝ) * twoAnchorY μ x i z ≤ connProb μ i y * (1 / 8) :=
    (mul_le_mul_of_nonneg_right h1t2 hY_nn).trans (h2.trans hprod_le)
  rw [twoAnchorY_def] at hY_le
  have hPix_nn : 0 ≤ connProb μ i x := lawProb_nonneg hnn _
  have hPiy_nn : 0 ≤ connProb μ i y := lawProb_nonneg hnn _
  have hPzx_le : connProb μ z x ≤ 1 / 8 := by rwa [connProb_comm]
  have hmul : connProb μ i x * connProb μ z x ≤ connProb μ i x * (1 / 8) :=
    mul_le_mul_of_nonneg_left hPzx_le hPix_nn
  nlinarith


end Percolation
