/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Push-forward of mass vectors

Mathlib-only tool. Outline: `GUIDE.md` §12.

A mass vector on a finite type `α` is a function `μ : α → ℝ`, with no condition on signs or total
mass. Its push-forward `pushMass g μ` along `g : α → β` gives `b` the total mass of the fibre
`g ⁻¹' {b}`. If `μ` is the law of a random variable `X`, then `pushMass g μ` is the law of `g X`.

* `sum_pushMass_mul`: the mean of `φ` under `pushMass g μ` is the mean of `φ ∘ g` under `μ`.
* The push-forward is functorial (`pushMass_id`, `pushMass_pushMass`) and continuous in `μ`
  (`continuous_pushMass`). Along a bijection it is the precomposition with the inverse
  (`pushMass_equiv`).
* `sum_mem_pushMass`: the mass of a set under `pushMass g μ` is the mass of its preimage.

The target `β` need not be finite. For a finite target Mathlib has the linear map
`FunOnFinite.map`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {α β γ : Type*} [Fintype α] [DecidableEq β]

/-- The push-forward of a mass vector along a map of finite types: the mass of `b` is the total
mass of its fibre. -/
def pushMass (g : α → β) (μ : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ univ.filter (fun a => g a = b), μ a

/-- Unfolding of `pushMass`. -/
theorem pushMass_apply (g : α → β) (μ : α → ℝ) (b : β) :
    pushMass g μ b = ∑ a ∈ univ.filter (fun a => g a = b), μ a :=
  rfl

/-- The mass of `b` under the push-forward, as a sum over the whole type. -/
theorem pushMass_eq_sum_ite (g : α → β) (μ : α → ℝ) (b : β) :
    pushMass g μ b = ∑ a, if g a = b then μ a else 0 :=
  sum_filter _ _

/-- The push-forward is continuous in the mass vector. -/
theorem continuous_pushMass (g : α → β) : Continuous (pushMass g) :=
  continuous_pi fun _ => continuous_finsetSum _ fun a _ => continuous_apply a

/-- Push-forwards are additive. -/
theorem pushMass_add (g : α → β) (μ μ' : α → ℝ) :
    pushMass g (fun a => μ a + μ' a) = fun b => pushMass g μ b + pushMass g μ' b :=
  funext fun _ => sum_add_distrib

/-- The push-forward along a constant map puts the total mass on one point. -/
theorem pushMass_const (b : β) (μ : α → ℝ) :
    pushMass (fun _ => b) μ = Pi.single b (∑ a, μ a) := by
  funext v
  rw [pushMass_eq_sum_ite, Pi.single_apply]
  by_cases h : b = v
  · simp [h]
  · simp [h, Ne.symm h]

/-- The mass of a set under a push-forward is the mass of its preimage. -/
theorem sum_mem_pushMass (g : α → β) (μ : α → ℝ) (U : Finset β) :
    ∑ b ∈ U, pushMass g μ b = ∑ a with g a ∈ U, μ a := by
  simp only [pushMass_eq_sum_ite]
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun a _ => sum_ite_eq U (g a) fun _ => μ a

omit [Fintype α] in
/-- A vector vanishing off `S` is the push-forward of its restriction along the inclusion. -/
theorem pushMass_subtype_val (S : Finset β) {v : β → ℝ} (hv : ∀ b ∉ S, v b = 0) :
    pushMass (Subtype.val : S → β) (fun b : S => v b) = v := by
  funext b
  rw [pushMass, sum_filter, sum_coe_sort S fun a => if a = b then v a else 0, sum_ite_eq']
  split_ifs with hb
  · rfl
  · exact (hv b hb).symm

/-- **Change of variables.** The mean of `φ` under the push-forward is the mean of `φ ∘ g`. -/
theorem sum_pushMass_mul [Fintype β] (g : α → β) (μ : α → ℝ) (φ : β → ℝ) :
    ∑ b, pushMass g μ b * φ b = ∑ a, μ a * φ (g a) := by
  simp only [pushMass, sum_mul]
  rw [← sum_fiberwise univ g fun a => μ a * φ (g a)]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]

/-- The push-forward keeps the total mass. -/
theorem sum_pushMass [Fintype β] (g : α → β) (μ : α → ℝ) : ∑ b, pushMass g μ b = ∑ a, μ a :=
  sum_fiberwise univ g μ

/-- The push-forward along the identity is the identity. -/
@[simp]
theorem pushMass_id [DecidableEq α] (μ : α → ℝ) : pushMass id μ = μ :=
  funext fun b => by simp [pushMass, filter_eq']

/-- Push-forwards compose. -/
theorem pushMass_pushMass [Fintype β] [DecidableEq γ] (g : β → γ) (h : α → β) (μ : α → ℝ) :
    pushMass g (pushMass h μ) = pushMass (g ∘ h) μ := by
  funext c
  simp only [pushMass]
  rw [sum_fiberwise_eq_sum_filter]
  simp

/-- The push-forward along a bijection is the precomposition with its inverse. -/
theorem pushMass_equiv (e : α ≃ β) (μ : α → ℝ) : pushMass e μ = μ ∘ e.symm := by
  funext b
  have hf : univ.filter (fun a => e a = b) = {e.symm b} := by
    ext a
    simp [Equiv.eq_symm_apply]
  rw [pushMass, hf, sum_singleton, Function.comp_apply]

end BernoulliCube
