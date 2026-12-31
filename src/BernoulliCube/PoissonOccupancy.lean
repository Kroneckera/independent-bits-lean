/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Rates
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Poissonized occupancy

Throw `N ~ Poisson(Λ)` balls, `Λ = ∑ₐ μₐ`, each independently into cell `a` with probability
`μₐ / Λ`. Then the cells are occupied independently, cell `a` with probability `1 - exp(-μₐ)`:
the occupancy pattern has a Bernoulli product law. See `GUIDE.md`, section 10.

The statement `hasSum_poissonOccupancy` avoids measure theory. For every function `G` of the
occupancy pattern,
  `∑ₙ exp(-Λ)/n! ∑_{π : Fin n → E} (∏ᵢ μ(π i)) G(occupied π) = E G`,
as a `HasSum`, where the expectation is that of the biases `1 - exp(-μₐ)` (`rateBias μ`); no sign
condition on `μ` is needed.

The empty-cell indicators expand by `Fintype.prod_add`; the weighted count of placements avoiding
a set `Z` is `(∑_{a ∉ Z} μₐ)^n` by `Fintype.sum_pow`; the exponential series does the rest.
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The occupancy pattern of a placement `π` of `n` balls into the cells `E`. -/
def occupied {n : ℕ} (π : Fin n → E) (a : E) : Bool := decide (∃ i, π i = a)

omit [Fintype E] in
/-- Unfolding of `occupied`: the cell `a` is occupied when some ball lands in it. -/
theorem occupied_apply {n : ℕ} (π : Fin n → E) (a : E) :
    occupied π a = decide (∃ i, π i = a) := rfl

/-- A sum over the complement of `Z` is a sum over all cells, with zeros on `Z`. -/
theorem sum_compl_eq_sum_ite (μ : E → ℝ) (Z : Finset E) :
    ∑ a ∈ Zᶜ, μ a = ∑ a, if a ∈ Z then 0 else μ a := by
  have hZ : Zᶜ = univ.filter (fun a => a ∉ Z) := by ext; simp
  rw [hZ, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ Z <;> simp [h]

/-- Weighted count of the placements that avoid `Z`. -/
theorem sum_prod_mul_avoid (μ : E → ℝ) (Z : Finset E) (n : ℕ) :
    ∑ π : Fin n → E, (∏ i, μ (π i)) * (if ∀ i, π i ∉ Z then 1 else 0) =
      (∑ a ∈ Zᶜ, μ a) ^ n := by
  rw [sum_compl_eq_sum_ite μ Z, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : ∀ i, π i ∉ Z
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, π i ∈ Z := by simpa using h
    have h0 : (∏ j, if π j ∈ Z then (0 : ℝ) else μ (π j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [ite_eq_right h, mul_zero, h0]

/-- The exponential series for the placements that avoid `Z`. -/
theorem hasSum_avoid (μ : E → ℝ) (Z : Finset E) :
    HasSum (fun n : ℕ => Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) * (if ∀ i, π i ∉ Z then 1 else 0))
      (∏ a ∈ Z, Real.exp (-μ a)) := by
  have hexp : HasSum (fun n : ℕ => (∑ a ∈ Zᶜ, μ a) ^ n / n.factorial)
      (Real.exp (∑ a ∈ Zᶜ, μ a)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∑ a ∈ Zᶜ, μ a)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h
  have h2 := hexp.mul_left (Real.exp (-∑ a, μ a))
  have hval : Real.exp (-∑ a, μ a) * Real.exp (∑ a ∈ Zᶜ, μ a) =
      ∏ a ∈ Z, Real.exp (-μ a) := by
    rw [← Real.exp_add, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.sum_add_sum_compl Z μ]
    congr 1
    ring
  rw [hval] at h2
  convert h2 using 1
  funext n
  rw [sum_prod_mul_avoid]
  ring

omit [Fintype E] [DecidableEq E] in
/-- All cells of `Z` are empty exactly when no ball lands in `Z`. -/
private theorem prod_add_mul_empty_cond_iff {n : ℕ} (π : Fin n → E) (Z : Finset E) :
    (∀ a ∈ Z, ∀ i, π i ≠ a) ↔ ∀ i, π i ∉ Z :=
  ⟨fun h i hi => h _ hi i rfl, fun h _ ha i hi => h i (hi ▸ ha)⟩

/-- Expanding a product over cells of affine functions of the empty-cell indicators. -/
theorem prod_add_mul_empty (α β : E → ℝ) {n : ℕ} (π : Fin n → E) :
    ∏ a, (α a + β a * (if ∀ i, π i ≠ a then 1 else 0)) =
      ∑ Z : Finset E, (∏ a ∈ Z, β a) * (∏ a ∈ Zᶜ, α a) *
        (if ∀ i, π i ∉ Z then 1 else 0) := by
  simp_rw [add_comm (α _)]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_boole, prod_add_mul_empty_cond_iff]
  ring

/-- The generating functional of the empty cells: they are independent, cell `a` empty with
probability `exp(-μₐ)`. -/
theorem hasSum_prod_empty (μ α β : E → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) *
          ∏ a, (α a + β a * (if ∀ i, π i ≠ a then 1 else 0)))
      (∏ a, (α a + β a * Real.exp (-μ a))) := by
  have hterm : ∀ n : ℕ, Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) *
          ∏ a, (α a + β a * (if ∀ i, π i ≠ a then 1 else 0)) =
      ∑ Z : Finset E, (∏ a ∈ Z, β a) * (∏ a ∈ Zᶜ, α a) *
        (Real.exp (-∑ a, μ a) / n.factorial *
          ∑ π : Fin n → E, (∏ i, μ (π i)) * (if ∀ i, π i ∉ Z then 1 else 0)) := by
    intro n
    simp_rw [prod_add_mul_empty α β, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun π _ => by ring
  have hval : ∏ a, (α a + β a * Real.exp (-μ a)) =
      ∑ Z : Finset E, (∏ a ∈ Z, β a) * (∏ a ∈ Zᶜ, α a) * ∏ a ∈ Z, Real.exp (-μ a) := by
    simp_rw [add_comm (α _)]
    rw [Fintype.prod_add]
    exact Finset.sum_congr rfl fun Z _ => by rw [Finset.prod_mul_distrib]; ring
  rw [funext hterm, hval]
  exact hasSum_sum fun Z _ => (hasSum_avoid μ Z).mul_left _

/-- The law of one occupancy pattern. -/
theorem hasSum_occupied_eq (μ : E → ℝ) (X : E → Bool) :
    HasSum (fun n : ℕ => Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) * (if occupied π = X then 1 else 0))
      (bernWeight (rateBias μ) X) := by
  have key : ∀ {n : ℕ} (π : Fin n → E), (if occupied π = X then (1 : ℝ) else 0) =
      ∏ a, ((if X a then (1 : ℝ) else 0) +
        (if X a then -1 else 1) * (if ∀ i, π i ≠ a then 1 else 0)) := by
    intro n π
    rw [if_congr funext_iff rfl rfl, ← Fintype.prod_boole]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h : ∃ i, π i = a
    · have h' : ¬ ∀ i, π i ≠ a := fun h'' => h.elim fun i hi => h'' i hi
      cases X a <;> simp [occupied, h, h']
    · have h' : ∀ i, π i ≠ a := fun i hi => h ⟨i, hi⟩
      cases X a <;> simp [occupied, h']
  have h := hasSum_prod_empty μ (fun a => if X a then (1 : ℝ) else 0)
    (fun a => if X a then -1 else 1)
  have hv : (∏ a, ((if X a then (1 : ℝ) else 0) + (if X a then -1 else 1) * Real.exp (-μ a))) =
      bernWeight (rateBias μ) X := by
    refine Finset.prod_congr rfl fun a _ => ?_
    cases X a
    · simp
    · simp only [ite_true, rateBias_apply]
      ring
  rw [hv] at h
  convert h using 1
  funext n
  congr 1
  exact Finset.sum_congr rfl fun π _ => by rw [key π]

/-- **Poissonized occupancy**: if `n` has the Poisson law with mean `Λ = ∑ₐ μₐ`, and `n` balls are
thrown independently with the probabilities `μₐ / Λ`, then the cells are occupied independently, the
cell `a` with probability `1 - exp (-μₐ)`. -/
theorem hasSum_poissonOccupancy (μ : E → ℝ) (G : (E → Bool) → ℝ) :
    HasSum (fun n : ℕ => Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) * G (occupied π))
      (bernExp (rateBias μ) G) := by
  have hterm : ∀ n : ℕ, Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) * G (occupied π) =
      ∑ X : E → Bool, (Real.exp (-∑ a, μ a) / n.factorial *
        ∑ π : Fin n → E, (∏ i, μ (π i)) * (if occupied π = X then 1 else 0)) * G X := by
    intro n
    have hG : ∀ π : Fin n → E,
        G (occupied π) = ∑ X : E → Bool, (if occupied π = X then 1 else 0) * G X := by
      intro π
      simp
    simp_rw [hG, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun π _ => by ring
  rw [funext hterm]
  exact hasSum_sum fun X _ => (hasSum_occupied_eq μ X).mul_right (G X)

end BernoulliCube
