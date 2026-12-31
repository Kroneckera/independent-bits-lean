/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# The four functions theorem on two points, and the FKG and Holley inequalities without signs

Mathlib-only tool.

Mathlib has the four functions theorem of Ahlswede and Daykin (`four_functions_theorem_univ`), and
as consequences the inequality of Fortuin, Kasteleyn and Ginibre (`fkg`) and Holley's inequality
(`holley`) for *nonnegative* increasing functions. Here are

* `add_mul_add_le_add_mul_add`: the case of a lattice with two points, an inequality for eight
  nonnegative numbers;
* `sum_mul_sum_le_of_lattice`: the FKG inequality for all increasing functions. A weight that
  satisfies the lattice condition makes increasing functions positively correlated;
* `sum_mul_le_sum_mul_of_lattice`: Holley's inequality for all increasing functions, a comparison
  of two weights of the same total mass.

A constant that is added to a function changes both sides by the same amount, so the sign conditions
are not needed.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Four numbers.** Of the two mixed products on the left, both are compared with the same product
`c₁ * d₀`; nothing is assumed about `c₀ * d₁`. -/
theorem add_mul_add_le_add_mul_add {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : R} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (h₀₀ : a₀ * b₀ ≤ c₀ * d₀) (h₁₁ : a₁ * b₁ ≤ c₁ * d₁) (h₀₁ : a₀ * b₁ ≤ c₁ * d₀)
    (h₁₀ : a₁ * b₀ ≤ c₁ * d₀) : (a₀ + a₁) * (b₀ + b₁) ≤ (c₀ + c₁) * (d₀ + d₁) := by
  have hnn : ∀ {u v : R}, 0 ≤ u → 0 ≤ v → (0 : Bool → R) ≤ fun j => cond j u v :=
    fun hu hv j => by cases j <;> assumption
  have h := four_functions_theorem_univ (fun j => cond j a₁ a₀) (fun j => cond j b₁ b₀)
    (fun j => cond j d₁ d₀) (fun j => cond j c₁ c₀) (hnn ha₁ ha₀) (hnn hb₁ hb₀) (hnn hd₁ hd₀)
    (hnn hc₁ hc₀) fun x y => by
      rw [mul_comm (cond (x ⊓ y) d₁ d₀)]
      cases x <;> cases y <;> assumption
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_comm a₁, add_comm b₁,
    add_comm c₁, add_comm d₁, mul_comm (d₀ + d₁)] using h

variable {L : Type*} [DistribLattice L] [Fintype L]

omit [DistribLattice L] [Fintype L] in
/-- A function on a finite type becomes nonnegative when a suitable constant is added. -/
private theorem exists_forall_nonneg_add [Finite L] (f : L → R) : ∃ c, ∀ x, 0 ≤ f x + c :=
  have := Fintype.ofFinite L
  ⟨∑ x, |f x|, fun x => by
    linarith [neg_abs_le (f x), single_le_sum (f := fun x => |f x|) (fun i _ => abs_nonneg _)
      (mem_univ x)]⟩

/-- **The inequality of Fortuin, Kasteleyn and Ginibre**, without a sign condition: under a
nonnegative weight on a finite distributive lattice with `μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)`, two
increasing functions are positively correlated. -/
theorem sum_mul_sum_le_of_lattice {μ : L → R} (h0 : 0 ≤ μ)
    (hμ : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) {f g : L → R} (hf : Monotone f)
    (hg : Monotone g) :
    (∑ x, μ x * f x) * ∑ x, μ x * g x ≤ (∑ x, μ x) * ∑ x, μ x * (f x * g x) := by
  obtain ⟨c, hc⟩ := exists_forall_nonneg_add f
  obtain ⟨d, hd⟩ := exists_forall_nonneg_add g
  have key := fkg (fun x => f x + c) (fun x => g x + d) μ h0 hc hd (hf.add_const c)
    (hg.add_const d) hμ
  have hadd : ∀ (φ : L → R) (e : R), ∑ x, μ x * (φ x + e) = ∑ x, μ x * φ x + e * ∑ x, μ x :=
    fun φ e => by simp only [mul_add, sum_add_distrib, sum_mul, mul_comm e]
  have hmul : ∑ x, μ x * ((f x + c) * (g x + d)) =
      ∑ x, μ x * (f x * g x) + d * ∑ x, μ x * f x + c * ∑ x, μ x * g x + c * d * ∑ x, μ x := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hadd, hadd, hmul] at key
  linarith

/-- **Holley's inequality**, without a sign condition: if two nonnegative weights of the same total
mass satisfy `η x * ν y ≤ η (x ⊓ y) * ν (x ⊔ y)`, then every increasing function has the larger
sum under `ν`. -/
theorem sum_mul_le_sum_mul_of_lattice {η ν : L → R} (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hmass : ∑ x, η x = ∑ x, ν x) (h : ∀ x y, η x * ν y ≤ η (x ⊓ y) * ν (x ⊔ y)) {f : L → R}
    (hf : Monotone f) : ∑ x, η x * f x ≤ ∑ x, ν x * f x := by
  obtain ⟨c, hc⟩ := exists_forall_nonneg_add f
  have key := holley η ν (fun x => f x + c) hc hη hν (hf.add_const c) hmass h
  simp only [add_mul, sum_add_distrib, ← mul_sum, hmass, mul_comm (f _)] at key
  linarith

end BernoulliCube
