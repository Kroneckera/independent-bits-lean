/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Statements
public import BernoulliCube.Basic

/-!
# Moment vectors on finite Bernoulli cubes

Moment vectors of increasing functions on any finite Bernoulli cube (GUIDE.md §10.3).

Statements in words: `momentOf q f` is the squarefree moment vector `S ↦ E ∏_{i ∈ S} fᵢ` of
functions on the cube `ι → Bool` with biases `q`, for any finite index type `ι`; `momentVec` is the
case `ι = Fin N` (`momentVec_eq_momentOf`). Moment vectors on any finite cube lie in the moment sets
(`momentOf_mem_momentSetIn`), so a moment vector may be realized on whichever cube is convenient.
The moment sets grow with the value set (`momentSetIn_mono`), so
`indicatorMomentSet n ⊆ boundedMomentSet n ⊆ momentSet n`. Every moment vector has `k_∅ = 1`
(`momentOf_bot`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {n : ℕ}

/-- The finite set of indices of a point of the cube. -/
def Cube.toFinset (S : Cube n) : Finset (Fin n) :=
  univ.filter fun i => S i = true

@[simp]
theorem Cube.mem_toFinset {S : Cube n} {i : Fin n} : i ∈ S.toFinset ↔ S i = true := by
  simp [Cube.toFinset]

/-- The squarefree moment vector `S ↦ E ∏_{i ∈ S} f i` of functions on the cube `ι → Bool` with
independent coordinates of success probabilities `q`. -/
def momentOf {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (f : Fin n → (ι → Bool) → ℝ)
    (S : Cube n) : ℝ :=
  bernExp q fun x => ∏ i, if S i then f i x else 1

theorem momentVec_eq_momentOf {N : ℕ} (p : Fin N → unitInterval) (f : Fin n → Cube N → ℝ) :
    momentVec p f = momentOf (fun j => (p j : ℝ)) f :=
  rfl

/-- A moment vector on any finite cube is a moment vector on some `Cube N`. -/
theorem momentOf_mem_momentSetIn {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Set ℝ}
    {q : ι → ℝ} (hq : IsBias q) {f : Fin n → (ι → Bool) → ℝ} (hf : ∀ i, Monotone (f i))
    (hV : ∀ i x, f i x ∈ V) : momentOf q f ∈ momentSetIn V n := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => ⟨q (e.symm j), hq (e.symm j)⟩,
    fun i y => f i fun a => y (e a), fun i y z hyz => hf i fun a => hyz (e a),
    fun i y => hV i _, ?_⟩
  funext S
  rw [momentVec_eq_momentOf, momentOf, momentOf,
    ← bernExp_comp_equiv e.symm q fun y => ∏ i, if S i then f i (fun a => y (e a)) else 1]
  simp only [Equiv.symm_apply_apply]

/-- The moment of `S` is the expectation of the product over `S.toFinset`. -/
theorem momentOf_eq_bernExp_prod_toFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (f : Fin n → (ι → Bool) → ℝ) (S : Cube n) :
    momentOf q f S = bernExp q (fun x => ∏ i ∈ S.toFinset, f i x) := by
  unfold momentOf Cube.toFinset
  simp only [prod_filter]

theorem momentSetIn_mono {V W : Set ℝ} (h : V ⊆ W) : momentSetIn V n ⊆ momentSetIn W n := by
  rintro k ⟨N, p, f, hf, hV, rfl⟩
  exact ⟨N, p, f, hf, fun i x => h (hV i x), rfl⟩

theorem indicatorMomentSet_subset_boundedMomentSet :
    indicatorMomentSet n ⊆ boundedMomentSet n :=
  momentSetIn_mono fun x hx => by
    rcases hx with rfl | rfl <;> simp

theorem boundedMomentSet_subset_momentSet : boundedMomentSet n ⊆ momentSet n :=
  momentSetIn_mono fun _ hx => hx.1

/-- The empty moment is one. -/
theorem momentOf_bot {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (f : Fin n → (ι → Bool) → ℝ) : momentOf q f ⊥ = 1 := by
  simp [momentOf, bernExp_const]

end PosetLaws.Undecidability
