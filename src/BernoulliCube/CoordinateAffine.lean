/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence

/-!
# Functions affine in each coordinate

The expectation `bernExp p F` of a function on the cube is affine in each bias
(`bernExp_add_update`). This module expands such functions of the biases around a point. See
`GUIDE.md`, section 7.

* `eq_mul_prod_of_forall_eq_zero`: a function on `ι → ℝ` that is affine in each coordinate and
  vanishes at the vectors supported in `S` with a zero coordinate in `S` is, on the vectors
  supported in `S`, a multiple of the product of the coordinates in `S`.
* `bernExp_add_sub_update`: the increment of an expectation along a displacement of the biases is
  such a function of the displacement.
-/

@[expose] public section

open Finset Function

namespace BernoulliCube

variable {E : Type*} [DecidableEq E]

/-- **Multilinear vanishing.** A function on `E → ℝ` that is affine in each coordinate and
vanishes at the vectors supported in `S` with a zero coordinate in `S` is, on the vectors supported
in `S`, its value at the indicator of `S` times the product of the coordinates in `S`. -/
theorem eq_mul_prod_of_forall_eq_zero {g : (E → ℝ) → ℝ}
    (hg : ∀ Δ i t, g (update Δ i t) = g (update Δ i 0) + t * (g (update Δ i 1) - g (update Δ i 0)))
    {S : Finset E} (h0 : ∀ Δ : E → ℝ, (∀ i ∉ S, Δ i = 0) → (∃ i ∈ S, Δ i = 0) → g Δ = 0)
    {Δ : E → ℝ} (hΔ : ∀ i ∉ S, Δ i = 0) :
    g Δ = g (fun i => if i ∈ S then 1 else 0) * ∏ i ∈ S, Δ i := by
  induction S using Finset.induction_on generalizing g Δ with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    congr 1
    funext i
    simpa using hΔ i
  | insert a S ha ih =>
    have hΔa : ∀ i ∉ S, update Δ a 0 i = 0 := fun i hi => by
      by_cases hia : i = a
      · simp [hia]
      · rw [Function.update_of_ne hia]
        exact hΔ i (by simp [hia, hi])
    have hg0 : g (update Δ a 0) = 0 :=
      h0 _ (fun i hi => hΔa i (fun h => hi (Finset.mem_insert_of_mem h)))
        ⟨a, Finset.mem_insert_self a S, by simp⟩
    have hmain : g Δ = Δ a * g (update Δ a 1) := by
      have hsplit := hg Δ a (Δ a)
      rw [Function.update_eq_self, hg0, zero_add, sub_zero] at hsplit
      exact hsplit
    have hg' : ∀ (D : E → ℝ) (i : E) (t : ℝ),
        g (update (update D i t) a 1) = g (update (update D i 0) a 1) +
          t * (g (update (update D i 1) a 1) - g (update (update D i 0) a 1)) := by
      intro D i t
      by_cases hia : i = a
      · subst hia
        simp only [Function.update_idem, sub_self, mul_zero, add_zero]
      · simpa only [Function.update_comm hia] using hg (update D a 1) i t
    have h0' : ∀ D : E → ℝ, (∀ i ∉ S, D i = 0) → (∃ i ∈ S, D i = 0) →
        g (update D a 1) = 0 := by
      rintro D hD ⟨i, hi, hi0⟩
      have hia : i ≠ a := fun h => ha (by rw [← h]; exact hi)
      refine h0 _ (fun j hj => ?_) ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
      · have hja : j ≠ a := fun h => hj (by rw [h]; exact Finset.mem_insert_self a S)
        rw [Function.update_of_ne hja]
        exact hD j (fun h => hj (Finset.mem_insert_of_mem h))
      · rw [Function.update_of_ne hia]
        exact hi0
    have hind : g (update (update Δ a 0) a 1) =
        g (update (fun i : E => if i ∈ S then (1 : ℝ) else 0) a 1) * ∏ i ∈ S, update Δ a 0 i :=
      ih (g := fun D => g (update D a 1)) hg' h0' (Δ := update Δ a 0) hΔa
    have hind1 : update (fun i : E => if i ∈ S then (1 : ℝ) else 0) a 1 =
        fun i => if i ∈ insert a S then (1 : ℝ) else 0 := by
      funext i
      by_cases hia : i = a <;> simp [hia]
    have hprod : ∏ i ∈ S, update Δ a 0 i = ∏ i ∈ S, Δ i :=
      Finset.prod_congr rfl fun i hi =>
        Function.update_of_ne (fun h => ha (by rw [← h]; exact hi)) _ _
    rw [Function.update_idem, hind1, hprod] at hind
    rw [hmain, Finset.prod_insert ha, hind]
    ring

/-- A vector supported in `{e, f}` is the sum of its two coordinate vectors. -/
theorem eq_single_add_single_of_support {Δ : E → ℝ} {e f : E} (hef : e ≠ f)
    (hΔ : ∀ k ∉ ({e, f} : Finset E), Δ k = 0) : Δ = Pi.single e (Δ e) + Pi.single f (Δ f) := by
  funext k
  by_cases hke : k = e
  · subst hke
    simp [hef]
  by_cases hkf : k = f
  · subst hkf
    simp [hke]
  simp [hke, hkf, hΔ k (by simp [hke, hkf])]

/-- The indicator of a pair is the sum of the two coordinate vectors. -/
theorem indicator_pair_eq {e f : E} (hef : e ≠ f) :
    (fun i => if i ∈ ({e, f} : Finset E) then (1 : ℝ) else 0) = Pi.single e 1 + Pi.single f 1 := by
  funext i
  by_cases hie : i = e
  · subst hie
    simp [hef]
  by_cases hif : i = f
  · subst hif
    simp [hie]
  simp [hie, hif]

variable [Fintype E]

/-- An expectation on the cube is affine in each bias. -/
theorem bernExp_add_update (p Δ : E → ℝ) (F : (E → Bool) → ℝ) (i : E) (t : ℝ) :
    bernExp (p + update Δ i t) F = bernExp (p + update Δ i 0) F +
      t * (bernExp (p + update Δ i 1) F - bernExp (p + update Δ i 0) F) := by
  have key : ∀ s : ℝ, p + update Δ i s = update (p + Δ) i (p i + s) := fun s => by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [key t, key 0, key 1, bernExp_update_bias_eq, bernExp_update_bias_eq,
    bernExp_update_bias_eq]
  ring

/-- The increment of an expectation along a displacement of the biases is affine in each
coordinate of the displacement. -/
theorem bernExp_add_sub_update (p : E → ℝ) (F : (E → Bool) → ℝ) (Δ : E → ℝ)
    (i : E) (t : ℝ) :
    bernExp (p + update Δ i t) F - bernExp p F = bernExp (p + update Δ i 0) F - bernExp p F +
      t * ((bernExp (p + update Δ i 1) F - bernExp p F) -
        (bernExp (p + update Δ i 0) F - bernExp p F)) := by
  rw [bernExp_add_update p Δ F i t]
  ring

end BernoulliCube
