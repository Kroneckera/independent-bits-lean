/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableProduct
public import BernoulliCube.ReimerInjections

/-!
# Reimer's inequality

Outline: `GUIDE.md` §14.

The probability that arbitrary events on a product space occur disjointly is at most the product of
their probabilities.

* `tsum_box_mul_tsum_le`: the inequality for two events and arbitrary nonnegative product weights on
  a finite product of arbitrary sets; `sum_box_mul_prod_sum_le` is the form for finite sums of real
  numbers.
* `pi_box_le_mul`, `pi_boxAll_le_prod`: two events, or a finite family of events, on a finite
  product of countable probability spaces.
* `infinitePi_box_le_mul`, `infinitePi_boxAll_le_prod`, `infinitePi_boxPow_le_pow`: the same on a
  countable product.
* `bernProb_box_le_mul`, `bernProb_boxAll_le_prod`, `bernProb_boxPow_le_pow`: the same under a
  finite Bernoulli product (the van den Berg–Kesten–Reimer inequality).

The weighted form follows from the inequality on the cube, `ncard_box_le_ncard_inter_xor`. For
points `x`, `y` and a word `u` let `mix x y u` take its coordinate `i` from `y` where `u i = true`
and from `x` elsewhere. For fixed `u` the map `(x, y) ↦ (mix x y u, mix x y (¬u))` is an involution
that preserves the product of the weights of the two points. Averaging over `u` therefore reduces
the claim to the events `{u | mix x y u ∈ A}` and `{u | mix x y u ∈ B}` on the cube, for fixed `x`
and `y`.

A family is treated by induction: if its events occur disjointly, then one of them and the disjoint
occurrence of the others occur disjointly (`boxAll_option_subset`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BernoulliCube

variable {ι : Type*} {α : ι → Type*}

/-! ### Product weights -/

/-- The point that takes the coordinates in `u` from `y` and the others from `x`. -/
private def mix (x y : ∀ i, α i) : (ι → Bool) → ∀ i, α i :=
  Pi.map fun i b => cond b (y i) (x i)

/-- Exchange of the coordinates in `u` between two points. -/
private def swap (u : ι → Bool) : ((∀ i, α i) × ∀ i, α i) ≃ (∀ i, α i) × ∀ i, α i :=
  Function.Involutive.toPerm (fun p => (mix p.1 p.2 u, mix p.1 p.2 fun i => !u i)) fun p => by
    ext i <;> cases h : u i <;> simp [mix, h]

/-- Unfolding of `swap`. -/
private theorem swap_apply (u : ι → Bool) (p : (∀ i, α i) × ∀ i, α i) :
    swap u p = (mix p.1 p.2 u, mix p.1 p.2 fun i => !u i) :=
  rfl

variable [Fintype ι]

/-- An exchange of coordinates does not change the product of the weights of two points. -/
private theorem prod_mix_mul_prod_mix (w : ∀ i, α i → ℝ≥0∞) (x y : ∀ i, α i) (u : ι → Bool) :
    ((∏ i, w i (mix x y u i)) * ∏ i, w i (mix x y (fun i => !u i) i)) =
      (∏ i, w i (x i)) * ∏ i, w i (y i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : u i <;> simp [mix, h, mul_comm]

/-- The product of the weights of two events as an average over all exchanges of coordinates. -/
private theorem two_pow_mul_tsum_mul_tsum (w : ∀ i, α i → ℝ≥0∞) (S T : Set (∀ i, α i)) :
    2 ^ Fintype.card ι * ((∑' x, S.indicator (fun x => ∏ i, w i (x i)) x) *
        ∑' x, T.indicator (fun x => ∏ i, w i (x i)) x) =
      ∑' p : (∀ i, α i) × ∀ i, α i, ((∏ i, w i (p.1 i)) * ∏ i, w i (p.2 i)) *
        ({u | mix p.1 p.2 u ∈ S ∧ (mix p.1 p.2 fun i => !u i) ∈ T}.ncard : ℝ≥0∞) := by
  classical
  -- the exchange of the coordinates in `u` is a bijection and preserves the weight
  have hu : ∀ u : ι → Bool, (∑' x, S.indicator (fun x => ∏ i, w i (x i)) x) *
      ∑' x, T.indicator (fun x => ∏ i, w i (x i)) x =
        ∑' p : (∀ i, α i) × ∀ i, α i, ((∏ i, w i (p.1 i)) * ∏ i, w i (p.2 i)) *
          if mix p.1 p.2 u ∈ S ∧ (mix p.1 p.2 fun i => !u i) ∈ T then 1 else 0 := fun u => by
    rw [← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    rw [← tsum_prod, ← (swap u).tsum_eq]
    refine tsum_congr fun p => ?_
    rw [← prod_mix_mul_prod_mix w p.1 p.2 u, swap_apply]
    by_cases hS : mix p.1 p.2 u ∈ S <;> by_cases hT : (mix p.1 p.2 fun i => !u i) ∈ T <;>
      simp [hS, hT]
  calc _ = ∑ _u : ι → Bool, (∑' x, S.indicator (fun x => ∏ i, w i (x i)) x) *
        ∑' x, T.indicator (fun x => ∏ i, w i (x i)) x := by simp
    _ = _ := by
      rw [Finset.sum_congr rfl fun u _ => hu u,
        ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      refine tsum_congr fun p => ?_
      rw [← Finset.mul_sum, Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- **Reimer's inequality for product weights**: for arbitrary events `A`, `B` on a finite product
of arbitrary sets and nonnegative product weights, the weight of `box A B` times the total weight is
at most the product of the weights of `A` and `B`. -/
theorem tsum_box_mul_tsum_le (w : ∀ i, α i → ℝ≥0∞) (A B : Set (∀ i, α i)) :
    (∑' x, (box A B).indicator (fun x => ∏ i, w i (x i)) x) * ∑' x : ∀ i, α i, ∏ i, w i (x i) ≤
      (∑' x, A.indicator (fun x => ∏ i, w i (x i)) x) *
        ∑' x, B.indicator (fun x => ∏ i, w i (x i)) x := by
  have huniv := two_pow_mul_tsum_mul_tsum w (box A B) Set.univ
  simp only [Set.indicator_univ, Set.mem_univ, and_true] at huniv
  have h2 : (2 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := by simp
  rw [← ENNReal.mul_le_mul_iff_right h2 (by simp), huniv, two_pow_mul_tsum_mul_tsum]
  refine tsum_le_tsum fun p => mul_le_mul_right (Nat.cast_le.2 ?_) _
  calc {u | mix p.1 p.2 u ∈ box A B}.ncard
      ≤ (box (mix p.1 p.2 ⁻¹' A) (mix p.1 p.2 ⁻¹' B)).ncard :=
        Set.ncard_le_ncard (preimage_piMap_box_subset _ A B)
    _ ≤ _ := by
      simpa [Set.inter_def] using
        ncard_box_le_ncard_inter_xor (mix p.1 p.2 ⁻¹' A) (mix p.1 p.2 ⁻¹' B) fun _ => true

/-- **Reimer's inequality for real product weights** on a finite product of finite sets. -/
theorem sum_box_mul_prod_sum_le [DecidableEq ι] [∀ i, Fintype (α i)] {w : ∀ i, α i → ℝ}
    (hw : ∀ i a, 0 ≤ w i a) (A B : Set (∀ i, α i)) :
    (∑ x, (box A B).indicator (fun x => ∏ i, w i (x i)) x) * ∏ i, ∑ a, w i a ≤
      (∑ x, A.indicator (fun x => ∏ i, w i (x i)) x) *
        ∑ x, B.indicator (fun x => ∏ i, w i (x i)) x := by
  have hnn : ∀ (S : Set (∀ i, α i)) x, 0 ≤ S.indicator (fun x => ∏ i, w i (x i)) x := fun S =>
    Set.indicator_nonneg fun x _ => Finset.prod_nonneg fun i _ => hw i (x i)
  have hsum : ∀ S : Set (∀ i, α i),
      ENNReal.ofReal (∑ x, S.indicator (fun x => ∏ i, w i (x i)) x) =
        ∑' x, S.indicator (fun x => ∏ i, ENNReal.ofReal (w i (x i))) x := fun S => by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hnn S x, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [hx, ENNReal.ofReal_prod_of_nonneg, hw]
  have huniv := hsum Set.univ
  simp only [Set.indicator_univ] at huniv
  have h := tsum_box_mul_tsum_le (fun i a => ENNReal.ofReal (w i a)) A B
  have h0 : ∀ S : Set (∀ i, α i), 0 ≤ ∑ x, S.indicator (fun x => ∏ i, w i (x i)) x := fun S =>
    Finset.sum_nonneg fun x _ => hnn S x
  rw [← hsum, ← hsum, ← hsum, ← huniv, ← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (h0 _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h0 _) (h0 _))] at h
  rwa [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### Finite products of probability spaces -/

section Measure

variable {J : Type*} [Fintype J] [∀ i, Countable (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSingletonClass (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Reimer's inequality** for two arbitrary events on a finite product of countable probability
spaces. -/
theorem pi_box_le_mul (A B : Set (∀ i, α i)) :
    Measure.pi μ (box A B) ≤ Measure.pi μ A * Measure.pi μ B := by
  have h := tsum_box_mul_tsum_le (fun i a => μ i {a}) A B
  have hS : ∀ S : Set (∀ i, α i),
      ∑' x, S.indicator (fun x => ∏ i, μ i {x i}) x = Measure.pi μ S := fun S => by
    simp only [← Measure.pi_singleton]
    exact Measure.tsum_indicator_apply_singleton _ S .of_discrete
  have huniv := hS Set.univ
  simp only [Set.indicator_univ] at huniv
  rwa [hS, hS, hS, huniv, measure_univ, mul_one] at h

/-- **Reimer's inequality** for a finite family of arbitrary events on a finite product of countable
probability spaces. -/
theorem pi_boxAll_le_prod (A : J → Set (∀ i, α i)) :
    Measure.pi μ (boxAll A) ≤ ∏ j, Measure.pi μ (A j) := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ A : J → Set (∀ i, α i), Measure.pi μ (boxAll A) ≤ ∏ j, Measure.pi μ (A j))
    (fun J J' _ e ih A => ?_) (fun A => ?_) (fun J _ ih A => ?_) J A
  · let := Fintype.ofEquiv J' e.symm
    rw [← boxAll_comp_equiv e, ← e.prod_comp]
    exact ih _
  · simp
  · rw [Fintype.prod_option, mul_comm]
    calc Measure.pi μ (boxAll A)
        ≤ Measure.pi μ (box (boxAll fun j => A (some j)) (A none)) :=
          measure_mono (boxAll_option_subset A)
      _ ≤ _ := (pi_box_le_mul μ _ _).trans (mul_le_mul_left (ih _) _)

end Measure

/-! ### Countable products of probability spaces -/

section InfinitePi

variable {κ : Type*} [Countable κ] {β : κ → Type*} [∀ i, Countable (β i)]
  [∀ i, MeasurableSpace (β i)] [∀ i, MeasurableSingletonClass (β i)] (μ : ∀ i, Measure (β i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- **Reimer's inequality** for a finite family of arbitrary events on a countable product of
countable probability spaces: the probability that they occur disjointly is at most the product of
their probabilities. -/
theorem infinitePi_boxAll_le_prod {J : Type*} [Fintype J] (A : J → Set (∀ i, β i)) :
    Measure.infinitePi μ (boxAll A) ≤ ∏ j, Measure.infinitePi μ (A j) := by
  rw [infinitePi_boxAll_eq_iSup]
  exact iSup_le fun F => (pi_boxAll_le_prod _ _).trans
    (Finset.prod_le_prod fun j _ => pi_certifying_le_infinitePi μ (A j) F)

/-- **Reimer's inequality** for two arbitrary events on a countable product of countable
probability spaces. -/
theorem infinitePi_box_le_mul (A B : Set (∀ i, β i)) :
    Measure.infinitePi μ (box A B) ≤ Measure.infinitePi μ A * Measure.infinitePi μ B := by
  rw [box_eq_boxAll]
  exact (infinitePi_boxAll_le_prod μ _).trans_eq (Fin.prod_univ_two _)

/-- **Reimer's inequality** for `k` copies of an arbitrary event on a countable product of countable
probability spaces. -/
theorem infinitePi_boxPow_le_pow (A : Set (∀ i, β i)) (k : ℕ) :
    Measure.infinitePi μ (boxPow A k) ≤ Measure.infinitePi μ A ^ k :=
  (infinitePi_boxAll_le_prod μ _).trans_eq (Fin.prod_const k _)

end InfinitePi

/-! ### Bernoulli products -/

section Bernoulli

variable [DecidableEq ι] {p : ι → ℝ}

/-- **The van den Berg–Kesten–Reimer inequality** for a finite family of arbitrary events under a
Bernoulli product. -/
theorem bernProb_boxAll_le_prod (hp : IsBias p) {J : Type*} [Fintype J]
    (A : J → Set (ι → Bool)) : bernProb p (boxAll A) ≤ ∏ j, bernProb p (A j) := by
  lift p to ι → unitInterval using hp
  simp only [bernProb_eq_measureReal, measureReal_def, ← ENNReal.toReal_prod]
  exact ENNReal.toReal_mono (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _)
    (pi_boxAll_le_prod _ A)

/-- **The van den Berg–Kesten–Reimer inequality** for two arbitrary events under a Bernoulli
product. -/
theorem bernProb_box_le_mul (hp : IsBias p) (A B : Set (ι → Bool)) :
    bernProb p (box A B) ≤ bernProb p A * bernProb p B := by
  rw [box_eq_boxAll]
  exact (bernProb_boxAll_le_prod hp _).trans_eq (Fin.prod_univ_two _)

/-- **The van den Berg–Kesten–Reimer inequality** for `k` copies of an arbitrary event under a
Bernoulli product. -/
theorem bernProb_boxPow_le_pow (hp : IsBias p) (A : Set (ι → Bool)) (k : ℕ) :
    bernProb p (boxPow A k) ≤ bernProb p A ^ k :=
  (bernProb_boxAll_le_prod hp _).trans_eq (Fin.prod_const k _)

end Bernoulli

end BernoulliCube
