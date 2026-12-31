/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Coordinate
public import BernoulliCube.Covariance
public import BernoulliCube.EfronStein
public import BernoulliCube.Fresh
public import BernoulliCube.Influence
public import BernoulliCube.Variance

/-!
# Few questions, a small derivative

Let `S` be a stopping set, for example the set of the bits that a decision tree reads. The bits that
have not been read are fresh, so they have no correlation with a function `f` that is decided by the
bits in `S`: only the bits that are read contribute to the influences of `f`.

* `sq_sum_mul_influence_le_of_stoppingSet`: for arbitrary weights `c i`, the square of
  `∑ i, c i p i (1 - p i) Inf_i(f)` is at most the variance of `f` times
  `∑ i, c i ^ 2 p i (1 - p i) P(i ∈ S)`.
* `abs_sum_influence_le_of_stoppingSet`: if the bits in `B` have the common bias `u`, and `J` is the
  mean number of bits of `B` that are read, then the influences of the bits of `B` on an event `A`
  sum to at most `√(P(A) P(Aᶜ)) √(J / (u (1 - u)))` in absolute value. This sum is the derivative of
  the probability of `A` in the common bias (`hasDerivAt_bernProb_piecewise`).
* `bernExp_card_stoppingSet_ones`: the mean number of ones among the bits of `B` that are read is
  `u J`.

The proofs use the martingale `W = ∑ i ∈ S, c i (x i - p i)`: its terms are orthogonal
(`bernExp_centered_mul_centered`), and `∑ i, c i p i (1 - p i) Inf_i(f)` is the mean of `f W`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {S : (ι → Bool) → Finset ι}

/-! ### The centered bits that have been read -/

/-- An unread bit `i` is centered given everything that has been read, even after multiplication by
a function of the other bits. -/
private theorem condOn_centered_mul (p : ι → ℝ) {J : Finset ι} {i : ι} (hi : i ∉ J)
    {h : (ι → Bool) → ℝ} (hh : DependsOn h ({i}ᶜ : Set ι)) (x : ι → Bool) :
    condOn p J (fun y => (bitInd (y i) - p i) * h y) x = 0 := by
  have h' : DependsOn (fun y => h (J.piecewise x y)) ({i}ᶜ : Set ι) := fun y z hyz =>
    hh fun j hj => by
      by_cases hjJ : j ∈ J
      · simp [hjJ]
      · simpa [hjJ] using hyz j hj
  have hbit : ∀ y, J.piecewise x y i = y i := fun y => piecewise_eq_of_notMem _ _ _ hi
  simp only [condOn_apply, hbit]
  rw [bernExp_comp_apply_mul p i (fun b => bitInd b - p i) h']
  simp only [bitInd_true, bitInd_false]
  ring

/-- If `f` is decided by the bits that are read, then the centered bit `i` contributes to the mean
of `f * (x i - p i)` only where it is read. -/
theorem bernExp_mul_ite_centered (p : ι → ℝ) (hS : IsStoppingSet S) {f : (ι → Bool) → ℝ}
    (hf : ∀ x y, (∀ i ∈ S x, x i = y i) → f y = f x) (i : ι) :
    bernExp p (fun x => f x * if i ∈ S x then bitInd (x i) - p i else 0) =
      bernExp p fun x => f x * (bitInd (x i) - p i) := by
  have h0 : bernExp p (fun x => if i ∈ S x then 0 else (bitInd (x i) - p i) * f x) = 0 := by
    rw [bernExp_stoppingSet p hS fun J x => if i ∈ J then 0 else (bitInd (x i) - p i) * f x,
      ← bernExp_const p 0]
    refine bernExp_congr p fun x => ?_
    by_cases hi : i ∈ S x
    · simp [condOn_apply, hi, bernExp_const]
    · have hfx : ∀ y, f ((S x).piecewise x y) = f x := fun y =>
        hf x _ fun j hj => by simp [hj]
      have h := condOn_centered_mul p hi (h := fun _ => f x) (fun _ _ _ => rfl) x
      simp only [condOn_apply] at h ⊢
      simpa only [hi, ite_false, hfx] using h
  have hsplit : bernExp p (fun x => f x * (bitInd (x i) - p i)) =
      bernExp p (fun x => f x * if i ∈ S x then bitInd (x i) - p i else 0) +
        bernExp p fun x => if i ∈ S x then 0 else (bitInd (x i) - p i) * f x := by
    rw [← bernExp_add]
    exact bernExp_congr p fun x => by split_ifs <;> ring
  rw [hsplit, h0, add_zero]

/-- **The centered bits that are read are orthogonal.** -/
theorem bernExp_centered_mul_centered (p : ι → ℝ) (hS : IsStoppingSet S) {i j : ι} (hij : i ≠ j) :
    bernExp p (fun x => (if i ∈ S x then bitInd (x i) - p i else 0) *
      if j ∈ S x then bitInd (x j) - p j else 0) = 0 := by
  have hdep : ∀ {i j : ι}, i ≠ j →
      DependsOn (fun x : ι → Bool => bitInd (x j) - p j) ({i}ᶜ : Set ι) := fun hij x y h => by
    dsimp only
    rw [h _ (by simpa using hij.symm)]
  -- the mean over the words at which one of the two bits is not read vanishes
  have h0 : bernExp p (fun x => if i ∈ S x ∧ j ∈ S x then 0 else
      (bitInd (x i) - p i) * (bitInd (x j) - p j)) = 0 := by
    rw [bernExp_stoppingSet p hS fun J x => if i ∈ J ∧ j ∈ J then 0 else
      (bitInd (x i) - p i) * (bitInd (x j) - p j), ← bernExp_const p 0]
    refine bernExp_congr p fun x => ?_
    by_cases hi : i ∈ S x
    · by_cases hj : j ∈ S x
      · simp [condOn_apply, hi, hj, bernExp_const]
      · have h := condOn_centered_mul p hj (hdep hij.symm) x
        simp only [condOn_apply] at h ⊢
        simpa only [hi, hj, and_false, ite_false, mul_comm (bitInd _ - p i)] using h
    · have h := condOn_centered_mul p hi (hdep hij) x
      simp only [condOn_apply] at h ⊢
      simpa only [hi, false_and, ite_false] using h
  have hall : bernExp p (fun x => (bitInd (x i) - p i) * (bitInd (x j) - p j)) = 0 := by
    rw [bernExp_comp_apply_mul p i (fun b => bitInd b - p i) (hdep hij)]
    simp only [bitInd_true, bitInd_false]
    ring
  have hsplit : bernExp p (fun x => (bitInd (x i) - p i) * (bitInd (x j) - p j)) =
      bernExp p (fun x => (if i ∈ S x then bitInd (x i) - p i else 0) *
        if j ∈ S x then bitInd (x j) - p j else 0) +
      bernExp p fun x => if i ∈ S x ∧ j ∈ S x then 0 else
        (bitInd (x i) - p i) * (bitInd (x j) - p j) := by
    rw [← bernExp_add]
    refine bernExp_congr p fun x => ?_
    by_cases hi : i ∈ S x <;> by_cases hj : j ∈ S x <;> simp [hi, hj]
  rw [hall, h0, add_zero] at hsplit
  exact hsplit.symm

/-- The second moment of a centered bit, counted where it is read. -/
theorem bernExp_ite_centered_sq (p : ι → ℝ) (hS : IsStoppingSet S) (i : ι) :
    bernExp p (fun x => (if i ∈ S x then bitInd (x i) - p i else 0) ^ 2) =
      p i * (1 - p i) * bernProb p {x | i ∈ S x} := by
  have hsq : ∀ b, (bitInd b - p i) ^ 2 = p i * (1 - p i) + (1 - 2 * p i) * (bitInd b - p i) :=
    fun b => by cases b <;> simp <;> ring
  -- where the bit is read, its centered value has mean zero
  have h1 := bernExp_mul_ite_centered p hS (f := fun _ => 1) (fun _ _ _ => rfl) i
  have h2 : bernExp p (fun x => 1 * (bitInd (x i) - p i)) = 0 := by
    simp only [one_mul]
    rw [bernExp_sub, bernExp_bit, bernExp_const, sub_self]
  have hsplit : bernExp p (fun x => (if i ∈ S x then bitInd (x i) - p i else 0) ^ 2) =
      p i * (1 - p i) * bernProb p {x | i ∈ S x} +
        (1 - 2 * p i) * bernExp p fun x => 1 * if i ∈ S x then bitInd (x i) - p i else 0 := by
    rw [← bernExp_ite_one, ← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add]
    refine bernExp_congr p fun x => ?_
    by_cases hi : i ∈ S x
    · simp only [hi, ite_true, hsq]
      ring
    · simp [hi]
  rw [hsplit, h1, h2, mul_zero, add_zero]

/-! ### Influences of a function that is decided by the bits that are read -/

/-- **Few questions.** Let `f` be decided by the bits in a stopping set `S`. For arbitrary weights
`c`, the square of `∑ i, c i * (p i * (1 - p i)) * Inf_i(f)` is at most the variance of `f` times
`∑ i, c i ^ 2 * (p i * (1 - p i)) * P(i ∈ S)`. -/
theorem sq_sum_mul_influence_le_of_stoppingSet (hp : IsBias p) (hS : IsStoppingSet S)
    {f : (ι → Bool) → ℝ} (hf : ∀ x y, (∀ i ∈ S x, x i = y i) → f y = f x) (c : ι → ℝ) :
    (∑ i, c i * (p i * (1 - p i)) * influence p f i) ^ 2 ≤
      bernCov p f f * ∑ i, c i ^ 2 * (p i * (1 - p i)) * bernProb p {x | i ∈ S x} := by
  set W : (ι → Bool) → ℝ := fun x =>
    ∑ i, c i * if i ∈ S x then bitInd (x i) - p i else 0 with hW
  -- the sum of the influences is the mean of `f W`, for every function that is decided by `S`
  have hmean : ∀ g : (ι → Bool) → ℝ, (∀ x y, (∀ i ∈ S x, x i = y i) → g y = g x) →
      bernExp p (fun x => g x * W x) = ∑ i, c i * (p i * (1 - p i)) * influence p g i :=
    fun g hg => by
      simp only [hW, mul_sum, mul_left_comm (g _)]
      rw [bernExp_finset_sum]
      refine sum_congr rfl fun i _ => ?_
      have hcov : bernExp p (fun x => g x * (bitInd (x i) - p i)) =
          bernCov p g fun x => bitInd (x i) := by
        rw [bernCov, bernExp_bit, mul_comm (bernExp p g), ← bernExp_const_mul, ← bernExp_sub]
        exact bernExp_congr p fun x => by ring
      rw [bernExp_const_mul, bernExp_mul_ite_centered p hS hg, hcov, bernCov_bitInd_right,
        ← mul_assoc]
  have hW0 : bernExp p W = 0 := by
    have h := hmean (fun _ => 1) fun _ _ _ => rfl
    simpa [influence_eq_sub] using h
  have hW2 : bernExp p (fun x => W x ^ 2) =
      ∑ i, c i ^ 2 * (p i * (1 - p i)) * bernProb p {x | i ∈ S x} := by
    rw [bernExp_sum_sq_of_orthogonal p univ fun i _ j _ hij => ?_]
    · refine sum_congr rfl fun i _ => ?_
      simp only [mul_pow]
      rw [bernExp_const_mul, bernExp_ite_centered_sq p hS, mul_assoc (c i ^ 2)]
    · simp only [mul_mul_mul_comm (c i)]
      rw [bernExp_const_mul, bernExp_centered_mul_centered p hS hij, mul_zero]
  have h := bernCov_sq_le_mul hp f W
  have hcov : bernCov p f W = ∑ i, c i * (p i * (1 - p i)) * influence p f i := by
    rw [bernCov, hW0, mul_zero, sub_zero, hmean f hf]
  have hvar : bernCov p W W = ∑ i, c i ^ 2 * (p i * (1 - p i)) * bernProb p {x | i ∈ S x} := by
    rw [bernCov, hW0, mul_zero, sub_zero, ← hW2]
    exact bernExp_congr p fun x => (sq (W x)).symm
  rwa [hcov, hvar] at h

/-! ### A common bias -/

variable {B : Finset ι} {u : ℝ}

/-- The mean number of bits of `B` that are read. -/
theorem bernExp_card_inter_eq_sum (p : ι → ℝ) (S : (ι → Bool) → Finset ι) (B : Finset ι) :
    bernExp p (fun x => (#(S x ∩ B) : ℝ)) = ∑ i ∈ B, bernProb p {x | i ∈ S x} := by
  simp only [← bernExp_ite_one]
  rw [← bernExp_finset_sum]
  refine bernExp_congr p fun x => ?_
  rw [sum_boole, inter_comm, filter_mem_eq_inter]

/-- If the bits of `B` have the common bias `u`, then the mean number of ones among the bits of `B`
that are read is `u` times the mean number of bits of `B` that are read. -/
theorem bernExp_card_stoppingSet_ones (hS : IsStoppingSet S) (hB : ∀ i ∈ B, p i = u) :
    bernExp p (fun x => (#{i ∈ S x ∩ B | x i = true} : ℝ)) =
      u * bernExp p fun x => (#(S x ∩ B) : ℝ) := by
  have hcard : ∀ x : ι → Bool, (#{i ∈ S x ∩ B | x i = true} : ℝ) =
      ∑ i ∈ B, if i ∈ S x then bitInd (x i) else 0 := fun x => by
    rw [← sum_boole, inter_comm, ← filter_mem_eq_inter, sum_filter]
    rfl
  simp only [hcard]
  rw [bernExp_finset_sum, bernExp_card_inter_eq_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h1 := bernExp_mul_ite_centered p hS (f := fun _ => 1) (fun _ _ _ => rfl) i
  simp only [one_mul] at h1
  rw [bernExp_sub, bernExp_bit, bernExp_const, sub_self] at h1
  have hsplit : bernExp p (fun x => if i ∈ S x then bitInd (x i) else 0) =
      p i * bernProb p {x | i ∈ S x} +
        bernExp p fun x => if i ∈ S x then bitInd (x i) - p i else 0 := by
    rw [← bernExp_ite_one, ← bernExp_const_mul, ← bernExp_add]
    exact bernExp_congr p fun x => by split_ifs <;> ring
  rw [hsplit, h1, add_zero, hB i hi]

/-- **Few questions, a small derivative.** Let the bits of `B` have the common bias `u`, and let the
event `A` be decided by the bits in a stopping set `S`. If `J` is the mean number of bits of `B`
that are read, then the influences of the bits of `B` sum to at most
`√(P(A) P(Aᶜ)) √(J / (u (1 - u)))` in absolute value. -/
theorem abs_sum_influence_le_of_stoppingSet (hp : IsBias p) (hS : IsStoppingSet S)
    (hB : ∀ i ∈ B, p i = u) (hu0 : 0 < u) (hu1 : u < 1) {A : Set (ι → Bool)}
    (hA : ∀ x y, (∀ i ∈ S x, x i = y i) → (y ∈ A ↔ x ∈ A)) :
    |∑ i ∈ B, influence p (A.indicator 1) i| ≤ √(bernProb p A * bernProb p Aᶜ) *
      √(bernExp p (fun x => (#(S x ∩ B) : ℝ)) / (u * (1 - u))) := by
  have huu : 0 < u * (1 - u) := mul_pos hu0 (sub_pos.2 hu1)
  have h := sq_sum_mul_influence_le_of_stoppingSet hp hS (f := A.indicator 1)
    (fun x y hxy => by
      classical
      simp only [Set.indicator_apply, hA x y hxy, Pi.one_apply])
    fun i => if i ∈ B then (u * (1 - u))⁻¹ else 0
  have h1 : ∑ i, (if i ∈ B then (u * (1 - u))⁻¹ else 0) * (p i * (1 - p i)) *
      influence p (A.indicator 1) i = ∑ i ∈ B, influence p (A.indicator 1) i := by
    simp only [ite_mul, zero_mul]
    rw [Fintype.sum_ite_mem]
    exact sum_congr rfl fun i hi => by rw [hB i hi, inv_mul_cancel₀ huu.ne', one_mul]
  have h2 : ∑ i, (if i ∈ B then (u * (1 - u))⁻¹ else 0) ^ 2 * (p i * (1 - p i)) *
      bernProb p {x | i ∈ S x} = bernExp p (fun x => (#(S x ∩ B) : ℝ)) / (u * (1 - u)) := by
    simp only [ite_pow, zero_pow two_ne_zero, ite_mul, zero_mul]
    rw [Fintype.sum_ite_mem, bernExp_card_inter_eq_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [hB i hi, sq, mul_assoc _ _ (u * (1 - u)), inv_mul_cancel₀ huu.ne', mul_one, inv_mul_eq_div]
  have h3 : bernCov p (A.indicator 1) (A.indicator 1) = bernProb p A * bernProb p Aᶜ := by
    rw [bernCov_indicator_one, Set.inter_self, bernProb_compl]
    ring
  rw [h1, h2, h3] at h
  rw [← Real.sqrt_mul (mul_nonneg (bernProb_nonneg hp _) (bernProb_nonneg hp _))]
  exact Real.abs_le_sqrt h

/-- The influences of the bits of `B` on an event that is decided by a stopping set sum to at most
`(1 / 2) √(J / (u (1 - u)))` in absolute value. -/
theorem abs_sum_influence_le_half_of_stoppingSet (hp : IsBias p) (hS : IsStoppingSet S)
    (hB : ∀ i ∈ B, p i = u) (hu0 : 0 < u) (hu1 : u < 1) {A : Set (ι → Bool)}
    (hA : ∀ x y, (∀ i ∈ S x, x i = y i) → (y ∈ A ↔ x ∈ A)) :
    |∑ i ∈ B, influence p (A.indicator 1) i| ≤
      1 / 2 * √(bernExp p (fun x => (#(S x ∩ B) : ℝ)) / (u * (1 - u))) := by
  refine (abs_sum_influence_le_of_stoppingSet hp hS hB hu0 hu1 hA).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩) (Real.sqrt_nonneg _))
  rw [bernProb_compl]
  linarith [sq_nonneg (bernProb p A - 1 / 2)]

/-- The derivative of a probability in the common bias `u` of the bits of `B`, with fixed biases of
the other bits, is the sum of the influences of the bits of `B`. -/
theorem hasDerivAt_bernProb_piecewise (hB : ∀ i ∈ B, p i = u) (A : Set (ι → Bool)) :
    HasDerivAt (fun v => bernProb (B.piecewise (fun _ => v) p) A)
      (∑ i ∈ B, influence p (A.indicator 1) i) u := by
  have hpu : B.piecewise (fun _ => u) p = p := funext fun i => by
    by_cases hi : i ∈ B <;> simp [hi, hB]
  have h := hasDerivAt_bernExp (p := fun v => B.piecewise (fun _ => v) p)
    (p' := fun i => if i ∈ B then 1 else 0) (t := u) (fun i => by
      by_cases hi : i ∈ B
      · simpa [hi] using hasDerivAt_id' u
      · simpa [hi] using hasDerivAt_const u (p i)) (A.indicator 1)
  simp only [hpu, ite_mul, one_mul, zero_mul, Fintype.sum_ite_mem] at h
  exact h

end BernoulliCube
