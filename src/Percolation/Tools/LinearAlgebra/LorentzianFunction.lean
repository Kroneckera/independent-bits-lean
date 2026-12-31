/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Percolation.Tools.LinearAlgebra.ReverseCauchySchwarz

/-!
# Lorentzian functions on multisets

Mathlib-only tool. Outline: `GUIDE.md` §1.6.

Let `F` be a finite type. A function `c : Multiset F → ℝ` is *Lorentzian* if it is positive and, for
every multiset `A`, the matrix `c (x ::ₘ y ::ₘ A)`, indexed by `x` and `y`, satisfies the reverse
Cauchy–Schwarz inequality. The name comes from Lorentzian polynomials: `c A` plays the role of the
mixed derivative of a polynomial along the elements of `A`.

* `IsLorentzian.sum_cons`: the average of `c (e ::ₘ A)` over a random element `e` is Lorentzian.
* `IsLorentzian.sum_pi`: the same for finitely many independent random elements.
* `isLorentzian_pow_corank`: if `D : Multiset F → ℕ` falls by at most one when an element is added
  and is supermodular, then `q ^ D A` is a Lorentzian function for `0 < q ≤ 1`.

The derivative in the direction `e` is the shift `A ↦ e ::ₘ A`, and shifts commute. This makes the
induction on the degree a single application of `ReverseCauchySchwarz.sum_smul`.
-/

@[expose] public section

open Filter Finset Matrix Topology

namespace Percolation

variable {F : Type*} [Fintype F]

/-- A positive function `c` on multisets is *Lorentzian* if every matrix
`(x, y) ↦ c (x ::ₘ y ::ₘ A)` satisfies the reverse Cauchy–Schwarz inequality. -/
structure IsLorentzian (c : Multiset F → ℝ) : Prop where
  /-- A Lorentzian function is positive. -/
  pos : ∀ A, 0 < c A
  /-- For every multiset `A` the matrix `c (A + {x, y})` satisfies the reverse Cauchy–Schwarz
  inequality. -/
  reverseCauchySchwarz : ∀ A, ReverseCauchySchwarz (.of fun x y => c (x ::ₘ y ::ₘ A))

namespace IsLorentzian

variable {c : Multiset F → ℝ}

/-- The reverse Cauchy–Schwarz inequality for two elements. -/
theorem mul_le_sq (hc : IsLorentzian c) (x y : F) (A : Multiset F) :
    c (x ::ₘ x ::ₘ A) * c (y ::ₘ y ::ₘ A) ≤ c (x ::ₘ y ::ₘ A) ^ 2 := by
  classical
  simpa [hc.pos] using hc.reverseCauchySchwarz A (Pi.single y 1) (Pi.single x 1)

/-- A combination of the shifts of a Lorentzian function with positive coefficients is
Lorentzian. -/
theorem sum_mul_cons_of_pos [Nonempty F] (hc : IsLorentzian c) {v : F → ℝ} (hv : ∀ e, 0 < v e) :
    IsLorentzian fun A => ∑ e, v e * c (e ::ₘ A) where
  pos A := sum_pos (fun e _ => mul_pos (hv e) (hc.pos _)) univ_nonempty
  reverseCauchySchwarz A := by
    have h := ReverseCauchySchwarz.sum_smul
      (T := fun e => .of fun x y => c (x ::ₘ y ::ₘ e ::ₘ A))
      (fun e => hc.reverseCauchySchwarz (e ::ₘ A)) (fun _ _ _ => hc.pos _)
      (fun e x y => by simp only [of_apply, Multiset.cons_swap y, Multiset.cons_swap x e])
      (fun e x y => congrArg c (Multiset.cons_swap x y _)) hv
    convert h using 1
    ext x y
    simp only [of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun e _ => by
      rw [Multiset.cons_swap e x, Multiset.cons_swap e y]

/-- **Averages of a Lorentzian function.** If `c` is Lorentzian and the weights `w` are nonnegative
and not all zero, then `A ↦ ∑ ω, w ω * c (Y ω ::ₘ A)` is Lorentzian. -/
theorem sum_cons (hc : IsLorentzian c) {Ω : Type*} [Fintype Ω] (Y : Ω → F) {w : Ω → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hpos : ∃ ω, 0 < w ω) :
    IsLorentzian fun A => ∑ ω, w ω * c (Y ω ::ₘ A) := by
  classical
  obtain ⟨ω₀, hω₀⟩ := hpos
  have : Nonempty F := ⟨Y ω₀⟩
  -- the law of `Y`, and its perturbation by a positive constant
  set v : F → ℝ := fun e => ∑ ω with Y ω = e, w ω with hv
  have hsum : ∀ A, ∑ ω, w ω * c (Y ω ::ₘ A) = ∑ e, v e * c (e ::ₘ A) := fun A => by
    rw [← sum_fiberwise univ Y]
    refine sum_congr rfl fun e _ => ?_
    rw [hv, sum_mul]
    exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
  refine ⟨fun A => sum_pos' (fun ω _ => mul_nonneg (hw ω) (hc.pos _).le)
    ⟨ω₀, mem_univ _, mul_pos hω₀ (hc.pos _)⟩, fun A => ?_⟩
  simp only [hsum]
  refine ReverseCauchySchwarz.of_tendsto (F := 𝓝[>] (0 : ℝ))
    (T := fun ε => .of fun x y => ∑ e, (v e + ε) * c (e ::ₘ x ::ₘ y ::ₘ A)) ?_ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => ?_)
    have h : Continuous fun ε : ℝ => ∑ e, (v e + ε) * c (e ::ₘ x ::ₘ y ::ₘ A) := by fun_prop
    simpa using h.tendsto 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hc.sum_mul_cons_of_pos fun e =>
      add_pos_of_nonneg_of_pos (sum_nonneg fun ω _ => hw ω) hε).reverseCauchySchwarz A

/-- **Averages over independent elements.** If `c` is Lorentzian and, for every `i`, the weights
`w i` are nonnegative and not all zero, then the average of `c (A + {Y i (ω i) | i})` with the
product weights `∏ i, w i (ω i)` is a Lorentzian function of `A`. -/
theorem sum_pi (hc : IsLorentzian c) {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (Y : ∀ i, Ω i → F) {w : ∀ i, Ω i → ℝ} (hw : ∀ i ω, 0 ≤ w i ω)
    (hpos : ∀ i, ∃ ω, 0 < w i ω) :
    IsLorentzian fun A =>
      ∑ ω : ∀ i, Ω i, (∏ i, w i (ω i)) * c (A + univ.val.map fun i => Y i (ω i)) := by
  -- `L` is the linear functional on polynomials whose value at the monomial of `A` is `c A`
  let L : AddMonoidAlgebra ℝ (Multiset F) →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ c ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hL : ∀ A a, L (.single A a) = a * c A := fun A a => by simp [L]
  let l : ι → AddMonoidAlgebra ℝ (Multiset F) := fun i => ∑ ω, .single {Y i ω} (w i ω)
  have key : ∀ s : Finset ι, IsLorentzian fun A => L (.single A 1 * ∏ i ∈ s, l i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [hL] using hc
    | insert i s hi ih =>
      convert ih.sum_cons (Y i) (hw i) (hpos i) using 2 with A
      rw [prod_insert hi, ← mul_assoc, mul_sum, sum_mul, map_sum]
      refine sum_congr rfl fun ω _ => ?_
      have h : AddMonoidAlgebra.single (A + {Y i ω}) (w i ω) =
          w i ω • AddMonoidAlgebra.single (Y i ω ::ₘ A) (1 : ℝ) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, add_comm, Multiset.singleton_add]
      rw [AddMonoidAlgebra.single_mul_single, one_mul, h, smul_mul_assoc, map_smul, smul_eq_mul]
  convert key univ using 2 with A
  have hprod : ∀ (s : Finset ι) (ω : ∀ i, Ω i),
      ∏ i ∈ s, (AddMonoidAlgebra.single {Y i (ω i)} (w i (ω i)) : AddMonoidAlgebra ℝ (Multiset F)) =
        .single (∑ i ∈ s, {Y i (ω i)}) (∏ i ∈ s, w i (ω i)) := fun s ω => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => simp only [prod_insert hi, sum_insert hi, ih,
        AddMonoidAlgebra.single_mul_single]
  rw [prod_univ_sum, mul_sum, map_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ω _ => ?_
  have h : univ.val.map (fun i => Y i (ω i)) = ∑ i, {Y i (ω i)} := by
    rw [← Multiset.sum_map_singleton (univ.val.map _), Multiset.map_map]
    rfl
  rw [hprod, AddMonoidAlgebra.single_mul_single, hL, one_mul, h]

end IsLorentzian

/-! ### Powers of a corank function -/

/-- The quadratic form of a symmetric and transitive relation is nonnegative. -/
theorem sum_sum_ite_mul_nonneg {R : F → F → Prop} [DecidableRel R] (hsymm : ∀ x y, R x y → R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (z : F → ℝ) :
    0 ≤ ∑ x, ∑ y, if R x y then z x * z y else 0 := by
  classical
  -- `C x` is the class of `x`; it is empty when `x` is not related to itself
  let C : F → Finset F := fun x => {y | R x y}
  let z' : F → ℝ := fun x => if R x x then z x else 0
  have hC : ∀ x y, (if R x y then z x * z y else 0) = if C y = C x then z' x * z' y else 0 := by
    intro x y
    by_cases h : R x y
    · have hxx := htrans _ _ _ h (hsymm _ _ h)
      have hyy := htrans _ _ _ (hsymm _ _ h) h
      have hCC : C y = C x := Finset.ext fun w => by
        simp only [C, mem_filter_univ]
        exact ⟨htrans _ _ _ h, htrans _ _ _ (hsymm _ _ h)⟩
      simp only [z', ite_eq_left h, ite_eq_left hxx, ite_eq_left hyy, ite_eq_left hCC]
    · rw [ite_eq_right h]
      split_ifs with hCC
      · by_cases hyy : R y y
        · have hy : y ∈ C x := hCC ▸ (mem_filter_univ y).2 hyy
          exact absurd ((mem_filter_univ y).1 hy) h
        · simp only [z', ite_eq_right hyy, mul_zero]
      · rfl
  have key : ∑ x, ∑ y, (if C y = C x then z' x * z' y else 0) =
      ∑ S : Finset F, (∑ x with C x = S, z' x) ^ 2 := by
    rw [← sum_fiberwise univ C]
    refine sum_congr rfl fun S _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2, mul_sum, sum_filter]
  simp only [hC, key]
  exact sum_nonneg fun S _ => sq_nonneg _

omit [Fintype F] in
/-- Let `D` be a function on multisets that falls by zero or one when an element is added and is
supermodular. Then `q ^ D A * q ^ D (x ::ₘ y ::ₘ A) = q ^ D (x ::ₘ A) * q ^ D (y ::ₘ A)`, except
when `x`, `y` and both together lower `D A` by one, that is, when `x` and `y` are parallel over
`A`. -/
theorem pow_corank_mul_pow_corank_cons_cons {D : Multiset F → ℕ} (hanti : ∀ x A, D (x ::ₘ A) ≤ D A)
    (hstep : ∀ x A, D A ≤ D (x ::ₘ A) + 1)
    (hsuper : ∀ x y A, D (x ::ₘ A) + D (y ::ₘ A) ≤ D (x ::ₘ y ::ₘ A) + D A) (q : ℝ) (x y : F)
    (A : Multiset F) :
    q ^ D A * q ^ D (x ::ₘ y ::ₘ A) = q ^ D (x ::ₘ A) * q ^ D (y ::ₘ A) -
      if D (x ::ₘ A) + 1 = D A ∧ D (y ::ₘ A) + 1 = D A ∧ D (x ::ₘ y ::ₘ A) + 1 = D A
        then q ^ (D A - 1) * q ^ (D A - 1) * (1 - q) else 0 := by
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [← h1, Nat.add_sub_cancel, show D (y ::ₘ A) = D (x ::ₘ A) by omega,
      show D (x ::ₘ y ::ₘ A) = D (x ::ₘ A) by omega]
    ring
  · have hx := hstep x A
    have hy := hstep y A
    have hx' := hanti x A
    have hy' := hanti y A
    have hxy := hsuper x y A
    have hxy' := hanti x (y ::ₘ A)
    have hyx' := hanti y (x ::ₘ A)
    rw [Multiset.cons_swap] at hyx'
    rw [sub_zero, ← pow_add, ← pow_add]
    congr 1
    by_contra hne
    exact h ⟨by omega, by omega, by omega⟩

/-- **Powers of a corank function are Lorentzian.** Let `D` be a function on multisets that falls by
zero or one when an element is added and is supermodular. Then `A ↦ q ^ D A` is Lorentzian for
`0 < q ≤ 1`. -/
theorem isLorentzian_pow_corank {D : Multiset F → ℕ} (hanti : ∀ x A, D (x ::ₘ A) ≤ D A)
    (hstep : ∀ x A, D A ≤ D (x ::ₘ A) + 1)
    (hsuper : ∀ x y A, D (x ::ₘ A) + D (y ::ₘ A) ≤ D (x ::ₘ y ::ₘ A) + D A) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) : IsLorentzian fun A => q ^ D A := by
  classical
  refine ⟨fun A => pow_pos hq _, fun A => ?_⟩
  set H : Matrix F F ℝ := .of fun x y => q ^ D (x ::ₘ y ::ₘ A) with hH
  -- two elements are parallel over `A` if each of them, and also both together, lower `D` by one
  let R : F → F → Prop := fun x y =>
    D (x ::ₘ A) + 1 = D A ∧ D (y ::ₘ A) + 1 = D A ∧ D (x ::ₘ y ::ₘ A) + 1 = D A
  have hsymm : ∀ x y, R x y → R y x := fun x y ⟨hx, hy, hxy⟩ =>
    ⟨hy, hx, by rwa [Multiset.cons_swap]⟩
  have htrans : ∀ x y z, R x y → R y z → R x z := fun x y z ⟨hx, hy, hxy⟩ ⟨_, hz, hyz⟩ => by
    refine ⟨hx, hz, ?_⟩
    have h1 := hsuper x z (y ::ₘ A)
    have h2 := hanti y (x ::ₘ z ::ₘ A)
    have h3 := hanti x (z ::ₘ A)
    rw [Multiset.cons_swap y x, Multiset.cons_swap y z] at h2
    rw [Multiset.cons_swap y z] at hyz
    omega
  refine ReverseCauchySchwarz.of_nonpos_of_orthogonal
    (IsSymm.ext fun x y => by rw [hH, of_apply, of_apply, Multiset.cons_swap])
    (fun x => q ^ D (x ::ₘ A)) fun z hz => ?_
  -- the form of `H` is a square minus a nonnegative multiple of the form of the relation `R`
  set κ : ℝ := q ^ (D A - 1) * q ^ (D A - 1) * (1 - q)
  have hκ : 0 ≤ κ := mul_nonneg (mul_self_nonneg _) (sub_nonneg.2 hq1)
  have hform : q ^ D A * (z ⬝ᵥ H *ᵥ z) =
      ((fun x => q ^ D (x ::ₘ A)) ⬝ᵥ z) ^ 2 - κ * ∑ x, ∑ y, if R x y then z x * z y else 0 := by
    have h1 : z ⬝ᵥ H *ᵥ z = ∑ x, ∑ y, z x * (H x y * z y) := by
      simp only [dotProduct, mulVec, mul_sum]
    rw [h1, sq, dotProduct, sum_mul_sum]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have h : q ^ D A * H x y = q ^ D (x ::ₘ A) * q ^ D (y ::ₘ A) - if R x y then κ else 0 :=
      pow_corank_mul_pow_corank_cons_cons hanti hstep hsuper q x y A
    split_ifs at h ⊢ <;> linear_combination z x * z y * h
  refine nonpos_of_mul_nonpos_right (a := q ^ D A) ?_ (pow_pos hq _)
  rw [hform, hz, zero_pow two_ne_zero, zero_sub]
  exact neg_nonpos.2 (mul_nonneg hκ (sum_sum_ite_mul_nonneg hsymm htrans z))

end Percolation
