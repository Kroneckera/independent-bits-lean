/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import Mathlib.LinearAlgebra.Matrix.PosDef
import BernoulliCube.Tools.LinearAlgebra.LinearIndependent
import BernoulliCube.Tools.LinearAlgebra.RankMethod
import Mathlib.Data.ZMod.Defs

/-!
# Injective maps behind the inequalities of Reimer and Harris

Reimer's inequality on the Boolean cube says that `A` and `B` occur disjointly at no more points
than there are points `x` with `x ∈ A` and `xᶜ ∈ B`, where `xᶜ` is the opposite point. This file
proves it by injective maps that respect the certificates.

* The kernel `agreeKernel x y = 2 ^ #{i | x i = y i}` satisfies `⟨φ, φ⟩ ≤ ⟨φ, G φ⟩` for every
  function `φ` (`sum_sq_le_sum_mul_agreeKernel`), so it is positive definite.
* For a point `ω` and a set `K` of coordinates, the product function `testFunction ω K` lives on the
  points that differ from `ω` at all coordinates outside `K`, and its image under the kernel is
  `3 ^ #K * 2 ^ #{i | x i ≠ ω i}` at the points `x` that agree with `ω` on `K`, and `0` elsewhere
  (`agreeKernel_mulVec_testFunction`).
* `exists_injective_of_certifies`: choose for every point `ω` of a set a certificate `K ω` of `A`
  whose complement certifies `B`. Then there are injective maps `α` and `β` to the points `x ∈ A`
  with `xᶜ ∈ B` such that `α ω` agrees with `ω` on `K ω`, and `β ω` differs from `ω` outside `K ω`.
* `ncard_box_le_ncard_inter_xor`: the cardinality form of Reimer's inequality, for arbitrary events
  and every shift `z` in place of the opposite point. The coordinates that `z` does not change are
  fixed, and the maps `α` for the different values of these coordinates are put together.
* `exists_injective_le_of_isUpperSet`: for increasing events the certificates can be the sets of
  ones. So there is an injective map from the points `x ∈ A` with `xᶜ ∈ B` to `A ∩ B` that never
  goes down; this is the combinatorial form of Harris' inequality.
-/

@[expose] public section

open Matrix Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι]

/-! ### The kernel -/

/-- The kernel `2 ^ m` on the Boolean cube, where `m` is the number of coordinates at which the two
points agree. -/
def agreeKernel (ι : Type*) [Fintype ι] : Matrix (ι → Bool) (ι → Bool) ℝ :=
  .of fun x y => 2 ^ #{i | x i = y i}

/-- The entries of the kernel. -/
theorem agreeKernel_apply (x y : ι → Bool) : agreeKernel ι x y = 2 ^ #{i | x i = y i} :=
  rfl

/-- The kernel is a product over the coordinates. -/
theorem agreeKernel_eq_prod (x y : ι → Bool) :
    agreeKernel ι x y = ∏ i, if x i = y i then 2 else 1 := by
  rw [agreeKernel_apply, prod_ite, prod_const, prod_const_one, mul_one]

variable [DecidableEq ι]

/-- **A function and its image under the kernel**: `⟨φ, φ⟩ ≤ ⟨φ, G φ⟩`. In particular the product
of `φ` and `G φ` vanishes identically only if `φ = 0`. -/
theorem sum_sq_le_sum_mul_agreeKernel (φ : (ι → Bool) → ℝ) :
    ∑ x, φ x ^ 2 ≤ ∑ x, φ x * (agreeKernel ι *ᵥ φ) x := by
  -- `c J x` keeps the coordinates in `J` and forgets the others
  let c : Finset ι → (ι → Bool) → ι → Bool := fun J x i => decide (i ∈ J) && x i
  have hc : ∀ J x y, c J x = c J y ↔ J ⊆ ({i | x i = y i} : Finset ι) := fun J x y => by
    simp only [c, funext_iff, subset_iff, mem_filter, mem_univ, true_and]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  have hG : ∀ x y, agreeKernel ι x y = ∑ J : Finset ι, if c J x = c J y then 1 else 0 :=
    fun x y => by
      have hpow : ({J | J ⊆ ({i | x i = y i} : Finset ι)} : Finset (Finset ι)) =
          ({i | x i = y i} : Finset ι).powerset := by
        ext J
        simp
      simp only [hc]
      rw [sum_boole, hpow, card_powerset, agreeKernel_apply]
      push_cast
      rfl
  have hJ : ∀ J, ∑ x, ∑ y, φ x * ((if c J x = c J y then 1 else 0) * φ y) =
      ∑ a, (∑ x with c J x = a, φ x) ^ 2 := fun J => by
    rw [← sum_fiberwise univ (c J)]
    refine sum_congr rfl fun a _ => ?_
    rw [sq, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum, sum_filter]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    simp [(mem_filter.1 hx).2, eq_comm]
  calc ∑ x, φ x ^ 2 = ∑ a, (∑ x with c univ x = a, φ x) ^ 2 := by
        refine sum_congr rfl fun a _ => ?_
        have : ∀ x, c univ x = x := fun x => by simp [c]
        simp [this, sum_filter]
    _ ≤ ∑ J : Finset ι, ∑ a, (∑ x with c J x = a, φ x) ^ 2 :=
        single_le_sum (f := fun J => ∑ a, (∑ x with c J x = a, φ x) ^ 2)
          (fun J _ => sum_nonneg fun a _ => sq_nonneg _) (mem_univ univ)
    _ = _ := by
        simp only [← hJ, mulVec, dotProduct, hG, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm

omit [DecidableEq ι] in
/-- The kernel is positive definite. -/
theorem posDef_agreeKernel : (agreeKernel ι).PosDef := by
  classical
  refine .of_dotProduct_mulVec_pos ?_ fun φ hφ => ?_
  · ext x y
    simp [agreeKernel_apply, eq_comm]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ
    refine lt_of_lt_of_le ?_ (sum_sq_le_sum_mul_agreeKernel φ)
    exact sum_pos' (fun x _ => sq_nonneg _) ⟨x, mem_univ x, sq_pos_of_ne_zero hx⟩

/-! ### The test functions -/

/-- The test function of a point `ω` and a set `K` of coordinates: a product over the coordinates.
A coordinate in `K` contributes `2` if `y` agrees with `ω` there and `-1` if not; a coordinate
outside `K` contributes `0` if `y` agrees with `ω` there and `1` if not. -/
def testFunction (ω : ι → Bool) (K : Finset ι) (y : ι → Bool) : ℝ :=
  ∏ i, if i ∈ K then if y i = ω i then 2 else -1 else if y i = ω i then 0 else 1

/-- The test function lives on the points that differ from `ω` at all coordinates outside `K`. -/
theorem ne_of_testFunction_ne_zero {ω y : ι → Bool} {K : Finset ι} (h : testFunction ω K y ≠ 0)
    {i : ι} (hi : i ∉ K) : y i ≠ ω i := fun he =>
  prod_ne_zero_iff.1 h i (mem_univ i) (by simp [hi, he])

/-- **The image of the test function** under the kernel at `x` is `3 ^ #K * 2 ^ #{i | x i ≠ ω i}`
if `x` agrees with `ω` on `K`, and `0` otherwise. -/
theorem agreeKernel_mulVec_testFunction (ω : ι → Bool) (K : Finset ι) (x : ι → Bool) :
    (agreeKernel ι *ᵥ testFunction ω K) x =
      if ∀ i ∈ K, x i = ω i then 3 ^ #K * 2 ^ #{i | x i ≠ ω i} else 0 := by
  simp only [mulVec, dotProduct, agreeKernel_eq_prod, testFunction, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i b =>
    (if x i = b then (2 : ℝ) else 1) *
      if i ∈ K then if b = ω i then 2 else -1 else if b = ω i then 0 else 1]
  have hfactor : ∀ i, ∑ b, (if x i = b then (2 : ℝ) else 1) *
      (if i ∈ K then if b = ω i then 2 else -1 else if b = ω i then 0 else 1) =
      (if i ∈ K then if x i = ω i then 3 else 0 else 1) * if x i ≠ ω i then 2 else 1 := fun i => by
    by_cases hi : i ∈ K <;> cases x i <;> cases ω i <;> simp [hi] <;> norm_num
  rw [prod_congr rfl fun i _ => hfactor i, prod_mul_distrib, prod_ite (fun _ => (2 : ℝ)),
    prod_const, prod_const_one, mul_one]
  split_ifs with h
  · congr 1
    rw [Fintype.prod_ite_mem K fun i => if x i = ω i then (3 : ℝ) else 0,
      prod_congr rfl fun i hi => ite_eq_left (h i hi), prod_const]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    rw [prod_eq_zero (mem_univ i) (by simp [hi, hne]), zero_mul]

/-- The images of the test functions of different points are linearly independent: they have integer
values, which are odd at the own point and even at all others. -/
theorem linearIndependent_agreeKernel_mulVec_testFunction {S : Set (ι → Bool)}
    (K : S → Finset ι) :
    LinearIndependent ℝ fun ω : S => agreeKernel ι *ᵥ testFunction (ω : ι → Bool) (K ω) := by
  classical
  have hint : (fun ω : S => agreeKernel ι *ᵥ testFunction (ω : ι → Bool) (K ω)) =
      fun ω x => ((if ∀ i ∈ K ω, x i = ω.val i then
        3 ^ #(K ω) * 2 ^ #{i | x i ≠ ω.val i} else 0 : ℤ) : ℝ) := by
    funext ω x
    rw [agreeKernel_mulVec_testFunction]
    push_cast
    rfl
  rw [hint]
  refine linearIndependent_intCast_of_minor_eq_one (R := ZMod 2) Subtype.val fun ω ω' => ?_
  have h3 : (3 : ZMod 2) = 1 := by decide
  split_ifs with h h' h'
  · subst h'
    simp [h3]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e => h' (Subtype.ext e).symm
    have hcard : #{i | ω'.val i ≠ ω.val i} ≠ 0 :=
      card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ i, hi⟩)
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, h2, zero_pow hcard, mul_zero]
  · exact absurd (fun i _ => by rw [h']) h
  · exact Int.cast_zero

/-! ### Injective maps -/

/-- **Injective maps for Reimer's inequality.** For every point `ω` of a set `S` let `K ω` be a set
of coordinates that certifies `A` at `ω` while its complement certifies `B`. There are injective
maps `α` and `β` from `S` to the points `x ∈ A` whose opposite point `xᶜ` lies in `B`, such that
`α ω` agrees with `ω` on `K ω`, and `β ω` differs from `ω` at all coordinates outside `K ω`. -/
theorem exists_injective_of_certifies {A B S : Set (ι → Bool)} {K : S → Finset ι}
    (hA : ∀ ω, Certifies A (K ω) ω) (hB : ∀ ω, Certifies B (K ω)ᶜ ω) :
    ∃ α β : S → ι → Bool, Function.Injective α ∧ Function.Injective β ∧
      (∀ ω, (α ω ∈ A ∧ (α ω)ᶜ ∈ B) ∧ ∀ i ∈ K ω, α ω i = ω.val i) ∧
      ∀ ω, (β ω ∈ A ∧ (β ω)ᶜ ∈ B) ∧ ∀ i ∉ K ω, β ω i ≠ ω.val i := by
  classical
  set P : Set (ι → Bool) := {x | x ∈ A ∧ xᶜ ∈ B} with hP
  set G := agreeKernel ι
  set φ : S → (ι → Bool) → ℝ := fun ω => testFunction (ω : ι → Bool) (K ω)
  have hG : G.PosDef := posDef_agreeKernel
  have hψ : LinearIndependent ℝ fun ω => G *ᵥ φ ω :=
    linearIndependent_agreeKernel_mulVec_testFunction K
  have hαA : ∀ ω x, (G *ᵥ φ ω) x ≠ 0 → ∀ i ∈ K ω, x i = ω.val i := fun ω x hx => by
    rw [agreeKernel_mulVec_testFunction] at hx
    exact (ite_ne_right_iff.1 hx).1
  have hβB : ∀ ω x, φ ω x ≠ 0 → ∀ i ∉ K ω, x i ≠ ω.val i := fun ω x hx i hi =>
    ne_of_testFunction_ne_zero hx hi
  -- a test function and the image of another one do not meet outside `P`
  have hzero : ∀ ω ω', ∀ x ∉ P, φ ω x * (G *ᵥ φ ω') x = 0 := fun ω ω' x hx => by
    by_contra h
    refine hx ⟨hA ω' x (hαA ω' x (right_ne_zero_of_mul h)), hB ω _ fun i hi => ?_⟩
    have := hβB ω x (left_ne_zero_of_mul h) i (mem_compl.1 hi)
    rw [Pi.compl_apply]
    exact (Bool.eq_not_of_ne this.symm).symm
  have hφP := linearIndependent_restrict_of_posDef hG hψ hzero
  have hinv : ∀ ω, G⁻¹ *ᵥ (G *ᵥ φ ω) = φ ω := fun ω => by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hG.isUnit), one_mulVec]
  have hψP := linearIndependent_restrict_of_posDef (P := P) hG.inv (φ := fun ω => G *ᵥ φ ω)
    (by simpa only [hinv] using hψ.of_comp (G.mulVecLin))
    fun ω ω' x hx => by rw [hinv, mul_comm]; exact hzero ω' ω x hx
  obtain ⟨α, hα, hα'⟩ := exists_injective_apply_ne_zero hψP
  obtain ⟨β, hβ, hβ'⟩ := exists_injective_apply_ne_zero hφP
  exact ⟨fun ω => α ω, fun ω => β ω, Subtype.val_injective.comp hα,
    Subtype.val_injective.comp hβ, fun ω => ⟨(α ω).property, hαA ω _ (hα' ω)⟩,
    fun ω => ⟨(β ω).property, hβB ω _ (hβ' ω)⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **Reimer's inequality, cardinality form**: on the Boolean cube the disjoint occurrence of two
arbitrary events `A` and `B` has at most as many points as `A ∩ (B ⊕ z)`, for every shift `z`. -/
theorem ncard_box_le_ncard_inter_xor [Finite ι] (A B : Set (ι → Bool)) (z : ι → Bool) :
    (box A B).ncard ≤ (A ∩ {x | (fun i => xor (x i) (z i)) ∈ B}).ncard := by
  classical
  have := Fintype.ofFinite ι
  choose! K L hKL hA hB using fun ω (h : ω ∈ box A B) => h
  -- the coordinates that `z` changes, and the points that agree with `c` at the others
  let D : Finset ι := {i | z i = true}
  let S : (ι → Bool) → Set (ι → Bool) := fun c => {ω | ω ∈ box A B ∧ ∀ i ∉ D, ω i = c i}
  have key : ∀ c, ∃ f : (ι → Bool) → ι → Bool, Set.InjOn f (S c) ∧ ∀ ω ∈ S c,
      f ω ∈ A ∩ {x | (fun i => xor (x i) (z i)) ∈ B} ∧ ∀ i ∉ D, f ω i = c i := fun c => by
    -- fix the coordinates outside `D`, and put them into the certificates of `A`
    have hA' : ∀ ω : S c, Certifies {x | D.piecewise x c ∈ A} (K ω ∪ Dᶜ) ω := fun ω y hy =>
      hA ω ω.property.1 _ fun i hi => by
        by_cases hiD : i ∈ D
        · simpa [hiD] using hy i (mem_union_left _ hi)
        · simp [hiD, ω.property.2 i hiD]
    have hB' : ∀ ω : S c, Certifies {x | D.piecewise x c ∈ B} (K ω ∪ Dᶜ)ᶜ ω := fun ω y hy =>
      hB ω ω.property.1 _ fun i hi => by
        by_cases hiD : i ∈ D
        · simpa [hiD] using hy i (by simp [hiD, disjoint_right.1 (hKL ω ω.property.1) hi])
        · simp [hiD, ω.property.2 i hiD]
    obtain ⟨α, -, hα, -, h, -⟩ := exists_injective_of_certifies hA' hB'
    have hoff : ∀ ω, ∀ i ∉ D, α ω i = c i := fun ω i hi =>
      ((h ω).2 i (mem_union_right _ (mem_compl.2 hi))).trans (ω.property.2 i hi)
    refine ⟨fun ω => if hω : ω ∈ S c then α ⟨ω, hω⟩ else ω, fun ω hω ω' hω' he => ?_,
      fun ω hω => ?_⟩
    · simp only [hω, hω', dite_true] at he
      exact congrArg Subtype.val (hα he)
    · simp only [hω, dite_true]
      obtain ⟨h₁, h₂⟩ := (h ⟨ω, hω⟩).1
      have e₁ : D.piecewise (α ⟨ω, hω⟩) c = α ⟨ω, hω⟩ := funext fun i => by
        by_cases hi : i ∈ D <;> simp [hi, hoff]
      have e₂ : D.piecewise (α ⟨ω, hω⟩)ᶜ c = fun i => xor (α ⟨ω, hω⟩ i) (z i) :=
        funext fun i => by
          by_cases hi : i ∈ D
          · simp [hi, (mem_filter.1 hi).2]
          · simp [hi, hoff, show z i = false by simpa [D] using hi]
      rw [Set.mem_ofPred_eq, e₁] at h₁
      rw [Set.mem_ofPred_eq, e₂] at h₂
      exact ⟨⟨h₁, h₂⟩, hoff _⟩
  choose f hf hf' using key
  -- the class of a point, given by its coordinates outside `D`
  let c : (ι → Bool) → ι → Bool := fun ω => D.piecewise (fun _ => false) ω
  have hc : ∀ ω ∈ box A B, ω ∈ S (c ω) := fun ω hω => ⟨hω, fun i hi => by simp [c, hi]⟩
  refine Set.ncard_le_ncard_of_injOn (fun ω => f (c ω) ω)
    (fun ω hω => (hf' _ ω (hc ω hω)).1) fun ω hω ω' hω' he => ?_
  have hcc : c ω = c ω' := funext fun i => by
    by_cases hi : i ∈ D
    · simp [c, hi]
    · rw [← (hf' _ ω (hc ω hω)).2 i hi, ← (hf' _ ω' (hc ω' hω')).2 i hi]
      exact congrFun he i
  exact hf _ (hc ω hω) (hcc ▸ hc ω' hω') (he.trans (by rw [hcc]))

omit [Fintype ι] [DecidableEq ι] in
/-- **Injective maps for Harris' inequality.** For increasing events `A` and `B` there is an
injective map `α` from the points `x ∈ A` whose opposite point lies in `B` to `A ∩ B` with
`x ≤ α x`. -/
theorem exists_injective_le_of_isUpperSet [Finite ι] {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) :
    ∃ α : {x | x ∈ A ∧ xᶜ ∈ B} → ι → Bool, Function.Injective α ∧
      ∀ x, α x ∈ A ∩ B ∧ x.val ≤ α x := by
  classical
  have := Fintype.ofFinite ι
  -- the ones of `x` certify `A`, and the zeros certify the decreasing event opposite to `B`
  obtain ⟨α, -, hα, -, h, -⟩ := exists_injective_of_certifies (A := A) (B := {x | xᶜ ∈ B})
    (S := {x | x ∈ A ∧ xᶜ ∈ B}) (K := fun x => ({i | x.val i = true} : Finset ι))
    (fun x y hy => hA (fun i => Bool.le_iff_imp.2 fun hi => (hy i (by simpa using hi)).trans hi)
      x.property.1)
    fun x y hy => hB (compl_le_compl fun i => Bool.le_iff_imp.2 fun hi => by
      by_contra hne
      exact hne ((hy i (by simpa using hne)).symm.trans hi)) x.property.2
  refine ⟨α, hα, fun x => ⟨⟨(h x).1.1, by simpa using (h x).1.2⟩, fun i => ?_⟩⟩
  exact Bool.le_iff_imp.2 fun hi => ((h x).2 i (by simpa using hi)).trans hi

omit [Fintype ι] [DecidableEq ι] in
/-- **Harris' inequality, cardinality form**: for increasing events `A` and `B`, the points of `A`
whose opposite point lies in `B` are at most as many as the points of `A ∩ B`. -/
theorem ncard_inter_compl_le_ncard_inter [Finite ι] {A B : Set (ι → Bool)} (hA : IsUpperSet A)
    (hB : IsUpperSet B) : {x | x ∈ A ∧ xᶜ ∈ B}.ncard ≤ (A ∩ B).ncard := by
  obtain ⟨α, hα, h⟩ := exists_injective_le_of_isUpperSet hA hB
  have := Nat.card_le_card_of_injective (fun x => (⟨α x, (h x).1⟩ : ↥(A ∩ B)))
    fun x y hxy => hα (congrArg Subtype.val hxy)
  simpa only [Nat.card_coe_set_eq] using this

end BernoulliCube
