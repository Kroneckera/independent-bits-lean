/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Arrows
public import PosetLaws.Tools.LinearAlgebra.BlockIndependent

/-!
# Passes between the three sets of a triple

A *pass* from place `i` to place `j` moves some of the elements that lie in the `i`-th set of a
triple of finite sets and not in the `j`-th set from the `i`-th set to the `j`-th one. Modulo 2 the
passes are matrices (`pass i j`), indexed by all triples of subsets of a finite set; a pass does
not change the profile, so these matrices are block matrices with one block for every profile.
Every move here acts on each element ("bit") separately, so its matrix is a product of one-bit
tables (`bitwise`), and an identity between moves has to be checked for one bit only
(`bitwise_mul`).

Statements in words, modulo 2:
* the same pass twice is the same as doing nothing (`pass_mul_self`);
* an arrow, that is, a pass from the first to the second set and then one from the second to the
  third, followed by the companion (rotate, then two passes into the second and the third place)
  only passes bits into the first set (`arrowMatrix_mul_companionMatrix`);
* the passes from place `1` to `2`, from `2` to `3` and again from `1` to `2` only pass bits into
  the third set (`pass_mul_pass_mul_pass`);
* the sets that contain one another on the way (`subset_of_arrowMatrix_ne_zero`,
  `subset_of_companionMatrix_ne_zero`);
* the rows of the arrow matrix that belong to the strict triples of an increasing map into `Mₖ`,
  restricted to the receivers, are linearly independent (`linearIndepOn_arrowRow_strict`). This is
  `linearIndependent_arrow` for all profiles together.

The places are numbered `0, 1, 2` in the code.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Matrix PosetLaws.Tools

/-! ### One bit -/

/-- Whether a bit lies in the set at place `j`, from its memberships in the three sets. -/
def slot (x : Bool × Bool × Bool) (j : Fin 3) : Bool :=
  match j with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2

/-- The one-bit table of a pass from place `i` to place `j`: nothing changes, or, if the bit lies at
`i` and not at `j`, its memberships at these two places are exchanged. -/
def passSite (i j : Fin 3) : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2) :=
  .of fun x y => if y = x ∨ slot x i ∧ ¬slot x j ∧
    y = (slot x (Equiv.swap i j 0), slot x (Equiv.swap i j 1), slot x (Equiv.swap i j 2))
    then 1 else 0

/-- The one-bit table of the rotation `(b, y, t) ↦ (t, b, y)`. -/
def rotationSite : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2) :=
  .of fun x y => if y = (x.2.2, x.1, x.2.1) then 1 else 0

/-! ### Moves that act on every bit -/

variable {C : Type*} [DecidableEq C]

/-- The memberships of a bit in the three sets of a triple. -/
def memberships (s : Finset C × Finset C × Finset C) (c : C) : Bool × Bool × Bool :=
  (decide (c ∈ s.1), decide (c ∈ s.2.1), decide (c ∈ s.2.2))

variable [Fintype C]

/-- A triple of sets is given by the memberships of all bits. -/
def tripleEquiv : Finset C × Finset C × Finset C ≃ (C → Bool × Bool × Bool) where
  toFun := memberships
  invFun x := (univ.filter fun c => (x c).1, univ.filter fun c => (x c).2.1,
    univ.filter fun c => (x c).2.2)
  left_inv s := by simp [memberships]
  right_inv x := funext fun c => by simp [memberships]

/-- Matrices modulo 2 whose rows and columns are the triples of subsets of `C`. -/
abbrev TripleMatrix (C : Type*) :=
  Matrix (Finset C × Finset C × Finset C) (Finset C × Finset C × Finset C) (ZMod 2)

/-- The matrix modulo 2 of the move that acts on every bit by the table `M`. -/
def bitwise (M : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2)) : TripleMatrix C :=
  .of fun s t => ∏ c, M (memberships s c) (memberships t c)

/-- **One bit at a time**: the product of two moves is the move of the product of the tables. -/
theorem bitwise_mul (M N : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2)) :
    bitwise (C := C) (M * N) = bitwise M * bitwise N := by
  ext s u
  simp only [bitwise, of_apply, Matrix.mul_apply, Fintype.prod_sum, ← prod_mul_distrib]
  exact (tripleEquiv.sum_comp fun x : C → Bool × Bool × Bool =>
    ∏ c, M (memberships s c) (x c) * N (x c) (memberships u c)).symm

/-- The identity table gives the identity. -/
theorem bitwise_one : bitwise (C := C) 1 = 1 := by
  ext s t
  simp only [bitwise, of_apply, Matrix.one_apply, prod_boole, mem_univ, true_implies]
  exact if_congr ⟨fun h => tripleEquiv.injective (funext h), fun h => by simp [h]⟩ rfl rfl

/-- If the table is the indicator of a relation, then the matrix is the indicator of the relation
for all bits. -/
theorem bitwise_apply_of_eq_ite {M : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2)}
    {r : Bool × Bool × Bool → Bool × Bool × Bool → Prop} [DecidableRel r]
    (h : ∀ x y, M x y = if r x y then 1 else 0) (s t : Finset C × Finset C × Finset C) :
    bitwise M s t = if ∀ c, r (memberships s c) (memberships t c) then 1 else 0 := by
  simp only [bitwise, of_apply, h, prod_boole, mem_univ, true_implies]

/-- A nonzero entry of a move is nonzero for every bit. -/
theorem apply_ne_zero_of_bitwise_ne_zero
    {M : Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) (ZMod 2)}
    {s t : Finset C × Finset C × Finset C} (h : bitwise M s t ≠ 0) (c : C) :
    M (memberships s c) (memberships t c) ≠ 0 :=
  prod_ne_zero_iff.1 h c (mem_univ c)

/-! ### The moves -/

/-- The matrix modulo 2 of a pass from place `i` to place `j`. -/
def pass (i j : Fin 3) : TripleMatrix C :=
  bitwise (passSite i j)

/-- The matrix of an arrow: a pass from the first set to the second one, and then a pass from the
second set to the third one. -/
def arrowMatrix : TripleMatrix C :=
  pass 0 1 * pass 1 2

/-- The matrix of the companion: rotate `(b, y, t) ↦ (t, b, y)`, pass bits from the third set to the
second one, and then from the first set to the third one. -/
def companionMatrix : TripleMatrix C :=
  bitwise rotationSite * pass 2 1 * pass 0 2

/-- **The same pass twice** is the same as doing nothing. -/
theorem pass_mul_self {i j : Fin 3} (h : i ≠ j) : pass (C := C) i j * pass i j = 1 := by
  have key : ∀ i j, i ≠ j → passSite i j * passSite i j = 1 := by decide +kernel
  rw [pass, ← bitwise_mul, key i j h, bitwise_one]

/-- **An arrow followed by the companion** only passes bits into the first set. -/
theorem arrowMatrix_mul_companionMatrix :
    arrowMatrix (C := C) * companionMatrix = pass 1 0 * pass 2 0 := by
  have key : passSite 0 1 * passSite 1 2 * (rotationSite * passSite 2 1 * passSite 0 2) =
      passSite 1 0 * passSite 2 0 := by decide +kernel
  simp only [arrowMatrix, companionMatrix, pass, ← bitwise_mul, key]

/-- **Three passes** from place `1` to `2`, from `2` to `3` and again from `1` to `2` only pass bits
into the third set. -/
theorem pass_mul_pass_mul_pass :
    pass (C := C) 0 1 * pass 1 2 * pass 0 1 = pass 0 2 * pass 1 2 := by
  have key : passSite 0 1 * passSite 1 2 * passSite 0 1 = passSite 0 2 * passSite 1 2 := by
    decide +kernel
  simp only [pass, ← bitwise_mul, key]

/-- **Along an arrow** the first set only loses bits and the third set only gains bits. -/
theorem subset_of_arrowMatrix_ne_zero {s t : Finset C × Finset C × Finset C}
    (h : arrowMatrix s t ≠ 0) : t.1 ⊆ s.1 ∧ s.2.2 ⊆ t.2.2 := by
  have key : ∀ x y, (passSite 0 1 * passSite 1 2) x y ≠ 0 → (y.1 → x.1) ∧ (x.2.2 → y.2.2) := by
    decide +kernel
  rw [arrowMatrix, pass, pass, ← bitwise_mul] at h
  have h := fun c => key _ _ (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [memberships, decide_eq_true_eq] at h
  exact ⟨fun c => (h c).1, fun c => (h c).2⟩

/-- **Along the companion** the first set goes into the second one, and the first set of the result
comes from the third set. -/
theorem subset_of_companionMatrix_ne_zero {s t : Finset C × Finset C × Finset C}
    (h : companionMatrix s t ≠ 0) : s.1 ⊆ t.2.1 ∧ t.1 ⊆ s.2.2 := by
  have key : ∀ x y, (rotationSite * passSite 2 1 * passSite 0 2) x y ≠ 0 →
      (x.1 → y.2.1) ∧ (y.1 → x.2.2) := by
    decide +kernel
  rw [companionMatrix, pass, pass, ← bitwise_mul, ← bitwise_mul] at h
  have h := fun c => key _ _ (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [memberships, decide_eq_true_eq] at h
  exact ⟨fun c => (h c).1, fun c => (h c).2⟩

/-- Two passes into the third set take bits from the first two sets and give none back. -/
theorem subset_of_pass_mul_pass_ne_zero {s t : Finset C × Finset C × Finset C}
    (h : (pass 0 2 * pass 1 2 : TripleMatrix C) s t ≠ 0) :
    t.1 ⊆ s.1 ∧ t.2.1 ⊆ s.2.1 ∧ s.2.2 ⊆ t.2.2 := by
  have key : ∀ x y, (passSite 0 2 * passSite 1 2) x y ≠ 0 →
      (y.1 → x.1) ∧ (y.2.1 → x.2.1) ∧ (x.2.2 → y.2.2) := by
    decide +kernel
  rw [pass, pass, ← bitwise_mul] at h
  have h := fun c => key _ _ (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [memberships, decide_eq_true_eq] at h
  exact ⟨fun c => (h c).1, fun c => (h c).2.1, fun c => (h c).2.2⟩

/-- The entries of a pass from the first set to the second one. -/
theorem pass_zero_one_apply (s t : Finset C × Finset C × Finset C) :
    pass 0 1 s t = if s.1 ∩ s.2.1 = t.1 ∩ t.2.1 ∧ s.1 ∪ s.2.1 = t.1 ∪ t.2.1 ∧ s.2.1 ⊆ t.2.1 ∧
      s.2.2 = t.2.2 then 1 else 0 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool, passSite 0 1 z.1 z.2 =
      if (z.1.1 && z.1.2.1) = (z.2.1 && z.2.2.1) ∧ (z.1.1 || z.1.2.1) = (z.2.1 || z.2.2.1) ∧
        (z.1.2.1 → z.2.2.1) ∧ z.1.2.2 = z.2.2.2 then 1 else 0 := by
    decide +kernel
  rw [pass, bitwise_apply_of_eq_ite fun x y => key (x, y)]
  refine if_congr ?_ rfl rfl
  simp only [memberships, ← Bool.decide_and, ← Bool.decide_or, decide_eq_decide, decide_eq_true_eq,
    forall_and, Finset.ext_iff, subset_iff, mem_inter, mem_union]

/-- The entries of a pass from the second set to the third one: the first set is not touched. -/
theorem fst_eq_of_pass_one_two_ne_zero {s t : Finset C × Finset C × Finset C}
    (h : pass 1 2 s t ≠ 0) : t.1 = s.1 := by
  have key : ∀ z : (Bool × Bool × Bool) × Bool × Bool × Bool,
      passSite 1 2 z.1 z.2 ≠ 0 → z.2.1 = z.1.1 := by
    decide +kernel
  have h := fun c => key (_, _) (apply_ne_zero_of_bitwise_ne_zero h c)
  simp only [decide_eq_decide] at h
  exact Finset.ext h

/-- The entries of two passes into the first set: the other two sets only lose bits, and the profile
does not change. -/
theorem pass_one_zero_mul_pass_two_zero_apply (s t : Finset C × Finset C × Finset C) :
    (pass 1 0 * pass 2 0 : TripleMatrix C) s t = if (∀ c, multiplicity t c = multiplicity s c) ∧
      t.2.1 ⊆ s.2.1 ∧ t.2.2 ⊆ s.2.2 then 1 else 0 := by
  have key : ∀ x y, (passSite 1 0 * passSite 2 0) x y =
      if (((if y.1 then 1 else 0) + (if y.2.1 then 1 else 0) + if y.2.2 then 1 else 0 : ℕ) =
        (if x.1 then 1 else 0) + (if x.2.1 then 1 else 0) + if x.2.2 then 1 else 0) ∧
        (y.2.1 → x.2.1) ∧ (y.2.2 → x.2.2) then 1 else 0 := by
    decide +kernel
  rw [pass, pass, ← bitwise_mul, bitwise_apply_of_eq_ite key]
  refine if_congr ?_ rfl rfl
  simp only [memberships, decide_eq_true_eq, forall_and, subset_iff, multiplicity]

/-! ### Rows of arrows on the receivers -/

variable {k : ℕ}

/-- The arrows from the triple `s` to the *receivers* of `f`, the triples with values `⊥` at the
first place and `⊤` at the third, as a vector modulo 2. -/
def arrowRow (f : Finset C → Mk k) (s t : Finset C × Finset C × Finset C) : ZMod 2 :=
  if f t.1 = .bot ∧ f t.2.2 = .top then arrowMatrix s t else 0

/-- The arrow matrix in terms of the states of two triples. -/
theorem arrowMatrix_apply (s t : Finset C × Finset C × Finset C) :
    arrowMatrix s t =
      if profileOf s = profileOf t then arrow (profileOf s) (siteOf s) (siteOf t) else 0 := by
  have key : ∀ x y : Bool × Bool × Bool, (passSite 0 1 * passSite 1 2) x y =
      if bitMult x.1 x.2.1 x.2.2 = bitMult y.1 y.2.1 y.2.2 then
        arrowSite (bitMult x.1 x.2.1 x.2.2) (bitSite x.1 x.2.1 x.2.2) (bitSite y.1 y.2.1 y.2.2)
      else 0 := by
    decide +kernel
  rw [arrowMatrix, pass, pass, ← bitwise_mul]
  simp only [bitwise, of_apply, key]
  split_ifs with h
  · exact prod_congr rfl fun c _ => ite_eq_left (congrFun h c)
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)

/-- The arrow matrix is nonzero only along arrows. -/
theorem isArrow_of_arrowMatrix_ne_zero {s t : Finset C × Finset C × Finset C}
    (h : arrowMatrix s t ≠ 0) : IsArrow s t := by
  rw [arrowMatrix_apply] at h
  obtain ⟨hp, h⟩ := ite_ne_right_iff.1 h
  obtain ⟨h0, h1, h2⟩ := placed_siteOf t
  have ht : tripleOf (profileOf s) (siteOf t) = t := by rw [hp, tripleOf, h0, h1, h2]
  exact ht ▸ isArrow_tripleOf h

/-- **Strict triples are independent on the receivers**, for all profiles together. -/
theorem linearIndepOn_arrowRow_strict {f : Finset C → Mk k} (hf : Monotone f) :
    LinearIndepOn (ZMod 2) (arrowRow f)
      {s | rowIndex (f s.2.2) < rowIndex (f s.1) ∧ rowIndex (f s.1) < rowIndex (f s.2.1)} := by
  refine linearIndepOn_of_blocks (a := profileOf) (b := profileOf) (fun s t h => ?_) fun s _ => ?_
  · rw [arrowRow, arrowMatrix_apply] at h
    exact (ite_ne_right_iff.1 (ite_ne_right_iff.1 h).2).1
  · -- a strict triple of the profile `γ` is a strict state
    set γ := profileOf s
    let e : {t | t ∈ {s : Finset C × Finset C × Finset C | rowIndex (f s.2.2) < rowIndex (f s.1) ∧
        rowIndex (f s.1) < rowIndex (f s.2.1)} ∧ profileOf t = γ} → {σ // IsStrict f γ σ} :=
      fun t => ⟨siteOf t.1, by
        obtain ⟨h0, h1, h2⟩ := placed_siteOf t.1
        rw [t.2.2] at h0 h1 h2
        rw [IsStrict, h0, h1, h2]
        exact t.2.1⟩
    have he : Function.Injective e := fun t t' h => by
      have h : siteOf t.1 = siteOf t'.1 := congrArg Subtype.val h
      obtain ⟨h0, h1, h2⟩ := placed_siteOf t.1
      obtain ⟨h0', h1', h2'⟩ := placed_siteOf t'.1
      rw [t.2.2, h] at h0 h1 h2
      rw [t'.2.2] at h0' h1' h2'
      exact Subtype.ext (Prod.ext (h0.symm.trans h0') (Prod.ext (h1.symm.trans h1')
        (h2.symm.trans h2')))
    -- the row of a strict triple, read at the receivers of the profile `γ`; a state has no meaning
    -- at a bit that lies in no set or in all sets, and there it has to be `0`
    refine LinearIndependent.of_comp (LinearMap.pi fun τ : {τ // IsReceiver f γ τ} =>
      if siteOf (tripleOf γ τ.1) = τ.1 then LinearMap.proj (tripleOf γ τ.1) else 0) ?_
    convert (linearIndependent_arrow hf γ).comp e he using 1
    funext t τ
    have key : ∀ (x y z : Bool) (m : Fin 3), arrowSite (bitMult x y z) (bitSite x y z) m ≠ 0 →
        bitSite (inPlace (bitMult x y z) m 0) (inPlace (bitMult x y z) m 1)
          (inPlace (bitMult x y z) m 2) = m := by
      decide
    simp only [Function.comp_apply, LinearMap.pi_apply]
    split_ifs with h
    · have hτ : f (tripleOf γ τ.1).1 = .bot ∧ f (tripleOf γ τ.1).2.2 = .top := τ.2
      rw [LinearMap.proj_apply, arrowRow, ite_eq_left hτ, arrowMatrix_apply, profileOf_tripleOf, h,
        ite_eq_left t.2.2, t.2.2]
    · refine (LinearMap.zero_apply _).trans (Eq.symm ?_)
      by_contra hne
      refine h (funext fun c => ?_)
      have hc := prod_ne_zero_iff.1 hne c (mem_univ c)
      have hp : γ c = bitMult (decide (c ∈ t.1.1)) (decide (c ∈ t.1.2.1)) (decide (c ∈ t.1.2.2)) :=
        (congrFun t.2.2 c).symm
      rw [hp] at hc
      simpa [siteOf, tripleOf, hp] using key _ _ _ _ hc

end PosetLaws.Mk
