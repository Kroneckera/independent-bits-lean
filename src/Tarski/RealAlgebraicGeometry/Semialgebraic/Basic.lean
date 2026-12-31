/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.RealAlgebraicGeometry.Semialgebraic.Defs
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Basic properties of semialgebraic sets

Let `K` be a linearly ordered commutative ring (in the applications, a real closed field) and `R`
a commutative ring with a ring map to `K`. The `R`-semialgebraic subsets of `Kⁿ`
(`IsSemialgebraicIn K R`) form a Boolean algebra of sets: they contain `∅` and `univ`, and are
closed under complements, finite intersections and finite unions. They contain the sets where a
polynomial is negative, nonnegative, nonzero, or where two polynomials compare in a given way,
and the sets where the sign of a polynomial is prescribed. They are closed under preimages by
polynomial maps with coefficients in `R`, in particular under preimages by coordinate maps
`x ↦ x ∘ σ`.

Every `R`-semialgebraic set is a finite union of *basic* sets
`{x | e x = 0 ∧ ∀ q ∈ qs, 0 < q x}`, with one equation and finitely many strict inequalities
(`IsSemialgebraicIn.exists_eq_biUnion_basicSet`): the sign conditions `p ≠ 0`, `p ≤ 0` are
unions of such sets, an intersection of two basic sets is basic (since `e = 0 ∧ e' = 0` iff
`e ^ 2 + e' ^ 2 = 0` in an ordered ring), and complements of finite unions are finite
intersections.

## Main definitions

* `MvPolynomial.basicSet K e qs`: the set `{x : Kⁿ | e x = 0 ∧ ∀ q ∈ qs, 0 < q x}`.

## Main results

* `IsSemialgebraicIn.union`, `IsSemialgebraicIn.iUnion`, `IsSemialgebraicIn.iInter`: Boolean
  closure.
* `IsSemialgebraicIn.preimage_aeval`: preimages under polynomial maps.
* `IsSemialgebraicIn.exists_eq_biUnion_basicSet`: the normal form as a finite union of basic
  sets.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.3
  (semi-algebraic sets over a real closed field) and the proof of Theorem 2.92 (the normal form).
-/

@[expose] public section

open MvPolynomial Set

/-- The basic set in `Kⁿ` of an equation `e = 0` and strict inequalities `0 < q`, `q ∈ qs`. -/
def MvPolynomial.basicSet (K : Type*) {R : Type*} [CommRing K] [LT K] [CommRing R] [Algebra R K]
    {n : ℕ} (e : MvPolynomial (Fin n) R) (qs : List (MvPolynomial (Fin n) R)) :
    Set (Fin n → K) :=
  {x | aeval x e = 0 ∧ ∀ q ∈ qs, 0 < aeval x q}

variable {K : Type*} [CommRing K] {R : Type*} [CommRing R] [Algebra R K] {n m : ℕ}

namespace IsSemialgebraicIn

variable {s t : Set (Fin n → K)}

section LT

variable [LT K]

/-! ### Boolean closure -/

/-- The whole space is semialgebraic. -/
theorem univ : IsSemialgebraicIn K R (Set.univ : Set (Fin n → K)) := by
  simpa only [map_zero, ofPred_true] using zero (K := K) (0 : MvPolynomial (Fin n) R)

/-- The empty set is semialgebraic. -/
theorem empty : IsSemialgebraicIn K R (∅ : Set (Fin n → K)) := by
  simpa only [compl_univ] using (univ (R := R) (n := n)).compl

/-- Unions of two semialgebraic sets are semialgebraic. -/
theorem union (hs : IsSemialgebraicIn K R s) (ht : IsSemialgebraicIn K R t) :
    IsSemialgebraicIn K R (s ∪ t) := by
  simpa only [compl_inter, compl_compl] using (hs.compl.inter ht.compl).compl

/-- Differences of semialgebraic sets are semialgebraic. -/
theorem diff (hs : IsSemialgebraicIn K R s) (ht : IsSemialgebraicIn K R t) :
    IsSemialgebraicIn K R (s \ t) := by
  rw [Set.sdiff_eq]
  exact hs.inter ht.compl

/-- A set is semialgebraic if and only if its complement is. -/
theorem compl_iff : IsSemialgebraicIn K R sᶜ ↔ IsSemialgebraicIn K R s :=
  ⟨fun h => by simpa using h.compl, fun h => h.compl⟩

/-- Unions over a finset of semialgebraic sets are semialgebraic. -/
theorem biUnion_finset {ι : Type*} (I : Finset ι) {s : ι → Set (Fin n → K)}
    (h : ∀ i ∈ I, IsSemialgebraicIn K R (s i)) : IsSemialgebraicIn K R (⋃ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsSemialgebraicIn.empty
  | insert a I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a I)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Intersections over a finset of semialgebraic sets are semialgebraic. -/
theorem biInter_finset {ι : Type*} (I : Finset ι) {s : ι → Set (Fin n → K)}
    (h : ∀ i ∈ I, IsSemialgebraicIn K R (s i)) : IsSemialgebraicIn K R (⋂ i ∈ I, s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using IsSemialgebraicIn.univ
  | insert a I _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a I)).inter
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite unions of semialgebraic sets are semialgebraic. -/
theorem iUnion {ι : Type*} [Finite ι] {s : ι → Set (Fin n → K)}
    (h : ∀ i, IsSemialgebraicIn K R (s i)) : IsSemialgebraicIn K R (⋃ i, s i) := by
  have := Fintype.ofFinite ι
  simpa using biUnion_finset Finset.univ fun i _ => h i

/-- Finite intersections of semialgebraic sets are semialgebraic. -/
theorem iInter {ι : Type*} [Finite ι] {s : ι → Set (Fin n → K)}
    (h : ∀ i, IsSemialgebraicIn K R (s i)) : IsSemialgebraicIn K R (⋂ i, s i) := by
  have := Fintype.ofFinite ι
  simpa using biInter_finset Finset.univ fun i _ => h i

/-- Unions over a list of semialgebraic sets are semialgebraic. -/
theorem biUnion_list {ι : Type*} (l : List ι) {s : ι → Set (Fin n → K)}
    (h : ∀ i ∈ l, IsSemialgebraicIn K R (s i)) : IsSemialgebraicIn K R (⋃ i ∈ l, s i) := by
  classical
  have e : (⋃ i ∈ l, s i) = ⋃ i ∈ l.toFinset, s i := by
    ext x; simp
  rw [e]
  exact biUnion_finset _ fun i hi => h i (List.mem_toFinset.mp hi)

/-- The set where a polynomial does not vanish is semialgebraic. -/
theorem setOf_aeval_ne_zero (p : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | aeval x p ≠ 0} :=
  (zero p).compl

/-- The set where two polynomials agree is semialgebraic. -/
theorem setOf_aeval_eq (p q : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | aeval x p = aeval x q} := by
  simpa only [map_sub, sub_eq_zero] using zero (K := K) (p - q)

/-! ### Preimages -/

/-- Preimages under a polynomial map `Kⁿ → Kᵐ` with coefficients in `R`. -/
theorem preimage_aeval {s : Set (Fin m → K)} (hs : IsSemialgebraicIn K R s)
    (f : Fin m → MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R ((fun x : Fin n → K => fun i => aeval x (f i)) ⁻¹' s) := by
  induction hs with
  | pos p =>
    convert IsSemialgebraicIn.pos (aeval f p) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.comp_aeval_apply]
  | zero p =>
    convert IsSemialgebraicIn.zero (aeval f p) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.comp_aeval_apply]
  | compl _ ih =>
    rw [Set.preimage_compl]
    exact ih.compl
  | inter _ _ ih1 ih2 =>
    rw [Set.preimage_inter]
    exact ih1.inter ih2

/-- Preimages under a coordinate map `x ↦ x ∘ σ`. -/
theorem preimage_comp {s : Set (Fin m → K)} (hs : IsSemialgebraicIn K R s)
    (σ : Fin m → Fin n) :
    IsSemialgebraicIn K R ((fun x : Fin n → K => x ∘ σ) ⁻¹' s) := by
  have e : (fun x : Fin n → K => x ∘ σ) =
      fun x : Fin n → K => fun i => aeval x (X (σ i) : MvPolynomial (Fin n) R) := by
    funext x i
    simp
  rw [e]
  exact hs.preimage_aeval _

/-! ### Change of coefficients -/

/-- An `R`-semialgebraic set is `S`-semialgebraic for every `R`-algebra `S` mapping to `K`
compatibly. -/
theorem of_isScalarTower (S : Type*) [CommRing S] [Algebra R S] [Algebra S K]
    [IsScalarTower R S K] (hs : IsSemialgebraicIn K R s) : IsSemialgebraicIn K S s := by
  have key : ∀ (x : Fin n → K) (q : MvPolynomial (Fin n) R),
      aeval x (MvPolynomial.map (algebraMap R S) q) = aeval x q := fun x q => by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      IsScalarTower.algebraMap_eq R S K]
  induction hs with
  | pos p =>
    convert IsSemialgebraicIn.pos (R := S) (MvPolynomial.map (algebraMap R S) p) using 1
    ext x
    simp only [Set.mem_ofPred_eq, key]
  | zero p =>
    convert IsSemialgebraicIn.zero (R := S) (MvPolynomial.map (algebraMap R S) p) using 1
    ext x
    simp only [Set.mem_ofPred_eq, key]
  | compl _ ih => exact ih.compl
  | inter _ _ ih1 ih2 => exact ih1.inter ih2

end LT

section LinearOrder

variable [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Sign conditions on polynomials -/

/-- The set where a polynomial is negative is semialgebraic. -/
theorem setOf_aeval_neg (p : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | aeval x p < 0} := by
  simpa only [map_neg, neg_pos] using pos (K := K) (-p)

/-- The set where a polynomial is nonnegative is semialgebraic. -/
theorem setOf_aeval_nonneg (p : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | 0 ≤ aeval x p} := by
  simpa only [compl_ofPred, not_lt] using (setOf_aeval_neg (K := K) p).compl

/-- The set where one polynomial is less than another is semialgebraic. -/
theorem setOf_aeval_lt (p q : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | aeval x p < aeval x q} := by
  simpa only [map_sub, sub_pos] using pos (K := K) (q - p)

/-- The set where one polynomial is at most another is semialgebraic. -/
theorem setOf_aeval_le (p q : MvPolynomial (Fin n) R) :
    IsSemialgebraicIn K R {x : Fin n → K | aeval x p ≤ aeval x q} := by
  simpa only [map_sub, sub_nonneg] using setOf_aeval_nonneg (K := K) (q - p)

/-- The set where a polynomial has a given sign is semialgebraic. -/
theorem setOf_sign_aeval_eq (p : MvPolynomial (Fin n) R) (σ : SignType) :
    IsSemialgebraicIn K R {x : Fin n → K | SignType.sign (aeval x p) = σ} := by
  cases σ
  · simpa only [SignType.zero_eq_zero, sign_eq_zero_iff] using zero (K := K) p
  · simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using setOf_aeval_neg (K := K) p
  · simpa only [SignType.pos_eq_one, sign_eq_one_iff] using pos (K := K) p

end LinearOrder

end IsSemialgebraicIn

/-! ### Basic sets and the normal form -/

namespace MvPolynomial

section LT

variable [LT K]

/-- Membership in a basic set. -/
theorem mem_basicSet {e : MvPolynomial (Fin n) R} {qs : List (MvPolynomial (Fin n) R)}
    {x : Fin n → K} : x ∈ basicSet K e qs ↔ aeval x e = 0 ∧ ∀ q ∈ qs, 0 < aeval x q :=
  Iff.rfl

/-- Basic sets are semialgebraic. -/
theorem isSemialgebraicIn_basicSet (e : MvPolynomial (Fin n) R)
    (qs : List (MvPolynomial (Fin n) R)) : IsSemialgebraicIn K R (basicSet K e qs) := by
  induction qs with
  | nil => simpa [basicSet] using IsSemialgebraicIn.zero (K := K) e
  | cons q qs ih =>
    convert ih.inter (IsSemialgebraicIn.pos q) using 1
    ext x
    simp only [basicSet, mem_inter_iff, Set.mem_ofPred_eq, List.forall_mem_cons]
    tauto

end LT

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The intersection of two basic sets is basic. -/
theorem basicSet_inter_basicSet (e e' : MvPolynomial (Fin n) R)
    (qs qs' : List (MvPolynomial (Fin n) R)) :
    basicSet K e qs ∩ basicSet K e' qs' = basicSet K (e ^ 2 + e' ^ 2) (qs ++ qs') := by
  ext x
  simp only [basicSet, mem_inter_iff, Set.mem_ofPred_eq, map_add, map_pow, sq_add_sq_eq_zero,
    List.mem_append, or_imp, forall_and]
  tauto

/-- The complement of a basic set is a finite union of basic sets. -/
theorem exists_compl_basicSet_eq_biUnion (e : MvPolynomial (Fin n) R)
    (qs : List (MvPolynomial (Fin n) R)) :
    ∃ l : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R)),
      (basicSet K e qs)ᶜ = ⋃ b ∈ l, basicSet K b.1 b.2 := by
  refine ⟨(0, [e]) :: (0, [-e]) :: qs.flatMap (fun q => [(q, []), (0, [-q])]), ?_⟩
  ext x
  simp only [basicSet, mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_lt,
    List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
    map_zero, forall_eq, true_and, map_neg, Left.neg_pos_iff, iUnion_exists, biUnion_and',
    IsEmpty.forall_iff, implies_true, and_true, iUnion_iUnion_eq_left, mem_union, mem_iUnion,
    exists_prop]
  constructor
  · intro h
    rcases lt_trichotomy (aeval x e) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · obtain ⟨q, hq, hle⟩ := h h1
      exact Or.inr (Or.inr ⟨q, hq, Or.comm.mp hle.lt_or_eq⟩)
    · exact Or.inl h1
  · rintro (h1 | h1 | ⟨q, hq, h1⟩) h0
    · exact (h0 ▸ h1).false.elim
    · exact (h0 ▸ h1).false.elim
    · exact ⟨q, hq, h1.elim le_of_eq le_of_lt⟩

/-- An intersection of two finite unions of basic sets is a finite union of basic sets. -/
theorem exists_inter_biUnion_basicSet
    (l₁ l₂ : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R))) :
    ∃ m : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R)),
      (⋃ b ∈ l₁, basicSet K b.1 b.2) ∩ (⋃ b ∈ l₂, basicSet K b.1 b.2) =
        ⋃ b ∈ m, basicSet K b.1 b.2 := by
  refine ⟨l₁.flatMap (fun b₁ => l₂.map (fun b₂ => (b₁.1 ^ 2 + b₂.1 ^ 2, b₁.2 ++ b₂.2))), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, exists_prop, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨b₁, hb₁, hx₁⟩, ⟨b₂, hb₂, hx₂⟩⟩
    refine ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
    rw [← basicSet_inter_basicSet]
    exact ⟨hx₁, hx₂⟩
  · rintro ⟨_, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, hx⟩
    rw [← basicSet_inter_basicSet] at hx
    exact ⟨⟨b₁, hb₁, hx.1⟩, ⟨b₂, hb₂, hx.2⟩⟩

/-- The complement of a finite union of basic sets is a finite union of basic sets. -/
theorem exists_compl_biUnion_basicSet
    (l : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R))) :
    ∃ m : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R)),
      (⋃ b ∈ l, basicSet K b.1 b.2)ᶜ = ⋃ b ∈ m, basicSet K b.1 b.2 := by
  induction l with
  | nil =>
    refine ⟨[(0, [])], ?_⟩
    ext x
    simp [basicSet]
  | cons c l ih =>
    obtain ⟨m₁, h₁⟩ := exists_compl_basicSet_eq_biUnion (K := K) c.1 c.2
    obtain ⟨m₂, h₂⟩ := ih
    obtain ⟨m, hm⟩ := exists_inter_biUnion_basicSet (K := K) m₁ m₂
    refine ⟨m, ?_⟩
    have hc : (⋃ b ∈ c :: l, basicSet K b.1 b.2) =
        basicSet K c.1 c.2 ∪ ⋃ b ∈ l, basicSet K b.1 b.2 := by
      simp
    rw [hc, Set.compl_union, h₁, h₂]
    exact hm

end MvPolynomial

namespace IsSemialgebraicIn

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Normal form**: every `R`-semialgebraic set is a finite union of basic sets. -/
theorem exists_eq_biUnion_basicSet {s : Set (Fin n → K)} (hs : IsSemialgebraicIn K R s) :
    ∃ l : List (MvPolynomial (Fin n) R × List (MvPolynomial (Fin n) R)),
      s = ⋃ b ∈ l, basicSet K b.1 b.2 := by
  induction hs with
  | pos p => exact ⟨[(0, [p])], by ext x; simp [basicSet]⟩
  | zero p => exact ⟨[(p, [])], by ext x; simp [basicSet]⟩
  | compl hs ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := exists_compl_biUnion_basicSet (K := K) l
    exact ⟨m, by rw [hl, hm]⟩
  | inter hs ht ih₁ ih₂ =>
    obtain ⟨l₁, h₁⟩ := ih₁
    obtain ⟨l₂, h₂⟩ := ih₂
    obtain ⟨m, hm⟩ := exists_inter_biUnion_basicSet (K := K) l₁ l₂
    exact ⟨m, by rw [h₁, h₂]; exact hm⟩

end IsSemialgebraicIn
