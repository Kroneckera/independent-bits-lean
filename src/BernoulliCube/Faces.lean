/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Two independent points are opposite corners of a random face

Let `Ω = ∏ i, α i` be a finite product of countable sets. A *face* of `Ω` prescribes for every
coordinate `i` an unordered pair of values, which may be equal; so it is a family of elements `F i`
of `Sym2 (α i)`. The points of the face take one of the two values at every coordinate
(`facePoints`), and the *opposite corner* `oppositeCorner F u` of a point `u` of `F` takes at every
coordinate the other one. Two points `u` and `v` span exactly one face, `faceOf u v`, and `v` is the
opposite corner of `u` in it.

Let `P` be a product law on `Ω`, and let `x` and `y` be independent with the law `P`.

* `measureReal_mul_measureReal_oppositeCorner`: the probability that `x = u` and `y` is the opposite
  corner of `u` in the face `F` is the same number `faceWeight μ F` for all points `u` of `F`. So
  given the face, the point `x` is uniformly distributed on it, and `y` is the opposite corner.
* `hasSum_faceWeight_mul_sum`: `E f * E g` is the sum over the faces `F` of `faceWeight μ F` times
  the sum of `f u * g (oppositeCorner F u)` over the points `u` of `F`.
* `hasSum_faceWeight_mul_ncard`, `hasSum_faceWeight_mul_ncard_inter`: the case of two events, and of
  one event. An inequality between numbers of points that holds in every face therefore holds for
  the probabilities, for every product law.
-/

@[expose] public section

open MeasureTheory

namespace BernoulliCube

variable {ι : Type*} {α : ι → Type*}

/-! ### Faces and opposite corners -/

/-- The face that is spanned by two points: the unordered pairs of their coordinates. -/
def faceOf (u v : ∀ i, α i) (i : ι) : Sym2 (α i) :=
  s(u i, v i)

/-- The points of a face: every coordinate is one of the two values that the face allows. -/
def facePoints (F : ∀ i, Sym2 (α i)) : Set (∀ i, α i) :=
  {u | ∀ i, u i ∈ F i}

open scoped Classical in
/-- The opposite corner of a point `u` in the face `F`: every coordinate takes the other one of the
two values that the face allows. (Coordinates that do not belong to the face are kept.) -/
noncomputable def oppositeCorner (F : ∀ i, Sym2 (α i)) (u : ∀ i, α i) (i : ι) : α i :=
  if h : u i ∈ F i then Sym2.Mem.other h else u i

/-- A point of a face and its opposite corner span the face. -/
theorem faceOf_oppositeCorner {F : ∀ i, Sym2 (α i)} {u : ∀ i, α i} (hu : u ∈ facePoints F) :
    faceOf u (oppositeCorner F u) = F :=
  funext fun i => by
    rw [faceOf, oppositeCorner, dite_eq_left (hu i)]
    exact Sym2.other_spec (hu i)

/-- Two points belong to the face that they span. -/
theorem mem_facePoints_faceOf (u v : ∀ i, α i) : u ∈ facePoints (faceOf u v) :=
  fun _ => Sym2.mem_mk_left _ _

/-- In the face that is spanned by `u` and `v`, the opposite corner of `u` is `v`. -/
theorem oppositeCorner_faceOf (u v : ∀ i, α i) : oppositeCorner (faceOf u v) u = v :=
  funext fun i =>
    Sym2.congr_right.1 (congrFun (faceOf_oppositeCorner (mem_facePoints_faceOf u v)) i)

/-- The opposite corner is a point of the face. -/
theorem oppositeCorner_mem {F : ∀ i, Sym2 (α i)} {u : ∀ i, α i} (hu : u ∈ facePoints F) :
    oppositeCorner F u ∈ facePoints F := fun i => by
  have h := congrFun (faceOf_oppositeCorner hu) i
  rw [← h]
  exact Sym2.mem_mk_right _ _

/-- The opposite corner of the opposite corner is the point itself. -/
theorem oppositeCorner_oppositeCorner {F : ∀ i, Sym2 (α i)} {u : ∀ i, α i}
    (hu : u ∈ facePoints F) : oppositeCorner F (oppositeCorner F u) = u := by
  have h : faceOf (oppositeCorner F u) u = F :=
    (funext fun _ => Sym2.eq_swap).trans (faceOf_oppositeCorner hu)
  have h' := oppositeCorner_faceOf (oppositeCorner F u) u
  rwa [h] at h'

/-- The pairs of points that span the face `F` correspond to the points of `F`. -/
noncomputable def faceEquiv (F : ∀ i, Sym2 (α i)) :
    facePoints F ≃ {p : (∀ i, α i) × ∀ i, α i // faceOf p.1 p.2 = F} where
  toFun u := ⟨(u, oppositeCorner F u), faceOf_oppositeCorner u.property⟩
  invFun p := ⟨p.val.1, by
    have h := mem_facePoints_faceOf p.val.1 p.val.2
    rwa [p.property] at h⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u, v⟩, rfl⟩
    exact Subtype.ext (Prod.ext rfl (oppositeCorner_faceOf u v))

variable [Fintype ι]

omit [Fintype ι] in
/-- A face of a finite product has finitely many points. -/
instance finite_facePoints [Finite ι] (F : ∀ i, Sym2 (α i)) : Finite (facePoints F) := by
  have h : ∀ i, {a | a ∈ F i}.Finite := fun i => by
    induction F i with
    | mk a b => exact (Set.toFinite {a, b}).subset fun c hc => Sym2.mem_iff.1 hc
  exact (Set.Finite.pi' h).to_subtype

/-! ### Sums over faces -/

variable [∀ i, MeasurableSpace (α i)]

/-- The weight of a face under a product law: the product over the coordinates of the probabilities
of the two values that the face allows. -/
noncomputable def faceWeight (μ : ∀ i, Measure (α i)) (F : ∀ i, Sym2 (α i)) : ℝ :=
  ∏ i, ((F i).map fun a => (μ i).real {a}).mul

/-- The weight of a face is nonnegative. -/
theorem faceWeight_nonneg (μ : ∀ i, Measure (α i)) (F : ∀ i, Sym2 (α i)) : 0 ≤ faceWeight μ F :=
  Finset.prod_nonneg fun i _ => by
    induction F i with
    | mk a b => exact mul_nonneg measureReal_nonneg measureReal_nonneg

variable {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]

/-- **The corners of a face are equally likely.** For all points `u` of the face `F`, the product of
the probabilities of `u` and of its opposite corner is the weight of the face. -/
theorem measureReal_mul_measureReal_oppositeCorner {F : ∀ i, Sym2 (α i)} {u : ∀ i, α i}
    (hu : u ∈ facePoints F) :
    (Measure.pi μ).real {u} * (Measure.pi μ).real {oppositeCorner F u} = faceWeight μ F := by
  have h : ∀ u : ∀ i, α i, (Measure.pi μ).real {u} = ∏ i, (μ i).real {u i} := fun u => by
    simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rw [h, h, ← Finset.prod_mul_distrib, faceWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← congrFun (faceOf_oppositeCorner hu) i]
  rfl

variable [∀ i, Countable (α i)] [∀ i, MeasurableSingletonClass (α i)]

/-- An integral over a countable space is an absolutely convergent sum. -/
private theorem hasSum_measureReal_mul {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) :
    HasSum (fun x => P.real {x} * f x) (∫ x, f x ∂P) := by
  have h : Integrable f (Measure.sum fun x => P {x} • Measure.dirac x) := by
    rwa [Measure.sum_smul_dirac]
  have h' := hasSum_integral_measure h
  rw [Measure.sum_smul_dirac] at h'
  simpa only [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def] using h'

/-- The product of two integrals over a countable space as a sum over the pairs of points. -/
private theorem hasSum_measureReal_mul_mul {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : Integrable g P) :
    HasSum (fun p : Ω × Ω => P.real {p.1} * f p.1 * (P.real {p.2} * g p.2))
      ((∫ x, f x ∂P) * ∫ x, g x ∂P) := by
  have hnorm : ∀ {φ : Ω → ℝ}, Integrable φ P → Summable fun x => ‖P.real {x} * φ x‖ := fun hφ => by
    simpa only [Real.norm_eq_abs] using (hasSum_measureReal_mul hφ).summable.abs
  exact (hasSum_measureReal_mul hf).mul (hasSum_measureReal_mul hg)
    (summable_mul_of_summable_norm (hnorm hf) (hnorm hg))

/-- **Sums over faces.** For integrable functions `f` and `g` on a finite product of countable
probability spaces, the product of the two means is the sum over the faces `F` of the weight of `F`
times the sum of `f u * g u'` over the points `u` of `F`, where `u'` is the opposite corner. -/
theorem hasSum_faceWeight_mul_sum {f g : (∀ i, α i) → ℝ} (hf : Integrable f (Measure.pi μ))
    (hg : Integrable g (Measure.pi μ)) :
    HasSum (fun F => faceWeight μ F * ∑' u : facePoints F, f u * g (oppositeCorner F u))
      ((∫ x, f x ∂Measure.pi μ) * ∫ x, g x ∂Measure.pi μ) := by
  set P := Measure.pi μ
  have hsum := hasSum_measureReal_mul_mul hf hg
  rw [← (Equiv.sigmaFiberEquiv fun p : (∀ i, α i) × ∀ i, α i => faceOf p.1 p.2).hasSum_iff] at hsum
  refine hsum.sigma fun F => ?_
  rw [← (faceEquiv F).hasSum_iff, ← tsum_mul_left]
  have hterm : ∀ u : facePoints F, P.real {u.val} * f u *
      (P.real {oppositeCorner F u} * g (oppositeCorner F u)) =
        faceWeight μ F * (f u * g (oppositeCorner F u)) := fun u => by
    rw [← measureReal_mul_measureReal_oppositeCorner u.property]
    ring
  have := Fintype.ofFinite (facePoints F)
  have hfun : (fun u : facePoints F => faceWeight μ F * (f u * g (oppositeCorner F u))) =
      fun u : facePoints F => P.real {u.val} * f u *
        (P.real {oppositeCorner F u} * g (oppositeCorner F u)) := funext fun u => (hterm u).symm
  rw [hfun]
  exact (Summable.of_finite).hasSum

/-- **The probabilities of two events as a sum over faces**: `P(A) P(B)` is the sum over the faces
of the weight times the number of points of the face that lie in `A` and whose opposite corner lies
in `B`. -/
theorem hasSum_faceWeight_mul_ncard (A B : Set (∀ i, α i)) :
    HasSum (fun F => faceWeight μ F *
        ({u ∈ facePoints F | u ∈ A ∧ oppositeCorner F u ∈ B}.ncard : ℝ))
      ((Measure.pi μ).real A * (Measure.pi μ).real B) := by
  classical
  have hint : ∀ A : Set (∀ i, α i), Integrable (A.indicator (1 : (∀ i, α i) → ℝ)) (Measure.pi μ) :=
    fun A => (integrable_const (1 : ℝ)).indicator A.to_countable.measurableSet
  have h := hasSum_faceWeight_mul_sum (hint A) (hint B)
  rw [integral_indicator_one A.to_countable.measurableSet,
    integral_indicator_one B.to_countable.measurableSet] at h
  refine (congrArg (HasSum · _) (funext fun F => ?_)).mp h
  congr 1
  have := Fintype.ofFinite (facePoints F)
  have hprod : ∀ u : facePoints F, A.indicator (1 : (∀ i, α i) → ℝ) u *
      B.indicator 1 (oppositeCorner F u) =
        if u.val ∈ A ∧ oppositeCorner F u ∈ B then 1 else 0 := fun u => by
    by_cases h1 : u.val ∈ A <;> by_cases h2 : oppositeCorner F u.val ∈ B <;> simp [h1, h2]
  rw [tsum_fintype, Finset.sum_congr rfl fun u _ => hprod u, Finset.sum_boole]
  have himage : {u ∈ facePoints F | u ∈ A ∧ oppositeCorner F u ∈ B} = Subtype.val ''
      ((Finset.univ.filter fun u : facePoints F => u.val ∈ A ∧ oppositeCorner F u ∈ B :
        Finset (facePoints F)) : Set (facePoints F)) := by
    ext u
    refine ⟨fun h => ⟨⟨u, h.1⟩, by simpa using h.2, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, by simpa using hu⟩
  rw [himage, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

/-- **The probability of an event as a sum over faces**: `P(A)` is the sum over the faces of the
weight times the number of points of the face in `A`. -/
theorem hasSum_faceWeight_mul_ncard_inter (A : Set (∀ i, α i)) :
    HasSum (fun F => faceWeight μ F * ((A ∩ facePoints F).ncard : ℝ)) ((Measure.pi μ).real A) := by
  have h := hasSum_faceWeight_mul_ncard (μ := μ) A Set.univ
  rw [probReal_univ, mul_one] at h
  refine (congrArg (HasSum · _) (funext fun F => ?_)).mp h
  congr 3
  ext u
  simp [and_comm]

end BernoulliCube
