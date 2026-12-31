/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import BernoulliCube.Measure
public import Mathlib.Probability.ProductMeasure

/-!
# Disjoint occurrence on countable products

Outline: `GUIDE.md` §14.

Certificates are finite, so the disjoint occurrence of finitely many arbitrary events on a
countable product is the limit of events on finite products.

* `certifying A F`: the partial points on the finite set `F` of coordinates that force the event
  `A`. For an increasing event on the Boolean cube these are the partial points that lie in `A`
  when all coordinates outside `F` are closed (`IsUpperSet.mem_certifying_iff`).
* `restrict_mem_boxAll_certifying_iff`: the events `certifying (A j) F` occur disjointly on the
  product over `F` exactly when the events `A j` have disjoint certificates inside `F`.
* `boxAll_eq_iUnion_restrict_preimage`: `boxAll A` is the union of these events over all `F`; the
  union is increasing (`monotone_restrict_preimage_boxAll`).
* `measurableSet_boxAll`: the disjoint occurrence of a finite family of arbitrary events is
  measurable.
* `infinitePi_boxAll_eq_iSup`, `tendsto_pi_boxAll_certifying`,
  `tendsto_pi_real_boxAll_certifying`: the probability of `boxAll A` under a product measure is the
  supremum, and the limit along `atTop : Filter (Finset ι)`, of the probabilities of the disjoint
  occurrences of `certifying (A j) F` on the finite products. `tendsto_bernProb_boxAll_certifying`
  is the case of a Bernoulli product.

An inequality between continuous functions of finitely many such probabilities passes from finite
to countable products by `le_of_tendsto_of_tendsto'`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace BernoulliCube

variable {ι : Type*} {α : ι → Type*} {J : Type*}

/-! ### Certificates inside a finite set of coordinates -/

/-- The partial points on the finite set `F` of coordinates that force the event `A`: every
extension of them lies in `A`. -/
def certifying (A : Set (∀ i, α i)) (F : Finset ι) : Set (∀ i : F, α i) :=
  {y | ∀ x, F.restrict x = y → x ∈ A}

/-- Membership in `certifying`. -/
theorem mem_certifying {A : Set (∀ i, α i)} {F : Finset ι} {y : ∀ i : F, α i} :
    y ∈ certifying A F ↔ ∀ x, F.restrict x = y → x ∈ A :=
  Iff.rfl

/-- The restriction of `x` to `F` forces `A` exactly when `F` certifies `A` at `x`. -/
theorem restrict_mem_certifying_iff {A : Set (∀ i, α i)} {F : Finset ι} {x : ∀ i, α i} :
    F.restrict x ∈ certifying A F ↔ Certifies A F x :=
  forall_congr' fun _ => by simp [funext_iff]

/-- A point whose restriction forces `A` lies in `A`. -/
theorem restrict_preimage_certifying_subset (A : Set (∀ i, α i)) (F : Finset ι) :
    F.restrict ⁻¹' certifying A F ⊆ A :=
  fun _ hx => hx _ rfl

/-- `certifying` is monotone in the event. -/
theorem certifying_mono {A B : Set (∀ i, α i)} (h : A ⊆ B) (F : Finset ι) :
    certifying A F ⊆ certifying B F :=
  fun _ hy x hx => h (hy x hx)

/-- For an increasing event it suffices to test the extension by closed coordinates. -/
theorem _root_.IsUpperSet.mem_certifying_iff [DecidableEq ι] {A : Set (ι → Bool)}
    (hA : IsUpperSet A) {F : Finset ι} {y : F → Bool} :
    y ∈ certifying A F ↔ (fun i => if h : i ∈ F then y ⟨i, h⟩ else false) ∈ A := by
  refine ⟨fun h => h _ (funext fun i => by simp), fun h x hx => hA (fun i => ?_) h⟩
  by_cases hi : i ∈ F
  · simp [← hx, hi]
  · simp [hi]

/-- The partial points that force an increasing event form an increasing event. -/
theorem _root_.IsUpperSet.certifying {A : Set (ι → Bool)} (hA : IsUpperSet A) (F : Finset ι) :
    IsUpperSet (certifying A F) := by
  classical
  intro y z hyz hy
  rw [hA.mem_certifying_iff] at hy ⊢
  refine hA (fun i => ?_) hy
  by_cases hi : i ∈ F
  · simpa [hi] using hyz ⟨i, hi⟩
  · simp [hi]

/-- The events `certifying (A j) F` occur disjointly on the product over `F` exactly when the
events `A j` have pairwise disjoint certificates inside `F`. -/
theorem restrict_mem_boxAll_certifying_iff {A : J → Set (∀ i, α i)} {F : Finset ι}
    {x : ∀ i, α i} :
    F.restrict x ∈ boxAll (fun j => certifying (A j) F) ↔
      ∃ K : J → Finset ι, Pairwise (Function.onFun Disjoint K) ∧
        ∀ j, K j ⊆ F ∧ Certifies (A j) (K j) x := by
  classical
  constructor
  · rintro ⟨K, hK, h⟩
    refine ⟨fun j => (K j).map (.subtype _), fun i j hij => ?_, fun j => ⟨?_, fun y hy => ?_⟩⟩
    · exact (Finset.disjoint_map _).2 (hK hij)
    · exact Finset.map_subtype_subset (K j)
    · exact h j (F.restrict y) (fun i hi => hy i (Finset.mem_map_of_mem _ hi)) y rfl
  · rintro ⟨K, hK, h⟩
    refine ⟨fun j => (K j).subtype (· ∈ F), fun i j hij => ?_, fun j y hy z hz => ?_⟩
    · exact Finset.disjoint_left.2 fun a hi hj =>
        Finset.disjoint_left.1 (hK hij) (Finset.mem_subtype.1 hi) (Finset.mem_subtype.1 hj)
    · exact (h j).2 z fun i hi =>
        (congrFun hz ⟨i, (h j).1 hi⟩).trans (hy ⟨i, _⟩ (Finset.mem_subtype.2 hi))

/-- A larger finite set of coordinates leaves more room for disjoint certificates. -/
theorem monotone_restrict_preimage_boxAll (A : J → Set (∀ i, α i)) :
    Monotone fun F : Finset ι => F.restrict ⁻¹' boxAll fun j => certifying (A j) F := by
  intro F G hFG x hx
  obtain ⟨K, hK, h⟩ := restrict_mem_boxAll_certifying_iff.1 hx
  exact restrict_mem_boxAll_certifying_iff.2 ⟨K, hK, fun j => ⟨(h j).1.trans hFG, (h j).2⟩⟩

/-- The disjoint occurrence of a finite family of events is the union, over the finite sets `F` of
coordinates, of the disjoint occurrences with all certificates inside `F`. -/
theorem boxAll_eq_iUnion_restrict_preimage [Finite J] (A : J → Set (∀ i, α i)) :
    boxAll A = ⋃ F : Finset ι, F.restrict ⁻¹' boxAll fun j => certifying (A j) F := by
  classical
  cases nonempty_fintype J
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage, restrict_mem_boxAll_certifying_iff]
  constructor
  · rintro ⟨K, hK, h⟩
    exact ⟨Finset.univ.biUnion K, K, hK,
      fun j => ⟨Finset.subset_biUnion_of_mem K (Finset.mem_univ j), h j⟩⟩
  · rintro ⟨F, K, hK, h⟩
    exact ⟨K, hK, fun j => (h j).2⟩

/-! ### Measurability and probabilities -/

variable [Countable ι] [∀ i, Countable (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSingletonClass (α i)] [Finite J]

/-- The disjoint occurrence of a finite family of arbitrary events on a countable product of
countable spaces is measurable. -/
theorem measurableSet_boxAll (A : J → Set (∀ i, α i)) : MeasurableSet (boxAll A) := by
  rw [boxAll_eq_iUnion_restrict_preimage]
  exact .iUnion fun F => F.measurable_restrict (.of_discrete)

variable (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Countable ι] [Finite J] in
/-- The probability of a disjoint occurrence with all certificates inside `F` is a probability on
the finite product over `F`. -/
theorem infinitePi_restrict_preimage_boxAll (A : J → Set (∀ i, α i)) (F : Finset ι) :
    Measure.infinitePi μ (F.restrict ⁻¹' boxAll fun j => certifying (A j) F) =
      Measure.pi (fun i : F => μ i) (boxAll fun j => certifying (A j) F) :=
  Measure.infinitePi_cylinder μ .of_discrete

omit [Countable ι] in
/-- The partial points that force `A` have at most the probability of `A`. -/
theorem pi_certifying_le_infinitePi (A : Set (∀ i, α i)) (F : Finset ι) :
    Measure.pi (fun i : F => μ i) (certifying A F) ≤ Measure.infinitePi μ A :=
  (Measure.infinitePi_cylinder μ .of_discrete).symm.trans_le
    (measure_mono (restrict_preimage_certifying_subset A F))

/-- The probabilities of the disjoint occurrences of `certifying (A j) F` on the finite products
over `F` tend to the probability of the disjoint occurrence of the events `A j` on the countable
product. -/
theorem tendsto_pi_boxAll_certifying (A : J → Set (∀ i, α i)) :
    Tendsto (fun F : Finset ι =>
        Measure.pi (fun i : F => μ i) (boxAll fun j => certifying (A j) F))
      atTop (𝓝 (Measure.infinitePi μ (boxAll A))) := by
  rw [boxAll_eq_iUnion_restrict_preimage]
  simp only [← infinitePi_restrict_preimage_boxAll]
  exact tendsto_measure_iUnion_atTop (monotone_restrict_preimage_boxAll A)

/-- The probability of the disjoint occurrence of a finite family of events on a countable product
is the supremum of those of the disjoint occurrences of `certifying (A j) F` on the finite products
over `F`. -/
theorem infinitePi_boxAll_eq_iSup (A : J → Set (∀ i, α i)) :
    Measure.infinitePi μ (boxAll A) =
      ⨆ F : Finset ι, Measure.pi (fun i : F => μ i) (boxAll fun j => certifying (A j) F) := by
  simp only [← infinitePi_restrict_preimage_boxAll]
  rw [boxAll_eq_iUnion_restrict_preimage, (monotone_restrict_preimage_boxAll A).measure_iUnion]

/-- `tendsto_pi_boxAll_certifying` for real-valued probabilities. -/
theorem tendsto_pi_real_boxAll_certifying (A : J → Set (∀ i, α i)) :
    Tendsto (fun F : Finset ι =>
        (Measure.pi fun i : F => μ i).real (boxAll fun j => certifying (A j) F))
      atTop (𝓝 ((Measure.infinitePi μ).real (boxAll A))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_pi_boxAll_certifying μ A)

/-- `tendsto_pi_real_boxAll_certifying` for `k` copies of one event. -/
theorem tendsto_pi_real_boxPow_certifying (A : Set (∀ i, α i)) (k : ℕ) :
    Tendsto (fun F : Finset ι => (Measure.pi fun i : F => μ i).real (boxPow (certifying A F) k))
      atTop (𝓝 ((Measure.infinitePi μ).real (boxPow A k))) :=
  tendsto_pi_real_boxAll_certifying μ fun _ : Fin k => A

/-- The probability of the disjoint occurrence of a finite family of events under a countable
Bernoulli product is the limit of probabilities on finite cubes. -/
theorem tendsto_bernProb_boxAll_certifying [DecidableEq ι] (p : ι → unitInterval)
    (A : J → Set (ι → Bool)) :
    Tendsto (fun F : Finset ι =>
        bernProb (fun i : F => (p i : ℝ)) (boxAll fun j => certifying (A j) F))
      atTop (𝓝 ((Measure.infinitePi fun i => Ber(true, false, p i)).real (boxAll A))) := by
  simp only [fun F : Finset ι => bernProb_eq_measureReal fun i : F => p i]
  exact tendsto_pi_real_boxAll_certifying _ A

end BernoulliCube
