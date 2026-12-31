/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Percolation.Tools.Probability.MarkedPoisson.Word

/-!
# The law of a placement with one mark per atom

The two discrete indices of a placement are the atom count and the ordered labels. Only the
marks need a measurable space. We realize `ProbabilityTheory.poissonLIntegral` as an integral
on this space and identify the fibers of positive mass. See `GUIDE.md` §11.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.Clock

/-- An ordered placement, with its length, labels and real marks. The sigma measurable space
makes an event measurable exactly when every section in the marks is measurable. -/
abbrev Placement (E : Type*) := Σ m : ℕ, Σ _ : Fin m → E, Fin m → ℝ

variable {E : Type*}

namespace Placement

/-- Read a placement in order as a word of marked labels. -/
def word (p : Placement E) : List (E × ℝ) :=
  List.ofFn fun k => (p.2.1 k, p.2.2 k)

/-- The word on a fixed placement fiber. -/
@[simp] theorem word_mk {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) :
    word ⟨m, π, u⟩ = List.ofFn fun k => (π k, u k) := rfl

/-- A word has one entry per atom. -/
@[simp] theorem length_word (p : Placement E) : p.word.length = p.1 := List.length_ofFn

/-- Recover the two coordinate vectors from a word. -/
def ofWord (w : List (E × ℝ)) : Placement E :=
  ⟨w.length, fun k => (w.get k).1, fun k => (w.get k).2⟩

/-- Reading the placement of a word preserves the word. -/
@[simp] theorem word_ofWord (w : List (E × ℝ)) : (ofWord w).word = w := List.ofFn_get w

/-- Recovering the coordinates of a placement preserves the placement. -/
@[simp] theorem ofWord_word (p : Placement E) : ofWord p.word = p :=
  congrArg (fun q : Σ m : ℕ, Fin m → E × ℝ =>
    (⟨q.1, fun k => (q.2 k).1, fun k => (q.2 k).2⟩ : Placement E))
    (List.equivSigmaTuple.apply_symm_apply ⟨p.1, fun k => (p.2.1 k, p.2.2 k)⟩)

private theorem measurableSet_sigma_iff {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {s : Set (Sigma β)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

private theorem measurableEmbedding_sigmaMk {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) : MeasurableEmbedding (Sigma.mk (β := β) i) := by
  refine ⟨sigma_mk_injective, fun _ hs => measurableSet_sigma_iff.mp hs i, ?_⟩
  intro s hs
  refine measurableSet_sigma_iff.mpr fun j => ?_
  by_cases hij : i = j
  · subst j
    rwa [sigma_mk_injective.preimage_image]
  · have hempty : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      rintro x ⟨y, _, h⟩
      exact hij (congrArg Sigma.fst h)
    rw [hempty]
    exact MeasurableSet.empty

/-- Inserting a vector of marks into a fixed label sequence is a measurable embedding. -/
theorem measurableEmbedding_mk (m : ℕ) (π : Fin m → E) :
    MeasurableEmbedding (fun u : Fin m → ℝ => (⟨m, π, u⟩ : Placement E)) :=
  (measurableEmbedding_sigmaMk (β := fun n => Σ _ : Fin n → E, Fin n → ℝ) m).comp
    (measurableEmbedding_sigmaMk (β := fun _ => Fin m → ℝ) π)

/-- Measurability of an event is tested on each mark cube, with no structure on `E`. -/
theorem measurableSet_iff {s : Set (Placement E)} :
    MeasurableSet s ↔ ∀ (m : ℕ) (π : Fin m → E),
      MeasurableSet {u : Fin m → ℝ | (⟨m, π, u⟩ : Placement E) ∈ s} :=
  measurableSet_sigma_iff.trans (forall_congr' fun _ => measurableSet_sigma_iff)

/-- Measurability of a placement functional is tested separately at each label sequence. -/
theorem measurable_iff {Y : Type*} [MeasurableSpace Y] {f : Placement E → Y} :
    Measurable f ↔ ∀ (m : ℕ) (π : Fin m → E), Measurable fun u => f ⟨m, π, u⟩ := by
  refine ⟨fun h m π => h.comp (measurableEmbedding_mk m π).measurable, ?_⟩
  exact fun h _ hs => measurableSet_iff.mpr fun m π => h m π hs

variable {X : Type*} [MeasurableSpace X] [Countable E]

/-- Joint events in a parameter and a placement are measurable fiber by fiber. -/
theorem measurableSet_prod_iff {s : Set (X × Placement E)} :
    MeasurableSet s ↔ ∀ (m : ℕ) (π : Fin m → E),
      MeasurableSet {z : X × (Fin m → ℝ) | (z.1, ⟨m, π, z.2⟩) ∈ s} := by
  let ι (m : ℕ) (π : Fin m → E) := Prod.map (id : X → X)
    (fun u : Fin m → ℝ => (⟨m, π, u⟩ : Placement E))
  have hι (m : ℕ) (π : Fin m → E) : MeasurableEmbedding (ι m π) :=
    MeasurableEmbedding.id.prodMap (measurableEmbedding_mk m π)
  refine ⟨fun hs m π => (hι m π).measurable hs, fun h => ?_⟩
  have heq : s = ⋃ m, ⋃ π : Fin m → E, ι m π '' (ι m π ⁻¹' s) := by
    ext ⟨x, m, π, u⟩
    simp only [Set.mem_iUnion]
    refine ⟨fun hx => ⟨m, π, (x, u), hx, rfl⟩, ?_⟩
    rintro ⟨n, ρ, z, hz, he⟩
    rw [← he]
    exact hz
  rw [heq]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun π =>
    (hι m π).measurableSet_image' (h m π)

/-- Joint measurability reduces to joint measurability in the parameter and the marks. -/
theorem measurable_prod_iff {Y : Type*} [MeasurableSpace Y] {f : X × Placement E → Y} :
    Measurable f ↔ ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun z : X × (Fin m → ℝ) => f (z.1, ⟨m, π, z.2⟩) := by
  refine ⟨fun h m π => h.comp (MeasurableEmbedding.id.prodMap
    (measurableEmbedding_mk m π)).measurable, ?_⟩
  exact fun h _ hs => measurableSet_prod_iff.mpr fun m π => h m π hs

end Placement

variable [Fintype E]

/-- The marked Poisson law on placements. Each fiber carries its weighted unit cube law. -/
noncomputable def placementLaw (r : E → ℝ) : Measure (Placement E) :=
  Measure.sum fun m : ℕ => ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) •
    Measure.sum fun π : Fin m → E => ENNReal.ofReal (∏ k, r (π k)) •
      (unitCubeMeas m).map fun u => (⟨m, π, u⟩ : Placement E)

/-- The law integrates every nonnegative word functional, even without measurability. -/
theorem lintegral_placementLaw_word (r : E → ℝ) (F : List (E × ℝ) → ℝ≥0∞) :
    ∫⁻ p, F p.word ∂placementLaw r = poissonLIntegral r F := by
  rw [placementLaw, poissonLIntegral, lintegral_sum_measure]
  refine tsum_congr fun m => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, (Placement.measurableEmbedding_mk m π).lintegral_map]
  rfl

/-- Nonnegative integration on arbitrary placements in word coordinates. -/
theorem lintegral_placementLaw (r : E → ℝ) (f : Placement E → ℝ≥0∞) :
    ∫⁻ p, f p ∂placementLaw r = poissonLIntegral r (fun w => f (Placement.ofWord w)) := by
  rw [← lintegral_placementLaw_word]
  simp only [Placement.ofWord_word]

/-- A word event may be specified just by its measurable sections in the marks. -/
theorem placementLaw_word (r : E → ℝ) {s : Set (List (E × ℝ))}
    (hs : ∀ (m : ℕ) (π : Fin m → E),
      MeasurableSet {u : Fin m → ℝ | (List.ofFn fun k => (π k, u k)) ∈ s}) :
    placementLaw r {p | p.word ∈ s} = poissonLIntegral r (s.indicator 1) := by
  have hm : MeasurableSet {p : Placement E | p.word ∈ s} := Placement.measurableSet_iff.mpr hs
  rw [← lintegral_indicator_one hm, ← lintegral_placementLaw_word]
  rfl

variable {r : E → ℝ}

/-- Nonnegative rates give a probability measure, including when all rates vanish. -/
theorem isProbabilityMeasure_placementLaw (hr : ∀ e, 0 ≤ r e) :
    IsProbabilityMeasure (placementLaw r) := by
  constructor
  rw [← lintegral_one]
  exact (lintegral_placementLaw_word r (fun _ => 1)).trans (poissonLIntegral_one hr)

/-- An almost sure assertion is exactly one holding almost everywhere on each positive-rate
fiber. The predicate itself need not be measurable. -/
theorem ae_placementLaw_iff (hr : ∀ e, 0 ≤ r e) {P : Placement E → Prop} :
    (∀ᵐ p ∂placementLaw r, P p) ↔ ∀ (m : ℕ) (π : Fin m → E),
      (∀ k, 0 < r (π k)) → ∀ᵐ u ∂unitCubeMeas m, P ⟨m, π, u⟩ := by
  rw [placementLaw, Measure.ae_sum_iff]
  refine forall_congr' fun m => ?_
  have hc : 0 < Real.exp (-∑ e, r e) / (m.factorial : ℝ) := by positivity
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne', Measure.ae_sum_iff]
  refine forall_congr' fun π => ?_
  by_cases hπ : ∀ k, 0 < r (π k)
  · have hprod := Finset.prod_pos (s := Finset.univ) fun k _ => hπ k
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hprod).ne',
      (Placement.measurableEmbedding_mk m π).ae_map_iff]
    exact ⟨fun h _ => h, fun h => h hπ⟩
  · obtain ⟨k, hk⟩ := not_forall.mp hπ
    have hz : r (π k) = 0 := le_antisymm (le_of_not_gt hk) (hr _)
    have hprod : (∏ i, r (π i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hz
    simp [hπ, hprod]

/-- Almost surely all marks lie strictly between zero and one and all labels have positive
rate. -/
theorem ae_placementLaw (hr : ∀ e, 0 ≤ r e) :
    ∀ᵐ p ∂placementLaw r, (∀ k, p.2.2 k ∈ Set.Ioo (0 : ℝ) 1) ∧ ∀ k, 0 < r (p.2.1 k) :=
  (ae_placementLaw_iff hr).mpr fun m _ hπ =>
    (ae_unitCubeMeas_mem_Ioo m).mono fun _ hu => ⟨hu, hπ⟩

/-- The almost sure support condition in word coordinates. -/
theorem ae_placementLaw_word (hr : ∀ e, 0 ≤ r e) :
    ∀ᵐ p ∂placementLaw r, ∀ a ∈ p.word, a.2 ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r a.1 := by
  filter_upwards [ae_placementLaw hr] with p hp a ha
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨hp.1 k, hp.2 k⟩

end Percolation.Influence.Clock
