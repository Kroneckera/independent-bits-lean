/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableIndependence
public import BernoulliCube.EfronStein

/-!
# Events that contain a fixed proportion of another event

Outline: `GUIDE.md` §12.15a.

Let `A` and `B` be events of independent bits, `B` increasing, with `P(B) ≥ c P(A)`. Then
`P(A) - P(B) ≤ P(A) (1 - P(B)) ≤ P(B) (1 - P(B)) / c`, and the variance of the indicator of `B` is
at most the mean number of closed pivotal bits (Efron–Stein). So `P(A)` exceeds `P(B)` by at most
`1 / c` times this number. If `P(B) ≥ c P(A)` holds conditionally on the bits outside a finite set
`F`, only the pivotal bits in `F` count.

* `BernoulliCube.patch`, `BernoulliCube.bernMeasure_real_eq_integral_patch`: fresh bits in a finite
  set.
* `BernoulliCube.bernMeasure_real_le_add_sum_closed_pivotal`: the bound.
-/

@[expose] public section

open MeasureTheory

namespace BernoulliCube

variable {ι : Type*} [DecidableEq ι]

/-- The configuration with the bits `η` in the finite set `F` and the bits of `ω` outside `F`. -/
def patch (F : Finset ι) (η : F → Bool) (ω : ι → Bool) : ι → Bool :=
  fun i => if h : i ∈ F then η ⟨i, h⟩ else ω i

/-- The bits of a patched configuration in the finite set. -/
theorem patch_of_mem {F : Finset ι} {i : ι} (h : i ∈ F) (η : F → Bool) (ω : ι → Bool) :
    patch F η ω i = η ⟨i, h⟩ :=
  dite_eq_left h

/-- The bits of a patched configuration outside the finite set. -/
theorem patch_of_notMem {F : Finset ι} {i : ι} (h : i ∉ F) (η : F → Bool) (ω : ι → Bool) :
    patch F η ω i = ω i :=
  dite_eq_right h

/-- Patching the restriction of `ω` to `F` into `ω` changes nothing. -/
private theorem patch_restrict_self (F : Finset ι) (ω : ι → Bool) :
    patch F (F.restrict ω) ω = ω := by
  funext i
  by_cases h : i ∈ F
  · rw [patch_of_mem h]
    rfl
  · exact patch_of_notMem h _ ω

/-- Two configurations that agree outside `F` have the same patch on `F`. -/
private theorem patch_congr_of_notMem (F : Finset ι) (η : F → Bool) {ω ω' : ι → Bool}
    (h : ∀ i, i ∉ F → ω i = ω' i) : patch F η ω = patch F η ω' := by
  funext i
  by_cases hi : i ∈ F
  · rw [patch_of_mem hi, patch_of_mem hi]
  · rw [patch_of_notMem hi, patch_of_notMem hi, h i hi]

/-- The patch of fixed bits on `F` is a measurable map. -/
private theorem measurable_patch (F : Finset ι) (η : F → Bool) : Measurable (patch F η) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ F
  · simp only [patch_of_mem h]
    exact measurable_const
  · simp only [patch_of_notMem h]
    exact measurable_pi_apply i

/-- The probability of a patched event is the sum over the bits `η` of the weight of `η` times
the indicator of the event with `η` patched in. -/
private theorem bernProb_patch_eq_sum (F : Finset ι) (q : F → ℝ) (A : Set (ι → Bool))
    (ω : ι → Bool) :
    bernProb q {η | patch F η ω ∈ A} =
      ∑ η : F → Bool, bernProb q {η} * {ω' | patch F η ω' ∈ A}.indicator 1 ω := by
  simp only [bernProb_singleton]
  rw [bernProb_def, bernExp]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases h : patch F η ω ∈ A <;> simp [h]

/-- The probability of an event is the sum over the bits `η` in `F` of the probability of `η`
times the probability of the event with `η` patched in. -/
private theorem bernMeasure_real_eq_sum_patch (p : ι → unitInterval) (F : Finset ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) :
    (bernMeasure p).real A = ∑ η : F → Bool,
      (bernMeasure p).real ((F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η}) *
        (bernMeasure p).real {ω | patch F η ω ∈ A} := by
  have hR : Measurable (F.restrict : (ι → Bool) → (F → Bool)) :=
    Measurable.of_eval fun x => measurable_pi_apply _
  have hdisj : (↑(Finset.univ : Finset (F → Bool)) : Set (F → Bool)).PairwiseDisjoint
      (fun η => (F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η} ∩ {ω | patch F η ω ∈ A}) := by
    intro η _ η' _ hne
    change Disjoint _ _
    refine Set.disjoint_left.2 fun ω h1 h2 => hne ?_
    exact (Set.mem_singleton_iff.1 (h1.1 : F.restrict ω ∈ ({η} : Set (F → Bool)))).symm.trans
      (Set.mem_singleton_iff.1 (h2.1 : F.restrict ω ∈ ({η'} : Set (F → Bool))))
  have hm : ∀ η ∈ (Finset.univ : Finset (F → Bool)),
      MeasurableSet ((F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η} ∩
        {ω | patch F η ω ∈ A}) := fun η _ =>
    (hR (measurableSet_singleton η)).inter (measurable_patch F η hA)
  have hcover : A = ⋃ η ∈ (Finset.univ : Finset (F → Bool)),
      ((F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η} ∩ {ω | patch F η ω ∈ A}) := by
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion₂.2 ⟨F.restrict ω, Finset.mem_univ _, rfl, ?_⟩
      change patch F (F.restrict ω) ω ∈ A
      rw [patch_restrict_self]
      exact hω
    · intro hω
      obtain ⟨η, -, hη⟩ := Set.mem_iUnion₂.1 hω
      have e : F.restrict ω = η := Set.mem_singleton_iff.1 hη.1
      have h2 : patch F η ω ∈ A := hη.2
      rw [← e, patch_restrict_self] at h2
      exact h2
  have h : (bernMeasure p).real (⋃ η ∈ (Finset.univ : Finset (F → Bool)),
      ((F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η} ∩ {ω | patch F η ω ∈ A})) =
      ∑ η ∈ (Finset.univ : Finset (F → Bool)),
      (bernMeasure p).real ((F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η} ∩
        {ω | patch F η ω ∈ A}) :=
    measureReal_biUnion_finset hdisj hm
  rw [← hcover] at h
  rw [h]
  refine Finset.sum_congr rfl fun η _ => ?_
  have hdepA : DependsOn (· ∈ {ω : ι → Bool | patch F η ω ∈ A}) ((F : Set ι))ᶜ :=
    fun ω ω' h => congrArg (· ∈ A) (patch_congr_of_notMem F η fun i hi => h i hi)
  have hdepR : DependsOn (· ∈ (F.restrict : (ι → Bool) → (F → Bool)) ⁻¹' {η}) (F : Set ι) :=
    fun ω ω' h => by
    have hr : F.restrict ω = F.restrict ω' := funext fun x => h x.val x.property
    change (F.restrict ω = η) = (F.restrict ω' = η)
    rw [hr]
  have hIm : MeasurableSet {ω : ι → Bool | patch F η ω ∈ A} := measurable_patch F η hA
  rw [Set.inter_comm, bernMeasure_inter_eq_mul_of_dependsOn p hIm
    (hR (measurableSet_singleton η)) hdepA hdepR disjoint_compl_left, mul_comm]

/-- **Fresh bits in a finite set**: the probability of an event is the mean of its conditional
probability given the bits outside `F`. -/
theorem bernMeasure_real_eq_integral_patch (p : ι → unitInterval) (F : Finset ι)
    {A : Set (ι → Bool)} (hA : MeasurableSet A) :
    Integrable (fun ω => bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A})
        (bernMeasure p) ∧
      (bernMeasure p).real A =
        ∫ ω, bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A} ∂bernMeasure p := by
  have hfun : (fun ω => bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A}) =
      fun ω => ∑ η : F → Bool, bernProb (fun i : F => (p i : ℝ)) {η} *
        {ω' | patch F η ω' ∈ A}.indicator 1 ω :=
    funext fun ω => bernProb_patch_eq_sum F _ A ω
  have hint : ∀ η : F → Bool, Integrable ({ω' | patch F η ω' ∈ A}.indicator 1) (bernMeasure p) :=
    fun η => (integrable_const (1 : ℝ)).indicator (measurable_patch F η hA)
  have hI : ∀ η : F → Bool, ∫ ω, {ω' | patch F η ω' ∈ A}.indicator 1 ω ∂bernMeasure p =
      (bernMeasure p).real {ω | patch F η ω ∈ A} := fun η =>
    integral_indicator_one (measurable_patch F η hA)
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun η _ => (hint η).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun η _ => (hint η).const_mul _]
  simp only [integral_const_mul, hI]
  rw [bernMeasure_real_eq_sum_patch p F hA]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← bernMeasure_real_restrict_preimage p F {η}]

/-- The coordinate term of the Efron–Stein inequality for an increasing event is at most the bias
times the probability of the closed pivotal event of the coordinate. -/
private theorem closed_term_le_bernProb [Fintype ι] {p : ι → ℝ} (hp : IsBias p) {B : Set (ι → Bool)}
    (hB : IsUpperSet B) (i : ι) :
    bernExp p (fun x => if x i then 0 else
        p i * (B.indicator 1 (Function.update x i true) - B.indicator 1 x) ^ 2) ≤
      bernProb p {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} := by
  have hterm : ∀ x : ι → Bool, (if x i then (0 : ℝ) else
      p i * (B.indicator 1 (Function.update x i true) - B.indicator 1 x) ^ 2) ≤
      p i * {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B}.indicator 1 x := by
    intro x
    by_cases hx : x i = true
    · simp only [hx, ↓reduceIte]
      exact mul_nonneg (hp i).1 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · have hxi : x i = false := by simpa using hx
      have hle : x ≤ Function.update x i true := by
        refine Pi.le_def.2 fun j => ?_
        by_cases hj : j = i
        · subst hj
          simp [hxi]
        · simp [Function.update_of_ne hj]
      by_cases hxB : x ∈ B
      · have huB := hB hle hxB
        simp [hxi, hxB, huB]
      · by_cases huB : Function.update x i true ∈ B
        · simp [hxi, hxB, huB]
        · simp [hxi, hxB, huB]
  calc bernExp p (fun x => if x i then 0 else
        p i * (B.indicator 1 (Function.update x i true) - B.indicator 1 x) ^ 2)
      ≤ bernExp p (fun x => p i *
          {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B}.indicator 1 x) :=
        bernExp_mono hp hterm
    _ = p i * bernProb p {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} :=
        bernExp_const_mul p _ _
    _ ≤ bernProb p {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} :=
        mul_le_of_le_one_left (bernProb_nonneg hp _) (hp i).2

/-- **An increasing event that contains a fixed proportion of another event.** If
`c P(A) ≤ P(B)`, then `P(A) - P(B)` is at most `1 / c` times the mean number of closed pivotal bits
of `B`. -/
theorem bernProb_le_add_sum_closed_pivotal [Fintype ι] {p : ι → ℝ} (hp : IsBias p)
    {A B : Set (ι → Bool)} (hB : IsUpperSet B) {c : ℝ} (hc : 0 < c)
    (h : c * bernProb p A ≤ bernProb p B) :
    bernProb p A ≤ bernProb p B + c⁻¹ * ∑ i, bernProb p
      {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} := by
  have hvar : bernProb p B * (1 - bernProb p B) ≤
      ∑ i, bernProb p {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} := by
    have h1 := bernCov_self_le_sum_closed hp (B.indicator 1)
    rw [bernCov_indicator_one, Set.inter_self] at h1
    calc bernProb p B * (1 - bernProb p B) = bernProb p B - bernProb p B * bernProb p B := by ring
      _ ≤ _ := h1.trans (Finset.sum_le_sum fun i _ => closed_term_le_bernProb hp hB i)
  have hb0 := bernProb_nonneg hp B
  have hb1 := bernProb_le_one hp B
  have ha1 := bernProb_le_one hp A
  have hA : bernProb p A ≤ c⁻¹ * bernProb p B := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    linarith
  have h2 : bernProb p A * bernProb p B ≤ bernProb p B := mul_le_of_le_one_left hb0 ha1
  have h3 : bernProb p A * (1 - bernProb p B) ≤
      c⁻¹ * (bernProb p B * (1 - bernProb p B)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (sub_nonneg.2 hb1)
  have h4 := mul_le_mul_of_nonneg_left hvar (inv_nonneg.2 hc.le)
  linarith

/-- Setting the bit `i` to `true` is a measurable map. -/
private theorem measurable_update_true (i : ι) :
    Measurable fun ω : ι → Bool => Function.update ω i true := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hk]
    exact measurable_pi_apply k

/-- The closed pivotal event of a bit, for a measurable increasing event, is measurable. -/
private theorem measurableSet_closed_pivotal {B : Set (ι → Bool)} (hB : MeasurableSet B) (i : ι) :
    MeasurableSet {ω : ι → Bool | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} :=
  (measurableSet_setOf_apply_eq i false).inter
    (hB.compl.inter (measurable_update_true i hB))

/-- Patching is monotone in the bits on `F`. -/
theorem patch_mono (F : Finset ι) (ω : ι → Bool) {η η' : F → Bool} (hle : η ≤ η') :
    patch F η ω ≤ patch F η' ω := by
  refine Pi.le_def.2 fun i => ?_
  by_cases hi : i ∈ F
  · simp only [patch_of_mem hi]
    exact (Pi.le_def.1 hle) ⟨i, hi⟩
  · simp only [patch_of_notMem hi, le_refl]

/-- The bits `η` whose patch lies in an increasing event form an increasing set. -/
theorem isUpperSet_patch (F : Finset ι) {B : Set (ι → Bool)} (hB : IsUpperSet B)
    (ω : ι → Bool) : IsUpperSet {η : F → Bool | patch F η ω ∈ B} :=
  fun _ _ hle hη => hB (patch_mono F ω hle) hη

/-- Setting a bit of a patched configuration to `true` is the patch of the setting. -/
private theorem update_patch_eq (F : Finset ι) (j : F) (η : F → Bool) (ω : ι → Bool) :
    Function.update (patch F η ω) j.val true = patch F (Function.update η j true) ω := by
  funext i
  by_cases hi : i = j.val
  · subst hi
    rw [Function.update_self, patch_of_mem j.property]
    simp
  · rw [Function.update_of_ne hi]
    by_cases hF : i ∈ F
    · have hne : (⟨i, hF⟩ : F) ≠ j := fun h => hi (congrArg Subtype.val h)
      rw [patch_of_mem hF, patch_of_mem hF, Function.update_of_ne hne]
    · rw [patch_of_notMem hF, patch_of_notMem hF]

/-- The bits `η` whose closed pivotal event for the bit `j` holds are the bits whose patch lies in
the closed pivotal event of `j`. -/
private theorem closed_set_eq_patch (F : Finset ι) (B : Set (ι → Bool)) (j : F) (ω : ι → Bool) :
    {η : F → Bool | η j = false ∧ η ∉ {η' : F → Bool | patch F η' ω ∈ B} ∧
        Function.update η j true ∈ {η' : F → Bool | patch F η' ω ∈ B}} =
      {η : F → Bool | patch F η ω ∈
        {ω' : ι → Bool | ω' j.val = false ∧ ω' ∉ B ∧ Function.update ω' j.val true ∈ B}} := by
  ext η
  simp only [Set.mem_ofPred_eq, patch_of_mem j.property, Subtype.coe_eta, update_patch_eq]

/-- The bound `bernProb_le_add_sum_closed_pivotal` with fresh bits in a finite set `F`: it suffices
that `c P(A) ≤ P(B)` holds conditionally on the bits outside `F`. -/
theorem bernMeasure_real_le_add_sum_closed_pivotal (p : ι → unitInterval)
    (F : Finset ι) {A B : Set (ι → Bool)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hBu : IsUpperSet B) {c : ℝ} (hc : 0 < c)
    (h : ∀ ω, c * bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A} ≤
      bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ B}) :
    (bernMeasure p).real A ≤ (bernMeasure p).real B + c⁻¹ * ∑ i ∈ F, (bernMeasure p).real
      {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} := by
  have hbias : IsBias (fun i : F => (p i : ℝ)) := fun i =>
    ⟨unitInterval.nonneg _, unitInterval.le_one _⟩
  have hfin : ∀ ω, bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A} ≤
      bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ B} + c⁻¹ * ∑ j : F,
        bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈
          {ω' : ι → Bool | ω' j.val = false ∧ ω' ∉ B ∧ Function.update ω' j.val true ∈ B}} := by
    intro ω
    have key := bernProb_le_add_sum_closed_pivotal hbias (isUpperSet_patch F hBu ω) hc (h ω)
    simpa only [closed_set_eq_patch] using key
  have hE : ∀ j : F, MeasurableSet
      {ω' : ι → Bool | ω' j.val = false ∧ ω' ∉ B ∧ Function.update ω' j.val true ∈ B} :=
    fun j => measurableSet_closed_pivotal hB j.val
  have hI : ∀ S : Set (ι → Bool), MeasurableSet S → Integrable (fun ω =>
      bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ S}) (bernMeasure p) :=
    fun S hS => (bernMeasure_real_eq_integral_patch p F hS).1
  have hv : ∀ S : Set (ι → Bool), MeasurableSet S → (bernMeasure p).real S =
      ∫ ω, bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ S} ∂bernMeasure p :=
    fun S hS => (bernMeasure_real_eq_integral_patch p F hS).2
  calc (bernMeasure p).real A
      = ∫ ω, bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ A} ∂bernMeasure p :=
        hv A hA
    _ ≤ ∫ ω, (bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈ B} + c⁻¹ * ∑ j : F,
          bernProb (fun i : F => (p i : ℝ)) {η | patch F η ω ∈
            {ω' : ι → Bool | ω' j.val = false ∧ ω' ∉ B ∧ Function.update ω' j.val true ∈ B}})
          ∂bernMeasure p :=
        integral_mono (hI A hA)
          ((hI B hB).add ((integrable_finsetSum _ fun j _ => hI _ (hE j)).const_mul _)) hfin
    _ = (bernMeasure p).real B + c⁻¹ * ∑ j : F, (bernMeasure p).real
          {ω' : ι → Bool | ω' j.val = false ∧ ω' ∉ B ∧ Function.update ω' j.val true ∈ B} := by
        rw [integral_add (hI B hB) ((integrable_finsetSum _ fun j _ => hI _ (hE j)).const_mul _),
          integral_const_mul, integral_finsetSum _ fun j _ => hI _ (hE j), ← hv B hB,
          Finset.sum_congr rfl fun j _ => (hv _ (hE j)).symm]
    _ = (bernMeasure p).real B + c⁻¹ * ∑ i ∈ F, (bernMeasure p).real
          {ω | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B} := by
        rw [Finset.sum_coe_sort F (fun i : ι => (bernMeasure p).real
          {ω : ι → Bool | ω i = false ∧ ω ∉ B ∧ Function.update ω i true ∈ B})]

end BernoulliCube
