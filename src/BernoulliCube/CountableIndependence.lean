/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableMeasure
public import BernoulliCube.Tools.Logic.DependsOn
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Relabelling and independence of bits on arbitrary products

See `GUIDE.md`, section 21.

Basic facts about the law `bernMeasure p` of independent bits indexed by a type of any size.

* `measurableSet_forall_mem_eq`, `dependsOn_forall_mem_eq`: the event that finitely many given bits
  have the value `b` is measurable and depends only on these bits.
* `bernMeasure_forall_mem`, `bernMeasure_forall_mem_false`: the probabilities that finitely many
  given bits are all `true`, or all `false`. If `S` and `T` are disjoint, the bits in `S` are `true`
  and those in `T` are `false` with probability `(∏ i ∈ S, p i) * ∏ i ∈ T, (1 - p i)`
  (`bernMeasure_forall_mem_inter_forall_mem_false`).
* `continuous_bernMeasure_of_dependsOn`: the probability of an event that depends on finitely many
  bits is a continuous function of the biases.
* `measurePreserving_bernMeasure_comp`: the bits read along an injection `f` are independent bits
  with the biases `p ∘ f`. For a bijection this is the invariance of the law under relabelling.
* `indepFun_bernMeasure_of_dependsOn`, `bernMeasure_inter_eq_mul_of_dependsOn`: measurable
  functions, and measurable events, that depend on disjoint sets of coordinates are independent.
* `bernMeasure_biInter_exists_false_le`: each of finitely many disjoint sets of bits, of at most
  `m` elements, contains a `false` bit with probability at most `(m q) ^ k`, `k` the number of sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BernoulliCube

variable {ι κ β γ : Type*}

/-! ### Cylinders -/

/-- That the bit `i` has a given value is a measurable event. -/
theorem measurableSet_setOf_apply_eq (i : ι) (b : Bool) : MeasurableSet {ω : ι → Bool | ω i = b} :=
  measurableSet_eq_fun (measurable_pi_apply i) measurable_const

/-- The event that all bits in a finite set have the value `b` is measurable. -/
theorem measurableSet_forall_mem_eq (S : Finset ι) (b : Bool) :
    MeasurableSet {ω : ι → Bool | ∀ i ∈ S, ω i = b} := by
  simp only [Set.ofPred_forall]
  exact S.measurableSet_biInter fun i _ => measurableSet_setOf_apply_eq i b

/-- The event that all bits in a finite set have the value `b` depends only on these bits. -/
theorem dependsOn_forall_mem_eq (S : Finset ι) (b : Bool) :
    DependsOn (· ∈ {ω : ι → Bool | ∀ i ∈ S, ω i = b}) (S : Set ι) := fun ω ω' h =>
  propext (forall₂_congr fun i hi => by rw [h i hi])

/-- The bits in a finite set are all `true` with the product of their biases as probability. -/
theorem bernMeasure_forall_mem (p : ι → unitInterval) (F : Finset ι) :
    (bernMeasure p).real {ω | ∀ i ∈ F, ω i = true} = ∏ i ∈ F, (p i : ℝ) := by
  have h : {ω : ι → Bool | ∀ i ∈ F, ω i = true} = Set.pi F fun _ => {true} := rfl
  rw [h, bernMeasure_def, measureReal_def, Measure.infinitePi_pi _ fun _ _ => .singleton _,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- The bits in a finite set are all `false` with probability `∏ (1 - p i)`. -/
theorem bernMeasure_forall_mem_false (p : ι → unitInterval) (F : Finset ι) :
    (bernMeasure p).real {ω | ∀ i ∈ F, ω i = false} = ∏ i ∈ F, (1 - p i : ℝ) := by
  have h : {ω : ι → Bool | ∀ i ∈ F, ω i = false} = Set.pi F fun _ => {false} := rfl
  rw [h, bernMeasure_def, measureReal_def, Measure.infinitePi_pi _ fun _ _ => .singleton _,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => by simp

/-- The bit `i` is `true` with probability `p i`. -/
theorem bernMeasure_eq_true (p : ι → unitInterval) (i : ι) :
    (bernMeasure p).real {ω | ω i = true} = p i := by
  simpa using bernMeasure_forall_mem p {i}

/-- The bit `i` is `false` with probability `1 - p i`. -/
theorem bernMeasure_eq_false (p : ι → unitInterval) (i : ι) :
    (bernMeasure p).real {ω | ω i = false} = 1 - p i := by
  simpa using bernMeasure_forall_mem_false p {i}

/-- The probability of an event that depends on finitely many bits is a continuous function of the
biases. -/
theorem continuous_bernMeasure_of_dependsOn {F : Finset ι} {A : Set (ι → Bool)}
    (hA : DependsOn (· ∈ A) (F : Set ι)) :
    Continuous fun p : ι → unitInterval => (bernMeasure p).real A := by
  classical
  have h : A = F.restrict ⁻¹' {y | (fun i => if h : i ∈ F then y ⟨i, h⟩ else false) ∈ A} :=
    Set.ext fun x => iff_of_eq (hA fun i hi => by simp [Finset.mem_coe.1 hi])
  rw [h]
  simp only [bernMeasure_real_restrict_preimage]
  exact (continuous_bernProb _).comp (by fun_prop)

/-! ### Relabelling and independence -/

/-- **Relabelling**: the bits read along an injection are independent bits with the biases read
along it. -/
theorem measurePreserving_bernMeasure_comp (p : ι → unitInterval) {f : κ → ι}
    (hf : Function.Injective f) :
    MeasurePreserving (fun ω : ι → Bool => ω ∘ f) (bernMeasure p) (bernMeasure (p ∘ f)) :=
  ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun i => Ber(true, false, p i)) hf⟩

/-- **Independence**: measurable functions that depend on disjoint sets of bits are independent. -/
theorem indepFun_bernMeasure_of_dependsOn [MeasurableSpace β] [MeasurableSpace γ]
    (p : ι → unitInterval) {f : (ι → Bool) → β} {g : (ι → Bool) → γ} (hf : Measurable f)
    (hg : Measurable g) {S T : Set ι} (hfS : DependsOn f S) (hgT : DependsOn g T)
    (hST : Disjoint S T) : IndepFun f g (bernMeasure p) := by
  have h := iIndepFun_infinitePi (P := fun i => Ber(true, false, p i)) (X := fun _ => id)
    fun _ => measurable_id
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) h hST)
      (hfS.comap_le_iSup hf)) (hgT.comap_le_iSup hg)

/-- **Independence**: measurable events that depend on disjoint sets of bits are independent. -/
theorem bernMeasure_inter_eq_mul_of_dependsOn (p : ι → unitInterval) {A B : Set (ι → Bool)}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) {S T : Set ι} (hA : DependsOn (· ∈ A) S)
    (hB : DependsOn (· ∈ B) T) (hST : Disjoint S T) :
    (bernMeasure p).real (A ∩ B) = (bernMeasure p).real A * (bernMeasure p).real B := by
  have h := (indepFun_bernMeasure_of_dependsOn p (measurable_mem.2 hmA) (measurable_mem.2 hmB)
    hA hB hST).measure_inter_preimage_eq_mul _ _ (.singleton True) (.singleton True)
  have hS : ∀ C : Set (ι → Bool), (· ∈ C) ⁻¹' {True} = C := fun C => by ext; simp
  rw [hS, hS] at h
  simp only [measureReal_def, h, ENNReal.toReal_mul]

/-- If `S` and `T` are disjoint, the bits in `S` are `true` and the bits in `T` are `false` with
probability `(∏ i ∈ S, p i) * ∏ i ∈ T, (1 - p i)`. -/
theorem bernMeasure_forall_mem_inter_forall_mem_false (p : ι → unitInterval)
    {S T : Finset ι} (h : Disjoint S T) :
    (bernMeasure p).real ({ω | ∀ i ∈ S, ω i = true} ∩ {ω | ∀ i ∈ T, ω i = false}) =
      (∏ i ∈ S, (p i : ℝ)) * ∏ i ∈ T, (1 - p i : ℝ) := by
  rw [bernMeasure_inter_eq_mul_of_dependsOn p (measurableSet_forall_mem_eq S true)
    (measurableSet_forall_mem_eq T false) (dependsOn_forall_mem_eq S true)
    (dependsOn_forall_mem_eq T false) (Finset.disjoint_coe.2 h), bernMeasure_forall_mem,
    bernMeasure_forall_mem_false]

open Finset in
/-- If the finite sets `F v`, `v ∈ T`, of independent bits are disjoint, each has at most `m`
elements, and every bit is `false` with probability at most `q`, then all sets `F v` contain a
`false` bit with probability at most `(m q) ^ #T`. -/
theorem bernMeasure_biInter_exists_false_le {I : Type*} {p : ι → unitInterval}
    {F : I → Finset ι} {T : Finset I} (hF : (T : Set I).PairwiseDisjoint F) {m : ℕ} {q : ℝ}
    (hm : ∀ v ∈ T, (F v).card ≤ m) (hq₀ : 0 ≤ q) (hq : ∀ e, 1 - (p e : ℝ) ≤ q) :
    (bernMeasure p).real (⋂ v ∈ T, {ω | ∃ e ∈ F v, ω e = false}) ≤ (m * q) ^ T.card := by
  classical
  have hdep : ∀ v, DependsOn (· ∈ {ω : ι → Bool | ∃ e ∈ F v, ω e = false}) (F v : Set ι) :=
    fun v ω ω' h => propext <| exists_congr fun e => and_congr_right fun he => by
      rw [h e (mem_coe.2 he)]
  have hunion : ∀ v, {ω : ι → Bool | ∃ e ∈ F v, ω e = false} = ⋃ e ∈ F v, {ω | ω e = false} :=
    fun v => by
      ext ω
      simp
  have hmeas : ∀ v, MeasurableSet {ω : ι → Bool | ∃ e ∈ F v, ω e = false} := fun v => by
    rw [hunion]
    exact (F v).measurableSet_biUnion fun e _ => measurableSet_setOf_apply_eq e false
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert] at hF
    rw [set_biInter_insert, card_insert_of_notMem hv, pow_succ',
      bernMeasure_inter_eq_mul_of_dependsOn p (hmeas v) (T.measurableSet_biInter fun u _ => hmeas u)
        (hdep v) (T := ⋃ u ∈ T, (F u : Set ι)) ?_ ?_]
    · refine mul_le_mul ?_ (ih hF.1 fun u hu => hm u (mem_insert_of_mem hu))
        measureReal_nonneg (by positivity)
      rw [hunion]
      refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_card_nsmul _ _ q
        fun e _ => (bernMeasure_eq_false p e).trans_le (hq e)).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm v (mem_insert_self v T))) hq₀
    · intro ω ω' h
      simp only [Set.mem_iInter]
      exact propext <| forall₂_congr fun u hu =>
        iff_of_eq (hdep u fun e he => h e (Set.mem_iUnion₂.2 ⟨u, hu, he⟩))
    · exact Set.disjoint_iUnion₂_right.2 fun u hu =>
        disjoint_coe.2 (hF.2 u hu fun h => hv (h ▸ hu))

end BernoulliCube
