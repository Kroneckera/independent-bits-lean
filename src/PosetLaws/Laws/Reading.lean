/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Event
public import BernoulliCube.Extension
public import BernoulliCube.Tools.Probability.PushForward
public import PosetLaws.ImageLaws

/-!
# Laws of maps of independent bits

Let `f` be a map of independent bits `x` with the biases `p` into `P`. The law of `f(x)` is
`readingLaw p f`.

* It is the push-forward of the product weight (`readingLaw_eq_pushMass`), and it is continuous in
  the biases. Its masses are nonnegative and add up to one, and for biases in `(0, 1)` a value has
  mass zero exactly if it is not taken (`readingLaw_eq_zero_iff`). The mass of a set `A` is the
  probability of the event `f(x) ∈ A` (`sum_readingLaw_mem`), and means under the law are means of
  the composed function (`sum_readingLaw_mul`).
* The image laws of `m` bits are the laws of the increasing maps of `m` independent bits
  (`mem_finiteImageLawsDim_iff_readingLaw`). An increasing map of at most `m` bits gives such a law
  (`readingLaw_mem_finiteImageLawsDim`), and biases strictly between `0` and `1` are enough
  (`exists_fullSupport_of_mem_finiteImageLawsDim`, `exists_fullSupport_reading`).
* The closure of the finite image laws of a finite poset lies in the simplex
  (`closure_finiteImageLaws_subset_simplex`), so it is compact, and its laws are approximated by
  laws of increasing maps with biases in `(0, 1)` (`exists_reading_near`).
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube

/-! ### The law of a map of independent bits -/

section Reading

variable {P : Type*} [DecidableEq P] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law on `P` of the reading `f` of independent bits with success probabilities `p`. -/
def readingLaw (p : ι → ℝ) (f : (ι → Bool) → P) (v : P) : ℝ :=
  bernExp p (fun x => if f x = v then 1 else 0)

/-- A reading law is the push-forward of the product weight along the reading. -/
theorem readingLaw_eq_pushMass (p : ι → ℝ) (f : (ι → Bool) → P) :
    readingLaw p f = pushMass f (bernWeight p) :=
  funext fun v => bernExp_ite p (fun x => f x = v)

/-- The push-forward of the law of `f(X)` along `g` is the law of `g(f(X))`. -/
theorem pushMass_readingLaw {Q : Type*} [Fintype P] [DecidableEq Q] (p : ι → ℝ)
    (f : (ι → Bool) → P) (g : P → Q) : pushMass g (readingLaw p f) = readingLaw p (g ∘ f) := by
  rw [readingLaw_eq_pushMass, readingLaw_eq_pushMass, pushMass_pushMass]

/-- A reading law is continuous in the biases. -/
theorem continuous_readingLaw (f : (ι → Bool) → P) : Continuous fun p : ι → ℝ => readingLaw p f :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ =>
    (continuous_finsetProd _ fun i _ => continuous_if_const _ (fun _ => continuous_apply i)
      fun _ => continuous_const.sub (continuous_apply i)).mul continuous_const

/-- Expectations under a reading law are expectations of the composed function. -/
theorem sum_readingLaw_mul [Fintype P] (p : ι → ℝ) (f : (ι → Bool) → P) (φ : P → ℝ) :
    ∑ v, readingLaw p f v * φ v = bernExp p (fun x => φ (f x)) := by
  simpa only [readingLaw, one_mul] using sum_bernExp_ite_mul p f (fun _ => 1) φ

/-- The masses of a reading law sum to one. -/
theorem sum_readingLaw_eq_one [Fintype P] (p : ι → ℝ)
    (f : (ι → Bool) → P) : ∑ v, readingLaw p f v = 1 := by
  simpa [bernExp_const] using sum_readingLaw_mul p f fun _ => 1

/-- A reading law of biases in `[0, 1]` has nonnegative masses. -/
theorem readingLaw_nonneg {p : ι → ℝ} (hp : IsBias p) (g : (ι → Bool) → P)
    (v : P) : 0 ≤ readingLaw p g v :=
  bernExp_nonneg hp fun x => by split_ifs <;> norm_num

/-- Under full support a value has mass zero exactly if it is not taken. -/
theorem readingLaw_eq_zero_iff {p : ι → ℝ} (hp : FullSupport p)
    {g : (ι → Bool) → P} {v : P} : readingLaw p g v = 0 ↔ ∀ x, g x ≠ v := by
  refine ⟨fun h x => ?_, fun h => (bernExp_congr p fun x => ite_eq_right (h x)).trans
    (bernExp_const p 0)⟩
  simpa using eq_zero_of_bernExp_eq_zero hp (fun x => by split_ifs <;> norm_num) h x

/-- The law of a constant map is a point mass. -/
theorem readingLaw_const (p : ι → ℝ) (v : P) :
    readingLaw p (fun _ => v) = fun w => if v = w then 1 else 0 :=
  funext fun _ => bernExp_const p _

/-- The mass of `A` under the law of `f(x)` is the probability of the event `f(x) ∈ A`. -/
theorem sum_readingLaw_mem (p : ι → ℝ) (f : (ι → Bool) → P) (A : Finset P) :
    ∑ v ∈ A, readingLaw p f v = bernProb p (f ⁻¹' A) := by
  classical
  simp only [readingLaw, ← bernExp_finset_sum, sum_ite_eq]
  exact bernExp_ite_one p _

end Reading

/-! ### Image laws of `m` bits -/

section Dim

variable {P : Type*} [PartialOrder P] [MeasurableSpace P] {m : ℕ}

open MeasureTheory ProbabilityTheory in
/-- `F_m(P)` consists of the reading laws of monotone maps on `m` inputs with biases in
`[0, 1]`. -/
theorem mem_finiteImageLawsDim_iff_readingLaw [DecidableEq P] {ν : P → ℝ} :
    ν ∈ finiteImageLawsDim P m ↔
      ∃ (p : Fin m → ℝ) (f : (Fin m → Bool) → P), IsBias p ∧ Monotone f ∧ ν = readingLaw p f := by
  constructor
  · rintro ⟨p, f, hf, Ω, _, μ, _, X, hind, hlaw, hν⟩
    refine ⟨fun i => p i, f, fun i => ⟨(p i).property.1, (p i).property.2⟩, hf, funext fun v => ?_⟩
    rw [hν v, prob_eq_sum p f μ X hind hlaw v, readingLaw_eq_pushMass]
    rfl
  · rintro ⟨p, f, hp, hf, rfl⟩
    let q : Fin m → unitInterval := fun i => ⟨p i, hp i⟩
    have hind : iIndepFun (fun i (ω : Fin m → Bool) => ω i)
        (Measure.pi fun i => Ber(true, false, q i)) :=
      iIndepFun_pi fun _ => measurable_id.aemeasurable
    have hlaw : ∀ i, HasLaw (fun ω : Fin m → Bool => ω i) Ber(true, false, q i)
        (Measure.pi fun i => Ber(true, false, q i)) := fun i =>
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    exact ⟨q, f, hf, _, inferInstance, _, inferInstance, _, hind, hlaw, fun v =>
      (congrFun (readingLaw_eq_pushMass p f) v).trans (prob_eq_sum q f _ _ hind hlaw v).symm⟩

/-- The law of an increasing map of at most `m` independent bits lies in `F_m(P)`. -/
theorem readingLaw_mem_finiteImageLawsDim [DecidableEq P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → P} (hf : Monotone f) {m : ℕ}
    (hm : Fintype.card ι ≤ m) : readingLaw p f ∈ finiteImageLawsDim P m := by
  -- the bits outside of the image of `ι` are ignored
  let e : ι ↪ Fin m := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hm)
  refine mem_finiteImageLawsDim_iff_readingLaw.2
    ⟨Function.extend e p fun _ => 0, fun x => f fun i => x (e i), fun i => ?_,
      fun x y hxy => hf fun i => hxy (e i), funext fun v => ?_⟩
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [e.injective.extend_apply]
      exact hp j
    · rw [Function.extend_apply' _ _ _ hi]
      exact ⟨le_rfl, zero_le_one⟩
  · have h := bernExp_comp_embedding e (Function.extend e p fun _ => 0)
      fun y => if f y = v then 1 else 0
    simp only [e.injective.extend_apply] at h
    exact h.symm

/-- The law of an increasing map of `m` bits is a finite image law. -/
theorem finiteImageLawsDim_subset (m : ℕ) : finiteImageLawsDim P m ⊆ finiteImageLaws P := by
  rw [finiteImageLaws_eq_iUnion]
  exact Set.subset_iUnion _ m

/-- The law of an increasing map of independent bits is a finite image law. -/
theorem readingLaw_mem_finiteImageLaws [DecidableEq P] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) {f : (ι → Bool) → P} (hf : Monotone f) :
    readingLaw p f ∈ finiteImageLaws P :=
  finiteImageLawsDim_subset _ (readingLaw_mem_finiteImageLawsDim hp hf le_rfl)

/-- **Biases strictly between `0` and `1`** suffice, with the same number of bits. -/
theorem exists_fullSupport_of_mem_finiteImageLawsDim [DecidableEq P] {ν : P → ℝ}
    (hν : ν ∈ finiteImageLawsDim P m) :
    ∃ (p : Fin m → ℝ) (f : (Fin m → Bool) → P),
      FullSupport p ∧ Monotone f ∧ ν = readingLaw p f := by
  obtain ⟨p, f, hp, hf, rfl⟩ := mem_finiteImageLawsDim_iff_readingLaw.1 hν
  obtain ⟨q, hq, π, hπ, h⟩ := exists_fullSupport_isCubeExt hp
  exact ⟨q, f ∘ π, hq, hf.comp hπ, funext fun v => (h fun x => if f x = v then 1 else 0).symm⟩

/-- Every finite image law is the law of an increasing map of independent bits with biases strictly
between `0` and `1`. -/
theorem exists_fullSupport_reading [DecidableEq P] {ν : P → ℝ} (hν : ν ∈ finiteImageLaws P) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (f : (Fin n → Bool) → P),
      FullSupport p ∧ Monotone f ∧ ν = readingLaw p f := by
  rw [finiteImageLaws_eq_iUnion, Set.mem_iUnion] at hν
  exact hν.imp fun _ h => exists_fullSupport_of_mem_finiteImageLawsDim h

end Dim

/-! ### Masses of a probability vector -/

/-- The mass of a set under a probability vector is nonnegative. -/
theorem sum_nonneg_of_mem_simplex {P : Type*} [Fintype P] {ν : P → ℝ} (hν : ν ∈ simplex P)
    (s : Finset P) : 0 ≤ ∑ v ∈ s, ν v :=
  sum_nonneg fun v _ => hν.1 v

/-- The mass of a set under a probability vector is at most one. -/
theorem sum_le_one_of_mem_simplex {P : Type*} [Fintype P] {ν : P → ℝ} (hν : ν ∈ simplex P)
    (s : Finset P) : ∑ v ∈ s, ν v ≤ 1 :=
  hν.2 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ s) fun v _ _ => hν.1 v

/-! ### The closure of the finite image laws -/

section Closure

variable {P : Type*} [PartialOrder P] [MeasurableSpace P]

/-- Closure of the finite image laws lies in the probability vectors (a closed set). -/
theorem closure_finiteImageLaws_subset_simplex [Fintype P] :
    closure (finiteImageLaws P) ⊆ simplex P := by
  refine closure_minimal (finiteImageLaws_subset_simplex P) ?_
  have h1 : IsClosed {ν : P → ℝ | ∀ v, 0 ≤ ν v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  exact h1.inter (isClosed_eq (by fun_prop) continuous_const)

theorem nonneg_of_mem_closure [Finite P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P))
    (v : P) : 0 ≤ ν v := by
  have := Fintype.ofFinite P
  exact (closure_finiteImageLaws_subset_simplex hν).1 v

theorem sum_eq_one_of_mem_closure [Fintype P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P)) :
    ∑ v, ν v = 1 :=
  (closure_finiteImageLaws_subset_simplex hν).2

theorem le_one_of_mem_closure [Finite P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P))
    (v : P) : ν v ≤ 1 := by
  have := Fintype.ofFinite P
  exact sum_eq_one_of_mem_closure hν ▸
    single_le_sum (fun w _ => nonneg_of_mem_closure hν w) (mem_univ v)

/-- The mass of a set under a law in the closure is nonnegative. -/
theorem sum_nonneg_of_mem_closure [Finite P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P))
    (s : Finset P) : 0 ≤ ∑ v ∈ s, ν v := by
  have := Fintype.ofFinite P
  exact sum_nonneg_of_mem_simplex (closure_finiteImageLaws_subset_simplex hν) s

/-- The mass of a set under a law in the closure is at most one. -/
theorem sum_le_one_of_mem_closure [Finite P] {ν : P → ℝ} (hν : ν ∈ closure (finiteImageLaws P))
    (s : Finset P) : ∑ v ∈ s, ν v ≤ 1 := by
  have := Fintype.ofFinite P
  exact sum_le_one_of_mem_simplex (closure_finiteImageLaws_subset_simplex hν) s

theorem isCompact_closure_finiteImageLaws (P : Type*) [PartialOrder P] [Finite P]
    [MeasurableSpace P] : IsCompact (closure (finiteImageLaws P)) :=
  (isCompact_univ_pi fun _ : P => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_closure fun _ hν v _ => ⟨nonneg_of_mem_closure hν v, le_one_of_mem_closure hν v⟩

/-- A law in the closure is approximated by laws of full-support monotone readings. -/
theorem exists_reading_near [Finite P] [DecidableEq P] {ν : P → ℝ}
    (hν : ν ∈ closure (finiteImageLaws P)) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (p : Fin n → ℝ) (f : (Fin n → Bool) → P), FullSupport p ∧ Monotone f ∧
      ∀ v, |ν v - readingLaw p f v| < η := by
  have := Fintype.ofFinite P
  obtain ⟨ν', hν', hd⟩ := Metric.mem_closure_iff.1 hν η hη
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν'
  exact ⟨n, p, f, hp, hf, fun v => (dist_le_pi_dist ν _ v).trans_lt hd⟩

end Closure

/-- If points of a compact set approach `a` within `c + ε` coordinatewise for every `ε > 0`,
one of them is within `c`. -/
theorem exists_forall_abs_sub_le_of_isCompact {P : Type*} [Finite P] {S : Set (P → ℝ)}
    (hS : IsCompact S) (a : P → ℝ) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ν ∈ S, ∀ v, |a v - ν v| ≤ c + ε) :
    ∃ ν ∈ S, ∀ v, |a v - ν v| ≤ c := by
  choose ν hνS hνb using fun k : ℕ => h (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨μ, hμS, φ, hφ, hlim⟩ := hS.tendsto_subseq hνS
  refine ⟨μ, hμS, fun v => ?_⟩
  have h1 : Filter.Tendsto (fun k => |a v - ν (φ k) v|) Filter.atTop (nhds |a v - μ v|) :=
    (((continuous_apply v).tendsto μ).comp hlim).const_sub (a v) |>.abs
  have h2 : Filter.Tendsto (fun k => c + 1 / ((φ k : ℝ) + 1)) Filter.atTop (nhds (c + 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_add c
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' h1 h2 fun k => hνb (φ k) v

end PosetLaws.Laws
