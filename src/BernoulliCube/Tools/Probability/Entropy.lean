/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# The entropy of a random variable with finitely many values

Mathlib-only tool.

Let `X`, `Y`, `Z` be random variables with values in finite types, on a probability space `(Ω, μ)`.
The *entropy* of `X` is `entropy μ X = ∑ₛ P(X = s) log (1 / P(X = s))`, with the natural logarithm
and `0 log (1 / 0) = 0`. The *conditional entropy* `condEntropy μ Y X` is the mean over the values
`s` of `X` of the entropy of `Y` under the conditional law given `X = s`.

* **Chain rule**: `entropy_prodMk`, `H(X, Y) = H(X) + H(Y | X)`, and `entropy_fin` for `m`
  variables.
* **Conditioning lowers entropy**: `condEntropy_nonneg`, `condEntropy_le`, with equality in
  `H(Y | X) ≤ H(Y)` if and only if `X` and `Y` are independent (`condEntropy_eq_iff_indepFun`). In
  the same way `H(Y | X, Z) ≤ H(Y | Z)` (`condEntropy_prodMk_le`), and more generally
  `H(Y | X) ≤ H(Y | X')` if `X'` is a function of `X` (`condEntropy_anti`).
* **The number of values**: if the values of `X` lie in a set with `r` elements, then
  `H(X) ≤ log r` (`entropy_le_log_card`), with equality if and only if `X` is uniform on this set
  (`entropy_eq_log_card_iff`).
* **Functions**: `entropy_comp_le`, `H(f(X)) ≤ H(X)`.

That `X'` is a function of `X` is expressed by `Function.FactorsThrough X' X`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real

namespace BernoulliCube

variable {Ω S T U : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U}

/-- The entropy `∑ₛ P(X = s) log (1 / P(X = s))` of a random variable with finitely many values. -/
noncomputable def entropy (μ : Measure Ω) (X : Ω → S) : ℝ :=
  ∑ s, negMulLog (μ.real (X ⁻¹' {s}))

/-- The conditional entropy of `Y` given `X`: the mean over the values `s` of `X` of the entropy of
`Y` under the conditional law given `X = s`. -/
noncomputable def condEntropy (μ : Measure Ω) (Y : Ω → T) (X : Ω → S) : ℝ :=
  ∑ s, μ.real (X ⁻¹' {s}) * entropy μ[|X ⁻¹' {s}] Y

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Unfolding of `entropy`. -/
theorem entropy_def (μ : Measure Ω) (X : Ω → S) :
    entropy μ X = ∑ s, negMulLog (μ.real (X ⁻¹' {s})) :=
  rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] in
/-- Unfolding of `condEntropy`. -/
theorem condEntropy_def (μ : Measure Ω) (Y : Ω → T) (X : Ω → S) :
    condEntropy μ Y X = ∑ s, μ.real (X ⁻¹' {s}) * entropy μ[|X ⁻¹' {s}] Y :=
  rfl

/-! ### Masses -/

omit [Fintype S] in
/-- The event `X = s` is measurable. -/
private theorem measurableSet_fiber (hX : Measurable X) (s : S) : MeasurableSet (X ⁻¹' {s}) :=
  hX (measurableSet_singleton s)

/-- The parts of an event over the values of `Y` add up to the event. -/
private theorem sum_measureReal_inter_fiber [IsFiniteMeasure μ] (hY : Measurable Y) (A : Set Ω) :
    ∑ t, μ.real (A ∩ Y ⁻¹' {t}) = μ.real A := by
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict A) univ
    fun t _ => measurableSet_fiber hY t
  simpa [measureReal_restrict_apply, measurableSet_fiber hY, Set.inter_comm] using h

/-- The masses of the values of `Y` add up to one. -/
private theorem sum_measureReal_fiber [IsProbabilityMeasure μ] (hY : Measurable Y) :
    ∑ t, μ.real (Y ⁻¹' {t}) = 1 := by
  simpa using sum_measureReal_inter_fiber (μ := μ) hY Set.univ

/-- The mass of an intersection in terms of the conditional probability. -/
private theorem measureReal_inter_eq [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (B : Set Ω) : μ.real (A ∩ B) = μ.real A * μ[|A].real B := by
  rw [measureReal_def, ← cond_mul_eq_inter hA, ENNReal.toReal_mul, mul_comm]
  rfl

/-- **The chain rule on an event**: the entropy sum over the parts of `A`. -/
private theorem sum_negMulLog_inter [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    (hY : Measurable Y) : ∑ t, negMulLog (μ.real (A ∩ Y ⁻¹' {t})) =
      negMulLog (μ.real A) + μ.real A * entropy μ[|A] Y := by
  have h := sum_measureReal_inter_fiber (μ := μ) hY A
  simp only [measureReal_inter_eq hA, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum] at h ⊢
  rw [← entropy_def]
  rcases eq_or_ne (μ.real A) 0 with h0 | h0
  · simp [h0]
  · rw [mul_eq_left₀ h0] at h
    rw [h, one_mul]

/-! ### Nonnegativity and functions of a variable -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The entropy is nonnegative. -/
theorem entropy_nonneg [IsZeroOrProbabilityMeasure μ] (X : Ω → S) : 0 ≤ entropy μ X :=
  sum_nonneg fun _ _ => negMulLog_nonneg measureReal_nonneg measureReal_le_one

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] in
/-- The conditional entropy is nonnegative. -/
theorem condEntropy_nonneg (μ : Measure Ω) (Y : Ω → T) (X : Ω → S) : 0 ≤ condEntropy μ Y X :=
  sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (entropy_nonneg Y)

/-- **Chain rule** for two variables: `H(X, Y) = H(X) + H(Y | X)`. -/
theorem entropy_prodMk [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Y) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ X + condEntropy μ Y X := by
  have hfib (s : S) (t : T) : (fun ω => (X ω, Y ω)) ⁻¹' {(s, t)} = X ⁻¹' {s} ∩ Y ⁻¹' {t} := by
    ext ω
    simp
  simp only [entropy_def μ fun ω => (X ω, Y ω), Fintype.sum_prod_type, hfib,
    sum_negMulLog_inter (measurableSet_fiber hX _) hY, sum_add_distrib]
  rfl

/-- If `X'` is a function of `X`, then `H(X') ≤ H(X)`. -/
theorem entropy_le_of_factorsThrough [IsProbabilityMeasure μ] {X' : Ω → T} (hX : Measurable X)
    (hX' : Measurable X') (h : X'.FactorsThrough X) : entropy μ X' ≤ entropy μ X := by
  -- the values of the pair `(X', X)` that occur are determined by the value of `X`
  suffices hpair : entropy μ (fun ω => (X' ω, X ω)) = entropy μ X by
    rw [← hpair, entropy_prodMk hX' hX]
    exact le_add_of_nonneg_right (condEntropy_nonneg μ X X')
  rw [entropy_def, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : (X ⁻¹' {s}).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hs
    rw [Fintype.sum_eq_single (X' ω₀) fun t ht => ?_]
    · congr 2
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, and_iff_right_iff_imp]
      exact fun hω => h (hω.trans (Set.mem_singleton_iff.1 hω₀).symm)
    · rw [show (fun ω => (X' ω, X ω)) ⁻¹' {(t, s)} = ∅ from Set.eq_empty_of_forall_notMem
        fun ω hω => ht ?_, measureReal_empty, negMulLog_zero]
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 hω)
      exact h₁ ▸ h (h₂.trans (Set.mem_singleton_iff.1 hω₀).symm)
  · rw [Set.not_nonempty_iff_eq_empty.1 hs]
    refine (sum_eq_zero fun t _ => ?_).trans (by simp)
    rw [show (fun ω => (X' ω, X ω)) ⁻¹' {(t, s)} = ∅ from Set.eq_empty_of_forall_notMem
      fun ω hω => hs ⟨ω, (Prod.mk.inj (Set.mem_singleton_iff.1 hω)).2⟩, measureReal_empty,
      negMulLog_zero]

/-- Two variables that are functions of each other have the same entropy. -/
theorem entropy_congr_of_factorsThrough [IsProbabilityMeasure μ] {X' : Ω → T} (hX : Measurable X)
    (hX' : Measurable X') (h : X'.FactorsThrough X) (h' : X.FactorsThrough X') :
    entropy μ X' = entropy μ X :=
  (entropy_le_of_factorsThrough hX hX' h).antisymm (entropy_le_of_factorsThrough hX' hX h')

/-- **A function of `X` has at most the entropy of `X`.** -/
theorem entropy_comp_le [IsProbabilityMeasure μ] (hX : Measurable X) {f : S → T}
    (hf : Measurable f) : entropy μ (f ∘ X) ≤ entropy μ X :=
  entropy_le_of_factorsThrough hX (hf.comp hX) (Function.FactorsThrough.rfl.comp_left f)

/-- The conditional entropy is the entropy of the pair minus the entropy of the condition. -/
theorem condEntropy_eq_sub [IsFiniteMeasure μ] (hX : Measurable X) (hY : Measurable Y) :
    condEntropy μ Y X = entropy μ (fun ω => (X ω, Y ω)) - entropy μ X := by
  rw [entropy_prodMk hX hY, add_sub_cancel_left]

/-- **Chain rule** for `m` variables: `H(X₀, …, Xₘ₋₁)` is the sum over `i < m` of
`H(Xᵢ | X₀, …, Xᵢ₋₁)`. -/
theorem entropy_fin [IsProbabilityMeasure μ] {S : ℕ → Type*} [∀ i, Fintype (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)] {X : ∀ i, Ω → S i}
    (hX : ∀ i, Measurable (X i)) (m : ℕ) :
    entropy μ (fun ω (i : Fin m) => X i ω) =
      ∑ i ∈ range m, condEntropy μ (X i) fun ω (j : Fin i) => X j ω := by
  have hm (m : ℕ) : Measurable fun ω (i : Fin m) => X i ω := .of_eval fun i => hX i
  induction m with
  | zero => simp [entropy_def, Set.preimage, Subsingleton.elim _ (default : (i : Fin 0) → S i)]
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← entropy_prodMk (hm m) (hX m)]
    refine entropy_congr_of_factorsThrough ((hm m).prodMk (hX m)) (hm (m + 1)) (fun ω ω' h => ?_)
      fun ω ω' h => Prod.ext (funext fun i => congrFun h i.castSucc) (congrFun h (Fin.last m))
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact funext (Fin.lastCases h₂ fun i => congrFun h₁ i)

/-! ### Conditioning lowers the entropy -/

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [MeasurableSingletonClass T] in
/-- The conditional entropy as a double sum, with the values of `Y` outside. -/
private theorem condEntropy_eq_sum_sum (μ : Measure Ω) (Y : Ω → T) (X : Ω → S) :
    condEntropy μ Y X =
      ∑ t, ∑ s, μ.real (X ⁻¹' {s}) • negMulLog (μ[|X ⁻¹' {s}].real (Y ⁻¹' {t})) := by
  simp only [condEntropy_def, entropy_def, mul_sum, smul_eq_mul]
  exact sum_comm

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- The mean over `X` of the conditional probabilities of `Y = t` is the probability of `Y = t`. -/
private theorem sum_mul_cond_fiber [IsFiniteMeasure μ] (hX : Measurable X) (t : T) :
    ∑ s, μ.real (X ⁻¹' {s}) • μ[|X ⁻¹' {s}].real (Y ⁻¹' {t}) = μ.real (Y ⁻¹' {t}) := by
  simp only [smul_eq_mul, ← measureReal_inter_eq (measurableSet_fiber hX _)]
  simpa only [Set.inter_comm] using sum_measureReal_inter_fiber (μ := μ) hX (Y ⁻¹' {t})

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- Jensen's inequality for the conditional probabilities of `Y = t`. -/
private theorem sum_negMulLog_cond_le [IsProbabilityMeasure μ] (hX : Measurable X) (t : T) :
    ∑ s, μ.real (X ⁻¹' {s}) • negMulLog (μ[|X ⁻¹' {s}].real (Y ⁻¹' {t})) ≤
      negMulLog (μ.real (Y ⁻¹' {t})) := by
  rw [← sum_mul_cond_fiber hX t]
  exact concaveOn_negMulLog.le_map_sum (fun _ _ => measureReal_nonneg) (sum_measureReal_fiber hX)
    fun _ _ => measureReal_nonneg

omit [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- **Conditioning lowers the entropy**: `H(Y | X) ≤ H(Y)`. -/
theorem condEntropy_le [IsProbabilityMeasure μ] (hX : Measurable X) (Y : Ω → T) :
    condEntropy μ Y X ≤ entropy μ Y := by
  rw [condEntropy_eq_sum_sum]
  exact sum_le_sum fun t _ => sum_negMulLog_cond_le hX t

omit [Fintype S] [Fintype T] in
/-- Two variables with finitely many values are independent if and only if the probabilities of all
pairs of values are products. -/
private theorem indepFun_iff_forall_fiber [Finite S] [Finite T] [IsFiniteMeasure μ]
    (hX : Measurable X) (hY : Measurable Y) : IndepFun X Y μ ↔ ∀ s t,
      μ.real (X ⁻¹' {s} ∩ Y ⁻¹' {t}) = μ.real (X ⁻¹' {s}) * μ.real (Y ⁻¹' {t}) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    ext_iff_measureReal_singleton, Prod.forall]
  refine forall₂_congr fun s t => ?_
  rw [map_measureReal_apply (hX.prodMk hY) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, measureReal_prod_prod,
    map_measureReal_apply hX (measurableSet_singleton _),
    map_measureReal_apply hY (measurableSet_singleton _)]
  rfl

/-- **Equality case**: `H(Y | X) = H(Y)` if and only if `X` and `Y` are independent. -/
theorem condEntropy_eq_iff_indepFun [IsProbabilityMeasure μ] (hX : Measurable X)
    (hY : Measurable Y) : condEntropy μ Y X = entropy μ Y ↔ IndepFun X Y μ := by
  rw [condEntropy_eq_sum_sum, entropy_def, sum_eq_sum_iff_of_le fun t _ =>
    sum_negMulLog_cond_le hX t, indepFun_iff_forall_fiber hX hY, forall_comm]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun t => ?_
  rw [← sum_mul_cond_fiber hX t, eq_comm, strictConcaveOn_negMulLog.map_sum_eq_iff'
    (fun _ _ => measureReal_nonneg) (sum_measureReal_fiber hX) fun _ _ => measureReal_nonneg]
  refine forall_congr' fun s => ?_
  simp only [mem_univ, forall_const, measureReal_inter_eq (measurableSet_fiber hX s)]
  rw [mul_eq_mul_left_iff, or_iff_not_imp_right]

omit [MeasurableSpace T] [MeasurableSingletonClass T] in
/-- **Conditioning on more lowers the entropy**: `H(Y | X, Z) ≤ H(Y | Z)`. -/
theorem condEntropy_prodMk_le [IsProbabilityMeasure μ] (hX : Measurable X) (hZ : Measurable Z)
    (Y : Ω → T) : condEntropy μ Y (fun ω => (X ω, Z ω)) ≤ condEntropy μ Y Z := by
  rw [condEntropy_def μ Y fun ω => (X ω, Z ω), Fintype.sum_prod_type_right, condEntropy_def μ Y Z]
  refine sum_le_sum fun u _ => ?_
  have hu := measurableSet_fiber hZ u
  -- under the condition `Z = u` this is the inequality `H(Y | X) ≤ H(Y)`
  have hfib (s : S) : (fun ω => (X ω, Z ω)) ⁻¹' {(s, u)} = Z ⁻¹' {u} ∩ X ⁻¹' {s} := by
    ext ω
    simp [and_comm]
  rcases eq_or_ne (μ (Z ⁻¹' {u})) 0 with h0 | h0
  · have h0' (s : S) : μ.real (Z ⁻¹' {u} ∩ X ⁻¹' {s}) = 0 :=
      (measureReal_eq_zero_iff).2 (measure_mono_null Set.inter_subset_left h0)
    simp [hfib, h0', measureReal_def, h0]
  · have := cond_isProbabilityMeasure h0
    calc ∑ s, μ.real ((fun ω => (X ω, Z ω)) ⁻¹' {(s, u)}) *
          entropy μ[|(fun ω => (X ω, Z ω)) ⁻¹' {(s, u)}] Y
        = μ.real (Z ⁻¹' {u}) * condEntropy μ[|Z ⁻¹' {u}] Y X := by
          rw [condEntropy_def, mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [hfib, cond_cond_eq_cond_inter hu (measurableSet_fiber hX s), measureReal_inter_eq hu,
            mul_assoc]
      _ ≤ μ.real (Z ⁻¹' {u}) * entropy μ[|Z ⁻¹' {u}] Y := by
          exact mul_le_mul_of_nonneg_left (condEntropy_le hX Y) measureReal_nonneg

/-- If `X'` is a function of `X`, then `H(Y | X) ≤ H(Y | X')`. -/
theorem condEntropy_anti [IsProbabilityMeasure μ] {X' : Ω → U} (hX : Measurable X)
    (hX' : Measurable X') (hY : Measurable Y) (h : X'.FactorsThrough X) :
    condEntropy μ Y X ≤ condEntropy μ Y X' := by
  refine le_trans (le_of_eq ?_) (condEntropy_prodMk_le hX hX' Y)
  -- the pair `(X, X')` and `X` are functions of each other
  rw [condEntropy_eq_sub hX hY, condEntropy_eq_sub (hX.prodMk hX') hY]
  congr 1
  · refine entropy_congr_of_factorsThrough ((hX.prodMk hX').prodMk hY) (hX.prodMk hY)
      (fun ω ω' hω => ?_) fun ω ω' hω => ?_
    · simp only [Prod.mk.injEq] at hω ⊢
      exact ⟨hω.1.1, hω.2⟩
    · simp only [Prod.mk.injEq] at hω ⊢
      exact ⟨⟨hω.1, h hω.1⟩, hω.2⟩
  · exact entropy_congr_of_factorsThrough (hX.prodMk hX') hX
      (fun ω ω' hω => (Prod.mk.inj hω).1) fun ω ω' hω => Prod.ext hω (h hω)

/-! ### The number of values -/

omit [Fintype S] in
/-- A variable with values in `A` almost surely: the masses over `A` add up to one. -/
private theorem sum_measureReal_fiber_of_ae_mem [IsProbabilityMeasure μ] (hX : Measurable X)
    {A : Finset S} (hA : ∀ᵐ ω ∂μ, X ω ∈ A) : ∑ s ∈ A, μ.real (X ⁻¹' {s}) = 1 := by
  rw [sum_measureReal_preimage_singleton A fun s _ => measurableSet_fiber hX s,
    ← probReal_univ (μ := μ)]
  exact measureReal_congr (Filter.eventuallyEqSet_univ.2 hA)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The entropy of a variable with values in `A` is a sum over `A`. -/
private theorem entropy_eq_sum_of_ae_mem [IsProbabilityMeasure μ] {A : Finset S}
    (hA : ∀ᵐ ω ∂μ, X ω ∈ A) : entropy μ X = ∑ s ∈ A, negMulLog (μ.real (X ⁻¹' {s})) := by
  classical
  refine (sum_subset (subset_univ A) fun s _ hs => ?_).symm
  rw [(measureReal_eq_zero_iff).2 (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hA)),
    negMulLog_zero]
  simpa [Set.mem_singleton_iff.1 hω] using hs

omit [Fintype S] in
/-- The uniform weights on `A`: their sum, and the mean of the masses of `X`. -/
private theorem uniform_weights [IsProbabilityMeasure μ] (hX : Measurable X) {A : Finset S}
    (hA : ∀ᵐ ω ∂μ, X ω ∈ A) : 0 < (#A : ℝ) ∧ ∑ _s ∈ A, (#A : ℝ)⁻¹ = 1 ∧
      ∑ s ∈ A, (#A : ℝ)⁻¹ • μ.real (X ⁻¹' {s}) = (#A : ℝ)⁻¹ := by
  have hsum := sum_measureReal_fiber_of_ae_mem hX hA
  have hne : A.Nonempty := nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hpos : 0 < (#A : ℝ) := Nat.cast_pos.2 hne.card_pos
  exact ⟨hpos, by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'],
    by rw [← smul_sum, hsum, smul_eq_mul, mul_one]⟩

/-- **The number of values bounds the entropy**: if the values of `X` lie in `A`, then
`H(X) ≤ log #A`. -/
theorem entropy_le_log_card [IsProbabilityMeasure μ] (hX : Measurable X) {A : Finset S}
    (hA : ∀ᵐ ω ∂μ, X ω ∈ A) : entropy μ X ≤ log #A := by
  obtain ⟨hpos, h₁, h₂⟩ := uniform_weights hX hA
  have h := concaveOn_negMulLog.le_map_sum (t := A) (w := fun _ => (#A : ℝ)⁻¹)
    (p := fun s => μ.real (X ⁻¹' {s})) (fun _ _ => by positivity) h₁ fun _ _ => measureReal_nonneg
  rw [h₂, ← smul_sum, ← entropy_eq_sum_of_ae_mem hA, smul_eq_mul, negMulLog, log_inv,
    neg_mul_neg] at h
  exact le_of_mul_le_mul_left h (inv_pos.2 hpos)

/-- **Equality case**: `H(X) = log #A` if and only if `X` is uniform on `A`. -/
theorem entropy_eq_log_card_iff [IsProbabilityMeasure μ] (hX : Measurable X) {A : Finset S}
    (hA : ∀ᵐ ω ∂μ, X ω ∈ A) :
    entropy μ X = log #A ↔ ∀ s ∈ A, μ.real (X ⁻¹' {s}) = (#A : ℝ)⁻¹ := by
  obtain ⟨hpos, h₁, h₂⟩ := uniform_weights hX hA
  have h := strictConcaveOn_negMulLog.map_sum_eq_iff' (t := A) (w := fun _ => (#A : ℝ)⁻¹)
    (p := fun s => μ.real (X ⁻¹' {s})) (fun _ _ => by positivity) h₁ fun _ _ => measureReal_nonneg
  rw [h₂, ← smul_sum, ← entropy_eq_sum_of_ae_mem hA, smul_eq_mul, negMulLog, log_inv,
    neg_mul_neg, mul_right_inj' (inv_pos.2 hpos).ne', eq_comm] at h
  simpa [(inv_pos.2 hpos).ne'] using h

end BernoulliCube
