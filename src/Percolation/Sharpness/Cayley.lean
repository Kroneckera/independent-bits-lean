/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Percolation.Sharpness.MeanField

/-!
# Subcritical and supercritical phases on Cayley networks

Outline: `GUIDE.md` §12.4.

Bond percolation with one bias `p` on the Cayley network of finitely many steps `s : ι → Γ` in a
countable additive group. For a finite set `S ∋ 0` let

`φ_p(S) = p ∑_{x ∈ S} (number of the bonds from x to points outside S) P_p(0 ↔ x inside S)`,

the mean number of the open bonds through which the cluster of `0` inside `S` leaves `S`
(`Network.exitMean`). It separates two phases.

* `Network.measureReal_hitEvent_le_exitMean_mul`: if the set `T` does not meet `S` and every point
  just outside `S` is joined to `T` with probability at most `C`, then `0` is joined to `T` with
  probability at most `φ_p(S) C`.
* `Network.measureReal_hitEvent_le_exitMean_pow`: hence `P_p(0 ↔ T_k) ≤ φ_p(S) ^ k` for sets `T_k`
  that need `k` such steps.
* `Network.sum_connProb_le`, `Network.summable_connProb`, `Network.tsum_connProb_le`: if
  `φ_p(S) < 1`, the mean cluster size is at most `|S| / (1 - φ_p(S))`;
  `Network.measureReal_infinite_eq_zero`: then there is no infinite cluster.
* `Network.div_le_measureReal_infinite`: if `φ_p(S) ≥ 1` for all finite `S ∋ 0`, then at every bias
  `q ≥ p` the cluster of `0` is infinite with probability at least `(q - p) / (q (1 - p))`.

Source: H. Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for
Bernoulli percolation on `ℤ^d`*, 2016.
-/

@[expose] public section

open BernoulliCube Filter Finset MeasureTheory Topology

namespace Percolation.Network

variable {Γ ι : Type*} [AddGroup Γ] [DecidableEq Γ] [Fintype ι] (s : ι → Γ)

/-! ### The boundary of a finite set -/

/-- The number of the bonds from `x` to points outside `S`. -/
def exitDegree (S : Finset Γ) (x : Γ) : ℕ :=
  #{i | x + s i ∉ S} + #{i | x - s i ∉ S}

/-- Unfolding of `Network.exitDegree`. -/
theorem exitDegree_def (S : Finset Γ) (x : Γ) :
    exitDegree s S x = #{i | x + s i ∉ S} + #{i | x - s i ∉ S} :=
  rfl

/-- Every point has two bonds for each step. -/
theorem exitDegree_le (S : Finset Γ) (x : Γ) : exitDegree s S x ≤ 2 * Fintype.card ι := by
  rw [exitDegree_def, two_mul]
  exact add_le_add (card_le_univ _) (card_le_univ _)

/-- The points outside `S` that are joined to a point of `S` by a bond. -/
def outerBoundary (S : Finset Γ) : Finset Γ :=
  {z ∈ S.biUnion fun x => univ.image (fun i => x + s i) ∪ univ.image fun i => x - s i | z ∉ S}

variable {s} in
/-- A point of the outer boundary of `S` lies outside `S`, one step away from a point of `S`. -/
theorem mem_outerBoundary {S : Finset Γ} {z : Γ} :
    z ∈ outerBoundary s S ↔ z ∉ S ∧ ∃ x ∈ S, ∃ i, x + s i = z ∨ x - s i = z := by
  simp only [outerBoundary, mem_filter, mem_biUnion, mem_union, mem_image, mem_univ, true_and,
    ← exists_or]
  exact and_comm

/-! ### The mean number of exits -/

/-- The mean number of the open bonds through which the cluster of `0` inside `S` leaves `S`:
`φ_p(S) = p ∑_{x ∈ S} (number of the bonds from x to points outside S) P_p(0 ↔ x inside S)`. -/
noncomputable def exitMean (p : unitInterval) (S : Finset Γ) : ℝ :=
  p * ∑ x ∈ S, exitDegree s S x * (cayley s).connProbIn (fun _ => p) S 0 x

/-- Unfolding of `Network.exitMean`. -/
theorem exitMean_def (p : unitInterval) (S : Finset Γ) : exitMean s p S =
    p * ∑ x ∈ S, exitDegree s S x * (cayley s).connProbIn (fun _ => p) S 0 x :=
  rfl

/-- The mean number of exits is nonnegative. -/
theorem exitMean_nonneg (p : unitInterval) (S : Finset Γ) : 0 ≤ exitMean s p S :=
  mul_nonneg unitInterval.nonneg' <| sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (connProbIn_nonneg ..)

variable [Countable Γ]

/-- The mean number of exits grows with the bias. -/
theorem exitMean_mono {p q : unitInterval} (hpq : p ≤ q) (S : Finset Γ) :
    exitMean s p S ≤ exitMean s q S := by
  refine mul_le_mul hpq (sum_le_sum fun x _ => ?_) (sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (connProbIn_nonneg ..)) unitInterval.nonneg'
  exact mul_le_mul_of_nonneg_left ((cayley s).connProbIn_mono S (fun _ => hpq) 0 x)
    (Nat.cast_nonneg _)

omit [Countable Γ] in
/-- The mean number of exits is a continuous function of the bias. -/
theorem continuous_exitMean (S : Finset Γ) : Continuous fun p => exitMean s p S := by
  refine continuous_subtypeVal.mul (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
  have hdep : DependsOn (· ∈ {ω : Γ × ι → Bool | (cayley s).conn ((cayley s).inside S ω) 0 x})
      ((S ×ˢ univ : Finset (Γ × ι)) : Set (Γ × ι)) := fun ω ω' h => by
    refine congrArg (fun r : Setoid Γ => r 0 x) (congrArg (cayley s).conn
      ((cayley s).dependsOn_inside S fun e he => h e ?_))
    exact mem_coe.2 (mem_product.2 ⟨mem_coe.1 (he (by simp)), mem_univ _⟩)
  exact (continuous_bernMeasure_of_dependsOn hdep).comp (continuous_pi fun _ => continuous_id)

/-! ### The Simon–Lieb inequality on a Cayley network -/

omit [Fintype ι] in
/-- The probability that `z` is joined to `T` is the probability that `0` is joined to the translate
of `T` by `-z`. -/
theorem measureReal_hitEvent_cayley [Countable ι] (p : unitInterval) (T : Set Γ) (z : Γ) :
    (bernMeasure fun _ => p).real ((cayley s).hitEvent T z) =
      (bernMeasure fun _ => p).real ((cayley s).hitEvent ((z + ·) ⁻¹' T) 0) := by
  rw [← (measurePreserving_cayley_add_left (fun _ : ι => p) z).measureReal_preimage
    ((cayley s).measurableSet_hitEvent _ 0).nullMeasurableSet]
  refine congrArg _ (Set.ext fun ω => ?_)
  simp only [mem_hitEvent, Set.mem_preimage, ← conn_cayley_add_left z, add_zero]
  exact ⟨fun ⟨y, hy, h⟩ => ⟨-z + y, by simpa using hy, by simpa using h⟩,
    fun ⟨y, hy, h⟩ => ⟨_, hy, h⟩⟩

/-- The Simon–Lieb inequality on a Cayley network, with the sum over the bonds written out. -/
theorem measureReal_hitEvent_le_sum_cayley (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    {T : Set Γ} (hT : ∀ y ∈ T, y ∉ S) :
    (bernMeasure fun _ => p).real ((cayley s).hitEvent T 0) ≤
      p * ∑ x ∈ S, (cayley s).connProbIn (fun _ => p) S 0 x *
        (∑ i with x + s i ∉ S, (bernMeasure fun _ => p).real ((cayley s).hitEvent T (x + s i)) +
          ∑ i with x - s i ∉ S,
            (bernMeasure fun _ => p).real ((cayley s).hitEvent T (x - s i))) := by
  set μ := bernMeasure fun _ : Γ × ι => p
  refine ((isBond_cayley s).measureReal_hitEvent_le_sum _ hT h0).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (connProbIn_nonneg ..)
  have hsub : (cayley s).stepEvent S T {x} x ⊆
      (⋃ i ∈ ({i | x + s i ∉ S} : Finset ι),
        {ω | ω (x, i) = true} ∩ (cayley s).avoid {x} ⁻¹' (cayley s).hitEvent T (x + s i)) ∪
      ⋃ i ∈ ({i | x - s i ∉ S} : Finset ι),
        {ω | ω (x - s i, i) = true} ∩
          (cayley s).avoid {x} ⁻¹' (cayley s).hitEvent T (x - s i) := by
    rintro ω ⟨⟨g, i⟩, he, hxe, z, hz, hze, hω⟩
    simp only [members_cayley, mem_insert, mem_singleton] at hxe hze
    rcases hxe with rfl | rfl
    · rcases hze with rfl | rfl
      · exact absurd hx hz
      · exact .inl (Set.mem_biUnion (x := i) (by simpa using hz) ⟨he, hω⟩)
    · rcases hze with rfl | rfl
      · refine .inr (Set.mem_biUnion (x := i) (by simpa using hz) ⟨?_, ?_⟩)
        · simpa using he
        · simpa using hω
      · exact absurd hx hz
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [mul_add, mul_sum, mul_sum]
  refine add_le_add ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => ?_))
    ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => ?_))
  · exact (cayley s).measureReal_step_le_mul (fun _ => p) T (by simp) _
  · exact (cayley s).measureReal_step_le_mul (fun _ => p) T (by simp) _

omit [Countable Γ] in
/-- A sum over the exits from `S` of a function that is at most `C` on the outer boundary. -/
private theorem exit_sum_le (p : unitInterval) (S : Finset Γ) {f : Γ → ℝ} {C : ℝ}
    (hf : ∀ z ∈ outerBoundary s S, f z ≤ C) :
    p * ∑ x ∈ S, (cayley s).connProbIn (fun _ => p) S 0 x *
      (∑ i with x + s i ∉ S, f (x + s i) + ∑ i with x - s i ∉ S, f (x - s i)) ≤
        exitMean s p S * C := by
  rw [exitMean_def, mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) unitInterval.nonneg'
  rw [mul_right_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (connProbIn_nonneg ..)
  rw [exitDegree_def, Nat.cast_add, add_mul, ← nsmul_eq_mul, ← nsmul_eq_mul]
  refine add_le_add (sum_le_card_nsmul _ _ _ fun i hi => hf _ ?_)
    (sum_le_card_nsmul _ _ _ fun i hi => hf _ ?_)
  · exact mem_outerBoundary.2 ⟨(mem_filter.1 hi).2, x, hx, i, .inl rfl⟩
  · exact mem_outerBoundary.2 ⟨(mem_filter.1 hi).2, x, hx, i, .inr rfl⟩

/-- **One step of the decay.** Let `S ∋ 0` be a finite set that contains no point of `T`. If every
point of the outer boundary of `S` is joined to `T` with probability at most `C`, then `0` is joined
to `T` with probability at most `φ_p(S) C`. -/
theorem measureReal_hitEvent_le_exitMean_mul (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    {T : Set Γ} (hT : ∀ y ∈ T, y ∉ S) {C : ℝ} (hC : ∀ z ∈ outerBoundary s S,
      (bernMeasure fun _ => p).real ((cayley s).hitEvent T z) ≤ C) :
    (bernMeasure fun _ => p).real ((cayley s).hitEvent T 0) ≤ exitMean s p S * C :=
  (measureReal_hitEvent_le_sum_cayley s p h0 hT).trans (exit_sum_le s p S
    (f := fun z => (bernMeasure fun _ => p).real ((cayley s).hitEvent T z)) hC)

/-- **Exponential decay.** Let `T 0, T 1, …` be sets such that `T (k + 1)` does not meet the finite
set `S ∋ 0`, and such that `y ∈ T (k + 1)` implies `-z + y ∈ T k` for all points `z` of the outer
boundary of `S`. Then `0` is joined to `T k` with probability at most `φ_p(S) ^ k`. -/
theorem measureReal_hitEvent_le_exitMean_pow (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    {T : ℕ → Set Γ} (hS : ∀ k, ∀ y ∈ T (k + 1), y ∉ S)
    (hT : ∀ k, ∀ y ∈ T (k + 1), ∀ z ∈ outerBoundary s S, -z + y ∈ T k) (k : ℕ) :
    (bernMeasure fun _ => p).real ((cayley s).hitEvent (T k) 0) ≤ exitMean s p S ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    refine measureReal_hitEvent_le_exitMean_mul s p h0 (hS k) fun z hz => ?_
    rw [measureReal_hitEvent_cayley]
    refine (measureReal_mono ?_).trans ih
    rintro ω ⟨y, hy, h⟩
    exact ⟨y, by simpa using hT k _ hy z hz, h⟩

/-! ### The mean cluster size -/

/-- **The mean cluster size.** If `φ_p(S) < 1` for a finite set `S ∋ 0`, then the probabilities
`P_p(0 ↔ y)` over any finite set of points `y` sum to at most `|S| / (1 - φ_p(S))`. -/
theorem sum_connProb_le (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S) (h1 : exitMean s p S < 1)
    (W : Finset Γ) :
    ∑ y ∈ W, (cayley s).connProb (fun _ => p) 0 y ≤ #S / (1 - exitMean s p S) := by
  set φ := exitMean s p S
  have hφ : 0 ≤ φ := exitMean_nonneg s p S
  have hhit : ∀ y z, (cayley s).connProb (fun _ => p) z y =
      (bernMeasure fun _ => p).real ((cayley s).hitEvent {y} z) := fun y z =>
    congrArg _ (Set.ext fun ω => by simp)
  -- iteration of the Simon–Lieb inequality for the points outside `S`
  have key : ∀ (n : ℕ) (W : Finset Γ) (z : Γ), ∑ y ∈ W, (cayley s).connProb (fun _ => p) z y ≤
      #S * ∑ j ∈ range n, φ ^ j + φ ^ n * #W := fun n => by
    induction n with
    | zero =>
      intro W z
      simpa using sum_le_card_nsmul W _ 1 fun y _ => (cayley s).connProb_le_one (fun _ => p) z y
    | succ n ih =>
      -- it is enough to start at `0`
      suffices h : ∀ W : Finset Γ, ∑ y ∈ W, (cayley s).connProb (fun _ => p) 0 y ≤
          #S * ∑ j ∈ range (n + 1), φ ^ j + φ ^ (n + 1) * #W by
        intro W z
        have h' := h (W.map (Equiv.addLeft (-z)).toEmbedding)
        rw [sum_map, card_map] at h'
        refine (sum_congr rfl fun y _ => ?_).trans_le h'
        have := connProb_cayley_add_left s (fun _ => p) (-z) z y
        simpa using this.symm
      intro W
      have hW : ∑ y ∈ W with y ∉ S, (cayley s).connProb (fun _ => p) 0 y ≤
          φ * (#S * ∑ j ∈ range n, φ ^ j + φ ^ n * #W) := by
        refine le_trans ?_ (exit_sum_le s p S (f := fun z =>
          ∑ y ∈ W with y ∉ S, (cayley s).connProb (fun _ => p) z y) fun z _ => ?_)
        · refine (sum_le_sum (g := fun y => p * ∑ x ∈ S,
            (cayley s).connProbIn (fun _ => p) S 0 x *
              (∑ i with x + s i ∉ S, (cayley s).connProb (fun _ => p) (x + s i) y +
                ∑ i with x - s i ∉ S, (cayley s).connProb (fun _ => p) (x - s i) y))
              fun y hy => ?_).trans_eq ?_
          · simp only [hhit]
            refine measureReal_hitEvent_le_sum_cayley s p h0 ?_
            rintro _ rfl
            exact (mem_filter.1 hy).2
          · rw [← mul_sum, sum_comm]
            refine congrArg _ (sum_congr rfl fun x _ => ?_)
            rw [← mul_sum, sum_add_distrib, sum_comm, sum_comm (s := {y ∈ W | y ∉ S})]
        · refine (ih _ z).trans ?_
          gcongr
          exact filter_subset _ W
      have hS : ∑ y ∈ W with y ∈ S, (cayley s).connProb (fun _ => p) 0 y ≤ #S := by
        refine (sum_le_card_nsmul _ _ 1 fun y _ =>
          (cayley s).connProb_le_one (fun _ => p) 0 y).trans ?_
        rw [nsmul_one]
        exact_mod_cast card_le_card fun y hy => (mem_filter.1 hy).2
      rw [← sum_filter_add_sum_filter_not W (· ∈ S)]
      refine (add_le_add hS hW).trans_eq ?_
      rw [sum_range_succ', pow_zero, pow_succ', mul_add, mul_add, mul_one, ← mul_assoc φ (φ ^ n)]
      simp only [pow_succ', ← mul_sum]
      ring
  have hlim : Tendsto (fun n : ℕ => #S * ∑ j ∈ range n, φ ^ j + φ ^ n * #W) atTop
      (𝓝 (#S * (1 - φ)⁻¹ + 0 * #W)) :=
    ((hasSum_geometric_of_lt_one hφ h1).tendsto_sum_nat.const_mul _).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hφ h1).mul_const _)
  rw [zero_mul, add_zero, ← div_eq_mul_inv] at hlim
  exact ge_of_tendsto' hlim fun n => key n W 0

/-- If `φ_p(S) < 1` for a finite set `S ∋ 0`, then the mean cluster size is finite. -/
theorem summable_connProb (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    (h1 : exitMean s p S < 1) : Summable ((cayley s).connProb (fun _ => p) 0) :=
  summable_of_sum_le (fun _ => connProb_nonneg ..) (sum_connProb_le s p h0 h1)

/-- If `φ_p(S) < 1` for a finite set `S ∋ 0`, then the mean cluster size is at most
`|S| / (1 - φ_p(S))`. -/
theorem tsum_connProb_le (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    (h1 : exitMean s p S < 1) :
    ∑' y, (cayley s).connProb (fun _ => p) 0 y ≤ #S / (1 - exitMean s p S) :=
  (summable_connProb s p h0 h1).tsum_le_of_sum_le (sum_connProb_le s p h0 h1)

/-- **No percolation.** If `φ_p(S) < 1` for a finite set `S ∋ 0`, then the cluster of `0` is
almost surely finite. -/
theorem measureReal_infinite_eq_zero (p : unitInterval) {S : Finset Γ} (h0 : 0 ∈ S)
    (h1 : exitMean s p S < 1) :
    (bernMeasure fun _ => p).real {ω | {y | (cayley s).conn ω 0 y}.Infinite} = 0 := by
  have hsum : ∑' y, bernMeasure (fun _ => p) {ω | (cayley s).conn ω 0 y} ≠ ⊤ := by
    have := (summable_connProb s p h0 h1).tsum_ofReal_ne_top
    simpa only [connProb_def, ofReal_measureReal (measure_ne_top _ _)] using this
  have h := ae_finite_setOfPred_mem hsum
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
  exact .inl h

/-! ### The mean-field lower bound -/

omit [Countable Γ] in
/-- The mean number of exits from `S`, as a sum of the probabilities of boundary events: `F` is any
finite set of bonds that contains all bonds that meet `S`. -/
theorem exitMean_le_sum_boundaryEvent (p : unitInterval) {S : Finset Γ} {F : Finset (Γ × ι)}
    (hF : ∀ e, ¬Disjoint ((cayley s).members e) S → e ∈ F) :
    exitMean s p S ≤
      p * ∑ e ∈ F, (bernMeasure fun _ => p).real ((cayley s).boundaryEvent S 0 e) := by
  classical
  refine mul_le_mul_of_nonneg_left ?_ unitInterval.nonneg'
  let f : Γ × ι → ℝ := fun e => (bernMeasure fun _ => p).real ((cayley s).boundaryEvent S 0 e)
  let g : Γ × ι → Γ × ι := fun e => (e.1 - s e.2, e.2)
  have hg : Function.Injective g := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_injective h1) rfl
  let E₁ : Finset (Γ × ι) := {e ∈ S ×ˢ univ | e.1 + s e.2 ∉ S}
  let E₂ : Finset (Γ × ι) := {e ∈ S ×ˢ univ | e.1 - s e.2 ∉ S}
  have hE₁ : ∀ x i, (x, i) ∈ E₁ ↔ x ∈ S ∧ x + s i ∉ S := fun x i => by simp [E₁]
  have hE₂ : ∀ x i, (x, i) ∈ E₂ ↔ x ∈ S ∧ x - s i ∉ S := fun x i => by simp [E₂]
  calc ∑ x ∈ S, exitDegree s S x * (cayley s).connProbIn (fun _ => p) S 0 x
      = ∑ e ∈ E₁, (cayley s).connProbIn (fun _ => p) S 0 e.1 +
          ∑ e ∈ E₂, (cayley s).connProbIn (fun _ => p) S 0 e.1 := by
        simp only [E₁, E₂, sum_filter, sum_product, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, exitDegree_def,
          Nat.cast_add, add_mul, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ∑ e ∈ E₁, f e + ∑ e ∈ E₂, f (g e) := by
        refine add_le_add (sum_le_sum ?_) (sum_le_sum ?_)
        · rintro ⟨x, i⟩ he
          obtain ⟨hx, hi⟩ := (hE₁ x i).1 he
          exact (cayley s).connProbIn_le_measureReal_boundaryEvent _ 0 (by simp) (mem_coe.2 hx)
            fun h => hi (mem_coe.1 (h (by simp)))
        · rintro ⟨x, i⟩ he
          obtain ⟨hx, hi⟩ := (hE₂ x i).1 he
          exact (cayley s).connProbIn_le_measureReal_boundaryEvent _ 0 (by simp [g])
            (mem_coe.2 hx) fun h => hi (mem_coe.1 (h (by simp [g])))
    _ = ∑ e ∈ E₁ ∪ E₂.image g, f e := by
        rw [sum_union, sum_image hg.injOn]
        refine Finset.disjoint_left.2 fun e h₁ h₂ => ?_
        obtain ⟨⟨x, i⟩, he, rfl⟩ := mem_image.1 h₂
        exact ((hE₂ x i).1 he).2 ((hE₁ _ _).1 h₁).1
    _ ≤ ∑ e ∈ F, f e := by
        refine sum_le_sum_of_subset_of_nonneg (union_subset ?_ (image_subset_iff.2 ?_))
          fun _ _ _ => measureReal_nonneg
        · rintro ⟨x, i⟩ he
          exact hF _ (Finset.not_disjoint_iff.2 ⟨x, by simp, ((hE₁ x i).1 he).1⟩)
        · rintro ⟨x, i⟩ he
          exact hF _ (Finset.not_disjoint_iff.2 ⟨x, by simp [g], ((hE₂ x i).1 he).1⟩)

omit [Countable Γ] [Fintype ι] in
/-- Finitely many bonds of a Cayley network meet a given finite set. -/
theorem exists_finset_forall_not_disjoint [Finite ι] (Λ : Finset Γ) :
    ∃ F : Finset (Γ × ι), ∀ e, ¬Disjoint ((cayley s).members e) Λ → e ∈ F := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨Λ ×ˢ univ ∪ (Λ ×ˢ univ).image fun e => (e.1 - s e.2, e.2), ?_⟩
  rintro ⟨x, i⟩ h
  obtain ⟨y, hy, hyΛ⟩ := Finset.not_disjoint_iff.1 h
  simp only [members_cayley, mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact mem_union_left _ (mem_product.2 ⟨hyΛ, mem_univ i⟩)
  · exact mem_union_right _ (mem_image.2 ⟨(x + s i, i), mem_product.2 ⟨hyΛ, mem_univ i⟩, by simp⟩)

/-- **The mean-field lower bound.** If `φ_p(S) ≥ 1` for every finite set `S ∋ 0`, then at every bias
`q ≥ p` the cluster of `0` is infinite with probability at least `(q - p) / (q (1 - p))`. -/
theorem div_le_measureReal_infinite {p q : unitInterval} (hpq : p ≤ q)
    (h : ∀ S : Finset Γ, 0 ∈ S → 1 ≤ exitMean s p S) :
    (q - p : ℝ) / (q * (1 - p)) ≤
      (bernMeasure fun _ => q).real {ω | {y | (cayley s).conn ω 0 y}.Infinite} := by
  set μ := bernMeasure fun _ : Γ × ι => q
  have hinter : {ω : Γ × ι → Bool | {y | (cayley s).conn ω 0 y}.Infinite} =
      ⋂ Λ : Finset Γ, (cayley s).hitEvent (Λ : Set Γ)ᶜ 0 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_hitEvent, Set.mem_compl_iff, mem_coe]
    refine ⟨fun hinf Λ => ?_, fun hΛ hfin => ?_⟩
    · obtain ⟨y, hy, hyΛ⟩ := hinf.exists_notMem_finset Λ
      exact ⟨y, hyΛ, hy⟩
    · obtain ⟨y, hy, hoy⟩ := hΛ hfin.toFinset
      exact hy (hfin.mem_toFinset.2 hoy)
  have hlim : Tendsto (fun Λ : Finset Γ => μ.real ((cayley s).hitEvent (Λ : Set Γ)ᶜ 0)) atTop
      (𝓝 (μ.real {ω | {y | (cayley s).conn ω 0 y}.Infinite})) := by
    rw [hinter]
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
      (fun Λ => ((cayley s).measurableSet_hitEvent _ 0).nullMeasurableSet) ?_
        ⟨∅, measure_ne_top _ _⟩)
    exact fun Λ Λ' hΛ ω ⟨y, hy, h⟩ => ⟨y, fun hy' => hy (hΛ hy'), h⟩
  refine ge_of_tendsto hlim ((eventually_ge_atTop {0}).mono fun Λ hΛ => ?_)
  obtain ⟨F, hF⟩ := exists_finset_forall_not_disjoint s Λ
  refine (cayley s).div_le_measureReal_hitEvent_compl (singleton_subset_iff.1 hΛ) hF hpq
    fun S hS h0 => (h S h0).trans (exitMean_le_sum_boundaryEvent s p fun e he => hF e ?_)
  exact fun hd => he (hd.mono_right hS)

end Percolation.Network
