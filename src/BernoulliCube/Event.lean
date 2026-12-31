/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Basic
public import BernoulliCube.Tools.Logic.DependsOn
public import BernoulliCube.Tools.Order.Indicator
public import BernoulliCube.Tools.Probability.PushForward
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Probabilities of events under a Bernoulli product

`bernProb p A` is the probability of the event `A ⊆ (ι → Bool)` under the product of Bernoulli
laws with success probabilities `p`, the expectation of its indicator. See `GUIDE.md`,
section 2.

Probability is finitely additive for every real vector `p`: disjoint events add up
(`bernProb_union_disjoint`), an event splits along another one
(`bernProb_inter_add_bernProb_diff`), and the complement has the complementary probability
(`bernProb_compl`). The probabilities of the values of a function add up to one
(`sum_bernProb_eq_one`). For a bias vector probability lies in `[0, 1]` and grows with the event.
The union bound holds for finite families (`bernProb_union_le`, `bernProb_biUnion_le`,
`bernProb_iUnion_le`), and Markov's inequality for nonnegative functions
(`bernProb_le_bernExp_div`). The expectation of a constant on an event is that constant times the
probability of the event, and the expectation of a product of two indicators is the probability of
the intersection. Inclusion–exclusion (`bernProb_union_add_inter`) and Bonferroni's inequality
(`sub_le_bernProb_inter`) hold for two events, and if each of `n` steps of a chain of events fails
with probability at most `c`, the first event holds without the last one with probability at most
`n c` (`bernProb_sdiff_le_of_forall_lt`). At the bias vector of a word an event has probability `0`
or `1` (`bernProb_ite_word`).

The probability of prescribed values on a set `J` is a product over `J`
(`bernProb_forall_mem_eq`): all coordinates of `J` succeed with probability `∏ i ∈ J, p i`
(`bernProb_forall_mem`), all fail with probability `∏ i ∈ J, (1 - p i)`
(`bernProb_forall_mem_false`), and exactly the coordinate `j` of `J` succeeds with probability
`p j ∏_{i ∈ J, i ≠ j} (1 - p i)` (`bernProb_eq_true_and_forall_ne`).

The laws of two functions of the cube are within `2 P(X ≠ Y)` in `ℓ¹` (the coupling inequality
`sum_abs_bernProb_sub_le`), within `P(X ≠ Y)` at every value (`abs_bernProb_sub_le`), and within
`√2 P(X ≠ Y)` in `ℓ²` (`sum_sq_bernProb_sub_le`).

Coordinates may be relabelled (`bernProb_comp_equiv`), an event of the coordinates in the range of
an embedding has the probability given by the restricted product (`bernProb_comp_embedding`),
coordinates that succeed with probability one may be fixed (`bernProb_sumElim_one`,
`bernProb_one_sumElim`), and coordinates of bias zero may be dropped (`bernExp_of_forall_eq_zero`).
On a product over `ι ⊕ κ` a probability is the mean of the conditional
probabilities given the coordinates in `ι` (`bernProb_sumElim`). Expectations and probabilities
are continuous in the biases (`continuous_bernExp`, `continuous_bernProb`), and the biases form a
compact set (`isCompact_setOf_isBias`), in which the biases of full support are dense: a closed
condition on the biases that holds in `(0, 1)` holds in `[0, 1]` (`IsBias.mem_of_isClosed`).

The law of a function of the cube is the push-forward of the weights (`bernProb_eq_pushMass`). The
indicator of an increasing event is increasing (`IsUpperSet.monotone_indicator_one`). A multiple
`r · 1_S` of the indicator of an upper set with positive mean has `r > 0`
(`pos_of_bernExp_indicator_const_pos`), so it is increasing and nonnegative
(`monotone_and_nonneg_of_isUpperSet_indicator`).
-/

@[expose] public section

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of the event `A` under the product of Bernoulli laws with success
probabilities `p`: the expectation of the indicator of `A`. -/
noncomputable def bernProb (p : ι → ℝ) (A : Set (ι → Bool)) : ℝ :=
  bernExp p (A.indicator 1)

/-- The probability of an event is the expectation of its indicator. -/
theorem bernProb_def (p : ι → ℝ) (A : Set (ι → Bool)) :
    bernProb p A = bernExp p (A.indicator 1) :=
  rfl

/-- The expectation of an indicator written with `if` is the probability of the event. -/
theorem bernExp_ite_one (p : ι → ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    bernExp p (fun x => if P x then 1 else 0) = bernProb p {x | P x} :=
  bernExp_congr p fun x => by simp [Set.indicator_apply]

/-- The probability of an event given by a decidable predicate, as a sum of weights. -/
theorem bernProb_setOf_eq_sum (p : ι → ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    bernProb p {x | P x} = ∑ x with P x, bernWeight p x := by
  rw [← bernExp_ite_one, bernExp_ite]

/-- The expectation of a constant on an event is the constant times the probability of the
event. -/
theorem bernExp_indicator_const (p : ι → ℝ) (A : Set (ι → Bool)) (r : ℝ) :
    bernExp p (A.indicator fun _ => r) = r * bernProb p A := by
  rw [bernProb, ← bernExp_const_mul]
  exact bernExp_congr p fun x => by by_cases hx : x ∈ A <;> simp [hx]

/-- The empty event has probability zero. -/
@[simp]
theorem bernProb_empty (p : ι → ℝ) : bernProb p ∅ = 0 := by
  rw [bernProb, Set.indicator_empty]
  exact bernExp_const p 0

/-- The sure event has probability one. -/
@[simp]
theorem bernProb_univ (p : ι → ℝ) : bernProb p Set.univ = 1 := by
  rw [bernProb, Set.indicator_univ]
  exact bernExp_const p 1

/-- Two disjoint events have additive probabilities. -/
theorem bernProb_union_disjoint (p : ι → ℝ) {A B : Set (ι → Bool)} (h : Disjoint A B) :
    bernProb p (A ∪ B) = bernProb p A + bernProb p B := by
  rw [bernProb, Set.indicator_union_of_disjoint h]
  exact bernExp_add p _ _

/-- An event splits along any other event. -/
theorem bernProb_inter_add_bernProb_diff (p : ι → ℝ) (A B : Set (ι → Bool)) :
    bernProb p (A ∩ B) + bernProb p (A \ B) = bernProb p A := by
  rw [← bernProb_union_disjoint p Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff]

/-- **Inclusion–exclusion** for two events. -/
theorem bernProb_union_add_inter (p : ι → ℝ) (A B : Set (ι → Bool)) :
    bernProb p (A ∪ B) + bernProb p (A ∩ B) = bernProb p A + bernProb p B := by
  rw [bernProb_def, bernProb_def, bernProb_def, bernProb_def, ← bernExp_add, ← bernExp_add]
  exact bernExp_congr p fun x => by
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- The complement of an event has the complementary probability. -/
theorem bernProb_compl (p : ι → ℝ) (A : Set (ι → Bool)) : bernProb p Aᶜ = 1 - bernProb p A := by
  rw [eq_sub_iff_add_eq', ← bernProb_union_disjoint p disjoint_compl_right, Set.union_compl_self,
    bernProb_univ]

/-- The probability of a single word is its weight. -/
@[simp]
theorem bernProb_singleton (p : ι → ℝ) (x : ι → Bool) : bernProb p {x} = bernWeight p x := by
  rw [← bernExp_ite_eq, bernExp_ite_one, Set.ofPred_eq_eq_singleton]

/-- At the bias vector of a word `ω`, an event has probability `1` if it contains `ω`, and `0`
otherwise. -/
theorem bernProb_ite_word (ω : ι → Bool) (A : Set (ι → Bool)) :
    bernProb (fun i => if ω i then 1 else 0) A = A.indicator 1 ω :=
  bernExp_ite_word _ ω

/-- The probabilities of the values of a function on the cube add up to one. -/
theorem sum_bernProb_eq_one {κ : Type*} [Fintype κ] (p : ι → ℝ) (X : (ι → Bool) → κ) :
    ∑ k, bernProb p {x | X x = k} = 1 := by
  classical
  simp only [← bernExp_ite_one, ← bernExp_finset_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, bernExp_const]

/-- The probabilities of the values of a function are the push-forward of the weights. -/
theorem bernProb_eq_pushMass {κ : Type*} [DecidableEq κ] (p : ι → ℝ) (X : (ι → Bool) → κ)
    (k : κ) : bernProb p {x | X x = k} = pushMass X (bernWeight p) k := by
  rw [bernProb_setOf_eq_sum, pushMass_apply]

/-- The parts of an event on which a function has its different values have probabilities that add
up to the probability of the event. -/
theorem sum_bernProb_inter_eq {κ : Type*} [Fintype κ] (p : ι → ℝ) (A : Set (ι → Bool))
    (X : (ι → Bool) → κ) : ∑ k, bernProb p (A ∩ {x | X x = k}) = bernProb p A := by
  classical
  simp only [bernProb_def, ← bernExp_finset_sum]
  refine bernExp_congr p fun x => ?_
  by_cases hA : x ∈ A <;> simp [Set.indicator_apply, hA]

/-- An event that does not depend on the word has probability `0` or `1`. -/
theorem bernProb_setOf_const (p : ι → ℝ) (Q : Prop) [Decidable Q] :
    bernProb p {_x : ι → Bool | Q} = if Q then 1 else 0 := by
  by_cases hQ : Q <;> simp [hQ]

/-! ### Prescribed coordinates -/

/-- **Prescribed coordinates**: the word agrees with `v` on `J` with the probability that is the
product over `i ∈ J` of `p i` where `v i = true` and `1 - p i` where `v i = false`. -/
theorem bernProb_forall_mem_eq (p : ι → ℝ) (J : Finset ι) (v : ι → Bool) :
    bernProb p {x | ∀ i ∈ J, x i = v i} = ∏ i ∈ J, if v i then p i else 1 - p i := by
  set t : ι → Finset Bool := fun i => if i ∈ J then {v i} else Finset.univ
  have hset : ({x | ∀ i ∈ J, x i = v i} : Finset (ι → Bool)) = Fintype.piFinset t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
    exact forall_congr' fun i => by split_ifs with h <;> simp [h]
  rw [bernProb_setOf_eq_sum, hset]
  simp only [bernWeight]
  rw [← Finset.prod_univ_sum t (fun i b => if b then p i else 1 - p i), ← Finset.univ_inter J,
    ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [t, h]

/-- All coordinates of `J` succeed with probability `∏ i ∈ J, p i`. -/
theorem bernProb_forall_mem (p : ι → ℝ) (J : Finset ι) :
    bernProb p {x | ∀ i ∈ J, x i = true} = ∏ i ∈ J, p i := by
  simpa using bernProb_forall_mem_eq p J fun _ => true

/-- All coordinates of `J` fail with probability `∏ i ∈ J, (1 - p i)`. -/
theorem bernProb_forall_mem_false (p : ι → ℝ) (J : Finset ι) :
    bernProb p {x | ∀ i ∈ J, x i = false} = ∏ i ∈ J, (1 - p i) := by
  simpa using bernProb_forall_mem_eq p J fun _ => false

/-- The coordinate `i` succeeds with probability `p i`. -/
theorem bernProb_eq_true (p : ι → ℝ) (i : ι) : bernProb p {x | x i = true} = p i := by
  simpa using bernProb_forall_mem p {i}

/-- The coordinate `i` fails with probability `1 - p i`. -/
theorem bernProb_eq_false (p : ι → ℝ) (i : ι) : bernProb p {x | x i = false} = 1 - p i := by
  simpa using bernProb_forall_mem_false p {i}

/-- The coordinates of `J` succeed and those of a disjoint set `K` fail with probability
`∏_J p ∏_K (1 - p)`. -/
theorem bernProb_forall_true_and_forall_false (p : ι → ℝ) {J K : Finset ι} (h : Disjoint J K) :
    bernProb p {x | (∀ i ∈ J, x i = true) ∧ ∀ i ∈ K, x i = false} =
      (∏ i ∈ J, p i) * ∏ i ∈ K, (1 - p i) := by
  have hK : ∀ i ∈ K, i ∉ J := fun i hi hJ => Finset.disjoint_left.1 h hJ hi
  have hset : {x : ι → Bool | (∀ i ∈ J, x i = true) ∧ ∀ i ∈ K, x i = false} =
      {x | ∀ i ∈ J ∪ K, x i = onesPoint J i} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.forall_mem_union, onesPoint_apply]
    exact and_congr (forall₂_congr fun i hi => by simp [hi])
      (forall₂_congr fun i hi => by simp [hK i hi])
  rw [hset, bernProb_forall_mem_eq, Finset.prod_union h]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => by simp [hi])
    (Finset.prod_congr rfl fun i hi => by simp [hK i hi])

/-- The probability that, among the coordinates of `J`, exactly the coordinate `j` succeeds. -/
theorem bernProb_eq_true_and_forall_ne (q : ι → ℝ) (J : Finset ι) (j : ι) :
    bernProb q {z | z j = true ∧ ∀ i ∈ J, i ≠ j → z i = false} =
      q j * ∏ i ∈ J.erase j, (1 - q i) := by
  have hset : {z : ι → Bool | z j = true ∧ ∀ i ∈ J, i ≠ j → z i = false} =
      {z | (∀ i ∈ ({j} : Finset ι), z i = true) ∧ ∀ i ∈ J.erase j, z i = false} := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, Finset.mem_erase]
    exact and_congr_right fun _ => ⟨fun h i hi => h i hi.2 hi.1, fun h i hi hne => h i ⟨hne, hi⟩⟩
  rw [hset, bernProb_forall_true_and_forall_false q
    (Finset.disjoint_singleton_left.2 (Finset.notMem_erase j J)), Finset.prod_singleton]

/-! ### Continuity in the biases -/

omit [Fintype ι] [DecidableEq ι] in
/-- The biases form the compact cube `[0, 1] ^ ι`. -/
theorem isCompact_setOf_isBias : IsCompact {q : ι → ℝ | IsBias q} := by
  have h : {q : ι → ℝ | IsBias q} = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, IsBias]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The expectation of a function is continuous in the biases. -/
theorem continuous_bernExp (f : (ι → Bool) → ℝ) : Continuous fun p : ι → ℝ => bernExp p f := by
  simp only [bernExp, bernWeight]
  refine continuous_finsetSum _ fun x _ => (continuous_finsetProd _ fun i _ => ?_).mul_const _
  split_ifs <;> fun_prop

/-- The probability of an event is continuous in the biases. -/
theorem continuous_bernProb (A : Set (ι → Bool)) : Continuous fun p : ι → ℝ => bernProb p A :=
  continuous_bernExp _

omit [Fintype ι] [DecidableEq ι] in
/-- A closed condition on the biases that holds for all biases in `(0, 1)` holds for all biases in
`[0, 1]`. -/
theorem IsBias.mem_of_isClosed {p : ι → ℝ} (hp : IsBias p) {S : Set (ι → ℝ)} (hS : IsClosed S)
    (h : ∀ q, FullSupport q → q ∈ S) : p ∈ S := by
  have hcl : closure (Set.univ.pi fun _ : ι => Set.Ioo (0 : ℝ) 1) ⊆ S :=
    closure_minimal (fun q hq => h q fun i => hq i (Set.mem_univ i)) hS
  refine hcl ?_
  rw [closure_pi_set, closure_Ioo zero_ne_one]
  exact fun i _ => hp i

/-! ### Marginals and sure coordinates -/

section Reindex

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Relabelling of the coordinates along an equivalence. -/
theorem bernProb_comp_equiv (e : κ ≃ ι) (p : ι → ℝ) (A : Set (κ → Bool)) :
    bernProb p {x | x ∘ e ∈ A} = bernProb (p ∘ e) A :=
  bernExp_comp_equiv e p (A.indicator 1)

/-- An event that reads only the coordinates in the range of an embedding has the probability given
by the restricted product. -/
theorem bernProb_comp_embedding (e : κ ↪ ι) (p : ι → ℝ) (A : Set (κ → Bool)) :
    bernProb p {x | x ∘ e ∈ A} = bernProb (p ∘ e) A :=
  bernExp_comp_embedding e p (A.indicator 1)

/-- Coordinates on the right that succeed with probability one may be fixed. -/
theorem bernProb_sumElim_one (p : ι → ℝ) (A : Set (ι ⊕ κ → Bool)) :
    bernProb (Sum.elim p fun _ => 1) A = bernProb p {x | Sum.elim x (fun _ => true) ∈ A} := by
  rw [bernProb, bernExp_sumElim]
  exact bernExp_congr p fun x => bernExp_one _

/-- Coordinates on the left that succeed with probability one may be fixed. -/
theorem bernProb_one_sumElim (p : ι → ℝ) (A : Set (κ ⊕ ι → Bool)) :
    bernProb (Sum.elim (fun _ => 1) p) A = bernProb p {x | Sum.elim (fun _ => true) x ∈ A} := by
  rw [bernProb, bernExp_sumElim]
  exact bernExp_one _

/-- **Coordinates of bias zero may be dropped.** Let `k` embed `κ` into `ι`, and let every
coordinate outside the range of `k` have the bias `0`. If `f x = g (x ∘ k)` for the words `x` that
vanish outside the range, then `f` and `g` have the same expectation. -/
theorem bernExp_of_forall_eq_zero (k : κ ↪ ι) {p : ι → ℝ}
    (hp : ∀ i, i ∉ Set.range k → p i = 0) {f : (ι → Bool) → ℝ} {g : (κ → Bool) → ℝ}
    (h : ∀ x, (∀ i, i ∉ Set.range k → x i = false) → f x = g (x ∘ k)) :
    bernExp p f = bernExp (p ∘ k) g := by
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (bernExp_comp_embedding k p g)
  by_cases hx : ∀ i, i ∉ Set.range k → x i = false
  · rw [h x hx]
    rfl
  · push Not at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have h0 : bernWeight p x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_left (by simpa using hxi), hp i hi])
    rw [h0, zero_mul, zero_mul]

/-- The probability of an event of `ι ⊕ κ` is the mean of the conditional probabilities given the
coordinates in `ι`. -/
theorem bernProb_sumElim (p : ι → ℝ) (q : κ → ℝ) (S : Set (ι ⊕ κ → Bool)) :
    bernProb (Sum.elim p q) S = bernExp p fun x => bernProb q {z | Sum.elim x z ∈ S} := by
  rw [bernProb, bernExp_sumElim]
  rfl

end Reindex

/-! ### Bias vectors -/

variable {p : ι → ℝ}

/-- Probabilities are nonnegative. -/
theorem bernProb_nonneg (hp : IsBias p) (A : Set (ι → Bool)) : 0 ≤ bernProb p A :=
  bernExp_nonneg hp fun x => Set.indicator_one_nonneg A x

/-- Probability is monotone in the event. -/
theorem bernProb_mono (hp : IsBias p) {A B : Set (ι → Bool)} (h : A ⊆ B) :
    bernProb p A ≤ bernProb p B :=
  bernExp_mono hp fun x => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) x

/-- An event that contains a word of positive weight has positive probability. -/
theorem bernProb_pos_of_mem (hp : IsBias p) {A : Set (ι → Bool)} {x : ι → Bool}
    (hx : x ∈ A) (h : 0 < bernWeight p x) : 0 < bernProb p A :=
  h.trans_le ((bernProb_singleton p x).symm.trans_le
    (bernProb_mono hp (Set.singleton_subset_iff.2 hx)))

/-- If no coordinate is surely open, every event that contains the word with all coordinates closed
has positive probability. -/
theorem bernProb_pos_of_closed_mem (hp : IsBias p) (hp₁ : ∀ i, p i < 1)
    {A : Set (ι → Bool)} (h : (fun _ => false) ∈ A) : 0 < bernProb p A :=
  bernProb_pos_of_mem hp h (Finset.prod_pos fun i _ => by simpa using hp₁ i)

/-- Probabilities are at most one. -/
theorem bernProb_le_one (hp : IsBias p) (A : Set (ι → Bool)) : bernProb p A ≤ 1 := by
  rw [← bernProb_univ p]
  exact bernProb_mono hp (Set.subset_univ A)

/-- The weights of finitely many words of an event add up to at most its probability. -/
theorem sum_bernWeight_le_bernProb (hp : IsBias p) {s : Finset (ι → Bool)} {A : Set (ι → Bool)}
    (h : ∀ x ∈ s, x ∈ A) : ∑ x ∈ s, bernWeight p x ≤ bernProb p A := by
  classical
  rw [← Set.ofPred_mem_eq (s := A), ← bernExp_ite_one, bernExp_ite]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, h x hx⟩)
    fun x _ _ => bernWeight_nonneg hp x

/-- **Union bound** for two events. -/
theorem bernProb_union_le (hp : IsBias p) (A B : Set (ι → Bool)) :
    bernProb p (A ∪ B) ≤ bernProb p A + bernProb p B := by
  rw [← Set.union_sdiff_self, bernProb_union_disjoint p Set.disjoint_sdiff_right]
  grw [bernProb_mono hp Set.sdiff_subset]

/-- If each of `n` steps of a chain of events fails with probability at most `c`, then the first
event holds without the last one with probability at most `n c`. -/
theorem bernProb_sdiff_le_of_forall_lt (hp : IsBias p) {K : ℕ → Set (ι → Bool)} {c : ℝ} (a n : ℕ)
    (hK : ∀ k, a ≤ k → k < a + n → bernProb p (K k \ K (k + 1)) ≤ c) :
    bernProb p (K a \ K (a + n)) ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : K a \ K (a + (n + 1)) ⊆ K a \ K (a + n) ∪ K (a + n) \ K (a + n + 1) := by
      rintro ω ⟨h, h'⟩
      by_cases hω : ω ∈ K (a + n)
      exacts [.inr ⟨hω, h'⟩, .inl ⟨h, hω⟩]
    calc bernProb p (K a \ K (a + (n + 1)))
        ≤ bernProb p (K a \ K (a + n)) + bernProb p (K (a + n) \ K (a + n + 1)) :=
          (bernProb_mono hp hsub).trans (bernProb_union_le hp _ _)
      _ ≤ n * c + c :=
          add_le_add (ih fun k hk hk' => hK k hk (by omega)) (hK _ (by omega) (by omega))
      _ = (n + 1 : ℕ) * c := by push_cast; ring

/-- **Bonferroni's inequality** for two events: `P(Y) - P(Xᶜ) ≤ P(X ∩ Y)`. -/
theorem sub_le_bernProb_inter (hp : IsBias p) (X Y : Set (ι → Bool)) :
    bernProb p Y - bernProb p Xᶜ ≤ bernProb p (X ∩ Y) := by
  have h₁ := bernProb_inter_add_bernProb_diff p Y X
  have h₂ := bernProb_mono hp (show Y \ X ⊆ Xᶜ from fun _ h => h.2)
  rw [Set.inter_comm]
  linarith

/-- **Union bound** for the events with indices in a finite set. -/
theorem bernProb_biUnion_le (hp : IsBias p) {κ : Type*} (s : Finset κ) (A : κ → Set (ι → Bool)) :
    bernProb p (⋃ a ∈ s, A a) ≤ ∑ a ∈ s, bernProb p (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    grw [bernProb_union_le hp, ih]

/-- **Union bound** for a finite family of events. -/
theorem bernProb_iUnion_le (hp : IsBias p) {κ : Type*} [Fintype κ] (A : κ → Set (ι → Bool)) :
    bernProb p (⋃ a, A a) ≤ ∑ a, bernProb p (A a) := by
  simpa using bernProb_biUnion_le hp Finset.univ A

/-- The probabilities of finitely many disjoint events in `E` add up to at most the probability of
`E`. -/
theorem sum_bernProb_le_of_pairwiseDisjoint {κ : Type*} {p : ι → ℝ} (hp : IsBias p) {s : Finset κ}
    {F : κ → Set (ι → Bool)} {E : Set (ι → Bool)} (hd : (s : Set κ).PairwiseDisjoint F)
    (hF : ∀ k ∈ s, F k ⊆ E) : ∑ k ∈ s, bernProb p (F k) ≤ bernProb p E := by
  refine le_trans (le_of_eq ?_) (bernProb_mono hp (Set.iUnion₂_subset hF))
  simp only [bernProb_def, ← bernExp_finset_sum]
  exact bernExp_congr p fun x => (Finset.indicator_biUnion_apply s F hd x).symm

/-- **Markov's inequality**: a nonnegative function `f` is at least `a > 0` with probability at most
its expectation divided by `a`. -/
theorem bernProb_le_bernExp_div (hp : IsBias p) {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x) {a : ℝ}
    (ha : 0 < a) : bernProb p {x | a ≤ f x} ≤ bernExp p f / a := by
  classical
  rw [le_div_iff₀' ha, ← bernExp_ite_one, ← bernExp_const_mul]
  refine bernExp_mono hp fun x => ?_
  split_ifs with h
  · rwa [mul_one]
  · rw [mul_zero]
    exact hf x

/-- **The coupling inequality**: the laws of two functions `X`, `Y` of the cube are within
`2 P(X ≠ Y)` in `ℓ¹`. -/
theorem sum_abs_bernProb_sub_le {P : Type*} [Fintype P] (hp : IsBias p) (X Y : (ι → Bool) → P) :
    ∑ a, |bernProb p {x | X x = a} - bernProb p {x | Y x = a}| ≤
      2 * bernProb p {x | X x ≠ Y x} := by
  classical
  have hpt (x : ι → Bool) : ∑ a, |(if X x = a then (1 : ℝ) else 0) - if Y x = a then 1 else 0| =
      2 * if X x ≠ Y x then 1 else 0 := by
    by_cases h : X x = Y x
    · simp [h]
    · rw [Finset.sum_eq_add_of_mem (X x) (Y x) (Finset.mem_univ _) (Finset.mem_univ _) h
        fun c _ hc => by simp [Ne.symm hc.1, Ne.symm hc.2]]
      simp [h, Ne.symm h, one_add_one_eq_two]
  calc ∑ a, |bernProb p {x | X x = a} - bernProb p {x | Y x = a}|
      ≤ ∑ a, bernExp p fun x => |(if X x = a then (1 : ℝ) else 0) - if Y x = a then 1 else 0| :=
        Finset.sum_le_sum fun a _ => by
          rw [← bernExp_ite_one, ← bernExp_ite_one, ← bernExp_sub]
          exact abs_bernExp_le hp fun x => le_rfl
    _ = 2 * bernProb p {x | X x ≠ Y x} := by
        rw [← bernExp_finset_sum, bernExp_congr p hpt, bernExp_const_mul, bernExp_ite_one]

/-- The laws of two functions `X`, `Y` of the cube differ at every value by at most `P(X ≠ Y)`. -/
theorem abs_bernProb_sub_le {P : Type*} (hp : IsBias p) (X Y : (ι → Bool) → P) (a : P) :
    |bernProb p {x | X x = a} - bernProb p {x | Y x = a}| ≤ bernProb p {x | X x ≠ Y x} := by
  have key (X Y : (ι → Bool) → P) :
      bernProb p {x | X x = a} - bernProb p {x | Y x = a} ≤ bernProb p {x | X x ≠ Y x} := by
    rw [sub_le_iff_le_add]
    have h : {x | X x = a} ⊆ {x | X x ≠ Y x} ∪ {x | Y x = a} := fun x hx =>
      (em (X x = Y x)).symm.imp_right fun h => h.symm.trans hx
    exact (bernProb_mono hp h).trans (bernProb_union_le hp _ _)
  exact abs_sub_le_iff.2 ⟨key X Y, (key Y X).trans_eq (by simp only [ne_comm])⟩

/-- The laws of two functions `X`, `Y` of the cube are within `√2 P(X ≠ Y)` in `ℓ²`. -/
theorem sum_sq_bernProb_sub_le {P : Type*} [Fintype P] (hp : IsBias p) (X Y : (ι → Bool) → P) :
    ∑ a, (bernProb p {x | X x = a} - bernProb p {x | Y x = a}) ^ 2 ≤
      2 * bernProb p {x | X x ≠ Y x} ^ 2 :=
  calc ∑ a, (bernProb p {x | X x = a} - bernProb p {x | Y x = a}) ^ 2
      ≤ ∑ a, bernProb p {x | X x ≠ Y x} * |bernProb p {x | X x = a} - bernProb p {x | Y x = a}| :=
        Finset.sum_le_sum fun a _ => by
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right (abs_bernProb_sub_le hp X Y a) (abs_nonneg _)
    _ ≤ bernProb p {x | X x ≠ Y x} * (2 * bernProb p {x | X x ≠ Y x}) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_abs_bernProb_sub_le hp X Y) (bernProb_nonneg hp _)
    _ = _ := by ring

/-- The expectation of a product of two indicators is the probability of the intersection. -/
theorem bernExp_indicator_mul_indicator (p : ι → ℝ) (A B : Set (ι → Bool)) :
    bernExp p (A.indicator 1 * B.indicator 1) = bernProb p (A ∩ B) := by
  rw [bernProb, Set.inter_indicator_one]

/-- If a multiple `r` of the indicator of an event has positive mean, then `r` is positive. -/
theorem pos_of_bernExp_indicator_const_pos (hp : IsBias p) {A : Set (ι → Bool)} {r : ℝ}
    (h : 0 < bernExp p (A.indicator fun _ => r)) : 0 < r := by
  rw [bernExp_indicator_const] at h
  exact pos_of_mul_pos_left h (bernProb_nonneg hp A)

/-- A multiple of the indicator of an upper set with positive mean is increasing and
nonnegative. -/
theorem monotone_and_nonneg_of_isUpperSet_indicator (hp : IsBias p) {X : (ι → Bool) → ℝ}
    (hX : ∃ (S : Set (ι → Bool)) (r : ℝ), IsUpperSet S ∧ X = S.indicator fun _ => r)
    (h : 0 < bernExp p X) : Monotone X ∧ ∀ x, 0 ≤ X x := by
  obtain ⟨S, r, hS, rfl⟩ := hX
  have hr := (pos_of_bernExp_indicator_const_pos hp h).le
  exact ⟨hS.monotone_indicator monotone_const fun _ _ => hr,
    Set.indicator_nonneg fun _ _ => hr⟩

end BernoulliCube
