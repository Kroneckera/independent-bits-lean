/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Statements of the image-law classification for the star posets Mₖ

Outline: GUIDE.md §2.

Question: which probability vectors ν on a finite poset P are laws of f(X₁, …, X_m), where
X₁, …, X_m are independent Bernoulli random variables (any finite m, any parameters in [0,1])
and f : {0,1}^m → P is monotone?

The posets here: Mₖ = {⊥ < atom 0, …, atom (k-1) < ⊤} with k ≥ 2 pairwise incomparable
middle elements. Write s = ν ⊥, w = ν ⊤, aᵢ = ν (atom i) and M = max(s, w).
The conjectured answer (proved here for k = 3, open for k ≥ 4; GUIDE.md §2.3 on k = 2): the
set of such laws is exactly
  I_k = {ν ∈ simplex : H ν ≥ 0, ∏ᵢ (M + aᵢ) ≤ M^(k-1)},
where H ν = s w − e₂(a₀, …, a_{k-1}).
Equivalently: every coefficient of (H t² − ∑_{j≥3} e_j t^j)/((1 − s t)(1 − w t)) is ≥ 0.

This file imports only Mathlib, and its statements are fixed: the main theorems of
`PosetLaws/M3/Main.lean` are stated in its terms. The statements for general k are open and
are stated as propositions (`FiniteImageLawsConjecture`,
`ClosureFiniteImageLawsConjecture`, `LadderConjecture`), not as theorems, so that the library
contains no `sorry`. Proved in Lean: every theorem of this file, and the k = 3 case,
`PosetLaws.M3.finiteImageLaws_three` and `closure_finiteImageLaws_three` (PosetLaws/M3/Main.lean).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace PosetLaws

/-! ### The posets Mₖ -/

/-- `Mₖ`: a bottom, `k` pairwise incomparable middle elements `atom i`, a top. -/
inductive Mk (k : ℕ) | bot | atom (i : Fin k) | top
  deriving DecidableEq, Repr

namespace Mk

variable {k : ℕ}

/-- `Mₖ ≃ Option (Option (Fin k))`, used for the `Fintype` instance. -/
def equivOption : Mk k ≃ Option (Option (Fin k)) where
  toFun
    | bot => none
    | top => some none
    | atom i => some (some i)
  invFun
    | none => bot
    | some none => top
    | some (some i) => atom i
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | _ | i <;> rfl

instance : Fintype (Mk k) := Fintype.ofEquiv _ equivOption.symm

/-- `x ≤ y` iff `x = ⊥`, or `y = ⊤`, or `x = y`. -/
instance : LE (Mk k) := ⟨fun x y => x = bot ∨ y = top ∨ x = y⟩

instance : DecidableRel (α := Mk k) (· ≤ ·) := fun x y =>
  inferInstanceAs (Decidable (x = bot ∨ y = top ∨ x = y))

theorem le_def (x y : Mk k) : x ≤ y ↔ x = bot ∨ y = top ∨ x = y := Iff.rfl

instance : PartialOrder (Mk k) where
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z hxy hyz := by
    simp only [le_def] at *
    cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by
    simp only [le_def] at *
    cases x <;> cases y <;> simp_all

/-- Sanity: distinct middle elements are incomparable; `⊥ < atom i < ⊤`. -/
theorem atom_le_atom_iff (i j : Fin k) : atom i ≤ atom j ↔ i = j := by
  simp [le_def]

example : (bot : Mk 3) ≤ atom 0 ∧ ¬ (atom (0 : Fin 3) ≤ bot) ∧ atom (0 : Fin 3) ≤ top ∧
    ¬ ((top : Mk 3) ≤ atom 0) ∧ ¬ (atom (0 : Fin 3) ≤ atom 1) := by
  decide

instance : MeasurableSpace (Mk k) := ⊤
instance : MeasurableSingletonClass (Mk k) := ⟨fun _ => trivial⟩

end Mk

/-! ### Laws of monotone images of independent Bernoulli random variables -/

/-- 𝓕(P): the laws `ν : P → ℝ` of `f(X₁, …, X_m)`, where `X₁, …, X_m` are independent
random variables with `Xᵢ ~ Bernoulli(pᵢ)` on some probability space, `pᵢ ∈ [0,1]`
(the type `unitInterval`), and `f : {0,1}^m → P` is monotone for the coordinatewise
order (`false < true`). `Ber(true, false, p)` puts mass `p` on `true`. -/
@[nolint unusedArguments]
def finiteImageLaws (P : Type*) [PartialOrder P] [MeasurableSpace P] : Set (P → ℝ) :=
  { ν | ∃ (m : ℕ) (p : Fin m → unitInterval) (f : (Fin m → Bool) → P),
        Monotone f ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X : Fin m → Ω → Bool),
          iIndepFun X μ ∧ (∀ i, HasLaw (X i) Ber(true, false, p i) μ) ∧
          ∀ v, ν v = μ.real {ω | f (fun i => X i ω) = v} }

/-- `F_m(P)`: the laws `ν : P → ℝ` of `f(X₁, …, X_m)`, where `X₁, …, X_m` are independent
random variables with `Xᵢ ~ Bernoulli(pᵢ)`, `pᵢ ∈ [0,1]`, and `f : {0,1}^m → P` is monotone.
This is `finiteImageLaws P` with the number of inputs fixed to `m`. -/
@[nolint unusedArguments]
def finiteImageLawsDim (P : Type*) [PartialOrder P] [MeasurableSpace P] (m : ℕ) :
    Set (P → ℝ) :=
  { ν | ∃ (p : Fin m → unitInterval) (f : (Fin m → Bool) → P),
        Monotone f ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
          (X : Fin m → Ω → Bool),
          iIndepFun X μ ∧ (∀ i, HasLaw (X i) Ber(true, false, p i) μ) ∧
          ∀ v, ν v = μ.real {ω | f (fun i => X i ω) = v} }

/-- `F(P)` is the union of the `F_m(P)`. -/
theorem finiteImageLaws_eq_iUnion (P : Type*) [PartialOrder P] [MeasurableSpace P] :
    finiteImageLaws P = ⋃ m, finiteImageLawsDim P m := by
  ext ν
  simp only [finiteImageLaws, finiteImageLawsDim, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- Probability vectors on a finite type. -/
def simplex (P : Type*) [Fintype P] : Set (P → ℝ) :=
  { ν | (∀ v, 0 ≤ ν v) ∧ ∑ v, ν v = 1 }

/-- The real mass of a singleton `{b}` under `Ber(true, false, p)`. -/
theorem ber_real_singleton_bool (p : unitInterval) (b : Bool) :
    (Ber(true, false, p)).real {b} = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b <;> simp

/-- The mass of a point is the explicit sum over the fibre of products of biases. -/
theorem prob_eq_sum {P : Type*} [DecidableEq P] {m : ℕ} (p : Fin m → unitInterval)
    (f : (Fin m → Bool) → P) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Fin m → Ω → Bool) (hind : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) Ber(true, false, p i) μ) (v : P) :
    μ.real {ω | f (fun i => X i ω) = v} =
      ∑ x ∈ Finset.univ.filter (fun x => f x = v),
        ∏ i, (if x i then (p i : ℝ) else 1 - (p i : ℝ)) := by
  have hmap := (ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi hlaw).1 hind
  have hS : MeasurableSet (f ⁻¹' {v}) := (Set.toFinite _).measurableSet
  have hT : f ⁻¹' {v} = ↑(Finset.univ.filter (fun x => f x = v)) := by
    ext x; simp
  have key : μ.real {ω | f (fun i => X i ω) = v} =
      (Measure.pi fun i => Ber(true, false, p i)).real (f ⁻¹' {v}) := by
    rw [← hmap.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hmap.aemeasurable hS]
    rfl
  rw [key, hT, measureReal_def, ← sum_measure_singleton,
    ENNReal.toReal_sum (fun x _ => measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ber_real_singleton_bool (p i) (x i)

/-- Image laws are probability vectors. -/
theorem finiteImageLaws_subset_simplex (P : Type*) [PartialOrder P] [Fintype P]
    [MeasurableSpace P] : finiteImageLaws P ⊆ simplex P := by
  classical
  rintro ν ⟨m, p, f, -, Ω, _, μ, _, X, hind, hlaw, hν⟩
  refine ⟨fun v => ?_, ?_⟩
  · rw [hν v]
    exact measureReal_nonneg
  · simp only [hν, prob_eq_sum p f μ X hind hlaw]
    rw [Finset.sum_fiberwise Finset.univ f
      (fun x => ∏ i, (if x i then (p i : ℝ) else 1 - (p i : ℝ)))]
    have h1 : ∑ x : Fin m → Bool, ∏ i, (if x i then (p i : ℝ) else 1 - (p i : ℝ)) =
        ∏ i, ∑ b : Bool, (if b then (p i : ℝ) else 1 - (p i : ℝ)) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rw [h1]
    simp

/-! ### Symmetric functions of the middle masses of Mₖ -/

namespace Mk

variable {k : ℕ}

/-- `e j ν`: the `j`-th elementary symmetric polynomial of the middle masses
`ν(atom 0), …, ν(atom (k-1))`. -/
noncomputable def e (j : ℕ) (ν : Mk k → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ S, ν (atom i)

/-- `H ν = ν(⊥)ν(⊤) − e₂ ν` (Gladkov's quantity). -/
noncomputable def H (ν : Mk k → ℝ) : ℝ := ν bot * ν top - e 2 ν

/-- `u j s w = ∑_{i=0}^{j} sⁱ w^{j-i}` (complete homogeneous polynomial in two variables). -/
def u (j : ℕ) (s w : ℝ) : ℝ := ∑ i ∈ Finset.range (j + 1), s ^ i * w ^ (j - i)

/-- The rung `Q n` (`n ≥ 2`): the coefficient of `tⁿ` in
`(H t² − ∑_{j=3}^{k} e_j t^j) / ((1 − s t)(1 − w t))`, `s = ν ⊥`, `w = ν ⊤`, i.e.
`Q n = u_{n-2} H − ∑_{j=3}^{min(k,n)} u_{n-j} e_j`. For `k = 3`, `Q 4` is the quartic rung. -/
noncomputable def Q (n : ℕ) (ν : Mk k → ℝ) : ℝ :=
  u (n - 2) (ν bot) (ν top) * H ν -
    ∑ j ∈ Finset.Icc 3 (min k n), u (n - j) (ν bot) (ν top) * e j ν

/-- The conjectured region `I_k`. -/
noncomputable def regionI (k : ℕ) : Set (Mk k → ℝ) :=
  { ν | ν ∈ simplex (Mk k) ∧ 0 ≤ H ν ∧
        ∏ i, (max (ν bot) (ν top) + ν (atom i)) ≤ max (ν bot) (ν top) ^ (k - 1) }

/-! ### The conjecture and its corollaries (all k ≥ 2) -/

/-- **Main conjecture.** For every `k ≥ 2`, the laws of monotone images of finitely many
independent Bernoulli random variables in `Mₖ` are exactly `I_k`. -/
def FiniteImageLawsConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → finiteImageLaws (Mk k) = regionI k

/-- `I_k` is closed. -/
theorem isClosed_regionI (k : ℕ) : IsClosed (regionI k) := by
  have hset : regionI k = {ν : Mk k → ℝ | ∀ v, 0 ≤ ν v} ∩ {ν | ∑ v, ν v = 1} ∩
      {ν | 0 ≤ H ν} ∩
      {ν | ∏ i, (max (ν bot) (ν top) + ν (atom i)) ≤ max (ν bot) (ν top) ^ (k - 1)} := by
    ext ν
    simp [regionI, simplex, and_assoc]
  rw [hset]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (by unfold H e; fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

/-- The closure of the finite image laws is also `I_k`. -/
def ClosureFiniteImageLawsConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → closure (finiteImageLaws (Mk k)) = regionI k

/-- Every rung of the ladder holds on every finite image law. -/
def LadderConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, 2 ≤ n → ∀ ν : Mk k → ℝ, ν ∈ finiteImageLaws (Mk k) → 0 ≤ Q n ν

/-- The main conjecture implies its closure form, since `I_k` is closed. -/
theorem closureFiniteImageLawsConjecture_of_finiteImageLawsConjecture
    (h : FiniteImageLawsConjecture) : ClosureFiniteImageLawsConjecture := fun k hk => by
  rw [h k hk]
  exact (isClosed_regionI k).closure_eq

/-! ### Examples -/

/-- `e 3` on `M₃` is the product of the three middle masses. -/
theorem e_three_three (ν : Mk 3 → ℝ) :
    e 3 ν = ν (atom 0) * ν (atom 1) * ν (atom 2) := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
  unfold e
  rw [h, Finset.sum_singleton, Fin.prod_univ_three]

theorem e_two_two (ν : Mk 2 → ℝ) : e 2 ν = ν (atom 0) * ν (atom 1) := by
  have h : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
  unfold e
  rw [h, Finset.sum_singleton, Fin.prod_univ_two]

theorem sum_Mk2 (f : Mk 2 → ℝ) : ∑ v, f v = f bot + f (atom 0) + f (atom 1) + f top := by
  have h : (Finset.univ : Finset (Mk 2)) = {bot, atom 0, atom 1, top} := by decide
  rw [h]
  simp [Finset.sum_insert]
  ring

/-- `k = 2`: `I₂ = {s w ≥ a₁ a₂}` on the simplex. -/
theorem regionI_two :
    regionI 2 = { ν | ν ∈ simplex (Mk 2) ∧ ν (atom 0) * ν (atom 1) ≤ ν bot * ν top } := by
  ext ν
  have hs : ∑ v, ν v = ν bot + ν (atom 0) + ν (atom 1) + ν top := sum_Mk2 ν
  have hH : H ν = ν bot * ν top - ν (atom 0) * ν (atom 1) := by
    unfold H
    rw [e_two_two]
  have hMm : max (ν bot) (ν top) + min (ν bot) (ν top) = ν bot + ν top := by
    rcases le_total (ν bot) (ν top) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hprod : max (ν bot) (ν top) * min (ν bot) (ν top) = ν bot * ν top := by
    rcases le_total (ν bot) (ν top) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have key : ν bot + ν (atom 0) + ν (atom 1) + ν top = 1 →
      max (ν bot) (ν top) -
        (max (ν bot) (ν top) + ν (atom 0)) * (max (ν bot) (ν top) + ν (atom 1))
        = ν bot * ν top - ν (atom 0) * ν (atom 1) := fun hsum => by
    linear_combination hprod - max (ν bot) (ν top) * hMm - max (ν bot) (ν top) * hsum
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  simp only [regionI, Set.mem_ofPred_eq, simplex, Fin.prod_univ_two, hs, hH, h21, pow_one]
  constructor
  · rintro ⟨⟨h0, hsum⟩, h2, -⟩
    exact ⟨⟨h0, hsum⟩, by linarith⟩
  · rintro ⟨⟨h0, hsum⟩, h2⟩
    exact ⟨⟨h0, hsum⟩, by linarith, by linarith [key hsum]⟩

theorem e_two_three (ν : Mk 3 → ℝ) :
    e 2 ν = ν (atom 0) * ν (atom 1) + ν (atom 0) * ν (atom 2) + ν (atom 1) * ν (atom 2) := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  unfold e
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · rw [Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide),
      Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
      Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide)]
    ring
  all_goals decide

theorem sum_Mk3 (f : Mk 3 → ℝ) :
    ∑ v, f v = f bot + f (atom 0) + f (atom 1) + f (atom 2) + f top := by
  have h : (Finset.univ : Finset (Mk 3)) = {bot, atom 0, atom 1, atom 2, top} := by decide
  rw [h]
  simp [Finset.sum_insert]
  ring

/-- `k = 3`: `I₃ = {H ≥ 0, a₁a₂a₃ ≤ max(s, w) H}` on the simplex. -/
theorem regionI_three :
    regionI 3 = { ν | ν ∈ simplex (Mk 3) ∧ 0 ≤ H ν ∧
      ν (atom 0) * ν (atom 1) * ν (atom 2) ≤ max (ν bot) (ν top) * H ν } := by
  ext ν
  have hs : ∑ v, ν v = ν bot + ν (atom 0) + ν (atom 1) + ν (atom 2) + ν top := sum_Mk3 ν
  have hH : H ν = ν bot * ν top - (ν (atom 0) * ν (atom 1) + ν (atom 0) * ν (atom 2)
      + ν (atom 1) * ν (atom 2)) := by
    unfold H
    rw [e_two_three]
  have hMm : max (ν bot) (ν top) + min (ν bot) (ν top) = ν bot + ν top := by
    rcases le_total (ν bot) (ν top) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  have hprod : max (ν bot) (ν top) * min (ν bot) (ν top) = ν bot * ν top := by
    rcases le_total (ν bot) (ν top) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have key : ν bot + ν (atom 0) + ν (atom 1) + ν (atom 2) + ν top = 1 →
      max (ν bot) (ν top) ^ 2 -
        (max (ν bot) (ν top) + ν (atom 0)) * (max (ν bot) (ν top) + ν (atom 1)) *
          (max (ν bot) (ν top) + ν (atom 2))
        = max (ν bot) (ν top) * (ν bot * ν top - (ν (atom 0) * ν (atom 1) + ν (atom 0) * ν (atom 2)
          + ν (atom 1) * ν (atom 2))) - ν (atom 0) * ν (atom 1) * ν (atom 2) := fun hsum => by
    linear_combination max (ν bot) (ν top) * hprod - max (ν bot) (ν top) ^ 2 * hMm
      - max (ν bot) (ν top) ^ 2 * hsum
  have h31 : (3 : ℕ) - 1 = 2 := rfl
  simp only [regionI, Set.mem_ofPred_eq, simplex, Fin.prod_univ_three, hs, hH, h31]
  constructor
  · rintro ⟨⟨h0, hsum⟩, h2, h3⟩
    exact ⟨⟨h0, hsum⟩, h2, by linarith [key hsum]⟩
  · rintro ⟨⟨h0, hsum⟩, h2, h3⟩
    exact ⟨⟨h0, hsum⟩, h2, by linarith [key hsum]⟩

/-- `k = 3`, the quartic rung: `Q₄ = (s² + sw + w²) H − (s + w) e₃`. -/
theorem Q_four_three (ν : Mk 3 → ℝ) :
    Q 4 ν = (ν bot ^ 2 + ν bot * ν top + ν top ^ 2) * H ν - (ν bot + ν top) * e 3 ν := by
  unfold Q u
  norm_num [Finset.sum_range_succ, Finset.Icc_self]
  ring

end Mk

end PosetLaws
