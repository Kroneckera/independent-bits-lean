/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Percolation.Tools.LinearAlgebra.LorentzianFunction
public import Percolation.Tools.Matroid.RankFunction

/-!
# The rank of independent random elements has a log-concave tail

Mathlib-only tool. Outline: `GUIDE.md` §1.6.

* `RankFunction.isLorentzian_pow_corank`: `q` to the power of the corank with respect to a fixed
  rank is a Lorentzian function for `0 < q ≤ 1`.
* `RankFunction.tail_mul_tail_le_sq`: for independent random elements `X i` with finitely many
  values, the numbers `a k = P(k ≤ rk {X i | i})` satisfy `a k * a (k + 2) ≤ a (k + 1) ^ 2`.

For the second statement let `D A = (k + 2) - (rk A + g A)`, where `g A` counts the occurrences of
an additional element that is generic: every occurrence raises the rank by one. For the average of
`q ^ D` over the `X i`, the reverse Cauchy–Schwarz inequality for the generic element and a loop
compares the ranks shifted by two, by one and by zero. As `q → 0`, the power `q ^ D` tends to the
indicator of `D = 0`.
-/

@[expose] public section

open Finset Matrix MeasureTheory Topology

namespace Percolation

namespace RankFunction

variable {E : Type*} [DecidableEq E] (r : RankFunction E)

/-- Two sets together raise the rank by at most the sum of the two single increments. -/
theorem rk_union_union_add_le (A B C : Finset E) :
    r.rk (A ∪ (B ∪ C)) + r.rk C ≤ r.rk (A ∪ C) + r.rk (B ∪ C) := by
  have h1 := r.submodular (A ∪ C) (B ∪ C)
  have h2 : r.rk C ≤ r.rk ((A ∪ C) ∩ (B ∪ C)) :=
    r.mono (subset_inter subset_union_right subset_union_right)
  rw [← union_union_distrib_right, union_assoc] at h1
  omega

/-- Let every element `x` of a finite type stand for a set `s x` together with `g x` generic
elements, which raise every rank by at most one in total. Then `q` to the power of the corank with
respect to `t` is a Lorentzian function for `0 < q ≤ 1`. -/
theorem isLorentzian_pow_corank {F : Type*} [Fintype F] {s : F → Finset E} {g : F → ℕ}
    (hsg : ∀ x A, r.rk (s x ∪ A) + g x ≤ r.rk A + 1) (t : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    IsLorentzian fun A : Multiset F => q ^ (t - (r.rk (A.map s).sup + (A.map g).sum)) := by
  have hmono : ∀ A B, r.rk B ≤ r.rk (A ∪ B) := fun A B => r.mono subset_union_right
  refine Percolation.isLorentzian_pow_corank (fun x A => ?_) (fun x A => ?_) (fun x y A => ?_) hq
    hq1 <;> simp only [Multiset.map_cons, Multiset.sup_cons, Multiset.sum_cons]
  · have := hmono (s x) (A.map s).sup
    omega
  · have := hsg x (A.map s).sup
    omega
  · have := r.rk_union_union_add_le (s x) (s y) (A.map s).sup
    have := hmono (s x) (A.map s).sup
    have := hmono (s y) (A.map s).sup
    have := hmono (s x) (s y ∪ (A.map s).sup)
    omega

/-- **Log-concavity of the rank of independent random elements**: for independent random elements
`X i` of `E` with finitely many values, `k ↦ P(k ≤ rk {X i | i})` is log-concave. -/
theorem tail_mul_tail_le_sq {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)]
    [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (X : ∀ i, Ω i → E) (k : ℕ) :
    (Measure.pi μ).real {ω | k ≤ r.rk (univ.image fun i => X i (ω i))} *
        (Measure.pi μ).real {ω | k + 2 ≤ r.rk (univ.image fun i => X i (ω i))} ≤
      (Measure.pi μ).real {ω | k + 1 ≤ r.rk (univ.image fun i => X i (ω i))} ^ 2 := by
  classical
  have := fun i => Fintype.ofFinite (Ω i)
  let T : (∀ i, Ω i) → Finset E := fun ω => univ.image fun i => X i (ω i)
  -- the elements: a loop `inl false`, a generic element `inl true`, and the values of the `X i`
  let s : Bool ⊕ (Σ i, Ω i) → Finset E := Sum.elim (fun _ => ∅) fun p => {X p.1 p.2}
  let g : Bool ⊕ (Σ i, Ω i) → ℕ := Sum.elim Bool.toNat fun _ => 0
  have hsg : ∀ x A, r.rk (s x ∪ A) + g x ≤ r.rk A + 1 := by
    rintro (b | p) A
    · simpa [s, g] using b.toNat_le
    · simpa [s, g] using r.rk_insert_le _ A
  let G : ℕ → ℝ → ℝ := fun j q => ∑ ω, (∏ i, (μ i).real {ω i}) * q ^ (j - r.rk (T ω))
  have hG0 : ∀ j, (Measure.pi μ).real {ω | j ≤ r.rk (univ.image fun i => X i (ω i))} =
      G j 0 := fun j => by
    rw [← coe_filter_univ, ← sum_measureReal_singleton, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    rw [zero_pow_eq, mul_ite, mul_one, mul_zero]
    simp only [T, Nat.sub_eq_zero_iff_le, measureReal_def, Measure.pi_singleton,
      ENNReal.toReal_prod]
  have hG : ∀ q : ℝ, 0 < q → q ≤ 1 → G k q * G (k + 2) q ≤ G (k + 1) q ^ 2 := fun q hq hq1 => by
    have hpos : ∀ i, ∃ ω, 0 < (μ i).real {ω} := fun i => by
      by_contra! h
      have h1 : ∑ ω, (μ i).real {ω} = 1 := by simp
      linarith [sum_nonpos fun ω (_ : ω ∈ univ) => h ω]
    have hT : ∀ ω : ∀ i, Ω i, (univ.val.map fun i => ({X i (ω i)} : Finset E)).sup = T ω :=
      fun ω => (sup_eq_biUnion _ _).trans biUnion_singleton
    have h := ((r.isLorentzian_pow_corank hsg (k + 2) hq hq1).sum_pi (fun i ω => .inr ⟨i, ω⟩)
      (w := fun i ω => (μ i).real {ω}) (fun _ _ => measureReal_nonneg) hpos).mul_le_sq
        (.inl true) (.inl false) 0
    simpa [s, g, G, Function.comp_def, hT] using h
  simp only [hG0]
  have hcont : ∀ j, Filter.Tendsto (G j) (𝓝[>] 0) (𝓝 (G j 0)) := fun j =>
    ((by fun_prop : Continuous (G j)).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((hcont k).mul (hcont (k + 2))) ((hcont (k + 1)).pow 2) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with q hq using hG q hq.1 hq.2

end RankFunction

end Percolation
