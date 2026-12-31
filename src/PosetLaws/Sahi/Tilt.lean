/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import BernoulliCube.Extension
public import PosetLaws.Laws.Association
public import PosetLaws.Sahi.Functional

/-!
# Cases of Sahi's inequality that follow from positive correlation

Let `ν` be an associated law on a finite poset, for instance the law of independent bits
(`isAssociated_bernWeight`), and let `f, g, h ≥ 0` be increasing. Statements in words:
* if the means are one, then `1 ≤ E[g h] ≤ E[f g h]`, and `E[f g h] - 1` is at least one third of
  the sum of the three pair covariances (`one_le_mean_mul_and_le`,
  `sub_three_le_three_mul_mean_sub_one`);
* `E₃(f, g, h) ≥ 0` if `f` is the indicator of an up-set on which `g` is constant
  (`sahiThree_nonneg_of_eqOn`), in particular for three up-sets if one of them contains another
  (`sahiThree_indicator_nonneg_of_subset`);
* `E₃(A₁, A₂, A₃) ≥ 0` for up-sets with
  `ν(A₁ ∩ A₂) ν(A₁ ∩ A₃) ν(A₂ ∩ A₃) ≤ ν(A₁ ∩ A₂ ∩ A₃)²` (`sahiThree_indicator_nonneg_of_inter`);
* `E₃(f, g, h) ≥ 0` if `f` and the law on a finite distributive lattice satisfy the lattice
  condition `f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)` (`sahiThree_nonneg_of_mul_le_inf_mul_sup`; for
  independent bits `sahiThree_bernWeight_nonneg_of_mul_le_inf_mul_sup`), in particular if one of
  three events of independent bits is principal, that is, says that all bits of a set are on
  (`sahiThree_bernWeight_nonneg_of_principal`).

The first two cases of Sahi's inequality rest on `mean_mul_sahiThree`: only the covariance of `g`
and `h` under the law tilted by `f` can be negative.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube PosetLaws.Laws

/-! ### Positive correlation -/

section Associated

variable {P : Type*} [Fintype P] [DecidableEq P] [Preorder P] {ν f g h : P → ℝ}

/-- Increasing functions are nonnegatively correlated under an associated law. -/
theorem cov_nonneg (hν : IsAssociated ν) (h1 : ∑ v, ν v = 1) (hf : Monotone f)
    (hg : Monotone g) : 0 ≤ cov ν f g :=
  sub_nonneg.2 ((isAssociated_iff_forall_monotone h1).1 hν f g hf hg)

/-- The law of independent bits is associated (Harris' inequality). -/
theorem isAssociated_bernWeight {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsBias p) :
    IsAssociated (bernWeight p) := by
  classical
  exact (isAssociated_iff_forall_monotone (sum_bernWeight p)).2 fun _ _ hf hg =>
    sub_nonneg.1 (bernCov_nonneg hp hf hg)

/-- **What positive correlation gives**: for nonnegative increasing functions of mean one the pair
moments are at least one, and the triple moment is at least each pair moment. -/
theorem one_le_mean_mul_and_le (hν : IsAssociated ν) (h1 : ∑ v, ν v = 1) (hf : Monotone f)
    (hg : Monotone g) (hh : Monotone h) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hEf : mean ν f = 1)
    (hEg : mean ν g = 1) (hEh : mean ν h = 1) :
    1 ≤ mean ν (g * h) ∧ mean ν (g * h) ≤ mean ν (f * g * h) := by
  have h2 := cov_nonneg hν h1 hg hh
  have h3 := cov_nonneg hν h1 hf (hg.mul hh hg0 hh0)
  rw [cov, hEg, hEh] at h2
  rw [cov, hEf, ← mul_assoc] at h3
  constructor <;> linarith

/-- For nonnegative increasing functions of mean one the triple excess is at least a third of the
pair excess: `E[f g] + E[f h] + E[g h] - 3 ≤ 3 (E[f g h] - 1)`. -/
theorem sub_three_le_three_mul_mean_sub_one (hν : IsAssociated ν) (h1 : ∑ v, ν v = 1)
    (hf : Monotone f) (hg : Monotone g) (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hh0 : 0 ≤ h) (hEf : mean ν f = 1) (hEg : mean ν g = 1) (hEh : mean ν h = 1) :
    mean ν (g * h) + mean ν (f * h) + mean ν (f * g) - 3 ≤ 3 * (mean ν (f * g * h) - 1) := by
  have h2 := (one_le_mean_mul_and_le hν h1 hf hg hh hg0 hh0 hEf hEg hEh).2
  have h3 := (one_le_mean_mul_and_le hν h1 hg hf hh hf0 hh0 hEg hEf hEh).2
  have h4 := (one_le_mean_mul_and_le hν h1 hh hf hg hf0 hg0 hEh hEf hEg).2
  rw [mul_comm g f] at h3
  rw [mul_assoc, mul_comm h] at h4
  linarith

end Associated

/-! ### Looking through one function -/

/-- If a nonnegative function has mean zero, then `E₃` vanishes. -/
theorem sahiThree_eq_zero_of_mean_eq_zero {Ω : Type*} [Fintype Ω] {μ f : Ω → ℝ} (hμ : 0 ≤ μ)
    (hf : 0 ≤ f) (h0 : mean μ f = 0) (g h : Ω → ℝ) : sahiThree μ f g h = 0 := by
  rw [sahiThree, mul_assoc f, mean_mul_eq_zero hμ hf h0, mean_mul_eq_zero hμ hf h0,
    mean_mul_eq_zero hμ hf h0, h0]
  ring

/-- If `g` and `h` are nonnegatively correlated under the law tilted by `f ≥ 0`, and the other
covariances are nonnegative, then `E₃(f, g, h) ≥ 0`. -/
theorem sahiThree_nonneg_of_tilt {Ω : Type*} [Fintype Ω] {μ f g h : Ω → ℝ} (hμ : 0 ≤ μ)
    (hf : 0 ≤ f) (h1 : mean μ (f * g) * mean μ (f * h) ≤ mean μ f * mean μ (f * g * h))
    (h2 : 0 ≤ cov μ f (g * h)) (h3 : 0 ≤ cov μ f g) (h4 : 0 ≤ cov μ f h) :
    0 ≤ sahiThree μ f g h := by
  rcases (mean_nonneg hμ hf).eq_or_lt with h0 | h0
  · exact (sahiThree_eq_zero_of_mean_eq_zero hμ hf h0.symm g h).ge
  · refine (mul_nonneg_iff_of_pos_left h0).1 ?_
    rw [mean_mul_sahiThree]
    exact add_nonneg (add_nonneg (sub_nonneg.2 h1) (mul_nonneg h0.le h2)) (mul_nonneg h3 h4)

section Associated

variable {P : Type*} [Fintype P] [DecidableEq P] [Preorder P] {ν f g h : P → ℝ} {A B C : Set P}

/-- **Sahi's inequality for an associated law if `f` is the indicator of an up-set on which `g` is
constant.** -/
theorem sahiThree_nonneg_of_eqOn (hν : IsAssociated ν) (hν0 : 0 ≤ ν) (h1 : ∑ v, ν v = 1)
    (hA : IsUpperSet A) (hg : Monotone g) (hh : Monotone h) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) {c : ℝ}
    (hc : ∀ x ∈ A, g x = c) : 0 ≤ sahiThree ν (A.indicator 1) g h := by
  have hf := hA.monotone_indicator_one (M := ℝ)
  have hc' : A.indicator 1 * g = c • A.indicator (1 : P → ℝ) := funext fun x => by
    by_cases hx : x ∈ A <;> simp [hx, hc]
  refine sahiThree_nonneg_of_tilt hν0 (Set.indicator_nonneg fun _ _ => zero_le_one) ?_
    (cov_nonneg hν h1 hf (hg.mul hh hg0 hh0)) (cov_nonneg hν h1 hf hg) (cov_nonneg hν h1 hf hh)
  rw [hc', smul_mul_assoc, mean_smul, mean_smul]
  exact le_of_eq (by ring)

/-- **Sahi's inequality for three up-sets, one of which contains another**, under an associated
law. -/
theorem sahiThree_indicator_nonneg_of_subset (hν : IsAssociated ν) (hν0 : 0 ≤ ν)
    (h1 : ∑ v, ν v = 1) (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C)
    (hAB : A ⊆ B) :
    0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1) :=
  sahiThree_nonneg_of_eqOn hν hν0 h1 hA hB.monotone_indicator_one hC.monotone_indicator_one
    (Set.indicator_nonneg fun _ _ => zero_le_one) (Set.indicator_nonneg fun _ _ => zero_le_one)
    (c := 1) fun x hx => by simp [hAB hx]

/-- For numbers in `[0, 1]`, `a + b + c - 2 ≤ a b c`. -/
private theorem add_add_sub_two_le_mul {a b c : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hc : c ∈ Set.Icc 0 1) : a + b + c - 2 ≤ a * b * c := by
  have h1 := mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2)
  have h2 := mul_nonneg (sub_nonneg.2 ((mul_le_of_le_one_left hb.1 ha.2).trans hb.2))
    (sub_nonneg.2 hc.2)
  linarith

/-- **A look at the intersections**: under an associated law Sahi's inequality holds for three
up-sets with `ν(A ∩ B) ν(A ∩ C) ν(B ∩ C) ≤ ν(A ∩ B ∩ C)²`. -/
theorem sahiThree_indicator_nonneg_of_inter (hν : IsAssociated ν) (hν0 : 0 ≤ ν)
    (h1 : ∑ v, ν v = 1) (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C)
    (h : mean ν ((A ∩ B).indicator 1) * mean ν ((A ∩ C).indicator 1) *
        mean ν ((B ∩ C).indicator 1) ≤ mean ν ((A ∩ B ∩ C).indicator 1) ^ 2) :
    0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  have hi : ∀ S : Set P, 0 ≤ mean ν (S.indicator 1) := fun S =>
    mean_nonneg hν0 (Set.indicator_nonneg fun _ _ => zero_le_one)
  have hcov : ∀ {S T : Set P}, IsUpperSet S → IsUpperSet T →
      mean ν (S.indicator 1) * mean ν (T.indicator 1) ≤ mean ν ((S ∩ T).indicator 1) :=
    fun hS hT => by
      have := cov_nonneg hν h1 hS.monotone_indicator_one hT.monotone_indicator_one
      rwa [cov, ← Set.inter_indicator_one, sub_nonneg] at this
  have g1 := hcov hA (hB.inter hC)
  have g2 := hcov hB (hA.inter hC)
  have g3 := hcov hC (hA.inter hB)
  rw [← Set.inter_assoc] at g1
  rw [← Set.inter_assoc, Set.inter_comm B A] at g2
  rw [Set.inter_comm C] at g3
  simp only [sahiThree, ← Set.inter_indicator_one]
  set w := mean ν ((A ∩ B ∩ C).indicator 1)
  set a := mean ν (A.indicator 1)
  set b := mean ν (B.indicator 1)
  set c := mean ν (C.indicator 1)
  set x := mean ν ((B ∩ C).indicator 1)
  set y := mean ν ((A ∩ C).indicator 1)
  set z := mean ν ((A ∩ B).indicator 1)
  rcases (hi (A ∩ B ∩ C)).eq_or_lt with h0 | h0
  · change 0 = w at h0
    rw [← h0] at g1 g2 g3 ⊢
    linarith [mul_nonneg (mul_nonneg (hi A) (hi B)) (hi C)]
  · change 0 < w at h0
    have hr : ∀ {s : ℝ}, 0 ≤ s → s ≤ w → s / w ∈ Set.Icc (0 : ℝ) 1 := fun hs hsw =>
      ⟨div_nonneg hs h0.le, (div_le_one h0).2 hsw⟩
    have h2 := add_add_sub_two_le_mul (hr (mul_nonneg (hi A) (hi _)) g1)
      (hr (mul_nonneg (hi B) (hi _)) g2) (hr (mul_nonneg (hi C) (hi _)) g3)
    have h3 : a * b * c * (z * y * x) ≤ a * b * c * w ^ 2 :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (hi A) (hi B)) (hi C))
    have h4 : a * x / w * (b * y / w) * (c * z / w) ≤ a * b * c / w := by
      rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) h0]
      calc a * x * (b * y) * (c * z) * w = a * b * c * (z * y * x) * w := by ring
        _ ≤ a * b * c * w ^ 2 * w := mul_le_mul_of_nonneg_right h3 h0.le
        _ = _ := by ring
    have h5 : a * x / w + b * y / w + c * z / w - 2 ≤ a * b * c / w := h2.trans h4
    rw [← add_div, ← add_div, sub_le_iff_le_add, div_add' _ _ _ h0.ne',
      div_le_div_iff_of_pos_right h0] at h5
    linarith

end Associated

/-! ### The lattice condition -/

/-- **Sahi's inequality if one function satisfies the lattice condition.** Let `μ` be a law on a
finite distributive lattice with `μ x μ y ≤ μ (x ⊓ y) μ (x ⊔ y)`, and let `f, g, h ≥ 0` be
increasing. If `f x f y ≤ f (x ⊓ y) f (x ⊔ y)` for all `x, y`, then `E₃(f, g, h) ≥ 0`. -/
theorem sahiThree_nonneg_of_mul_le_inf_mul_sup {Ω : Type*} [DistribLattice Ω] [Fintype Ω]
    {μ f g h : Ω → ℝ} (hμ0 : 0 ≤ μ) (h1 : ∑ x, μ x = 1)
    (hμ : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h)
    (hf : Monotone f) (hg : Monotone g) (hh : Monotone h)
    (hfl : ∀ x y, f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)) : 0 ≤ sahiThree μ f g h := by
  have hcov : ∀ {u v : Ω → ℝ}, 0 ≤ u → 0 ≤ v → Monotone u → Monotone v → 0 ≤ cov μ u v :=
    fun hu0 hv0 hu hv => by
      have := fkg _ _ _ hμ0 hu0 hv0 hu hv hμ
      rw [h1, one_mul] at this
      exact sub_nonneg.2 this
  refine sahiThree_nonneg_of_tilt hμ0 hf0 ?_ (hcov hf0 (mul_nonneg hg0 hh0) hf (hg.mul hh hg0 hh0))
    (hcov hf0 hg0 hf hg) (hcov hf0 hh0 hf hh)
  -- the FKG inequality for the masses `f μ`
  have := fkg g h (fun x => μ x * f x) (fun x => mul_nonneg (hμ0 x) (hf0 x)) hg0 hh0 hg hh
    fun x y => by
      calc μ x * f x * (μ y * f y) = μ x * μ y * (f x * f y) := by ring
        _ ≤ μ (x ⊓ y) * μ (x ⊔ y) * (f (x ⊓ y) * f (x ⊔ y)) :=
          mul_le_mul (hμ x y) (hfl x y) (mul_nonneg (hf0 _) (hf0 _)) (mul_nonneg (hμ0 _) (hμ0 _))
        _ = _ := by ring
  simpa only [mean, Pi.mul_apply, mul_assoc] using this

/-- The indicator of an up-set that is closed under `⊓` satisfies the lattice condition. -/
theorem indicator_mul_le_inf_mul_sup {Ω : Type*} [Lattice Ω] {S : Set Ω} (hS : IsUpperSet S)
    (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (x y : Ω) :
    S.indicator (1 : Ω → ℝ) x * S.indicator 1 y ≤
      S.indicator 1 (x ⊓ y) * S.indicator 1 (x ⊔ y) := by
  have h0 : ∀ z, 0 ≤ S.indicator (1 : Ω → ℝ) z := Set.indicator_nonneg fun _ _ => zero_le_one
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp [hx, hy, hi x hx y hy, hS le_sup_left hx]
    · rw [Set.indicator_of_notMem hy, mul_zero]
      exact mul_nonneg (h0 _) (h0 _)
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact mul_nonneg (h0 _) (h0 _)

section Bits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f g h : (ι → Bool) → ℝ}

/-- Sahi's functional on a cube extension: `E₃(f ∘ π, g ∘ π, h ∘ π) = E₃(f, g, h)`. -/
theorem sahiThree_comp_of_isCubeExt {κ : Type*} [Fintype κ] [DecidableEq κ] {q : κ → ℝ}
    {π : (κ → Bool) → ι → Bool} (h : IsCubeExt q p π) (f g k : (ι → Bool) → ℝ) :
    sahiThree (bernWeight q) (f ∘ π) (g ∘ π) (k ∘ π) = sahiThree (bernWeight p) f g k := by
  have hE : ∀ u : (ι → Bool) → ℝ, mean (bernWeight q) (u ∘ π) = mean (bernWeight p) u := h.2
  simp only [sahiThree, ← Pi.mul_comp, hE]

/-- **Independent bits**: `E₃(f, g, h) ≥ 0` for increasing `f, g, h ≥ 0` if `f` satisfies the
lattice condition. -/
theorem sahiThree_bernWeight_nonneg_of_mul_le_inf_mul_sup (hp : IsBias p) (hf0 : 0 ≤ f)
    (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hf : Monotone f) (hg : Monotone g) (hh : Monotone h)
    (hfl : ∀ x y, f x * f y ≤ f (x ⊓ y) * f (x ⊔ y)) : 0 ≤ sahiThree (bernWeight p) f g h :=
  sahiThree_nonneg_of_mul_le_inf_mul_sup (bernWeight_nonneg hp) (sum_bernWeight p)
    (fun x y => (bernWeight_mul_bernWeight p x y).le) hf0 hg0 hh0 hf hg hh hfl

/-- **A principal event**: `E₃(f, g, h) ≥ 0` for increasing `g, h ≥ 0` if `f` is the indicator of
the event that all bits of a set `J` are on. -/
theorem sahiThree_bernWeight_nonneg_of_principal (hp : IsBias p) (J : Set ι) (hg0 : 0 ≤ g)
    (hh0 : 0 ≤ h) (hg : Monotone g) (hh : Monotone h) :
    0 ≤ sahiThree (bernWeight p) ({x | ∀ i ∈ J, x i = true}.indicator 1) g h := by
  have hJ : IsUpperSet {x : ι → Bool | ∀ i ∈ J, x i = true} := fun x y hxy hx i hi =>
    Bool.le_iff_imp.1 (hxy i) (hx i hi)
  have h0 : 0 ≤ {x : ι → Bool | ∀ i ∈ J, x i = true}.indicator (1 : (ι → Bool) → ℝ) :=
    Set.indicator_nonneg fun _ _ => zero_le_one
  refine sahiThree_bernWeight_nonneg_of_mul_le_inf_mul_sup hp h0 hg0 hh0
    hJ.monotone_indicator_one hg hh (indicator_mul_le_inf_mul_sup hJ fun x hx y hy i hi => ?_)
  simp [hx i hi, hy i hi]

end Bits

end PosetLaws.Sahi
