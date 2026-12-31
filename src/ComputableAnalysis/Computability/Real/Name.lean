/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import ComputableAnalysis.Computability.RE
public import ComputableAnalysis.Computability.Rat.Arith

/-!
# Cauchy names and computable real numbers

A *Cauchy name* of a real number `x` is a sequence of rationals `q` with
`|q n - x| ≤ 2⁻ⁿ` for every `n` (the Cauchy representation of `ℝ`, with the fast rate `2⁻ⁿ` and a
non-strict bound to the limit). A real number is computable if it has a computable Cauchy name,
and a family of real numbers indexed by a `Primcodable` type is computable on a set if one
computable function gives a Cauchy name of every member of the family in that set.

The power is always written `((2 : ℝ) ^ n)⁻¹`. Other conventions (a strict bound, the bound
between terms of the name) differ by an index shift and give the same computable reals and
functions.

## Main definitions

* `Real.IsCauchyName q x`: `q : ℕ → ℚ` is a Cauchy name of `x`.
* `Real.IsComputable x`: `x` has a computable Cauchy name.
* `ComputableRealOn f s`: the family `f : α → ℝ` is uniformly computable on `s`.

## Main statements

* `Real.IsCauchyName.unique`, `tendsto`, `comp_of_le`: a name names one number, converges to it,
  and stays a name along subsequences that do not go back.
* `Real.IsCauchyName.ratCast_lt_iff`, `lt_ratCast_iff`, `pos_iff`, `lt_iff`: strict comparisons
  are witnessed at a finite index of the names.
* `ComputableRealOn.rePred_ratCast_lt`, `rePred_lt_ratCast`, `rePred_pos`: for a computable family,
  these comparisons are computably enumerable.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (the Cauchy representation of `ℝ`).
* V. Brattka, P. Hertling, K. Weihrauch, *A tutorial on computable analysis*, in *New
  Computational Paradigms*, Springer, 2008, pp. 425–491.
* V. Brattka, G. Gherardi, A. Pauly, *Weihrauch complexity in computable analysis*,
  arXiv:1707.03202, Definition 2.6.
-/

@[expose] public section

namespace Real

/-- `q` is a (fast) Cauchy name of `x`: its `n`-th term is within `2⁻ⁿ` of `x`. -/
def IsCauchyName (q : ℕ → ℚ) (x : ℝ) : Prop :=
  ∀ n, |(q n : ℝ) - x| ≤ ((2 : ℝ) ^ n)⁻¹

/-- A real number is computable if it has a computable Cauchy name. -/
def IsComputable (x : ℝ) : Prop :=
  ∃ q : ℕ → ℚ, Computable q ∧ IsCauchyName q x

end Real

/-- The family `f` of real numbers is computable on `s`: one computable function gives a Cauchy
name of `f a` for every `a ∈ s`. -/
def ComputableRealOn {α : Type*} [Primcodable α] (f : α → ℝ) (s : Set α) : Prop :=
  ∃ q : α → ℕ → ℚ, Computable₂ q ∧ ∀ a ∈ s, Real.IsCauchyName (q a) (f a)

open Set Filter Topology

namespace Real

/-- A rational is a Cauchy name of itself, as a constant sequence. -/
theorem isCauchyName_const (r : ℚ) : IsCauchyName (fun _ => r) r := fun n => by
  simp only [sub_self, abs_zero]
  positivity

/-- A rational number is computable. -/
theorem isComputable_ratCast (r : ℚ) : IsComputable r :=
  ⟨fun _ => r, Computable.const r, isCauchyName_const r⟩

namespace IsCauchyName

variable {q p : ℕ → ℚ} {x y : ℝ}

/-- For every `ε > 0` some power `2⁻ⁿ` is below `ε`. -/
private theorem exists_inv_two_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ((2 : ℝ) ^ n)⁻¹ < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  rw [one_div_pow, one_div] at hn
  exact hn

/-- A Cauchy name converges to the number it names. -/
theorem tendsto (h : IsCauchyName q x) : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_inv_two_pow_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (h n) ?_
  calc ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
    _ < ε := hN

/-- A Cauchy name names one real number. -/
theorem unique (hx : IsCauchyName q x) (hy : IsCauchyName q y) : x = y :=
  tendsto_nhds_unique hx.tendsto hy.tendsto

/-- A subsequence `q ∘ f` with `n ≤ f n` of a Cauchy name is a Cauchy name. -/
theorem comp_of_le (h : IsCauchyName q x) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) :
    IsCauchyName (fun n => q (f n)) x :=
  fun n => le_trans (h (f n)) (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hf n)))

/-- A rational is below `x` iff some term of a name of `x` exceeds it by more than the error. -/
theorem ratCast_lt_iff (h : IsCauchyName q x) (r : ℚ) :
    (r : ℝ) < x ↔ ∃ n, r + ((2 : ℚ) ^ n)⁻¹ < q n := by
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := exists_inv_two_pow_lt (ε := ((x : ℝ) - r) / 2) (by linarith)
    refine ⟨n, ?_⟩
    have h1 := (abs_le.1 (h n)).1
    have h2 : ((r + ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((q n : ℚ) : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_lt.1 h2
  · rintro ⟨n, hn⟩
    have h2 : ((r + ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((q n : ℚ) : ℝ) := Rat.cast_lt.2 hn
    push_cast at h2
    linarith [(abs_le.1 (h n)).2]

/-- A rational is above `x` iff some term of a name of `x` is below it by more than the error. -/
theorem lt_ratCast_iff (h : IsCauchyName q x) (r : ℚ) :
    x < r ↔ ∃ n, q n + ((2 : ℚ) ^ n)⁻¹ < r := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_inv_two_pow_lt (ε := ((r : ℝ) - x) / 2) (by linarith)
    refine ⟨n, ?_⟩
    have h1 := (abs_le.1 (h n)).2
    have h2 : ((q n + ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((r : ℚ) : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_lt.1 h2
  · rintro ⟨n, hn⟩
    have h2 : ((q n + ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((r : ℚ) : ℝ) := Rat.cast_lt.2 hn
    push_cast at h2
    linarith [(abs_le.1 (h n)).1]

/-- `x` is positive iff some term of a name of `x` exceeds the error. -/
theorem pos_iff (h : IsCauchyName q x) : 0 < x ↔ ∃ n, ((2 : ℚ) ^ n)⁻¹ < q n := by
  simpa using h.ratCast_lt_iff 0

/-- `x < y` iff, at some index, the names of `x` and `y` are further apart than the errors. -/
theorem lt_iff (hq : IsCauchyName q x) (hp : IsCauchyName p y) :
    x < y ↔ ∃ n, q n + 2 * ((2 : ℚ) ^ n)⁻¹ < p n := by
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := exists_inv_two_pow_lt (ε := (y - x) / 4) (by linarith)
    refine ⟨n, ?_⟩
    have h1 := (abs_le.1 (hq n)).2
    have h2 := (abs_le.1 (hp n)).1
    have h3 : ((q n + 2 * ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((p n : ℚ) : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_lt.1 h3
  · rintro ⟨n, hn⟩
    have h3 : ((q n + 2 * ((2 : ℚ) ^ n)⁻¹ : ℚ) : ℝ) < ((p n : ℚ) : ℝ) := Rat.cast_lt.2 hn
    push_cast at h3
    linarith [(abs_le.1 (hq n)).1, (abs_le.1 (hp n)).2]

end IsCauchyName

end Real

namespace ComputableRealOn

variable {α β : Type*} [Primcodable α] [Primcodable β] {f g : α → ℝ} {s : Set α}

/-- A family computable on a set is computable on every subset. -/
theorem mono (h : ComputableRealOn f s) {t : Set α} (hts : t ⊆ s) : ComputableRealOn f t :=
  let ⟨q, hq, hqf⟩ := h
  ⟨q, hq, fun a ha => hqf a (hts ha)⟩

/-- Families computable on a set may be changed outside it. -/
theorem congr (h : ComputableRealOn f s) (hfg : EqOn f g s) : ComputableRealOn g s :=
  let ⟨q, hq, hqf⟩ := h
  ⟨q, hq, fun a ha => hfg ha ▸ hqf a ha⟩

/-- Reindexing a computable family by a computable map. -/
theorem comp (h : ComputableRealOn f s) {e : β → α} (he : Computable e) {t : Set β}
    (hst : MapsTo e t s) :
    ComputableRealOn (fun b => f (e b)) t :=
  let ⟨q, hq, hqf⟩ := h
  ⟨fun b => q (e b), hq.comp (he.comp Computable.fst) Computable.snd, fun _ hb => hqf _ (hst hb)⟩

/-- A computable family of rationals is a computable family of reals. -/
theorem ratCast {r : α → ℚ} (hr : Computable r) : ComputableRealOn (fun a => (r a : ℝ)) s :=
  ⟨fun a _ => r a, hr.comp Computable.fst, fun a _ => Real.isCauchyName_const (r a)⟩

/-- The set of `(a, r)` such that `A (a, r, n) < B (a, r, n)` for some `n` is computably
enumerable, for computable `A` and `B`. -/
private theorem rePred_exists_lt {α : Type*} [Primcodable α] {A B : (α × ℚ) × ℕ → ℚ}
    (hA : Computable A) (hB : Computable B) :
    REPred fun x : α × ℚ => ∃ n : ℕ, A (x, n) < B (x, n) := by
  have hP : ComputablePred fun y : (α × ℚ) × ℕ => A y < B y := by
    obtain ⟨w, h⟩ := (Primrec.rat_lt : PrimrecPred fun z : ℚ × ℚ => z.1 < z.2)
    exact ⟨fun y => w (A y, B y), h.to_comp.comp (hA.pair hB)⟩
  exact REPred.exists (p := fun x n => A (x, n) < B (x, n)) hP.to_re

/-- For a computable family, `r < f a` is computably enumerable in `(a, r)` on the set. -/
theorem rePred_ratCast_lt (h : ComputableRealOn f s) :
    ∃ p : α × ℚ → Prop, REPred p ∧ ∀ a ∈ s, ∀ r : ℚ, p (a, r) ↔ (r : ℝ) < f a := by
  obtain ⟨q, hq, hqf⟩ := h
  have hA : Computable fun y : (α × ℚ) × ℕ => y.1.2 + ((2 : ℚ) ^ y.2)⁻¹ :=
    (Primrec.rat_add.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.rat_inv_two_pow.comp Primrec.snd)).to_comp
  have hB : Computable fun y : (α × ℚ) × ℕ => q y.1.1 y.2 :=
    hq.comp (Computable.fst.comp Computable.fst) Computable.snd
  refine ⟨fun x => ∃ n : ℕ, x.2 + ((2 : ℚ) ^ n)⁻¹ < q x.1 n,
    rePred_exists_lt hA hB, fun a ha r => ?_⟩
  exact ((hqf a ha).ratCast_lt_iff r).symm

/-- For a computable family, `f a < r` is computably enumerable in `(a, r)` on the set. -/
theorem rePred_lt_ratCast (h : ComputableRealOn f s) :
    ∃ p : α × ℚ → Prop, REPred p ∧ ∀ a ∈ s, ∀ r : ℚ, p (a, r) ↔ f a < r := by
  obtain ⟨q, hq, hqf⟩ := h
  have hB : Computable fun y : (α × ℚ) × ℕ => q y.1.1 y.2 :=
    hq.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hA : Computable fun y : (α × ℚ) × ℕ => q y.1.1 y.2 + ((2 : ℚ) ^ y.2)⁻¹ := by
    have h1 : Primrec₂ fun (a b : ℚ) => a + b := Primrec.rat_add
    have h2 : Primrec fun y : (α × ℚ) × ℕ => ((2 : ℚ) ^ y.2)⁻¹ :=
      Primrec.rat_inv_two_pow.comp Primrec.snd
    exact (h1.to_comp).comp hB h2.to_comp
  have hC : Computable fun y : (α × ℚ) × ℕ => y.1.2 := Computable.snd.comp Computable.fst
  have hR : REPred fun x : α × ℚ => ∃ n : ℕ, q x.1 n + ((2 : ℚ) ^ n)⁻¹ < x.2 :=
    rePred_exists_lt (A := fun y : (α × ℚ) × ℕ => q y.1.1 y.2 + ((2 : ℚ) ^ y.2)⁻¹)
      (B := fun y : (α × ℚ) × ℕ => y.1.2) hA hC
  refine ⟨_, hR, fun a ha r => ?_⟩
  exact ((hqf a ha).lt_ratCast_iff r).symm

/-- For a computable family, positivity is computably enumerable on the set. -/
theorem rePred_pos (h : ComputableRealOn f s) :
    ∃ p : α → Prop, REPred p ∧ ∀ a ∈ s, p a ↔ 0 < f a := by
  obtain ⟨p, hp, hpf⟩ := h.rePred_ratCast_lt
  exact ⟨fun a => p (a, 0), hp.preimage (Computable.id.pair (Computable.const 0)),
    fun a ha => by simpa using hpf a ha 0⟩

end ComputableRealOn
