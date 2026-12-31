/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Certified
public import ComputableAnalysis.Computability.Real.Polygon
public import Mathlib.Computability.Primrec.List
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Computable continuous functions on an effectively open subset of the unit interval

Let `cO` be a name of an effectively open set `O ⊆ [0, 1]`. A function `r : O → ℝ` is *computable
continuous for the name `cO`* if an algorithm, given a certified interval `J` for `cO` and a
precision `k ∈ ℕ`, outputs a rational polygonal function on `J` within `2⁻ᵏ` of `r` uniformly on
`J`. The algorithm is a code `cr`; it receives the certified interval `(J, F)` and `k` as the code
of the triple `(J, F, k)`, and its output decodes to a valid rational polygon.

The function is given as `r : ℝ → ℝ`; its values outside `O` play no role, since every certified
interval lies in `O`. The algorithm `cr` is constrained only on certified inputs.

This is the polygon representation of continuous functions on compact intervals, made uniform
over the certified subintervals of `O`. For effectively open `O` it is equivalent to computability
of `r` as a type-2 realizer; that equivalence is not part of this definition.

## Main definitions

* `IsComputableContinuousFor cO cr r`: the code `cr` computes `r` by polygons on the certified
  intervals of the name `cO`.

## Main statements

* `IsComputableContinuousFor.continuousOn_Icc`, `IsComputableContinuousFor.continuousOn`: a
  function computable continuous for a name of `O` is continuous on every certified interval, and
  on `O`.
* `IsComputableContinuousFor.congr`: only the values on `O` matter.
* `exists_computable_isComputableContinuousFor_of_partrec`: a partial computable family of
  polygon algorithms, correct on certified intervals, has codes computable from the parameter.
* `exists_isComputableContinuousFor_of_approx`: uniform limits with error `2⁻ᵏ` of functions
  computable continuous for the same name, with computable codes.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (the representation of continuous functions
  by rational polygons).
-/

@[expose] public section

open Set

/-- The code `cr` computes `r` continuously for the name `cO`: for every certified interval
`(J, F)` for `cO` and every `k`, the code `cr`, run on the code of `(J, F, k)`, halts with the code
of a valid rational polygon that is within `2⁻ᵏ` of `r` on `[J.1, J.2]`. -/
def IsComputableContinuousFor (cO cr : Nat.Partrec.Code) (r : ℝ → ℝ) : Prop :=
  ∀ (J : ℚ × ℚ) (F : List ℕ) (k : ℕ), IsCertifiedInterval cO J F →
    ∃ P : RatPolygon, P ∈ cr.evalDecode (J, F, k) ∧ P.IsValid ∧
      ∀ x ∈ Icc (J.1 : ℝ) J.2, |P.eval x - r x| ≤ ((2 : ℝ) ^ k)⁻¹

open Filter Topology
open Nat.Partrec (Code)

namespace IsComputableContinuousFor

variable {cO cr : Code} {O : Set ℝ} {r r' : ℝ → ℝ}

/-- A function computable continuous for a name is continuous on each certified interval of the
name: there it is a uniform limit of continuous polygons. -/
theorem continuousOn_Icc (h : IsComputableContinuousFor cO cr r) {J : ℚ × ℚ} {F : List ℕ}
    (hJF : IsCertifiedInterval cO J F) : ContinuousOn r (Icc (J.1 : ℝ) J.2) := by
  have hP : ∀ k : ℕ, ∃ P : RatPolygon, P.IsValid ∧
      ∀ x ∈ Icc (J.1 : ℝ) J.2, |P.eval x - r x| ≤ ((2 : ℝ) ^ k)⁻¹ := fun k => by
    obtain ⟨P, -, hPv, hPr⟩ := h J F k hJF
    exact ⟨P, hPv, hPr⟩
  choose P hPv hPr using hP
  have hU : TendstoUniformlyOn (fun k => (P k).eval) r atTop (Icc (J.1 : ℝ) J.2) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop k] with n hn x hx
    rw [Real.dist_eq, abs_sub_comm]
    calc |(P n).eval x - r x| ≤ ((2 : ℝ) ^ n)⁻¹ := hPr n x hx
      _ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hk
  exact hU.continuousOn
    (Frequently.of_forall fun k => (RatPolygon.continuous_eval (hPv k)).continuousOn)

/-- **A function computable continuous for a name of `O` is continuous on `O`.** -/
theorem continuousOn (hO : IsUnitOpenName cO O) (h : IsComputableContinuousFor cO cr r) :
    ContinuousOn r O := by
  intro y hy
  obtain ⟨J, F, hJF, hnhds⟩ := IsUnitOpenName.exists_isCertifiedInterval_mem_nhdsWithin hO hy
  have hy' : y ∈ Icc (J.1 : ℝ) J.2 := mem_of_mem_nhdsWithin (hO.subset_Icc hy) hnhds
  exact (h.continuousOn_Icc hJF y hy').mono_of_mem_nhdsWithin
    (nhdsWithin_mono _ hO.subset_Icc hnhds)

/-- Computable continuity for a name of `O` depends only on the values on `O`. -/
theorem congr (hO : IsUnitOpenName cO O) (h : IsComputableContinuousFor cO cr r)
    (hr : EqOn r r' O) : IsComputableContinuousFor cO cr r' := by
  intro J F k hJF
  obtain ⟨P, hP, hPv, hPr⟩ := h J F k hJF
  refine ⟨P, hP, hPv, fun x hx => ?_⟩
  rw [← hr (hJF.subset hO hx)]
  exact hPr x hx

end IsComputableContinuousFor

/-- A partial computable family of polygon algorithms that are correct on certified intervals
is given by codes computable from the parameter. -/
theorem exists_computable_isComputableContinuousFor_of_partrec {α : Type*} [Primcodable α]
    {cO : α → Code} {r : α → ℝ → ℝ} {p : α → (ℚ × ℚ) × List ℕ × ℕ →. RatPolygon}
    (hp : Partrec₂ p)
    (h : ∀ a J F k, IsCertifiedInterval (cO a) J F → ∃ P ∈ p a (J, F, k), P.IsValid ∧
      ∀ x ∈ Icc (J.1 : ℝ) J.2, |P.eval x - r a x| ≤ ((2 : ℝ) ^ k)⁻¹) :
    ∃ g : α → Code, Computable g ∧ ∀ a, IsComputableContinuousFor (cO a) (g a) (r a) := by
  obtain ⟨g, hg, hgp⟩ := Nat.Partrec.Code.exists_computable_evalDecode_eq hp
  refine ⟨g, hg, fun a J F k hJF => ?_⟩
  obtain ⟨P, hP, hPv, hPr⟩ := h a J F k hJF
  exact ⟨P, (hgp a (J, F, k)).symm ▸ hP, hPv, hPr⟩

/-- **Uniform limits.** A function uniformly approximated on `O`, with error `2⁻ᵏ`, by
functions computable continuous for a name of `O` with computable codes, is computable continuous
for that name. -/
theorem exists_isComputableContinuousFor_of_approx {cO : Code} {O : Set ℝ}
    (hO : IsUnitOpenName cO O) {h : ℕ → Code} (hh : Computable h) {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, IsComputableContinuousFor cO (h k) (f k)) {r : ℝ → ℝ}
    (hr : ∀ k, ∀ y ∈ O, |f k y - r y| ≤ ((2 : ℝ) ^ k)⁻¹) :
    ∃ cr, IsComputableContinuousFor cO cr r := by
  have hp : Partrec fun x : (ℚ × ℚ) × List ℕ × ℕ =>
      (h (x.2.2 + 1)).evalDecode (β := RatPolygon) (x.1, x.2.1, x.2.2 + 1) :=
    Nat.Partrec.Code.evalDecode_part.comp
      (hh.comp (Computable.succ.comp (Computable.snd.comp Computable.snd)))
      (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
        (Computable.succ.comp (Computable.snd.comp Computable.snd))))
  obtain ⟨cr, hcr⟩ := Nat.Partrec.Code.exists_evalDecode_eq hp
  refine ⟨cr, fun J F k hJF => ?_⟩
  obtain ⟨P, hP, hPv, hPr⟩ := hf (k + 1) J F (k + 1) hJF
  refine ⟨P, (hcr (J, F, k)).symm ▸ hP, hPv, fun x hx => ?_⟩
  have hxO : x ∈ O := hJF.subset hO hx
  calc |P.eval x - r x| = |(P.eval x - f (k + 1) x) + (f (k + 1) x - r x)| := by ring_nf
    _ ≤ |P.eval x - f (k + 1) x| + |f (k + 1) x - r x| := abs_add_le _ _
    _ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ := add_le_add (hPr x hx) (hr (k + 1) x hxO)
    _ = ((2 : ℝ) ^ k)⁻¹ := by rw [pow_succ]; ring
