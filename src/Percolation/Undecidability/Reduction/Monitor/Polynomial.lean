/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import Percolation.Law.Algebra
public import Percolation.ThreePoint.Defs
public import Percolation.Undecidability.Codes
public import Percolation.Undecidability.Definability.PositivePrimitive
public import Percolation.Undecidability.Syntax.CoefficientBounds
public import Percolation.Undecidability.Syntax.LawProbPoly

/-!
# Polynomials for two entropy monitors

A common template evaluates two three-terminal readings. The two layouts use four fresh
terminals or one fresh terminal and a pair of wirings.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- The three-terminal root-covariance polynomial `μ ⊤ - (μ ⊤ + μ (alone 2)) (μ ⊤ + μ (alone 1))`
of degree `2`. -/
noncomputable def rootCovPoly : PolyList (Setoid (Fin 3)) :=
  PolyList.var (⊤ : Setoid (Fin 3)) ++
    ((PolyList.var (⊤ : Setoid (Fin 3)) ++ PolyList.var (alone 2)).mul
      (PolyList.var (⊤ : Setoid (Fin 3)) ++ PolyList.var (alone 1))).smul (-1)

/-- Evaluating `rootCovPoly` at `μ` gives `rootCov μ 0 1 2`. -/
@[simp]
theorem eval_rootCovPoly (μ : Setoid (Fin 3) → ℝ) : rootCovPoly.eval μ = rootCov μ 0 1 2 := by
  rw [rootCov_fin_three μ (by decide) (by decide) (by decide)]
  simp [rootCovPoly]
  ring

/-- `rootCovPoly` has degree at most `2`. -/
theorem degree_rootCovPoly_le : rootCovPoly.degree ≤ 2 := by
  unfold rootCovPoly
  rw [PolyList.degree_append, PolyList.degree_smul]
  refine max_le (by simp) ((PolyList.degree_mul_le _ _).trans ?_)
  simp

/-- The scaling constant `L(P) = 1 + ‖P‖₁ (deg P + 1)` bounding `|P|` and the sup-norm Lipschitz
constant of `P` on `[0, 1]`. -/
def penaltyScale {σ : Type*} (P : PolyList σ) : ℕ :=
  1 + P.coeffSum * (P.degree + 1)

/-- `penaltyScale` is positive. -/
theorem penaltyScale_pos {σ : Type*} (P : PolyList σ) : 0 < penaltyScale P := by
  unfold penaltyScale; omega

/-- `penaltyScale` is primitive recursive. -/
theorem primrec_penaltyScale {σ : Type*} [Primcodable σ] : Primrec (penaltyScale (σ := σ)) := by
  unfold penaltyScale
  have h1 : Primrec fun P : PolyList σ => P.coeffSum :=
    PolyList.primrec_coeffSum Primrec.id
  have h2 : Primrec fun P : PolyList σ => P.degree := PolyList.primrec_degree
  primrec

/-- The scale dominates evaluation on the closed unit cube. -/
theorem abs_eval_le_penaltyScale {σ : Type*} (P : PolyList σ) {μ : σ → ℝ}
    (hμ : ∀ π, |μ π| ≤ 1) : |P.eval μ| ≤ penaltyScale P := by
  refine (P.abs_eval_le_coeffSum hμ).trans (Nat.cast_le.mpr ?_)
  rw [penaltyScale, Nat.mul_add, Nat.mul_one]
  exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)

/-- The scale is a Lipschitz bound in the maximum norm on the closed unit cube. -/
theorem abs_eval_sub_le_penaltyScale {σ : Type*} (P : PolyList σ)
    {μ ν : σ → ℝ} (hμ : ∀ π, |μ π| ≤ 1) (hν : ∀ π, |ν π| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hμν : ∀ π, |μ π - ν π| ≤ δ) :
    |P.eval μ - P.eval ν| ≤ penaltyScale P * δ := by
  have huses : PolyList.UsesOnly (Set.univ : Set σ) P :=
    fun _ _ _ _ => Set.mem_univ _
  have hsub := huses.abs_eval_sub_le (m := P.degree) le_rfl (T := 1) (ε := δ)
    le_rfl hδ (fun a _ => hμ a) (fun a _ => hν a) (fun a _ => hμν a)
  rw [one_pow, mul_one] at hsub
  refine hsub.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  rw [← Nat.cast_mul, Nat.cast_le, penaltyScale]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_left _ _)

/-- Pull the two monitor readings back to the larger alphabet, and penalize the event `E`. -/
noncomputable def monitorPoly {n m : ℕ} (H : ℕ) (E : Set (Setoid (Fin n)))
    (f : Fin n → Fin m) (g₁ g₂ : Setoid (Fin m) → Setoid (Fin 3))
    (P : PolyList (Setoid (Fin n))) : PolyList (Setoid (Fin m)) :=
  let s : ℤ := -((H * penaltyScale P : ℕ) : ℤ)
  let D := PolyList.var (alone (0 : Fin 3))
  ((P.pullback (Setoid.comap f)).mul (rootCovPoly.pullback g₁) ++ (D.pullback g₁).smul s).mul
    (rootCovPoly.pullback g₂) ++ (D.pullback g₂).smul s ++
      ((lawProbPoly E).pullback (Setoid.comap f)).smul s

/-- Evaluation of a monitor in terms of its two observed laws and the old marginal. -/
theorem eval_monitorPoly {n m : ℕ} (H : ℕ) (E : Set (Setoid (Fin n))) (f : Fin n → Fin m)
    (g₁ g₂ : Setoid (Fin m) → Setoid (Fin 3)) (P : PolyList (Setoid (Fin n)))
    (ρ : Setoid (Fin m) → ℝ) :
    let μ := lawComap f ρ
    let ν₁ := pushMass g₁ ρ
    let ν₂ := pushMass g₂ ρ
    let s : ℝ := (H * penaltyScale P : ℕ)
    (monitorPoly H E f g₁ g₂ P).eval ρ =
      (P.eval μ * rootCov ν₁ 0 1 2 + -s * ν₁ (alone 0)) * rootCov ν₂ 0 1 2 +
        -s * ν₂ (alone 0) + -s * lawProb μ E := by
  classical
  simp only [monitorPoly, PolyList.eval_append, PolyList.eval_mul, PolyList.eval_smul,
    PolyList.eval_pullback, eval_lawProbPoly, eval_rootCovPoly, PolyList.eval_var,
    lawComap_eq_pushMass, Int.cast_neg, Int.cast_natCast]

/-- Two fresh pairs joined to the first terminal. -/
noncomputable def penaltyTwoMonitorPoly (n H : ℕ) (E : Set (Setoid (Fin n))) :=
  let mon₁ : Fin 3 → Fin (n + 4) := ![⟨0, by omega⟩, ⟨n, by omega⟩, ⟨n + 1, by omega⟩]
  let mon₂ : Fin 3 → Fin (n + 4) := ![⟨0, by omega⟩, ⟨n + 2, by omega⟩, ⟨n + 3, by omega⟩]
  monitorPoly H E (Fin.castAdd 4) (Setoid.comap mon₁) (Setoid.comap mon₂)

/-- Wiring `u'` to `a` and restricting to `(a, u, v)` as a partition map
`Setoid (Fin (n + 1)) → Setoid (Fin 3)`. -/
def wireTripleMap {n : ℕ} (a u' u v : Fin (n + 1)) (σ : Setoid (Fin (n + 1))) : Setoid (Fin 3) :=
  (σ.map fun x => if x = u' then a else x).comap ![a, u, v]

/-- The wired layout uses only one fresh terminal. -/
noncomputable def anchorMonitorPoly (n H : ℕ) (a b u₁ u₂ : Fin n) :=
  monitorPoly H (anchorForbiddenEvent a b) Fin.castSucc
    (wireTripleMap a.castSucc u₂.castSucc u₁.castSucc (Fin.last n))
    (wireTripleMap a.castSucc u₁.castSucc u₂.castSucc (Fin.last n))

private theorem degree_two_monitor_shape {σ : Type*} (P₁ C₁ C₂ D₁ D₂ Z : PolyList σ) (s : ℤ)
    (p : ℕ) (hP₁ : P₁.degree ≤ p) (hC₁ : C₁.degree ≤ 2) (hD₁ : D₁.degree ≤ 1)
    (hC₂ : C₂.degree ≤ 2) (hD₂ : D₂.degree ≤ 1) (hZ : Z.degree ≤ 1) :
    (((P₁.mul C₁ ++ D₁.smul s).mul C₂ ++ D₂.smul s) ++ Z.smul s).degree ≤ max p 1 + 4 := by
  have hA : (P₁.mul C₁ ++ D₁.smul s).degree ≤ max p 1 + 2 := by
    rw [PolyList.degree_append, PolyList.degree_smul]
    refine max_le ((PolyList.degree_mul_le _ _).trans ?_) (hD₁.trans ?_)
    · exact (add_le_add hP₁ hC₁).trans (Nat.add_le_add_right (le_max_left p 1) 2)
    · exact (le_max_right p 1).trans (Nat.le_add_right _ 2)
  have hB : ((P₁.mul C₁ ++ D₁.smul s).mul C₂).degree ≤ max p 1 + 4 :=
    ((PolyList.degree_mul_le _ _).trans (add_le_add hA hC₂)).trans (by omega)
  rw [PolyList.degree_append, PolyList.degree_append, PolyList.degree_smul, PolyList.degree_smul]
  refine max_le (max_le hB ?_) ?_
  · exact hD₂.trans (by omega)
  · exact hZ.trans (by omega)

private theorem primrec_two_monitor_shape {σ α : Type*} [Primcodable σ] [Primcodable α]
    {F : α → PolyList σ} (hF : Primrec F) (C₁ C₂ D₁ D₂ Z : PolyList σ)
    {c : α → ℤ} (hc : Primrec c) :
    Primrec fun a => ((F a).mul C₁ ++ D₁.smul (c a)).mul C₂ ++ D₂.smul (c a) ++ Z.smul (c a) := by
  have h1 : Primrec fun a => (F a).mul C₁ ++ D₁.smul (c a) :=
    Primrec.list_append.comp (PolyList.primrec_mul hF (Primrec.const C₁))
      (PolyList.primrec_smul hc (Primrec.const D₁))
  have h2 : Primrec fun a => ((F a).mul C₁ ++ D₁.smul (c a)).mul C₂ :=
    PolyList.primrec_mul h1 (Primrec.const C₂)
  have h3 : Primrec fun a => ((F a).mul C₁ ++ D₁.smul (c a)).mul C₂ ++ D₂.smul (c a) :=
    Primrec.list_append.comp h2 (PolyList.primrec_smul hc (Primrec.const D₂))
  exact Primrec.list_append.comp h3 (PolyList.primrec_smul hc (Primrec.const Z))

/-- Each monitor costs at most two degrees beyond the common affine baseline. -/
theorem degree_monitorPoly_le {n m : ℕ} (H : ℕ) (E : Set (Setoid (Fin n))) (f : Fin n → Fin m)
    (g₁ g₂ : Setoid (Fin m) → Setoid (Fin 3)) (P : PolyList (Setoid (Fin n))) :
    (monitorPoly H E f g₁ g₂ P).degree ≤ max P.degree 1 + 4 :=
  degree_two_monitor_shape _ _ _ _ _ _ _ _ (PolyList.degree_pullback_le _ _)
    ((PolyList.degree_pullback_le _ _).trans degree_rootCovPoly_le)
    ((PolyList.degree_pullback_le _ _).trans (PolyList.degree_var _).le)
    ((PolyList.degree_pullback_le _ _).trans degree_rootCovPoly_le)
    ((PolyList.degree_pullback_le _ _).trans (PolyList.degree_var _).le)
    ((PolyList.degree_pullback_le _ _).trans (degree_lawProbPoly_le _))

/-- For every fixed layout, the monitor compiler is primitive recursive. -/
theorem primrec_monitorPoly {n m : ℕ} (H : ℕ) (E : Set (Setoid (Fin n))) (f : Fin n → Fin m)
    (g₁ g₂ : Setoid (Fin m) → Setoid (Fin 3)) : Primrec (monitorPoly H E f g₁ g₂) :=
  primrec_two_monitor_shape (PolyList.primrec_pullback _) _ _ _ _ _
    (Primrec.int_neg.comp (Primrec.int_natCast.comp
      (Primrec.nat_mul.comp (Primrec.const H) primrec_penaltyScale)))

end Percolation
