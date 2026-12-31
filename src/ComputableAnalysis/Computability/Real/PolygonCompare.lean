/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Polygon
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Max

/-!
# Comparing rational polygons

A linear inequality `c ≤ a P + b Q` between two valid rational polygons holds on a rational
closed interval `J` iff it holds at finitely many rational test points: the ends of `J` and the
abscissas of `P` and `Q` inside `J`. Between consecutive test points both polygons are affine, so
the right-hand side is affine and its minimum on each piece is attained at an end. The test is
exact rational arithmetic, so the inequality on `J` is decidable, and primitive recursive in
`(P, Q, J, a, b, c)`.

## Main definitions

* `RatPolygon.testPoints P Q J`: the ends of `J` and the abscissas of `P`, `Q` inside `J`.

## Main statements

* `RatPolygon.forall_le_add_iff`: the inequality holds on `J` iff it holds at the test points.
* `RatPolygon.primrecPred_forall_le_add`: validity together with the inequality on `J` is
  primitive recursive.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (rational polygons as names of continuous
  functions; comparisons of polygons are decidable).
-/

@[expose] public section

open Set

namespace RatPolygon

/-- The points at which the values of polygons `P`, `Q` are compared on `J`: the ends of `J` and
the abscissas of `P` and `Q` that lie in `J`. -/
def testPoints (P Q : RatPolygon) (J : ℚ × ℚ) : List ℚ :=
  J.1 :: J.2 :: ((P ++ Q).map Prod.fst).filter fun x => J.1 ≤ x ∧ x ≤ J.2

/-- Membership in the test points: an end of `J`, or an abscissa of `P` or `Q` lying in `J`. -/
theorem mem_testPoints {P Q : RatPolygon} {J : ℚ × ℚ} {x : ℚ} :
    x ∈ testPoints P Q J ↔
      x = J.1 ∨ x = J.2 ∨ (∃ p ∈ P ++ Q, p.1 = x) ∧ J.1 ≤ x ∧ x ≤ J.2 := by
  simp only [testPoints, List.mem_cons, List.mem_filter, List.mem_map, decide_eq_true_eq]

/-- The test points of a nonempty interval `J` lie in `J`. -/
theorem mem_Icc_of_mem_testPoints {P Q : RatPolygon} {J : ℚ × ℚ} (hJ : J.1 ≤ J.2) {x : ℚ}
    (hx : x ∈ testPoints P Q J) : J.1 ≤ x ∧ x ≤ J.2 := by
  rcases mem_testPoints.1 hx with rfl | rfl | ⟨-, h⟩
  · exact ⟨le_rfl, hJ⟩
  · exact ⟨hJ, le_rfl⟩
  · exact h

/-- Among the elements `≤ y` of a list of rationals, if there is one, there is a largest. -/
private theorem exists_max_le_of_mem {T : List ℚ} {y : ℝ} {t₀ : ℚ} (h₀ : t₀ ∈ T)
    (hy : (t₀ : ℝ) ≤ y) :
    ∃ u ∈ T, (u : ℝ) ≤ y ∧ ∀ t ∈ T, (t : ℝ) ≤ y → t ≤ u := by
  classical
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (T.toFinset.filter fun t : ℚ => (t : ℝ) ≤ y) id
    ⟨t₀, Finset.mem_filter.2 ⟨List.mem_toFinset.2 h₀, hy⟩⟩
  rw [Finset.mem_filter, List.mem_toFinset] at hu
  exact ⟨u, hu.1, hu.2, fun t ht hty =>
    hmax t (Finset.mem_filter.2 ⟨List.mem_toFinset.2 ht, hty⟩)⟩

/-- Among the elements `≥ y` of a list of rationals, if there is one, there is a smallest. -/
private theorem exists_min_ge_of_mem {T : List ℚ} {y : ℝ} {t₀ : ℚ} (h₀ : t₀ ∈ T)
    (hy : y ≤ (t₀ : ℝ)) :
    ∃ v ∈ T, y ≤ (v : ℝ) ∧ ∀ t ∈ T, y ≤ (t : ℝ) → v ≤ t := by
  classical
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (T.toFinset.filter fun t : ℚ => y ≤ (t : ℝ)) id
    ⟨t₀, Finset.mem_filter.2 ⟨List.mem_toFinset.2 h₀, hy⟩⟩
  rw [Finset.mem_filter, List.mem_toFinset] at hv
  exact ⟨v, hv.1, hv.2, fun t ht hty =>
    hmin t (Finset.mem_filter.2 ⟨List.mem_toFinset.2 ht, hty⟩)⟩

/-- A lower bound of `A` and `B` bounds the points `A + (B - A) t`, `t ∈ [0, 1]`, between them. -/
private theorem le_add_sub_mul_of_le_of_le {c A B t : ℝ} (hA : c ≤ A) (hB : c ≤ B) (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) : c ≤ A + (B - A) * t := by
  nlinarith [mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 hA), mul_nonneg ht₀ (sub_nonneg.2 hB)]

/-- **A linear inequality between two valid polygons holds on `J` iff it holds at the test
points.** -/
theorem forall_le_add_iff {P Q : RatPolygon} (hP : P.IsValid) (hQ : Q.IsValid) {J : ℚ × ℚ}
    (hJ : J.1 ≤ J.2) (a b c : ℚ) :
    (∀ y ∈ Icc (J.1 : ℝ) J.2, (c : ℝ) ≤ a * P.eval y + b * Q.eval y) ↔
      ∀ y ∈ testPoints P Q J, c ≤ a * P.evalRat y + b * Q.evalRat y := by
  have h₁ : J.1 ∈ testPoints P Q J := List.mem_cons_self
  have h₂ : J.2 ∈ testPoints P Q J := List.mem_cons_of_mem _ List.mem_cons_self
  constructor
  · intro h y hy
    obtain ⟨hy₁, hy₂⟩ := mem_Icc_of_mem_testPoints hJ hy
    have := h y ⟨by exact_mod_cast hy₁, by exact_mod_cast hy₂⟩
    rw [← cast_evalRat, ← cast_evalRat] at this
    exact_mod_cast this
  · intro h y hy
    have hT : ∀ t ∈ testPoints P Q J, (c : ℝ) ≤ a * P.eval t + b * Q.eval t := fun t ht => by
      rw [← cast_evalRat, ← cast_evalRat]
      exact_mod_cast h t ht
    obtain ⟨u, huT, huy, humax⟩ := exists_max_le_of_mem h₁ hy.1
    obtain ⟨v, hvT, hyv, hvmin⟩ := exists_min_ge_of_mem h₂ hy.2
    rcases eq_or_lt_of_le huy with hu | hu
    · rw [← hu]
      exact hT u huT
    rcases eq_or_lt_of_le hyv with hv | hv
    · rw [hv]
      exact hT v hvT
    have huv : (u : ℝ) < v := hu.trans hv
    have hJu : J.1 ≤ u := humax J.1 h₁ hy.1
    have hvJ : v ≤ J.2 := hvmin J.2 h₂ hy.2
    have key : ∀ p ∈ P ++ Q, (p.1 : ℝ) ∉ Ioo (u : ℝ) v := by
      rintro p hp ⟨hup, hpv⟩
      have hup' : u < p.1 := by exact_mod_cast hup
      have hpv' : p.1 < v := by exact_mod_cast hpv
      have hpT : p.1 ∈ testPoints P Q J :=
        mem_testPoints.2 (Or.inr (Or.inr ⟨⟨p, hp, rfl⟩, hJu.trans hup'.le, hpv'.le.trans hvJ⟩))
      rcases le_total (p.1 : ℝ) y with hpy | hpy
      · exact absurd (humax _ hpT hpy) (not_le.2 hup')
      · exact absurd (hvmin _ hpT hpy) (not_le.2 hpv')
    have hyI : y ∈ Icc (u : ℝ) v := ⟨huy, hyv⟩
    rw [eval_eq_of_forall_notMem_Ioo hP huv (fun p hp => key p (List.mem_append_left _ hp)) hyI,
      eval_eq_of_forall_notMem_Ioo hQ huv (fun p hp => key p (List.mem_append_right _ hp)) hyI]
    have ht₀ : 0 ≤ (y - u) / (v - u) := div_nonneg (by linarith) (by linarith)
    have ht₁ : (y - u) / (v - u) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    refine (le_add_sub_mul_of_le_of_le (hT u huT) (hT v hvT) ht₀ ht₁).trans_eq ?_
    ring

/-- **Linear inequalities between valid polygons on a rational interval are decidable**, by a
primitive recursive procedure. The data are `((P, Q), J, a, b, c)`, and the inequality is
`c ≤ a P(y) + b Q(y)` for `y ∈ J`. -/
theorem primrecPred_forall_le_add :
    PrimrecPred fun x : (RatPolygon × RatPolygon) × (ℚ × ℚ) × ℚ × ℚ × ℚ =>
      x.1.1.IsValid ∧ x.1.2.IsValid ∧
        ∀ y ∈ Icc (x.2.1.1 : ℝ) x.2.1.2,
          (x.2.2.2.2 : ℝ) ≤ x.2.2.1 * x.1.1.eval y + x.2.2.2.1 * x.1.2.eval y := by
  have hR : PrimrecRel fun (t : ℚ) (x : (RatPolygon × RatPolygon) × (ℚ × ℚ) × ℚ × ℚ × ℚ) =>
      x.2.2.2.2 ≤ x.2.2.1 * x.1.1.evalRat t + x.2.2.2.1 * x.1.2.evalRat t :=
    have h₃ : Primrec fun p : ℚ × (RatPolygon × RatPolygon) × (ℚ × ℚ) × ℚ × ℚ × ℚ =>
        p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    Primrec.rat_le.comp (Primrec.snd.comp (Primrec.snd.comp h₃))
      (Primrec.rat_add.comp
        (Primrec.rat_mul.comp (Primrec.fst.comp h₃)
          (primrec₂_evalRat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst))
        (Primrec.rat_mul.comp (Primrec.fst.comp (Primrec.snd.comp h₃))
          (primrec₂_evalRat.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)))
  have hIcc : PrimrecRel fun (t : ℚ) (J : ℚ × ℚ) => J.1 ≤ t ∧ t ≤ J.2 :=
    PrimrecPred.and (Primrec.rat_le.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.rat_le.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  have hT : Primrec fun x : (RatPolygon × RatPolygon) × (ℚ × ℚ) × ℚ × ℚ × ℚ =>
      testPoints x.1.1 x.1.2 x.2.1 :=
    Primrec.list_cons.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        ((PrimrecRel.listFilter hIcc).comp
          (Primrec.list_map (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd)))
  refine (PrimrecPred.and (primrecPred_isValid.comp (Primrec.fst.comp Primrec.fst))
    (PrimrecPred.and (primrecPred_isValid.comp (Primrec.snd.comp Primrec.fst))
      (PrimrecPred.or
        (Primrec.rat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        ((PrimrecRel.forall_mem_list hR).comp hT Primrec.id)))).of_eq ?_
  rintro ⟨⟨P, Q⟩, ⟨J₁, J₂⟩, a, b, c⟩
  refine and_congr_right fun hP => and_congr_right fun hQ => ?_
  rcases lt_or_ge J₂ J₁ with hJ | hJ
  · refine iff_of_true (Or.inl hJ) fun y hy => absurd (hy.1.trans hy.2) (not_le.2 ?_)
    exact_mod_cast hJ
  · rw [forall_le_add_iff (J := (J₁, J₂)) hP hQ hJ, or_iff_right (not_lt.2 hJ)]
    exact Iff.rfl

end RatPolygon
