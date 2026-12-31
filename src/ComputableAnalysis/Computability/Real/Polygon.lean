/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
public import ComputableAnalysis.Computability.Rat.Arith
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rational polygons

A *rational polygon* is a finite list of vertices `(xᵢ, yᵢ)` with rational coordinates. It is
*valid* when it has at least one vertex and the abscissas strictly increase. Its value
(`RatPolygon.eval`) is the continuous piecewise linear function through the vertices: linear
interpolation between consecutive vertices, and constant (equal to the first or last ordinate)
outside the range of the abscissas.

Rational polygons are the finite data by which continuous real functions on compact intervals are
represented in computable analysis (the Cauchy representation of `C[a, b]` by sequences of
rational polygons).

## Main definitions

* `RatPolygon`: lists of rational vertices.
* `RatPolygon.IsValid`: at least one vertex, strictly increasing abscissas.
* `RatPolygon.eval`: the piecewise linear interpolation through the vertices, constant outside
  their range.
* `RatPolygon.evalRat`: the value at a rational point, computed in `ℚ`.
* `RatPolygon.lipschitzBound`: a natural-number bound on the slopes.

## Main statements

* `RatPolygon.cast_evalRat`, `RatPolygon.primrec₂_evalRat`, `RatPolygon.primrecPred_isValid`,
  `RatPolygon.primrec_lipschitzBound`: rational evaluation, validity and the slope bound are
  primitive recursive.
* `RatPolygon.abs_eval_sub_eval_le`, `RatPolygon.lipschitzWith_eval`,
  `RatPolygon.continuous_eval`: a valid polygon is Lipschitz with constant `lipschitzBound`,
  hence continuous.
* `RatPolygon.eval_eq_of_forall_notMem_Ioo`: a valid polygon is affine between consecutive
  abscissas.

## References

* K. Weihrauch, *Computable Analysis*, Springer, 2000 (the representation of `C[0, 1]` by rational
  polygons).
-/

@[expose] public section

/-- A rational polygon, given by its list of vertices `(xᵢ, yᵢ)`. -/
abbrev RatPolygon : Type :=
  List (ℚ × ℚ)

namespace RatPolygon

/-- A polygon is valid when it has at least one vertex and its abscissas strictly increase. -/
def IsValid (P : RatPolygon) : Prop :=
  P ≠ [] ∧ P.Pairwise fun u v => u.1 < v.1

/-- The value at `x` of the polygon `P`: on a valid polygon, linear interpolation between
consecutive vertices, the first ordinate left of the first vertex and the last ordinate right of
the last vertex. The empty polygon has the value `0`. -/
noncomputable def eval : RatPolygon → ℝ → ℝ
  | [], _ => 0
  | [(_, y)], _ => y
  | (x₀, y₀) :: (x₁, y₁) :: P, x =>
    if x ≤ x₀ then y₀
    else if x ≤ x₁ then y₀ + (y₁ - y₀) * ((x - x₀) / (x₁ - x₀))
    else eval ((x₁, y₁) :: P) x

/-- The empty polygon has the value `0`. -/
@[simp]
theorem eval_nil (x : ℝ) : eval [] x = 0 :=
  rfl

/-- A polygon with one vertex is constant. -/
@[simp]
theorem eval_singleton (u : ℚ × ℚ) (x : ℝ) : eval [u] x = u.2 :=
  rfl

/-- The value of a polygon with at least two vertices: the first segment, or the rest. -/
theorem eval_cons_cons (u v : ℚ × ℚ) (P : RatPolygon) (x : ℝ) :
    eval (u :: v :: P) x =
      if x ≤ u.1 then (u.2 : ℝ)
      else if x ≤ v.1 then u.2 + (v.2 - u.2) * ((x - u.1) / (v.1 - u.1))
      else eval (v :: P) x :=
  rfl

end RatPolygon

open Set

namespace RatPolygon

/-- The value of a polygon at a rational point, computed in `ℚ` (the same recursion as
`RatPolygon.eval`). -/
def evalRat : RatPolygon → ℚ → ℚ
  | [], _ => 0
  | [(_, y)], _ => y
  | (x₀, y₀) :: (x₁, y₁) :: P, x =>
    if x ≤ x₀ then y₀
    else if x ≤ x₁ then y₀ + (y₁ - y₀) * ((x - x₀) / (x₁ - x₀))
    else evalRat ((x₁, y₁) :: P) x

/-- The empty polygon has the rational value `0`. -/
@[simp]
theorem evalRat_nil (x : ℚ) : evalRat [] x = 0 :=
  rfl

/-- A polygon with one vertex has the constant rational value of its ordinate. -/
@[simp]
theorem evalRat_singleton (u : ℚ × ℚ) (x : ℚ) : evalRat [u] x = u.2 :=
  rfl

/-- The rational value of a polygon with at least two vertices: the first segment, or the rest. -/
theorem evalRat_cons_cons (u v : ℚ × ℚ) (P : RatPolygon) (x : ℚ) :
    evalRat (u :: v :: P) x =
      if x ≤ u.1 then u.2
      else if x ≤ v.1 then u.2 + (v.2 - u.2) * ((x - u.1) / (v.1 - u.1))
      else evalRat (v :: P) x :=
  rfl

/-- At rational points the real value of a polygon is its rational value. -/
@[simp, norm_cast]
theorem cast_evalRat (P : RatPolygon) (x : ℚ) : ((P.evalRat x : ℚ) : ℝ) = P.eval x := by
  induction P with
  | nil => simp
  | cons u P ih =>
    cases P with
    | nil => simp
    | cons v P =>
      rw [evalRat_cons_cons, eval_cons_cons]
      simp only [Rat.cast_le]
      split_ifs
      · simp
      · push_cast
        rfl
      · exact ih

/-- The inner step of the recursion of `evalRat`: the value on the segment from the head `u` to
the next vertex `v`, or the value `IH` of the tail beyond `v`. -/
private theorem primrec_evalRat_inner :
    Primrec₂ fun (z : (RatPolygon × ℚ) × (ℚ × ℚ) × List (ℚ × ℚ) × ℚ)
      (bl : (ℚ × ℚ) × List (ℚ × ℚ)) =>
      if z.1.2 ≤ bl.1.1 then z.2.1.2 + (bl.1.2 - z.2.1.2) *
        ((z.1.2 - z.2.1.1) / (bl.1.1 - z.2.1.1)) else z.2.2.2 := by
  unfold Primrec₂
  exact Primrec.ite
    (PrimrecRel.comp Primrec.rat_le (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.rat_add.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.rat_mul.comp
        (Primrec.rat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.rat_div.comp
          (Primrec.rat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.rat_sub.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

/-- One step of the recursion of `evalRat`, as a primitive recursive function of the point and of
the head of the polygon with the value of its tail. -/
private theorem primrec_evalRat_step :
    Primrec₂ fun (a : RatPolygon × ℚ) (w : (ℚ × ℚ) × List (ℚ × ℚ) × ℚ) =>
      if a.2 ≤ w.1.1 then w.1.2 else
        List.casesOn w.2.1 w.1.2 fun v _ =>
          if a.2 ≤ v.1 then w.1.2 + (v.2 - w.1.2) * ((a.2 - w.1.1) / (v.1 - w.1.1))
          else w.2.2 := by
  unfold Primrec₂
  exact Primrec.ite
    (PrimrecRel.comp Primrec.rat_le (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) primrec_evalRat_inner)

/-- The value of `evalRat` as the recursion of `primrec_evalRat_step`. -/
private theorem evalRat_eq_recOn (L : RatPolygon) (x : ℚ) :
    List.recOn (motive := fun _ => ℚ) L 0
      (fun b l IH => if x ≤ b.1 then b.2 else List.casesOn l b.2 fun v _ =>
        if x ≤ v.1 then b.2 + (v.2 - b.2) * ((x - b.1) / (v.1 - b.1)) else IH) = evalRat L x := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil =>
      change (if x ≤ b.1 then b.2 else b.2) = evalRat [b] x
      split_ifs <;> simp
    | cons v l' =>
      rw [evalRat_cons_cons, ← ih]

/-- Rational evaluation of polygons is primitive recursive. -/
theorem primrec₂_evalRat : Primrec₂ evalRat := by
  unfold Primrec₂
  exact (Primrec.list_rec Primrec.fst (Primrec.const 0) primrec_evalRat_step).of_eq
    fun p => evalRat_eq_recOn p.1 p.2

/-- Validity of polygons is primitive recursive. -/
theorem primrecPred_isValid : PrimrecPred IsValid := by
  -- the abscissas of consecutive vertices strictly increase
  have hR : PrimrecRel fun (v u : ℚ × ℚ) => u.1 < v.1 :=
    Primrec.rat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have hall : PrimrecPred fun q : RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × Bool) =>
      ∀ v ∈ q.2.2.1, q.2.1.1 < v.1 :=
    PrimrecRel.comp (PrimrecRel.forall_mem_list hR)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  have hallD : Primrec fun q : RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × Bool) =>
      decide (∀ v ∈ q.2.2.1, q.2.1.1 < v.1) :=
    hall.decide.of_eq fun q => decide_eq_decide.mpr Iff.rfl
  have hstep : Primrec₂ fun (_ : RatPolygon) (w : (ℚ × ℚ) × List (ℚ × ℚ) × Bool) =>
      decide (∀ v ∈ w.2.1, w.1.1 < v.1) && w.2.2 := by
    unfold Primrec₂
    exact Primrec.and.comp hallD (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec fun P : RatPolygon => List.recOn (motive := fun _ => Bool) P true
      (fun u l IH => decide (∀ v ∈ l, u.1 < v.1) && IH) :=
    Primrec.list_rec Primrec.id (Primrec.const true) hstep
  have hne : PrimrecPred fun P : RatPolygon => P ≠ [] :=
    (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const [])).not
  have hpw : PrimrecPred fun P : RatPolygon => List.recOn (motive := fun _ => Bool) P true
      (fun u l IH => decide (∀ v ∈ l, u.1 < v.1) && IH) = true :=
    PrimrecRel.comp Primrec.eq hfold (Primrec.const true)
  have hclosed : ∀ L : RatPolygon, List.recOn (motive := fun _ => Bool) L true
      (fun u l IH => decide (∀ v ∈ l, u.1 < v.1) && IH) = true ↔
        L.Pairwise fun u v => u.1 < v.1 := by
    intro L
    induction L with
    | nil => exact ⟨fun _ => List.Pairwise.nil, fun _ => rfl⟩
    | cons u l ih =>
      change (decide (∀ v ∈ l, u.1 < v.1) && List.recOn (motive := fun _ => Bool) l true
        (fun u l IH => decide (∀ v ∈ l, u.1 < v.1) && IH)) = true ↔ _
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons]
  refine (hne.and hpw).of_eq fun P => ?_
  rw [hclosed P]
  exact Iff.rfl

/-- A bound on the slopes of a polygon: the sum over its segments of the ceilings of the absolute
slopes. -/
def lipschitzBound : RatPolygon → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: P => ⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ + lipschitzBound (v :: P)

/-- An affine function with a clamped argument varies by at most `|s|` times the distance. -/
private theorem abs_sub_affine_max_le (c0 c1 s a b : ℝ) :
    |(c0 + s * (max a c1 - c1)) - (c0 + s * (max b c1 - c1))| ≤ |s| * |a - b| := by
  rw [show (c0 + s * (max a c1 - c1)) - (c0 + s * (max b c1 - c1)) =
    s * (max a c1 - max b c1) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs a b c1) (abs_nonneg s)

/-- The absolute slope of a segment is at most the ceiling of its rational absolute slope. -/
private theorem abs_slope_le_ceil_nat {u v : ℚ × ℚ} (huv : u.1 < v.1) :
    |((v.2 : ℝ) - u.2) / ((v.1 : ℝ) - u.1)| ≤ ((⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < (v.1 : ℝ) - u.1 := by
    have : (0 : ℚ) < v.1 - u.1 := sub_pos.2 huv
    exact_mod_cast this
  have hq : ((|v.2 - u.2| / (v.1 - u.1) : ℚ) : ℝ) ≤
      ((⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_ceil (|v.2 - u.2| / (v.1 - u.1))
  have heq : |((v.2 : ℝ) - u.2) / ((v.1 : ℝ) - u.1)| =
      ((|v.2 - u.2| / (v.1 - u.1) : ℚ) : ℝ) := by
    push_cast
    rw [abs_div, abs_of_pos hpos]
  rw [heq]
  exact hq

/-- Gluing: a function that is `K`-Lipschitz on both sides of `a` is `K`-Lipschitz. -/
private theorem abs_sub_le_mul_of_Iic_of_Ici {f : ℝ → ℝ} {K a : ℝ}
    (hL : ∀ x y, x ≤ a → y ≤ a → |f x - f y| ≤ K * |x - y|)
    (hR : ∀ x y, a ≤ x → a ≤ y → |f x - f y| ≤ K * |x - y|) (x y : ℝ) :
    |f x - f y| ≤ K * |x - y| := by
  have mixed : ∀ x y, x ≤ a → a ≤ y → |f x - f y| ≤ K * |x - y| := by
    intro x y hxa hay
    calc |f x - f y| ≤ |f x - f a| + |f a - f y| := abs_sub_le _ _ _
      _ ≤ K * |x - a| + K * |a - y| := add_le_add (hL x a hxa le_rfl) (hR a y le_rfl hay)
      _ = K * |x - y| := by
        rw [abs_of_nonpos (by linarith : x - a ≤ 0), abs_of_nonpos (by linarith : a - y ≤ 0),
          abs_of_nonpos (by linarith : x - y ≤ 0)]
        ring
  rcases le_total x a with hxa | hxa <;> rcases le_total y a with hya | hya
  · exact hL x y hxa hya
  · exact mixed x y hxa hya
  · rw [abs_sub_comm (f x), abs_sub_comm x]
    exact mixed y x hya hxa
  · exact hR x y hxa hya

/-- The value of a polygon at `x ≤ v.1` is the ordinate of its head `v`. -/
private theorem eval_cons_of_le_fst (v : ℚ × ℚ) (Q : RatPolygon) {x : ℝ}
    (hx : x ≤ v.1) :
    eval (v :: Q) x = v.2 := by
  cases Q with
  | nil => rfl
  | cons w Q => rw [eval_cons_cons, ite_eq_left hx]

/-- On the first segment, left of its right end, the value is affine with the slope of the
segment (clamped to the left end). -/
private theorem eval_cons_cons_of_le_vertex (u v : ℚ × ℚ) (Q : RatPolygon) {x : ℝ}
    (hx : x ≤ v.1) :
    eval (u :: v :: Q) x =
      u.2 + ((v.2 : ℝ) - u.2) / ((v.1 : ℝ) - u.1) * (max x u.1 - u.1) := by
  rw [eval_cons_cons]
  by_cases h : x ≤ (u.1 : ℝ)
  · rw [ite_eq_left h, max_eq_right h]
    ring
  · rw [ite_eq_right h, ite_eq_left hx, max_eq_left (not_le.1 h).le]
    ring

/-- Right of the second vertex the polygon agrees with its tail. -/
private theorem eval_cons_cons_of_ge_vertex (u v : ℚ × ℚ) (Q : RatPolygon) {x : ℝ}
    (hx : (v.1 : ℝ) ≤ x) (huv : u.1 < v.1) :
    eval (u :: v :: Q) x = eval (v :: Q) x := by
  have huv' : (u.1 : ℝ) < v.1 := by exact_mod_cast huv
  rw [eval_cons_cons, ite_eq_right (not_le.2 (lt_of_lt_of_le huv' hx))]
  by_cases h : x ≤ (v.1 : ℝ)
  · rw [ite_eq_left h, eval_cons_of_le_fst v Q h, le_antisymm h hx,
      div_self (sub_pos.2 huv').ne', mul_one]
    ring
  · rw [ite_eq_right h]

/-- A polygon with strictly increasing abscissas is Lipschitz with constant `lipschitzBound`, in
the form of the inequality for all points (induction on the vertices, gluing at the second
vertex). -/
private theorem abs_eval_sub_eval_le_of_pairwise :
    ∀ P : RatPolygon, P.Pairwise (fun u v => u.1 < v.1) → ∀ x y : ℝ,
      |eval P x - eval P y| ≤ (lipschitzBound P : ℝ) * |x - y|
  | [], _ => by
    intro x y
    simp [lipschitzBound]
  | [u], _ => by
    intro x y
    simp [lipschitzBound]
  | u :: v :: Q, hP => by
    have huv : u.1 < v.1 := (List.pairwise_cons.1 hP).1 v (by simp)
    have hQ : (v :: Q).Pairwise (fun u v : ℚ × ℚ => u.1 < v.1) := (List.pairwise_cons.1 hP).2
    have IH := abs_eval_sub_eval_le_of_pairwise (v :: Q) hQ
    have hK : ((lipschitzBound (u :: v :: Q) : ℕ) : ℝ) =
        ((⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ : ℕ) : ℝ) + ((lipschitzBound (v :: Q) : ℕ) : ℝ) := by
      rw [show lipschitzBound (u :: v :: Q) =
        ⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ + lipschitzBound (v :: Q) from rfl, Nat.cast_add]
    have hL : ∀ x y : ℝ, x ≤ (v.1 : ℝ) → y ≤ (v.1 : ℝ) →
        |eval (u :: v :: Q) x - eval (u :: v :: Q) y| ≤
          (lipschitzBound (u :: v :: Q) : ℝ) * |x - y| := by
      intro x y hx hy
      rw [eval_cons_cons_of_le_vertex u v Q hx, eval_cons_cons_of_le_vertex u v Q hy]
      refine le_trans (abs_sub_affine_max_le _ _ _ _ _) ?_
      have hs : |((v.2 : ℝ) - u.2) / ((v.1 : ℝ) - u.1)| ≤
          (lipschitzBound (u :: v :: Q) : ℝ) := by
        rw [hK]
        exact (abs_slope_le_ceil_nat huv).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    have hR : ∀ x y : ℝ, (v.1 : ℝ) ≤ x → (v.1 : ℝ) ≤ y →
        |eval (u :: v :: Q) x - eval (u :: v :: Q) y| ≤
          (lipschitzBound (u :: v :: Q) : ℝ) * |x - y| := by
      intro x y hx hy
      rw [eval_cons_cons_of_ge_vertex u v Q hx huv, eval_cons_cons_of_ge_vertex u v Q hy huv]
      refine le_trans (IH x y) (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      rw [hK]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact abs_sub_le_mul_of_Iic_of_Ici hL hR

/-- A valid polygon moves by at most `lipschitzBound` times the distance of the points. -/
theorem abs_eval_sub_eval_le {P : RatPolygon} (hP : P.IsValid) (x y : ℝ) :
    |P.eval x - P.eval y| ≤ P.lipschitzBound * |x - y| :=
  abs_eval_sub_eval_le_of_pairwise P hP.2 x y

/-- A valid polygon is Lipschitz with constant `lipschitzBound`. -/
theorem lipschitzWith_eval {P : RatPolygon} (hP : P.IsValid) :
    LipschitzWith P.lipschitzBound P.eval :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_natCast]
    exact abs_eval_sub_eval_le hP x y

/-- A valid polygon is continuous. -/
theorem continuous_eval {P : RatPolygon} (hP : P.IsValid) : Continuous P.eval :=
  (lipschitzWith_eval hP).continuous

/-- The ceiling of a slope, as a natural number. -/
private theorem primrec_ceil_slope :
    Primrec fun p : (ℚ × ℚ) × (ℚ × ℚ) => ⌈|p.2.2 - p.1.2| / (p.2.1 - p.1.1)⌉₊ := by
  have h1 : Primrec fun p : (ℚ × ℚ) × (ℚ × ℚ) => |p.2.2 - p.1.2| / (p.2.1 - p.1.1) :=
    Primrec.rat_div.comp
      (Primrec.rat_abs.comp (Primrec.rat_sub.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
      (Primrec.rat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact (Primrec.int_toNat.comp (Primrec.rat_ceil.comp h1)).of_eq fun p => Int.ceil_toNat _

/-- The ceiling of the slope from `u a` to `v a`, as a natural number, along a primitive recursive
family of vertices. -/
private theorem primrec_ceil_slope_comp {α : Type} [Primcodable α] {u v : α → ℚ × ℚ}
    (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => ⌈|(v a).2 - (u a).2| / ((v a).1 - (u a).1)⌉₊ := by
  have h := primrec_ceil_slope.comp (Primrec.pair hu hv)
  exact h

/-- One step of the slope bound: the ceiling of the slope from the head `u` to the next vertex `v`,
plus the bound of the tail. -/
private theorem primrec_lipschitzBound_step :
    Primrec₂ fun (a : RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × ℕ))
      (bl : (ℚ × ℚ) × List (ℚ × ℚ)) =>
      ⌈|bl.1.2 - a.2.1.2| / (bl.1.1 - a.2.1.1)⌉₊ + a.2.2.2 := by
  unfold Primrec₂
  have hu : Primrec fun p : (RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × ℕ)) ×
      ((ℚ × ℚ) × List (ℚ × ℚ)) => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec fun p : (RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × ℕ)) ×
      ((ℚ × ℚ) × List (ℚ × ℚ)) => p.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hIH : Primrec fun p : (RatPolygon × ((ℚ × ℚ) × List (ℚ × ℚ) × ℕ)) ×
      ((ℚ × ℚ) × List (ℚ × ℚ)) => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  exact Primrec.nat_add.comp (primrec_ceil_slope_comp hu hv) hIH

/-- The step of the slope bound: it reads the head `v` of the tail. -/
private theorem primrec_lipschitzBound_cases :
    Primrec₂ fun (_ : RatPolygon) (w : (ℚ × ℚ) × List (ℚ × ℚ) × ℕ) =>
      List.casesOn (motive := fun _ => ℕ) w.2.1 0 fun v _ =>
        ⌈|v.2 - w.1.2| / (v.1 - w.1.1)⌉₊ + w.2.2 := by
  unfold Primrec₂
  exact Primrec.list_casesOn (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const 0) primrec_lipschitzBound_step

/-- The slope bound of polygons as the recursion of `primrec_lipschitzBound_cases`. -/
private theorem lipschitzBound_eq_recOn (L : RatPolygon) :
    List.recOn (motive := fun _ => ℕ) L 0
      (fun b l IH => List.casesOn l 0 fun v _ => ⌈|v.2 - b.2| / (v.1 - b.1)⌉₊ + IH) =
        lipschitzBound L := by
  induction L with
  | nil => rfl
  | cons u l ih =>
    cases l with
    | nil => rfl
    | cons v l' =>
      have e : lipschitzBound (u :: v :: l') =
          ⌈|v.2 - u.2| / (v.1 - u.1)⌉₊ + lipschitzBound (v :: l') := rfl
      rw [e, ← ih]

/-- The slope bound of polygons is primitive recursive. -/
theorem primrec_lipschitzBound : Primrec lipschitzBound :=
  (Primrec.list_rec Primrec.id (Primrec.const 0) primrec_lipschitzBound_cases).of_eq
    fun P => lipschitzBound_eq_recOn P

/-- Left of the first vertex the polygon is the ordinate of the first vertex. -/
private theorem eval_cons_cons_of_le_head (u v : ℚ × ℚ) (Q : RatPolygon) {x : ℝ}
    (hx : x ≤ u.1) : eval (u :: v :: Q) x = u.2 := by
  rw [eval_cons_cons, ite_eq_left hx]

/-- Between the first and second vertex the polygon is the linear interpolation. -/
private theorem eval_cons_cons_of_mem_Icc (u v : ℚ × ℚ) (Q : RatPolygon) {t : ℝ}
    (h0 : (u.1 : ℝ) ≤ t) (h1 : t ≤ (v.1 : ℝ)) :
    eval (u :: v :: Q) t = u.2 + ((v.2 : ℝ) - u.2) * ((t - u.1) / ((v.1 : ℝ) - u.1)) := by
  rw [eval_cons_cons]
  by_cases h : t ≤ (u.1 : ℝ)
  · rw [ite_eq_left h, le_antisymm h h0]
    ring
  · rw [ite_eq_right h, ite_eq_left h1]

/-- **A valid polygon is affine between consecutive abscissas**, in the form for lists: on `[u, v]`,
if no abscissa of `P` lies in `(u, v)`, the value at `x` interpolates the values at `u` and `v`. -/
private theorem eval_eq_of_pairwise_of_forall_notMem_Ioo :
    ∀ P : RatPolygon, P.Pairwise (fun u v => u.1 < v.1) →
      ∀ (u v x : ℝ), u < v → (∀ p ∈ P, (p.1 : ℝ) ∉ Ioo u v) → x ∈ Icc u v →
        eval P x = eval P u + (eval P v - eval P u) * ((x - u) / (v - u))
  | [], _, u, v, x, _, _, _ => by simp
  | [p], _, u, v, x, _, _, _ => by simp
  | p0 :: p1 :: Q, hP, u, v, x, huv, hPuv, hx => by
    have h01 : p0.1 < p1.1 := (List.pairwise_cons.1 hP).1 p1 (by simp)
    have hQ : (p1 :: Q).Pairwise (fun u v : ℚ × ℚ => u.1 < v.1) := (List.pairwise_cons.1 hP).2
    have hPtail : ∀ p ∈ p1 :: Q, (p.1 : ℝ) ∉ Ioo u v :=
      fun p hp => hPuv p (List.mem_cons_of_mem _ hp)
    have h0 : (p0.1 : ℝ) ∉ Ioo u v := hPuv p0 (by simp)
    have h1 : (p1.1 : ℝ) ∉ Ioo u v := hPuv p1 (by simp)
    have hx01 : (p0.1 : ℝ) < p1.1 := by exact_mod_cast h01
    by_cases ha : (v : ℝ) ≤ p0.1
    · -- the whole segment `[u, v]` lies left of the first vertex
      rw [eval_cons_cons_of_le_head p0 p1 Q (huv.le.trans ha),
        eval_cons_cons_of_le_head p0 p1 Q ha, eval_cons_cons_of_le_head p0 p1 Q (hx.2.trans ha)]
      ring
    by_cases hb : (p1.1 : ℝ) ≤ u
    · -- the whole segment `[u, v]` lies right of the second vertex
      rw [eval_cons_cons_of_ge_vertex p0 p1 Q (hb.trans hx.1) h01,
        eval_cons_cons_of_ge_vertex p0 p1 Q (hb.trans huv.le) h01,
        eval_cons_cons_of_ge_vertex p0 p1 Q hb h01]
      exact eval_eq_of_pairwise_of_forall_notMem_Ioo (p1 :: Q) hQ u v x huv hPtail hx
    · -- the segment `[u, v]` lies inside the segment of the first two vertices
      have hx0 : (p0.1 : ℝ) ≤ u := by
        by_contra hc
        push Not at hc
        exact h0 ⟨hc, not_le.1 ha⟩
      have hx1 : (v : ℝ) ≤ p1.1 := by
        by_contra hc
        push Not at hc
        exact h1 ⟨not_le.1 hb, hc⟩
      rw [eval_cons_cons_of_mem_Icc p0 p1 Q hx0 (huv.le.trans hx1),
        eval_cons_cons_of_mem_Icc p0 p1 Q (not_le.1 ha).le hx1,
        eval_cons_cons_of_mem_Icc p0 p1 Q (hx0.trans hx.1) (hx.2.trans hx1)]
      have hd1 : (v : ℝ) - u ≠ 0 := (sub_pos.2 huv).ne'
      have hd2 : (p1.1 : ℝ) - p0.1 ≠ 0 := (sub_pos.2 hx01).ne'
      field_simp
      ring

/-- **A valid polygon is affine between consecutive abscissas**: on `[u, v]`, if no abscissa of
`P` lies in `(u, v)`, the value at `x` interpolates the values at `u` and `v`. -/
theorem eval_eq_of_forall_notMem_Ioo {P : RatPolygon} (hP : P.IsValid) {u v x : ℝ} (huv : u < v)
    (hPuv : ∀ p ∈ P, (p.1 : ℝ) ∉ Ioo u v) (hx : x ∈ Icc u v) :
    P.eval x = P.eval u + (P.eval v - P.eval u) * ((x - u) / (v - u)) :=
  eval_eq_of_pairwise_of_forall_notMem_Ioo P hP.2 u v x huv hPuv hx

end RatPolygon
