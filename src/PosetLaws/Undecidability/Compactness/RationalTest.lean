/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Rat.Arith
public import PosetLaws.Undecidability.Compactness.Statements

/-!
# Exact computations with rational vectors

Outline: GUIDE.md §7.

* The values of a rational vector `q` on a finite type are rational (`RatVec.toRatFun`), and so are
  the total variation distance of two rational vectors (`RatVec.tvDistRat`) and the largest absolute
  value of an entry (`RatVec.supAbs`); the first two are primitive recursive.
* A rational vector `q` on `ℕ` has the value `num q a / den q` at `a`, with `den q = 1` and
  `num q = 0` if its denominator is `0` (`RatVec.toFun_eq_num_div_den`). So the total variation of
  two rational vectors on the first `m` coordinates exceeds `1/(k+1)` exactly if an inequality of
  integers holds (`TVGap`, `tvGap_iff`), a primitive recursive test (`primrecPred_tvGap`).
-/

@[expose] public section

open Finset Primrec PosetLaws.Laws

namespace PosetLaws.Undecidability

/-! ### Exact values -/

section RatVec

variable {P : Type*} [DecidableEq P]

/-- The value of a rational vector at `a`, as a rational number. -/
def RatVec.toRatFun (q : RatVec P) (a : P) : ℚ :=
  ((q.1.filter fun t => t.1 = a).map fun t => (t.2 : ℚ)).sum / q.2

/-- The rational value of a rational vector is its real value. -/
theorem RatVec.cast_toRatFun (q : RatVec P) (a : P) :
    ((q.toRatFun a : ℚ) : ℝ) = q.toFun a := by
  simp [RatVec.toRatFun, RatVec.toFun, Rat.cast_list_sum, List.map_map, Function.comp_def]

/-- Summing the filtered terms is summing the terms with the indicator of `a`. -/
theorem RatVec.sum_filter_map_eq_map_ite (l : List (P × ℤ)) (a : P) :
    ((l.filter fun t => t.1 = a).map fun t => (t.2 : ℚ)).sum =
      (l.map fun t => if t.1 = a then (t.2 : ℚ) else 0).sum := by
  induction l with
  | nil => rfl
  | cons t l ih => by_cases h : t.1 = a <;> simp [h, ih]

/-- The rational value of a rational vector is primitive recursive. -/
theorem RatVec.primrec₂_toRatFun [Primcodable P] : Primrec₂ (RatVec.toRatFun (P := P)) := by
  change Primrec fun p : RatVec P × P => RatVec.toRatFun p.1 p.2
  have hcond : PrimrecPred fun x : (RatVec P × P) × (P × ℤ) => x.2.1 = x.1.2 :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec fun x : (RatVec P × P) × (P × ℤ) => ((x.2.2 : ℤ) : ℚ) :=
    Primrec.rat_intCast.comp (Primrec.snd.comp Primrec.snd)
  have hg : Primrec fun _ : (RatVec P × P) × (P × ℤ) => (0 : ℚ) := Primrec.const 0
  have hbody : Primrec fun x : (RatVec P × P) × (P × ℤ) =>
      if x.2.1 = x.1.2 then ((x.2.2 : ℤ) : ℚ) else 0 := Primrec.ite hcond hf hg
  have hlist : Primrec fun p : RatVec P × P =>
      p.1.1.map fun t => if t.1 = p.2 then ((t.2 : ℤ) : ℚ) else 0 :=
    Primrec.list_map (g := fun (p : RatVec P × P) (t : P × ℤ) =>
        if t.1 = p.2 then ((t.2 : ℤ) : ℚ) else 0)
      (Primrec.fst.comp Primrec.fst) hbody
  have hden : Primrec fun p : RatVec P × P => ((p.1.2 : ℕ) : ℚ) :=
    Primrec.rat_natCast.comp (Primrec.snd.comp Primrec.fst)
  refine (Primrec.rat_div.comp (Primrec.rat_list_sum.comp hlist) hden).of_eq fun p => ?_
  simp only [RatVec.toRatFun, RatVec.sum_filter_map_eq_map_ite]

variable [Fintype P]

/-- The total variation distance of two rational vectors, computed exactly. -/
noncomputable def RatVec.tvDistRat (q r : RatVec P) : ℚ :=
  ((Finset.univ : Finset P).toList.map fun a => |q.toRatFun a - r.toRatFun a|).sum / 2

/-- The exact total variation distance is the total variation distance of the values. -/
@[simp]
theorem RatVec.cast_tvDistRat (q r : RatVec P) :
    (q.tvDistRat r : ℝ) = tvDist q.toFun r.toFun := by
  simp only [RatVec.tvDistRat, tvDist, Finset.sum_map_toList, Rat.cast_div, Rat.cast_sum,
    Rat.cast_abs, Rat.cast_sub, RatVec.cast_toRatFun, Rat.cast_ofNat]

/-- The exact total variation distance is primitive recursive. -/
theorem RatVec.primrec₂_tvDistRat [Primcodable P] : Primrec₂ (RatVec.tvDistRat (P := P)) := by
  change Primrec fun p : RatVec P × RatVec P => RatVec.tvDistRat p.1 p.2
  have hterm : Primrec₂ fun (p : RatVec P × RatVec P) (a : P) =>
      |p.1.toRatFun a - p.2.toRatFun a| :=
    Primrec.rat_abs.comp (Primrec.rat_sub.comp
      (RatVec.primrec₂_toRatFun.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (RatVec.primrec₂_toRatFun.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (Primrec.rat_div.comp (Primrec.rat_list_sum.comp
    (Primrec.list_map (Primrec.const _) hterm)) (Primrec.const 2)).of_eq fun p => rfl

/-- The largest absolute value of an entry of a rational vector (`0` for no entries). -/
noncomputable def RatVec.supAbs (q : RatVec P) : ℚ :=
  ((Finset.univ : Finset P).toList.map fun a => |q.toRatFun a|).foldr max 0

/-- Every entry is bounded by `supAbs`. -/
theorem RatVec.abs_toFun_le_supAbs (q : RatVec P) (a : P) : |q.toFun a| ≤ q.supAbs := by
  rw [← RatVec.cast_toRatFun, ← Rat.cast_abs]
  exact Rat.cast_le.2 (List.le_max_of_le' 0 (List.mem_map.2 ⟨a, by simp, rfl⟩) le_rfl)

end RatVec

/-! ### Rational vectors on `ℕ` -/

/-- The denominator of a rational vector on `ℕ`, with `1` in place of `0`. -/
def RatVec.den (q : RatVec ℕ) : ℕ :=
  if q.2 = 0 then 1 else q.2

/-- The numerator of a rational vector on `ℕ` at `a`: the sum of its terms at `a` (`0` when the
denominator is `0`). -/
def RatVec.num (q : RatVec ℕ) (a : ℕ) : ℤ :=
  if q.2 = 0 then 0 else ((q.1.filter fun t => t.1 = a).map Prod.snd).sum

/-- The denominator is positive. -/
theorem RatVec.den_pos (q : RatVec ℕ) : 0 < q.den := by
  unfold RatVec.den
  split_ifs with hq
  · exact one_pos
  · exact Nat.pos_of_ne_zero hq

/-- A rational vector on `ℕ` has the value `num / den`. -/
theorem RatVec.toFun_eq_num_div_den (q : RatVec ℕ) (a : ℕ) :
    q.toFun a = (q.num a : ℝ) / q.den := by
  unfold RatVec.toFun RatVec.num RatVec.den
  by_cases hq : q.2 = 0
  · simp [hq]
  · simp only [hq, ↓reduceIte, Int.cast_list_sum, List.map_map, Function.comp_def]

/-- The integer test that `x` and `y` are farther than `1/(k+1)` apart in total variation on the
first `m` coordinates. -/
def TVGap (m : ℕ) (x y : RatVec ℕ) (k : ℕ) : Prop :=
  2 * (x.den : ℤ) * y.den <
    (k + 1) * ((List.range m).map fun a => |x.num a * y.den - y.num a * x.den|).sum

instance (m : ℕ) (x y : RatVec ℕ) (k : ℕ) : Decidable (TVGap m x y k) := by
  unfold TVGap
  infer_instance

/-- The integer test decides whether the total variation exceeds `1/(k+1)`. -/
theorem tvGap_iff (c : PosetCode) (h : c.IsPartialOrder) (x y : RatVec ℕ) (k : ℕ) :
    TVGap c.1 x y k ↔ 1 / ((k : ℝ) + 1) < tvDist (x.onPoset c h) (y.onPoset c h) := by
  have hdx : (0 : ℝ) < x.den := Nat.cast_pos.2 x.den_pos
  have hdy : (0 : ℝ) < y.den := Nat.cast_pos.2 y.den_pos
  have htv : tvDist (x.onPoset c h) (y.onPoset c h) =
      (∑ a ∈ range c.1, ((|x.num a * y.den - y.num a * x.den| : ℤ) : ℝ)) /
        ((x.den : ℝ) * y.den * 2) := by
    change (∑ i : Fin c.1, |x.toFun i - y.toFun i|) / 2 = _
    rw [Fin.sum_univ_eq_sum_range (fun a => |x.toFun a - y.toFun a|) c.1, ← div_div,
      sum_div (a := (x.den : ℝ) * y.den)]
    refine congrArg (· / 2) (sum_congr rfl fun a _ => ?_)
    rw [RatVec.toFun_eq_num_div_den, RatVec.toFun_eq_num_div_den,
      div_sub_div _ _ hdx.ne' hdy.ne', abs_div, abs_of_pos (mul_pos hdx hdy)]
    push_cast
    ring_nf
  rw [htv, lt_div_iff₀ (by positivity), TVGap, ← Int.cast_lt (R := ℝ), sum_eq_multiset_sum,
    range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  push_cast [List.map_map, Function.comp_def]
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
  constructor <;> intro hlt <;> linarith

/-- The denominator is primitive recursive. -/
theorem primrec_ratVec_den : Primrec RatVec.den :=
  Primrec.ite (Primrec.eq.comp (snd (α := List (ℕ × ℤ))) (const 0)) (const 1) snd

/-- The numerator is primitive recursive. -/
theorem primrec_ratVec_num : Primrec₂ RatVec.num := by
  have hR : PrimrecRel fun (t : ℕ × ℤ) (a : ℕ) => t.1 = a := Primrec.eq.comp (fst.comp fst) snd
  exact Primrec.ite (Primrec.eq.comp (snd.comp fst) (const 0)) (const (0 : ℤ))
    (int_list_sum.comp (list_map (hR.listFilter.comp (fst.comp fst) snd) (snd.comp snd).to₂))

/-- The integer test is primitive recursive. -/
theorem primrecPred_tvGap :
    PrimrecPred fun z : ((ℕ × RatVec ℕ) × RatVec ℕ) × ℕ => TVGap z.1.1.1 z.1.1.2 z.1.2 z.2 := by
  have hx : Primrec fun z : ((ℕ × RatVec ℕ) × RatVec ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have hy : Primrec fun z : ((ℕ × RatVec ℕ) × RatVec ℕ) × ℕ => z.1.2 := snd.comp fst
  have hdx := int_natCast.comp (primrec_ratVec_den.comp hx)
  have hdy := int_natCast.comp (primrec_ratVec_den.comp hy)
  -- the term at `a`, in the context `(z, a)`
  have hterm := int_abs.comp (int_sub.comp
    (int_mul.comp (primrec_ratVec_num.comp (hx.comp fst) snd) (hdy.comp fst))
    (int_mul.comp (primrec_ratVec_num.comp (hy.comp fst) snd) (hdx.comp fst)))
  exact int_lt.comp (int_mul.comp (int_mul.comp (const 2) hdx) hdy)
    (int_mul.comp (int_add.comp (int_natCast.comp snd) (const 1))
      (int_list_sum.comp (list_map (list_range.comp (fst.comp (fst.comp fst))) hterm.to₂)))

end PosetLaws.Undecidability
