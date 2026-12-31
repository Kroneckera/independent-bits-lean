/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.RE
public import PosetLaws.Undecidability.Compactness.Enumeration
public import PosetLaws.Undecidability.Moments.Bounded
public import PosetLaws.Undecidability.Moments.Scaling

/-!
# Invalid moment polynomials are computably enumerable

GUIDE.md §10 (`MomentViolationRE`): for every `n` the integer moment polynomials invalid
on `M_n` form a computably enumerable set.

Route: every point of `M_n` is a rescaling by a positive integer `L` of a point of
`C_n = J F(B_n)` (`exists_bounded_scale_of_mem_momentSet`,
`exists_upperMass_eq_of_mem_boundedMomentSet`), and conversely; so `P` is invalid iff for some
`L` some law `ν` in the closure of the finite image laws on `Cube n` makes
`P(L^{|S|} (J ν)_S)` negative (`not_valid_momentSet_iff`), an open condition on `ν`. At the
empirical law of a nonempty list `t` of points of `Cube n`, `(J ν)_S` is the number of entries
above `S` divided by the length, and after clearing the denominators the sign is the sign of an
integer computed primitive recursively from `(P, L, t)` (`ViolatesAt`,
`violatesAt_iff_eval_neg`). The enumeration of §6.10
(`rePred_exists_mem_closure_finiteImageLaws`) and dovetailing over `L` conclude.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset

variable {n : ℕ}

/-- The rescaling `S ↦ L^{|S|} (J ν)_S` of the upper mass of a law. -/
def scaledUpperMass (L : ℕ) (ν : Cube n → ℝ) (S : Cube n) : ℝ :=
  (∏ i, if S i then (L : ℝ) else 1) * Cube.upperMass ν S

theorem isOpen_eval_scaledUpperMass_neg (P : MomentPoly n) (L : ℕ) :
    IsOpen {ν : Cube n → ℝ | P.eval (scaledUpperMass L ν) < 0} := by
  have hc : Continuous (scaledUpperMass (n := n) L) := continuous_pi fun S =>
    continuous_const.mul (continuous_finsetSum _ fun v _ => by
      split_ifs
      · exact continuous_apply v
      · exact continuous_const)
  exact isOpen_lt (P.continuous_eval.comp hc) continuous_const

/-- A polynomial is invalid on `M_n` iff some rescaled upper mass of a law in the closure of the
finite image laws makes it negative. -/
theorem not_valid_momentSet_iff (P : MomentPoly n) :
    ¬P.Valid (momentSet n) ↔
      ∃ L : ℕ, ∃ ν ∈ closure (finiteImageLaws (Cube n)), P.eval (scaledUpperMass L ν) < 0 := by
  simp only [PolyList.Valid, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨k, hk, hlt⟩
    obtain ⟨L, -, k', hk', rfl⟩ := exists_bounded_scale_of_mem_momentSet hk
    obtain ⟨ν, hν, rfl⟩ := exists_upperMass_eq_of_mem_boundedMomentSet hk'
    exact ⟨L, ν, subset_closure hν, hlt⟩
  · rintro ⟨L, ν, hν, hlt⟩
    obtain ⟨ν', hν'U, hν'⟩ := mem_closure_iff.1 hν _ (isOpen_eval_scaledUpperMass_neg P L) hlt
    exact ⟨_, scale_mem_momentSet (indicatorMomentSet_subset_boundedMomentSet
      (upperMass_mem_indicatorMomentSet hν')) (Nat.cast_nonneg L), hν'U⟩

/-- The number of entries of `t` above `S`, scaled by `L^{|S|}`. -/
def scaledCount (L : ℕ) (t : List (Cube n)) (S : Cube n) : ℤ :=
  ((∏ i, if S i then L else 1) * t.countP fun v => decide (S ≤ v) : ℕ)

/-- The number of factors of `P`, summed over its monomials: a common bound for their degrees. -/
def factorCount (P : MomentPoly n) : ℕ :=
  (P.map fun m => m.2.length).sum

/-- The integer test: the value of `P` at the scaled counts of `t`, with the denominators
`|t|^{deg}` cleared, is negative. -/
def ViolatesAt (P : MomentPoly n) (L : ℕ) (t : List (Cube n)) : Prop :=
  (P.map fun m => m.1 * (m.2.map (scaledCount L t)).prod *
    (t.length : ℤ) ^ (factorCount P - m.2.length)).sum < 0

/-- The counts of the entries above `S`, summed over the cube, are the number of entries above
`S`. -/
theorem sum_ite_count_eq_countP (t : List (Cube n)) (S : Cube n) :
    ∑ v, (if S ≤ v then (t.count v : ℝ) else 0) =
      ((t.countP fun v => decide (S ≤ v) : ℕ) : ℝ) := by
  induction t with
  | nil => simp
  | cons x t ih =>
    have h : ∀ v : Cube n, (if S ≤ v then (((x :: t).count v : ℕ) : ℝ) else 0) =
        (if S ≤ v then (t.count v : ℝ) else 0) +
          if x = v then (if S ≤ x then 1 else 0) else 0 := by
      intro v
      by_cases hxv : x = v
      · subst hxv
        by_cases hS : S ≤ x <;> simp [hS]
      · simp [hxv]
    by_cases hS : S ≤ x <;> simp [h, Finset.sum_add_distrib, ih, hS]

/-- The upper mass of the empirical law is the fraction of entries above `S`. -/
theorem upperMass_empiricalLaw (t : List (Cube n)) (S : Cube n) :
    Cube.upperMass (empiricalLaw t) S =
      ((t.countP fun v => decide (S ≤ v) : ℕ) : ℝ) / t.length := by
  unfold Cube.upperMass empiricalLaw
  rw [← sum_ite_count_eq_countP, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- The scaled upper mass of the empirical law, times the length, is the scaled count. -/
theorem scaledUpperMass_empiricalLaw_mul_length (L : ℕ) {t : List (Cube n)} (ht : t ≠ [])
    (S : Cube n) :
    scaledUpperMass L (empiricalLaw t) S * (t.length : ℝ) = (scaledCount L t S : ℝ) := by
  have hlen : t.length ≠ 0 := fun h => ht (List.eq_nil_of_length_eq_zero h)
  have hN : (t.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen
  unfold scaledUpperMass scaledCount
  rw [upperMass_empiricalLaw, mul_assoc, div_mul_cancel₀ _ hN]
  push_cast
  rfl

/-- Scaling a list of real values by `N` per entry: the product of `k` times `N^{length}` is the
product of the integer values. -/
theorem prod_map_mul_pow_length (N : ℕ) (k : Cube n → ℝ) (c : Cube n → ℤ)
    (hk : ∀ S, k S * (N : ℝ) = c S) (l : List (Cube n)) :
    (l.map k).prod * (N : ℝ) ^ l.length = ((l.map c).prod : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons,
      Int.cast_mul, ← hk a, ← ih]
    ring

/-- The integer polynomial at the scaled counts, cleared by `N^D`, is `N^D` times the value. -/
theorem cast_sum_map_mul_pow (N D : ℕ) (c : Cube n → ℤ) (k : Cube n → ℝ)
    (hk : ∀ S, k S * (N : ℝ) = c S) (P : MomentPoly n)
    (hP : ∀ m ∈ P, m.2.length ≤ D) :
    ((P.map fun m => m.1 * (m.2.map c).prod * (N : ℤ) ^ (D - m.2.length)).sum : ℝ) =
      (N : ℝ) ^ D * P.eval k := by
  induction P with
  | nil => simp [PolyList.eval_nil]
  | cons x P ih =>
    have hx : x.2.length ≤ D := hP x (List.mem_cons_self)
    have hrest : ∀ m ∈ P, m.2.length ≤ D := fun m hm => hP m (List.mem_cons_of_mem _ hm)
    rw [List.map_cons, List.sum_cons, Int.cast_add, PolyList.eval_cons, mul_add, ih hrest]
    congr 1
    have hD : (N : ℝ) ^ D = (N : ℝ) ^ (D - x.2.length) * (N : ℝ) ^ x.2.length := by
      rw [← pow_add, Nat.sub_add_cancel hx]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hD,
      ← prod_map_mul_pow_length N k c hk x.2]
    ring

theorem violatesAt_iff_eval_neg (P : MomentPoly n) (L : ℕ) {t : List (Cube n)} (ht : t ≠ []) :
    ViolatesAt P L t ↔ P.eval (scaledUpperMass L (empiricalLaw t)) < 0 := by
  have hlen : t.length ≠ 0 := fun h => ht (List.eq_nil_of_length_eq_zero h)
  have hN : (0 : ℝ) < (t.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
  have key := cast_sum_map_mul_pow t.length (factorCount P) (scaledCount L t)
    (scaledUpperMass L (empiricalLaw t)) (fun S => scaledUpperMass_empiricalLaw_mul_length L ht S) P
    (fun m hm => List.le_sum_of_mem (List.mem_map_of_mem (f := fun m => m.2.length) hm))
  unfold ViolatesAt
  rw [← Int.cast_lt (R := ℝ), Int.cast_zero, key]
  exact ⟨fun h => neg_of_mul_neg_right h (pow_nonneg hN.le _),
    mul_neg_of_pos_of_neg (pow_pos hN _)⟩

/-- The number of true coordinates of a cube is primitive recursive. -/
theorem primrec_card_filter :
    Primrec fun S : Cube n => (Finset.univ.filter fun i => S i).card :=
  Primrec.dom_finite _

/-- A product of `L` or `1` over the coordinates is a power of `L`. -/
theorem prod_ite_eq_pow_card (L : ℕ) (S : Cube n) :
    (∏ i, if S i then L else 1) = L ^ (Finset.univ.filter fun i => S i).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Counting the entries above a cube is primitive recursive. -/
theorem primrec_countP_le :
    Primrec₂ fun (t : List (Cube n)) (S : Cube n) => t.countP fun v => decide (S ≤ v) := by
  have hle : PrimrecRel fun (v S : Cube n) => S ≤ v :=
    ⟨inferInstance, Primrec.dom_finite _⟩
  refine (Primrec.list_length.comp₂ (PrimrecRel.listFilter hle)).of_eq fun t S => ?_
  rw [List.countP_eq_length_filter]

/-- The scaled count is primitive recursive in the scale, the list and the cube. -/
theorem primrec_scaledCount :
    Primrec fun x : (ℕ × List (Cube n)) × Cube n => scaledCount x.1.1 x.1.2 x.2 := by
  have h : Primrec fun x : (ℕ × List (Cube n)) × Cube n =>
      (x.1.1 ^ (Finset.univ.filter fun i => x.2 i).card * x.1.2.countP fun v => decide (x.2 ≤ v) :
        ℕ) :=
    Primrec.nat_mul.comp
      (Primrec.nat_pow.comp (Primrec.fst.comp (Primrec.fst))
        (primrec_card_filter.comp Primrec.snd))
      (primrec_countP_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact (Primrec.int_natCast.comp h).of_eq fun x => by
    rw [scaledCount, prod_ite_eq_pow_card]

/-- The moment polynomial evaluated at the scaled counts is primitive recursive in the input. -/
theorem primrec_violationSum {α : Type*} [Primcodable α] (P : α → MomentPoly n) (L : α → ℕ)
    (t : α → List (Cube n)) (hP : Primrec P) (hL : Primrec L) (ht : Primrec t) :
    Primrec fun a => ((P a).map fun m => m.1 * (m.2.map (scaledCount (L a) (t a))).prod *
      ((t a).length : ℤ) ^ (factorCount (P a) - m.2.length)).sum := by
  have hD : Primrec fun a => factorCount (P a) :=
    Primrec.list_sum (Primrec.list_map hP
      (Primrec₂.mk (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))))
  have hsc : Primrec₂ fun (q : α × (ℤ × List (Cube n))) (S : Cube n) =>
      scaledCount (L q.1) (t q.1) S :=
    Primrec₂.mk (primrec_scaledCount.comp (((hL.comp (Primrec.fst.comp Primrec.fst)).pair
      (ht.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd))
  have hG : Primrec₂ fun (a : α) (m : ℤ × List (Cube n)) => m.1 *
      (m.2.map (scaledCount (L a) (t a))).prod *
      ((t a).length : ℤ) ^ (factorCount (P a) - m.2.length) := by
    refine Primrec₂.mk ?_
    have hc : Primrec fun q : α × (ℤ × List (Cube n)) => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : α × (ℤ × List (Cube n)) => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hprod : Primrec fun q : α × (ℤ × List (Cube n)) =>
        (q.2.2.map (scaledCount (L q.1) (t q.1))).prod :=
      Primrec.int_list_prod.comp (Primrec.list_map hl hsc)
    have hpow : Primrec fun q : α × (ℤ × List (Cube n)) =>
        ((t q.1).length : ℤ) ^ (factorCount (P q.1) - q.2.2.length) :=
      Primrec.int_natCast_pow.comp (Primrec.list_length.comp (ht.comp Primrec.fst))
        (Primrec.nat_sub.comp (hD.comp Primrec.fst) (Primrec.list_length.comp hl))
    exact Primrec.int_mul.comp (Primrec.int_mul.comp hc hprod) hpow
  exact Primrec.int_list_sum.comp (Primrec.list_map hP hG)

/-- The integer test `ViolatesAt` is computably decidable. -/
theorem computablePred_violatesAt :
    ComputablePred fun x : (MomentPoly n × ℕ) × List (Cube n) => ViolatesAt x.1.1 x.1.2 x.2 := by
  have hs := primrec_violationSum (n := n) (fun x : (MomentPoly n × ℕ) × List (Cube n) => x.1.1)
    (fun x => x.1.2) (fun x => x.2) (Primrec.fst.comp Primrec.fst)
    (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hlt : PrimrecPred fun x : (MomentPoly n × ℕ) × List (Cube n) =>
      ((x.1.1.map fun m => m.1 * (m.2.map (scaledCount x.1.2 x.2)).prod *
        ((x.2).length : ℤ) ^ (factorCount x.1.1 - m.2.length)).sum) < 0 :=
    Primrec.int_lt.comp hs (Primrec.const 0)
  exact PrimrecPred.computablePred hlt

/-- **Violations are enumerable.** The invalid moment polynomials form a computably enumerable
set. -/
theorem momentViolationRE : MomentViolationRE := by
  intro n
  have h := rePred_exists_mem_closure_finiteImageLaws (P := Cube n)
    (U := fun a : MomentPoly n × ℕ => {ν | a.1.eval (scaledUpperMass a.2 ν) < 0})
    (fun a => isOpen_eval_scaledUpperMass_neg a.1 a.2) computablePred_violatesAt
    fun a t ht => violatesAt_iff_eval_neg a.1 a.2 ht
  exact (REPred.exists (p := fun (P : MomentPoly n) (L : ℕ) =>
    ∃ ν ∈ closure (finiteImageLaws (Cube n)), P.eval (scaledUpperMass L ν) < 0) h).of_eq
    fun P => (not_valid_momentSet_iff P).symm
end PosetLaws.Undecidability
