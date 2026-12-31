/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Chart
public import PosetLaws.Syntax.PolyListOps

/-!
# Clearing the rational chart

On bond laws a single polynomial detects the chart domain by nonvanishing. There we substitute
the estimated readings with a common denominator and pad each monomial to the input degree bound.
The product of the cleared budget with the square of the domain polynomial has the required sign
everywhere. See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open PosetLaws Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {X V I : Type*} {x : X → V → ℝ} {s : Set X}

namespace readingFractions

/-- Integer numerator and denominator for a function of the readings. -/
theorem exists_polys {f : X → ℝ} (hf : f ∈ readingFractions x s) :
    ∃ p d : PolyList V, ∀ a ∈ s, d.eval (x a) ≠ 0 ∧ p.eval (x a) = d.eval (x a) * f a := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_iff.mp hf
  obtain ⟨k, p, hk, -, hp⟩ := exists_polyList_eval_eq hu
  obtain ⟨l, d, hl, -, hd⟩ := exists_polyList_eval_eq hv
  refine ⟨p.smul l, d.smul k, fun a ha => ?_⟩
  obtain ⟨hne, hf⟩ := he a ha
  simp only [PolyList.eval_smul, Int.cast_natCast, hp, hd]
  refine ⟨mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hne), ?_⟩
  rw [hf, mul_assoc, mul_assoc, mul_div_cancel₀ _ hne, mul_left_comm]

private theorem eval_prod (t : Finset I) (d : I → PolyList V) (z : V → ℝ) :
    (PolyList.prod (t.toList.map d)).eval z = ∏ i ∈ t, (d i).eval z := by
  rw [PolyList.eval_prod, List.map_map, prod_map_toList]
  rfl

/-- A finite family admits a single denominator and simultaneous integer numerators. -/
theorem exists_common_den [Finite I] {y : X → I → ℝ}
    (h : ∀ i, (fun a => y a i) ∈ readingFractions x s) :
    ∃ (q : PolyList V) (p : I → PolyList V), ∀ a ∈ s,
      q.eval (x a) ≠ 0 ∧ ∀ i, (p i).eval (x a) = q.eval (x a) * y a i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  choose u d hd using fun i => exists_polys (h i)
  let Q (t : Finset I) := PolyList.prod (t.toList.map d)
  refine ⟨Q univ, fun i => (Q (univ.erase i)).mul (u i), fun a ha => ?_⟩
  simp only [Q, eval_prod, PolyList.eval_mul]
  refine ⟨prod_ne_zero_iff.mpr fun i _ => (hd i a ha).1, fun i => ?_⟩
  rw [(hd i a ha).2, ← mul_assoc, prod_erase_mul _ _ (mem_univ i)]

end readingFractions

/-! ## Detecting the chart domain -/

private def HasGuard (x : X → V → ℝ) (s : Set X) (P : X → Prop) : Prop :=
  ∃ p ∈ ratPolyFun (Set.univ : Set V), ∀ a ∈ s, p (x a) ≠ 0 ↔ P a

namespace HasGuard

private theorem ne {f : X → ℝ} (hf : f ∈ readingFractions x s) :
    HasGuard x s (fun a => f a ≠ 0) := by
  obtain ⟨p, hp, d, -, h⟩ := readingFractions.mem_iff.mp hf
  refine ⟨p, hp, fun a ha => ?_⟩
  simp only [(h a ha).2, div_ne_zero_iff, and_iff_left (h a ha).1]

private theorem pos {f : X → ℝ} (hf : f ∈ readingFractions x s) (h₀ : ∀ a ∈ s, 0 ≤ f a) :
    HasGuard x s (fun a => 0 < f a) := by
  obtain ⟨p, hp, h⟩ := ne hf
  exact ⟨p, hp, fun a ha => (h a ha).trans (ne_iff_lt_or_gt.trans
    (or_iff_right (not_lt.mpr (h₀ a ha))))⟩

private theorem and {P Q : X → Prop} (hP : HasGuard x s P) (hQ : HasGuard x s Q) :
    HasGuard x s (fun a => P a ∧ Q a) := by
  obtain ⟨p, hp, h⟩ := hP
  obtain ⟨q, hq, k⟩ := hQ
  exact ⟨p * q, mul_mem hp hq, fun a ha => by rw [Pi.mul_apply, mul_ne_zero_iff, h a ha, k a ha]⟩

private theorem allMem {t : Finset I} {P : X → I → Prop}
    (h : ∀ i, HasGuard x s (fun a => P a i)) : HasGuard x s (fun a => ∀ i ∈ t, P a i) := by
  choose p hp he using h
  refine ⟨∏ i ∈ t, p i, Subalgebra.prod_mem _ fun i _ => hp i, fun a ha => ?_⟩
  rw [Finset.prod_apply (x a) t p, prod_ne_zero_iff]
  exact forall_congr' fun i => forall_congr' fun _ => he i a ha

private theorem all [Finite I] {P : X → I → Prop}
    (h : ∀ i, HasGuard x s (fun a => P a i)) : HasGuard x s (fun a => ∀ i, P a i) := by
  let : Fintype I := Fintype.ofFinite I
  simpa only [mem_univ, forall_const] using allMem (t := univ) (P := P) h

end HasGuard

namespace StepGeom

variable (G : StepGeom)

private theorem pair_bounds {μ : G.PreLaw} (hμ : μ ∈ bondLaws (Fin G.n₀)) (i j : Fin G.n₀) :
    connProb μ i j ∈ Set.Icc (0 : ℝ) 1 :=
  connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hμ) i j

private theorem distinct_guard : HasGuard (evalMarg G.msPre) (bondLaws (Fin G.n₀))
    (fun μ => ∀ i j, i ≠ j → connProb μ (G.structEmb i) (G.structEmb j) < 1) := by
  classical
  refine HasGuard.all fun i => ?_
  have h (j) := HasGuard.pos
    (Subalgebra.sub_mem _ (one_mem _) (G.conn_mem (bondLaws (Fin G.n₀)) (G.structEmb i)
      (G.structEmb j))) (fun μ hμ => sub_nonneg.mpr (G.pair_bounds hμ _ _).2)
  obtain ⟨p, hp, he⟩ := HasGuard.allMem (t := univ.erase i)
    (P := fun μ j => 0 < 1 - connProb μ (G.structEmb i) (G.structEmb j)) h
  refine ⟨p, hp, fun μ hμ => (he μ hμ).trans ?_⟩
  simp only [mem_erase, mem_univ, and_true, sub_pos, ne_comm]

private theorem side_guard (b j w : Fin G.n₀) :
    HasGuard (evalMarg G.msPre) (bondLaws (Fin G.n₀)) (fun μ =>
      0 < connProb μ j b + connProb μ j w ∧ 0 < twoAnchorY μ b j w ∧ 0 < twoAnchorY μ w j b) := by
  have hp := G.conn_mem (bondLaws (Fin G.n₀))
  have hy (i k) : HasGuard (evalMarg G.msPre) (bondLaws (Fin G.n₀))
      (fun μ => 0 < twoAnchorY μ i j k) :=
    HasGuard.pos (Subalgebra.sub_mem _ (hp j k) (mul_mem (hp j i) (hp k i))) fun μ hμ =>
      twoAnchorY_nonneg (subset_closure (bondLaws_subset_finiteImageLaws _ hμ)) i j k
  exact (HasGuard.pos (add_mem (hp j b) (hp j w)) fun μ hμ =>
    add_nonneg (G.pair_bounds hμ j b).1 (G.pair_bounds hμ j w).1).and ((hy b w).and (hy w b))

end StepGeom

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

/-- One integer polynomial detects exactly the admissible bond laws by nonvanishing. -/
theorem exists_domain_guard : ∃ g : PolyList (MargVar G.msPre),
    ∀ μ ∈ bondLaws (Fin G.n₀), g.eval (evalMarg G.msPre μ) ≠ 0 ↔ T.ChartDomain μ := by
  have hp := G.conn_mem (bondLaws (Fin G.n₀))
  have hv := HasGuard.pos (hp G.r₀ G.leafV) (fun μ hμ => (G.pair_bounds hμ _ _).1)
  have ht := HasGuard.pos (hp G.r₀ G.leafTau) (fun μ hμ => (G.pair_bounds hμ _ _).1)
  have ho := HasGuard.pos (G.p0Val_mem (bondLaws (Fin G.n₀))) (fun μ hμ =>
    prod_nonneg fun _ _ => (G.pair_bounds hμ _ _).1)
  have hd := HasGuard.ne (T.det_mem (s := bondLaws (Fin G.n₀)) Set.Subset.rfl)
  have hs : HasGuard (evalMarg G.msPre) (bondLaws (Fin G.n₀)) (fun μ =>
      ∀ a, ∀ k ∈ G.others a, let q := G.quad a; let j := G.kStructEmb k
        0 < connProb μ j (q 0) + connProb μ j (q 3) ∧
        0 < twoAnchorY μ (q 0) j (q 3) ∧ 0 < twoAnchorY μ (q 3) j (q 0)) :=
    HasGuard.all fun a => HasGuard.allMem fun k => G.side_guard _ _ _
  obtain ⟨p, hp, he⟩ := hv.and (ht.and (ho.and (hd.and (G.distinct_guard.and hs))))
  obtain ⟨k, g, hk, -, hg⟩ := exists_polyList_eval_eq hp
  refine ⟨g, fun μ hμ => ?_⟩
  rw [hg, mul_ne_zero_iff, and_iff_right (Nat.cast_ne_zero.mpr hk.ne'), he μ hμ]
  exact ⟨fun ⟨v, t, o, d, h, r⟩ => ⟨v, t, o, d, h, r⟩,
    fun h => ⟨h.val_pos, h.tau_pos, h.prod_pos, h.det_ne, h.distinct, h.side⟩⟩

end StepTemplate

/-! ## Homogeneous substitution at fixed degree -/

/-- Substitute numerators for the variables, padding every term with powers of the common
denominator to reach degree `D` in the substituted arguments. -/
def clearedSubst (D : ℕ) (q : PolyList V) (p : I → PolyList V) (P : PolyList I) : PolyList V :=
  P.flatMap fun m => PolyList.smul m.1
    ((q.pow (D - m.2.length)).mul (PolyList.prod (m.2.map p)))

/-- With finitely many variables every fixed substitution table is primitive recursive. -/
theorem primrec_clearedSubst [Finite I] [Primcodable I] [Primcodable V] (D : ℕ)
    (q : PolyList V) (p : I → PolyList V) : Primrec (clearedSubst D q p) := by
  have hp := Primrec.dom_finite p
  unfold clearedSubst
  primrec

/-- A uniform syntactic degree bound, independent of the number and size of coefficients. -/
theorem degree_clearedSubst_le {D L : ℕ} (q : PolyList V) {p : I → PolyList V}
    (hp : ∀ i, (p i).degree ≤ L) {P : PolyList I} (hP : P.degree ≤ D) :
    (clearedSubst D q p P).degree ≤ D * q.degree + D * L := by
  refine PolyList.degree_flatMap_le fun m hm => ?_
  rw [PolyList.degree_smul]
  refine (PolyList.degree_mul_le _ _).trans (add_le_add
    ((PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) ?_)
  refine (PolyList.degree_prod_le _).trans ?_
  rw [List.map_map]
  refine (List.sum_le_length_nsmul _ L ?_).trans ?_
  · intro n hn
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
    exact hp i
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (PolyList.degree_le_iff.mp hP m hm)

/-- Each term acquires the same factor, including the constant and top-degree terms. -/
theorem eval_clearedSubst {D : ℕ} {q : PolyList V} {p : I → PolyList V} {P : PolyList I}
    (hP : P.degree ≤ D) {z : V → ℝ} {y : I → ℝ} (hp : ∀ i, (p i).eval z = q.eval z * y i) :
    (clearedSubst D q p P).eval z = q.eval z ^ D * P.eval y := by
  induction P with
  | nil => simp [clearedSubst]
  | cons m P ih =>
    rw [PolyList.degree_cons, max_le_iff] at hP
    have hprod : (PolyList.prod (m.2.map p)).eval z = q.eval z ^ m.2.length * (m.2.map y).prod := by
      rw [PolyList.eval_prod, List.map_map]
      simp only [Function.comp_def, hp, List.prod_map_mul, List.map_const', List.prod_replicate]
    rw [clearedSubst, List.flatMap_cons, PolyList.eval_append, PolyList.eval_smul,
      PolyList.eval_mul, PolyList.eval_pow, hprod, ← mul_assoc (q.eval z ^ (D - m.2.length)),
      ← pow_add, Nat.sub_add_cancel hP.1, PolyList.eval_cons, mul_add, mul_left_comm (q.eval z ^ D)]
    exact congrArg (_ + ·) (ih hP.2)

/-! ## The sign comparison -/

private theorem cleared_budget_iff {v a t k z d : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hz : z ≠ 0) (hd : d ≠ 0) :
    0 < d * ((1 - a) * v ^ 2) * d * (k * z) ^ 2 - 4 * (d * (v * (k * z) - z * t)) ^ 2 ↔
      a + 4 * (v - t / k) ^ 2 / v ^ 2 < 1 := by
  have ht : v * (k * z) - z * t = (k * z) * (v - t / k) := by
    rw [mul_sub, mul_comm v, mul_comm k z, mul_assoc z k (t / k), mul_div_cancel₀ _ hk.ne']
  have he : d * ((1 - a) * v ^ 2) * d * (k * z) ^ 2 - 4 * (d * (v * (k * z) - z * t)) ^ 2 =
      (d * (k * z)) ^ 2 * ((1 - a) * v ^ 2 - 4 * (v - t / k) ^ 2) := by
    rw [ht]; ring
  rw [he, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (mul_ne_zero hd (mul_ne_zero hk.ne' hz))),
    sub_pos, ← div_lt_iff₀ (pow_pos hv 2), lt_sub_iff_add_lt']

private def budgetPoly (D : ℕ) (r d v q : PolyList V) (p : I → PolyList V)
    (P : PolyList I) : PolyList V :=
  let w := (q.pow D).smul (normScale D P)
  let u := (v.mul w).sub (clearedSubst D q p P)
  ((r.mul d).mul (w.pow 2)).sub (((d.mul u).pow 2).smul 4)

private theorem primrec_budgetPoly [Finite I] [Primcodable I] [Primcodable V]
    (D : ℕ) (r d v q : PolyList V) (p : I → PolyList V) : Primrec (budgetPoly D r d v q p) := by
  have hw := PolyList.primrec_smul (Primrec.int_natCast.comp (primrec_normScale (V := I) D))
    (Primrec.const (q.pow D))
  have hu := PolyList.primrec_sub (PolyList.primrec_mul (Primrec.const v) hw)
    (primrec_clearedSubst D q p)
  exact PolyList.primrec_sub (PolyList.primrec_mul (Primrec.const (r.mul d))
    (PolyList.primrec_pow hw (Primrec.const 2))) (PolyList.primrec_smul (Primrec.const 4)
    (PolyList.primrec_pow (PolyList.primrec_mul (Primrec.const d) hu) (Primrec.const 2)))

private theorem degree_budgetPoly [Finite I] (D : ℕ) (r d v q : PolyList V)
    (p : I → PolyList V) : ∃ L, ∀ P : PolyList I, P.degree ≤ D →
      (budgetPoly D r d v q p P).degree ≤ L := by
  let : Fintype I := Fintype.ofFinite I
  let B := univ.sup fun i => (p i).degree
  let W := (q.pow D).degree
  let U := max (v.degree + W) (D * q.degree + D * B)
  refine ⟨max ((r.mul d).degree + 2 * W) (2 * (d.degree + U)), fun P hP => ?_⟩
  let w := (q.pow D).smul (normScale D P)
  have hw : w.degree = W := PolyList.degree_smul _ _
  have hu : ((v.mul w).sub (clearedSubst D q p P)).degree ≤ U := by
    rw [PolyList.degree_sub]
    exact max_le_max ((PolyList.degree_mul_le _ _).trans_eq (congrArg _ hw))
      (degree_clearedSubst_le q (fun i => Finset.le_sup (f := fun j => (p j).degree)
        (mem_univ i)) hP)
  unfold budgetPoly
  dsimp only
  rw [PolyList.degree_sub, PolyList.degree_smul]
  exact max_le_max ((PolyList.degree_mul_le _ _).trans (Nat.add_le_add_left
    ((PolyList.degree_pow_le _ _).trans_eq (congrArg (2 * ·) hw)) _))
    ((PolyList.degree_pow_le _ _).trans (Nat.mul_le_mul_left _
      ((PolyList.degree_mul_le _ _).trans (Nat.add_le_add_left hu _))))

private theorem eval_budgetPoly_pos_iff {D : ℕ} {r d v q : PolyList V} {p : I → PolyList V}
    {P : PolyList I} (hP : P.degree ≤ D) {z : V → ℝ} {y : I → ℝ} {a : ℝ}
    (hv : 0 < v.eval z) (hd : d.eval z ≠ 0) (hr : r.eval z = d.eval z * ((1 - a) * v.eval z ^ 2))
    (hq : q.eval z ≠ 0) (hp : ∀ i, (p i).eval z = q.eval z * y i) :
    0 < (budgetPoly D r d v q p P).eval z ↔
      a + 4 * (v.eval z - P.eval y / (normScale D P : ℝ)) ^ 2 / v.eval z ^ 2 < 1 := by
  simp only [budgetPoly, PolyList.eval_sub, PolyList.eval_mul, PolyList.eval_smul,
    PolyList.eval_pow, Int.cast_natCast, Int.cast_ofNat, hr, eval_clearedSubst hP hp]
  exact cleared_budget_iff hv (Nat.cast_pos.mpr (normScale_pos D P)) (pow_ne_zero _ hq) hd

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

private theorem exists_budget_compiler {ε : ℚ} (hε : 0 < ε) (D : ℕ) :
    ∃ (L : ℕ) (F : PolyList (MargVar G.msIn) → PolyList (MargVar G.msPre)), Primrec F ∧
      ∀ P, P.degree ≤ D → (F P).degree ≤ L ∧ ∀ μ ∈ bondLaws (Fin G.n₀), T.ChartDomain μ →
        (0 < (F P).eval (evalMarg G.msPre μ) ↔ T.PassesChart ε D P μ) := by
  let s := {μ | μ ∈ bondLaws (Fin G.n₀) ∧ T.ChartDomain μ}
  have hs : s ⊆ bondLaws (Fin G.n₀) := fun _ h => h.1
  have hc : ∀ μ ∈ s, T.ChartDomain μ := fun _ h => h.2
  let A := readingFractions (evalMarg G.msPre) s
  let v := PolyList.var (pairVar G.msPre G.r₀ G.leafV)
  have hv (μ : G.PreLaw) : v.eval (evalMarg G.msPre μ) = G.valLeaf μ := by
    rw [PolyList.eval_var, evalMarg_pairVar]; rfl
  have hr : (fun μ => (1 - T.fixedSum ε μ) * G.valLeaf μ ^ 2) ∈ A :=
    A.mul_mem (A.sub_mem A.one_mem (T.fixedSum_mem hs hc hε))
      (A.pow_mem (G.conn_mem s G.r₀ G.leafV) 2)
  obtain ⟨r, d, hed⟩ := readingFractions.exists_polys hr
  obtain ⟨q, p, hep⟩ := readingFractions.exists_common_den (y := T.evalMargHat)
    (T.evalMargHat_mem hs fun μ hμ => (hc μ hμ).det_ne)
  obtain ⟨L, hL⟩ := degree_budgetPoly D r d v q p
  refine ⟨L, budgetPoly D r d v q p, primrec_budgetPoly .., fun P hP =>
    ⟨hL P hP, fun μ hμ h => ?_⟩⟩
  obtain ⟨hd, hr⟩ := hed μ ⟨hμ, h⟩
  obtain ⟨hq, hp⟩ := hep μ ⟨hμ, h⟩
  rw [← hv μ] at hr
  rw [eval_budgetPoly_pos_iff hP (by rw [hv]; exact h.val_pos) hd hr hq hp, hv]
  exact ⟨fun hb => ⟨h, hb⟩, fun hh => hh.budget⟩

/-- Compile chart acceptance on bond laws to one strict polynomial inequality, with a uniform
output degree. The auxiliary polynomial gives the path error on every signed law. -/
theorem exists_chart_compiler {ε : ℚ} (hε : 0 < ε) (D : ℕ) :
    ∃ (D' : ℕ) (F : PolyList (MargVar G.msIn) → PolyList (MargVar G.msPre))
        (E : PolyList (MargVar G.msPre)) (k : ℕ),
      Primrec F ∧ 0 < k ∧
      (∀ μ : G.PreLaw, E.eval (evalMarg G.msPre μ) = (k : ℝ) * T.pathError μ) ∧
      ∀ P, P.degree ≤ D → (F P).degree ≤ D' ∧ ∀ μ ∈ bondLaws (Fin G.n₀),
        (0 < (F P).eval (evalMarg G.msPre μ) ↔ T.PassesChart ε D P μ) := by
  obtain ⟨k, E, hk, hE⟩ := T.exists_pathError_poly
  obtain ⟨g, hg⟩ := T.exists_domain_guard
  obtain ⟨L, F, hF, h⟩ := T.exists_budget_compiler hε D
  refine ⟨(g.pow 2).degree + L, fun P => (g.pow 2).mul (F P), E, k,
    PolyList.primrec_mul (Primrec.const _) hF, hk, hE, fun P hP => ?_⟩
  obtain ⟨hL, he⟩ := h P hP
  refine ⟨(PolyList.degree_mul_le _ _).trans (Nat.add_le_add_left hL _), fun μ hμ => ?_⟩
  rw [PolyList.eval_mul, PolyList.eval_pow]
  by_cases hd : T.ChartDomain μ
  · rw [mul_pos_iff_of_pos_left (sq_pos_of_ne_zero ((hg μ hμ).mpr hd)), he μ hμ hd]
  · have hz := not_ne_iff.mp (mt (hg μ hμ).mp hd)
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact iff_of_false (lt_irrefl _) fun h => hd h.toChartDomain

end StepTemplate

end Percolation.BondPair
