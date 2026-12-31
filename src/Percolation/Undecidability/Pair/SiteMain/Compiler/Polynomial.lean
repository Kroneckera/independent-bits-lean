/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List
public import Percolation.Undecidability.Pair.SiteMain.Compiler.Rows

/-!
# The site pair polynomial and its primitive recursiveness

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (eval_append eval_pow eval_smul eval_sum)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Arithmetic row, Lipschitz weight `B`, and master compiler `sitePairEquationPoly` -/

/-- Cleared monomial `h_* ^ (g - |m|) * ∏_{i ∈ m} (h_* + P_{B_{x₀}, z_i})`. -/
def clearedMonomial (g : ℕ) (m : List ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.mul (PolyList.pow (sVar idxHstar) (g - m.length))
    (PolyList.prod (m.map fun i =>
      ((sVar idxHstar) ++ (connPoly (coreB outPortX0) (outLabel i)))))

/-- Cleared Diophantine polynomial `h_* ^ g * P((1 + p_i / h_*)_i)`. -/
def clearedDPoly (g : ℕ) (P : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.sum (P.map fun t => PolyList.smul t.1 (clearedMonomial g t.2))

/-- Weighted arithmetic row `a ^ (M - 1) * clearedDPoly g P`. -/
def arithRow (g : ℕ) (P : PolyList ℕ) : PolyList (ℕ × ℕ) :=
  PolyList.mul (sVar idxAMMinus1) (clearedDPoly g P)

/-- All fixed (parameter-independent) rows. -/
def fixedRows : List (PolyList (ℕ × ℕ)) :=
  fixedCoreRows ++ fixedStarRows ++ fixedCutRows

/-- Constant sum of squares of all fixed rows. -/
def fixedRowSqSum : PolyList (ℕ × ℕ) :=
  PolyList.sum (fixedRows.map (fun q => PolyList.pow q 2))

/-- Complete list of rows for `(b, g, P)`. -/
def allRows (b g : ℕ) (P : PolyList ℕ) : List (PolyList (ℕ × ℕ)) :=
  fixedRows ++ dynOutRows b ++ [arithRow g P]

/-- **The explicit direct common-denominator site-pair Diophantine compiler.**
Given `(b, g, P)` with `P : PolyList ℕ` of degree `≤ g` in unknowns `< b` and
`b + 276000 ≤ n`, emits an explicit integer polynomial `PolyList (ℕ × ℕ)` of degree at most
`max 8 (2 * g + 2)` in off-diagonal pair probabilities on `Fin n` whose strict negativity is
equivalent to `P.HasPosRoot`. -/
def sitePairEquationPoly : ℕ × ℕ × PolyList ℕ → PolyList (ℕ × ℕ)
  | (b, g, P) =>
    if g = 0 then
      let d0 : ℤ := (P.map Prod.fst).sum
      [(4 * d0 ^ 2 - 1, [])]
    else
      let H : ℤ := 1 + (P.coeffSum : ℤ)
      let B : ℤ := siteMainB g P
      let gates := fixedGateSqSum ++ dynGateSqSum g H
      let rows := fixedRowSqSum ++ PolyList.sum ((dynOutRows b).map (fun q => PolyList.pow q 2)) ++
          PolyList.pow (arithRow g P) 2
      PolyList.smul (B ^ 2) gates ++ PolyList.smul (2 ^ 20) rows ++ [(-1, [scalarVar idxW,
        scalarVar idxW])]

/-! ### Exact evaluation formulas -/

/-- For degree zero the test reads four times the squared constant minus one. -/
theorem eval_sitePairEquationPoly_zero (b : ℕ) (P : PolyList ℕ) (x : ℕ × ℕ → ℝ) :
    (sitePairEquationPoly (b, 0, P)).eval x =
      4 * (P.eval (fun _ => (1 : ℝ))) ^ 2 - 1 := by
  have h1 : P.eval (fun _ => (1 : ℝ)) = ((P.map Prod.fst).sum : ℝ) := by
    induction P with
    | nil => simp [PolyList.eval]
    | cons t ps ih =>
      simp only [PolyList.eval, List.map_cons, List.sum_cons, Int.cast_add] at ih ⊢
      have hprod : (t.2.map fun _ => (1 : ℝ)).prod = 1 := by simp
      rw [hprod, mul_one, ih]
  rw [h1]
  unfold sitePairEquationPoly
  simp only [↓reduceIte, PolyList.eval, List.map_cons, List.map_nil, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  push_cast
  rfl

/-- For positive degree the compiler evaluates to the two square sums minus the reward. -/
theorem eval_sitePairEquationPoly {b g : ℕ} (hg : 1 ≤ g) (P : PolyList ℕ) (x : ℕ × ℕ → ℝ) :
    (sitePairEquationPoly (b, g, P)).eval x =
      (siteMainB g P : ℝ) ^ 2 *
        (∑ k : Fin siteMainNumGates, ((gatePoly g (1 + (P.coeffSum : ℤ)) k).eval x) ^ 2) +
      (2 : ℝ) ^ 20 * (((allRows b g P).map fun r => (r.eval x) ^ 2).sum) -
      (x (scalarVar idxW)) ^ 2 := by
  have hg0 : g ≠ 0 := by omega
  have hneg : PolyList.eval [(-1, [scalarVar idxW, scalarVar idxW])] x =
      -(x (scalarVar idxW)) ^ 2 := by
    simp only [PolyList.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, List.sum_cons, List.sum_nil, add_zero, Int.cast_neg, Int.cast_one]
    ring
  unfold sitePairEquationPoly
  simp only [hg0, ↓reduceIte]
  rw [eval_append, eval_append, eval_smul, eval_smul,
    eval_fixedGateSqSum_add_dynGateSqSum, hneg]
  simp only [fixedRowSqSum, eval_sum, eval_pow, allRows, eval_append,
    List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

/-! ### Primitive recursiveness and computability of `sitePairEquationPoly` -/

private theorem primrec_int_pow_const {α : Type*} [Primcodable α] {f : α → ℤ}
    (hf : Primrec f) : ∀ k : ℕ, Primrec fun a => (f a) ^ k
  | 0 => by simpa using Primrec.const (1 : ℤ)
  | k + 1 => by
      simpa only [pow_succ] using Primrec.int_mul.comp (primrec_int_pow_const hf k) hf

private theorem primrec_connPoly {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => connPoly (f a) (g a) := by
  have hpair : Primrec fun a => pairVar (f a) (g a) :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_lt hf hg) (hf.pair hg) (hg.pair hf)
  exact Primrec.ite (PrimrecRel.comp Primrec.eq hf hg) (Primrec.const _)
    (PolyList.primrec_var hpair)

private theorem primrec_dynOutRows : Primrec dynOutRows := by
  have hone : Primrec dynOutRowsOne := by
    unfold dynOutRowsOne
    have hmap : Primrec fun i : ℕ => allPorts18.map fun x =>
        PolyList.mul (sVar (idxScaleE 4))
          (PolyList.sub (connPoly (coreZ x) (outLabel i))
            (PolyList.mul (sVar idxSigCore) (connPoly (coreA x) (outLabel i)))) := by
      have heq : (fun i : ℕ => allPorts18.map fun x =>
          PolyList.mul (sVar (idxScaleE 4))
            (PolyList.sub (connPoly (coreZ x) (outLabel i))
              (PolyList.mul (sVar idxSigCore) (connPoly (coreA x) (outLabel i))))) =
          (fun i : ℕ => (allPorts18.map fun x => (coreZ x, coreA x)).map fun q =>
            PolyList.mul (sVar (idxScaleE 4))
              (PolyList.sub (connPoly q.1 (outLabel i))
                (PolyList.mul (sVar idxSigCore) (connPoly q.2 (outLabel i))))) := by
        funext i; rw [List.map_map]; rfl
      rw [heq]
      have hbody : Primrec fun p : ℕ × (ℕ × ℕ) =>
          PolyList.mul (sVar (idxScaleE 4))
            (PolyList.sub (connPoly p.2.1 (outLabel p.1))
              (PolyList.mul (sVar idxSigCore) (connPoly p.2.2 (outLabel p.1)))) := by
        have hq1 : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
        have hq2 : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
        have hout : Primrec fun p : ℕ × (ℕ × ℕ) => outLabel p.1 := by unfold outLabel; primrec
        exact PolyList.primrec_mul (Primrec.const _)
          (Primrec.list_append.comp (primrec_connPoly hq1 hout)
            (PolyList.primrec_smul (Primrec.const _)
              (PolyList.primrec_mul (Primrec.const _) (primrec_connPoly hq2 hout))))
      exact Primrec.list_map (Primrec.const (allPorts18.map fun x => (coreZ x, coreA x))) hbody.to₂
    have hout : Primrec outLabel := by unfold outLabel; primrec
    have h1 : Primrec fun i : ℕ =>
        PolyList.mul (sVar (idxScaleE 4))
          (PolyList.sub (connPoly coreW (outLabel i))
            (PolyList.mul (sVar idxSigCore) (connPoly (coreA (port18Equiv.symm 0))
              (outLabel i)))) :=
      PolyList.primrec_mul (Primrec.const _)
        (Primrec.list_append.comp (primrec_connPoly (Primrec.const _) hout)
          (PolyList.primrec_smul (Primrec.const _)
            (PolyList.primrec_mul (Primrec.const _) (primrec_connPoly (Primrec.const _) hout))))
    have h2 : Primrec fun i : ℕ =>
        PolyList.mul (sVar (idxScaleE 1))
          (PolyList.sub (((connPoly (coreB outPortX0) (outLabel i)) ++ (connPoly (coreB outPortY0)
            (outLabel i)))) (sVar idxT)) :=
      PolyList.primrec_mul (Primrec.const _)
        (Primrec.list_append.comp
          (Primrec.list_append.comp (primrec_connPoly (Primrec.const _) hout)
            (primrec_connPoly (Primrec.const _) hout))
          (Primrec.const _))
    exact Primrec.list_append.comp hmap
      (Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.const [])))
  exact Primrec.list_flatMap Primrec.list_range (hone.comp Primrec.snd)

private theorem primrec_arithRow : Primrec fun p : ℕ × PolyList ℕ => arithRow p.1 p.2 := by
  have hmono : Primrec fun p : ℕ × List ℕ => clearedMonomial p.1 p.2 := by
    unfold clearedMonomial
    have hpow : Primrec fun p : ℕ × List ℕ => PolyList.pow (sVar idxHstar) (p.1 - p.2.length) :=
      PolyList.primrec_pow (Primrec.const _)
        (Primrec.nat_sub.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
    have hfac : Primrec fun q : (ℕ × List ℕ) × ℕ =>
        ((sVar idxHstar) ++ (connPoly (coreB outPortX0) (outLabel q.2))) :=
      Primrec.list_append.comp (Primrec.const _)
        (primrec_connPoly (Primrec.const _) (by unfold outLabel; primrec))
    have hprod : Primrec fun p : ℕ × List ℕ =>
        PolyList.prod (p.2.map fun i =>
          ((sVar idxHstar) ++ (connPoly (coreB outPortX0) (outLabel i)))) :=
      PolyList.primrec_prod (Primrec.list_map Primrec.snd hfac.to₂)
    exact PolyList.primrec_mul hpow hprod
  have hterm : Primrec fun q : (ℕ × PolyList ℕ) × (ℤ × List ℕ) =>
      PolyList.smul q.2.1 (clearedMonomial q.1.1 q.2.2) :=
    PolyList.primrec_smul (Primrec.fst.comp Primrec.snd)
      (hmono.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun p : ℕ × PolyList ℕ => clearedDPoly p.1 p.2 :=
    PolyList.primrec_sum (Primrec.list_map Primrec.snd hterm.to₂)
  exact PolyList.primrec_mul (Primrec.const _) hD

/-- **`sitePairEquationPoly` is primitive recursive.** -/
theorem primrec_sitePairEquationPoly : Primrec sitePairEquationPoly := by
  have hzero : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
      let d0 : ℤ := (x.2.2.map Prod.fst).sum
      ([(4 * d0 ^ 2 - 1, [])] : PolyList (ℕ × ℕ)) := by
    have hd0 : Primrec fun x : ℕ × ℕ × PolyList ℕ => (x.2.2.map Prod.fst).sum :=
      Primrec.int_list_sum.comp
        (Primrec.list_map (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp Primrec.snd).to₂)
    have hcoef : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        4 * ((x.2.2.map Prod.fst).sum) ^ 2 - 1 :=
      Primrec.int_sub.comp
        (Primrec.int_mul.comp (Primrec.const 4) (primrec_int_pow_const hd0 2))
        (Primrec.const 1)
    exact Primrec.list_cons.comp (hcoef.pair (Primrec.const [])) (Primrec.const [])
  have hpos : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
      let b := x.1; let g := x.2.1; let P := x.2.2
      let H : ℤ := 1 + (P.coeffSum : ℤ)
      let B : ℤ := siteMainB g P
      let gates := fixedGateSqSum ++ dynGateSqSum g H
      let rows := fixedRowSqSum ++ PolyList.sum ((dynOutRows b).map (fun q => PolyList.pow q 2)) ++
          PolyList.pow (arithRow g P) 2
      PolyList.smul (B ^ 2) gates ++ PolyList.smul (2 ^ 20) rows ++ [(-1, [scalarVar idxW,
        scalarVar idxW])] := by
    have hb : Primrec fun x : ℕ × ℕ × PolyList ℕ => x.1 := by primrec
    have hg : Primrec fun x : ℕ × ℕ × PolyList ℕ => x.2.1 := by primrec
    have hP : Primrec fun x : ℕ × ℕ × PolyList ℕ => x.2.2 := by primrec
    have hH : Primrec fun x : ℕ × ℕ × PolyList ℕ => (1 : ℤ) + (x.2.2.coeffSum : ℤ) :=
      Primrec.int_add.comp (Primrec.const 1)
        (Primrec.int_natCast.comp (PolyList.primrec_coeffSum hP))
    have hLip : Primrec fun x : ℕ × ℕ × PolyList ℕ => siteMainLip x.2.1 x.2.2 := by
      unfold siteMainLip
      have h2g : Primrec fun x : ℕ × ℕ × PolyList ℕ => 2 ^ x.2.1 :=
        Primrec.nat_pow.comp (Primrec.const 2) hg
      have hcs : Primrec fun x : ℕ × ℕ × PolyList ℕ => x.2.2.coeffSum :=
        PolyList.primrec_coeffSum hP
      have hprod : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          (x.2.1 + 1) * 2 ^ x.2.1 * (1 + x.2.2.coeffSum) :=
        Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.nat_add.comp hg (Primrec.const 1)) h2g)
          (Primrec.nat_add.comp (Primrec.const 1) hcs)
      exact Primrec.nat_add.comp (Primrec.const _) hprod
    have hB : Primrec fun x : ℕ × ℕ × PolyList ℕ => siteMainB x.2.1 x.2.2 := by
      unfold siteMainB
      have hbase : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          (2 : ℤ) + 2 * (siteMainLip x.2.1 x.2.2 : ℤ) :=
        Primrec.int_add.comp (Primrec.const 2)
          (Primrec.int_mul.comp (Primrec.const 2) (Primrec.int_natCast.comp hLip))
      have hpow : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          ((2 : ℤ) + 2 * (siteMainLip x.2.1 x.2.2 : ℤ)) ^ (siteMainNumGates + 1) :=
        primrec_int_pow_const hbase (siteMainNumGates + 1)
      exact Primrec.int_mul.comp (Primrec.const _) hpow
    have hB2 : Primrec fun x : ℕ × ℕ × PolyList ℕ => (siteMainB x.2.1 x.2.2) ^ 2 :=
      primrec_int_pow_const hB 2
    have hdynG : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        dynGateSqSum x.2.1 (1 + (x.2.2.coeffSum : ℤ)) := by
      unfold dynGateSqSum
      have he0 : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          PolyList.sub (PolyList.mul (PolyList.const (2 * (1 + (x.2.2.coeffSum : ℤ)))) (sVar idxU0))
            (PolyList.mul (sVar idxS) (sVar idxX)) :=
        Primrec.list_append.comp
          (PolyList.primrec_mul (PolyList.primrec_const (Primrec.int_mul.comp (Primrec.const 2) hH))
            (Primrec.const _))
          (Primrec.const _)
      have he1 : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxUg)) (PolyList.pow (sVar
            idxU0) x.2.1) :=
        Primrec.list_append.comp (Primrec.const _)
          (PolyList.primrec_smul (Primrec.const (-1)) (PolyList.primrec_pow (Primrec.const _) hg))
      have he26 : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
          PolyList.sub (PolyList.mul (PolyList.const 1) (sVar idxTg)) (PolyList.pow (sVar
            idxT) x.2.1) :=
        Primrec.list_append.comp (Primrec.const _)
          (PolyList.primrec_smul (Primrec.const (-1)) (PolyList.primrec_pow (Primrec.const _) hg))
      exact Primrec.list_append.comp
        (Primrec.list_append.comp (PolyList.primrec_pow he0 (Primrec.const 2)) (PolyList.primrec_pow
          he1 (Primrec.const 2)))
        (PolyList.primrec_pow he26 (Primrec.const 2))
    have hgates : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        fixedGateSqSum ++ dynGateSqSum x.2.1 (1 + (x.2.2.coeffSum : ℤ)) :=
      Primrec.list_append.comp (Primrec.const _) hdynG
    have hdynR : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        PolyList.sum ((dynOutRows x.1).map (fun q => PolyList.pow q 2)) :=
      PolyList.primrec_sum (Primrec.list_map (primrec_dynOutRows.comp hb)
        (PolyList.primrec_pow Primrec.snd (Primrec.const 2)).to₂)
    have harith : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        PolyList.pow (arithRow x.2.1 x.2.2) 2 :=
      PolyList.primrec_pow (primrec_arithRow.comp (hg.pair hP)) (Primrec.const 2)
    have hrows : Primrec fun x : ℕ × ℕ × PolyList ℕ =>
        fixedRowSqSum ++ PolyList.sum ((dynOutRows x.1).map (fun q => PolyList.pow q 2)) ++
          PolyList.pow (arithRow x.2.1 x.2.2) 2 :=
      Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) hdynR) harith
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (PolyList.primrec_smul hB2 hgates)
        (PolyList.primrec_smul (Primrec.const _) hrows))
      (Primrec.const _)
  exact Primrec.ite (PrimrecRel.comp Primrec.eq
    (by primrec : Primrec fun x : ℕ × ℕ × PolyList ℕ => x.2.1) (Primrec.const 0)) hzero hpos

/-- **`sitePairEquationPoly` is computable.** -/
theorem computable_sitePairEquationPoly : Computable sitePairEquationPoly :=
  primrec_sitePairEquationPoly.to_comp

end Percolation.SiteMain
