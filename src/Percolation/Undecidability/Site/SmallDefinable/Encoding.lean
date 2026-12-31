/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.Spectrum
public import Percolation.Undecidability.Definability.PositivePrimitive
public import Percolation.Undecidability.Syntax.LawProbPoly

/-!
# Encoding the reciprocal spectrum over site laws

See `GUIDE.md` §10. The formula first quantifies over every positive accuracy. It then selects a
smaller positive scale and a law at that scale. Integral polynomial terms read the cut masses on
the embedded ports.
-/

@[expose] public section

open Finset PosetLaws Tarski
open Percolation.SiteRuler
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-! ### Encoding `SiteRuler36Passes` as a `Tarski.Formula` and `SetFormula` -/

namespace SiteRuler36Formula

local notation "massCount" T:max => Fintype.card (Setoid T)

local notation "prob" E:max =>
  PolyList.toTerm (fun π => (Fintype.equivFin _ π : ℕ)) (lawProbPoly E)

/-- Probability term of event `E` on `Fin 18 × Bool` pulled back along `ι`. -/
noncomputable def comapProb {T : Type*} [Finite T] (ι : Fin 18 × Bool ↪ T)
    (E : Set (Setoid (Fin 18 × Bool))) : Term :=
  prob {π : Setoid T | π.comap ι ∈ E}

/-- Sum of a list of terms. -/
def sumTerms : List Term → Term
  | [] => .const 0
  | t :: ts => .add t (sumTerms ts)

/-- Evaluating a sum term amounts to summing the individual evaluations. -/
theorem eval_sumTerms (l : List Term) (env : ℕ → ℝ) :
    (sumTerms l).eval env = (l.map fun t => t.eval env).sum := by
  induction l with
  | nil => simp [sumTerms]
  | cons t ts ih => simp [sumTerms, ih]

/-- Pattern-power term `(a ^ 2) ^ k * (1 - a ^ 2) ^ (18 - k)`. -/
def patPowTerm (aT : Term) (k : ℕ) : Term :=
  let tT := aT.pow 2
  (tT.pow k).mul (((Term.const 1).sub tT).pow (18 - k))

/-- The pattern term gives the probability of the specified exact pattern size. -/
theorem eval_patPowTerm (aT : Term) (k : ℕ) (env : ℕ → ℝ) :
    (patPowTerm aT k).eval env = patPow (aT.eval env) k := by
  simp [patPowTerm, patPow, Term.eval_pow, Term.eval_mul, Term.eval_sub, Term.eval_const]

variable {T : Type*} [Finite T] (ι : Fin 18 × Bool ↪ T)

/-- Cut mass term `N(c)` on `lawComap ι μ`. -/
noncomputable def cutTerm (c : RulerCut) : Term :=
  comapProb ι (rulerCutEvent c)

/-- Cleared `2 * pairWeightZ` term for `r : ZMod 3`. -/
def twoPW (sT : Term) (r : ZMod 3) : Term :=
  if r = 0 then (Term.const 2).mul sT else (Term.const 1).sub sT

/-- Evaluation of the doubled comparison weight. -/
theorem eval_twoPW (sT : Term) (r : ZMod 3) (env : ℕ → ℝ) :
    (twoPW sT r).eval env = if r = 0 then 2 * sT.eval env else 1 - sT.eval env := by
  unfold twoPW; split_ifs <;> simp

/-- `SiteRuler36Passes ι s a μ` as a `Tarski.Formula` in variables `μ` (`0..massCount T - 1`),
`a` (`massCount T`), `ε` (`massCount T + 1`), `s` (`massCount T + 2`). -/
noncomputable def passes : Formula :=
  let absLe := fun x y : Term => (Formula.le x y).and (Formula.le x.neg y)
  let groups := ((univ : Finset (Fin 3 × Fin 3)).filter fun pq => pq.1 < pq.2).toList
  let aT : Term := .var (massCount T)
  let tT : Term := aT.pow 2
  let omtT : Term := (Term.const 1).sub tT
  let sT : Term := .var (massCount T + 2)
  let fIso := Formula.eqZero
    (prob {π : Setoid T | ∃ u ∈ Set.range ι, ∃ v ∉ Set.range ι, π u v})
  let fSupp := Formula.eqZero (comapProb ι (pairSupportForbidden 18))
  let fGuards := Formula.conj ((univ : Finset (Finset (Fin 18))).toList.map fun S =>
    Formula.eqZero ((comapProb ι (exactGuardEvent S)).sub (patPowTerm aT S.card)))
  let fForb := Formula.conj (nonfacingPairs.toList.map fun e =>
    absLe ((Term.const 2).mul ((cutTerm ι (forbiddenPairCut e)).sub (patPowTerm aT 2)))
      ((patPowTerm aT 2).mul (aT.pow 3)))
  let fTrip := Formula.conj (groupTriples.toList.map fun tr =>
    let n1 := cutTerm ι (tripleCut1 tr.1 tr.2.1 tr.2.2)
    let rhs := (patPowTerm aT 3).mul (aT.pow 3)
    (absLe ((Term.const 2).mul ((cutTerm ι (tripleCut2 tr.1 tr.2.1 tr.2.2)).sub n1)) rhs).and
    ((absLe ((Term.const 2).mul ((cutTerm ι (tripleCut3 tr.1 tr.2.1 tr.2.2)).sub n1)) rhs).and
     (absLe ((Term.const 2).mul ((cutTerm ι (tripleSepCut tr.1 tr.2.1 tr.2.2)).sub n1)) rhs)))
  let fDisp := Formula.conj ((univ : Finset (Fin 3)).toList.map fun P =>
    absLe ((Term.const 2).mul ((cutTerm ι (displayCut P)).sub
        ((patPowTerm aT 6).mul (sT.pow 5))))
      ((patPowTerm aT 6).mul aT))
  let fTwoD := Formula.conj (groups.map
    fun pq => absLe ((Term.const 2).mul ((cutTerm ι (twoGroupDisplayCut pq.1 pq.2)).sub
        ((patPowTerm aT 12).mul (sT.pow 10)))) ((patPowTerm aT 12).mul aT))
  let fIsol := Formula.conj (groups.map
    fun pq => Formula.conj ((univ : Finset Bool).toList.map fun c =>
      Formula.conj ((board pq.1 pq.2 c).toList.map fun v =>
        absLe ((Term.const 2).mul (cutTerm ι (isolatedBoardCut pq.1 pq.2 c v)))
          ((patPowTerm aT 12).mul (aT.pow 3)))))
  let fTree := Formula.conj (groups.map
    fun pq => Formula.conj ((spanningTreeEdges pq.1).map fun e =>
      absLe ((Term.const 2).mul ((sumTerms ((univ : Finset (ZMod 3)).toList.map fun r =>
          cutTerm ι (treeEdgeCut pq.1 pq.2 e r))).sub (cutTerm ι (twoGroupDisplayCut pq.1 pq.2))))
        ((patPowTerm aT 12).mul (aT.pow 3))))
  let fMr := Formula.conj (groups.map
    fun pq => Formula.conj ((univ : Finset (ZMod 3)).toList.map fun r =>
      absLe (((Term.const 2).mul (cutTerm ι (treeEdgeCut pq.1 pq.2 (fixedTreeEdge pq.1) r))).sub
          (((patPowTerm aT 12).mul (sT.pow 10)).mul (twoPW sT r)))
        ((patPowTerm aT 12).mul aT)))
  let fFull := absLe ((Term.const 2).mul ((cutTerm ι fullAgreeCut).sub
      ((patPowTerm aT 18).mul (sT.pow 17)))) ((patPowTerm aT 18).mul aT)
  let fOneOpp := Formula.conj ((univ : Finset Port18).toList.map fun x =>
    Formula.conj (((univ : Finset (Fin 3)).filter fun P => P ≠ x.1).toList.map fun P =>
      Formula.conj (((univ : Finset (Finset (ZMod 3))).filter fun S =>
          S.Nonempty ∧ S ≠ univ).toList.map fun S =>
        absLe (((Term.const 2).mul ((tT.mul (cutTerm ι (displayCut P))).sub
            (omtT.mul (cutTerm ι (oneOppCut x P S))))).sub
            (((tT.mul (patPowTerm aT 6)).mul (sT.pow 5)).mul
              (sumTerms (S.toList.map (twoPW sT)))))
          ((tT.mul (patPowTerm aT 6)).mul aT))))
  let fFive := Formula.conj ((univ : Finset Port18).toList.map fun x =>
    let P := (opponents x.1).1
    let Q := (opponents x.1).2
    let m0 := tT.mul (cutTerm ι (treeEdgeCut P Q (fixedTreeEdge P) 0))
    let kU0 := omtT.mul (cutTerm ι (twoOppCut x 0 {0} ∅))
    let kV0 := omtT.mul (cutTerm ι (twoOppCut x 0 ∅ {0}))
    let kUV0 := omtT.mul (cutTerm ι (twoOppCut x 0 {0} {0}))
    let denom := tT.mul (patPowTerm aT 12)
    let brU' (r : ZMod 3) (S : Finset (ZMod 3)) :=
      (tT.mul (cutTerm ι (treeEdgeCut P Q (fixedTreeEdge P) r))).sub
        (omtT.mul (cutTerm ι (twoOppCut x r S ∅)))
    let brV' (r : ZMod 3) (T' : Finset (ZMod 3)) :=
      (tT.mul (cutTerm ι (treeEdgeCut P Q (fixedTreeEdge P) r))).sub
        (omtT.mul (cutTerm ι (twoOppCut x r ∅ T')))
    let brUV' (r : ZMod 3) (S T' : Finset (ZMod 3)) :=
      ((((tT.mul (cutTerm ι (treeEdgeCut P Q (fixedTreeEdge P) r))).sub
          (omtT.mul (cutTerm ι (twoOppCut x r S ∅)))).sub
        (omtT.mul (cutTerm ι (twoOppCut x r ∅ T')))).add
        (omtT.mul (cutTerm ι (twoOppCut x r S T'))))
    let J' := ((brU' 1 {1}).add (brV' 1 {2})).add (((brV' 2 {1}).add (brU' 2 {2})).add
      ((brU' 0 {1}).add (brU' 0 {2})))
    let H' := ((brUV' 1 {1} {0, 2}).add (brUV' 1 {0, 1} {2})).add
      (((brUV' 2 {0, 2} {1}).add (brUV' 2 {2} {0, 1})).add
        ((brUV' 0 {1} {2}).add (brUV' 0 {2} {1})))
    let sPoly := (((Term.const 1).sub sT).pow 2).add
      (((Term.const 2).mul (sT.pow 2)).mul ((Term.const 1).sub sT))
    (absLe ((Term.const 2).mul ((m0.sub kU0).sub (denom.mul (sT.pow 12)))) (denom.mul aT)).and
    ((absLe ((Term.const 2).mul ((kU0.add kV0).sub ((Term.const 2).mul kUV0))) (denom.mul aT)).and
     (absLe (((Term.const 2).mul H').sub (tT.mul (((Term.const 2).mul J').sub
        ((denom.mul (sT.pow 10)).mul sPoly)))) (denom.mul (aT.pow 3)))))
  fIso.and (fSupp.and (fGuards.and (fForb.and (fTrip.and (fDisp.and (fTwoD.and
    (fIsol.and (fTree.and (fMr.and (fFull.and (fOneOpp.and fFive)))))))))))

private lemma holds_conj_map {α : Type*} (l : List α) (f : α → Formula) (env : ℕ → ℝ) :
    (Formula.conj (l.map f)).Holds env ↔ ∀ a ∈ l, (f a).Holds env := by
  simp [Formula.holds_conj]

/-- `passes ι` holds on `(y, a, ε, s)` iff `SiteRuler36Passes ι s a (y ∘ equivFin)`. -/
theorem holds_passes (y : Fin (massCount T) → ℝ) (a ε s : ℝ) (env : ℕ → ℝ) :
    (passes ι).Holds (joinEnv y (consEnv a (consEnv ε (consEnv s env)))) ↔
      SiteRuler36Passes ι s a (y ∘ Fintype.equivFin (Setoid T)) := by
  set env' := joinEnv y (consEnv a (consEnv ε (consEnv s env)))
  set μ : Setoid T → ℝ := y ∘ Fintype.equivFin (Setoid T)
  have hprob (E : Set (Setoid T)) : (prob E).eval env' = lawProb μ E := by
    rw [PolyList.eval_toTerm, eval_lawProbPoly]
    congr 1
    exact funext fun π => joinEnv_of_lt _ _ (Fintype.equivFin (Setoid T) π).isLt
  have hcomap (E : Set (Setoid (Fin 18 × Bool))) :
      (comapProb ι E).eval env' = lawProb (lawComap ι μ) E := by
    rw [comapProb, hprob, lawProb_lawComap]
  have hcut (c : RulerCut) : (cutTerm ι c).eval env' = cutMass (lawComap ι μ) c := hcomap _
  have ha : env' (massCount T) = a := joinEnv_add y _ 0
  have hs : env' (massCount T + 2) = s := joinEnv_add y _ 2
  have hsum_set : ∀ (S : Finset (ZMod 3)),
      (sumTerms (S.toList.map (twoPW (.var (massCount T + 2))))).eval env' =
        ∑ u ∈ S, (if u = 0 then 2 * s else 1 - s) := fun S => by
    rw [eval_sumTerms, List.map_map, sum_map_toList]
    refine sum_congr rfl fun u _ => by simp [eval_twoPW, hs]
  have hsum_z3 : ∀ (P Q : Fin 3) (e : Port18 × Port18),
      (sumTerms ((univ : Finset (ZMod 3)).toList.map fun r =>
          cutTerm ι (treeEdgeCut P Q e r))).eval env' =
        ∑ r : ZMod 3, cutMass (lawComap ι μ) (treeEdgeCut P Q e r) := fun P Q e => by
    rw [eval_sumTerms, List.map_map, sum_map_toList]
    refine sum_congr rfl fun r _ => hcut (treeEdgeCut P Q e r)
  simp only [passes, SiteRuler36Passes, Formula.holds_and, Formula.holds_eqZero,
    holds_conj_map, Formula.holds_le, Term.eval_neg, abs_le', Term.eval_sub, Term.eval_add,
    Term.eval_mul, Term.eval_pow,
    Term.eval_var, Term.eval_const, eval_patPowTerm, eval_twoPW, hprob, hcomap, hcut, ha, hs,
    hsum_set, hsum_z3, mem_toList, mem_filter, mem_univ, true_and, true_imp_iff, Int.cast_ofNat,
    Int.cast_one, sub_eq_zero, Prod.forall, and_imp]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun g => forall_congr' fun ch => forall_congr' fun pos =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [add_assoc]

/-- The `SetFormula` with one free variable `s` saying: `0 < s ≤ 1`, and for every `ε > 0` there
are `0 < a < ε` and `μ ∈ V` satisfying `SiteRuler36Passes ι s a μ`. -/
noncomputable def spectrum : SetFormula :=
  .and (.real ((Formula.pos (.var 0)).and (Formula.le (.var 0) (.const 1))))
    (.all (.or (.real (Formula.le (.var 0) (.const 0)))
      (.ex (.exN (massCount T) (.and (.mem (List.range (massCount T)))
        (.real (((Formula.pos (.var (massCount T))).and
          (.pos (.sub (.var (massCount T + 1)) (.var (massCount T))))).and (passes ι))))))))

/-- The spectrum formula defines exactly the reciprocals of positive integers. -/
theorem holds_spectrum_iff {V : Set (Setoid T → ℝ)} (h₁ : siteLaws T ⊆ V)
    (h₂ : V ⊆ closure (siteLaws T)) (s : ℝ) (env : ℕ → ℝ) :
    (spectrum ι).Holds V (consEnv s env) ↔ ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  have hmain : (spectrum ι).Holds V (consEnv s env) ↔ (0 < s ∧ s ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < ε ∧ ∃ μ ∈ V, SiteRuler36Passes ι s a μ := by
    simp only [spectrum, SetFormula.holds_and, SetFormula.holds_all, SetFormula.holds_or,
      SetFormula.holds_ex, SetFormula.holds_exN, SetFormula.holds_real, SetFormula.holds_mem,
      Formula.holds_and, Formula.holds_pos, Formula.holds_le, Term.eval_var, Term.eval_const,
      Term.eval_sub, consEnv, Int.cast_zero, Int.cast_one, holds_passes]
    refine and_congr_right fun _ => forall_congr' fun ε => ?_
    rw [or_iff_not_imp_left, not_le]
    refine imp_congr_right fun _ => exists_congr fun a => ?_
    have hy (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) : (fun p => joinEnv y c
        ((List.range (massCount T)).getD (Fintype.equivFin (Setoid T) p) 0)) =
          y ∘ Fintype.equivFin (Setoid T) := funext fun p => by
      have hp := (Fintype.equivFin (Setoid T) p).isLt
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range, joinEnv_of_lt _ _ hp]
      rfl
    have ha (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) :
        joinEnv y (consEnv a c) (massCount T) = a := joinEnv_add y _ 0
    have hε (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) :
        joinEnv y (consEnv a (consEnv ε c)) (massCount T + 1) = ε := joinEnv_add y _ 1
    simp only [hy, ha, hε, sub_pos]
    constructor
    · rintro ⟨y, hyV, ⟨ha0, haε⟩, hp⟩; exact ⟨ha0, haε, _, hyV, hp⟩
    · rintro ⟨ha0, haε, μ, hμ, hp⟩
      have hμy : (μ ∘ (Fintype.equivFin (Setoid T)).symm) ∘ Fintype.equivFin (Setoid T) = μ :=
        funext fun p => by simp
      exact ⟨μ ∘ (Fintype.equivFin (Setoid T)).symm, by rwa [hμy], ⟨ha0, haε⟩, by rwa [hμy]⟩
  rw [hmain]
  constructor
  · rintro ⟨⟨hs, hs1⟩, h⟩
    exact (forall_exists_siteRuler36Passes_iff h₁ h₂ ι hs hs1).1 h
  · rintro ⟨k, hk, rfl⟩
    have hs : 0 < (k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hk)
    have hs1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hk)
    exact ⟨⟨hs, hs1⟩, (forall_exists_siteRuler36Passes_iff h₁ h₂ ι hs hs1).2 ⟨k, hk, rfl⟩⟩

end SiteRuler36Formula

end Percolation.SmallDefinable
