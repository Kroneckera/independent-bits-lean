/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.RealClosed.TarskiQuery
public import Tarski.Algebra.Polynomial.SignDetermination
public import Tarski.FieldTheory.IsRealClosed.SamplePoints

/-!
# Solvability of a system in one variable

For lists `es` and `qs` of polynomials with symbolic coefficients (`Tarski.TermPoly`),
`TermPoly.solvable es qs` is a guarded case distinction on the parameters with Boolean values,
whose value in the branch that applies under `env` (with values in a real closed field `K`)
says whether the system `e = 0 (e ∈ es)`, `q > 0 (q ∈ qs)` has a solution in `K`
(`TermPoly.spec_solvable`).

The equations are replaced by the single equation `E = ∑ e² = 0` (`TermPoly.sumSq`).

* If `E` does not vanish, the system is solvable iff `E` has a root at which every `q` is
  positive, iff the sum of the Tarski queries of `E` and the products `∏_{q ∈ S} q ∏_{q ∉ S} q²`
  over the subsets `S` of `qs` (`TermPoly.subsetProducts`) is positive: the sum is `2 ^ |qs|`
  times the number of such roots (sign determination).
* If `E` vanishes, the system is solvable iff all `q` are positive somewhere, iff all `q` are
  positive at a root of the derivative of `∏ q` (which does not vanish), or at `+∞`, or at `-∞`
  (`Polynomial.exists_forall_mem_pos_iff`); the first condition is again a sum of Tarski
  queries, the other two are signs of leading coefficients.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.4,
  Lemma 2.90 and its proof, and §2.5.1.
-/

@[expose] public section

open Polynomial

namespace Tarski

namespace TermPoly

/-! ### Sign determination -/

/-- The products `∏_{q ∈ S} q · ∏_{q ∉ S} q²` over all subsets `S` of the positions of `l`. -/
def subsetProducts (l : List TermPoly) : List TermPoly :=
  l.foldr (fun q acc => acc.map (mul q) ++ acc.map (mul (mul q q))) [C (.const 1)]

/-- The subset products of a list of polynomials with symbolic coefficients evaluate to the subset
products of the evaluated polynomials. -/
theorem map_eval_subsetProducts {K : Type*} [CommRing K] (env : ℕ → K) (l : List TermPoly) :
    (subsetProducts l).map (eval env) = Polynomial.subsetProducts (l.map (eval env)) := by
  induction l with
  | nil => simp [subsetProducts]
  | cons q l ih =>
    have hcons : subsetProducts (q :: l) = (subsetProducts l).map (mul q) ++
        (subsetProducts l).map (mul (mul q q)) := rfl
    simp only [hcons, List.map_append, List.map_map, List.map_cons,
      Polynomial.subsetProducts_cons, ← ih]
    congr 1 <;> exact List.map_congr_left fun Q _ => by simp

/-- The sum of the symbolic Tarski queries of `E` and the subset products of `l`. -/
def taqSum (E : TermPoly) (l : List TermPoly) : Branch ℤ :=
  (Branch.traverse (taq E) (subsetProducts l)).map List.sum

theorem spec_taqSum {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (env : ℕ → K) (E : TermPoly) (l : List TermPoly) :
    Branch.Spec env (taqSum E l)
      (· = ((Polynomial.subsetProducts (l.map (eval env))).map fun Q =>
        tarskiQueryOn (eval env E) Q Set.univ).sum) := by
  refine Branch.Spec.map ((Branch.spec_traverse
    (R := fun Q v => v = tarskiQueryOn (eval env E) (eval env Q) Set.univ)
    fun Q _ => spec_taq env E Q).mono fun vs hvs => ?_)
  rw [← map_eval_subsetProducts, List.map_map]
  congr 1
  generalize subsetProducts l = L at hvs ⊢
  induction hvs with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, h, ih, Function.comp_apply]

/-! ### Signs at infinity -/

/-- The signs at `+∞` and at `-∞` of a polynomial (both `0` if it vanishes). -/
def infSigns (q : TermPoly) : Branch (ℤ × ℤ) :=
  (normalize q).bind fun q' => if q'.length = 0 then Branch.pure (0, 0) else
    (Branch.sign q'.lead).map fun σ => (σ, negInfSign q'.length σ)

theorem spec_infSigns {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (env : ℕ → K) (q : TermPoly) :
    Branch.Spec env (infSigns q) (· = ((SignType.sign (eval env q).leadingCoeff : ℤ),
      (SignType.sign ((-1) ^ (eval env q).natDegree * (eval env q).leadingCoeff) : ℤ))) := by
  refine Branch.Spec.bind (spec_normalize env q) fun q' ⟨hq, hlead, _⟩ => ?_
  split_ifs with hlen
  · refine Branch.spec_pure ?_
    rw [← hq, List.length_eq_zero_iff.mp hlen]
    simp
  · have hne : q'.lead.eval env ≠ 0 :=
      hlead.resolve_left (List.length_pos_iff.mp (Nat.pos_of_ne_zero hlen))
    refine Branch.Spec.map ((Branch.spec_sign env q'.lead).mono fun σ hσ => ?_)
    rw [hσ, negInfSign_eq hne, ← leadingCoeff_eval hne, hq]

/-- Whether all first components, and whether all second components, of a list of pairs of
integers are `1`. -/
def allOne (l : List (ℤ × ℤ)) : Bool × Bool :=
  l.foldr (fun σ b => (decide (σ.1 = 1) && b.1, decide (σ.2 = 1) && b.2)) (true, true)

theorem allOne_fst_eq_true (l : List (ℤ × ℤ)) : (allOne l).1 = true ↔ ∀ σ ∈ l, σ.1 = 1 := by
  induction l with
  | nil => simp [allOne]
  | cons a l ih =>
    have h : (allOne (a :: l)).1 = (decide (a.1 = 1) && (allOne l).1) := rfl
    rw [h, Bool.and_eq_true, ih, decide_eq_true_iff, List.forall_mem_cons]

theorem allOne_snd_eq_true (l : List (ℤ × ℤ)) : (allOne l).2 = true ↔ ∀ σ ∈ l, σ.2 = 1 := by
  induction l with
  | nil => simp [allOne]
  | cons a l ih =>
    have h : (allOne (a :: l)).2 = (decide (a.2 = 1) && (allOne l).2) := rfl
    rw [h, Bool.and_eq_true, ih, decide_eq_true_iff, List.forall_mem_cons]

/-! ### Solvability -/

/-- The sum of the squares of the polynomials of a list. -/
def sumSq (l : List TermPoly) : TermPoly := l.foldr (fun e acc => add (mul e e) acc) []

theorem eval_sumSq_eval_eq_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (env : ℕ → K) (l : List TermPoly) (x : K) :
    (eval env (sumSq l)).eval x = 0 ↔ ∀ e ∈ l, (eval env e).eval x = 0 := by
  have key : ∀ l : List TermPoly, (eval env (sumSq l)).eval x =
      (l.map fun e => (eval env e).eval x * (eval env e).eval x).sum := by
    intro l
    induction l with
    | nil => simp [sumSq]
    | cons a l ih =>
      have h : sumSq (a :: l) = add (mul a a) (sumSq l) := rfl
      rw [h, TermPoly.eval_add, Polynomial.eval_add, TermPoly.eval_mul, Polynomial.eval_mul, ih,
        List.map_cons, List.sum_cons]
  rw [key l]
  constructor
  · intro h e he
    have hnn : ∀ y ∈ l.map (fun e => (eval env e).eval x * (eval env e).eval x), 0 ≤ y := by
      intro y hy
      obtain ⟨e', _, rfl⟩ := List.mem_map.1 hy
      exact mul_self_nonneg _
    exact mul_self_eq_zero.1
      (List.all_zero_of_le_zero_le_of_sum_eq_zero hnn h (List.mem_map_of_mem he))
  · intro h
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    simp [h e he]

/-- Whether the system `e = 0 (e ∈ es)`, `q > 0 (q ∈ qs)` has a solution. -/
def solvable (es qs : List TermPoly) : Branch Bool :=
  (normalize (sumSq es)).bind fun E =>
    if E.length = 0 then
      (taqSum (derivative (prod qs)) qs).bind fun s =>
        (Branch.traverse infSigns qs).map fun σs =>
          decide (0 < s) || (allOne σs).1 || (allOne σs).2
    else (taqSum E qs).map fun s => decide (0 < s)

/-- **Solvability of a system in one variable**: in the branch that applies, the value of
`solvable es qs` says whether the system `e = 0 (e ∈ es)`, `q > 0 (q ∈ qs)` has a solution. -/
theorem spec_solvable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (env : ℕ → K) (es qs : List TermPoly) :
    Branch.Spec env (solvable es qs) fun b => b = true ↔
      ∃ x : K, (∀ e ∈ es, (eval env e).eval x = 0) ∧ ∀ q ∈ qs, 0 < (eval env q).eval x := by
  refine Branch.Spec.bind (spec_normalize env (sumSq es)) fun E ⟨hE, hlead, _⟩ => ?_
  split_ifs with hlen
  · -- the equations vanish identically: sample points of the positivity conditions
    have hE0 : eval env (sumSq es) = 0 := by
      rw [← hE, List.length_eq_zero_iff.mp hlen, eval_nil]
    have hes : ∀ x : K, ∀ e ∈ es, (eval env e).eval x = 0 := fun x =>
      (eval_sumSq_eval_eq_zero_iff env es x).1 (by rw [hE0, Polynomial.eval_zero])
    refine Branch.Spec.bind (spec_taqSum env _ qs) fun s hs => ?_
    refine Branch.Spec.map ((Branch.spec_traverse fun q _ => spec_infSigns env q).mono
      fun σs hσs => ?_)
    have hσ : σs = qs.map fun q => ((SignType.sign (eval env q).leadingCoeff : ℤ),
        (SignType.sign ((-1) ^ (eval env q).natDegree * (eval env q).leadingCoeff) : ℤ)) := by
      clear hs
      induction hσs with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, h, ih]
    subst hσ
    have hone : ∀ a : K, ((SignType.sign a : SignType) : ℤ) = 1 ↔ 0 < a := by
      intro a
      rcases lt_trichotomy a 0 with h | rfl | h
      · simp [sign_neg h, not_lt.mpr h.le]
      · simp
      · simp [sign_pos h, h]
    simp only [Bool.or_eq_true, decide_eq_true_iff, allOne_fst_eq_true, allOne_snd_eq_true,
      List.forall_mem_map, hone]
    rw [hs, ← exists_isRoot_forall_pos_iff, eval_derivative, eval_prod]
    simp only [List.forall_mem_map]
    have key := Polynomial.exists_forall_mem_pos_iff (qs.map (eval env))
    simp only [List.forall_mem_map] at key
    rw [or_assoc, ← key]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hes y, hy⟩, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
  · -- the equations do not vanish identically: sign determination at the roots of `∑ e²`
    have hne : E.lead.eval env ≠ 0 :=
      hlead.resolve_left (List.length_pos_iff.mp (Nat.pos_of_ne_zero hlen))
    have hE0 : eval env (sumSq es) ≠ 0 := hE ▸ eval_ne_zero hne
    refine Branch.Spec.map ((spec_taqSum env E qs).mono fun s hs => ?_)
    rw [decide_eq_true_iff, hs, ← exists_isRoot_forall_pos_iff, hE]
    simp only [IsRoot.def, eval_sumSq_eval_eq_zero_iff, ne_eq, hE0, not_false_eq_true,
      true_and, List.forall_mem_map]

/-! ### Quantifier-free guards and primitive recursiveness -/

theorem isQF_solvable (es qs : List TermPoly) : (solvable es qs).IsQF := by
  have htaqSum : ∀ E l, (taqSum E l).IsQF := fun E _ =>
    (Branch.isQF_traverse (isQF_taq E) _).map _
  have hinf : ∀ q, (infSigns q).IsQF := fun q => by
    refine (isQF_normalize q).bind fun q' => ?_
    split_ifs
    · exact Branch.isQF_pure _
    · exact (Branch.isQF_sign _).map _
  refine (isQF_normalize _).bind fun E => ?_
  split_ifs
  · exact (htaqSum _ _).bind fun _ => (Branch.isQF_traverse hinf qs).map _
  · exact (htaqSum _ _).map _

theorem primrec_subsetProducts : Primrec subsetProducts := by
  have hA : Primrec fun p : TermPoly × List TermPoly => p.2.map fun Q => mul p.1 Q :=
    Primrec.list_map Primrec.snd (TermPoly.primrec₂_mul.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd)
  have hB : Primrec fun p : TermPoly × List TermPoly =>
      p.2.map fun Q => mul (mul p.1 p.1) Q :=
    Primrec.list_map Primrec.snd (TermPoly.primrec₂_mul.comp
      (TermPoly.primrec₂_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      Primrec.snd)
  have hstep : Primrec₂ (fun (_ : List TermPoly) (p : TermPoly × List TermPoly) =>
      p.2.map (fun Q => mul p.1 Q) ++ p.2.map (fun Q => mul (mul p.1 p.1) Q)) :=
    Primrec.list_append.comp (hA.comp Primrec.snd) (hB.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const [C (.const 1)]) hstep

theorem primrec₂_taqSum : Primrec₂ taqSum := by
  have hT : Primrec fun c : TermPoly × List TermPoly =>
      Branch.traverse (taq c.1) (subsetProducts c.2) :=
    Branch.primrec_traverse
      (Primrec₂.mk (primrec₂_taq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (primrec_subsetProducts.comp Primrec.snd)
  exact Primrec₂.mk (Branch.primrec_map hT (Primrec₂.mk (Primrec.int_list_sum.comp Primrec.snd)))

theorem primrec_infSigns : Primrec infSigns := by
  have hmap : Primrec fun q : TermPoly =>
      (Branch.sign q.lead).map fun σ => (σ, negInfSign q.length σ) :=
    Branch.primrec_map (Branch.primrec_sign.comp primrec_lead) (Primrec₂.mk (Primrec.pair
      Primrec.snd (primrec_negInfSign.comp (Primrec.pair (Primrec.list_length.comp Primrec.fst)
        Primrec.snd))))
  exact Branch.primrec_bind primrec_normalize (Primrec₂.mk ((Primrec.ite
    (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Branch.primrec_pure.comp (Primrec.const _)) hmap).comp Primrec.snd))

theorem primrec_sumSq : Primrec sumSq := by
  have h1 : Primrec fun p : TermPoly × TermPoly => mul p.1 p.1 :=
    TermPoly.primrec₂_mul.comp Primrec.fst Primrec.fst
  have hstep : Primrec₂ (fun (_ : List TermPoly) (p : TermPoly × TermPoly) =>
      add (mul p.1 p.1) p.2) :=
    TermPoly.primrec₂_add.comp (h1.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const ([] : TermPoly)) hstep

/-- Whether all first components, and whether all second components, of a list of pairs of
integers are `1`, as a primitive recursive function. -/
theorem primrec_allOne : Primrec allOne := by
  have h1 : Primrec fun p : (ℤ × ℤ) × (Bool × Bool) => decide (p.1.1 = 1) && p.2.1 :=
    Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  have h2 : Primrec fun p : (ℤ × ℤ) × (Bool × Bool) => decide (p.1.2 = 1) && p.2.2 :=
    Primrec.and.comp (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ (fun (_ : List (ℤ × ℤ)) (p : (ℤ × ℤ) × (Bool × Bool)) =>
      (decide (p.1.1 = 1) && p.2.1, decide (p.1.2 = 1) && p.2.2)) :=
    Primrec.pair (h1.comp Primrec.snd) (h2.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.id (Primrec.const ((true, true) : Bool × Bool)) hstep

theorem primrec₂_solvable : Primrec₂ solvable := by
  -- the two branches, on `((es, qs), E)`
  have hqs : Primrec fun x : (List TermPoly × List TermPoly) × TermPoly => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hB1 : Primrec fun x : (List TermPoly × List TermPoly) × TermPoly =>
      (taqSum (derivative (prod x.1.2)) x.1.2).bind fun s =>
        (Branch.traverse infSigns x.1.2).map fun σs =>
          decide (0 < s) || (allOne σs).1 || (allOne σs).2 := by
    refine Branch.primrec_bind
      (primrec₂_taqSum.comp (primrec_derivative.comp (primrec_prod.comp hqs)) hqs) ?_
    refine Primrec₂.mk (Branch.primrec_map (Branch.primrec_traverse
      (Primrec₂.mk (primrec_infSigns.comp Primrec.snd)) (hqs.comp Primrec.fst)) (Primrec₂.mk ?_))
    exact Primrec.or.comp (Primrec.or.comp
      (Primrec.int_lt.decide.comp (Primrec.const 0) (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (primrec_allOne.comp Primrec.snd)))
      (Primrec.snd.comp (primrec_allOne.comp Primrec.snd))
  have hB2 : Primrec fun x : (List TermPoly × List TermPoly) × TermPoly =>
      (taqSum x.2 x.1.2).map fun s => decide (0 < s) :=
    Branch.primrec_map (primrec₂_taqSum.comp Primrec.snd hqs)
      (Primrec₂.mk (Primrec.int_lt.decide.comp (Primrec.const 0) Primrec.snd))
  exact Primrec₂.mk (Branch.primrec_bind (primrec_normalize.comp (primrec_sumSq.comp Primrec.fst))
    (Primrec₂.mk (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.const 0)) hB1 hB2)))

end TermPoly

end Tarski
