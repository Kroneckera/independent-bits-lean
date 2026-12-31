/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Halting
public import Percolation.Undecidability.Decidable.FormulaValidity
public import Percolation.Undecidability.Definability.SetFormula
public import Percolation.Undecidability.Hub.Spectrum
public import Percolation.Undecidability.Reduction.Equations

/-!
# The integers are definable from the laws of hub networks

Let `V` be a set between the laws of hub networks with a finite set `T` of at least four terminals
and the closure of these laws. Formulas with `V` (`SetFormula`) are built from polynomial equations
and inequalities with integer coefficients and from statements "this vector lies in `V`" by "and",
"or", "not" and quantifiers over real numbers.

* `isDefinableFrom_inv_natCast`, `isDefinableFrom_intCast`: the set `{1, 1/2, 1/3, …}` and the set
  of the integers are definable from `V`.
* `not_isSemialgebraicSet_of_hubLaws_subset`: `V` is not semialgebraic, even with real parameters.
* `not_computablePred_setFormula_holds`: no algorithm decides for every sentence with `V` whether it
  is true.

The formula for the reciprocals of the integers says that laws in `V` satisfy the conditions of the
four-terminal register for arbitrarily small scales (`forall_exists_hubPasses_iff`).
-/

@[expose] public section

open Finset Tarski
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

variable {T : Type*} [Finite T]

/-! ### The formula of the register -/

namespace HubFormula

/-- The probability of an event as a polynomial in the masses. -/
noncomputable def eventMass (E : Set (Setoid T)) : PolyList (Setoid T) := by
  classical exact (univ.filter (· ∈ E)).toList.map fun π => (1, [π])

/-- The value of the polynomial of an event is its probability. -/
theorem eval_eventMass (E : Set (Setoid T)) (μ : Setoid T → ℝ) :
    (eventMass E).eval μ = lawProb μ E := by
  classical
  simp only [eventMass, PolyList.eval, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Int.cast_one, one_mul, sum_map_toList, sum_filter,
    lawProb_def, Set.indicator_apply]

/-- The number of the partitions of `T`, the number of the coordinates of a law. -/
noncomputable abbrev massCount (T : Type*) [Finite T] : ℕ := Fintype.card (Setoid T)

/-- The term of the probability of an event, when the masses are the variables `0, 1, …`. -/
noncomputable def prob (E : Set (Setoid T)) : Term :=
  (eventMass E).toTerm fun π => (Fintype.equivFin (Setoid T) π : ℕ)

/-- The formula `|x| ≤ y` for terms `x`, `y`. -/
def absLe (x y : Term) : Formula :=
  (Formula.le x y).and (Formula.le x.neg y)

/-- The formula `absLe` says `|x| ≤ y`. -/
theorem holds_absLe (x y : Term) (env : ℕ → ℝ) :
    (absLe x y).Holds env ↔ |x.eval env| ≤ y.eval env := by
  rw [absLe, Formula.holds_and, Formula.holds_le, Formula.holds_le, Term.eval_neg, abs_le']

variable (ι : Fin 4 ↪ T)

/-- The conditions `HubPasses ι s r μ` as a formula. The masses of `μ` are the first variables; then
follow `r`, a bound for `r`, and `s`. -/
noncomputable def passes : Formula :=
  let r : Term := .var (massCount T)
  let s : Term := .var (massCount T + 2)
  (Formula.eqZero (prob {π | ∃ i ∈ Set.range ι, ∃ j ∉ Set.range ι, π i j})).and
    ((Formula.conj (((univ : Finset (Finset (Fin 4))).filter fun B => 2 ≤ #B).toList.map fun B =>
      absLe ((prob {π | ∀ i ∈ B.map ι, ∀ j ∈ B.map ι, π i j}).sub
        ((r.pow (2 * #B)).mul (s.pow (#B - 1)))) (r.pow (2 * #B + 1)))).and
      (absLe (((prob {π | π (ι 0) (ι 1) ∧ π (ι 2) (ι 3)}).sub ((prob {π | π (ι 0) (ι 1)}).mul
        (prob {π | π (ι 2) (ι 3)}))).sub ((((Term.const 8).mul (r.pow 10)).mul (s.pow 3)).mul
          ((Term.const 1).sub s))) (r.pow 11)))

/-- The formula `passes` says `HubPasses`. -/
theorem holds_passes (y : Fin (massCount T) → ℝ) (r ε s : ℝ) (env : ℕ → ℝ) :
    (passes ι).Holds (joinEnv y (consEnv r (consEnv ε (consEnv s env)))) ↔
      HubPasses ι s r (y ∘ Fintype.equivFin (Setoid T)) := by
  set env' := joinEnv y (consEnv r (consEnv ε (consEnv s env)))
  have hprob (E : Set (Setoid T)) :
      (prob E).eval env' = lawProb (y ∘ Fintype.equivFin (Setoid T)) E := by
    rw [prob, PolyList.eval_toTerm, eval_eventMass]
    congr 1
    exact funext fun π => joinEnv_of_lt _ _ (Fintype.equivFin (Setoid T) π).isLt
  have hr : env' (massCount T) = r := joinEnv_add y _ 0
  have hs : env' (massCount T + 2) = s := joinEnv_add y _ 2
  simp only [passes, Formula.holds_and, Formula.holds_eqZero, Formula.holds_conj, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, holds_absLe, Term.eval_sub,
    Term.eval_mul, Term.eval_pow, Term.eval_var, Term.eval_const, hprob, hr, hs, mem_toList,
    mem_filter, mem_univ, true_and, HubPasses, blockProb_def, pairCov_def, connProb_def,
    Int.cast_ofNat, Int.cast_one]

/-- The formula with `V` and the free variable `s` that says: `0 < s ≤ 1`, and for every `ε > 0`
there are a number `r` with `0 < r < ε` and a vector in `V` that satisfies the conditions of the
register. -/
noncomputable def spectrum : SetFormula :=
  .and (.real ((Formula.pos (.var 0)).and (Formula.le (.var 0) (.const 1))))
    (.all (.or (.real (Formula.le (.var 0) (.const 0)))
      (.ex (.exN (massCount T) (.and (.mem (List.range (massCount T)))
        (.real (((Formula.pos (.var (massCount T))).and
          (.pos (.sub (.var (massCount T + 1)) (.var (massCount T))))).and (passes ι))))))))

variable {V : Set (Setoid T → ℝ)}

/-- **The formula `spectrum` describes the reciprocals of the positive integers.** -/
theorem holds_spectrum_iff (h₁ : hubLaws T ⊆ V) (h₂ : V ⊆ closure (hubLaws T)) (s : ℝ)
    (env : ℕ → ℝ) :
    (spectrum ι).Holds V (consEnv s env) ↔ ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  have hmain : (spectrum ι).Holds V (consEnv s env) ↔ (0 < s ∧ s ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ μ ∈ V, HubPasses ι s r μ := by
    simp only [spectrum, SetFormula.holds_and, SetFormula.holds_all, SetFormula.holds_or,
      SetFormula.holds_ex, SetFormula.holds_exN, SetFormula.holds_real, SetFormula.holds_mem,
      Formula.holds_and, Formula.holds_pos, Formula.holds_le, Term.eval_var, Term.eval_const,
      Term.eval_sub, consEnv, Int.cast_zero, Int.cast_one, holds_passes]
    refine and_congr_right fun _ => forall_congr' fun ε => ?_
    rw [or_iff_not_imp_left, not_le]
    refine imp_congr_right fun _ => exists_congr fun r => ?_
    -- the first variables are the coordinates of a vector `y`
    have hy (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) : (fun a => joinEnv y c
        ((List.range (massCount T)).getD (Fintype.equivFin (Setoid T) a) 0)) =
          y ∘ Fintype.equivFin (Setoid T) := funext fun a => by
      have ha := (Fintype.equivFin (Setoid T) a).isLt
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range, joinEnv_of_lt _ _ ha]
      rfl
    have hr (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) :
        joinEnv y (consEnv r c) (massCount T) = r := joinEnv_add y _ 0
    have hε (y : Fin (massCount T) → ℝ) (c : ℕ → ℝ) :
        joinEnv y (consEnv r (consEnv ε c)) (massCount T + 1) = ε := joinEnv_add y _ 1
    simp only [hy, hr, hε, sub_pos]
    constructor
    · rintro ⟨y, hyV, ⟨hr0, hrε⟩, hp⟩
      exact ⟨hr0, hrε, _, hyV, hp⟩
    · rintro ⟨hr0, hrε, μ, hμ, hp⟩
      have hμy : (μ ∘ (Fintype.equivFin (Setoid T)).symm) ∘ Fintype.equivFin (Setoid T) = μ :=
        funext fun a => by simp
      exact ⟨μ ∘ (Fintype.equivFin (Setoid T)).symm, by rwa [hμy], ⟨hr0, hrε⟩, by rwa [hμy]⟩
  rw [hmain]
  constructor
  · rintro ⟨⟨hs, hs1⟩, h⟩
    exact (forall_exists_hubPasses_iff h₁ h₂ ι hs hs1).1 h
  · rintro ⟨k, hk, rfl⟩
    have hs : 0 < (k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hk)
    have hs1 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hk)
    exact ⟨⟨hs, hs1⟩, (forall_exists_hubPasses_iff h₁ h₂ ι hs hs1).2 ⟨k, hk, rfl⟩⟩

/-- The formula with `V` that says: the variable `j` is a positive integer, that is, the reciprocal
of a number that satisfies `spectrum`. -/
noncomputable def isPosInt (j : ℕ) : SetFormula :=
  .ex (.and (.real (.eqZero (.sub (.mul (.var (j + 1)) (.var 0)) (.const 1)))) (spectrum ι))

/-- The formula `isPosInt` describes the positive integers. -/
theorem holds_isPosInt_iff (h₁ : hubLaws T ⊆ V) (h₂ : V ⊆ closure (hubLaws T)) (j : ℕ)
    (env : ℕ → ℝ) : (isPosInt ι j).Holds V env ↔ ∃ k : ℕ, 0 < k ∧ env j = k := by
  simp only [isPosInt, SetFormula.holds_ex, SetFormula.holds_and, SetFormula.holds_real,
    holds_spectrum_iff ι h₁ h₂, Formula.holds_eqZero, Term.eval_sub, Term.eval_mul, Term.eval_var,
    Term.eval_const, consEnv, Int.cast_one, sub_eq_zero]
  constructor
  · rintro ⟨s, hs, k, hk, rfl⟩
    exact ⟨k, hk, by simpa using eq_inv_of_mul_eq_one_left hs⟩
  · rintro ⟨k, hk, hj⟩
    exact ⟨(k : ℝ)⁻¹, by rw [hj, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk.ne')], k, hk, rfl⟩

/-- The sentence with `V` that says: the polynomial `Q` in nine unknowns has a zero in positive
integers. -/
noncomputable def hasZero (Q : PolyList ℕ) : SetFormula :=
  .exN 9 (.and (.real (.eqZero (Q.toTerm id)))
    ((List.range 9).foldr (fun j φ => .and (isPosInt ι j) φ) (.real .top)))

/-- The sentence `hasZero` is true if and only if the polynomial has a zero in positive
integers. -/
theorem holds_hasZero_iff (h₁ : hubLaws T ⊆ V) (h₂ : V ⊆ closure (hubLaws T)) {Q : PolyList ℕ}
    (hQ : Q.UsesOnly {i | i < 9}) (env : ℕ → ℝ) : (hasZero ι Q).Holds V env ↔
      Q.HasPosRoot := by
  have hfold (l : List ℕ) (env : ℕ → ℝ) :
      (l.foldr (fun j φ => SetFormula.and (isPosInt ι j) φ) (.real .top)).Holds V env ↔
        ∀ j ∈ l, ∃ k : ℕ, 0 < k ∧ env j = k := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, holds_isPosInt_iff ι h₁ h₂]
  simp only [hasZero, SetFormula.holds_exN, SetFormula.holds_and, SetFormula.holds_real,
    Formula.holds_eqZero, PolyList.eval_toTerm, Function.comp_id, hfold, List.mem_range,
    PolyList.hasPosRoot_iff ℝ]
  constructor
  · rintro ⟨x, h0, hx⟩
    choose! z hz hxz using hx
    refine ⟨fun i => if i < 9 then z i else 1, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      exacts [hz i hi, one_pos]
    · rw [← h0]
      refine hQ.eval_congr fun i (hi : i < 9) => ?_
      dsimp only
      rw [ite_eq_left hi, hxz i hi]
  · rintro ⟨z, hz, h0⟩
    refine ⟨fun i => z i, ?_, fun j hj => ⟨z j, hz j, joinEnv_of_lt _ _ hj⟩⟩
    rw [← h0]
    exact hQ.eval_congr fun i (hi : i < 9) => joinEnv_of_lt _ _ hi

/-- The sentence `hasZero` is primitive recursive in the polynomial. -/
theorem primrec_hasZero : Primrec (hasZero ι) :=
  (SetFormula.primrec_exN 9).comp (SetFormula.primrec₂_and.comp (SetFormula.primrec_real.comp
    (Formula.primrec_eqZero.comp (PolyList.primrec_toTerm Primrec.id))) (Primrec.const _))

end HubFormula

open HubFormula

/-! ### The integers -/

variable {V : Set (Setoid T → ℝ)}

/-- **The reciprocals of the positive integers are definable** from every set `V` between the laws
of hub networks with at least four terminals and their closure. -/
theorem isDefinableFrom_inv_natCast (hT : 4 ≤ Nat.card T) (h₁ : hubLaws T ⊆ V)
    (h₂ : V ⊆ closure (hubLaws T)) :
    IsDefinableFrom V {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = (k : ℝ)⁻¹} := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  exact ⟨spectrum ι, holds_spectrum_iff ι h₁ h₂⟩

/-- **The integers are definable** from every set `V` between the laws of hub networks with at least
four terminals and their closure. -/
theorem isDefinableFrom_intCast (hT : 4 ≤ Nat.card T) (h₁ : hubLaws T ⊆ V)
    (h₂ : V ⊆ closure (hubLaws T)) : IsDefinableFrom V (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  -- `x = 0`, or `(x s) ^ 2 = 1` for the reciprocal `s` of a positive integer
  refine ⟨.or (.real (.eqZero (.var 0))) (.ex (.and (.real (.eqZero (.sub
    (.pow (.mul (.var 1) (.var 0)) 2) (.const 1)))) (spectrum ι))), fun x env => ?_⟩
  simp only [SetFormula.holds_or, SetFormula.holds_ex, SetFormula.holds_and, SetFormula.holds_real,
    holds_spectrum_iff ι h₁ h₂, Formula.holds_eqZero, Term.eval_sub, Term.eval_pow, Term.eval_mul,
    Term.eval_var, Term.eval_const, consEnv, Int.cast_one, sub_eq_zero]
  constructor
  · rintro (rfl | ⟨s, hs, k, hk, rfl⟩)
    · exact ⟨0, Int.cast_zero⟩
    · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hs) with h | h
      · exact ⟨k, by field_simp at h; simp [h]⟩
      · exact ⟨-k, by field_simp at h; simp [h]⟩
  · rintro ⟨z, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact Or.inl Int.cast_zero
    · refine Or.inr ⟨((z.natAbs : ℕ) : ℝ)⁻¹, ?_, z.natAbs, Int.natAbs_pos.2 hz, rfl⟩
      have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.2 hz
      rw [Nat.cast_natAbs, Int.cast_abs, mul_pow, inv_pow, sq_abs]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hz')

/-- **The laws of hub networks are not semialgebraic**: no set between the laws of hub networks with
at least four terminals and their closure is semialgebraic, even with real parameters. -/
theorem not_isSemialgebraicSet_of_hubLaws_subset (hT : 4 ≤ Nat.card T) (h₁ : hubLaws T ⊆ V)
    (h₂ : V ⊆ closure (hubLaws T)) : ¬IsSemialgebraicSet ℝ V := fun hV =>
  not_isSemialgebraicSet_inv_natCast
    (isSemialgebraicSet_of_isDefinableFrom hV (isDefinableFrom_inv_natCast hT h₁ h₂))

/-- **Sentences about the laws of hub networks are undecidable.** Let `V` be a set between the laws
of hub networks with at least four terminals and their closure. No algorithm decides for every
sentence with `V` whether it is true. (The theorem speaks about the formulas that are true for all
values of their free variables; the formulas in the proof have no free variables.) -/
theorem not_computablePred_setFormula_holds (hT : 4 ≤ Nat.card T) (h₁ : hubLaws T ⊆ V)
    (h₂ : V ⊆ closure (hubLaws T)) :
    ¬ComputablePred fun φ : SetFormula => ∀ env : ℕ → ℝ, φ.Holds V env := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_fin_of_le_natCard hT
  -- the programs that halt as equations in nine unknowns
  obtain ⟨g, hU⟩ := exists_equationsUniversal_nine
  obtain ⟨P, hP, hPj, hW⟩ := hU _ Nat.Partrec.Code.rePred_haltSet
  refine Nat.Partrec.Code.not_computablePred_of_manyOneReducible
    ⟨fun e => hasZero ι (P e), (primrec_hasZero ι).to_comp.comp hP, fun e => ?_⟩
  simp only [holds_hasZero_iff ι h₁ h₂ (hPj e).1, forall_const]
  exact hW e

end Percolation
