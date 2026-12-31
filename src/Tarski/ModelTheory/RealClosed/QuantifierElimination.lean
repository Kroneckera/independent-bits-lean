/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.RealClosed.Solvable
public import Tarski.StatementsRealClosed

/-!
# Effective quantifier elimination for real closed fields

`Tarski.Formula.qe` sends every formula of ordered rings to a quantifier-free formula equivalent
to it in every real closed ordered field under every environment (`Tarski.Formula.holds_qe`), and
is primitive recursive, hence computable. This proves `Tarski.EffectiveQE`
(`Tarski.effectiveQE`).

The map `qe` eliminates the quantifiers from the inside out (`Tarski.Formula.fold`). To eliminate
`∃ x` in front of a quantifier-free formula `φ` (`Tarski.Formula.elimEx`):

* `φ` and its negation are put in disjunctive normal form, as lists of systems of equations
  `t = 0` and positivity conditions `t > 0` (`Tarski.Formula.dnf`); negated atoms are
  `t ≠ 0 ↔ t > 0 ∨ -t > 0` and `¬ t > 0 ↔ t = 0 ∨ -t > 0`;
* `∃ x` distributes over the disjunction; for each system, the terms are polynomials in
  `x = var 0` with coefficients in the other variables (`Tarski.Term.toTermPoly`), and the
  solvability of the system is a guarded case distinction on the coefficients
  (`Tarski.TermPoly.solvable`), whose guards with value `true` give a quantifier-free formula
  (`Tarski.Branch.toFormula`).

The algorithm, and its correctness, are uniform in the real closed field: the same formula works
for all of them.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1,
  Theorem 2.94 (quantifier elimination over real closed fields, by an effective construction).
* [C. Cohen, A. Mahboubi, *Formal proofs in real algebraic geometry*][cohen12].
* A. Tarski, *A decision method for elementary algebra and geometry* (1951).
-/

@[expose] public section

namespace Tarski

namespace Formula

/-! ### Disjunctive normal form -/

/-- A system of equations `t = 0` (first list) and positivity conditions `t > 0` (second list). -/
abbrev System := List Term × List Term

/-- An environment satisfies a system. -/
def SystemHolds {K : Type*} [CommRing K] [LT K] (env : ℕ → K) (c : System) : Prop :=
  (∀ t ∈ c.1, t.eval env = 0) ∧ ∀ t ∈ c.2, 0 < t.eval env

/-- The conjunction of two disjunctions of systems. -/
def dnfAnd (d e : List System) : List System :=
  d.flatMap fun c => e.map fun c' => (c.1 ++ c'.1, c.2 ++ c'.2)

/-- Disjunctive normal forms of a quantifier-free formula and of its negation. -/
def dnf (φ : Formula) : List System × List System :=
  φ.fold (fun t => ([([t], [])], [([], [t]), ([], [t.neg])]))
    (fun t => ([([], [t])], [([t], []), ([], [t.neg])]))
    (fun d => (d.2, d.1)) (fun d e => (dnfAnd d.1 e.1, d.2 ++ e.2)) (fun _ => ([], []))

theorem holds_iff_dnf {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (env : ℕ → K) {φ : Formula} (hφ : φ.IsQF) :
    (φ.Holds env ↔ ∃ c ∈ φ.dnf.1, SystemHolds env c) ∧
      (¬φ.Holds env ↔ ∃ c ∈ φ.dnf.2, SystemHolds env c) := by
  induction φ with
  | eqZero t =>
    refine ⟨?_, ?_⟩
    · simp [dnf, fold, SystemHolds]
    · simp only [holds_eqZero, dnf, fold, List.mem_cons, List.not_mem_nil, or_false, SystemHolds,
        exists_eq_or_imp, IsEmpty.forall_iff, implies_true, forall_eq, true_and, ↓existsAndEq,
        Term.eval_neg, Left.neg_pos_iff, lt_or_lt_iff_ne, ne_eq]
      exact not_congr eq_comm
  | pos t =>
    refine ⟨?_, ?_⟩
    · simp [dnf, fold, SystemHolds]
    · simp only [holds_pos, not_lt, dnf, fold, List.mem_cons, List.not_mem_nil, or_false,
        SystemHolds, exists_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true,
        ↓existsAndEq, Term.eval_neg, Left.neg_pos_iff, true_and]
      exact le_iff_eq_or_lt
  | not φ ih =>
    obtain ⟨h₁, h₂⟩ := ih hφ
    exact ⟨h₂, not_not.trans h₁⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨hφ₁, hφ₂⟩ := ihφ hφ.1
    obtain ⟨hψ₁, hψ₂⟩ := ihψ hφ.2
    have happ : ∀ c c' : System, SystemHolds env (c.1 ++ c'.1, c.2 ++ c'.2) ↔
        SystemHolds env c ∧ SystemHolds env c' := fun c c' => by
      simp only [SystemHolds, List.forall_mem_append]
      exact and_and_and_comm
    change (φ.Holds env ∧ ψ.Holds env ↔ ∃ c ∈ dnfAnd φ.dnf.1 ψ.dnf.1, SystemHolds env c) ∧
      (¬(φ.Holds env ∧ ψ.Holds env) ↔ ∃ c ∈ φ.dnf.2 ++ ψ.dnf.2, SystemHolds env c)
    refine ⟨?_, ?_⟩
    · simp only [dnfAnd, List.mem_flatMap, List.mem_map]
      rw [hφ₁, hψ₁]
      constructor
      · rintro ⟨⟨c, hc, hcx⟩, ⟨c', hc', hc'x⟩⟩
        exact ⟨_, ⟨c, hc, c', hc', rfl⟩, (happ c c').2 ⟨hcx, hc'x⟩⟩
      · rintro ⟨_, ⟨c, hc, c', hc', rfl⟩, h⟩
        exact ⟨⟨c, hc, ((happ c c').1 h).1⟩, ⟨c', hc', ((happ c c').1 h).2⟩⟩
    · rw [not_and_or, hφ₂, hψ₂]
      simp only [List.mem_append]
      constructor
      · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
        exacts [⟨c, Or.inl hc, h⟩, ⟨c, Or.inr hc, h⟩]
      · rintro ⟨c, hc | hc, h⟩
        exacts [Or.inl ⟨c, hc, h⟩, Or.inr ⟨c, hc, h⟩]
  | ex φ _ => exact hφ.elim

/-! ### Elimination of one existential quantifier -/

/-- A quantifier-free formula equivalent to `ex φ`, for a quantifier-free formula `φ`. -/
def elimEx (φ : Formula) : Formula :=
  disj (φ.dnf.1.map fun c =>
    (TermPoly.solvable (c.1.map Term.toTermPoly) (c.2.map Term.toTermPoly)).toFormula)

theorem isQF_elimEx (φ : Formula) : (elimEx φ).IsQF :=
  isQF_disj fun ψ hψ => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hψ
    exact Branch.IsQF.toFormula (TermPoly.isQF_solvable _ _)

theorem holds_elimEx {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (env : ℕ → K) {φ : Formula} (hφ : φ.IsQF) :
    (elimEx φ).Holds env ↔ (ex φ).Holds env := by
  have hc : ∀ c : System, (TermPoly.solvable (c.1.map Term.toTermPoly)
      (c.2.map Term.toTermPoly)).toFormula.Holds env ↔ ∃ x, SystemHolds (consEnv x env) c := by
    intro c
    rw [Branch.holds_toFormula (TermPoly.spec_solvable env _ _)]
    simp only [List.forall_mem_map, Term.eval_toTermPoly, SystemHolds]
  rw [elimEx, holds_disj, holds_ex]
  simp only [List.mem_map, exists_exists_and_eq_and, hc]
  constructor
  · rintro ⟨c, hc, x, hx⟩
    exact ⟨x, (holds_iff_dnf _ hφ).1.2 ⟨c, hc, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨c, hc, hcx⟩ := (holds_iff_dnf _ hφ).1.1 hx
    exact ⟨c, hc, x, hcx⟩

/-! ### Quantifier elimination -/

/-- **Quantifier elimination**: eliminate the quantifiers from the inside out. -/
def qe : Formula → Formula := fold eqZero pos not and elimEx

theorem isQF_qe (φ : Formula) : (qe φ).IsQF := by
  induction φ with
  | eqZero t => trivial
  | pos t => trivial
  | not φ ih => exact ih
  | and φ ψ hφ hψ => exact ⟨hφ, hψ⟩
  | ex φ _ => exact isQF_elimEx _

/-- **Quantifier elimination for real closed fields.** -/
theorem holds_qe {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (env : ℕ → K) (φ : Formula) : (qe φ).Holds env ↔ φ.Holds env := by
  induction φ generalizing env with
  | eqZero t => exact Iff.rfl
  | pos t => exact Iff.rfl
  | not φ ih => exact not_congr (ih env)
  | and φ ψ hφ hψ => exact and_congr (hφ env) (hψ env)
  | ex φ ih =>
    change (elimEx (qe φ)).Holds env ↔ _
    rw [holds_elimEx env (isQF_qe φ)]
    exact exists_congr fun x => ih _

/-- The conjunction of two disjunctive normal forms is primitive recursive. -/
private theorem primrec₂_dnfAnd : Primrec₂ dnfAnd := by
  have hin : Primrec fun r : (List System × List System) × System =>
      r.1.2.map fun c' : System => (r.2.1 ++ c'.1, r.2.2 ++ c'.2) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst) (Primrec₂.mk (Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))))
  have hflat : Primrec fun p : List System × List System =>
      p.1.flatMap fun c : System => p.2.map fun c' : System => (c.1 ++ c'.1, c.2 ++ c'.2) :=
    Primrec.list_flatMap Primrec.fst
      (Primrec₂.mk (f := fun (p : List System × List System) (c : System) =>
        p.2.map fun c' : System => (c.1 ++ c'.1, c.2 ++ c'.2)) hin)
  exact Primrec₂.mk hflat

/-- The disjunctive normal forms are primitive recursive: a fold with the cases of `dnf`. -/
theorem primrec_dnf : Primrec dnf := by
  have hs : Primrec fun t : Term => [t] := Primrec.list_cons.comp Primrec.id (Primrec.const [])
  have hn : Primrec fun _ : Term => ([] : List Term) := Primrec.const []
  have h1 {f : Term → System} (hf : Primrec f) : Primrec fun t => [f t] :=
    Primrec.list_cons.comp hf (Primrec.const [])
  have h2 {f g : Term → System} (hf : Primrec f) (hg : Primrec g) : Primrec fun t => [f t, g t] :=
    Primrec.list_cons.comp hf (h1 hg)
  have hneg : Primrec fun t : Term => (([] : List Term), [t.neg]) :=
    Primrec.pair hn (hs.comp Term.primrec_neg)
  have hE : Primrec fun t : Term => (([(([t] : List Term), ([] : List Term))] : List System),
      [(([] : List Term), [t]), (([] : List Term), [t.neg])]) :=
    Primrec.pair (h1 (Primrec.pair hs hn)) (h2 (Primrec.pair hn hs) hneg)
  have hP : Primrec fun t : Term => (([(([] : List Term), [t])] : List System),
      [(([t] : List Term), ([] : List Term)), (([] : List Term), [t.neg])]) :=
    Primrec.pair (h1 (Primrec.pair hn hs)) (h2 (Primrec.pair hs hn) hneg)
  have h := primrec_fold (α := Unit) (σ := List System × List System)
    (fe := fun _ t => ([([t], ([] : List Term))],
      [(([] : List Term), [t]), (([] : List Term), [t.neg])]))
    (fp := fun _ t => ([(([] : List Term), [t])],
      [(([t] : List Term), ([] : List Term)), (([] : List Term), [t.neg])]))
    (fn := fun _ d => (d.2, d.1))
    (fa := fun _ d e => (dnfAnd d.1 e.1, d.2 ++ e.2))
    (fx := fun _ _ => (([] : List System), ([] : List System)))
    (Primrec₂.mk (hE.comp Primrec.snd)) (Primrec₂.mk (hP.comp Primrec.snd))
    (Primrec₂.mk (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
    (Primrec₂.mk (Primrec.pair
      (primrec₂_dnfAnd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
    (Primrec₂.const _)
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun φ => rfl

theorem primrec_elimEx : Primrec elimEx := by
  have hD : Primrec fun φ : Formula => (dnf φ).1 := Primrec.fst.comp primrec_dnf
  have hT : Primrec fun l : List Term => l.map Term.toTermPoly :=
    Primrec.list_map Primrec.id (Primrec₂.mk (Term.primrec_toTermPoly.comp Primrec.snd))
  have hS : Primrec fun c : System =>
      (TermPoly.solvable (c.1.map Term.toTermPoly) (c.2.map Term.toTermPoly)).toFormula :=
    Branch.primrec_toFormula.comp
      (TermPoly.primrec₂_solvable.comp (hT.comp Primrec.fst) (hT.comp Primrec.snd))
  have hF : Primrec₂ (fun (_ : Formula) (c : System) =>
      (TermPoly.solvable (c.1.map Term.toTermPoly) (c.2.map Term.toTermPoly)).toFormula) :=
    Primrec₂.mk (hS.comp Primrec.snd)
  exact (primrec_disj.comp (Primrec.list_map hD hF)).of_eq fun φ => rfl

theorem primrec_qe : Primrec qe := by
  have h := primrec_fold (α := Unit) (σ := Formula)
    (fe := fun _ t => eqZero t) (fp := fun _ t => pos t) (fn := fun _ φ => not φ)
    (fa := fun _ φ ψ => and φ ψ) (fx := fun _ φ => elimEx φ)
    (Primrec₂.mk (primrec_eqZero.comp Primrec.snd)) (Primrec₂.mk (primrec_pos.comp Primrec.snd))
    (Primrec₂.mk (primrec_not.comp Primrec.snd))
    (Primrec₂.mk (primrec₂_and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    (Primrec₂.mk (primrec_elimEx.comp Primrec.snd))
  exact Primrec.of_eq (h.comp (Primrec.const ()) Primrec.id) fun φ => rfl

end Formula

universe u

/-- **Effective quantifier elimination** for real closed fields. -/
theorem effectiveQE : EffectiveQE.{u} :=
  ⟨Formula.qe, Formula.primrec_qe.to_comp, fun φ =>
    ⟨Formula.isQF_qe φ, fun _ _ _ _ _ env => Formula.holds_qe env φ⟩⟩

end Tarski
