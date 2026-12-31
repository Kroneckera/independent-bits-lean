/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.Formula.MvPolynomial
public import Tarski.ModelTheory.RealClosed.QuantifierElimination

/-!
# Transfer between real closed fields

An injective ring homomorphism `ι : K → L` that preserves and reflects positivity preserves and
reflects the truth of quantifier-free formulas (`Tarski.Formula.holds_comp_ringHom_of_isQF`, in
`Tarski.ModelTheory.Formula.Basic`). Between real closed ordered fields every formula is
equivalent to a quantifier-free one (`Tarski.Formula.holds_qe`), so a strictly monotone ring
homomorphism between real closed fields is elementary: `φ.Holds (ι ∘ env) ↔ φ.Holds env` for every
formula `φ` (`Tarski.Formula.holds_comp_ringHom`).

A finite system of polynomial conditions `f ≥ 0`, `g ≠ 0`, `h = 0` over `K` in `n` variables is
written as one formula `Formula.exN n system`, whose coefficients are parameter variables
`var (n + j)`, evaluated at an environment `c : ℕ → K` listing them (`Tarski.Term.ofMvPolynomial`,
`Tarski.joinEnv`). Hence, for real closed `K` and `L` and strictly monotone `ι : K → L`, the
system has a solution in `Kⁿ` as soon as its image under `ι` has one in `Lⁿ`
(`Tarski.exists_point_of_exists_point_map`).

## References

* [J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*][bochnak98], Proposition 4.1.1
  (the Tarski–Seidenberg transfer for a real closed extension).
* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §2.5.1,
  Theorem 2.98 (the Tarski–Seidenberg principle).
-/

@[expose] public section

namespace Tarski

open MvPolynomial

/-! ### Ring homomorphisms and formulas -/

/-- A strictly monotone ring homomorphism between real closed ordered fields is elementary. -/
theorem Formula.holds_comp_ringHom {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [IsRealClosed L] (ι : K →+* L) (hι : StrictMono ι) (env : ℕ → K) (φ : Formula) :
    φ.Holds (ι ∘ env) ↔ φ.Holds env := by
  rw [← holds_qe, ← holds_qe env]
  refine holds_comp_ringHom_of_isQF ι hι.injective (fun a => ?_) env (isQF_qe φ)
  rw [← hι.lt_iff_lt, map_zero]

/-! ### Polynomial systems as formulas -/

/-- The conjunction of the conditions `t ≥ 0` (`t ∈ tF`), `t ≠ 0` (`t ∈ tG`), `t = 0`
(`t ∈ tH`). -/
def systemFormula (tF tG tH : List Term) : Formula :=
  Formula.conj (tF.map (fun t => (Formula.pos t.neg).not) ++
    tG.map (fun t => (Formula.eqZero t).not) ++ tH.map Formula.eqZero)

/-- The system formula holds iff its conditions do. -/
theorem holds_systemFormula {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (env : ℕ → K) (tF tG tH : List Term) :
    (systemFormula tF tG tH).Holds env ↔ (∀ t ∈ tF, 0 ≤ t.eval env) ∧
      (∀ t ∈ tG, t.eval env ≠ 0) ∧ ∀ t ∈ tH, t.eval env = 0 := by
  simp only [systemFormula, Formula.holds_conj, List.forall_mem_append, List.forall_mem_map,
    Formula.holds_not, Formula.holds_pos, Formula.holds_eqZero, Term.eval_neg, not_lt,
    neg_nonpos, ne_eq, and_assoc]

/-- The system `f ≥ 0` (`f ∈ F`), `g ≠ 0` (`g ∈ G`), `h = 0` (`h ∈ H`) as a formula with
parameters: it holds at the parameters `κ ∘ c` iff the image of the system under `κ` has a
solution. -/
theorem holds_exN_systemFormula {K M : Type*} [CommRing K] [CommRing M] [LinearOrder M]
    [IsStrictOrderedRing M] {n : ℕ} (idx : K → ℕ) (c : ℕ → K)
    (F G H : Finset (MvPolynomial (Fin n) K))
    (hc : ∀ p, p ∈ F ∨ p ∈ G ∨ p ∈ H → Set.LeftInvOn c idx p.coeffs) (κ : K →+* M) :
    (Formula.exN n (systemFormula (F.toList.map (Term.ofMvPolynomial idx))
      (G.toList.map (Term.ofMvPolynomial idx)) (H.toList.map (Term.ofMvPolynomial idx)))).Holds
      (κ ∘ c) ↔
      ∃ x : Fin n → M, (∀ f ∈ F, 0 ≤ eval x (map κ f)) ∧ (∀ g ∈ G, eval x (map κ g) ≠ 0) ∧
        ∀ h ∈ H, eval x (map κ h) = 0 := by
  rw [Formula.holds_exN]
  refine exists_congr fun x => ?_
  rw [holds_systemFormula]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr (forall₂_congr fun f hf => ?_) (and_congr (forall₂_congr fun g hg => ?_)
    (forall₂_congr fun h hh => ?_))
  · rw [Term.eval_ofMvPolynomial (hc f (Or.inl hf))]
  · rw [Term.eval_ofMvPolynomial (hc g (Or.inr (Or.inl hg)))]
  · rw [Term.eval_ofMvPolynomial (hc h (Or.inr (Or.inr hh)))]

/-! ### Transfer of points -/

/-- **Transfer of points**: for real closed ordered fields `K`, `L` and a strictly monotone ring
homomorphism `ι : K → L`, a system of conditions `f ≥ 0`, `g ≠ 0`, `h = 0` over `K` whose image
under `ι` has a solution in `Lⁿ` has a solution in `Kⁿ`. -/
theorem exists_point_of_exists_point_map {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [IsRealClosed L] (ι : K →+* L) (hι : StrictMono ι) {n : ℕ}
    (F G H : Finset (MvPolynomial (Fin n) K))
    (hL : ∃ x : Fin n → L, (∀ f ∈ F, 0 ≤ eval x (map ι f)) ∧ (∀ g ∈ G, eval x (map ι g) ≠ 0) ∧
      ∀ h ∈ H, eval x (map ι h) = 0) :
    ∃ x : Fin n → K, (∀ f ∈ F, 0 ≤ eval x f) ∧ (∀ g ∈ G, eval x g ≠ 0) ∧ ∀ h ∈ H, eval x h = 0 := by
  classical
  -- list the coefficients of the system as parameters
  let C := (F ∪ G ∪ H).biUnion coeffs
  obtain ⟨idx, hinj⟩ := Set.countable_iff_exists_injOn.mp C.countable_toSet
  set c := Function.invFunOn idx C
  have hc' : ∀ p, p ∈ F ∨ p ∈ G ∨ p ∈ H → Set.LeftInvOn c idx p.coeffs := fun p hp =>
    hinj.leftInvOn_invFunOn.mono fun a ha =>
      Finset.mem_biUnion.mpr ⟨p, by simpa [or_assoc] using hp, ha⟩
  have hK := (holds_exN_systemFormula idx c F G H hc' (RingHom.id K)).mp
    ((Formula.holds_comp_ringHom ι hι c _).mp
      ((holds_exN_systemFormula idx c F G H hc' ι).mpr hL))
  simpa only [map_id] using hK

end Tarski
