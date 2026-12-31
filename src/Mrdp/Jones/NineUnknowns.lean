/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.NineUnknowns.Conditions
public import Mrdp.Jones.Statements
public import Mrdp.NumberTheory.Dioph.DegreeFour
public import Mrdp.NumberTheory.Dioph.RelationCombining

/-!
# Jones's nine unknowns

This file proves equation (3.14) of J. P. Jones, *Universal Diophantine equation*, J. Symbolic
Logic 47 (1982), 549–571, §3, p. 563 (Matiyasevich's nine unknowns): every recursively enumerable
set `W` has an integer polynomial `M(x, g, h, i, j, s, w, ε, φ, n)` such that a positive integer
`x` lies in `W` if and only if `M = 0` for some positive integers `g, h, i, j, s, w, ε, φ, n`.

Starting from the degree-four normal form (`Dioph.exists_degree_four_of_rePred`), §3 reduces
membership to the four conditions of `Mrdp.Jones.NineUnknowns.Holds` in eight positive unknowns
(`Mrdp.Jones.NineUnknowns.Setup.rep_iff`). The relation-combining theorem of Matiyasevich and
Robinson (`Dioph.exists_eval_relationCombiningPoly_eq_zero_iff` with `q = 2`) combines the two
squares (B2) and (A1), the divisibility (M18) and the inequality (B3′) into one equation
`M₂(…, n) = 0` with a natural number `n`; the substitution `n ↦ n − 1` makes the ninth unknown
positive.

The polynomial is obtained without writing it out: the quantities of §3 are functions over any
commutative ring (`Mrdp.Jones.NineUnknowns.Vars`), so they can be evaluated on the variables of
`MvPolynomial (Fin 10) ℤ` and substituted into `M₂` by `MvPolynomial.aeval`.

## Main statements

* `Mrdp.Jones.jonesNineUnknowns`: `Mrdp.JonesNineUnknowns`, Jones's equation (3.14).
-/

@[expose] public section

open MvPolynomial

namespace Mrdp.Jones.NineUnknowns

/-- The unknowns `x, g, h, i, j, s, w, ε, φ` as the variables `X 0, …, X 8` of
`MvPolynomial (Fin 10) ℤ`; the variable `X 9` is `n`. -/
noncomputable def varsX : Vars (MvPolynomial (Fin 10) ℤ) :=
  ⟨X 0, X 1, X 2, X 3, X 4, X 5, X 6, X 7, X 8⟩

/-- The unknowns `x` and `u₀, …, u₇` as a `Vars`. -/
def Vars.ofFn {L : Type*} (x : L) (u : Fin 9 → L) : Vars L :=
  ⟨x, u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7⟩

/-- The substitution into the relation-combining polynomial `M₂(A₀, A₁, S, T, R, n)`: the squares
(B2) and (A1), the divisor and dividend of (M18), the positive number of (B3′), and `n − 1`. -/
noncomputable def substRC (d : Setup) : Fin 6 → MvPolynomial (Fin 10) ℤ :=
  Fin.append ![(varsX.pell d).sq₁, (varsX.pell d).sq₂]
    ![(varsX.pell d).divisor, (varsX.pell d).dividend, varsX.gap d, X 9 - 1]

/-- The polynomial `M(x, g, h, i, j, s, w, ε, φ, n)` of (3.14): `M₂` with the conditions of §3
substituted. -/
noncomputable def nineUnknownsPoly (d : Setup) : MvPolynomial (Fin 10) ℤ :=
  aeval (substRC d) (Dioph.relationCombiningPoly 2)

/-- Appending a pair and a quadruple. -/
private theorem fin_append_two_four {α : Type*} (a b c e f g : α) :
    Fin.append ![a, b] ![c, e, f, g] = ![a, b, c, e, f, g] := by
  funext i
  fin_cases i <;> rfl

/-- Evaluating the polynomial of (3.14) is evaluating `M₂` at the four conditions and `n − 1`. -/
theorem eval_nineUnknownsPoly (d : Setup) (x : ℤ) (u : Fin 9 → ℤ) :
    eval (Fin.cons x u) (nineUnknownsPoly d) =
      eval (Fin.append ![((Vars.ofFn x u).pell d).sq₁, ((Vars.ofFn x u).pell d).sq₂]
        ![((Vars.ofFn x u).pell d).divisor, ((Vars.ofFn x u).pell d).dividend,
          (Vars.ofFn x u).gap d, u 8 - 1]) (Dioph.relationCombiningPoly 2) := by
  have hv : varsX.map (eval (Fin.cons x u : Fin 10 → ℤ)) = Vars.ofFn x u := by
    simp only [varsX, Vars.map, Vars.ofFn, eval_X]
    rfl
  have hid : (eval (Fin.cons x u : Fin 10 → ℤ)).comp (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) =
      RingHom.id ℤ := Subsingleton.elim _ _
  rw [nineUnknownsPoly, map_aeval, hid, substRC, fin_append_two_four, fin_append_two_four]
  refine congrArg (fun g => eval g (Dioph.relationCombiningPoly 2)) (funext fun i => ?_)
  fin_cases i <;> simp [hv]
  rfl

/-- **Jones's equation (3.14) for one setup**: `x` is represented if and only if the polynomial
`M(x, g, h, i, j, s, w, ε, φ, n)` of (3.14) has a zero in positive integers. -/
theorem Setup.rep_iff_exists_eval_nineUnknownsPoly (d : Setup) (x : ℕ) :
    d.Rep x ↔ ∃ u : Fin 9 → ℕ, (∀ i, 0 < u i) ∧
      eval (Fin.cons (x : ℤ) fun i => (u i : ℤ))
        (nineUnknownsPoly d) = 0 := by
  rw [d.rep_iff x]
  constructor
  · rintro ⟨v, rfl, hv, hsq₁, hsq₂, hdiv, hgap⟩
    set vz := v.map ((↑) : ℕ → ℤ)
    obtain ⟨n, hn⟩ := (Dioph.exists_eval_relationCombiningPoly_eq_zero_iff
      ![(vz.pell d).sq₁, (vz.pell d).sq₂] _ (vz.pell d).dividend (vz.gap d)
      (vz.pell d).divisor_ne_zero).2 ⟨hdiv, hgap, fun i => by fin_cases i <;> assumption⟩
    obtain ⟨hg, hh, hi, hj, hs, hw, hε, hφ⟩ := hv
    refine ⟨![v.g, v.h, v.i, v.j, v.s, v.w, v.ε, v.φ, n + 1], fun i => ?_, ?_⟩
    · fin_cases i <;> simp [*]
    · have key : (Vars.ofFn ((v.x : ℕ) : ℤ) fun i =>
          (((![v.g, v.h, v.i, v.j, v.s, v.w, v.ε, v.φ, n + 1] : Fin 9 → ℕ) i : ℕ) : ℤ)) =
          vz := rfl
      rw [eval_nineUnknownsPoly, key]
      convert hn using 4
      simp
  · rintro ⟨u, hu, h0⟩
    let v : Vars ℕ := Vars.ofFn x u
    rw [eval_nineUnknownsPoly] at h0
    set vz := v.map ((↑) : ℕ → ℤ)
    obtain ⟨hdiv, hgap, hsq⟩ := (Dioph.exists_eval_relationCombiningPoly_eq_zero_iff
      ![(vz.pell d).sq₁, (vz.pell d).sq₂] _ (vz.pell d).dividend (vz.gap d)
      (vz.pell d).divisor_ne_zero).1 ⟨u 8 - 1, by
        convert h0 using 3
        push_cast [Nat.cast_sub (hu 8)]
        rfl⟩
    exact ⟨v, rfl, ⟨hu 0, hu 1, hu 2, hu 3, hu 4, hu 5, hu 6, hu 7⟩, hsq 0, hsq 1, hdiv, hgap⟩

/-- The data of §3 for a polynomial `P(x, z₁, …, z_ν)` of total degree at most `4` with
`P(x, 0, …, 0) ≥ 1`: Jones's integers `P_α` of (3.5), and `β = 2 ^ t` large enough. -/
noncomputable def Setup.ofPoly {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (hdeg : P.totalDegree ≤ 4)
    (hone : ∀ x : ℕ, 1 ≤ eval (Fin.cons (x : ℤ) fun _ => 0) P) : Setup :=
  let Pc : (Fin (ν + 2) → ℕ) → ℤ := fun α =>
    P.coeff (Finsupp.equivFunOnFinite.symm (Fin.tail α)) * ∏ i, ((α i).factorial : ℤ)
  have ht := pow_unbounded_of_one_lt
    (2 ^ 8 * ((ν : ℤ) + 2) ^ 4 * (∑ α ∈ Finset.univ.piAntidiag 4, |Pc α| + 1)) one_lt_two
  { ν := ν, P := P, one_le_eval := hone, Pc := Pc, t := ht.choose, le_two_pow := ht.choose_spec.le
    coding := fun z => factorial_mul_eval_eq_sum_piAntidiag hdeg z }

end Mrdp.Jones.NineUnknowns

namespace Mrdp.Jones

open NineUnknowns

/-- **Jones (1982), equation (3.14): nine unknowns.** For every recursively enumerable set `W`
there is an integer polynomial `M(x, u₁, …, u₉)` such that a positive integer `x` lies in `W`
exactly when `M(x, u) = 0` for some positive integers `u₁, …, u₉`. -/
theorem jonesNineUnknowns : JonesNineUnknowns := by
  intro W hW
  obtain ⟨ν, P, hdeg, -, hone, hrep⟩ := Dioph.exists_degree_four_of_rePred hW
  let d := Setup.ofPoly P hdeg hone
  exact ⟨nineUnknownsPoly d, fun x _ => (hrep x).trans (d.rep_iff_exists_eval_nineUnknownsPoly x)⟩

end Mrdp.Jones
