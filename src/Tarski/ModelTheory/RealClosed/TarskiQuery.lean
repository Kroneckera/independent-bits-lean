/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Tarski.ModelTheory.RealClosed.Branch
public import ComputableAnalysis.Computability.Primrec.List
public import Tarski.ModelTheory.RealClosed.TermPoly
public import Tarski.Algebra.Polynomial.PseudoDivision
public import Tarski.Algebra.Polynomial.SturmSeq
public import Tarski.FieldTheory.IsRealClosed.Sturm

/-!
# Symbolic Tarski queries

For polynomials `p` and `q` with symbolic coefficients (`Tarski.TermPoly`), `TermPoly.taq p q` is
a guarded case distinction (`Tarski.Branch`) on the parameters whose value, in the branch that
applies under an environment `env` with values in a real closed field `K`, is the Tarski query
`TaQ(p, q) = ∑_{p(x) = 0} sign q(x)` of the evaluated polynomials (`spec_taq`).

The computation follows the proof of the Sturm–Tarski theorem: `TaQ(p, q)` is the difference of
the numbers of sign variations at `-∞` and at `+∞` of the Sturm sequence of `p` and `p' q`
(`IsRealClosed.tarskiQueryOn_univ_eq_sturmSignVariations_sub`). The Sturm sequence is computed
step by step (`TermPoly.sturmStep`):

* `TermPoly.normalize` removes the formal leading coefficients that vanish, by a case
  distinction on each of them, so that the formal leading coefficient of the result is the true
  leading coefficient and its formal length is one more than the degree;
* the signs of the two leading coefficients are found by case distinction, and give the signs at
  `+∞` and `-∞`, hence the sign variations contributed by the step;
* the next pair is `(b, -premEven a b)`, where `premEven a b` is the pseudo-remainder of `a` by
  `b` times one more factor of the leading coefficient of `b` if needed, so that it is a
  positive multiple of the remainder `a % b` (`TermPoly.eval_premEven`); positive factors do not
  change sign variations.

The step is iterated a number of times bounded by the formal lengths, the number of steps that
can lower them.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06], §1.2
  (pseudo-division), §2.2.2 (Sturm–Tarski), and §2.5.1, Algorithm for quantifier elimination over
  a real closed field.
* [C. Cohen, A. Mahboubi, *Formal proofs in real algebraic geometry*][cohen12], §4.
-/

@[expose] public section

open Polynomial

namespace Tarski

namespace TermPoly

/-! ### Normalization -/

/-- Normalization of a reversed coefficient list (the formal leading coefficient first): drop the
leading coefficients as long as they vanish, and return the coefficient list in the usual order. -/
def normalizeRev : List Term → Branch TermPoly
  | [] => Branch.pure []
  | t :: l => (Branch.isZero t).bind fun z =>
    if z then normalizeRev l else Branch.pure (t :: l).reverse

/-- Normalization: drop the formal leading coefficients as long as they vanish. -/
def normalize (p : TermPoly) : Branch TermPoly := normalizeRev p.reverse

/-- `spec_normalize` for the reversed list, by induction on the list. -/
theorem spec_normalizeRev {K : Type*} [CommRing K] [LT K] (env : ℕ → K) (l : List Term) :
    Branch.Spec env (normalizeRev l) fun q => eval env q = eval env l.reverse ∧
      (q = [] ∨ q.lead.eval env ≠ 0) ∧ q.length ≤ l.length := by
  induction l with
  | nil =>
    rw [normalizeRev]
    exact Branch.spec_pure ⟨rfl, Or.inl rfl, le_refl _⟩
  | cons t l ih =>
    rw [normalizeRev]
    refine Branch.Spec.bind (Branch.spec_isZero t) fun z hz => ?_
    have hz0 : z = true ↔ t.eval env = 0 := hz
    by_cases hz' : z = true
    · rw [ite_eq_left hz']
      have ht : t.eval env = 0 := hz0.1 hz'
      have hrev : eval env (t :: l).reverse = eval env l.reverse := by
        rw [List.reverse_cons, eval_append_singleton, ht]
        simp
      refine Branch.Spec.mono ih fun q hq => ?_
      obtain ⟨h1, h2, h3⟩ := hq
      exact ⟨h1.trans hrev.symm, h2, by simp only [List.length_cons]; omega⟩
    · rw [ite_eq_right hz']
      have ht : t.eval env ≠ 0 := fun h => hz' (hz0.2 h)
      have hlead : lead (t :: l).reverse = t := by
        simp [lead, List.reverse_cons]
      exact Branch.spec_pure ⟨rfl, Or.inr (by rw [hlead]; exact ht), by simp⟩

/-- Normalization does not change the polynomial, does not increase the formal length, and makes
the formal leading coefficient nonzero, unless the polynomial vanishes and the result is `[]`. -/
theorem spec_normalize {K : Type*} [CommRing K] [LT K] (env : ℕ → K) (p : TermPoly) :
    Branch.Spec env (normalize p) fun q => eval env q = eval env p ∧
      (q = [] ∨ q.lead.eval env ≠ 0) ∧ q.length ≤ p.length := by
  unfold normalize
  refine Branch.Spec.mono (spec_normalizeRev env p.reverse) fun q hq => ?_
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨by rw [h1, List.reverse_reverse], h2, by simpa using h3⟩

/-! ### Pseudo-remainders -/

/-- One step of pseudo-division of `r` by `b`: multiply `r` by the formal leading coefficient of
`b`, subtract the multiple of `b` that cancels its formal leading coefficient, and drop that
coefficient. -/
def premStep (b r : TermPoly) : TermPoly :=
  (sub (smul b.lead r) (smul r.lead (shift (r.length - b.length) b))).dropLast

/-- The pseudo-remainder of `a` by `b`, with an even power of the formal leading coefficient of
`b`: `length a + 1 - length b` steps of pseudo-division, and one more factor of the leading
coefficient when this number is odd. -/
def premEven (a b : TermPoly) : TermPoly :=
  if (a.length + 1 - b.length) % 2 = 0 then (premStep b)^[a.length + 1 - b.length] a
  else smul b.lead ((premStep b)^[a.length + 1 - b.length] a)

/-- The formal length after one step of pseudo-division. -/
theorem length_premStep (b r : TermPoly) : (premStep b r).length = max r.length b.length - 1 := by
  unfold premStep
  simp only [List.length_dropLast, sub, length_add, length_neg, length_smul, length_shift]
  omega

/-- The formal length after `j + 1` steps of pseudo-division. -/
theorem length_premStep_iterate (a b : TermPoly) (j : ℕ) :
    ((premStep b)^[j + 1] a).length = max (a.length - (j + 1)) (b.length - 1) := by
  induction j with
  | zero =>
    rw [Function.iterate_succ_apply', Function.iterate_zero, id_eq, length_premStep]
    omega
  | succ j ih =>
    rw [Function.iterate_succ_apply', length_premStep, ih]
    omega

theorem length_premEven (a : TermPoly) {b : TermPoly} (hb : b ≠ []) :
    (premEven a b).length < b.length := by
  have hm : 0 < b.length := List.length_pos_iff.2 hb
  unfold premEven
  rcases Nat.eq_zero_or_pos (a.length + 1 - b.length) with h0 | hpos
  · simp only [h0, Nat.zero_mod, ↓reduceIte, Function.iterate_zero, id_eq]
    omega
  · obtain ⟨j, hj⟩ : ∃ j, a.length + 1 - b.length = j + 1 := ⟨a.length - b.length, by omega⟩
    rw [hj]
    split_ifs
    · rw [length_premStep_iterate]
      omega
    · rw [length_smul, length_premStep_iterate]
      omega

/-- One step of pseudo-division, evaluated, when `r` is at least as long as `b`: the dropped
formal leading coefficient vanishes, so the step is `lb * r - lr * X ^ k * b`. -/
theorem eval_premStep {K : Type*} [CommRing K] (env : ℕ → K) {b r : TermPoly} (hb : 0 < b.length)
    (hbr : b.length ≤ r.length) :
    eval env (premStep b r) = Polynomial.C (b.lead.eval env) * eval env r
      - Polynomial.C (r.lead.eval env) * (Polynomial.X ^ (r.length - b.length) * eval env b) := by
  unfold premStep
  generalize hP : sub (smul b.lead r) (smul r.lead (shift (r.length - b.length) b)) = P
  have hE : eval env P = Polynomial.C (b.lead.eval env) * eval env r
      - Polynomial.C (r.lead.eval env) * (Polynomial.X ^ (r.length - b.length) * eval env b) := by
    rw [← hP]
    simp only [eval_sub, eval_smul, eval_shift]
  have hPlen : P.length = r.length := by
    rw [← hP]
    simp only [sub, length_add, length_neg, length_smul, length_shift]
    omega
  have hlead : P.lead.eval env = 0 := by
    have hc : P.lead.eval env = (eval env P).coeff (r.length - 1) := by
      rw [lead_eq_getD P, hPlen, coeff_eval]
    have h1 : (eval env r).coeff (r.length - 1) = r.lead.eval env := by
      rw [coeff_eval, lead_eq_getD r]
    have h2 : (Polynomial.X ^ (r.length - b.length) * eval env b).coeff (r.length - 1)
        = b.lead.eval env := by
      rw [Polynomial.coeff_X_pow_mul',
        ite_eq_left (show r.length - b.length ≤ r.length - 1 by omega),
        show r.length - 1 - (r.length - b.length) = b.length - 1 by omega, coeff_eval,
        lead_eq_getD b]
    rw [hc, hE, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, h1, h2]
    ring
  rw [eval_dropLast (env := env) hlead, hE]

/-- Iterated pseudo-division, while the formal length stays at least that of `b`: after `j`
steps, `lb ^ j * a` is `b` times a polynomial plus the current remainder. -/
theorem eval_premStep_iterate {K : Type*} [CommRing K] (env : ℕ → K) (a : TermPoly) {b : TermPoly}
    (hb : 0 < b.length) : ∀ j, j ≤ a.length + 1 - b.length →
      ((premStep b)^[j] a).length = a.length - j ∧
      ∃ Q : Polynomial K, Polynomial.C (b.lead.eval env) ^ j * eval env a
        = Q * eval env b + eval env ((premStep b)^[j] a) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨by simp, 0, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨hlen, Q, hQ⟩ := ih (by omega)
    have hmore : b.length ≤ ((premStep b)^[j] a).length := by rw [hlen]; omega
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', length_premStep, hlen]
      omega
    · refine ⟨Polynomial.C (b.lead.eval env) * Q
        + Polynomial.C (((premStep b)^[j] a).lead.eval env)
          * Polynomial.X ^ (((premStep b)^[j] a).length - b.length), ?_⟩
      rw [Function.iterate_succ_apply', eval_premStep env hb hmore, pow_succ']
      linear_combination Polynomial.C (b.lead.eval env) * hQ

/-- The pseudo-remainder with an even power of the leading coefficient is a positive multiple of
the remainder. -/
theorem eval_premEven {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {env : ℕ → K}
    (a : TermPoly) {b : TermPoly} (hb : b.lead.eval env ≠ 0) :
    ∃ c : K, 0 < c ∧ eval env (premEven a b) = Polynomial.C c * (eval env a % eval env b) := by
  have hm : 0 < b.length := List.length_pos_iff.2 fun h => hb (by simp [h, lead])
  obtain ⟨hlen, Q, hQ⟩ := eval_premStep_iterate env a hm (a.length + 1 - b.length) le_rfl
  have hB0 : eval env b ≠ 0 := eval_ne_zero hb
  have hdeg : (eval env b).degree = ((b.length - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hB0, natDegree_eval hb]
  have hRdeg : (eval env ((premStep b)^[a.length + 1 - b.length] a)).degree
      < (eval env b).degree := by
    rw [hdeg]
    refine lt_of_lt_of_le (degree_eval_lt (env := env) _) ?_
    rw [hlen]
    exact_mod_cast (show a.length - (a.length + 1 - b.length) ≤ b.length - 1 by omega)
  have hmod := mod_eq_of_pseudoDivision hb hQ hRdeg
  have hk : b.lead.eval env ^ (a.length + 1 - b.length)
      * (b.lead.eval env)⁻¹ ^ (a.length + 1 - b.length) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
  have hR : eval env ((premStep b)^[a.length + 1 - b.length] a)
      = Polynomial.C (b.lead.eval env ^ (a.length + 1 - b.length))
        * (eval env a % eval env b) := by
    rw [hmod, ← mul_assoc, ← map_mul, hk, map_one, one_mul]
  unfold premEven
  by_cases h2 : (a.length + 1 - b.length) % 2 = 0
  · refine ⟨b.lead.eval env ^ (a.length + 1 - b.length), Even.pow_pos (Nat.even_iff.2 h2) hb, ?_⟩
    rw [ite_eq_left h2, hR]
  · refine ⟨b.lead.eval env ^ (a.length + 1 - b.length + 1),
      Even.pow_pos (Nat.even_iff.2 (by omega)) hb, ?_⟩
    rw [ite_eq_right h2, eval_smul, hR, pow_succ, map_mul]
    ring

/-! ### Sturm sequences -/

/-- The sign at `-∞` of a polynomial of formal length `n` whose formal leading coefficient is
nonzero of sign `σ`: `(-1) ^ (n - 1) * σ`. -/
def negInfSign (n : ℕ) (σ : ℤ) : ℤ := if n % 2 = 0 then -σ else σ

/-- `negInfSign` computes the sign at `-∞` of a polynomial whose formal leading coefficient does
not vanish. -/
theorem negInfSign_eq {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {env : ℕ → K} {p : TermPoly} (hp : p.lead.eval env ≠ 0) :
    negInfSign p.length (SignType.sign (p.lead.eval env) : ℤ) =
      (SignType.sign ((-1) ^ (eval env p).natDegree * (eval env p).leadingCoeff) : ℤ) := by
  have hn : p.length ≠ 0 := fun h => hp (by simp [List.length_eq_zero_iff.1 h, lead])
  rw [natDegree_eval hp, leadingCoeff_eval hp]
  unfold negInfSign
  by_cases h0 : p.length % 2 = 0
  · have hodd : Odd (p.length - 1) := ⟨p.length / 2 - 1, by omega⟩
    rw [ite_eq_left h0, hodd.neg_one_pow, neg_one_mul, Left.sign_neg, SignType.coe_neg]
  · have heven : Even (p.length - 1) := ⟨(p.length - 1) / 2, by omega⟩
    rw [ite_eq_right h0, heven.neg_one_pow, one_mul]

/-- A state of the computation of the sign variations of a Sturm sequence: the current pair of
polynomials, and the numbers of sign variations at `+∞` and at `-∞` found so far. -/
abbrev SturmState := TermPoly × TermPoly × ℕ × ℕ

/-- One step of the computation of the sign variations of the Sturm sequence of `(a, b)`: if `a`
or `b` vanishes, stop (the state becomes `([], [], v)`); otherwise count the sign variations
between `a` and `b` at `+∞` and `-∞`, and continue with `(b, -premEven a b)`. -/
def sturmStep (s : SturmState) : Branch SturmState :=
  (normalize s.1).bind fun a => (normalize s.2.1).bind fun b =>
    if a.length = 0 ∨ b.length = 0 then Branch.pure ([], [], s.2.2) else
    (Branch.sign a.lead).bind fun σa => (Branch.sign b.lead).map fun σb =>
      (b, neg (premEven a b), s.2.2.1 + (if σa = σb then 0 else 1),
        s.2.2.2 + (if negInfSign a.length σa = negInfSign b.length σb then 0 else 1))

/-- The invariant of `sturmStep`, with `k` steps left, in the computation of the sign variations of
the Sturm sequence of `p` and `q`: the sign variations found so far plus those of the Sturm
sequence of the current pair are those of `(p, q)`, and either the computation has stopped or `k`
bounds the measure `max (length a) (length b + 1)`. -/
def SturmInv {K : Type*} [Field K] [LinearOrder K] (env : ℕ → K)
    (p q : TermPoly) (k : ℕ) (s : SturmState) : Prop :=
  (s.2.2.1 : ℤ) + sturmSignVariations (eval env s.1) (eval env s.2.1)
        (SignType.sign ∘ leadingCoeff) =
      sturmSignVariations (eval env p) (eval env q) (SignType.sign ∘ leadingCoeff) ∧
    (s.2.2.2 : ℤ) + sturmSignVariations (eval env s.1) (eval env s.2.1)
        (fun r => SignType.sign ((-1) ^ r.natDegree * r.leadingCoeff)) =
      sturmSignVariations (eval env p) (eval env q)
        (fun r => SignType.sign ((-1) ^ r.natDegree * r.leadingCoeff)) ∧
    (s.1 = [] ∨ max s.1.length (s.2.1.length + 1) ≤ k)

private theorem sign_cast_inj_aux {a b : SignType} (h : (a : ℤ) = (b : ℤ)) : a = b := by
  revert h
  cases a <;> cases b <;> decide

/-- One step of a Sturm sequence, for a sign function `σ` (at `+∞` or at `-∞`): the sign variations
of `(A, B)` are those of `(B, c * (-A % B))`, `c > 0`, plus one if the signs `sA` of `A` and `sB` of
`B` differ. -/
private theorem sturmSignVariations_step {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {σ : K[X] → SignType} (hσ₀ : ∀ p, σ p = 0 ↔ p = 0)
    (hσC : ∀ a : K, 0 < a → ∀ p, σ (Polynomial.C a * p) = σ p) {A B : K[X]} (hA : A ≠ 0)
    (hB : B ≠ 0) {c : K} (hc : 0 < c) {sA sB : ℤ} (hsA : ((σ A : SignType) : ℤ) = sA)
    (hsB : ((σ B : SignType) : ℤ) = sB) :
    sturmSignVariations A B σ = sturmSignVariations B (Polynomial.C c * (-A % B)) σ +
      ((if sA = sB then 0 else 1 : ℕ) : ℤ) := by
  subst hsA hsB
  rw [sturmSignVariations_eq_add hσ₀ hA hB, sturmSignVariations_C_mul_right hσC hc, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one]
  exact congrArg _ (if_congr ⟨congrArg _, sign_cast_inj_aux⟩ rfl rfl)

theorem spec_sturmStep {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (env : ℕ → K) (p q : TermPoly) (k : ℕ) {s : SturmState} (hs : SturmInv env p q (k + 1) s) :
    Branch.Spec env (sturmStep s) (SturmInv env p q k) := by
  obtain ⟨hV1, hV2, hm⟩ := hs
  refine Branch.Spec.bind (spec_normalize env s.1) fun a ⟨ha1, ha2, ha3⟩ => ?_
  refine Branch.Spec.bind (spec_normalize env s.2.1) fun b ⟨hb1, hb2, hb3⟩ => ?_
  unfold SturmInv
  split_ifs with hz
  · -- one of the two polynomials vanishes: the computation stops
    have h0 : eval env s.1 = 0 ∨ eval env s.2.1 = 0 := by
      rcases hz with h | h
      · exact .inl (by rw [← ha1, List.length_eq_zero_iff.mp h, eval_nil])
      · exact .inr (by rw [← hb1, List.length_eq_zero_iff.mp h, eval_nil])
    refine Branch.spec_pure ⟨?_, ?_, Or.inl rfl⟩ <;>
      rcases h0 with h | h <;> simp only [h, sturmSignVariations_zero_left,
        sturmSignVariations_zero_right, eval_nil, add_zero] at hV1 hV2 ⊢ <;> assumption
  -- otherwise one step of the Sturm sequence
  have hbnil : b ≠ [] := fun h => hz (Or.inr (by simp [h]))
  have hal : a.lead.eval env ≠ 0 := ha2.resolve_left fun h => hz (Or.inl (by simp [h]))
  have hbl : b.lead.eval env ≠ 0 := hb2.resolve_left hbnil
  rw [← ha1, ← hb1] at hV1 hV2
  obtain ⟨c, hc, hcE⟩ := eval_premEven a hbl
  have hE : eval env (neg (premEven a b)) = Polynomial.C c * (-(eval env a) % eval env b) := by
    rw [eval_neg, hcE, Polynomial.neg_mod, mul_neg]
  refine Branch.Spec.bind (Branch.spec_sign env a.lead) fun σa hσa => ?_
  refine Branch.Spec.map ((Branch.spec_sign env b.lead).mono fun σb hσb => ⟨?_, ?_, Or.inr ?_⟩)
  · rw [← hV1, sturmSignVariations_step (σ := SignType.sign ∘ leadingCoeff)
      sign_leadingCoeff_eq_zero_iff (fun t ht p => sign_leadingCoeff_C_mul ht p)
      (eval_ne_zero hal) (eval_ne_zero hbl) hc (sA := σa) (sB := σb)
      (by rw [hσa, Function.comp_apply, leadingCoeff_eval hal])
      (by rw [hσb, Function.comp_apply, leadingCoeff_eval hbl]), hE, Nat.cast_add]
    ring
  · rw [← hV2, sturmSignVariations_step sign_neg_one_pow_mul_leadingCoeff_eq_zero_iff
      (fun t ht p => sign_neg_one_pow_mul_leadingCoeff_C_mul ht p) (eval_ne_zero hal)
      (eval_ne_zero hbl) hc (sA := negInfSign a.length σa) (sB := negInfSign b.length σb)
      (by rw [hσa, negInfSign_eq hal]) (by rw [hσb, negInfSign_eq hbl]), hE, Nat.cast_add]
    ring
  · have hlen : (neg (premEven a b)).length < b.length := by
      rw [length_neg]
      exact length_premEven a hbnil
    have hs1 : s.1 ≠ [] := fun h => hz (Or.inl (by simpa [h] using ha3))
    have h5 := (le_max_right _ _).trans (hm.resolve_left hs1)
    dsimp only
    exact max_le (by omega) (by omega)

/-- The numbers of sign variations at `+∞` and at `-∞` of the Sturm sequence of `p` and `q`. -/
def sturmVariations (p q : TermPoly) : Branch (ℕ × ℕ) :=
  (Branch.iterate sturmStep (max p.length (q.length + 1)) (Branch.pure (p, q, 0, 0))).map
    fun s => s.2.2

theorem spec_sturmVariations {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (env : ℕ → K) (p q : TermPoly) :
    Branch.Spec env (sturmVariations p q) fun v =>
      (v.1 : ℤ) = sturmSignVariations (eval env p) (eval env q) (SignType.sign ∘ leadingCoeff) ∧
      (v.2 : ℤ) = sturmSignVariations (eval env p) (eval env q)
        (fun r => SignType.sign ((-1) ^ r.natDegree * r.leadingCoeff)) := by
  unfold sturmVariations
  apply Branch.Spec.map
  have h0 : Branch.Spec env (Branch.pure (p, q, 0, 0))
      (SturmInv env p q (max p.length (q.length + 1))) :=
    Branch.spec_pure ⟨by simp, by simp, Or.inr le_rfl⟩
  have h := Branch.spec_iterate (P := fun j s => SturmInv env p q j s)
    (fun k a h => spec_sturmStep env p q k h) _ h0
  refine Branch.Spec.mono h ?_
  intro s hs
  unfold SturmInv at hs
  obtain ⟨h1, h2, h3⟩ := hs
  have hs1 : s.1 = [] := by
    rcases h3 with h3 | h3
    · exact h3
    · have := le_max_left s.1.length (s.2.1.length + 1)
      exact List.length_eq_zero_iff.mp (by omega)
  rw [hs1] at h1 h2
  simp only [TermPoly.eval_nil, Polynomial.sturmSignVariations_zero_left, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Tarski queries -/

/-- The symbolic **Tarski query** of `p` and `q`: the sign variations at `-∞` minus those at `+∞`
of the Sturm sequence of `p` and `p' q`. -/
def taq (p q : TermPoly) : Branch ℤ :=
  (sturmVariations p (mul (derivative p) q)).map fun v => (v.2 : ℤ) - v.1

/-- **Symbolic Tarski queries**: in the branch that applies, the value of `taq p q` is the Tarski
query of the evaluated polynomials. -/
theorem spec_taq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (env : ℕ → K) (p q : TermPoly) :
    Branch.Spec env (taq p q) (· = tarskiQueryOn (eval env p) (eval env q) Set.univ) := by
  unfold taq
  apply Branch.Spec.map
  refine Branch.Spec.mono (spec_sturmVariations env p (mul (derivative p) q)) ?_
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  simp only [TermPoly.eval_mul, TermPoly.eval_derivative] at h1 h2
  rw [IsRealClosed.tarskiQueryOn_univ_eq_sturmSignVariations_sub, h1, h2]

/-! ### Quantifier-free guards and primitive recursiveness -/

theorem isQF_normalizeRev (l : List Term) : (normalizeRev l).IsQF := by
  induction l with
  | nil =>
    rw [normalizeRev]
    exact Branch.isQF_pure _
  | cons t l ih =>
    rw [normalizeRev]
    refine Branch.IsQF.bind (Branch.isQF_isZero t) fun z => ?_
    by_cases hz : z = true
    · rw [ite_eq_left hz]
      exact ih
    · rw [ite_eq_right hz]
      exact Branch.isQF_pure _

theorem isQF_normalize (p : TermPoly) : (normalize p).IsQF := by
  unfold normalize
  exact isQF_normalizeRev _

theorem isQF_sturmStep (s : SturmState) : (sturmStep s).IsQF := by
  unfold sturmStep
  refine Branch.IsQF.bind (isQF_normalize _) fun a => ?_
  refine Branch.IsQF.bind (isQF_normalize _) fun b => ?_
  by_cases hab : a.length = 0 ∨ b.length = 0
  · rw [ite_eq_left hab]
    exact Branch.isQF_pure _
  · rw [ite_eq_right hab]
    refine Branch.IsQF.bind (Branch.isQF_sign _) fun σa => ?_
    exact Branch.IsQF.map _ (Branch.isQF_sign _)

theorem isQF_taq (p q : TermPoly) : (taq p q).IsQF := by
  unfold taq sturmVariations
  exact Branch.IsQF.map _
    (Branch.IsQF.map _ (Branch.IsQF.iterate isQF_sturmStep _ (Branch.isQF_pure _)))

/-- `normalizeRev` as a recursion on the list, in the form of `Primrec.list_rec`. -/
theorem normalizeRev_eq_recOn (l : List Term) : normalizeRev l =
    List.recOn l (Branch.pure []) fun t l ih =>
      (Branch.isZero t).bind fun z => bif z then ih else Branch.pure (t :: l).reverse := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [normalizeRev, ih]
    congr 1
    funext z
    cases z <;> rfl

theorem primrec_normalizeRev : Primrec normalizeRev := by
  have hz : Primrec fun q : List Term × (Term × List Term × Branch TermPoly) =>
      Branch.isZero q.2.1 :=
    Branch.primrec_isZero.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec₂ fun (q : List Term × (Term × List Term × Branch TermPoly)) (z : Bool) =>
      bif z then q.2.2.2 else Branch.pure (q.2.1 :: q.2.2.1).reverse := by
    refine Primrec₂.mk (Primrec.cond Primrec.snd ?_ ?_)
    · exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    · exact Branch.primrec_pure.comp (Primrec.list_reverse.comp (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
  have hstep : Primrec fun q : List Term × (Term × List Term × Branch TermPoly) =>
      (Branch.isZero q.2.1).bind fun z =>
        bif z then q.2.2.2 else Branch.pure (q.2.1 :: q.2.2.1).reverse :=
    Branch.primrec_bind hz hc
  have hh : Primrec₂ fun (a : List Term) (x : Term × List Term × Branch TermPoly) =>
      (Branch.isZero x.1).bind fun z => bif z then x.2.2 else Branch.pure (x.1 :: x.2.1).reverse :=
    Primrec₂.mk (hstep.comp (Primrec.pair Primrec.fst Primrec.snd))
  exact (Primrec.list_rec Primrec.id
    (Branch.primrec_pure.comp (Primrec.const ([] : TermPoly))) hh).of_eq
    fun l => (normalizeRev_eq_recOn l).symm

theorem primrec_normalize : Primrec normalize :=
  (primrec_normalizeRev.comp Primrec.list_reverse).of_eq fun _ => rfl

/-- One step of pseudo-division is primitive recursive in `(b, r)`. -/
theorem primrec_premStep : Primrec fun q : TermPoly × TermPoly => premStep q.1 q.2 := by
  have hA : Primrec fun q : TermPoly × TermPoly => smul q.1.lead q.2 :=
    primrec₂_smul.comp (primrec_lead.comp Primrec.fst) Primrec.snd
  have hk : Primrec fun q : TermPoly × TermPoly => q.2.length - q.1.length :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)
  have hB : Primrec fun q : TermPoly × TermPoly =>
      smul q.2.lead (shift (q.2.length - q.1.length) q.1) :=
    primrec₂_smul.comp (primrec_lead.comp Primrec.snd) (primrec₂_shift.comp hk Primrec.fst)
  have hS : Primrec fun q : TermPoly × TermPoly =>
      sub (smul q.1.lead q.2) (smul q.2.lead (shift (q.2.length - q.1.length) q.1)) :=
    primrec₂_sub.comp hA hB
  unfold premStep
  exact Primrec.list_dropLast.comp hS

theorem primrec₂_premEven : Primrec₂ premEven := by
  have hk : Primrec fun q : TermPoly × TermPoly => q.1.length + 1 - q.2.length :=
    Primrec.nat_sub.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.const 1))
      (Primrec.list_length.comp Primrec.snd)
  have hP : Primrec₂ fun (q : TermPoly × TermPoly) (x : TermPoly) => premStep q.2 x :=
    Primrec₂.mk (primrec_premStep.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hI : Primrec fun q : TermPoly × TermPoly =>
      (premStep q.2)^[q.1.length + 1 - q.2.length] q.1 :=
    Primrec.nat_iterate hk Primrec.fst hP
  have hc : PrimrecPred fun q : TermPoly × TermPoly => (q.1.length + 1 - q.2.length) % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
  change Primrec fun q : TermPoly × TermPoly => premEven q.1 q.2
  unfold premEven
  exact Primrec.ite hc hI (primrec₂_smul.comp (primrec_lead.comp Primrec.snd) hI)

/-- `negInfSign` is primitive recursive. -/
theorem primrec_negInfSign : Primrec fun q : ℕ × ℤ => negInfSign q.1 q.2 := by
  unfold negInfSign
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0))
    (Primrec.int_neg.comp Primrec.snd) Primrec.snd

/-- Equality of the `negInfSign`s of two primitive recursive pairs is a primitive recursive
predicate. -/
theorem primrec_negInfSign_eq {α : Type*} [Primcodable α] {f g : α → ℕ} {σ τ : α → ℤ}
    (hf : Primrec f) (hg : Primrec g) (hσ : Primrec σ) (hτ : Primrec τ) :
    PrimrecPred fun a => negInfSign (f a) (σ a) = negInfSign (g a) (τ a) :=
  Primrec.eq.comp (primrec_negInfSign.comp (Primrec.pair hf hσ))
    (primrec_negInfSign.comp (Primrec.pair hg hτ))

/-- The innermost value of the Sturm step, on `((((s, a), b), σa), σb)`. -/
theorem primrec₂_sturmVal : Primrec₂ fun (c : ((SturmState × TermPoly) × TermPoly) × ℤ) (σb : ℤ) =>
    ((c.1.2, neg (premEven c.1.1.2 c.1.2), c.1.1.1.2.2.1 + (if c.2 = σb then 0 else 1),
      c.1.1.1.2.2.2 + (if negInfSign c.1.1.2.length c.2 =
        negInfSign c.1.2.length σb then 0 else 1)) : SturmState) := by
  have hs : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ => p.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hs21 : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ =>
      p.1.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have hs22 : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ =>
      p.1.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hs))
  have ha : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ => p.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hσa : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hσb : Primrec fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ => p.2 :=
    Primrec.snd
  refine Primrec₂.mk (Primrec.pair hb (Primrec.pair ?_ (Primrec.pair ?_ ?_)))
  · exact TermPoly.primrec_neg.comp (primrec₂_premEven.comp ha hb)
  · exact Primrec.nat_add.comp hs21
      (Primrec.ite (Primrec.eq.comp hσa hσb) (Primrec.const 0) (Primrec.const 1))
  · have hc2 : PrimrecPred fun p : (((SturmState × TermPoly) × TermPoly) × ℤ) × ℤ =>
        negInfSign p.1.1.1.2.length p.1.2 = negInfSign p.1.1.2.length p.2 :=
      primrec_negInfSign_eq (Primrec.list_length.comp ha) (Primrec.list_length.comp hb) hσa hσb
    exact Primrec.nat_add.comp hs22 (Primrec.ite hc2 (Primrec.const 0) (Primrec.const 1))

theorem primrec_sturmStep : Primrec sturmStep := by
  have hsign : Primrec fun c : ((SturmState × TermPoly) × TermPoly) × ℤ =>
      Branch.sign c.1.2.lead :=
    Branch.primrec_sign.comp (primrec_lead.comp (Primrec.snd.comp Primrec.fst))
  unfold sturmStep
  refine Branch.primrec_bind ?_ ?_
  · exact primrec_normalize.comp Primrec.fst
  refine Primrec₂.mk ?_
  refine Branch.primrec_bind ?_ ?_
  · exact primrec_normalize.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  refine Primrec₂.mk ?_
  refine Primrec.ite ?_ ?_ ?_
  · exact PrimrecPred.or
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
  · exact Branch.primrec_pure.comp (Primrec.pair (Primrec.const ([] : TermPoly))
      (Primrec.pair (Primrec.const ([] : TermPoly))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  · refine Branch.primrec_bind ?_ ?_
    · exact Branch.primrec_sign.comp (primrec_lead.comp (Primrec.snd.comp Primrec.fst))
    · refine Primrec₂.mk ?_
      refine Branch.primrec_map ?_ ?_
      · exact hsign
      · exact primrec₂_sturmVal

theorem primrec₂_taq : Primrec₂ taq := by
  have hmul : Primrec fun pq : TermPoly × TermPoly => mul (derivative pq.1) pq.2 :=
    primrec₂_mul.comp (primrec_derivative.comp Primrec.fst) Primrec.snd
  have hI : Primrec fun pq : TermPoly × TermPoly =>
      Branch.iterate sturmStep (max pq.1.length ((mul (derivative pq.1) pq.2).length + 1))
        (Branch.pure (pq.1, mul (derivative pq.1) pq.2, 0, 0)) := by
    refine Branch.primrec_iterate ?_ ?_ ?_
    · exact primrec_sturmStep.comp Primrec.snd
    · exact Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.list_length.comp hmul) (Primrec.const 1))
    · exact Branch.primrec_pure.comp (Primrec.pair Primrec.fst
        (Primrec.pair hmul (Primrec.pair (Primrec.const 0) (Primrec.const 0))))
  have hV : Primrec fun pq : TermPoly × TermPoly =>
      sturmVariations pq.1 (mul (derivative pq.1) pq.2) := by
    unfold sturmVariations
    refine Branch.primrec_map hI ?_
    exact Primrec₂.mk (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Branch.primrec_map hV (Primrec₂.mk (Primrec.int_sub.comp
    (Primrec.int_natCast.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.int_natCast.comp (Primrec.fst.comp Primrec.snd))))

end TermPoly

end Tarski
