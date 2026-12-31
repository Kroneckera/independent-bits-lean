/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.Sturm.Sequence

/-!
# Sign variations of Sturm sequences: recursion and positive scaling

Let `σ : K[X] → SignType` assign a sign to each polynomial, vanishing exactly at `0`. The number
of sign variations `sturmSignVariations p q σ` of the Sturm sequence of `p` and `q` satisfies the
recursion `V(p, q) = V(q, -(p % q)) + [σ p ≠ σ q]` for nonzero `p` and `q`
(`Polynomial.sturmSignVariations_eq_add`), and `V(0, q) = V(p, 0) = 0`. If moreover `σ` is
invariant under multiplication by positive constants, so is `V` in each argument
(`Polynomial.sturmSignVariations_C_mul_C_mul`).

The two sign functions used for the Tarski query on the whole line, the sign at `+∞`
(`sign ∘ leadingCoeff`) and the sign at `-∞` (`p ↦ sign ((-1) ^ p.natDegree * p.leadingCoeff)`),
have both properties.

These are the facts that let a Tarski query be computed through pseudo-remainders, whose
leading coefficients are positive multiples of those of the remainders when the pseudo-division
uses an even power of the leading coefficient.

## References

* [S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*][basu06],
  Definition 1.15 (signed remainder sequences), Notation 2.45 (sign variations) and §2.2.2.
-/

@[expose] public section

namespace Polynomial

variable {K : Type*} [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
  {σ : K[X] → SignType}

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem sturmSignVariations_zero_left (q : K[X]) (σ : K[X] → SignType) :
    sturmSignVariations 0 q σ = 0 := by
  simp [sturmSignVariations]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem sturmSignVariations_zero_right (p : K[X]) (σ : K[X] → SignType) :
    sturmSignVariations p 0 σ = 0 := by
  by_cases hp : p = 0 <;> simp [sturmSignVariations, hp]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The recursion of sign variations along a Sturm sequence. -/
theorem sturmSignVariations_eq_add (hσ : ∀ p, σ p = 0 ↔ p = 0) {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) :
    sturmSignVariations p q σ =
      sturmSignVariations q (-p % q) σ + if σ p = σ q then 0 else 1 := by
  have hp' : σ p ≠ 0 := fun h => hp ((hσ p).mp h)
  have hq' : σ q ≠ 0 := fun h => hq ((hσ q).mp h)
  have hsign : ∀ s : SignType, SignType.sign s = s := by
    intro s
    cases s <;> rfl
  unfold sturmSignVariations
  rw [sturmSeq_cons hp, sturmSeq_cons hq, List.map_cons, List.map_cons,
    List.signVariations_cons_cons_of_ne_zero _ hp' hq']
  simp only [hsign, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

omit [DecidableEq K] in
/-- The remainder modulo `q` does not change when `q` is multiplied by a nonzero constant, and it is
linear in the dividend. -/
theorem C_mul_mod_C_mul {a b : K} (hb : b ≠ 0) (p q : K[X]) :
    C a * p % (C b * q) = C a * (p % q) := by
  have hnorm : C b * q * C (C b * q).leadingCoeff⁻¹ = q * C q.leadingCoeff⁻¹ := by
    rw [leadingCoeff_mul, leadingCoeff_C, mul_inv, C_mul]
    calc C b * q * (C b⁻¹ * C q.leadingCoeff⁻¹)
        = (C b * C b⁻¹) * (q * C q.leadingCoeff⁻¹) := by ring
      _ = q * C q.leadingCoeff⁻¹ := by
        rw [← C_mul, mul_inv_cancel₀ hb, C_1, one_mul]
  have h1 : C a * p % (C b * q) = (C a * p) %ₘ (C b * q * C (C b * q).leadingCoeff⁻¹) :=
    mod_def
  have h2 : p % q = p %ₘ (q * C q.leadingCoeff⁻¹) := mod_def
  rw [h1, hnorm, h2, ← smul_eq_C_mul, ← smul_eq_C_mul, smul_modByMonic]

/-- Multiplying both arguments of a Sturm sequence by positive constants multiplies every entry by
a positive constant, which a sign function invariant under such multiplications does not see. -/
theorem sturmSeq_map_C_mul_C_mul (hσ : ∀ a : K, 0 < a → ∀ p, σ (C a * p) = σ p) {a b : K}
    (ha : 0 < a) (hb : 0 < b) (p q : K[X]) :
    (sturmSeq (C a * p) (C b * q)).map σ = (sturmSeq p q).map σ := by
  induction p, q using sturmSeq.induct generalizing a b with
  | case1 q => simp
  | case2 p q hp ih =>
    have hap : C a * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha.ne') hp
    have hmod : -(C a * p) % (C b * q) = C a * (-p % q) := by
      have n1 : -(C a * p) % (C b * q) = -((C a * p) % (C b * q)) := neg_mod
      have n2 : -p % q = -(p % q) := neg_mod
      rw [n1, C_mul_mod_C_mul hb.ne', n2, mul_neg]
    rw [sturmSeq_cons hap, sturmSeq_cons hp, List.map_cons, List.map_cons, hσ a ha p, hmod,
      ih (a := b) (b := a) hb ha]

/-- Sign variations of a Sturm sequence do not change when both arguments are multiplied by
positive constants, for a sign function invariant under such multiplications. -/
theorem sturmSignVariations_C_mul_C_mul (hσ : ∀ a : K, 0 < a → ∀ p, σ (C a * p) = σ p)
    {a b : K} (ha : 0 < a) (hb : 0 < b) (p q : K[X]) :
    sturmSignVariations (C a * p) (C b * q) σ = sturmSignVariations p q σ := by
  unfold sturmSignVariations
  rw [sturmSeq_map_C_mul_C_mul hσ ha hb p q]

/-- Sign variations of a Sturm sequence do not change when the second argument is multiplied by a
positive constant, for a sign function invariant under such multiplications. -/
theorem sturmSignVariations_C_mul_right (hσ : ∀ a : K, 0 < a → ∀ p, σ (C a * p) = σ p)
    {b : K} (hb : 0 < b) (p q : K[X]) :
    sturmSignVariations p (C b * q) σ = sturmSignVariations p q σ := by
  have h := sturmSignVariations_C_mul_C_mul hσ (a := 1) one_pos hb p q
  simpa only [map_one, one_mul] using h

/-! ### The signs at `+∞` and `-∞` -/

omit [DecidableEq K] [IsStrictOrderedRing K] in
/-- The sign at `+∞` vanishes only at `0`. -/
theorem sign_leadingCoeff_eq_zero_iff (p : K[X]) :
    SignType.sign p.leadingCoeff = 0 ↔ p = 0 := by
  rw [sign_eq_zero_iff, leadingCoeff_eq_zero]

omit [DecidableEq K] in
/-- The sign at `+∞` is invariant under multiplication by a positive constant. -/
theorem sign_leadingCoeff_C_mul {a : K} (ha : 0 < a) (p : K[X]) :
    SignType.sign (C a * p).leadingCoeff = SignType.sign p.leadingCoeff := by
  rw [leadingCoeff_mul, leadingCoeff_C, sign_mul, sign_pos ha, one_mul]

omit [DecidableEq K] in
/-- The sign at `-∞` vanishes only at `0`. -/
theorem sign_neg_one_pow_mul_leadingCoeff_eq_zero_iff (p : K[X]) :
    SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) = 0 ↔ p = 0 := by
  rw [sign_eq_zero_iff, mul_eq_zero, leadingCoeff_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))]

omit [DecidableEq K] in
/-- The sign at `-∞` is invariant under multiplication by a positive constant. -/
theorem sign_neg_one_pow_mul_leadingCoeff_C_mul {a : K} (ha : 0 < a) (p : K[X]) :
    SignType.sign ((-1) ^ (C a * p).natDegree * (C a * p).leadingCoeff) =
      SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) := by
  rw [natDegree_C_mul ha.ne', leadingCoeff_mul, leadingCoeff_C, mul_left_comm, sign_mul,
    sign_pos ha, one_mul]

end Polynomial
