/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.RingTheory.MvPolynomial.SignProduct
public import Mrdp.NumberTheory.SqrtSum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# The relation-combining theorem

Theorem 3 ("The Relation-combining Theorem") of Yu. Matijasevič and J. Robinson, *Reduction of an
arbitrary diophantine equation to one in 13 unknowns*, Acta Arith. 27 (1975), §1, p. 526: for
integers `A₀, …, A_{q−1}, S, T, R` with `S ≠ 0`, the conditions "every `A_i` is a square",
`S ∣ T` and `R > 0` hold if and only if `M_q(A, S, T, R, n) = 0` for some natural number `n`, where
`M_q` is the integer polynomial (p. 526–527, the formula marked `**`)
`M_q = ∏ (S²n + T² − S²(2R − 1)(T² + W^q ± √A₀ ± √A₁ W ± ⋯ ± √A_{q−1} W^{q−1}))`,
the product over all `2^q` sign choices, with `W = 1 + ∑ A_i²`.

The product is first formed with formal square roots `a_i` (`relationCombiningProd`); it does not
change when the sign of an `a_i` is flipped (`relationCombiningProd_update_neg`), so as a polynomial
it is a polynomial in the `a_i²` (`MvPolynomial.mem_range_squareVars_of_negVar_eq`), which defines
`M_q` (`relationCombiningPoly`).

The proof of the equivalence follows MR75: if `M_q = 0`, then over `ℂ` some factor vanishes, so
`∑ ε_i √A_i W^i` is rational and every `A_i` is a square
(`Int.isSquare_of_sum_mul_pow_eq_ratCast`, the key step of MR75 Theorem 1). Then the vanishing
factor is an integer equation `S²n + T² = S²(2R − 1)K` with `K ≥ T² + 1`, because `W^q` dominates
`∑ ε_i √A_i W^i`; this gives `R > 0` and `S² ∣ T²`. Conversely the factor with all signs `+`
vanishes at `n = (2R − 1)K − (T/S)² ≥ 0`.

## Main definitions

* `Dioph.relationCombiningProd a S T R n`: the product over the signs `ε`, with formal square
  roots `a_i`, in any commutative ring.
* `Dioph.relationCombiningPoly q`: the polynomial `M_q` in the variables `A₀, …, A_{q−1}, S, T, R,
  n`.

## Main statements

* `Dioph.aeval_relationCombiningPoly`: `M_q(a₀², …, a_{q−1}², S, T, R, n)` is the product over the
  signs.
* `Dioph.exists_eval_relationCombiningPoly_eq_zero_iff`: the relation-combining theorem.
-/

@[expose] public section

namespace Int

/-- If `|c i| ≤ W - 1` for every `i < q`, then `|∑ c_i W ^ i| ≤ W ^ q - 1`. -/
theorem abs_sum_mul_pow_le {q : ℕ} (c : Fin q → ℤ) {W : ℤ} (hW : 1 ≤ W)
    (hc : ∀ i, |c i| ≤ W - 1) : |∑ i, c i * W ^ (i : ℕ)| ≤ W ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun i => c (Fin.castSucc i)) fun i => hc _
    simp only [Fin.val_castSucc]
    have hWq : 0 ≤ W ^ q := pow_nonneg (by linarith) q
    have h1 : |c (Fin.last q) * W ^ ((Fin.last q : Fin (q + 1)) : ℕ)| ≤ (W - 1) * W ^ q := by
      rw [Fin.val_last, abs_mul, abs_of_nonneg hWq]
      exact mul_le_mul_of_nonneg_right (hc _) hWq
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (W ^ q - 1) + (W - 1) * W ^ q := add_le_add ih' h1
      _ = W ^ (q + 1) - 1 := by ring

/-- Every integer `x` satisfies `|x| ≤ x ^ 4`. -/
theorem abs_le_pow_four (x : ℤ) : |x| ≤ x ^ 4 := by
  have h1 : |x| ≤ x ^ 2 := by
    rw [Int.abs_eq_natAbs]
    exact Int.natAbs_le_self_sq x
  nlinarith [mul_le_mul h1 h1 (abs_nonneg x) (sq_nonneg x), sq_abs x]

end Int

namespace Dioph

open MvPolynomial

section Prod

variable {L : Type*} [CommRing L]

/-- The product `∏_ε (S²n + T² − S²(2R − 1)(T² + W^q + ∑ ε_i a_i W^i))` over all sign vectors
`ε : Fin q → ℤˣ`, where `W = 1 + ∑ a_i⁴`. At `a_i = √A_i` it is the polynomial `M_q` of
Matijasevič–Robinson (1975), p. 526–527. -/
def relationCombiningProd {q : ℕ} (a : Fin q → L) (S T R n : L) : L :=
  ∏ ε : Fin q → ℤˣ,
    (S ^ 2 * n + T ^ 2 - S ^ 2 * (2 * R - 1) *
      (T ^ 2 + (1 + ∑ i, a i ^ 4) ^ q +
        ∑ i, ((ε i : ℤ) : L) * a i * (1 + ∑ j, a j ^ 4) ^ (i : ℕ)))

/-- A ring homomorphism commutes with `relationCombiningProd`. -/
theorem map_relationCombiningProd {L' F : Type*} [CommRing L'] [FunLike F L L']
    [RingHomClass F L L'] (f : F) {q : ℕ} (a : Fin q → L) (S T R n : L) :
    f (relationCombiningProd a S T R n) =
      relationCombiningProd (fun i => f (a i)) (f S) (f T) (f R) (f n) := by
  simp [relationCombiningProd, map_prod, map_sum, map_ofNat]

/-- Flipping the sign of `a k` does not change `relationCombiningProd`: it permutes the factors. -/
theorem relationCombiningProd_update_neg {q : ℕ} (a : Fin q → L) (k : Fin q) (S T R n : L) :
    relationCombiningProd (Function.update a k (-a k)) S T R n =
      relationCombiningProd a S T R n := by
  have hW : ∑ j, Function.update a k (-a k) j ^ 4 = ∑ j, a j ^ 4 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = k
    · subst h
      rw [Function.update_self]
      ring
    · rw [Function.update_of_ne h]
  unfold relationCombiningProd
  rw [hW]
  refine Fintype.prod_equiv (Equiv.mulRight (Pi.mulSingle k (-1))) _ _ fun ε => ?_
  have hsum : ∑ i, ((ε i : ℤ) : L) * Function.update a k (-a k) i * (1 + ∑ j, a j ^ 4) ^ (i : ℕ) =
      ∑ i, ((((ε * Pi.mulSingle k (-1) : Fin q → ℤˣ)) i : ℤ) : L) * a i *
        (1 + ∑ j, a j ^ 4) ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = k
    · subst h
      simp
    · simp [h]
  rw [hsum]
  rfl

end Prod

/-- The product `relationCombiningProd` as a polynomial in the variables `a₀, …, a_{q−1}, S, T, R,
n`, before the squares of the `a_i` are replaced by new variables. -/
noncomputable def relationCombiningProdPoly (q : ℕ) : MvPolynomial (Fin (q + 4)) ℤ :=
  relationCombiningProd (fun i => X (Fin.castAdd 4 i)) (X (Fin.natAdd q 0)) (X (Fin.natAdd q 1))
    (X (Fin.natAdd q 2)) (X (Fin.natAdd q 3))

/-- `relationCombiningProdPoly q` is even in each of the variables `a₀, …, a_{q−1}`. -/
theorem negVar_relationCombiningProdPoly (q : ℕ) (j : Fin (q + 4)) (hj : (j : ℕ) < q) :
    negVar j (relationCombiningProdPoly q) = relationCombiningProdPoly q := by
  have hS : ∀ m : Fin 4, Fin.natAdd q m ≠ j := fun m h => by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this
    omega
  have ha : (fun i : Fin q =>
      if Fin.castAdd 4 i = j then -X (Fin.castAdd 4 i) else X (Fin.castAdd 4 i) :
        Fin q → MvPolynomial (Fin (q + 4)) ℤ) =
      Function.update (fun i => X (Fin.castAdd 4 i)) ⟨j, hj⟩ (-X (Fin.castAdd 4 ⟨j, hj⟩)) := by
    funext i
    rw [Function.update_apply]
    by_cases h : i = ⟨j, hj⟩
    · subst h
      simp
    · have h' : Fin.castAdd 4 i ≠ j := fun h' => h (Fin.ext (by simpa using congrArg Fin.val h'))
      simp [h, h']
  rw [relationCombiningProdPoly, map_relationCombiningProd]
  simp only [negVar_X, hS, ↓reduceIte]
  rw [ha]
  exact relationCombiningProd_update_neg _ _ _ _ _ _

/-- `relationCombiningProdPoly q` is a polynomial in the squares of `a₀, …, a_{q−1}`. -/
theorem exists_squareVars_eq_relationCombiningProdPoly (q : ℕ) :
    ∃ M, squareVars {i : Fin (q + 4) | (i : ℕ) < q} M = relationCombiningProdPoly q :=
  (AlgHom.mem_range _).mp (mem_range_squareVars_of_negVar_eq _
    fun j hj => negVar_relationCombiningProdPoly q j hj)

/-- The polynomial `M_q` of Matijasevič–Robinson (1975), p. 526–527, in the variables
`A₀, …, A_{q−1}, S, T, R, n`: the polynomial whose value at `A_i = a_i²` is
`relationCombiningProd a S T R n` (see `aeval_relationCombiningPoly`). -/
noncomputable def relationCombiningPoly (q : ℕ) : MvPolynomial (Fin (q + 4)) ℤ :=
  (exists_squareVars_eq_relationCombiningProdPoly q).choose

/-- **The polynomial `M_q`.** In every commutative ring, `M_q(a₀², …, a_{q−1}², S, T, R, n)` is the
product over the signs `relationCombiningProd a S T R n`. -/
theorem aeval_relationCombiningPoly {L : Type*} [CommRing L] {q : ℕ} (a : Fin q → L)
    (S T R n : L) :
    aeval (Fin.append (fun i => a i ^ 2) ![S, T, R, n]) (relationCombiningPoly q) =
      relationCombiningProd a S T R n := by
  have hM := (exists_squareVars_eq_relationCombiningProdPoly q).choose_spec
  have key : (Fin.append (fun i => a i ^ 2) ![S, T, R, n] : Fin (q + 4) → L) =
      fun i => if i ∈ {i : Fin (q + 4) | (i : ℕ) < q} then Fin.append a ![S, T, R, n] i ^ 2
        else Fin.append a ![S, T, R, n] i := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp
  rw [key, ← aeval_squareVars, relationCombiningPoly, hM, relationCombiningProdPoly,
    map_relationCombiningProd]
  simp

/-- `M_q(a₀², …, a_{q−1}², S, T, R, n)` over `ℤ`. -/
theorem eval_relationCombiningPoly {q : ℕ} (a : Fin q → ℤ) (S T R n : ℤ) :
    eval (Fin.append (fun i => a i ^ 2) ![S, T, R, n]) (relationCombiningPoly q) =
      relationCombiningProd a S T R n := by
  exact aeval_relationCombiningPoly a S T R n

/-- **The integer half of the relation-combining theorem.** If `relationCombiningProd a S T R n`
vanishes over `ℤ` with `S ≠ 0` and `n ≥ 0`, then `S ∣ T` and `R > 0`. -/
theorem dvd_and_pos_of_relationCombiningProd_eq_zero {q : ℕ} (a : Fin q → ℤ) {S : ℤ} (hS : S ≠ 0)
    {T R n : ℤ} (hn : 0 ≤ n) (h : relationCombiningProd a S T R n = 0) : S ∣ T ∧ 0 < R := by
  obtain ⟨ε, -, hε⟩ := Finset.prod_eq_zero_iff.mp h
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 1 + ∑ j, a j ^ 4 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = ∑ i, (ε i : ℤ) * a i * W ^ (i : ℕ) := ⟨_, rfl⟩
  simp only [Int.cast_id] at hε
  rw [← hW, ← hY] at hε
  have hW1 : 1 ≤ W := by
    rw [hW]
    have : 0 ≤ ∑ j, a j ^ 4 := Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hYb : |Y| ≤ W ^ q - 1 := by
    rw [hY]
    refine Int.abs_sum_mul_pow_le _ hW1 fun i => ?_
    have hε1 : |(ε i : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    rw [abs_mul, hε1, one_mul, hW, add_sub_cancel_left]
    exact (Int.abs_le_pow_four (a i)).trans
      (Finset.single_le_sum (f := fun j => a j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i))
  have hK : T ^ 2 + 1 ≤ T ^ 2 + W ^ q + Y := by
    linarith [neg_abs_le Y]
  have hS2 : 0 < S ^ 2 := by positivity
  have hR : 0 < R := by
    by_contra hR
    have hSK : 0 < S ^ 2 * (T ^ 2 + W ^ q + Y) := mul_pos hS2 (by nlinarith)
    nlinarith [sq_nonneg T, mul_nonneg hS2.le hn]
  refine ⟨(Int.pow_dvd_pow_iff two_ne_zero).mp (Dvd.intro ((2 * R - 1) *
    (T ^ 2 + W ^ q + Y) - n) (by linear_combination -hε)), hR⟩

/-- **The square-root half of the relation-combining theorem.** If `M_q(A, S, T, R, n) = 0` with
`S ≠ 0`, every `A_i` is a square (Matijasevič–Robinson (1975), Theorem 1 applied to `M_q`). -/
theorem isSquare_of_eval_relationCombiningPoly_eq_zero {q : ℕ} (A : Fin q → ℤ) {S : ℤ}
    (hS : S ≠ 0) (T R n : ℤ)
    (h : eval (Fin.append A ![S, T, R, n]) (relationCombiningPoly q) = 0) (i : Fin q) :
    IsSquare (A i) := by
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq ((A i : ℂ)) two_pos
  have hx : (Fin.append (fun i => s i ^ 2) ![(S : ℂ), T, R, n] : Fin (q + 4) → ℂ) =
      algebraMap ℤ ℂ ∘ Fin.append A ![S, T, R, n] := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [hs]
    · fin_cases i <;> simp
  have h' : relationCombiningProd s (S : ℂ) T R n = 0 := by
    rw [← aeval_relationCombiningPoly, hx, aeval_algebraMap_apply, aeval_eq_eval, h,
      map_zero]
  obtain ⟨ε, -, hε⟩ := Finset.prod_eq_zero_iff.mp h'
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 1 + ∑ j, A j ^ 2 := ⟨_, rfl⟩
  have hWc : (1 + ∑ j, s j ^ 4 : ℂ) = (W : ℂ) := by
    rw [hW]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs j]
    ring
  rw [hWc] at hε
  have hWA : ∀ i, |A i| < W := fun i => by
    have h1 : |A i| ≤ A i ^ 2 := by
      rw [Int.abs_eq_natAbs]
      exact Int.natAbs_le_self_sq (A i)
    have h2 : A i ^ 2 ≤ ∑ j, A j ^ 2 :=
      Finset.single_le_sum (f := fun j => A j ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    omega
  have hD : ((S ^ 2 * (2 * R - 1) : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hS) (by omega))
  push_cast at hD
  refine Int.isSquare_of_sum_mul_pow_eq_ratCast hs hWA ε
    (r := ((S ^ 2 * n + T ^ 2 : ℤ) : ℚ) / ((S ^ 2 * (2 * R - 1) : ℤ) : ℚ) - (T : ℚ) ^ 2 -
      (W : ℚ) ^ q) ?_ i
  push_cast
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, eq_div_iff hD]
  linear_combination -hε

/-- **The relation-combining theorem** (Matijasevič–Robinson (1975), Theorem 3). For integers
`A₀, …, A_{q−1}, S, T, R` with `S ≠ 0`, `M_q(A, S, T, R, n) = 0` for some natural number `n` if and
only if `S ∣ T`, `R > 0` and every `A_i` is a square. -/
theorem exists_eval_relationCombiningPoly_eq_zero_iff {q : ℕ} (A : Fin q → ℤ) (S T R : ℤ)
    (hS : S ≠ 0) :
    (∃ n : ℕ, eval (Fin.append A ![S, T, R, (n : ℤ)]) (relationCombiningPoly q) = 0) ↔
      S ∣ T ∧ 0 < R ∧ ∀ i, IsSquare (A i) := by
  constructor
  · rintro ⟨n, hn⟩
    have hsq : ∀ i, IsSquare (A i) :=
      isSquare_of_eval_relationCombiningPoly_eq_zero A hS T R n hn
    have hsq' : ∀ i, ∃ r, A i = r * r := hsq
    choose a ha using hsq'
    have hA : A = fun i => a i ^ 2 := funext fun i => by rw [ha, sq]
    rw [hA, eval_relationCombiningPoly] at hn
    obtain ⟨h1, h2⟩ := dvd_and_pos_of_relationCombiningProd_eq_zero a hS (Int.natCast_nonneg n) hn
    exact ⟨h1, h2, hsq⟩
  · rintro ⟨⟨t, rfl⟩, hR, hsq⟩
    have hsq' : ∀ i, ∃ r, A i = r * r := hsq
    choose a ha using hsq'
    have hA : A = fun i => |a i| ^ 2 := funext fun i => by rw [ha, sq_abs, sq]
    obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 1 + ∑ j, |a j| ^ 4 := ⟨_, rfl⟩
    obtain ⟨K, hK⟩ : ∃ K : ℤ, K = (S * t) ^ 2 + W ^ q + ∑ i, |a i| * W ^ (i : ℕ) := ⟨_, rfl⟩
    have hW0 : 0 ≤ W := by
      rw [hW]
      have : 0 ≤ ∑ j, |a j| ^ 4 := Finset.sum_nonneg fun j _ => by positivity
      linarith
    have hKt : (S * t) ^ 2 ≤ K := by
      have : 0 ≤ ∑ i, |a i| * W ^ (i : ℕ) := Finset.sum_nonneg fun i _ => by positivity
      have : 0 ≤ W ^ q := by positivity
      linarith
    have hS1 : 1 ≤ S ^ 2 := by
      have := Int.one_le_abs hS
      nlinarith [sq_abs S]
    have ht : t ^ 2 ≤ (S * t) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hS1 (sq_nonneg t)]
    have hn : 0 ≤ (2 * R - 1) * K - t ^ 2 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 * R - 2 by omega) (sq_nonneg (S * t))]
    refine ⟨((2 * R - 1) * K - t ^ 2).toNat, ?_⟩
    rw [hA, Int.toNat_of_nonneg hn, eval_relationCombiningPoly, relationCombiningProd]
    refine Finset.prod_eq_zero (Finset.mem_univ fun _ => 1) ?_
    simp only [Units.val_one, Int.cast_one, one_mul]
    rw [← hW, hK]
    ring

end Dioph
