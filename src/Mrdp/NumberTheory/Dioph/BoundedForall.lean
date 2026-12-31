/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.Dioph.Basic
public import Mrdp.NumberTheory.Dioph.Factorial
public import Mrdp.NumberTheory.Dioph.PolyBound
public import Mathlib.Logic.Godel.GodelBetaFunction
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The bounded universal quantifier theorem

Diophantine sets are closed under a bounded universal quantifier: if `S ⊆ ℕ^(1 + α)` is
Diophantine and `f` is a Diophantine function, then `{v | ∀ k < f v, (k, v) ∈ S}` is
Diophantine (`Dioph.forall_lt_dioph`).

This is Theorem 5.1 of M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80
(1973), §5, proved there from Lemmas 5.1 and 5.2, with the Diophantine functions of Theorem 4.1
(binomial coefficient, factorial, and `∏ k ∈ [1, y], (a + b * k)`).

## Proof

Write `S` with a polynomial `p` and finitely many witnesses `t : Fin m → ℕ`
(`Dioph.exists_poly_fin`). Then:
* (Lemma 5.1, `Dioph.forall_lt_exists_iff_exists_bound`) the witnesses for the `y` values `k < y`
  can be taken below a common bound `u`;
* (Lemma 5.2, `Dioph.exists_of_forall_lt_exists`, `Dioph.forall_lt_exists_of_exists`) with
  `Q ≥ y, u` a bound for `|p|` on the box and `T = Q !`, the moduli `1 + T * (k + 1)`, `k < y`, are
  pairwise coprime with all prime factors above `Q`; the `y` conditions are equivalent to a single
  one modulo their product `1 + T * (c + 1)`, with `c ≡ k` modulo the `k`-th modulus and the
  witnesses glued by the Chinese remainder theorem into numbers `a i` with
  `1 + T * (c + 1) ∣ ∏ j ≤ u, (a i - j)`.

Davis's `k` runs over `1, …, y` and his witnesses over `1, …, u`; here `k < y`, witnesses are
`≤ u`, and `∏ j ≤ u, (a - j)` is `a.descFactorial (u + 1)`. Davis's bound `Q`, built from the
absolute values of the coefficients, is replaced by a monotone polynomial majorant
(`Poly.exists_monotone_majorant`).
-/

@[expose] public section

open Finset Function
open scoped Nat

local infixr:67 " ::ₒ " => Option.elim'
local infixr:65 " ⊗ " => Sum.elim

/-! ### Number theory for Lemma 5.2 -/

namespace Nat

/-- Every prime factor of `1 + Q ! * j` is larger than `Q`. -/
theorem lt_of_prime_dvd_one_add_factorial_mul {p Q j : ℕ} (hp : p.Prime)
    (h : p ∣ 1 + Q ! * j) : Q < p := by
  by_contra hle
  have hle' : p ≤ Q := not_lt.mp hle
  have h1 : p ∣ Q ! * j := Dvd.dvd.mul_right ((Nat.Prime.dvd_factorial hp).2 hle') j
  have h2 : p ∣ 1 := (Nat.dvd_add_left h1).mp h
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

/-- The moduli `1 + Q ! * j`, `j ≤ Q`, are pairwise coprime (Davis 1973, proof of Lemma 5.2). -/
theorem coprime_one_add_factorial_mul {Q j l : ℕ} (hj : j ≤ Q) (hl : l ≤ Q) (hjl : j ≠ l) :
    Coprime (1 + Q ! * j) (1 + Q ! * l) := by
  have key : ∀ {j l : ℕ}, l ≤ Q → j < l → Coprime (1 + Q ! * j) (1 + Q ! * l) := fun hl hjl => by
    simpa only [add_comm, mul_comm] using
      Nat.coprime_mul_succ (Nat.dvd_factorial (Nat.sub_pos_of_lt hjl) ((Nat.sub_le _ _).trans hl))
  exact hjl.lt_or_gt.elim (key hl) fun h => (key hj h).symm

/-- For `y > 0`, the product `∏ k < y, (1 + T * (k + 1))` has the form `1 + T * (c + 1)`. -/
theorem exists_prod_range_one_add_mul_eq (T : ℕ) {y : ℕ} (hy : 0 < y) :
    ∃ c, ∏ k ∈ range y, (1 + T * (k + 1)) = 1 + T * (c + 1) := by
  induction y, hy using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ y hy ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + (y + 1) + T * (c + 1) * (y + 1), ?_⟩
    rw [Finset.prod_range_succ, hc]
    ring

/-- If `n` is coprime to `T` and divides both `1 + T * (k + 1)` and `1 + T * (c + 1)`, then
`c ≡ k [MOD n]`. -/
theorem modEq_of_dvd_one_add_mul {n T c k : ℕ} (hn : Coprime n T) (hk : n ∣ 1 + T * (k + 1))
    (hc : n ∣ 1 + T * (c + 1)) : c ≡ k [MOD n] := by
  have h1 : 1 + T * (c + 1) ≡ 1 + T * (k + 1) [MOD n] :=
    (Nat.modEq_zero_iff_dvd.2 hc).trans (Nat.modEq_zero_iff_dvd.2 hk).symm
  have h2 : T * (c + 1) ≡ T * (k + 1) [MOD n] := Nat.ModEq.add_left_cancel' 1 h1
  have h3 : (c + 1) * T ≡ (k + 1) * T [MOD n] := by
    rw [mul_comm (c + 1), mul_comm (k + 1)]
    exact h2
  have h4 : c + 1 ≡ k + 1 [MOD n] := Nat.ModEq.cancel_right_of_coprime hn h3
  exact Nat.ModEq.add_right_cancel' 1 h4

/-- A prime dividing `a (a - 1) ⋯ (a - u)` divides one of the factors. -/
theorem exists_le_modEq_of_prime_dvd_descFactorial {p a u : ℕ} (hp : p.Prime)
    (h : p ∣ a.descFactorial (u + 1)) : ∃ j ≤ u, a ≡ j [MOD p] := by
  by_cases hau : a ≤ u
  · exact ⟨a, hau, Nat.ModEq.refl a⟩
  · rw [Nat.descFactorial_eq_prod_range] at h
    obtain ⟨i, hi, hpi⟩ := hp.prime.exists_mem_finset_dvd h
    rw [mem_range] at hi
    exact ⟨i, by omega, ((Nat.modEq_iff_dvd' (by omega)).2 hpi).symm⟩

/-- If `a ≡ j [MOD n]` with `j ≤ u`, then `n` divides `a (a - 1) ⋯ (a - u)`. -/
theorem dvd_descFactorial_of_modEq {n a j u : ℕ} (h : a ≡ j [MOD n]) (hj : j ≤ u) :
    n ∣ a.descFactorial (u + 1) := by
  by_cases hau : a < u + 1
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hau]
    exact dvd_zero n
  · have hja : j ≤ a := by omega
    have hdiv : n ∣ a - j := (Nat.modEq_iff_dvd' hja).1 h.symm
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_trans hdiv (Finset.dvd_prod_of_mem (fun i => a - i) (Finset.mem_range.2 (by omega)))

/-- The Chinese remainder theorem for `m` systems of `y` congruences with the same moduli. -/
theorem exists_modEq_of_pairwise_coprime {m y : ℕ} {s : ℕ → ℕ} (hs : ∀ k < y, s k ≠ 0)
    (hco : (range y : Set ℕ).Pairwise (Coprime on s)) (t : ℕ → Fin m → ℕ) :
    ∃ a : Fin m → ℕ, ∀ k < y, ∀ i, a i ≡ t k i [MOD s k] := by
  have key : ∀ i : Fin m, ∃ x : ℕ, ∀ k < y, x ≡ t k i [MOD s k] := fun i =>
    let ⟨x, hx⟩ := chineseRemainderOfFinset (fun k => t k i) s (range y)
      (fun k hk => hs k (mem_range.1 hk)) hco
    ⟨x, fun k hk => hx k (mem_range.2 hk)⟩
  choose a ha using key
  exact ⟨a, fun k hk i => ha i k hk⟩

end Nat

namespace Dioph

/-! ### Lemma 5.1: a common bound for the witnesses -/

/-- Finitely many witnesses for each of `y` values have a common bound (Davis 1973, Lemma 5.1). -/
theorem forall_lt_exists_iff_exists_bound {m y : ℕ} {P : ℕ → (Fin m → ℕ) → Prop} :
    (∀ k < y, ∃ t, P k t) ↔ ∃ u, ∀ k < y, ∃ t : Fin m → ℕ, (∀ i, t i ≤ u) ∧ P k t := by
  constructor
  · intro h
    choose! t ht using h
    refine ⟨∑ k ∈ range y, ∑ i, t k i, fun k hk => ⟨t k, fun i => ?_, ht k hk⟩⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ i, t k i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk))
    exact Finset.single_le_sum (f := fun i => t k i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · rintro ⟨u, hu⟩ k hk
    obtain ⟨t, -, ht⟩ := hu k hk
    exact ⟨t, ht⟩

/-! ### Lemma 5.2: `y` conditions as one congruence -/

/-- Davis 1973, Lemma 5.2, direction `⇒`: the `y` conditions give one congruence modulo
`∏ k < y, (1 + Q ! * (k + 1))`. -/
theorem exists_of_forall_lt_exists {m : ℕ} {P : ℕ → (Fin m → ℕ) → ℤ}
    (hP : ∀ (n k k' : ℕ) (t t' : Fin m → ℕ), k ≡ k' [MOD n] → (∀ i, t i ≡ t' i [MOD n]) →
      P k t ≡ P k' t' [ZMOD n])
    {y u Q : ℕ} (hy : y ≤ Q) (h : ∀ k < y, ∃ t : Fin m → ℕ, (∀ i, t i ≤ u) ∧ P k t = 0) :
    y = 0 ∨ ∃ (c : ℕ) (a : Fin m → ℕ),
      ∏ k ∈ range y, (1 + Q ! * (k + 1)) = 1 + Q ! * (c + 1) ∧
      (∀ i, ∏ k ∈ range y, (1 + Q ! * (k + 1)) ∣ (a i).descFactorial (u + 1)) ∧
      ((∏ k ∈ range y, (1 + Q ! * (k + 1)) : ℕ) : ℤ) ∣ P c a := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · exact Or.inl rfl
  right
  choose! t ht using h
  have hco : (range y : Set ℕ).Pairwise (Nat.Coprime on fun k => 1 + Q ! * (k + 1)) :=
    fun k hk l hl hkl => Nat.coprime_one_add_factorial_mul (by simp at hk; omega)
      (by simp at hl; omega) (by omega)
  obtain ⟨a, ha⟩ := Nat.exists_modEq_of_pairwise_coprime (s := fun k => 1 + Q ! * (k + 1))
    (fun k _ => by omega) hco t
  obtain ⟨c, hc⟩ := Nat.exists_prod_range_one_add_mul_eq (Q !) hy0
  have hck : ∀ k < y, c ≡ k [MOD 1 + Q ! * (k + 1)] := fun k hk =>
    Nat.modEq_of_dvd_one_add_mul (by simp)
      dvd_rfl (hc ▸ dvd_prod_of_mem (fun k => 1 + Q ! * (k + 1)) (mem_range.2 hk))
  refine ⟨c, a, hc, fun i => ?_, ?_⟩
  · refine prod_dvd_of_isRelPrime (hco.mono' fun _ _ => Nat.coprime_iff_isRelPrime.1)
      fun k hk => ?_
    rw [mem_range] at hk
    exact Nat.dvd_descFactorial_of_modEq (ha k hk i) ((ht k hk).1 i)
  · rw [Nat.cast_prod]
    refine prod_dvd_of_coprime (hco.mono' fun _ _ => Nat.isCoprime_iff_coprime.2) fun k hk => ?_
    rw [mem_range] at hk
    have e := hP (1 + Q ! * (k + 1)) c k a (t k) (hck k hk) (ha k hk)
    rw [(ht k hk).2] at e
    exact Int.modEq_zero_iff_dvd.1 e

/-- Davis 1973, Lemma 5.2, direction `⇐`: modulo a prime factor `p` of the `k`-th modulus,
`c ≡ k` and each `a i` is congruent to some `j ≤ u`; since `|P k j| ≤ Q < p`, `P k j = 0`. -/
theorem forall_lt_exists_of_exists {m : ℕ} {P : ℕ → (Fin m → ℕ) → ℤ}
    (hP : ∀ (n k k' : ℕ) (t t' : Fin m → ℕ), k ≡ k' [MOD n] → (∀ i, t i ≡ t' i [MOD n]) →
      P k t ≡ P k' t' [ZMOD n])
    {y u Q : ℕ} (hQ : ∀ k < y, ∀ t : Fin m → ℕ, (∀ i, t i ≤ u) → |P k t| ≤ Q)
    (h : y = 0 ∨ ∃ (c : ℕ) (a : Fin m → ℕ),
      ∏ k ∈ range y, (1 + Q ! * (k + 1)) = 1 + Q ! * (c + 1) ∧
      (∀ i, ∏ k ∈ range y, (1 + Q ! * (k + 1)) ∣ (a i).descFactorial (u + 1)) ∧
      ((∏ k ∈ range y, (1 + Q ! * (k + 1)) : ℕ) : ℤ) ∣ P c a) :
    ∀ k < y, ∃ t : Fin m → ℕ, (∀ i, t i ≤ u) ∧ P k t = 0 := by
  intro k hk
  rcases h with rfl | ⟨c, a, hc, hda, hdP⟩
  · exact absurd hk (Nat.not_lt_zero k)
  have hs1 : 1 + Q ! * (k + 1) ≠ 1 := by
    have := Nat.factorial_pos Q
    have : 0 < Q ! * (k + 1) := Nat.mul_pos this (Nat.succ_pos k)
    omega
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1
  have hpQ : Q < p := Nat.lt_of_prime_dvd_one_add_factorial_mul hp hps
  have hpM : p ∣ ∏ k ∈ range y, (1 + Q ! * (k + 1)) :=
    hps.trans (dvd_prod_of_mem (fun k => 1 + Q ! * (k + 1)) (mem_range.2 hk))
  have hpT : Nat.Coprime p (Q !) := (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
    have := (Nat.Prime.dvd_factorial hp).1 hd
    omega
  have hck : c ≡ k [MOD p] := Nat.modEq_of_dvd_one_add_mul hpT hps (hc ▸ hpM)
  choose j hju hja using fun i =>
    Nat.exists_le_modEq_of_prime_dvd_descFactorial hp (hpM.trans (hda i))
  refine ⟨j, hju, ?_⟩
  have h1 : P c a ≡ P k j [ZMOD p] := hP p c k a j hck hja
  have h2 : (p : ℤ) ∣ P c a := (Int.natCast_dvd_natCast.2 hpM).trans hdP
  have h3 : (p : ℤ) ∣ P k j := by
    have := h1.dvd
    have e : P k j = (P k j - P c a) + P c a := by ring
    rw [e]
    exact dvd_add this h2
  refine Int.eq_zero_of_abs_lt_dvd h3 (lt_of_le_of_lt (hQ k hk j hju) ?_)
  exact_mod_cast hpQ

/-! ### Theorem 5.1 -/

variable {α : Type}

/-- Theorem 5.1 for a polynomial `p` with finitely many witnesses, as an equivalence: `q` is a
monotone majorant of `p`, and the bound `Q` of Lemma 5.2 is `|q (w, u, …, u)| + u + y`. -/
theorem forall_lt_exists_poly_iff {m : ℕ} {p q : Poly (Option α ⊕ Fin m)}
    (hq : ∀ v, |p v| ≤ q v) (hqm : ∀ v w : Option α ⊕ Fin m → ℕ, v ≤ w → q v ≤ q w)
    (w : Option α → ℕ) :
    (∀ k < w none, ∃ t : Fin m → ℕ, p ((k ::ₒ (w ∘ some)) ⊗ t) = 0) ↔
      w none = 0 ∨ ∃ (u c : ℕ) (a : Fin m → ℕ),
        ∏ k ∈ range (w none),
            (1 + ((q (w ⊗ fun _ => u)).natAbs + u + w none) ! * (k + 1)) =
          1 + ((q (w ⊗ fun _ => u)).natAbs + u + w none) ! * (c + 1) ∧
        (∀ i, ∏ k ∈ range (w none),
            (1 + ((q (w ⊗ fun _ => u)).natAbs + u + w none) ! * (k + 1)) ∣
          (a i).descFactorial (u + 1)) ∧
        ((∏ k ∈ range (w none),
            (1 + ((q (w ⊗ fun _ => u)).natAbs + u + w none) ! * (k + 1)) : ℕ) : ℤ) ∣
          p ((c ::ₒ (w ∘ some)) ⊗ a) := by
  have hP : ∀ (n k k' : ℕ) (t t' : Fin m → ℕ), k ≡ k' [MOD n] → (∀ i, t i ≡ t' i [MOD n]) →
      p ((k ::ₒ (w ∘ some)) ⊗ t) ≡ p ((k' ::ₒ (w ∘ some)) ⊗ t') [ZMOD n] := by
    intro n k k' t t' hk ht
    apply p.modEq_of_forall_modEq
    rintro ((_ | b) | i)
    · exact hk
    · exact Nat.ModEq.refl _
    · exact ht i
  have hQ : ∀ u, ∀ k < w none, ∀ t : Fin m → ℕ, (∀ i, t i ≤ u) →
      |p ((k ::ₒ (w ∘ some)) ⊗ t)| ≤ (((q (w ⊗ fun _ => u)).natAbs + u + w none : ℕ) : ℤ) := by
    intro u k hk t ht
    have hle : (k ::ₒ (w ∘ some)) ⊗ t ≤ w ⊗ fun _ => u := by
      rintro ((_ | b) | i)
      · exact hk.le
      · exact le_rfl
      · exact ht i
    calc |p ((k ::ₒ (w ∘ some)) ⊗ t)| ≤ q ((k ::ₒ (w ∘ some)) ⊗ t) := hq _
      _ ≤ q (w ⊗ fun _ => u) := hqm _ _ hle
      _ ≤ ((q (w ⊗ fun _ => u)).natAbs : ℤ) := Int.le_natAbs
      _ ≤ _ := by push_cast; omega
  constructor
  · intro h
    obtain ⟨u, hu⟩ := forall_lt_exists_iff_exists_bound.1 h
    rcases exists_of_forall_lt_exists hP (u := u)
        (Q := (q (w ⊗ fun _ => u)).natAbs + u + w none) (by omega) hu with h0 | ⟨c, a, hca⟩
    · exact Or.inl h0
    · exact Or.inr ⟨u, c, a, hca⟩
  · rintro (h0 | ⟨u, c, a, hca⟩)
    · intro k hk
      omega
    · intro k hk
      obtain ⟨t, -, ht⟩ := forall_lt_exists_of_exists hP (u := u)
        (Q := (q (w ⊗ fun _ => u)).natAbs + u + w none) (hQ u) (Or.inr ⟨c, a, hca⟩)
        k hk
      exact ⟨t, ht⟩

/-- Theorem 5.1 for a polynomial with finitely many witnesses. -/
theorem forall_lt_exists_poly_dioph {m : ℕ} (p : Poly (Option α ⊕ Fin m)) :
    Dioph {w : Option α → ℕ | ∀ k < w none, ∃ t : Fin m → ℕ, p ((k ::ₒ (w ∘ some)) ⊗ t) = 0} := by
  obtain ⟨q, hq, hqm⟩ := p.exists_monotone_majorant
  -- Witness variables `z : Option (Option (Fin m)) → ℕ`: `z none` is the bound `u`,
  -- `z (some none)` is `c`, `z (some (some i))` is `a i`.
  let gQ : Option α ⊕ Fin m → Option α ⊕ Option (Option (Fin m)) :=
    Sum.elim Sum.inl fun _ => Sum.inr none
  let gP : Option α ⊕ Fin m → Option α ⊕ Option (Option (Fin m)) :=
    Sum.elim (Option.elim' (Sum.inr (some none)) (Sum.inl ∘ some)) fun i => Sum.inr (some (some i))
  let Qf : (Option α ⊕ Option (Option (Fin m)) → ℕ) → ℕ := fun z =>
    (q (z ∘ gQ)).natAbs + z (Sum.inr none) + z (Sum.inl none)
  have dQ : DiophFn Qf :=
    add_dioph (add_dioph (abs_poly_dioph (q.map gQ)) (proj_dioph _)) (proj_dioph _)
  have dT : DiophFn fun z => (Qf z)! := factorial_dioph dQ
  let Mf : (Option α ⊕ Option (Option (Fin m)) → ℕ) → ℕ := fun z =>
    ∏ k ∈ range (z (Sum.inl none)), (1 + (Qf z)! * (k + 1))
  have dM : DiophFn Mf := prod_range_dioph (const_dioph 1) dT (proj_dioph _)
  have d1 : Dioph {z | Mf z = 1 + (Qf z)! * (z (Sum.inr (some none)) + 1)} :=
    eq_dioph dM
      (add_dioph (const_dioph 1) (mul_dioph dT (add_dioph (proj_dioph _) (const_dioph 1))))
  have d2 : Dioph {z | ∀ i, Mf z ∣
      (z (Sum.inr (some (some i)))).descFactorial (z (Sum.inr none) + 1)} := by
    refine ext (iInter fun i => dvd_dioph dM (descFactorial_dioph
      (proj_dioph (Sum.inr (some (some i))))
      (add_dioph (proj_dioph (Sum.inr none)) (const_dioph 1)))) ?_
    intro z
    simp only [Set.mem_iInter]
    exact Iff.rfl
  have d3 : Dioph {z | (Mf z : ℤ) ∣ p (z ∘ gP)} :=
    ext (dvd_dioph dM (abs_poly_dioph (p.map gP))) fun z => Int.natCast_dvd.symm
  refine ext ((eq_dioph (proj_dioph none) (const_dioph 0)).union
    (ex_dioph (d1.inter (d2.inter d3)))) fun w => ?_
  have eQ : ∀ z : Option (Option (Fin m)) → ℕ,
      Qf (w ⊗ z) = (q (w ⊗ fun _ => z none)).natAbs + z none + w none := by
    intro z
    have : (w ⊗ z) ∘ gQ = w ⊗ fun _ => z none := by
      funext x
      rcases x with x | x <;> rfl
    simp only [Qf, this]
    rfl
  have eP : ∀ z : Option (Option (Fin m)) → ℕ,
      (w ⊗ z) ∘ gP = (z (some none) ::ₒ (w ∘ some)) ⊗ fun i => z (some (some i)) := by
    intro z
    funext x
    rcases x with (_ | x) | x <;> rfl
  have eM : ∀ z : Option (Option (Fin m)) → ℕ, Mf (w ⊗ z) =
      ∏ k ∈ range (w none),
        (1 + ((q (w ⊗ fun _ => z none)).natAbs + z none + w none) ! * (k + 1)) :=
    fun z => by simp only [Mf, eQ]; rfl
  change (w none = 0 ∨ ∃ z : Option (Option (Fin m)) → ℕ,
      (w ⊗ z) ∈ (_ : Set (Option α ⊕ Option (Option (Fin m)) → ℕ))) ↔
    ∀ k < w none, ∃ t : Fin m → ℕ, p ((k ::ₒ (w ∘ some)) ⊗ t) = 0
  rw [forall_lt_exists_poly_iff hq hqm w]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨z, h1, h2, h3⟩
    change Mf (w ⊗ z) = 1 + (Qf (w ⊗ z))! * (z (some none) + 1) at h1
    change ∀ i, Mf (w ⊗ z) ∣ (z (some (some i))).descFactorial (z none + 1) at h2
    change (Mf (w ⊗ z) : ℤ) ∣ p ((w ⊗ z) ∘ gP) at h3
    rw [eM, eQ] at h1
    rw [eM] at h2 h3
    rw [eP] at h3
    exact ⟨z none, z (some none), fun i => z (some (some i)), h1, h2, h3⟩
  · rintro ⟨u, c, a, h1, h2, h3⟩
    refine ⟨u ::ₒ (c ::ₒ a), ?_, ?_, ?_⟩
    · change Mf (w ⊗ _) = 1 + (Qf (w ⊗ _))! * (c + 1)
      rw [eM, eQ]
      exact h1
    · change ∀ i, Mf (w ⊗ _) ∣ (a i).descFactorial (u + 1)
      rw [eM]
      exact h2
    · change (Mf (w ⊗ _) : ℤ) ∣ p ((w ⊗ _) ∘ gP)
      rw [eM, eP]
      exact h3

/-- **Bounded universal quantifier theorem** (Davis 1973, Theorem 5.1). -/
theorem forall_lt_dioph {S : Set (Option α → ℕ)} (d : Dioph S) {f : (α → ℕ) → ℕ}
    (df : DiophFn f) : Dioph {v | ∀ k < f v, k ::ₒ v ∈ S} := by
  obtain ⟨m, p, hp⟩ := exists_poly_fin d
  refine ext (diophFn_comp1 (forall_lt_exists_poly_dioph p) df) fun v => ?_
  change (∀ k < f v, ∃ t, p ((k ::ₒ v) ⊗ t) = 0) ↔ ∀ k < f v, k ::ₒ v ∈ S
  exact forall₂_congr fun k _ => (hp _).symm

end Dioph
