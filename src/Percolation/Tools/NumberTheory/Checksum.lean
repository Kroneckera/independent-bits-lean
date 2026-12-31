/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Divisibility from a single checksum

Outline: `GUIDE.md` §10.17–10.18. For pairwise coprime moduli, one congruence on a
sum of weighted cofactors encodes the separate congruences on all coefficients. A second
checksum uses distinct prime multiplicities to test integrality with a common denominator.
-/

@[expose] public section

namespace Finset

variable {ι R : Type*} [DecidableEq ι] [CommRing R] {s : Finset ι} {m a : ι → R}

/-- A modulus divides every summand other than the one with its own cofactor. -/
private theorem dvd_sum_cofactors_erase {i : ι} (hi : i ∈ s) :
    m i ∣ ∑ j ∈ s.erase i, a j * ∏ k ∈ s.erase j, m k := by
  apply Finset.dvd_sum
  intro j hj
  have hij : i ∈ s.erase j := mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hi⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem m hij) (a j)

/-- A modulus coprime to the others divides its coefficient if it divides the checksum. -/
theorem dvd_of_dvd_sum_cofactors {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, i ≠ j → IsCoprime (m i) (m j))
    (h : m i ∣ ∑ j ∈ s, a j * ∏ k ∈ s.erase j, m k) : m i ∣ a i := by
  have hrest := dvd_sum_cofactors_erase (m := m) (a := a) hi
  rw [← add_sum_erase _ _ hi, dvd_add_left hrest] at h
  exact (IsCoprime.prod_right fun j hj =>
    hc j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm).dvd_of_dvd_mul_right h

/-- The individual congruences imply the checksum congruence, without coprimality. -/
theorem prod_dvd_sum_cofactors (h : ∀ i ∈ s, m i ∣ a i) :
    (∏ i ∈ s, m i) ∣ ∑ i ∈ s, a i * ∏ j ∈ s.erase i, m j := by
  apply Finset.dvd_sum
  intro i hi
  rw [← mul_prod_erase s m hi]
  exact mul_dvd_mul (h i hi) dvd_rfl

/-- A single divisibility test for a family of pairwise coprime moduli. -/
theorem prod_dvd_sum_cofactors_iff (hc : Set.Pairwise ↑s (fun i j => IsCoprime (m i) (m j))) :
    (∏ i ∈ s, m i) ∣ ∑ i ∈ s, a i * ∏ j ∈ s.erase i, m j ↔ ∀ i ∈ s, m i ∣ a i := by
  refine ⟨fun h i hi => dvd_of_dvd_sum_cofactors hi (fun j hj => hc hi hj) ?_,
    prod_dvd_sum_cofactors⟩
  exact (dvd_prod_of_mem m hi).trans h

/-- A cofactor can equally be written as a product with a single factor replaced by one. -/
theorem prod_ite_eq_prod_erase {M : Type*} [CommMonoid M] (s : Finset ι)
    (m : ι → M) (i : ι) :
    (∏ j ∈ s, if j = i then 1 else m j) = ∏ j ∈ s.erase i, m j := by
  by_cases hi : i ∈ s
  · rw [← prod_erase_mul s (fun j => if j = i then 1 else m j) hi]
    simp only [↓reduceIte, mul_one]
    exact prod_congr rfl fun j hj => by simp only [ne_of_mem_erase hj, ↓reduceIte]
  · rw [erase_eq_of_notMem hi]
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := fun h : j = i => hi (h ▸ hj)
    simp only [hne, ↓reduceIte]

end Finset

open Finset

namespace Int

private theorem exists_prime_factorization_lt_of_not_dvd {D : ℕ} (hD : D ≠ 0)
    {x : ℤ} (hx : ¬(D : ℤ) ∣ x) :
    ∃ p : ℕ, p.Prime ∧ p ∣ D ∧ x ≠ 0 ∧ x.natAbs.factorization p < D.factorization p := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ dvd_zero _)
  have hn : x.natAbs ≠ 0 := natAbs_ne_zero.mpr hx0
  have hnd : ¬ D ∣ x.natAbs := fun h => hx (Int.natCast_dvd.mpr h)
  have hnle : ¬ D.factorization ≤ x.natAbs.factorization :=
    fun h => hnd ((Nat.factorization_le_iff_dvd hD hn).mp h)
  rw [Finsupp.le_iff] at hnle
  push Not at hnle
  obtain ⟨p, hp, hlt⟩ := hnle
  rw [Nat.support_factorization] at hp
  obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨p, hpp, hpd, hx0, hlt⟩

/-- If the nonzero summands have distinct valuations, then divisibility of the sum
by a prime power implies divisibility of each term. -/
theorem pow_dvd_summands_of_injOn_factorization {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {T : ι → ℤ} (hT : ∀ i ∈ s, T i ≠ 0)
    (hinj : Set.InjOn (fun i => (T i).natAbs.factorization p) ↑s) {k : ℕ}
    (h : (p : ℤ) ^ k ∣ ∑ i ∈ s, T i) : ∀ i ∈ s, (p : ℤ) ^ k ∣ T i := by
  classical
  have hdvd_iff :
      ∀ m i, i ∈ s → ((p : ℤ) ^ m ∣ T i ↔ m ≤ (T i).natAbs.factorization p) := by
    intro m i hi
    rw [← Nat.cast_pow, Int.natCast_dvd,
      hp.pow_dvd_iff_le_factorization (natAbs_ne_zero.mpr (hT i hi))]
  intro i hi
  obtain ⟨i0, hi0, hmin⟩ :=
    s.exists_min_image (fun j => (T j).natAbs.factorization p) ⟨i, hi⟩
  have hk : k ≤ (T i0).natAbs.factorization p := by
    by_contra hlt
    push Not at hlt
    have hrest : (p : ℤ) ^ ((T i0).natAbs.factorization p + 1) ∣ ∑ j ∈ s.erase i0, T j := by
      apply Finset.dvd_sum
      intro j hj
      have hjs := mem_of_mem_erase hj
      have hne := ne_of_mem_erase hj
      rw [hdvd_iff _ _ hjs]
      have h1 := hmin j hjs
      have h2 : (T j).natAbs.factorization p ≠ (T i0).natAbs.factorization p :=
        fun he => hne (hinj (Finset.mem_coe.mpr hjs) (Finset.mem_coe.mpr hi0) he)
      omega
    have hdiv : (p : ℤ) ^ ((T i0).natAbs.factorization p + 1) ∣ ∑ j ∈ s, T j :=
      (pow_dvd_pow _ (by omega)).trans h
    rw [← Finset.add_sum_erase s T hi0] at hdiv
    have hT0 : (p : ℤ) ^ ((T i0).natAbs.factorization p + 1) ∣ T i0 :=
      (dvd_add_left hrest).mp hdiv
    rw [hdvd_iff _ _ hi0] at hT0
    omega
  rw [hdvd_iff k i hi]
  have := hmin i hi
  omega

private theorem factorization_weighted_pow {p W : ℕ} (hW : W ≠ 0)
    (hp : W.factorization p = 1) {x : ℤ} (hx : x ≠ 0) (i a : ℕ) :
    ((W : ℤ) ^ i * x ^ a).natAbs.factorization p = i + a * x.natAbs.factorization p := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast,
    Nat.factorization_mul (pow_ne_zero _ hW) (pow_ne_zero _ (natAbs_ne_zero.mpr hx)),
    add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hp]
  ring

/-- If every prime dividing `D` occurs once in `W` and has multiplicity at most `a - b` in
`D`, a divisibility test on one weighted power sum forces `D` to divide each entry. -/
theorem dvd_of_dvd_weighted_pow_sum {D W a b : ℕ} (hD : D ≠ 0) (hW : W ≠ 0) (ha : b ≤ a)
    (hval : ∀ p : ℕ, p.Prime → p ∣ D → W.factorization p = 1 ∧ b + D.factorization p ≤ a)
    {n : ℕ → ℤ} (h : (D : ℤ) ^ (a - 1) ∣ ∑ i ∈ range b, (W : ℤ) ^ i * n i ^ a) :
    ∀ i < b, (D : ℤ) ∣ n i := by
  intro i hi
  by_contra hn
  obtain ⟨p, hp, hpd, hne, hlt⟩ := exists_prime_factorization_lt_of_not_dvd hD hn
  obtain ⟨hw, hb⟩ := hval p hp hpd
  let T (j : ℕ) := (W : ℤ) ^ j * n j ^ a
  let s := (range b).filter fun j => n j ≠ 0
  have hs (j) (hj : j ∈ s) := (mem_filter.mp hj).2
  have hT (j) (hj : j ∈ s) : T j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.2 hW)) (pow_ne_zero _ (hs j hj))
  have hv (j) (hj : j ∈ s) : (T j).natAbs.factorization p = j + a * (n j).natAbs.factorization p :=
    factorization_weighted_pow hW hw (hs j hj) j a
  have hinj : Set.InjOn (fun j => (T j).natAbs.factorization p) ↑s := by
    intro j hj l hl he
    have hj' := (mem_range.mp (mem_filter.mp hj).1).trans_le ha
    have hl' := (mem_range.mp (mem_filter.mp hl).1).trans_le ha
    change (T j).natAbs.factorization p = (T l).natAbs.factorization p at he
    rw [hv j hj, hv l hl] at he
    have hmod := congrArg (· % a) he
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hl'] using hmod
  have hsum : ∑ j ∈ s, T j = ∑ j ∈ range b, T j := by
    refine sum_subset (filter_subset _ _) fun j hj hj' => ?_
    have hn : n j = 0 := by_contra fun hne => hj' (mem_filter.mpr ⟨hj, hne⟩)
    simp only [T, hn, zero_pow (show a ≠ 0 by omega), mul_zero]
  have hd : (p : ℤ) ^ (D.factorization p * (a - 1)) ∣ ∑ j ∈ s, T j := by
    rw [hsum, pow_mul]
    have hpd' : (p : ℤ) ^ D.factorization p ∣ (D : ℤ) := by
      exact_mod_cast Nat.ordProj_dvd D p
    exact (pow_dvd_pow_of_dvd hpd' _).trans h
  have hi' : i ∈ s := mem_filter.mpr ⟨mem_range.mpr hi, hne⟩
  have hdiv := pow_dvd_summands_of_injOn_factorization hp hT hinj hd i hi'
  have hdiv' : p ^ (D.factorization p * (a - 1)) ∣ (T i).natAbs := by
    apply Int.natCast_dvd.mp
    simpa only [Nat.cast_pow] using hdiv
  have hle := (hp.pow_dvd_iff_le_factorization (natAbs_ne_zero.mpr (hT i hi'))).mp hdiv'
  rw [hv i hi'] at hle
  have he : D.factorization p * (a - 1) + D.factorization p = a * D.factorization p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a), mul_comm]
  have hl := Nat.mul_le_mul_left a hlt
  rw [Nat.mul_succ] at hl
  omega

end Int

namespace Rat

/-- One extra rational coordinate, with the same bounded denominator as the others, suffices
for an integrality test. The weights are powers of the primorial of the denominator bound. -/
theorem exists_int_eq_of_weighted_pow_sum {b D B a : ℕ} (hD : 0 < D) (hDB : D ≤ B)
    (ha : b + B ≤ a) {y : ℕ → ℚ} (hy : ∀ i ≤ b, ∃ z : ℤ, y i = (z : ℚ) / D)
    (hs : y b = ∑ i ∈ range b, (primorial B : ℚ) ^ i * y i ^ a) :
    ∀ i < b, ∃ z : ℤ, y i = (z : ℚ) := by
  choose n hn using fun i => show ∃ z : ℤ, i ≤ b → y i = (z : ℚ) / D from by
    by_cases hi : i ≤ b
    · obtain ⟨z, hz⟩ := hy i hi
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hclear : (n b : ℚ) * (D : ℚ) ^ (a - 1) =
      ∑ i ∈ range b, (primorial B : ℚ) ^ i * (n i : ℚ) ^ a := by
    have he := congrArg (fun x : ℚ => x * (D : ℚ) ^ a) hs
    rw [hn b le_rfl, sum_mul] at he
    have hL : (n b : ℚ) / D * (D : ℚ) ^ a = n b * (D : ℚ) ^ (a - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a), pow_succ]
      field_simp
    rw [hL] at he
    refine he.trans (sum_congr rfl fun i hi => ?_)
    rw [hn i (mem_range.mp hi).le, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero a hD')]
  have hdiv : (D : ℤ) ^ (a - 1) ∣ ∑ i ∈ range b, (primorial B : ℤ) ^ i * n i ^ a := by
    refine ⟨n b, ?_⟩
    rw [mul_comm]
    exact_mod_cast hclear.symm
  have hval (p : ℕ) (hp : p.Prime) (hpd : p ∣ D) :
      (primorial B).factorization p = 1 ∧ b + D.factorization p ≤ a := by
    refine ⟨Nat.factorization_eq_one_of_squarefree (squarefree_primorial B) hp
      (hp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hD hpd).trans hDB)), ?_⟩
    have h₁ : p ^ D.factorization p ≤ D := Nat.le_of_dvd hD (Nat.ordProj_dvd D p)
    have h₂ := (Nat.lt_pow_self hp.one_lt (n := D.factorization p)).le
    exact (Nat.add_le_add_left (h₂.trans (h₁.trans hDB)) b).trans ha
  intro i hi
  obtain ⟨z, hz⟩ := Int.dvd_of_dvd_weighted_pow_sum hD.ne' (primorial_ne_zero B)
    (by omega) hval hdiv i hi
  refine ⟨z, ?_⟩
  rw [hn i hi.le, hz, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hD']

end Rat
