/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.NumberTheory.PellMatiyasevic.Exponential
public import Mathlib.NumberTheory.Pell

/-!
# Step-down lemmas for the Pell equation

For `1 < a` let `xₙ = Pell.xn a1 n` and `yₙ = Pell.yn a1 n` (Matiyasevich–Robinson's and Jones's
`χ_a(n)`, `ψ_a(n)`). This file proves the facts behind the Diophantine definitions of
`c = ψ_a(b)` in J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982),
Lemmas 2.27–2.29, whose proofs are "the same as in [Matiyasevich–Robinson 1975, Theorem 4]
except that we work modulo `C` instead of `2C`".

## Main statements

* `Pell.exists_pos_dvd_yn`: every positive `m` divides some `yₙ` with `n > 0`
  (Matiyasevich–Robinson 1975, §2).
* `Pell.modEq_of_yn_modEq` (the *second step-down lemma*, `ψ` form; Matiyasevich–Robinson 1975,
  §2): if `0 < p ≤ q` and `y_r ≡ y_p (mod x_q)`, then `r ≡ ±p (mod 2q)`. Mathlib's
  `Pell.modEq_of_xn_modEq` is the `χ` form (Davis 1973, Lemma 2.24).
* `Pell.eq_of_modEq_or_add_modEq`: if `1 < b ≤ c = y_p`, `2b ≤ c` or `b` is odd, and
  `b ≡ ±p (mod c)`, then `p = b`. This is where Jones's hypothesis "`2B ≤ C` or `B` odd" enters.
* `Pell.eq_of_xn_modEq_of_modEq`, `Pell.eq_of_yn_modEq_of_modEq`: the sufficiency core of the
  step-down definitions. If `c = y_p` (for `a`), `c ∣ q`, `g ≡ 1 (mod c)`, `g ≡ a (mod x_q)`, the
  `g`-solution of index `r` has `y_r(g) ≡ b (mod c)`, and `x_r(g) ≡ x_p (mod x_q)` (respectively
  `y_r(g) ≡ y_p (mod x_q)`), then `p = b`.
-/

@[expose] public section

namespace Pell

variable {a : ℕ} (a1 : 1 < a)

/-! ### Divisibility -/

/-- `(a² − 1) m²` is not a square for `1 < a` and `m > 0`: otherwise `m ∣ k`, and cancelling `m²`
leaves `a² − 1 = j²`, which lies strictly between `(a − 1)²` and `a²`. -/
private theorem sq_mul_sub_one_not_isSquare {a m : ℕ} (a1 : 1 < a) (hm : 0 < m) :
    ¬ IsSquare (((a : ℤ) * a - 1) * (m : ℤ) ^ 2) := by
  rintro ⟨k, hk⟩
  have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast (a1 : 2 ≤ a)
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmk : (m : ℤ) ^ 2 ∣ k ^ 2 := ⟨(a : ℤ) * a - 1, by
    rw [pow_two k, ← hk]; ring⟩
  obtain ⟨j, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hmk
  have h2 : (m : ℤ) ^ 2 * ((a : ℤ) * a - 1) = (m : ℤ) ^ 2 * (j * j) := by
    calc (m : ℤ) ^ 2 * ((a : ℤ) * a - 1) = ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 := by ring
      _ = (m * j) * (m * j) := hk
      _ = (m : ℤ) ^ 2 * (j * j) := by ring
  have hj : (a : ℤ) * a - 1 = j * j := mul_left_cancel₀ (pow_ne_zero 2 hm0) h2
  have hjj : (j.natAbs : ℤ) * (j.natAbs : ℤ) = j * j := Int.natAbs_mul_self' j
  have ht : (0 : ℤ) ≤ (j.natAbs : ℤ) := by positivity
  generalize (j.natAbs : ℤ) = t at hjj ht
  have hlt : t < a := by nlinarith
  have hgt : (a : ℤ) - 1 < t := by nlinarith
  omega

/-- **Every positive integer divides some `yₙ` with `n > 0`.** -/
theorem exists_pos_dvd_yn {m : ℕ} (hm : 0 < m) : ∃ n, 0 < n ∧ m ∣ yn a1 n := by
  have ha2 : (2 : ℤ) ≤ a := by exact_mod_cast (a1 : 2 ≤ a)
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 :=
    mul_pos (by nlinarith) (pow_pos hm' 2)
  obtain ⟨x, y, hxy, hy0⟩ :=
    Pell.exists_of_not_isSquare hpos (sq_mul_sub_one_not_isSquare a1 hm)
  have haa : 1 ≤ a * a := by nlinarith
  obtain ⟨e, he⟩ : ∃ e, a * a = e + 1 := ⟨a * a - 1, by omega⟩
  have he' : (e : ℤ) = (a : ℤ) * a - 1 := by
    have := congrArg (fun t : ℕ => (t : ℤ)) he
    push_cast at this
    linarith
  have hne : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
  have hnat : x.natAbs * x.natAbs - e * (m * y.natAbs) * (m * y.natAbs) = 1 := by
    apply Nat.sub_eq_of_eq_add
    have hX : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := Int.natAbs_mul_self' x
    have hY : (y.natAbs : ℤ) * (y.natAbs : ℤ) = y * y := Int.natAbs_mul_self' y
    have key : (x.natAbs : ℤ) * (x.natAbs : ℤ) =
        1 + (e : ℤ) * ((m : ℤ) * (y.natAbs : ℤ)) * ((m : ℤ) * (y.natAbs : ℤ)) := by
      rw [hX, he']
      calc x * x = (x ^ 2 - ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 * y ^ 2) +
            ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 * (y * y) := by ring
        _ = 1 + ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 * (y * y) := by rw [hxy]
        _ = 1 + ((a : ℤ) * a - 1) * (m : ℤ) ^ 2 * ((y.natAbs : ℤ) * (y.natAbs : ℤ)) := by
          rw [hY]
        _ = _ := by ring
    exact_mod_cast key
  have hed : e = a * a - 1 := by omega
  rw [hed] at hnat
  obtain ⟨n, hXn, hYn⟩ := eq_pell a1 hnat
  refine ⟨n, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      subst h0
      rw [yn_zero] at hYn
      have : 0 < m * y.natAbs := Nat.mul_pos hm (Nat.pos_of_ne_zero hne)
      omega
    · exact h0
  · rw [← hYn]
    exact dvd_mul_right m _

/-! ### `y` modulo `xₙ` -/

/-- `yₙ < xₙ`. -/
theorem yn_lt_xn (n : ℕ) : yn a1 n < xn a1 n := by
  have h1 : xn a1 n * xn a1 n = (a * a - 1) * yn a1 n * yn a1 n + 1 := by
    have := pell_eq a1 n
    omega
  have h2 : 1 ≤ a * a - 1 := by
    have := d_pos a1
    omega
  by_contra hc
  push Not at hc
  have h3 : xn a1 n * xn a1 n ≤ yn a1 n * yn a1 n := Nat.mul_le_mul hc hc
  have h4 : 1 * (yn a1 n * yn a1 n) ≤ (a * a - 1) * (yn a1 n * yn a1 n) :=
    Nat.mul_le_mul h2 le_rfl
  nlinarith

/-- `y_{n+1} + yₙ < x_{n+1}`. -/
theorem yn_succ_add_yn_lt_xn_succ (n : ℕ) : yn a1 (n + 1) + yn a1 n < xn a1 (n + 1) := by
  have ha : (2 : ℤ) ≤ a := by exact_mod_cast a1
  have hx : (1 : ℤ) ≤ xn a1 n := by exact_mod_cast x_pos a1 n
  have hy : (0 : ℤ) ≤ yn a1 n := by positivity
  have h1 : (xn a1 (n + 1) : ℤ) = a * yn a1 (n + 1) - yn a1 n := xn_succ_eq a1 n
  have h2 : (yn a1 (n + 1) : ℤ) = xn a1 n + yn a1 n * a := by
    rw [yn_succ]
    push_cast
    ring
  rw [h2] at h1
  have h3 : (yn a1 (n + 1) + yn a1 n : ℤ) < xn a1 (n + 1) := by
    rw [h2, h1]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hx),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha) hy) (by linarith : (0 : ℤ) ≤ a + 1)]
  exact_mod_cast h3

/-- `2 yₙ = xₙ` only for `a = 2`, `n = 1`. -/
theorem eq_of_two_mul_yn_eq_xn {n : ℕ} (h : 2 * yn a1 n = xn a1 n) : a = 2 ∧ n = 1 := by
  have h1 : ((xn a1 n : ℕ) : ℤ) = 2 * (yn a1 n : ℤ) := by exact_mod_cast h.symm
  have h2 := xn_sq_eq a1 n
  rw [h1] at h2
  have h3 : (5 - (a : ℤ) ^ 2) * (yn a1 n : ℤ) ^ 2 = 1 := by nlinarith [h2]
  have ha : a ≤ 2 := by
    by_contra hc
    push Not at hc
    have h4 : (3 : ℤ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    have h5 : (0 : ℤ) ≤ (yn a1 n : ℤ) ^ 2 := by positivity
    have h6 : (0 : ℤ) ≤ ((a : ℤ) ^ 2 - 9) * (yn a1 n : ℤ) ^ 2 :=
      mul_nonneg (by nlinarith) h5
    nlinarith
  have ha2 : a = 2 := by omega
  have ha2' : (a : ℤ) = 2 := by exact_mod_cast ha2
  rw [ha2'] at h3
  have hy : (yn a1 n : ℤ) ^ 2 = 1 := by nlinarith [h3]
  have hy0 : (0 : ℤ) ≤ yn a1 n := by positivity
  have hy2 : (yn a1 n : ℤ) = 1 := by nlinarith
  have hy1 : yn a1 n = 1 := by exact_mod_cast hy2
  have hn : n ≤ yn a1 n := yn_ge_n a1 n
  rcases n with _ | _ | n
  · simp at h
  · exact ⟨ha2, rfl⟩
  · omega

/-- `x_{2n} + 1 = 2 xₙ²`. -/
theorem xn_two_mul_add_one (n : ℕ) : xn a1 (2 * n) + 1 = 2 * (xn a1 n * xn a1 n) := by
  have h := pell_eq a1 n
  rw [show 2 * n = n + n by ring, xn_add]
  omega

/-- `y_{2n} = 2 xₙ yₙ`. -/
theorem yn_two_mul (n : ℕ) : yn a1 (2 * n) = 2 * (xn a1 n * yn a1 n) := by
  rw [show 2 * n = n + n by ring, yn_add]
  ring

/-- `y_{2n+j} + y_j ≡ 0 (mod xₙ)`. -/
theorem yn_two_mul_add_add_modEq (n j : ℕ) : yn a1 (2 * n + j) + yn a1 j ≡ 0 [MOD xn a1 n] := by
  have e := xn_two_mul_add_one a1 n
  rw [Nat.modEq_zero_iff_dvd, yn_add a1 (2 * n) j, yn_two_mul a1 n]
  refine ⟨2 * (xn a1 n * yn a1 j) + 2 * (yn a1 n * xn a1 j), ?_⟩
  have e2 : xn a1 (2 * n) * yn a1 j + yn a1 j = 2 * (xn a1 n * xn a1 n) * yn a1 j := by
    rw [← e]
    ring
  linarith [e2]

/-- `y_{2n−j} ≡ y_j (mod xₙ)` for `j ≤ 2n`. -/
theorem yn_two_mul_sub_modEq {n j : ℕ} (h : j ≤ 2 * n) :
    yn a1 (2 * n - j) ≡ yn a1 j [MOD xn a1 n] := by
  have h1 : (yn a1 (2 * n - j) : ℤ) = (xn a1 j : ℤ) * (yn a1 (2 * n) : ℤ)
      - (xn a1 (2 * n) : ℤ) * (yn a1 j : ℤ) := yz_sub a1 h
  have k1' : (xn a1 (2 * n) : ℤ) + 1 = 2 * ((xn a1 n : ℤ) * (xn a1 n : ℤ)) := by
    exact_mod_cast xn_two_mul_add_one a1 n
  have k1 : (xn a1 (2 * n) : ℤ) = 2 * ((xn a1 n : ℤ) * (xn a1 n : ℤ)) - 1 := by linarith
  have k2 : (yn a1 (2 * n) : ℤ) = 2 * ((xn a1 n : ℤ) * (yn a1 n : ℤ)) := by
    exact_mod_cast yn_two_mul a1 n
  rw [Nat.modEq_iff_dvd]
  refine ⟨2 * (xn a1 n : ℤ) * (yn a1 j : ℤ) - 2 * (xn a1 j : ℤ) * (yn a1 n : ℤ), ?_⟩
  rw [h1, k2, k1]
  ring

/-- `y_{4n+j} ≡ y_j (mod xₙ)`. -/
theorem yn_four_mul_add_modEq (n j : ℕ) : yn a1 (4 * n + j) ≡ yn a1 j [MOD xn a1 n] := by
  have e : 4 * n + j = 2 * n + (2 * n + j) := by ring
  rw [e]
  have h1 := yn_two_mul_add_add_modEq a1 n (2 * n + j)
  have h2 : yn a1 j + yn a1 (2 * n + j) ≡ 0 [MOD xn a1 n] := by
    rw [add_comm]
    exact yn_two_mul_add_add_modEq a1 n j
  exact Nat.ModEq.add_right_cancel' (yn a1 (2 * n + j)) (h1.trans h2.symm)

/-- `y_{4nk+j} ≡ y_j (mod xₙ)`. -/
theorem yn_four_mul_mul_add_modEq (n k j : ℕ) :
    yn a1 (4 * n * k + j) ≡ yn a1 j [MOD xn a1 n] := by
  induction k generalizing j with
  | zero => simp only [mul_zero, zero_add]; exact Nat.ModEq.refl _
  | succ k ih =>
    have e : 4 * n * (k + 1) + j = 4 * n * k + (4 * n + j) := by ring
    rw [e]
    exact (ih (4 * n + j)).trans (yn_four_mul_add_modEq a1 n j)

/-- For `i, j ≤ q`, `yᵢ ≡ yⱼ (mod x_q)` forces `i = j`: both values are below `x_q`. -/
private theorem yn_modEq_eq_of_le {q i j : ℕ} (hi : i ≤ q) (hj : j ≤ q)
    (h : yn a1 i ≡ yn a1 j [MOD xn a1 q]) : i = j := by
  have hlt : ∀ k, k ≤ q → yn a1 k < xn a1 q := fun k hk =>
    lt_of_le_of_lt ((strictMono_y a1).monotone hk) (yn_lt_xn a1 q)
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (hlt i hi), Nat.mod_eq_of_lt (hlt j hj)] at h
  exact (strictMono_y a1).injective h

/-- For `0 < j ≤ q` and `i ≤ q`, `yᵢ + yⱼ ≡ 0 (mod x_q)` forces `i = j = q`
and `2 y_q = x_q`. -/
private theorem yn_add_modEq_zero_eq {q i j : ℕ} (hj0 : 0 < j) (hi : i ≤ q) (hj : j ≤ q)
    (h : yn a1 i + yn a1 j ≡ 0 [MOD xn a1 q]) :
    i = q ∧ j = q ∧ 2 * yn a1 q = xn a1 q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hmono := (strictMono_y a1).monotone
  have hkey : yn a1 (m + 1) + yn a1 m < xn a1 (m + 1) := yn_succ_add_yn_lt_xn_succ a1 m
  have hyj : 0 < yn a1 j := lt_of_lt_of_le hj0 (yn_ge_n a1 j)
  have hle : yn a1 i + yn a1 j ≤ 2 * yn a1 (m + 1) := by
    have := hmono hi
    have := hmono hj
    omega
  have hlt : yn a1 i + yn a1 j < 2 * xn a1 (m + 1) := by
    have := yn_lt_xn a1 (m + 1)
    omega
  obtain ⟨c, hc⟩ := Nat.modEq_zero_iff_dvd.1 h
  have hc2 : c < 2 := by
    by_contra hc2
    push Not at hc2
    have : xn a1 (m + 1) * 2 ≤ xn a1 (m + 1) * c := Nat.mul_le_mul_left _ hc2
    omega
  have hc1 : c = 1 := by
    rcases Nat.lt_or_ge c 1 with h0 | h0
    · have : c = 0 := by omega
      subst this
      omega
    · omega
  subst hc1
  have hsum : yn a1 i + yn a1 j = xn a1 (m + 1) := by omega
  have hi' : i = m + 1 := by
    by_contra hne
    have := hmono (show i ≤ m by omega)
    have := hmono hj
    omega
  have hj' : j = m + 1 := by
    by_contra hne
    have := hmono (show j ≤ m by omega)
    have := hmono hi
    omega
  subst hi' hj'
  exact ⟨rfl, rfl, by omega⟩

/-- If `0 < p ≤ q`, `t < 4q` and `y_t ≡ y_p (mod x_q)`, then `t = p` or `t + p = 2q`,
or `a = 2`, `q = 1` and `t = 3` (where `t ≡ p (mod 2q)` as well). -/
theorem eq_or_of_yn_modEq_of_lt {p q t : ℕ} (hp : 0 < p) (hpq : p ≤ q) (ht : t < 4 * q)
    (h : yn a1 t ≡ yn a1 p [MOD xn a1 q]) :
    t = p ∨ t + p = 2 * q ∨ (a = 2 ∧ q = 1 ∧ t = 3) := by
  rcases le_total t q with htq | hqt
  · exact Or.inl (yn_modEq_eq_of_le a1 htq hpq h)
  rcases Nat.lt_or_ge (2 * q) t with ht2 | ht2
  · -- `2q < t < 4q`: write `t = 2q + j` with `0 < j < 2q`
    obtain ⟨j, rfl⟩ : ∃ j, t = 2 * q + j := ⟨t - 2 * q, by omega⟩
    have hz := yn_two_mul_add_add_modEq a1 q j
    have hpj : yn a1 p + yn a1 j ≡ 0 [MOD xn a1 q] := (h.symm.add_right _).trans hz
    rcases Nat.lt_or_ge q j with hjq | hjq
    · -- `q < j < 2q`: reflect `j` to `k = 2q - j < q`, then the sum forces `k = q`: absurd
      have hk := yn_two_mul_sub_modEq a1 (n := q) (j := j) (by omega)
      have hpk : yn a1 p + yn a1 (2 * q - j) ≡ 0 [MOD xn a1 q] :=
        (Nat.ModEq.add_left (yn a1 p) hk).trans hpj
      obtain ⟨-, hk', -⟩ := yn_add_modEq_zero_eq a1 (by omega) hpq (by omega) hpk
      omega
    · obtain ⟨hpq', hjq', he⟩ := yn_add_modEq_zero_eq a1 (by omega) hpq hjq hpj
      obtain ⟨ha, hq1⟩ := eq_of_two_mul_yn_eq_xn a1 he
      exact Or.inr (Or.inr ⟨ha, hq1, by omega⟩)
  · -- `q < t ≤ 2q`: reflect `t` to `j = 2q - t < q`
    have h1 := yn_two_mul_sub_modEq a1 (n := q) (j := 2 * q - t) (by omega)
    rw [show 2 * q - (2 * q - t) = t by omega] at h1
    have hj : 2 * q - t = p := yn_modEq_eq_of_le a1 (by omega) hpq (h1.symm.trans h)
    exact Or.inr (Or.inl (by omega))

/-- **The second step-down lemma** (`ψ` form, Matiyasevich–Robinson 1975, §2): if `0 < p ≤ q` and
`y_r ≡ y_p (mod x_q)`, then `r ≡ p` or `r ≡ −p (mod 2q)`. -/
theorem modEq_of_yn_modEq {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (h : yn a1 r ≡ yn a1 p [MOD xn a1 q]) : r ≡ p [MOD 2 * q] ∨ r + p ≡ 0 [MOD 2 * q] := by
  have hq : 0 < q := hp.trans_le hpq
  have hrt2 : r ≡ r % (4 * q) [MOD 2 * q] :=
    (Nat.mod_modEq r (4 * q)).symm.of_dvd ⟨2, by ring⟩
  have hyt : yn a1 (r % (4 * q)) ≡ yn a1 p [MOD xn a1 q] := by
    have := yn_four_mul_mul_add_modEq a1 q (r / (4 * q)) (r % (4 * q))
    rw [Nat.div_add_mod] at this
    exact this.symm.trans h
  rcases eq_or_of_yn_modEq_of_lt a1 hp hpq (Nat.mod_lt r (by omega)) hyt with e | e | ⟨-, hq1, e⟩
  · exact Or.inl (e ▸ hrt2)
  · refine Or.inr ((hrt2.add_right p).trans ?_)
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
  · subst hq1
    have hp1 : p = 1 := by omega
    subst hp1
    left
    rw [e] at hrt2
    exact hrt2.trans (by decide)

/-! ### Resolving the sign -/

/-- `2n ≤ yₙ` for `n ≥ 2`. -/
theorem two_mul_le_yn {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ yn a1 n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : yn a1 2 + yn a1 0 = 2 * a * yn a1 1 := yn_succ_succ a1 0
    rw [yn_zero, yn_one] at h
    omega
  | succ k hk ih =>
    rw [yn_succ a1 k]
    nlinarith [Nat.mul_le_mul_left (yn a1 k) (show 2 ≤ a by omega)]

/-- `yₙ = n + k (a − 1)` for a natural number `k`, positive if `2 ≤ n`. -/
theorem exists_yn_eq_add_mul (n : ℕ) :
    ∃ k : ℕ, (yn a1 n : ℤ) = n + k * ((a : ℤ) - 1) ∧ (2 ≤ n → 0 < k) := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (yn_ge_n a1 n)).1 (yn_modEq_a_sub_one a1 n).symm
  have hy : yn a1 n = n + k * (a - 1) := by
    have := yn_ge_n a1 n
    rw [mul_comm]
    omega
  refine ⟨k, by rw [hy]; push_cast [Nat.cast_sub a1.le]; ring, fun hn => ?_⟩
  have := two_mul_le_yn a1 hn
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  omega

/-- If `1 < b ≤ y_p`, `2b ≤ y_p` or `b` is odd, and `b ≡ ±p (mod y_p)`, then `p = b`. -/
theorem eq_of_modEq_or_add_modEq {p b : ℕ} (hb : 1 < b) (hbc : b ≤ yn a1 p)
    (hpar : 2 * b ≤ yn a1 p ∨ Odd b) (h : b ≡ p [MOD yn a1 p] ∨ b + p ≡ 0 [MOD yn a1 p]) :
    p = b := by
  have hp2 : 2 ≤ p := by
    rcases p with _ | _ | p
    · rw [yn_zero] at hbc
      omega
    · rw [yn_one] at hbc
      omega
    · omega
  have h2p : 2 * p ≤ yn a1 p := two_mul_le_yn a1 hp2
  have hpc : p ≤ yn a1 p := yn_ge_n a1 p
  have hpar2 : yn a1 p % 2 = p % 2 := yn_modEq_two a1 p
  rcases h with h | h
  · have h' : b % yn a1 p = p % yn a1 p := h
    have hpl : p % yn a1 p = p := Nat.mod_eq_of_lt (by omega)
    rcases lt_or_eq_of_le hbc with hbl | hbe
    · have hbl' : b % yn a1 p = b := Nat.mod_eq_of_lt hbl
      omega
    · rw [hbe, Nat.mod_self] at h'
      omega
  · obtain ⟨k, hk⟩ := Nat.modEq_zero_iff_dvd.1 h
    have hk1 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hk2 : k < 2 := by
      by_contra hk2
      push Not at hk2
      nlinarith
    obtain rfl : k = 1 := by omega
    rcases hpar with hpar | ⟨j, hj⟩
    · omega
    · omega

/-! ### The sufficiency core of the step-down definitions -/

/-- **Step-down, `χ` form** (the core of Jones's Lemma 2.28): let `1 < b ≤ c = y_p(a)` with
`2b ≤ c` or `b` odd, `0 < q`, `c ∣ q`, `g ≡ 1 (mod c)` and `g ≡ a (mod x_q(a))`. If
`y_r(g) ≡ b (mod c)` and `x_r(g) ≡ x_p(a) (mod x_q(a))`, then `p = b`. -/
theorem eq_of_xn_modEq_of_modEq {g b p q r : ℕ} (g1 : 1 < g) (hb : 1 < b) (hbc : b ≤ yn a1 p)
    (hpar : 2 * b ≤ yn a1 p ∨ Odd b) (hq : 0 < q) (hcq : yn a1 p ∣ q)
    (hg1 : g ≡ 1 [MOD yn a1 p]) (hga : g ≡ a [MOD xn a1 q])
    (hr : yn g1 r ≡ b [MOD yn a1 p]) (hx : xn g1 r ≡ xn a1 p [MOD xn a1 q]) : p = b := by
  have hrb : r ≡ b [MOD yn a1 p] :=
    ((yn_modEq_a_sub_one g1 r).of_dvd ((Nat.modEq_iff_dvd' g1.le).1 hg1.symm)).symm.trans hr
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by subst h; simp at hbc; omega
  have hpq : p ≤ q := (yn_ge_n a1 p).trans (Nat.le_of_dvd hq hcq)
  have hxr : xn a1 r ≡ xn a1 p [MOD xn a1 q] :=
    ((xy_modEq_of_modEq g1 a1 hga r).1).symm.trans hx
  refine eq_of_modEq_or_add_modEq a1 hb hbc hpar ?_
  have hd : yn a1 p ∣ 4 * q := hcq.mul_left 4
  rcases modEq_of_xn_modEq a1 hp hpq hxr with h | h
  · exact Or.inl (hrb.symm.trans (h.of_dvd hd))
  · exact Or.inr ((hrb.symm.add_right p).trans (h.of_dvd hd))

/-- **Step-down, `ψ` form** (the core of Jones's Lemma 2.27): as `eq_of_xn_modEq_of_modEq`,
with `y_r(g) ≡ y_p(a) (mod x_q(a))` in place of the congruence of the `x`'s. -/
theorem eq_of_yn_modEq_of_modEq {g b p q r : ℕ} (g1 : 1 < g) (hb : 1 < b) (hbc : b ≤ yn a1 p)
    (hpar : 2 * b ≤ yn a1 p ∨ Odd b) (hq : 0 < q) (hcq : yn a1 p ∣ q)
    (hg1 : g ≡ 1 [MOD yn a1 p]) (hga : g ≡ a [MOD xn a1 q])
    (hr : yn g1 r ≡ b [MOD yn a1 p]) (hy : yn g1 r ≡ yn a1 p [MOD xn a1 q]) : p = b := by
  have hrb : r ≡ b [MOD yn a1 p] :=
    ((yn_modEq_a_sub_one g1 r).of_dvd ((Nat.modEq_iff_dvd' g1.le).1 hg1.symm)).symm.trans hr
  have hp : 0 < p := Nat.pos_of_ne_zero fun h => by subst h; simp at hbc; omega
  have hpq : p ≤ q := (yn_ge_n a1 p).trans (Nat.le_of_dvd hq hcq)
  have hyr : yn a1 r ≡ yn a1 p [MOD xn a1 q] :=
    ((xy_modEq_of_modEq g1 a1 hga r).2).symm.trans hy
  refine eq_of_modEq_or_add_modEq a1 hb hbc hpar ?_
  have hd : yn a1 p ∣ 2 * q := hcq.mul_left 2
  rcases modEq_of_yn_modEq a1 hp hpq hyr with h | h
  · exact Or.inl (hrb.symm.trans (h.of_dvd hd))
  · exact Or.inr ((hrb.symm.add_right p).trans (h.of_dvd hd))

end Pell
