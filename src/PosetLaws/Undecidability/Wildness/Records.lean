/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.SamplerDefs
public import PosetLaws.Undecidability.FourPortPrice.Basic
public import PosetLaws.Undecidability.Wildness.Setting

/-!
# Records at the samples

The tuple `j = (4b + a, N_e b, N_e p, 2^(N_e b + N_e p))` of a record `ρ = (a, b, p)` at the address
`e` seen by the price at the parameter `t = 2^l (4 + y) 2^(-3e-5)` of the cap
`2^l q_e(y) = τ t` (`sampleParam`): its ramp at phase `l` is the ramp `γ_ρ(y)` of the record, its
label at phase `l` is `N_e b` or `N_e p`, and a pair `(j', l')` of a record at another address
`e'` or of the other phase is inactive at `t` (its argument `N_{e'} t 2^(-l')` would have to lie
in `(3, 6)`, while it is `2^(3(e'-e) + l - l') (4 + y)`). At `t = 0` no pair is active, and a
pair active at `t > 0` has `j₁ t > 1`. The price of a pair is at most `1 / R_j` when the labels
are at most `R_j`.

Outline: GUIDE.md §11.8.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set FourPortPrice

/-- The parameter `t = 2^l (4 + y) 2^(-3e-5)` of the price at the cap `2^l q_e(y) = τ t`. -/
noncomputable def sampleParam (e : ℕ) (l : Fin 2) (y : ℝ) : ℝ :=
  2 ^ (l : ℕ) * (4 + y) * 2 ^ (-(3 * e + 5 : ℤ))

/-- The cap `2^l q_e(y)` is `τ` times the parameter. -/
theorem two_pow_mul_sampleCap (τ : ℝ) (e : ℕ) (l : Fin 2) (y : ℝ) :
    2 ^ (l : ℕ) * sampleCap τ e y = τ * sampleParam e l y := by
  unfold sampleCap sampleParam
  ring

/-- The parameter is positive for `y ≥ 0`. -/
theorem sampleParam_pos (e : ℕ) (l : Fin 2) {y : ℝ} (hy : 0 ≤ y) : 0 < sampleParam e l y := by
  unfold sampleParam
  have h4 : (0 : ℝ) < 4 + y := by linarith
  exact mul_pos (mul_pos (by positivity) h4) (by positivity)

/-- The parameter lies in `[0, 1]` for `y ∈ [0, 1]`. -/
theorem sampleParam_mem_Icc (e : ℕ) (l : Fin 2) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    sampleParam e l y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hy0, hy1⟩ := hy
  have hl : (2 : ℝ) ^ (l : ℕ) ≤ 2 := by fin_cases l <;> norm_num
  have hs0 : (0 : ℝ) < 2 ^ (-(3 * e + 5 : ℤ)) := by positivity
  have hs : (2 : ℝ) ^ (-(3 * e + 5 : ℤ)) ≤ 1 / 32 := by
    have h1 : (-(3 * e + 5 : ℤ)) = -((3 * e + 5 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (32 : ℝ) ≤ 2 ^ (3 * e + 5) := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (3 * e + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h1, zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) h2
  refine ⟨(sampleParam_pos e l hy0).le, ?_⟩
  unfold sampleParam
  have h5 : (2 : ℝ) ^ (l : ℕ) * (4 + y) ≤ 2 * 5 :=
    mul_le_mul hl (by linarith) (by linarith) (by norm_num)
  calc (2 : ℝ) ^ (l : ℕ) * (4 + y) * 2 ^ (-(3 * e + 5 : ℤ)) ≤ (2 * 5) * (1 / 32) :=
        mul_le_mul h5 hs hs0.le (by norm_num)
    _ ≤ 1 := by norm_num

/-- The caps `2^l q_e(y)` lie in `(0, τ]`. -/
theorem two_pow_mul_sampleCap_mem_Ioc {τ : ℝ} (hτ : 0 < τ) (e : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) : 2 ^ (l : ℕ) * sampleCap τ e y ∈ Ioc 0 τ := by
  rw [two_pow_mul_sampleCap]
  exact ⟨mul_pos hτ (sampleParam_pos e l hy.1),
    mul_le_of_le_one_right hτ.le (sampleParam_mem_Icc e l hy).2⟩

/-- The members of `tableTuples T` are the tuples of the records of `T`. -/
theorem mem_tableTuples {T : Set (ℕ × Record)} {j : Fin 4 → ℕ} :
    j ∈ tableTuples T ↔ ∃ e ρ, (e, ρ) ∈ T ∧ j = ρ.tuple e := by
  constructor
  · rintro ⟨⟨e, ρ⟩, hx, rfl⟩
    exact ⟨e, ρ, hx, rfl⟩
  · rintro ⟨e, ρ, hx, rfl⟩
    exact ⟨(e, ρ), hx, rfl⟩

namespace Record

/-- The first entry `4b + a` of the tuple, as a real number. -/
theorem cast_tuple_zero (ρ : Record) (e : ℕ) : ((ρ.tuple e 0 : ℕ) : ℝ) = 4 * ρ.b + ρ.a := by
  have h0 : (0 : ℤ) ≤ 4 * (ρ.b : ℤ) + ρ.a := by
    have := ρ.eight_le_b
    have := ρ.neg_one_le_a
    omega
  have h1 : ((4 * ρ.b + ρ.a).toNat : ℤ) = 4 * (ρ.b : ℤ) + ρ.a := Int.toNat_of_nonneg h0
  have h2 := congrArg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  exact h2

/-- The second entry of the tuple is `N_e b`. -/
theorem tuple_one (ρ : Record) (e : ℕ) : ρ.tuple e 1 = addrScale e * ρ.b :=
  rfl

/-- The fourth entry of the tuple is `2^(N_e b + N_e p)`. -/
theorem tuple_three (ρ : Record) (e : ℕ) :
    ρ.tuple e 3 = 2 ^ (addrScale e * ρ.b + addrScale e * ρ.p) :=
  rfl

/-- The entries of a tuple are positive. -/
theorem one_le_tuple (ρ : Record) (e : ℕ) (i : Fin 4) : 1 ≤ ρ.tuple e i := by
  have hb : 0 < addrScale e * ρ.b :=
    Nat.mul_pos (addrScale_pos e) (by have := ρ.eight_le_b; omega)
  have hp : 0 < addrScale e * ρ.p := Nat.mul_pos (addrScale_pos e) ρ.one_le_p
  fin_cases i
  · change 1 ≤ (4 * ρ.b + ρ.a).toNat
    have := ρ.eight_le_b
    have := ρ.neg_one_le_a
    omega
  · exact hb
  · exact hp
  · exact Nat.one_le_two_pow

/-- The label of the tuple at phase `l` is `N_e` times the label of the record. -/
theorem label_tuple (ρ : Record) (e : ℕ) (l : Fin 2) :
    FourPortPrice.label (ρ.tuple e) l = addrScale e * ρ.label l := by
  fin_cases l <;> rfl

/-- The parameter with the natural power `2^(3e+5)` in the denominator. -/
theorem sampleParam_eq_div (e : ℕ) (l : Fin 2) (y : ℝ) :
    sampleParam e l y = 2 ^ (l : ℕ) * (4 + y) / 2 ^ (3 * e + 5) := by
  unfold sampleParam
  have h1 : (-(3 * e + 5 : ℤ)) = -((3 * e + 5 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- At the sample, the ramp of the tuple at its own phase is the ramp of the record. -/
theorem ramp_tuple_sampleParam (ρ : Record) (e : ℕ) (l : Fin 2) (y : ℝ) :
    FourPortPrice.ramp (ρ.tuple e) l (sampleParam e l y) = ρ.ramp y := by
  unfold FourPortPrice.ramp Record.ramp
  rw [sampleParam_eq_div, tuple_one, cast_tuple_zero]
  congr 1
  unfold addrScale
  push_cast
  field_simp
  ring

/-- A tuple active at the sample of the address `e` and phase `l` is at the address `e` and the
phase `l`. -/
theorem eq_of_ramp_tuple_pos (ρ : Record) {e e' : ℕ} {l l' : Fin 2} {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (h : 0 < FourPortPrice.ramp (ρ.tuple e') l' (sampleParam e l y)) :
    e' = e ∧ l' = l := by
  obtain ⟨hy0, hy1⟩ := hy
  have hu : ((ρ.tuple e' 1 : ℕ) : ℝ) * sampleParam e l y / 2 ^ (l' : ℕ)
      - ((ρ.tuple e' 0 : ℕ) : ℝ)
      = ρ.b * (4 + y) * ((2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) / 2 ^ (3 * e + 5 + (l' : ℕ)))
        - (4 * ρ.b + ρ.a) := by
    rw [sampleParam_eq_div, tuple_one, cast_tuple_zero]
    unfold addrScale
    push_cast
    field_simp
    ring
  have h' := tent_pos_iff.1 h
  rw [hu] at h'
  obtain ⟨hu0, hu2⟩ := h'
  have hb : (8 : ℝ) ≤ ρ.b := by exact_mod_cast ρ.eight_le_b
  have hb0 : (0 : ℝ) ≤ ρ.b := by linarith
  have hab : (ρ.a : ℝ) + 1 ≤ ρ.b := by
    have : ρ.a + 1 ≤ (ρ.b : ℤ) := by have := ρ.a_lt_b; omega
    exact_mod_cast this
  have ha : (-1 : ℝ) ≤ ρ.a := by exact_mod_cast ρ.neg_one_le_a
  have hl := l.isLt
  have hl' := l'.isLt
  rcases lt_trichotomy (3 * e' + 5 + (l : ℕ)) (3 * e + 5 + (l' : ℕ)) with hlt | heq | hgt
  · exfalso
    have hq : (0 : ℝ) < 2 ^ (3 * e + 5 + (l' : ℕ)) := by positivity
    have h2 : (2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) * 2 ≤ 2 ^ (3 * e + 5 + (l' : ℕ)) := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show 3 * e' + 5 + (l : ℕ) + 1 ≤ 3 * e + 5 + (l' : ℕ) by omega)
      rwa [pow_succ] at this
    have hr2 : 2 * ((2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) / 2 ^ (3 * e + 5 + (l' : ℕ))) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hq]
      linarith
    have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) / 2 ^ (3 * e + 5 + (l' : ℕ)) := by
      positivity
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hy1) hb0) hr0,
      mul_nonneg (sub_nonneg.2 hr2) hb0]
  · exact ⟨by omega, Fin.ext (by omega)⟩
  · exfalso
    have hq : (0 : ℝ) < 2 ^ (3 * e + 5 + (l' : ℕ)) := by positivity
    have h2 : (2 : ℝ) ^ (3 * e + 5 + (l' : ℕ)) * 2 ≤ 2 ^ (3 * e' + 5 + (l : ℕ)) := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show 3 * e + 5 + (l' : ℕ) + 1 ≤ 3 * e' + 5 + (l : ℕ) by omega)
      rwa [pow_succ] at this
    have hr2 : 2 ≤ (2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) / 2 ^ (3 * e + 5 + (l' : ℕ)) := by
      rw [le_div_iff₀ hq]
      linarith
    have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * e' + 5 + (l : ℕ)) / 2 ^ (3 * e + 5 + (l' : ℕ)) := by
      positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hr2) hb0, mul_nonneg (mul_nonneg hy0 hb0) hr0]

end Record

/-- No pair with `j₀ ≥ 1` is active at `t = 0`. -/
theorem ramp_zero {j : Fin 4 → ℕ} (hj : 1 ≤ j 0) (l : Fin 2) : ramp j l 0 = 0 := by
  have h0 : (1 : ℝ) ≤ j 0 := by exact_mod_cast hj
  have hu : (j 1 : ℝ) * 0 / 2 ^ (l : ℕ) - (j 0 : ℝ) ≤ -1 := by
    rw [mul_zero, zero_div]
    linarith
  unfold ramp tent
  exact max_eq_left (((min_le_right _ _).trans (min_le_left _ _)).trans (hu.trans (by norm_num)))

/-- A pair with `j₀ ≥ 1` active at `t` has `j₁ t > 1`. -/
theorem one_lt_mul_of_ramp_pos {j : Fin 4 → ℕ} {l : Fin 2} {t : ℝ} (hj : 1 ≤ j 0)
    (h : 0 < ramp j l t) : 1 < (j 1 : ℝ) * t := by
  have h1 : (0 : ℝ) < (j 1 : ℝ) * t / 2 ^ (l : ℕ) - j 0 := (tent_pos_iff.1 h).1
  have h0 : (1 : ℝ) ≤ j 0 := by exact_mod_cast hj
  have hp : (1 : ℝ) ≤ 2 ^ (l : ℕ) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) < (j 1 : ℝ) * t / 2 ^ (l : ℕ) := by linarith
  have h3 : (2 : ℝ) ^ (l : ℕ) < (j 1 : ℝ) * t := (one_lt_div (by positivity)).1 h2
  linarith

/-- The price of a quadruple with a certificate is at most `1 / R_j`. -/
theorem pricePi_le_inv_leastHeight (E : Representation) {j : Fin 4 → ℕ}
    (hj : ∃ n, E.IsCertificate j n) (l : Fin 2) (t : ℝ) :
    pricePi E j l t ≤ (E.leastHeight j : ℝ)⁻¹ := by
  have hR1 : (1 : ℝ) ≤ E.leastHeight j := by exact_mod_cast E.one_le_leastHeight hj
  have hP : (FourPortPrice.label j l : ℝ) ≤ E.leastHeight j := by
    have h1 : j 1 ≤ E.leastHeight j := E.le_leastHeight hj 1
    have h2 : j 2 ≤ E.leastHeight j := E.le_leastHeight hj 2
    fin_cases l
    · change ((j 1 : ℕ) : ℝ) ≤ _
      exact_mod_cast h1
    · change ((j 2 : ℕ) : ℝ) ≤ _
      exact_mod_cast h2
  unfold pricePi
  have hγ0 := ramp_nonneg j l t
  have hγ1 := ramp_le_one j l t
  have hRpos : (0 : ℝ) < E.leastHeight j := by linarith
  have hRne : (E.leastHeight j : ℝ) ≠ 0 := hRpos.ne'
  have hinv1 : ((E.leastHeight j : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hq0 : 0 ≤ ramp j l t / E.leastHeight j := div_nonneg hγ0 hRpos.le
  have hq1 : ramp j l t / E.leastHeight j ≤ ((E.leastHeight j : ℝ))⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hRpos.le) hγ1
  have hpow : (ramp j l t / E.leastHeight j) ^ priceExp ≤ ((E.leastHeight j : ℝ))⁻¹ ^ 3 :=
    (pow_le_pow_left₀ hq0 hq1 _).trans
      (pow_le_pow_of_le_one (inv_nonneg.2 hRpos.le) hinv1 (by have := four_le_priceExp; omega))
  have hP2 : (FourPortPrice.label j l : ℝ) ^ 2 ≤ (E.leastHeight j : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2
  calc (FourPortPrice.label j l : ℝ) ^ 2 * (ramp j l t / E.leastHeight j) ^ priceExp
      ≤ (E.leastHeight j : ℝ) ^ 2 * ((E.leastHeight j : ℝ))⁻¹ ^ 3 :=
        mul_le_mul hP2 hpow (pow_nonneg hq0 _) (by positivity)
    _ = ((E.leastHeight j : ℝ))⁻¹ := by field_simp

end PosetLaws.Undecidability.Wildness
