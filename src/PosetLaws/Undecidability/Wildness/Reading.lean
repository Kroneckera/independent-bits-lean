/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.ReaderBasic
public import PosetLaws.Undecidability.Wildness.TableBasic
public import PosetLaws.Undecidability.Wildness.Records
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Statement 3: reading partial computable functions at two caps and at one cap

For an objective with `ReaderData` for the fixed table and an offset `r₀` with `16 C ≤ 2^r₀` and
`16 ≤ ξ 2^r₀` (`exists_readOffset`), let `j = ⟨i, n, r₀⟩` and `e = 2j`. If `Φ(i, n)` is
undefined, no record lies at `e` and `D(δ_j) = D(2δ_j) = 0`. If `Φ(i, n) = k`, the reading record
`ρ = (-1, b, p)` is the only record at `e`, fully active at `y = 0`, and with
`R = [N_e b (2S + 1)]⁴ ≥ 2^(e+k+1)` we have `1/R ≤ ξ` and `(k + 2) C / R ≤ 1/16`, so
`c Λ_l² R^(-M) ≤ D(2^l δ_j) ≤ (1 + C/R) c Λ_l² R^(-M)` with `Λ₀ = N_e b`, `Λ₁ = N_e p`.

* Two caps (`ReaderData.twoCapReading`): the ratio `D(2δ_j)/D(δ_j)` lies between
  `(p/b)²/(1 + C/R)` and `(1 + C/R)(p/b)²`, hence within `1/4` of `k + 1`.
* One cap (`ReaderData.oneCapReading`): `R^M = I^(4M) Λ₀²` with
  `I = 2^((2M-1)(e+k+1)) (2S + 1)`, so `Θ = (c/D(δ_j))^(1/(4M))` lies in `[I (1 + C/R)^(-1), I]`,
  within `1/4` of `I`; hence `Y = I` and `v₂(Y)/(2M - 1) - 2j - 1 = k`.

Outline: GUIDE.md §11.12.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set FourPortPrice GateMachine

/-- **The ratio at two caps**: if `D₀ ∈ [A₀, (1+u) A₀]`, `D₁ ∈ [r A₀, (1+u) r A₀]`,
`|r - x| ≤ 1/8` and `(x+1) u ≤ 1/16`, then `|D₁ / D₀ - x| < 1/4`. -/
theorem abs_div_sub_lt_of_mem_Icc {A₀ D₀ D₁ u r x : ℝ} (hA₀ : 0 < A₀) (hu : 0 ≤ u) (hr0 : 0 ≤ r)
    (hD₀ : D₀ ∈ Icc A₀ ((1 + u) * A₀)) (hD₁ : D₁ ∈ Icc (r * A₀) ((1 + u) * (r * A₀)))
    (hr : |r - x| ≤ 1 / 8) (hux : (x + 1) * u ≤ 1 / 16) :
    |D₁ / D₀ - x| < 1 / 4 := by
  obtain ⟨hrx₁, hrx₂⟩ := abs_le.mp hr
  have hD₀pos : 0 < D₀ := hA₀.trans_le hD₀.1
  have hru : r * u ≤ 1 / 16 := (mul_le_mul_of_nonneg_right (by linarith) hu).trans hux
  have hup : D₁ / D₀ ≤ r + r * u := by
    rw [div_le_iff₀ hD₀pos]
    calc D₁ ≤ (1 + u) * (r * A₀) := hD₁.2
      _ = (r + r * u) * A₀ := by ring
      _ ≤ (r + r * u) * D₀ := by gcongr; exact hD₀.1
  have hlo : r - r * u ≤ D₁ / D₀ := by
    rw [le_div_iff₀ hD₀pos]
    calc (r - r * u) * D₀ ≤ (r - r * u) * ((1 + u) * A₀) := by
          gcongr
          · nlinarith
          · exact hD₀.2
      _ = r * A₀ - r * u ^ 2 * A₀ := by ring
      _ ≤ r * A₀ := sub_le_self _ (by positivity)
      _ ≤ D₁ := hD₁.1
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **The fourth root at one cap**: if `c/x ≤ I^(4M) ≤ (1 + u) (c/x)` and `I u < 1/4`, then
`Θ = (c/x)^(1/(4M))` is within `1/4` of `I`. -/
theorem abs_oneCapTheta_sub_lt {M : ℕ} (hM : 1 ≤ M) {c : ℚ} (hc : 0 < c) {x u : ℝ} {I : ℕ}
    (hx : 0 < x) (hu : 0 ≤ u) (hIu : (I : ℝ) * u < 1 / 4)
    (hhi : (c : ℝ) / x ≤ (I : ℝ) ^ (4 * M)) (hlo : (I : ℝ) ^ (4 * M) ≤ (1 + u) * (c / x)) :
    |oneCapTheta M c x - I| < 1 / 4 := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hq : 0 < (c : ℝ) / x := div_pos hcR hx
  have hI1 : (1 : ℝ) ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h
      rw [Nat.cast_zero, zero_pow (by omega)] at hhi
      linarith
    · have h1 : 1 ≤ I := h
      exact_mod_cast h1
  have hu1 : u ≤ 1 / 4 := by nlinarith [mul_nonneg (sub_nonneg.2 hI1) hu]
  have hT : ((4 * M : ℝ))⁻¹ = (((4 * M : ℕ) : ℝ))⁻¹ := by norm_num
  have hn0 : 4 * M ≠ 0 := by omega
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  rw [oneCapTheta, hT]
  have hup : ((c : ℝ) / x) ^ (((4 * M : ℕ) : ℝ))⁻¹ ≤ (I : ℝ) := by
    calc ((c : ℝ) / x) ^ (((4 * M : ℕ) : ℝ))⁻¹
        ≤ ((I : ℝ) ^ (4 * M)) ^ (((4 * M : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow hq.le hhi (by positivity)
      _ = (I : ℝ) := Real.pow_rpow_inv_natCast hI0 hn0
  have hpow : ((I : ℝ) * (1 - u)) ^ (4 * M) ≤ (c : ℝ) / x := by
    have h1 : (1 - u) ^ (4 * M) ≤ 1 - u := pow_le_of_le_one (by linarith) (by linarith) hn0
    have h2 : (I : ℝ) ^ (4 * M) / (1 + u) ≤ (c : ℝ) / x := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hlo]
    have h3 : (1 - u) ^ (4 * M) * (1 + u) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + u), sq_nonneg u]
    have hI : (0 : ℝ) ≤ (I : ℝ) ^ (4 * M) := pow_nonneg hI0 _
    have h4 : (I : ℝ) ^ (4 * M) * (1 - u) ^ (4 * M) ≤ (I : ℝ) ^ (4 * M) / (1 + u) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hI]
    rw [mul_pow]
    exact h4.trans h2
  have hlo' : (I : ℝ) * (1 - u) ≤ ((c : ℝ) / x) ^ (((4 * M : ℕ) : ℝ))⁻¹ := by
    have hnn : (0 : ℝ) ≤ (I : ℝ) * (1 - u) := mul_nonneg hI0 (by linarith)
    calc (I : ℝ) * (1 - u)
        = (((I : ℝ) * (1 - u)) ^ (4 * M)) ^ (((4 * M : ℕ) : ℝ))⁻¹ :=
          (Real.pow_rpow_inv_natCast hnn hn0).symm
      _ ≤ ((c : ℝ) / x) ^ (((4 * M : ℕ) : ℝ))⁻¹ :=
          Real.rpow_le_rpow (pow_nonneg hnn _) hpow (by positivity)
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- An element within `1/2` of an integer rounds to it. -/
theorem round_eq_of_abs_sub_lt_half {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] {x : α} {n : ℤ} (h : |x - n| < 1 / 2) : round x = n := by
  rw [round_eq_iff]
  obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp h
  constructor <;> linarith

/-- `v₂(2^a (2s + 1)) = a`. -/
theorem padicValInt_two_pow_mul_odd (a s : ℕ) :
    padicValInt 2 ((2 ^ a * (2 * s + 1) : ℕ) : ℤ) = a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.of_nat, Nat.multiplicity_mul (by positivity) (by omega),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by omega), add_zero]

/-- The height of the reading record is at least `2^(e + k + 1)`. -/
theorem two_pow_le_readerHeight (S : ℕ → Record → ℕ) (e k : ℕ) :
    2 ^ (e + k + 1) ≤ readerHeight S e (readRecord e k) :=
  calc 2 ^ (e + k + 1) ≤ 2 ^ (2 * priceExp * (e + k + 1)) :=
        Nat.pow_le_pow_right two_pos
          (Nat.le_mul_of_pos_left _ (by have := four_le_priceExp; omega))
    _ = addrScale e * readScale e k := (addrScale_mul_readScale e k).symm
    _ ≤ addrScale e * readScale e k * (2 * S e (readRecord e k) + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (addrScale e * readScale e k * (2 * S e (readRecord e k) + 1)) ^ 4 :=
        Nat.le_self_pow (by norm_num) _
    _ = readerHeight S e (readRecord e k) := by rw [readerHeight, readRecord_b]

/-- `R^M = I^(4M) Λ²` for the reading record, with `Λ = N_e b = 2^(2M(e+k+1))` and
`I = 2^((2M-1)(e+k+1)) (2S + 1)`. -/
theorem readerHeight_pow_priceExp (S : ℕ → Record → ℕ) (e k : ℕ) :
    readerHeight S e (readRecord e k) ^ priceExp =
      (2 ^ ((2 * priceExp - 1) * (e + k + 1)) * (2 * S e (readRecord e k) + 1)) ^ (4 * priceExp) *
        (addrScale e * readScale e k) ^ 2 := by
  have hP : 1 ≤ priceExp := by have := four_le_priceExp; omega
  rw [readerHeight, readRecord_b, addrScale_mul_readScale]
  obtain ⟨M, hM⟩ : ∃ M, priceExp = M + 1 := ⟨priceExp - 1, by omega⟩
  have h21 : 2 * priceExp - 1 = 2 * M + 1 := by omega
  rw [h21, hM]
  generalize e + k + 1 = n
  generalize 2 * S e (readRecord e k) + 1 = T
  ring

/-- `I ≤ R^(1/4)`: `2^((2M-1)(e+k+1)) (2S + 1) ≤ N_e b (2S + 1)`. -/
theorem two_pow_mul_le_addrScale_mul (S : ℕ → Record → ℕ) (e k : ℕ) :
    2 ^ ((2 * priceExp - 1) * (e + k + 1)) * (2 * S e (readRecord e k) + 1) ≤
      addrScale e * readScale e k * (2 * S e (readRecord e k) + 1) := by
  rw [addrScale_mul_readScale]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega)))

variable {T : Set (ℕ × Record)} {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ} {c ξ : ℚ}
  {C K : ℝ} {S : ℕ → Record → ℕ}

/-- At a cap where `ρ` is the only record at `e`, fully active, and `1/R ≤ ξ`:
`c Λ² R^(-M) ≤ D ≤ (1 + C/R) c Λ² R^(-M)`. -/
theorem ReaderData.capExcess_mem_Icc (hR : ReaderData T d f c ξ C K S) {e : ℕ} {ρ : Record}
    (hρ : (e, ρ) ∈ T) (huniq : ∀ ρ', (e, ρ') ∈ T → ρ' = ρ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hγ : ρ.ramp y = 1) (hξ : ((readerHeight S e ρ : ℕ) : ℝ)⁻¹ ≤ ξ) (l : Fin 2) :
    capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) ∈
      Icc (c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 * ((readerHeight S e ρ : ℝ)⁻¹) ^ priceExp)
        ((1 + C / readerHeight S e ρ) *
          (c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
            ((readerHeight S e ρ : ℝ)⁻¹) ^ priceExp)) := by
  have hpos : 0 < ρ.ramp y := by rw [hγ]; norm_num
  have hlo := hR.le_capExcess_of_active e hy l hρ hpos
  have hup := hR.capExcess_le_of_unique e hy l huniq
  have hmin : min (ξ : ℝ) (1 / (readerHeight S e ρ : ℝ)) = (readerHeight S e ρ : ℝ)⁻¹ := by
    rw [one_div]
    exact min_eq_right hξ
  rw [hγ, hmin] at hlo
  rw [hγ, one_div] at hup
  exact ⟨hlo, hup.trans (le_of_eq (by ring))⟩

/-- When `Φ(i, n)` is undefined, `D` vanishes at both caps of `⟨i, n, r⟩`. -/
theorem ReaderData.capExcess_readCap_eq_zero (hR : ReaderData fixedTable d f c ξ C K S)
    {r i n : ℕ} (h : ¬(phi i n).Dom) (l : Fin 2) :
    capExcess f (2 ^ (l : ℕ) * readCap (2 ^ (-(d + 2 : ℤ))) (readAddress r i n)) = 0 := by
  rw [← sampleCap_two_mul_zero]
  have hy : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  apply le_antisymm
  · apply hR.capExcess_le_zero (2 * readAddress r i n) hy l
    intro ρ hρ _
    obtain ⟨k, hk, -⟩ := mem_fixedTable_even_iff.1 hρ
    exact h (Part.dom_iff_mem.2 ⟨k, hk⟩)
  · exact hR.excess_nonneg _ (two_pow_mul_sampleCap_mem_Ioc (by positivity) _ hy l)

/-- If `2^(r+k+1) ≤ R`, `16 C ≤ 2^r` with `C ≥ 0`, and `16 ≤ ξ 2^r`, then `1/R ≤ ξ` and
`(k + 2) C / R ≤ 1/16`. -/
theorem inv_le_and_mul_div_le_of_two_pow_le {R C ξ : ℝ} {r k : ℕ} (hR : 2 ^ (r + k + 1) ≤ R)
    (hC0 : 0 ≤ C) (hC : 16 * C ≤ 2 ^ r) (hξ : 16 ≤ ξ * 2 ^ r) :
    R⁻¹ ≤ ξ ∧ ((k : ℝ) + 2) * (C / R) ≤ 1 / 16 := by
  have h2 : (2 : ℝ) ^ (r + k + 1) = 2 ^ r * 2 ^ (k + 1) := by rw [add_assoc, pow_add]
  have hk : (k : ℝ) + 2 ≤ 2 ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self : k + 1 < 2 ^ (k + 1))
  have hr : (2 : ℝ) ^ r ≤ R := (pow_le_pow_right₀ (by norm_num) (by omega)).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le (by positivity) hr
  constructor
  · rw [inv_le_iff_one_le_mul₀ hRpos]
    nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hRpos]
    calc ((k : ℝ) + 2) * C ≤ 2 ^ (k + 1) * (2 ^ r / 16) := by gcongr; linarith
      _ = 2 ^ (r + k + 1) / 16 := by rw [h2]; ring
      _ ≤ 1 / 16 * R := by linarith

/-- When `Φ(i, n) = k` and `16 C ≤ 2^r`, `16 ≤ ξ 2^r`, the height `R` of the reading record of
`k` at `e = 2⟨i, n, r⟩` has `1/R ≤ ξ` and `(k + 2) C / R ≤ 1/16`. -/
theorem inv_readerHeight_le_and_mul_div_le (S : ℕ → Record → ℕ) {C ξ : ℝ} (hC0 : 0 ≤ C)
    {r : ℕ} (i n k : ℕ) (hC : 16 * C ≤ 2 ^ r) (hξ : 16 ≤ ξ * 2 ^ r) :
    ((readerHeight S (2 * readAddress r i n) (readRecord (2 * readAddress r i n) k) : ℕ) :
        ℝ)⁻¹ ≤ ξ ∧
      ((k : ℝ) + 2) * (C / readerHeight S (2 * readAddress r i n)
        (readRecord (2 * readAddress r i n) k)) ≤ 1 / 16 := by
  refine inv_le_and_mul_div_le_of_two_pow_le ?_ hC0 hC hξ
  have := le_readAddress r i n
  exact_mod_cast (Nat.pow_le_pow_right two_pos (by omega)).trans
    (two_pow_le_readerHeight S (2 * readAddress r i n) k)

/-- **Statement 3 at two caps** for an offset `r₀ ≥ 1` with `16 C ≤ 2^r₀` and `16 ≤ ξ 2^r₀`. -/
theorem ReaderData.twoCapReading (hR : ReaderData fixedTable d f c ξ C K S) {r₀ : ℕ}
    (hr : 1 ≤ r₀) (hC : 16 * C ≤ 2 ^ r₀) (hξ : 16 ≤ (ξ : ℝ) * 2 ^ r₀) :
    TwoCapReading (capExcess f) (2 ^ (-(d + 2 : ℤ))) r₀ := by
  intro i n
  refine ⟨fun h => ⟨?_, ?_⟩, fun k hk => ?_⟩
  · simpa using hR.capExcess_readCap_eq_zero (r := r₀) h 0
  · simpa using hR.capExcess_readCap_eq_zero (r := r₀) h 1
  have hC0 : (0 : ℝ) ≤ C := by linarith [hR.one_le_C]
  have hmem := readRecord_mem_fixedTable (r := r₀) hk
  have huniq := fun ρ' (h : (2 * readAddress r₀ i n, ρ') ∈ fixedTable) =>
    eq_readRecord_of_mem_fixedTable hk h
  obtain ⟨hξR, hu⟩ := inv_readerHeight_le_and_mul_div_le S hC0 i n k hC hξ
  have he : 1 ≤ 2 * readAddress r₀ i n := by have := le_readAddress r₀ i n; omega
  have hy : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hγ := readRecord_ramp_zero (2 * readAddress r₀ i n) k
  have h0 := hR.capExcess_mem_Icc hmem huniq hy hγ hξR 0
  have h1 := hR.capExcess_mem_Icc hmem huniq hy hγ hξR 1
  simp only [sampleCap_two_mul_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_mul] at h0 h1
  set e := 2 * readAddress r₀ i n
  rw [Record.label_zero, readRecord_b] at h0
  rw [Record.label_one, readRecord_p] at h1
  set R : ℝ := (readerHeight S e (readRecord e k) : ℝ) with hR_def
  have hRpos : 0 < R := by rw [hR_def]; exact_mod_cast readerHeight_pos S e _
  have hb : (0 : ℝ) < readScale e k := by
    have := eight_le_readScale e k
    exact_mod_cast (by omega : 0 < readScale e k)
  have hp : (0 : ℝ) < readNum e k := by
    have := eight_le_readScale e k
    have := readScale_le_readNum e k
    exact_mod_cast (by omega : 0 < readNum e k)
  have hN : (0 : ℝ) < addrScale e := by exact_mod_cast addrScale_pos e
  have hc : (0 : ℝ) < c := by exact_mod_cast hR.pos
  set A₀ := (c : ℝ) * ((addrScale e * readScale e k : ℕ) : ℝ) ^ 2 * (R⁻¹) ^ priceExp
    with hA₀_def
  have hA₀ : 0 < A₀ := by rw [hA₀_def]; push_cast; positivity
  set r := ((readNum e k : ℝ) / readScale e k) ^ 2 with hr_def
  have hA₁ : (c : ℝ) * ((addrScale e * readNum e k : ℕ) : ℝ) ^ 2 * (R⁻¹) ^ priceExp =
      r * A₀ := by
    rw [hr_def, hA₀_def]
    push_cast
    field_simp
  rw [hA₁] at h1
  have hu0 : 0 ≤ C / R := div_nonneg hC0 hRpos.le
  have hrk : |r - (1 + k)| ≤ 1 / 8 := by
    have h8 : (8 * ((k : ℝ) + 2)) ≤ readScale e k := by
      exact_mod_cast eight_mul_le_readScale he k
    calc |r - (1 + k)| = |r - ((k : ℝ) + 1)| := by rw [add_comm (1 : ℝ)]
      _ ≤ ((k : ℝ) + 2) / readScale e k := abs_sq_readNum_div_sub_le e k
      _ ≤ 1 / 8 := by rw [div_le_iff₀ hb]; linarith
  have hrpos : 0 < r := by rw [hr_def]; positivity
  refine ⟨hA₀.trans_le h0.1, (mul_pos hrpos hA₀).trans_le h1.1,
    abs_div_sub_lt_of_mem_Icc hA₀ hu0 hrpos.le h0 h1 hrk ?_⟩
  calc (1 + (k : ℝ) + 1) * (C / R) = ((k : ℝ) + 2) * (C / R) := by ring
    _ ≤ 1 / 16 := hu

/-- `I u < 1/4` at one cap: `2^((2M-1)(e+k+1)) (2S+1) C / R < 1/4` when `16 C ≤ 2^e`. -/
theorem oneCap_mul_lt {C : ℝ} (hC0 : 0 ≤ C) (S : ℕ → Record → ℕ) {e : ℕ} (k : ℕ)
    (hC : 16 * C ≤ 2 ^ e) :
    ((2 ^ ((2 * priceExp - 1) * (e + k + 1)) * (2 * S e (readRecord e k) + 1) : ℕ) : ℝ) *
      (C / readerHeight S e (readRecord e k)) < 1 / 4 := by
  have hIZ := two_pow_mul_le_addrScale_mul S e k
  have hEZ : 2 ^ e ≤ addrScale e * readScale e k * (2 * S e (readRecord e k) + 1) := by
    rw [addrScale_mul_readScale]
    have := four_le_priceExp
    exact (Nat.pow_le_pow_right two_pos (by nlinarith)).trans (Nat.le_mul_of_pos_right _ (by omega))
  rw [readerHeight, readRecord_b]
  generalize addrScale e * readScale e k * (2 * S e (readRecord e k) + 1) = Z at hIZ hEZ ⊢
  generalize 2 ^ ((2 * priceExp - 1) * (e + k + 1)) * (2 * S e (readRecord e k) + 1) = I at hIZ ⊢
  have hI : (I : ℝ) ≤ Z := by exact_mod_cast hIZ
  have hE : (2 : ℝ) ^ e ≤ Z := by exact_mod_cast hEZ
  have hZ : (1 : ℝ) ≤ Z := (one_le_pow₀ (by norm_num)).trans hE
  have hZ4 : (0 : ℝ) < (Z : ℝ) ^ 4 := by positivity
  push_cast
  rw [← mul_div_assoc, div_lt_iff₀ hZ4]
  calc (I : ℝ) * C ≤ Z * (Z / 16) := by gcongr; linarith
    _ = Z ^ 2 / 16 := by ring
    _ ≤ Z ^ 4 / 16 := by gcongr; norm_num
    _ < 1 / 4 * Z ^ 4 := by linarith

/-- At one cap: if `R^M = I^(4M) Λ²` and `c Λ² R^(-M) ≤ x ≤ (1 + u) c Λ² R^(-M)`, then `x > 0`
and `c/x ≤ I^(4M) ≤ (1 + u) (c/x)`. -/
theorem oneCap_bounds {M : ℕ} {c : ℚ} {x R Λ I u : ℝ} (hc : 0 < c) (hΛ : 0 < Λ) (hR : 0 < R)
    (hpow : R ^ M = I ^ (4 * M) * Λ ^ 2)
    (hx : x ∈ Icc ((c : ℝ) * Λ ^ 2 * (R⁻¹) ^ M) ((1 + u) * ((c : ℝ) * Λ ^ 2 * (R⁻¹) ^ M))) :
    0 < x ∧ (c : ℝ) / x ≤ I ^ (4 * M) ∧ I ^ (4 * M) ≤ (1 + u) * (c / x) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hA : 0 < (c : ℝ) * Λ ^ 2 * (R⁻¹) ^ M := by positivity
  have hxpos : 0 < x := hA.trans_le hx.1
  have hcA : (c : ℝ) / ((c : ℝ) * Λ ^ 2 * (R⁻¹) ^ M) = I ^ (4 * M) := by
    rw [inv_pow, hpow]
    field_simp
  refine ⟨hxpos, ?_, ?_⟩
  · rw [← hcA]
    exact div_le_div_of_nonneg_left hc'.le hA hx.1
  · rw [← hcA, mul_div_assoc', div_le_div_iff₀ hA hxpos]
    nlinarith [hx.2]

/-- **Statement 3 at one cap** for an offset `r₀` with `16 C ≤ 2^r₀` and `16 ≤ ξ 2^r₀`. -/
theorem ReaderData.oneCapReading (hR : ReaderData fixedTable d f c ξ C K S) {r₀ : ℕ}
    (hC : 16 * C ≤ 2 ^ r₀) (hξ : 16 ≤ (ξ : ℝ) * 2 ^ r₀) :
    OneCapReading (capExcess f) (2 ^ (-(d + 2 : ℤ))) priceExp c r₀ := by
  intro i n k hk
  have hC0 : (0 : ℝ) ≤ C := by linarith [hR.one_le_C]
  have huniq := fun ρ' (h : (2 * readAddress r₀ i n, ρ') ∈ fixedTable) =>
    eq_readRecord_of_mem_fixedTable hk h
  have hξR := (inv_readerHeight_le_and_mul_div_le S hC0 i n k hC hξ).1
  have hy : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hR.capExcess_mem_Icc (readRecord_mem_fixedTable hk) huniq hy
    (readRecord_ramp_zero _ k) hξR 0
  simp only [sampleCap_two_mul_zero, Fin.val_zero, pow_zero, one_mul] at h0
  have hpow := readerHeight_pow_priceExp S (2 * readAddress r₀ i n) k
  have hIu := oneCap_mul_lt hC0 S (e := 2 * readAddress r₀ i n) k
    (hC.trans (pow_le_pow_right₀ (by norm_num) (by have := le_readAddress r₀ i n; omega)))
  set j := readAddress r₀ i n with hj
  set e := 2 * j with he
  rw [Record.label_zero, readRecord_b] at h0
  set I : ℕ := 2 ^ ((2 * priceExp - 1) * (e + k + 1)) * (2 * S e (readRecord e k) + 1)
    with hI
  set x := capExcess f (readCap (2 ^ (-(d + 2 : ℤ))) j) with hx
  set R : ℝ := (readerHeight S e (readRecord e k) : ℝ) with hR_def
  set Λ : ℕ := addrScale e * readScale e k with hΛ
  have hRpos : 0 < R := by rw [hR_def]; exact_mod_cast readerHeight_pos S e _
  have hΛpos : (0 : ℝ) < Λ := by
    have := eight_le_readScale e k
    have := addrScale_pos e
    exact_mod_cast Nat.mul_pos this (by omega)
  have hpowR : R ^ priceExp = (I : ℝ) ^ (4 * priceExp) * (Λ : ℝ) ^ 2 := by
    rw [hR_def]
    exact_mod_cast hpow
  have hu0 : 0 ≤ C / R := div_nonneg hC0 hRpos.le
  obtain ⟨hxpos, hhi, hlo⟩ := oneCap_bounds hR.pos hΛpos hRpos hpowR h0
  have hM : 1 ≤ priceExp := by have := four_le_priceExp; omega
  have hθ := abs_oneCapTheta_sub_lt hM hR.pos hxpos hu0 hIu hhi hlo
  have hround : round (oneCapTheta priceExp c x) = (I : ℤ) :=
    round_eq_of_abs_sub_lt_half (by push_cast; linarith)
  refine ⟨by rw [hround]; exact_mod_cast hθ, ?_⟩
  unfold oneCapValue
  rw [hround, hI, padicValInt_two_pow_mul_odd]
  have hM' : (2 * (priceExp : ℚ) - 1) ≠ 0 := by
    have : (4 : ℚ) ≤ priceExp := by exact_mod_cast four_le_priceExp
    linarith
  rw [he]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * priceExp)]
  field_simp
  ring

/-- An offset `r₀ ≥ 1` with `16 C ≤ 2^r₀` and `16 ≤ ξ 2^r₀` exists. -/
theorem exists_readOffset (C : ℝ) {ξ : ℚ} (hξ : 0 < ξ) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ 16 * C ≤ 2 ^ r₀ ∧ 16 ≤ (ξ : ℝ) * 2 ^ r₀ := by
  have hξR : (0 : ℝ) < (ξ : ℝ) := by exact_mod_cast hξ
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (16 * C) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (16 / (ξ : ℝ)) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨n₁ + n₂ + 1, by omega, ?_, ?_⟩
  · have h1 : (2 : ℝ) ^ n₁ ≤ 2 ^ (n₁ + n₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · have h2 : (2 : ℝ) ^ n₂ ≤ 2 ^ (n₁ + n₂ + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 16 / (ξ : ℝ) < 2 ^ (n₁ + n₂ + 1) := lt_of_lt_of_le hn₂ h2
    rw [div_lt_iff₀ hξR] at h3
    linarith

/-- **Statement 3**: one offset `r₀` serves the reading at two caps and at one cap. -/
theorem ReaderData.exists_reading (hR : ReaderData fixedTable d f c ξ C K S) :
    ∃ r₀ : ℕ, TwoCapReading (capExcess f) (2 ^ (-(d + 2 : ℤ))) r₀ ∧
      OneCapReading (capExcess f) (2 ^ (-(d + 2 : ℤ))) priceExp c r₀ := by
  obtain ⟨r₀, hr, hC, hξ⟩ := exists_readOffset C hR.xi_pos
  exact ⟨r₀, hR.twoCapReading hr hC hξ, hR.oneCapReading hC hξ⟩

end PosetLaws.Undecidability.Wildness
