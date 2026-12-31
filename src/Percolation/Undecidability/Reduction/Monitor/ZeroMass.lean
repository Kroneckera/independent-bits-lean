/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.JoinTrace
public import Percolation.Undecidability.Reduction.Monitor.Polynomial
public import Percolation.Undecidability.Compactness.Face.Rate

/-!
# Recovering exact zeros from a small defect

A power approximation rate and two exponential bounds suffice to recover a strict
witness without a penalty.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

/-- `exp (-1 / (4 r)) ≤ r ^ k` once `64 k² r ≤ 1` (with `u = √r`: `log u ≥ -1/u`, `8 k u ≤ 1`). -/
private theorem exp_neg_inv_le_pow {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hk : 64 * (k : ℝ) ^ 2 * r ≤ 1) :
    Real.exp (-(1 / (4 * r))) ≤ r ^ k := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ u ^ 2 = r :=
    ⟨Real.sqrt r, Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le⟩
  have hlog : -(1 / u) ≤ Real.log u := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hu)
    rw [Real.log_inv, ← one_div] at h1
    linarith
  have hku : 8 * (k : ℝ) * u ≤ 1 := by
    have hsq : (8 * (k : ℝ) * u) ^ 2 ≤ 1 := by
      have e : (8 * (k : ℝ) * u) ^ 2 = 64 * (k : ℝ) ^ 2 * u ^ 2 := by ring
      rw [e]
      exact hk
    have hnn : 0 ≤ 8 * (k : ℝ) * u := by positivity
    nlinarith
  have h2k : 2 * (k : ℝ) / u ≤ 1 / (4 * u ^ 2) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hku hu.le]
  have key : -(1 / (4 * u ^ 2)) ≤ (k : ℝ) * Real.log (u ^ 2) := by
    rw [Real.log_pow]
    have h3 : 2 * (k : ℝ) * (-(1 / u)) ≤ 2 * (k : ℝ) * Real.log u :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h5 : -(2 * (k : ℝ) / u) = 2 * (k : ℝ) * (-(1 / u)) := by ring
    push_cast
    linarith
  calc Real.exp (-(1 / (4 * u ^ 2))) ≤ Real.exp ((k : ℝ) * Real.log (u ^ 2)) :=
        Real.exp_le_exp.2 key
    _ = (u ^ 2) ^ k := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity), Real.rpow_natCast]

/-- The monitor reduction: `exp (-1 / (4 exp(-1/(4r)))) ≤ exp (-1 / (4 r ^ k))`
for `64 k² r ≤ 1`. -/
private theorem exp_two_monitor_le {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hk : 64 * (k : ℝ) ^ 2 * r ≤ 1) :
    Real.exp (-(1 / (4 * Real.exp (-(1 / (4 * r)))))) ≤ Real.exp (-(1 / (4 * r ^ k))) := by
  have hpow := exp_neg_inv_le_pow hr hk
  have hpos : 0 < 4 * Real.exp (-(1 / (4 * r))) := by positivity
  exact Real.exp_le_exp.2 (neg_le_neg (one_div_le_one_div_of_le hpos (by linarith)))

/-- The exponent identity `1 / (4 r ^ (2A+1)) = t² / (4 r)` for `t r^A = 1`. -/
private theorem one_div_four_mul_pow_eq {A : ℕ} {r t : ℝ} (hr : 0 < r) (ht : t * r ^ A = 1) :
    1 / (4 * r ^ (2 * A + 1)) = t ^ 2 / (4 * r) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have e : r ^ (2 * A + 1) = r * (r ^ A) ^ 2 := by ring
  rw [e]
  linear_combination (-4 * r * (t * r ^ A + 1)) * ht

/-- `((r⁻¹) ^ A) ^ (-1/A) = r` for `A ≥ 1` and `r > 0`. -/
private theorem rpow_inv_pow_neg_inv {A : ℕ} (hA1 : 1 ≤ A) {r : ℝ} (hr : 0 < r) :
    ((r⁻¹) ^ A) ^ (-(1 / (A : ℝ))) = r := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← Real.rpow_natCast (r⁻¹) A, ← Real.rpow_mul (inv_nonneg.2 hr.le)]
  have e : (A : ℝ) * -(1 / (A : ℝ)) = -1 := by field_simp
  rw [e, Real.rpow_neg_one, inv_inv]

/-- The face rate constant is at most the square of `C₂ · r` once `N ^ (-1/A) ≤ r`. -/
private theorem faceRateSq_le_of_rpow (n : ℕ) {A : ℕ} (hA : (A : ℝ) = 10 ^ 30) {N : ℕ}
    {r : ℝ} (hN : (N : ℝ) ^ (-(1 / (A : ℝ))) ≤ r) :
    faceRateSq (Fin n) N ≤ (3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r) ^ 2 := by
  unfold faceRateSq
  rw [Fintype.card_fin, ← hA]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left hN (by positivity)

/-- The first rate term: `√(2 F) ≤ (H/4) r` when `4 (3·10¹⁵ C₂ + 1) ≤ H` and `F ≤ (c C₂ r)²`. -/
private theorem sqrt_two_mul_le_of_faceRateSq {C₂ r Hr F : ℝ} (hC₂ : 0 ≤ C₂) (hr : 0 ≤ r)
    (hHC : 4 * (3 * 10 ^ 15 * C₂ + 1) ≤ Hr) (hF : F ≤ (3 * 10 ^ 15 / 4 * C₂ * r) ^ 2) :
    Real.sqrt (2 * F) ≤ Hr / 4 * r := by
  have hH0 : 0 ≤ Hr := by nlinarith
  rw [Real.sqrt_le_left (by positivity)]
  have hc : 2 * (3 * 10 ^ 15 / 4 * C₂) ≤ Hr / 4 := by linarith
  have hc0 : 0 ≤ 2 * (3 * 10 ^ 15 / 4 * C₂) := by positivity
  have hsq : (2 * (3 * 10 ^ 15 / 4 * C₂)) ^ 2 ≤ (Hr / 4) ^ 2 := pow_le_pow_left₀ hc0 hc 2
  have hr2 : 0 ≤ (Hr / 4) ^ 2 * r ^ 2 := by positivity
  calc 2 * F ≤ 2 * (3 * 10 ^ 15 / 4 * C₂ * r) ^ 2 := by linarith
    _ = (2 * (3 * 10 ^ 15 / 4 * C₂)) ^ 2 * r ^ 2 / 2 := by ring
    _ ≤ (Hr / 4) ^ 2 * r ^ 2 / 2 * 2 := by
        have := mul_le_mul_of_nonneg_right hsq (sq_nonneg r)
        linarith
    _ ≤ (Hr / 4 * r) ^ 2 := by
        rw [mul_pow]
        nlinarith [hr2]

/-- The second rate term: `√2 · N · (2 δ)^(1/N) ≤ 1024 √2 r³` for `δ = exp (-t²/(4r))`,
`N ≤ 2t` and `t r ≥ 1`, `t ≥ 2`. -/
private theorem sqrt_two_mul_second_le {N : ℕ} {t r : ℝ} (hN : 0 < N) (hr0 : 0 < r)
    (ht2 : 2 ≤ t) (hrt : 1 ≤ t * r) (hNt : (N : ℝ) ≤ 2 * t) :
    Real.sqrt 2 * (N : ℝ) * (2 * Real.exp (-(t ^ 2 / (4 * r)))) ^ ((N : ℝ)⁻¹)
      ≤ 1024 * Real.sqrt 2 * r ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hexp_nonneg : 0 ≤ Real.exp (-(t ^ 2 / (4 * r))) := (Real.exp_pos _).le
  have hX : (2 * Real.exp (-(t ^ 2 / (4 * r)))) ^ ((N : ℝ)⁻¹)
      ≤ 2 * Real.exp (-(t / (8 * r))) := by
    rw [Real.mul_rpow (by norm_num) hexp_nonneg, ← Real.exp_mul]
    have h2 : (2 : ℝ) ^ ((N : ℝ)⁻¹) ≤ 2 := by
      calc (2 : ℝ) ^ ((N : ℝ)⁻¹) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (inv_le_one_of_one_le₀ hN1)
        _ = 2 := Real.rpow_one 2
    have h3 : Real.exp (-(t ^ 2 / (4 * r)) * (N : ℝ)⁻¹) ≤ Real.exp (-(t / (8 * r))) := by
      apply Real.exp_le_exp.2
      have h4 : t / (8 * r) ≤ t ^ 2 / (4 * r * N) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hNt (by positivity : (0 : ℝ) ≤ 4 * r * t)]
      have h5 : -(t ^ 2 / (4 * r)) * (N : ℝ)⁻¹ = -(t ^ 2 / (4 * r * N)) := by
        rw [neg_mul, ← div_eq_mul_inv, div_div]
      rw [h5]
      linarith
    exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
  have hE : Real.exp (-(t / (8 * r))) * t ^ 2 ≤ 256 * r ^ 2 := by
    have hx : 0 ≤ t / (16 * r) := by positivity
    have hxe : t / (16 * r) ≤ Real.exp (t / (16 * r)) := by
      linarith [Real.add_one_le_exp (t / (16 * r))]
    have hsq : (t / (16 * r)) ^ 2 ≤ Real.exp (t / (8 * r)) := by
      have e2 : Real.exp (t / (8 * r)) = Real.exp (t / (16 * r)) * Real.exp (t / (16 * r)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e2, sq]
      exact mul_le_mul hxe hxe hx (Real.exp_pos _).le
    have hmul : Real.exp (-(t / (8 * r))) * Real.exp (t / (8 * r)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE1 : Real.exp (-(t / (8 * r))) * (t / (16 * r)) ^ 2 ≤ 1 :=
      calc Real.exp (-(t / (8 * r))) * (t / (16 * r)) ^ 2
          ≤ Real.exp (-(t / (8 * r))) * Real.exp (t / (8 * r)) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = 1 := hmul
    have e3 : (t / (16 * r)) ^ 2 = t ^ 2 / (256 * r ^ 2) := by ring
    rw [e3, ← mul_div_assoc, div_le_one (by positivity)] at hE1
    exact hE1
  have hE2 : t * Real.exp (-(t / (8 * r))) ≤ 256 * r ^ 3 := by
    have h0 : 0 ≤ t * Real.exp (-(t / (8 * r))) := by positivity
    have h1 : t * Real.exp (-(t / (8 * r))) ≤ t * Real.exp (-(t / (8 * r))) * (t * r) :=
      le_mul_of_one_le_right h0 hrt
    have h2 : t * Real.exp (-(t / (8 * r))) * (t * r) =
        r * (Real.exp (-(t / (8 * r))) * t ^ 2) := by
      ring
    have h3 : r * (Real.exp (-(t / (8 * r))) * t ^ 2) ≤ r * (256 * r ^ 2) :=
      mul_le_mul_of_nonneg_left hE hr0.le
    nlinarith
  calc Real.sqrt 2 * (N : ℝ) * (2 * Real.exp (-(t ^ 2 / (4 * r))) ) ^ ((N : ℝ)⁻¹)
      ≤ Real.sqrt 2 * (2 * t) * (2 * Real.exp (-(t / (8 * r)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNt (Real.sqrt_nonneg 2)) hX (by positivity)
          (by positivity)
    _ = 4 * Real.sqrt 2 * (t * Real.exp (-(t / (8 * r)))) := by ring
    _ ≤ 4 * Real.sqrt 2 * (256 * r ^ 3) := mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = 1024 * Real.sqrt 2 * r ^ 3 := by ring

/-- Core rate step with the explicit constants: a closed bond law `z` whose zero-face
mass is below `exp (-1 / (4 r^(2A+1)))` is moved by at most `H r / 2` in each coordinate to a bond
law vanishing on `E`. -/
private theorem exists_bondLaw_zeroFace_near_of_rate (n : ℕ) (hn : 2 ≤ n) (A : ℕ)
    (hA : (A : ℝ) = 10 ^ 30) (hA1 : 1 ≤ A) {Hr : ℝ} (hH : 100 ≤ Hr)
    (hHC : 4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1) ≤ Hr)
    {r : ℝ} (hr0 : 0 < r) (hrH : r * Hr ≤ 1)
    {E : Set (Setoid (Fin n))} {z : Setoid (Fin n) → ℝ} (hz : z ∈ bondClosure (Fin n))
    (hzE : lawProb z E < Real.exp (-(1 / (4 * r ^ (2 * A + 1))))) :
    ∃ y ∈ bondLaws (Fin n), y ∈ zeroFace E ∧ ∀ π, |y π - z π| ≤ Hr / 2 * r := by
  have hr100 : r ≤ 1 / 100 := by linarith [mul_le_mul_of_nonneg_left hH hr0.le]
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (r⁻¹) ^ A := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht_def]; exact pow_pos (inv_pos.2 hr0) A
  have htr : t * r ^ A = 1 := by
    rw [ht_def, ← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow]
  have hrA : r ^ A ≤ r := by
    calc r ^ A ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le (by linarith) hA1
      _ = r := pow_one r
  have hHpos : 0 ≤ Hr := by linarith
  have htr1 : 1 ≤ t * r := by linarith [mul_le_mul_of_nonneg_left hrA htpos.le]
  have ht100 : 100 ≤ t := by
    linarith [mul_le_mul_of_nonneg_left hrH htpos.le, mul_le_mul_of_nonneg_right htr1 hHpos]
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = ⌈t⌉₊ + 1 := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN_def]; exact Nat.succ_pos _
  have hN1 : t ≤ (N : ℝ) := by
    have := Nat.le_ceil t
    rw [hN_def]
    push_cast
    linarith
  have hN2 : (N : ℝ) ≤ 2 * t := by
    have := Nat.ceil_lt_add_one htpos.le
    rw [hN_def]
    push_cast
    linarith
  have hN3 : (N : ℝ) < t + 2 := by
    have := Nat.ceil_lt_add_one htpos.le
    rw [hN_def]
    push_cast
    linarith
  have hδ_eq : 1 / (4 * r ^ (2 * A + 1)) = t ^ 2 / (4 * r) := one_div_four_mul_pow_eq hr0 htr
  rw [hδ_eq] at hzE
  -- the rate `N ^ (-1/A) ≤ r`
  have hNr : (N : ℝ) ^ (-(1 / (A : ℝ))) ≤ r := by
    have hmono : (N : ℝ) ^ (-(1 / (A : ℝ))) ≤ t ^ (-(1 / (A : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos htpos hN1 (neg_nonpos.2 (by positivity))
    have htp : t ^ (-(1 / (A : ℝ))) = r := by
      rw [ht_def]
      exact rpow_inv_pow_neg_inv hA1 hr0
    exact hmono.trans htp.le
  have hC2pos : (0 : ℝ) < ((n.choose 2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hn)
  have ht0 : 0 < (3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r) ^ 2 := by
    have : 0 < 3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r := by positivity
    exact pow_pos this 2
  have hF : faceRateSq (Fin n) N ≤ (3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r) ^ 2 :=
    faceRateSq_le_of_rpow n hA hNr
  have hδpos : 0 < Real.exp (-(t ^ 2 / (4 * r))) := Real.exp_pos _
  -- the zero-face mass is smaller than `2⁻¹ ^ (N+1)`
  have hδlt : Real.exp (-(t ^ 2 / (4 * r))) < (2 : ℝ)⁻¹ ^ (N + 1) := by
    have h16 : 16 * r ≤ t := by linarith
    have h4t : 4 * t ≤ t ^ 2 / (4 * r) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h16 htpos.le]
    have hNt4 : (N : ℝ) + 1 ≤ t ^ 2 / (4 * r) := by linarith
    have h1 : Real.exp (-(t ^ 2 / (4 * r))) ≤ Real.exp (-((N : ℝ) + 1)) :=
      Real.exp_le_exp.2 (neg_le_neg hNt4)
    have hexp_pow : Real.exp (-((N : ℝ) + 1)) = Real.exp (-1) ^ (N + 1) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (-1) < (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    have h4 : Real.exp (-1) ^ (N + 1) < (2 : ℝ)⁻¹ ^ (N + 1) :=
      pow_lt_pow_left₀ h3 (Real.exp_pos _).le (Nat.succ_ne_zero N)
    linarith
  -- the rate bound for the zero-face witness
  obtain ⟨y, hy, hyE, hdist⟩ := exists_mem_bondLaws_zeroFace_near (T := Fin n) hNpos E hz
    (t := (3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r) ^ 2) ht0 hF hδpos hδlt hzE.le
  have hA1' : Real.sqrt (2 * (3 * 10 ^ 15 / 4 * ((n.choose 2 : ℕ) : ℝ) * r) ^ 2)
      ≤ Hr / 4 * r :=
    sqrt_two_mul_le_of_faceRateSq hC2pos.le hr0.le hHC le_rfl
  have hsecond := sqrt_two_mul_second_le hNpos hr0 (by linarith) htr1 hN2
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hr2 : r ^ 2 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ hr0.le hr100 2
    norm_num at this
    linarith
  have hfin : 1024 * Real.sqrt 2 * r ^ 3 ≤ Hr / 4 * r := by
    have h3 : 2048 * r ^ 2 ≤ Hr / 4 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hr0.le
    have h5 := mul_le_mul_of_nonneg_right hs2 (pow_nonneg hr0.le 3)
    linarith
  have hsum : Real.sqrt (∑ π, (y π - z π) ^ 2) ≤ Hr / 2 * r := by
    linarith [hdist, hA1', hsecond, hfin]
  refine ⟨y, hy, hyE, fun π => ?_⟩
  have hsq : (y π - z π) ^ 2 ≤ ∑ σ, (y σ - z σ) ^ 2 :=
    Finset.single_le_sum (f := fun σ => (y σ - z σ) ^ 2) (fun σ _ => sq_nonneg _)
      (Finset.mem_univ π)
  exact (Real.abs_le_sqrt hsq).trans hsum

/-- The rate of a monitor is at most `1 / H`: `P(μ) / (H L) · H ≤ 1` (since `P(μ) ≤ L`). -/
theorem rate_mul_le_one {n H : ℕ} (hH : 0 < H) (P : PolyList (Setoid (Fin n)))
    {μ : Setoid (Fin n) → ℝ} (hμ : μ ∈ bondClosure (Fin n)) :
    P.eval μ / ((H * penaltyScale P : ℕ) : ℝ) * H ≤ 1 := by
  have hL : (0 : ℝ) < penaltyScale P := Nat.cast_pos.2 (penaltyScale_pos P)
  have hHr : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hμ1 : ∀ π, |μ π| ≤ 1 := abs_le_one_of_mem_bondClosure hμ
  have hPle : P.eval μ ≤ penaltyScale P :=
    (le_abs_self _).trans (abs_eval_le_penaltyScale P hμ1)
  rw [Nat.cast_mul, div_mul_eq_mul_div, div_le_one (by positivity)]
  rw [mul_comm (H : ℝ)]
  exact mul_le_mul_of_nonneg_right hPle hHr.le

/-- From `lawProb μ E < exp (-1 / (4 r^(2A+1)))` with `r = P(μ) / (H L) > 0`,
a bond law `ν` vanishing on `E` has `P(ν) > 0`. -/
private theorem exists_bondLaw_zeroFace_pos (n : ℕ) (hn : 2 ≤ n) (A H : ℕ)
    (hA : (A : ℝ) = 10 ^ 30) (hA1 : 1 ≤ A) (hH : 100 ≤ (H : ℝ))
    (hHC : 4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1) ≤ (H : ℝ))
    (E : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n))) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ bondClosure (Fin n))
    (hr0 : 0 < P.eval μ / ((H * penaltyScale P : ℕ) : ℝ))
    (hlaw : lawProb μ E <
      Real.exp (-(1 / (4 * (P.eval μ / ((H * penaltyScale P : ℕ) : ℝ)) ^ (2 * A + 1))))) :
    ∃ ν ∈ bondLaws (Fin n), ν ∈ zeroFace E ∧ 0 < P.eval ν := by
  have hHpos : (0 : ℝ) < H := by linarith
  have hL : (0 : ℝ) < penaltyScale P := Nat.cast_pos.2 (penaltyScale_pos P)
  have hμ1 : ∀ π, |μ π| ≤ 1 := abs_le_one_of_mem_bondClosure hμ
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = P.eval μ / ((H * penaltyScale P : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hr_def] at hr0 hlaw
  have hPμ : P.eval μ = r * (H * penaltyScale P) := by
    rw [hr_def, Nat.cast_mul, div_mul_cancel₀ _ (by positivity)]
  have hrH : r * H ≤ 1 := by
    rw [hr_def]
    exact rate_mul_le_one (Nat.cast_pos.mp hHpos) P hμ
  obtain ⟨ν, hν, hνE, hdist⟩ :=
    exists_bondLaw_zeroFace_near_of_rate n hn A hA hA1 hH hHC hr0 hrH hμ hlaw
  have hνabs : ∀ π, |ν π| ≤ 1 := abs_le_one_of_mem_bondClosure (subset_closure hν)
  have hμν : ∀ π, |μ π - ν π| ≤ H / 2 * r := fun π => by
    rw [abs_sub_comm]
    exact hdist π
  have hδ : (0 : ℝ) ≤ H / 2 * r := by positivity
  have hcl := abs_eval_sub_le_penaltyScale P hμ1 hνabs hδ hμν
  have hpos : 0 < r * H * penaltyScale P := by positivity
  have hlow := (abs_le.1 hcl).2
  refine ⟨ν, hν, hνE, ?_⟩
  linarith only [hPμ, hlow, hpos]

/-- The uniform threshold for recovery of a positive witness on a prescribed face. -/
def IsFaceThreshold (n H : ℕ) : Prop :=
  ∀ (E : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n))) {μ : Setoid (Fin n) → ℝ},
    μ ∈ bondClosure (Fin n) →
    let r := P.eval μ / ((H * penaltyScale P : ℕ) : ℝ)
    0 < r → lawProb μ E < Real.exp (-(1 / (4 * Real.exp (-(1 / (4 * r)))))) →
    ∃ ν ∈ bondLaws (Fin n), ν ∈ zeroFace E ∧ 0 < P.eval ν

/-- A single integer threshold works for all events and all input polynomials. -/
theorem exists_face_witness_of_tiny_zeroFace (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : ℕ, 8 ≤ H ∧ IsFaceThreshold n H := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℝ) = 10 ^ 30 :=
    ⟨10 ^ 30, by rw [Nat.cast_pow, Nat.cast_ofNat]⟩
  have hA1 : 1 ≤ A := by
    have h0 : (0 : ℝ) < A := by
      rw [hA]
      positivity
    exact_mod_cast h0
  obtain ⟨H, hH_def⟩ : ∃ H : ℕ, H = max (64 * (2 * A + 1) ^ 2)
      (max 100 (⌈4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1)⌉₊ + 100)) := ⟨_, rfl⟩
  have h64 : 64 * (2 * A + 1) ^ 2 ≤ H := by
    rw [hH_def]
    exact le_max_left _ _
  have h100 : 100 ≤ H := by
    rw [hH_def]
    exact (le_max_left 100 _).trans (le_max_right _ _)
  have hHC : 4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1) ≤ (H : ℝ) := by
    have h1 : ⌈4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1)⌉₊ + 100 ≤ H := by
      rw [hH_def]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have h2 := Nat.le_ceil (4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1))
    have h3 : (⌈4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1)⌉₊ : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (show ⌈4 * (3 * 10 ^ 15 * ((n.choose 2 : ℕ) : ℝ) + 1)⌉₊ ≤ H by omega)
    linarith
  have hH100 : (100 : ℝ) ≤ H := by exact_mod_cast h100
  have hH64 : (64 : ℝ) * ((2 * A + 1 : ℕ) : ℝ) ^ 2 ≤ H := by
    exact_mod_cast h64
  refine ⟨H, by omega, ?_⟩
  · intro E P μ hμ r hr0 hlaw2
    have hrH : r * H ≤ 1 := rate_mul_le_one (by omega) P hμ
    have hk : 64 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * r ≤ 1 := by
      calc 64 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * r ≤ (H : ℝ) * r :=
            mul_le_mul_of_nonneg_right hH64 hr0.le
        _ = r * H := mul_comm _ _
        _ ≤ 1 := hrH
    have hlaw : lawProb μ E < Real.exp (-(1 / (4 * r ^ (2 * A + 1)))) :=
      lt_of_lt_of_le hlaw2 (exp_two_monitor_le hr0 hk)
    exact exists_bondLaw_zeroFace_pos n hn A H hA hA1 hH100 hHC E P hμ hr0 hlaw

end Percolation
