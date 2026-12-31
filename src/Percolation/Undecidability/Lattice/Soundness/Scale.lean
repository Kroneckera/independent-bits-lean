/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Soundness.ClockTime
public import Percolation.Undecidability.Lattice.Soundness.Defs

/-!
# The scales of an accepted reader

Outline: `GUIDE.md` §10.13.

Let `S` be the time of an accepted reader, `B = subcriticalScale d p`, `C₁ = timeConst d`, and let
`H` be the height in its tests. The tests of the two clocks compare three scales.

* The quantity `Z = 2 H B (1 + S)` is larger than all quantities of polynomial size in the
  soundness proof, and a fixed power of it, with the exponent `Reader.totalExp d L r`, is at most
  `exp (S / (4 C₁ d))`. This is the choice of the factor `Reader.margin d L r`.
* The distance `n` from the origin to each probe is at least `exp (S / (2 C₁))`, and at least
  `exp (B ^ A)` for the exponent `A = smoothExponent d (order d)` that the bound for the differences
  of the two-point function requires.

The bounds are collected in the structure `Reader.ScaleBounds`, and
`Reader.Accepts.exists_scaleBounds` derives them from the tests.
-/

@[expose] public section

namespace Percolation.Lattice.Reader

/-! ### Absorption of polynomial factors -/

/-- A natural number is absorbed by a power of a number `Z ≥ 2`, with the number as exponent. -/
theorem natCast_add_one_le_pow {Z : ℝ} (hZ : 2 ≤ Z) (n : ℕ) : (n : ℝ) + 1 ≤ Z ^ n :=
  calc (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    _ ≤ Z ^ n := pow_le_pow_left₀ zero_le_two hZ n

/-- The sum of two powers of a number `Z ≥ 2` is at most a power. -/
theorem pow_add_pow_le_pow {Z : ℝ} (hZ : 2 ≤ Z) (m n : ℕ) : Z ^ m + Z ^ n ≤ Z ^ (m + n + 1) := by
  have hZ1 : 1 ≤ Z := one_le_two.trans hZ
  calc Z ^ m + Z ^ n ≤ Z ^ (m + n) + Z ^ (m + n) :=
        add_le_add (pow_le_pow_right₀ hZ1 (Nat.le_add_right m n))
          (pow_le_pow_right₀ hZ1 (Nat.le_add_left n m))
    _ = Z ^ (m + n) * 2 := by ring
    _ ≤ Z ^ (m + n + 1) := by
        rw [pow_succ]
        gcongr

/-- **Absorption.** If `S > M ln (2 H B)` with `M ≥ N²`, then the `e`-th power of `2 H B (1 + S)` is
at most `exp (3 e S / N)`. -/
theorem pow_le_exp_of_mul_log_lt {B H S : ℝ} {M N : ℕ} (hN : 1 ≤ N) (hM : N ^ 2 ≤ M) (hB : 2 ≤ B)
    (hH : 1 ≤ H) (hS : M * Real.log (2 * H * B) < S) (e : ℕ) :
    (2 * H * B * (1 + S)) ^ e ≤ Real.exp (3 * e * S / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hlog : 1 ≤ Real.log (2 * H * B) := by
    have h4 : 2 ^ 2 ≤ 2 * H * B :=
      calc (2 : ℝ) ^ 2 = 2 * 1 * 2 := by norm_num
        _ ≤ 2 * H * B := by gcongr
    have h := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith [Real.one_sub_inv_le_log_of_pos two_pos]
  have hSN : (N : ℝ) ^ 2 ≤ S :=
    calc (N : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
      _ ≤ M * Real.log (2 * H * B) := le_mul_of_one_le_right (Nat.cast_nonneg M) hlog
      _ ≤ S := hS.le
  have hS0 : 0 ≤ S := (sq_nonneg _).trans hSN
  have h1 : 2 * H * B ≤ Real.exp (S / N) := by
    rw [← Real.log_le_iff_le_exp (by positivity), le_div_iff₀' hN0]
    refine le_trans ?_ hS.le
    gcongr
    exact (Nat.le_self_pow two_ne_zero N).trans hM
  have h2 : 1 + S ≤ Real.exp (S / N) * Real.exp (S / N) := by
    have h3 : (N : ℝ) ≤ S / N := by rwa [le_div_iff₀ hN0, ← sq]
    calc 1 + S ≤ N * (S / N + 1) := by
          rw [mul_add, mul_div_cancel₀ _ hN0.ne']
          linarith
      _ ≤ Real.exp (S / N) * Real.exp (S / N) := by
          gcongr
          · linarith [Real.add_one_le_exp (S / N)]
          · exact Real.add_one_le_exp _
  calc (2 * H * B * (1 + S)) ^ e
      ≤ (Real.exp (S / N) * (Real.exp (S / N) * Real.exp (S / N))) ^ e := by gcongr
    _ = Real.exp (3 * e * S / N) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
        congr 1
        ring

/-! ### The scales -/

variable {d : ℕ} {σ : Type*} [NeZero d] {p : unitInterval} {a : Reader d σ} {w : ℝ} {L r H : ℕ}

/-- The comparison of the scales of an accepted reader with the time `S`. The number `Z` is larger
than all quantities of polynomial size in the soundness proof. -/
structure ScaleBounds (p : unitInterval) (a : Reader d σ) (L r H : ℕ) (Z : ℝ) : Prop where
  /-- The time is positive. -/
  time_pos : 0 < a.time p
  /-- The base of the powers is at least `4`. -/
  four_le : 4 ≤ Z
  /-- The parameter `B` is at most `Z`. -/
  scale_le : subcriticalScale d p ≤ Z
  /-- The height is at most `Z`. -/
  height_le : (H : ℝ) ≤ Z
  /-- The distances to the labels of the unknowns are at most `Z`. -/
  range_le : 1 + subcriticalScale d p * a.time p ≤ Z
  /-- A fixed power of `Z` is at most a small exponential of the time. -/
  pow_le : Z ^ totalExp d L r ≤ Real.exp (a.time p / (4 * timeConst d * d))
  /-- The probes are exponentially far in the time. -/
  exp_time_le : ∀ i, Real.exp (a.time p / (2 * timeConst d)) ≤ supNorm (a.probe i - a.origin)
  /-- The probes are far enough for the bound of the differences of the two-point function. -/
  exp_scale_le : ∀ i, Real.exp (subcriticalScale d p ^ smoothExponent d (order d)) ≤
    supNorm (a.probe i - a.origin)

/-- The constant of the clocks is positive. -/
theorem one_le_timeConst (d : ℕ) : 1 ≤ timeConst d := by
  rw [timeConst]
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The exponent `2 d + 2` is absorbed by the total exponent. -/
theorem two_mul_add_two_le_totalExp (d L r : ℕ) : 2 * d + 2 ≤ totalExp d L r := by
  rw [totalExp, fitExp]
  lia

/-- The time exceeds the logarithmic term in the comparison of the scales. -/
private theorem Accepts.mul_log_lt_time (hB : subcriticalScale d p ≤ 1 / w) (hH : 1 ≤ H)
    {m l M : ℕ} (h : a.Accepts p w m l M H) :
    M * Real.log (2 * H * subcriticalScale d p) < a.time p := by
  have hB0 := subcriticalScale_pos d p
  have h1 : 2 * H * subcriticalScale d p ≤ 2 * H / w :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (mul_one_div _ w)
  calc M * Real.log (2 * H * subcriticalScale d p) ≤ M * Real.log (2 * H / w) := by gcongr
    _ ≤ logDist p (a.clock₁.sensor 0 1) (a.clock₁.grid 0) + M * Real.log (2 * H / w) :=
        le_add_of_nonneg_left (logDist_nonneg p _ _)
    _ < a.time p := h.logDist_add_log_lt_time 0 1 0 fun _ => Nat.zero_le _

/-- If `B (1 + S)` is larger than a high power of `2 B`, then `S` is larger than a prescribed power
of `B`. -/
private theorem mul_pow_le_of_pow_lt {B S : ℝ} (hB : 1 ≤ B) {A C : ℕ}
    (h : (2 * B) ^ (A + 2 * C + 1) < B * (1 + S)) : 2 * C * B ^ A ≤ S := by
  have h1 : B * ((2 * C + 1 + 1) * B ^ A) < B * (1 + S) := by
    calc B * ((2 * C + 1 + 1) * B ^ A) ≤ B * (2 ^ (2 * C + 1) * B ^ A) := by
          gcongr
          exact_mod_cast Nat.lt_two_pow_self (n := 2 * C + 1)
      _ = 2 ^ (2 * C + 1) * B ^ (A + 1) := by ring
      _ ≤ 2 ^ (A + 2 * C + 1) * B ^ (A + 2 * C + 1) :=
          mul_le_mul (pow_le_pow_right₀ one_le_two (by lia)) (pow_le_pow_right₀ hB (by lia))
            (by positivity) (by positivity)
      _ = (2 * B) ^ (A + 2 * C + 1) := (mul_pow _ _ _).symm
      _ < _ := h
  linarith [lt_of_mul_lt_mul_left h1 (by linarith), one_le_pow₀ hB (n := A)]

/-- The time of an accepted reader is larger than a prescribed power of `B`. -/
private theorem Accepts.mul_pow_le_time (hl : 0 < invCorrLength d p)
    (hB : subcriticalScale d p ≤ 1 / w) (hH : 1 ≤ H)
    (h : a.Accepts p w (clockSide d) (gridSide d L) (margin d L r) H) :
    2 * timeConst d * subcriticalScale d p ^ smoothExponent d (order d) ≤ a.time p := by
  have hB2 := two_le_subcriticalScale d p
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hC : (0 : ℝ) < timeConst d := Nat.cast_pos.2 (one_le_timeConst d)
  set B := subcriticalScale d p
  have h2w : 2 * B ≤ 2 / w :=
    (mul_le_mul_of_nonneg_left hB two_pos.le).trans_eq (mul_one_div 2 w)
  have hlogB : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have hlogw : 0 ≤ Real.log (2 * H / w) := Real.log_nonneg <| by
    rw [mul_div_right_comm]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hH'
  -- the time bounds the distances in the first clock
  have hD : ∀ (i : Fin d) (s : ℤˣ) (z : Fin d → ℕ), (∀ j, z j ≤ clockSide d) →
      logDist p (a.clock₁.sensor i s) (a.clock₁.grid z) ≤ a.time p := fun i s z hz =>
    (le_add_of_nonneg_right (by positivity)).trans (h.logDist_add_log_lt_time i s z hz).le
  have hS0 : 0 ≤ a.time p := (logDist_nonneg p _ _).trans (hD 0 1 0 fun _ => Nat.zero_le _)
  refine mul_pow_le_of_pow_lt (one_le_two.trans hB2) ?_
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow]
  refine lt_of_mul_lt_mul_left ?_ hC.le
  calc (timeConst d : ℝ) *
        ((smoothExponent d (order d) + 2 * timeConst d + 1 : ℕ) * Real.log (2 * B))
      = (timeConst d * (smoothExponent d (order d) + 2 * timeConst d + 1) : ℕ) *
          Real.log (2 * B) := by rw [Nat.cast_mul, mul_assoc]
    _ ≤ margin d L r * Real.log (2 / w) := by
        gcongr
        exact Nat.le_add_right _ _
    _ < _ := h.log_lt_time₁.trans_le (h.clock₁.time_le hl hD)

/-- The probes of an accepted reader are exponentially far from the origin, as soon as `2 d B²` is
absorbed by a small exponential of the time. -/
private theorem Accepts.exp_time_le (hl : 0 < invCorrLength d p) {l M : ℕ}
    (h : a.Accepts p w (clockSide d) l M H)
    (hB : 2 * d * subcriticalScale d p ^ 2 ≤ Real.exp (a.time p / (2 * timeConst d))) (i : Fin d) :
    Real.exp (a.time p / (2 * timeConst d)) ≤ supNorm (a.probe i - a.origin) := by
  have h1 := h.clock₂.time_le hl fun i' s z hz => (h.logDist_lt_logDist_probe i' s z hz i).le
  have h2 := logDist_le_mul_supNorm a.origin (a.probe i) (pos_of_invCorrLength_pos hl)
  have hℓ0 : 0 < logDist p a.origin (a.probe i) := (logDist_nonneg p _ _).trans_lt
    (h.logDist_lt_logDist_probe 0 1 0 (fun _ => Nat.zero_le _) i)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hC : (1 : ℝ) ≤ timeConst d := by exact_mod_cast one_le_timeConst d
  have hB2 := two_le_subcriticalScale d p
  have h3 : (1 : ℝ) ≤ supNorm (a.probe i - a.origin) := by
    refine Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    rw [h0, Nat.cast_zero, mul_zero] at h2
    exact h2.not_gt hℓ0
  set n := (supNorm (a.probe i - a.origin) : ℝ)
  set B := subcriticalScale d p
  set ℓ := logDist p a.origin (a.probe i)
  have hB0 : 0 < B := two_pos.trans_le hB2
  have h4 : 1 ≤ d * B * n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 (one_le_two.trans hB2)) h3
  have h5 : Real.exp (a.time p / timeConst d) ≤ 2 * d * B ^ 2 * n := by
    calc Real.exp (a.time p / timeConst d) ≤ B * (1 + ℓ) := by
          rw [← Real.le_log_iff_exp_le (mul_pos hB0 (add_pos one_pos hℓ0)),
            div_le_iff₀' (one_pos.trans_le hC)]
          exact h1
      _ ≤ B * (d * B * n + d * B * n) := by gcongr
      _ = 2 * d * B ^ 2 * n := by ring
  have h6 : Real.exp (a.time p / (2 * timeConst d)) * Real.exp (a.time p / (2 * timeConst d)) =
      Real.exp (a.time p / timeConst d) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos (a.time p / (2 * timeConst d)))
  exact h6.trans_le (h5.trans (mul_le_mul_of_nonneg_right hB (zero_le_one.trans h3)))

/-- The base `Z = 2 H B (1 + S)` of the powers and its size. -/
private theorem Accepts.exists_base (hl : 0 < invCorrLength d p)
    (hB : subcriticalScale d p ≤ 1 / w) (hH : 1 ≤ H)
    (h : a.Accepts p w (clockSide d) (gridSide d L) (margin d L r) H) :
    ∃ Z, 4 ≤ Z ∧ subcriticalScale d p ≤ Z ∧ (H : ℝ) ≤ Z ∧
      1 + subcriticalScale d p * a.time p ≤ Z ∧
      Z ^ totalExp d L r ≤ Real.exp (a.time p / (4 * timeConst d * d)) := by
  have hB2 := two_le_subcriticalScale d p
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hd := NeZero.one_le (n := d)
  have hC := one_le_timeConst d
  have he : 1 ≤ totalExp d L r := by lia [two_mul_add_two_le_totalExp d L r]
  have hS0 : 0 < a.time p := lt_of_lt_of_le (by positivity) (h.mul_pow_le_time hl hB hH)
  have hpow := pow_le_exp_of_mul_log_lt
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hC) hd) he) (Nat.le_add_left _ _) hB2 hH'
    (h.mul_log_lt_time hB hH) (totalExp d L r)
  set B := subcriticalScale d p
  have hBS : 0 ≤ B * a.time p := by positivity
  have h1 : 1 ≤ 2 * (B * (1 + a.time p)) := by linarith
  have hZ : 2 * H * B * (1 + a.time p) = H * (2 * (B * (1 + a.time p))) := by ring
  have hZB : 2 * (B * (1 + a.time p)) ≤ 2 * H * B * (1 + a.time p) := by
    rw [hZ]
    exact le_mul_of_one_le_left (zero_le_one.trans h1) hH'
  refine ⟨2 * H * B * (1 + a.time p), by linarith, by linarith, ?_, by linarith,
    hpow.trans_eq (congrArg Real.exp ?_)⟩
  · rw [hZ]
    exact le_mul_of_one_le_right (zero_le_one.trans hH') h1
  · have he0 : (totalExp d L r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 he)
    push_cast
    field_simp
    ring

/-- **The scales of an accepted reader.** -/
theorem Accepts.exists_scaleBounds (hl : 0 < invCorrLength d p)
    (hB : subcriticalScale d p ≤ 1 / w) (hH : 1 ≤ H)
    (h : a.Accepts p w (clockSide d) (gridSide d L) (margin d L r) H) :
    ∃ Z, ScaleBounds p a L r H Z := by
  have hB2 := two_le_subcriticalScale d p
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  have hC : (1 : ℝ) ≤ timeConst d := by exact_mod_cast one_le_timeConst d
  have hSB := h.mul_pow_le_time hl hB hH
  have hS0 : 0 < a.time p := lt_of_lt_of_le (by positivity) hSB
  obtain ⟨Z, hZ4, hZB, hZH, hZS, hpow⟩ := h.exists_base hl hB hH
  have hZ2 : 2 ≤ Z := by linarith
  have hprobe := h.exp_time_le hl <| by
    have h1 := natCast_add_one_le_pow hZ2 (2 * d)
    push_cast at h1
    calc 2 * d * subcriticalScale d p ^ 2 ≤ Z ^ (2 * d) * Z ^ 2 := by
          gcongr
          linarith
      _ = Z ^ (2 * d + 2) := (pow_add _ _ _).symm
      _ ≤ Z ^ totalExp d L r :=
          pow_le_pow_right₀ (one_le_two.trans hZ2) (two_mul_add_two_le_totalExp d L r)
      _ ≤ _ := hpow
      _ ≤ _ := Real.exp_le_exp.2
          (div_le_div_of_nonneg_left hS0.le (by positivity)
            (by linarith [le_mul_of_one_le_right (zero_le_one.trans hC) hd1]))
  refine ⟨Z, hS0, hZ4, hZB, hZH, hZS, hpow, hprobe, fun i => le_trans ?_ (hprobe i)⟩
  refine Real.exp_le_exp.2 ((le_div_iff₀ (by positivity)).2 ?_)
  linarith

/-- The base of the powers is at least `2`. -/
theorem ScaleBounds.two_le {Z : ℝ} (hs : ScaleBounds p a L r H Z) : 2 ≤ Z := by
  linarith [hs.four_le]

/-- The base of the powers is at least `1`. -/
theorem ScaleBounds.one_le {Z : ℝ} (hs : ScaleBounds p a L r H Z) : 1 ≤ Z :=
  one_le_two.trans hs.two_le

/-- The base of the powers is positive. -/
theorem ScaleBounds.pos {Z : ℝ} (hs : ScaleBounds p a L r H Z) : 0 < Z :=
  one_pos.trans_le hs.one_le

end Percolation.Lattice.Reader
