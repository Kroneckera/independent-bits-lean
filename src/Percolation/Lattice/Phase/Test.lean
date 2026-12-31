/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Alternative

/-!
# A test of the subcritical phase by pair probabilities

Outline: `GUIDE.md` §12.15.

Let `d ≥ 2` and `p ∈ [0, 1]`. Finitely many explicit inequalities between the numbers `τ_p(x, y)`
for pairs of sites decide whether `0 < p < p_c(ℤ^d)`. Take two sites `x`, `y` and a chain of sites
`U 0, …, U m` with a fixed number `m = phaseLength d` of steps, and put `T_j = τ_p(U j, U (j + 1))`,
`z = τ_p(x, y)` and `ρ = z (1 - z) / (2 d)`. The test consists of the `m` inequalities
`τ_p(U 0, U m) < c ρ ^ a T_j ^ b`.

* `Lattice.anchorMass` (`ρ`), `Lattice.chainBound` (`c ρ ^ a T_j ^ b`), `Lattice.chainScale`
  (`w = ρ ∏ T_j ^ A / C₀`).
* `Lattice.lt_criticalBias_of_forall_lt_chainBound`: **soundness**. The test implies `0 < p < p_c`,
  and it gives the explicit bound `2 + 1 / p + 1 / λ ≤ 1 / w` for the distance of `p` from both ends
  of the subcritical phase. Nothing is assumed about the positions of the sites.
* `Lattice.tendsto_twoPoint_div_chainBound`: **completeness**. For a fixed `p ∈ (0, p_c)` and a
  chain with equal long steps along an axis the ratios of the two sides tend to `0`.
* `Lattice.forall_exists_chainBound_le_iff`: the test fails at all placements of the sites exactly
  when `p = 0` or `p ≥ p_c`.

By the finite-scale alternative (`Percolation/Lattice/Phase/Alternative.lean`) the smallest `T_j`
bounds the lengths of all steps, or the two-point function is bounded below by `p ^ a T_j ^ b / C`
everywhere, which contradicts the test. In the first case the distance of `U 0` and `U m` is
bounded; if it were smaller than the correlation length `1 / λ`, the two-point function at this
distance would again be too large.
-/

@[expose] public section

open Filter Topology

namespace Percolation.Lattice

variable {d : ℕ}

/-- The number `ρ = z (1 - z) / (2 d)`, where `z = τ_p(x, y)`. It is at most `p`, and it vanishes
for `p = 0`, for `p = 1`, and for `x = y`. -/
noncomputable def anchorMass (p : unitInterval) (x y : Site d) : ℝ :=
  twoPoint p x y * (1 - twoPoint p x y) / (2 * d)

/-- The right side `c ρ ^ a T_j ^ b` of the inequality with the index `j` in the phase test, where
`T_j = τ_p(U j, U (j + 1))`. -/
noncomputable def chainBound (p : unitInterval) (x y : Site d) (U : ℕ → Site d) (j : ℕ) : ℝ :=
  anchorMass p x y ^ biasExp d * twoPoint p (U j) (U (j + 1)) ^ valueExp d / phaseConst d

/-- The scale `w = ρ ∏ T_j ^ A / C₀` of the phase test. -/
noncomputable def chainScale (p : unitInterval) (x y : Site d) (U : ℕ → Site d) : ℝ :=
  anchorMass p x y * (∏ j ∈ Finset.range (phaseLength d), twoPoint p (U j) (U (j + 1)) ^ armExp d) /
    phaseScale d

variable {p : unitInterval} {x y : Site d} {U : ℕ → Site d}

/-- Unfolding of `Lattice.anchorMass`. -/
theorem anchorMass_def (p : unitInterval) (x y : Site d) :
    anchorMass p x y = twoPoint p x y * (1 - twoPoint p x y) / (2 * d) :=
  rfl

/-- Unfolding of `Lattice.chainBound`. -/
theorem chainBound_def (p : unitInterval) (x y : Site d) (U : ℕ → Site d) (j : ℕ) :
    chainBound p x y U j =
      anchorMass p x y ^ biasExp d * twoPoint p (U j) (U (j + 1)) ^ valueExp d / phaseConst d :=
  rfl

/-- Unfolding of `Lattice.chainScale`. -/
theorem chainScale_def (p : unitInterval) (x y : Site d) (U : ℕ → Site d) : chainScale p x y U =
    anchorMass p x y *
      (∏ j ∈ Finset.range (phaseLength d), twoPoint p (U j) (U (j + 1)) ^ armExp d) /
        phaseScale d :=
  rfl

/-- The number `ρ` is nonnegative. -/
theorem anchorMass_nonneg (p : unitInterval) (x y : Site d) : 0 ≤ anchorMass p x y :=
  div_nonneg (mul_nonneg (twoPoint_nonneg p x y) (sub_nonneg.2 (twoPoint_le_one p x y)))
    (by positivity)

/-- The number `ρ` is at most the bias. -/
theorem anchorMass_le (p : unitInterval) (x y : Site d) : anchorMass p x y ≤ p := by
  rcases eq_or_ne x y with rfl | h
  · simpa [anchorMass] using p.property.1
  · refine div_le_of_le_mul₀ (by positivity) p.property.1 ?_
    rw [mul_comm (p : ℝ)]
    exact (mul_le_of_le_one_right (twoPoint_nonneg p x y)
      (sub_le_self _ (twoPoint_nonneg p x y))).trans (twoPoint_le_two_mul p h)

/-- The number `ρ` is positive for `0 < p < 1` and `x ≠ y`. -/
theorem anchorMass_pos (hp : 0 < p) (hp₁ : p < 1) (h : x ≠ y) : 0 < anchorMass p x y := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    exacts [absurd (Subsingleton.elim x y) h, hd]
  exact div_pos (mul_pos (twoPoint_pos hp x y) (sub_pos.2 (twoPoint_lt_one hp₁ h))) (by positivity)

/-! ### Soundness -/

/-- The constant `phaseConst d` is at least the constant of the finite-scale alternative. -/
private theorem armConst_le_phaseConst (d : ℕ) : armConst d ≤ phaseConst d :=
  Nat.le_mul_of_pos_left _ (by positivity)

/-- The constant `phaseConst d` is at least the constant in the lower bound for the two-point
function within the correlation length. -/
private theorem three_pow_mul_le_phaseConst (d : ℕ) :
    3 ^ d * (1 + phaseLength d * armConst d) ^ (2 * d ^ 2) ≤ phaseConst d := by
  rw [phaseConst, mul_assoc 2, mul_assoc 2]
  exact (Nat.le_mul_of_pos_right _ (one_le_armConst d)).trans (Nat.le_mul_of_pos_left _ two_pos)

/-- If all steps of a chain are short, so is the distance of its ends. -/
private theorem supNorm_sub_mul_le {U : ℕ → Site d} {m : ℕ} {s C : ℝ} (hs : 0 ≤ s)
    (h : ∀ j < m, supNorm (U (j + 1) - U j) * s ≤ C) : supNorm (U m - U 0) * s ≤ m * C := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (supNorm (U (m + 1) - U 0) : ℝ) ≤
        supNorm (U m - U 0) + supNorm (U (m + 1) - U m) := by
      exact_mod_cast (congrArg supNorm (sub_add_sub_cancel' (U m) (U 0) (U (m + 1)))).symm.trans_le
        (supNorm_add_le _ _)
    calc (supNorm (U (m + 1) - U 0) : ℝ) * s
        ≤ supNorm (U m - U 0) * s + supNorm (U (m + 1) - U m) * s := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right h1 hs
      _ ≤ m * C + C := add_le_add (ih fun j hj => h j (by omega)) (h m m.lt_succ_self)
      _ = (m + 1 : ℕ) * C := by push_cast; ring

/-- The bound for the two-point function that the test excludes in both cases of the proof. -/
private theorem not_mul_le_of_lt_chainBound {j : ℕ} {S : ℝ}
    (h : twoPoint p (U 0) (U (phaseLength d)) < chainBound p x y U j)
    (hS : S ≤ phaseConst d) (hle : anchorMass p x y ^ biasExp d *
      twoPoint p (U j) (U (j + 1)) ^ valueExp d ≤ S * twoPoint p (U 0) (U (phaseLength d))) :
    False := by
  have hc : (0 : ℝ) < phaseConst d := by
    exact_mod_cast (one_le_armConst d).trans (armConst_le_phaseConst d)
  rw [chainBound, lt_div_iff₀ hc, mul_comm] at h
  exact absurd (h.trans_le hle) (not_lt.2 (mul_le_mul_of_nonneg_right hS (twoPoint_nonneg ..)))

/-- The test gives a bound for the distance of the ends of the chain, and this distance exceeds the
correlation length. Here `t` is the smallest of the numbers `T_j`. -/
private theorem supNorm_mul_le_and_one_lt (hd : 2 ≤ d)
    (h : ∀ j < phaseLength d, twoPoint p (U 0) (U (phaseLength d)) < chainBound p x y U j)
    (hp : 0 < p) {i : ℕ} (hi : i < phaseLength d) {t : ℝ} (ht : 0 < t)
    (hti : t = twoPoint p (U i) (U (i + 1)))
    (htj : ∀ j < phaseLength d, t ≤ twoPoint p (U j) (U (j + 1))) :
    supNorm (U (phaseLength d) - U 0) * t ^ armExp d ≤ phaseLength d * armConst d ∧
      1 < invCorrLength d p * supNorm (U (phaseLength d) - U 0) := by
  have hρ := anchorMass_nonneg p x y
  have hρp := anchorMass_le p x y
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have ht₁ : t ≤ 1 := hti ▸ twoPoint_le_one ..
  -- the second case of the alternative contradicts the test
  have hshort : ∀ j < phaseLength d, supNorm (U (j + 1) - U j) * t ^ armExp d ≤ armConst d :=
    fun j hj => by
      have hj' := htj j hj
      rw [twoPoint_eq_zero_sub] at hj'
      refine (mul_pow_le_or_forall_le_twoPoint hd hp ht ht₁
        (hj'.trans (twoPoint_le_armProb p _))).resolve_right fun ⟨_, hall⟩ => ?_
      refine not_mul_le_of_lt_chainBound (h i hi) (S := armConst d)
        (by exact_mod_cast armConst_le_phaseConst d) ?_
      rw [← hti, twoPoint_eq_zero_sub p (U 0)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρp _) (pow_nonneg ht.le _)).trans
        (hall _)
  have hdist := supNorm_sub_mul_le (pow_nonneg ht.le _) hshort
  refine ⟨hdist, not_le.1 fun hle => ?_⟩
  set D := supNorm (U (phaseLength d) - U 0)
  have htA : t ^ armExp d ≤ 1 := pow_le_one₀ ht.le ht₁
  -- the ends of the chain are closer than the correlation length
  have hlow := div_le_twoPoint_of_mul_le_one hp hle
  rw [← twoPoint_eq_zero_sub, div_le_iff₀' (by positivity)] at hlow
  refine not_mul_le_of_lt_chainBound (h i hi)
    (S := 3 ^ d * (1 + phaseLength d * armConst d) ^ (2 * d ^ 2))
    (by exact_mod_cast three_pow_mul_le_phaseConst d) ?_
  rw [← hti]
  have hd2 : d ≤ biasExp d := Nat.le_self_pow two_ne_zero d
  have hb : armExp d * (2 * d ^ 2) ≤ valueExp d :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos)
  calc anchorMass p x y ^ biasExp d * t ^ valueExp d
      ≤ (p : ℝ) ^ d * (t ^ armExp d) ^ (2 * d ^ 2) := by
        rw [← pow_mul]
        exact mul_le_mul
          ((pow_le_pow_left₀ hρ hρp _).trans (pow_le_pow_of_le_one hp0 p.property.2 hd2))
          (pow_le_pow_of_le_one ht.le ht₁ hb) (pow_nonneg ht.le _) (pow_nonneg hp0 _)
    _ ≤ 3 ^ d * (1 + D) ^ (2 * d ^ 2) * twoPoint p (U 0) (U (phaseLength d)) *
          (t ^ armExp d) ^ (2 * d ^ 2) := mul_le_mul_of_nonneg_right hlow (by positivity)
    _ = 3 ^ d * ((1 + D) * t ^ armExp d) ^ (2 * d ^ 2) *
          twoPoint p (U 0) (U (phaseLength d)) := by rw [mul_pow (1 + D : ℝ)]; ring
    _ ≤ _ := by
        have := twoPoint_nonneg p (U 0) (U (phaseLength d))
        gcongr
        rw [add_mul, one_mul]
        exact add_le_add htA hdist

/-- **Soundness of the phase test.** If `τ_p(U 0, U m) < c ρ ^ a T_j ^ b` for all steps `j < m` of a
chain `U 0, …, U m` of arbitrary sites, then `0 < p < p_c`, and the scale `w` satisfies
`0 < w < 1 / 2` and `2 + 1 / p + 1 / λ ≤ 1 / w`. -/
theorem lt_criticalBias_of_forall_lt_chainBound (hd : 2 ≤ d)
    (h : ∀ j < phaseLength d, twoPoint p (U 0) (U (phaseLength d)) < chainBound p x y U j) :
    (0 < p ∧ p < criticalBias d) ∧ (0 < chainScale p x y U ∧ chainScale p x y U < 1 / 2) ∧
      subcriticalScale d p ≤ 1 / chainScale p x y U := by
  have hm : (Finset.range (phaseLength d)).Nonempty := ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
  -- `ρ` and all `T_j` are positive
  have hpos : ∀ j < phaseLength d,
      0 < anchorMass p x y ^ biasExp d * twoPoint p (U j) (U (j + 1)) ^ valueExp d := fun j hj => by
    refine lt_of_not_ge fun hle => not_mul_le_of_lt_chainBound (h j hj) (S := 0)
      (Nat.cast_nonneg _) (by rwa [zero_mul])
  have ha : biasExp d ≠ 0 := pow_ne_zero _ (by omega)
  have hb : valueExp d ≠ 0 := by
    have : 0 < valueExp d := by unfold valueExp armExp flatBase; positivity
    exact this.ne'
  have hρ : 0 < anchorMass p x y := (anchorMass_nonneg p x y).lt_of_ne fun h0 => by
    have := hpos 0 (Nat.succ_pos _)
    rw [← h0, zero_pow ha, zero_mul] at this
    exact this.false
  have hT : ∀ j < phaseLength d, 0 < twoPoint p (U j) (U (j + 1)) := fun j hj =>
    (twoPoint_nonneg ..).lt_of_ne fun h0 => by
      have := hpos j hj
      rw [← h0, zero_pow hb, mul_zero] at this
      exact this.false
  have hρp := anchorMass_le p x y
  have hp : (0 : ℝ) < p := hρ.trans_le hρp
  obtain ⟨i, hi, hmin⟩ := (Finset.range (phaseLength d)).exists_min_image
    (fun j => twoPoint p (U j) (U (j + 1))) hm
  simp only [Finset.mem_range] at hi hmin
  obtain ⟨hdist, hlong⟩ := supNorm_mul_le_and_one_lt hd h hp hi (hT i hi) rfl hmin
  have hl : 0 < invCorrLength d p := (invCorrLength_nonneg d p).lt_of_ne fun h0 => by
    rw [← h0, zero_mul] at hlong
    exact absurd hlong (by norm_num)
  -- the product is at most its smallest factor
  set Q := ∏ j ∈ Finset.range (phaseLength d), twoPoint p (U j) (U (j + 1)) ^ armExp d with hQ
  have hQ0 : 0 < Q := Finset.prod_pos fun j hj => pow_pos (hT j (Finset.mem_range.1 hj)) _
  have hle1 : ∀ j, twoPoint p (U j) (U (j + 1)) ^ armExp d ≤ 1 := fun j =>
    pow_le_one₀ (twoPoint_nonneg ..) (twoPoint_le_one ..)
  have hQi : Q ≤ twoPoint p (U i) (U (i + 1)) ^ armExp d := by
    rw [hQ, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hi)]
    exact mul_le_of_le_one_right (pow_nonneg (twoPoint_nonneg ..) _)
      (Finset.prod_le_one₀ (fun j _ => pow_nonneg (twoPoint_nonneg ..) _) fun j _ => hle1 j)
  have hQ1 : Q ≤ 1 := hQi.trans (hle1 i)
  have hρ1 : anchorMass p x y ≤ 1 := hρp.trans p.property.2
  have hC : (phaseScale d : ℝ) = 2 * (3 + phaseLength d * armConst d) := by
    rw [phaseScale]; push_cast; rfl
  have hC0 : (0 : ℝ) ≤ phaseLength d * armConst d := by positivity
  have hw : chainScale p x y U * phaseScale d = anchorMass p x y * Q :=
    div_mul_cancel₀ _ (by rw [hC]; positivity)
  have hw0 : 0 < chainScale p x y U := div_pos (mul_pos hρ hQ0) (by rw [hC]; positivity)
  have hρQ : anchorMass p x y * Q ≤ 1 := (mul_le_of_le_one_right hρ.le hQ1).trans hρ1
  refine ⟨(invCorrLength_pos_iff (by omega)).1 hl, ⟨hw0, ?_⟩, ?_⟩
  · rw [hC] at hw
    nlinarith
  · rw [le_div_iff₀ hw0, subcriticalScale]
    -- each of the three summands, multiplied by `ρ Q`
    have h1 : 1 / (p : ℝ) * (anchorMass p x y * Q) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hp, mul_one]
      exact (mul_le_of_le_one_right hρ.le hQ1).trans hρp
    have h2 : 1 / invCorrLength d p * (anchorMass p x y * Q) ≤ phaseLength d * armConst d := by
      rw [one_div, inv_mul_le_iff₀ hl]
      calc anchorMass p x y * Q ≤ 1 * twoPoint p (U i) (U (i + 1)) ^ armExp d :=
            mul_le_mul hρ1 hQi hQ0.le zero_le_one
        _ ≤ invCorrLength d p * supNorm (U (phaseLength d) - U 0) *
              twoPoint p (U i) (U (i + 1)) ^ armExp d :=
            mul_le_mul_of_nonneg_right hlong.le (pow_nonneg (twoPoint_nonneg ..) _)
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hdist hl.le
    refine le_of_mul_le_mul_right (a := (phaseScale d : ℝ)) ?_ (by rw [hC]; positivity)
    rw [mul_assoc, hw, one_mul, add_mul, add_mul]
    linarith

/-! ### Completeness -/

/-- **Completeness of the phase test.** For `0 < p < p_c` the test succeeds for `x = 0`, `y = eᵢ`
and the chains `U j = j n eᵢ` with long steps: all ratios `τ_p(U 0, U m) / (c ρ ^ a T_j ^ b)` tend
to `0` as `n` tends to infinity. -/
theorem tendsto_twoPoint_div_chainBound (hd : 2 ≤ d) (hp : 0 < p)
    (hpc : p < criticalBias d) (i : Fin d) (j : ℕ) :
    Tendsto (fun n : ℕ => twoPoint p ((0 * n) • step i) ((phaseLength d * n) • step i) /
      chainBound p 0 (step i) (fun k => (k * n) • step i) j) atTop (𝓝 0) := by
  have hl := invCorrLength_pos (by omega) hp hpc
  have hρ : 0 < anchorMass p 0 (step i) :=
    anchorMass_pos hp (hpc.trans_le unitInterval.le_one') (step_ne_zero i).symm
  have hc : (0 : ℝ) < phaseConst d := by
    exact_mod_cast (one_le_armConst d).trans (armConst_le_phaseConst d)
  -- the exponent of the ratio, divided by `n`, tends to `- λ`
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (valueExp d *
      (-Real.log (twoPoint p 0 (n • step i)) / n) - phaseLength d * invCorrLength d p))
        atTop atBot := by
    refine tendsto_natCast_atTop_atTop.atTop_mul_neg (neg_lt_zero.2 hl) ?_
    have h := ((tendsto_decayRate p (step i)).const_mul (valueExp d : ℝ)).sub_const
      (phaseLength d * invCorrLength d p)
    rw [decayRate_step] at h
    convert h using 2
    rw [phaseLength]
    push_cast
    ring
  have h := (Real.tendsto_exp_atBot.comp hlim).const_mul
    (phaseConst d / anchorMass p 0 (step i) ^ biasExp d)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun n => div_nonneg (twoPoint_nonneg ..) (div_nonneg (mul_nonneg
    (pow_nonneg hρ.le _) (pow_nonneg (twoPoint_nonneg ..) _)) hc.le)) ?_ h
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hT : twoPoint p ((j * n) • step i) (((j + 1) * n) • step i) = twoPoint p 0 (n • step i) := by
    rw [twoPoint_eq_zero_sub, add_mul, one_mul, add_nsmul, add_sub_cancel_left]
  have hT0 := twoPoint_pos hp 0 (n • step i)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [chainBound, hT, zero_mul, zero_nsmul, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have hexp : Real.exp ((n : ℝ) * (valueExp d * (-Real.log (twoPoint p 0 (n • step i)) / n) -
      phaseLength d * invCorrLength d p)) * twoPoint p 0 (n • step i) ^ valueExp d =
        Real.exp (-(invCorrLength d p * (phaseLength d * n : ℕ))) := by
    nth_rw 2 [← Real.exp_log hT0]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    field_simp
    push_cast
    ring
  have hup := twoPoint_le_exp_neg_mul_supNorm p ((phaseLength d * n) • step i)
  rw [supNorm_nsmul, supNorm_step, mul_one, ← hexp] at hup
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hup hc.le
    _ = _ := by
      rw [Function.comp_apply]
      field_simp

/-- **The complement of the subcritical phase by inequalities between pair probabilities.** At a
bias `p ∈ [0, 1]` the following holds exactly when `p = 0` or `p ≥ p_c`: for all sites `x`, `y`,
`U 0, …, U m` there is a step `j < m` with `c ρ ^ a T_j ^ b ≤ τ_p(U 0, U m)`. -/
theorem forall_exists_chainBound_le_iff (hd : 2 ≤ d) (p : unitInterval) :
    (∀ (x y : Site d) (U : ℕ → Site d), ∃ j < phaseLength d,
      chainBound p x y U j ≤ twoPoint p (U 0) (U (phaseLength d))) ↔
        p = 0 ∨ criticalBias d ≤ p := by
  constructor
  · intro h
    by_contra! hp
    have hp0 : 0 < p := unitInterval.pos_iff_ne_zero.2 hp.1
    have i : Fin d := ⟨0, by omega⟩
    have hev : ∀ j ∈ Finset.range (phaseLength d), ∀ᶠ n : ℕ in atTop,
        twoPoint p ((0 * n) • step i) ((phaseLength d * n) • step i) /
          chainBound p 0 (step i) (fun k => (k * n) • step i) j < 1 := fun j _ =>
      (tendsto_twoPoint_div_chainBound hd hp0 hp.2 i j).eventually_lt_const one_pos
    obtain ⟨n, hn⟩ := ((Finset.eventually_all _).2 hev).exists
    obtain ⟨j, hj, hle⟩ := h 0 (step i) fun k => (k * n) • step i
    have hpos : 0 < chainBound p 0 (step i) (fun k => (k * n) • step i) j :=
      div_pos (mul_pos (pow_pos (anchorMass_pos hp0 (hp.2.trans_le unitInterval.le_one')
        (step_ne_zero i).symm) _) (pow_pos (twoPoint_pos hp0 _ _) _))
          (by exact_mod_cast (one_le_armConst d).trans (armConst_le_phaseConst d))
    exact absurd ((div_lt_one hpos).1 (hn j (Finset.mem_range.2 hj))) (not_lt.2 hle)
  · intro hp x y U
    by_contra! h
    obtain ⟨⟨hp0, hpc⟩, -⟩ := lt_criticalBias_of_forall_lt_chainBound hd h
    exact hp.elim (fun h0 => hp0.ne' h0) fun h1 => absurd hpc (not_lt.2 h1)

end Percolation.Lattice
