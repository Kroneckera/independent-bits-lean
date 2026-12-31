/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Subcritical.Expansion.SecondDifference
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Eval
public import Percolation.Undecidability.Lattice.Statements

/-!
# Rounding and the coprime checksum

Outline: `GUIDE.md` §10.17. The checksum is integral at integer readings. Its vanishing
forces every offset to be divisible by its own modulus. This makes each decoded argument
integral without a separate integrality test. The last section records the scales used by
both directions of the reduction.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

open Finset

/-- Clearing the moduli turns the checksum at integer readings into an integer. -/
theorem checksum_at_int_eq (param : MixedRulerParam) {b : ℕ}
    (hm_pos : ∀ i < b, 0 < modulus param i) (z : ℕ → ℤ) (z0 : ℤ) :
    (prodMod param b : ℝ) *
      ((∑ i ∈ Finset.range b, ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
        (z0 : ℝ)) =
      ((∑ i ∈ Finset.range b, (coMod param b i : ℤ) * (z i - (halfMod param i : ℤ)) -
        (prodMod param b : ℤ) * z0 : ℤ) : ℝ) := by
  rw [mul_sub, Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hib : i < b := Finset.mem_range.1 hi
  have hmi : (modulus param i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hm_pos i hib).ne'
  have hpr : (prodMod param b : ℝ) = (modulus param i : ℝ) * (coMod param b i : ℝ) := by
    exact_mod_cast prodMod_eq_mul_coMod param hib
  rw [hpr]; field_simp [hmi]

/-- Perturbing the readings changes the cleared equation by at most the height bound
times a degree-dependent Lipschitz factor and the size of the perturbation. -/
theorem abs_equation_sub_le (param : MixedRulerParam) {b g : ℕ} {D : PolyList ℕ}
    (hD : D.UsesOnly {i | i < b}) (hg : D.degree ≤ g)
    (hm_pos : ∀ i < b, 1 ≤ modulus param i)
    {r : ℕ → ℝ} {z : ℕ → ℤ} {T ε : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hz : ∀ i < b, |(z i : ℝ)| + 2 ≤ T) (hrz : ∀ i < b, |r i - (z i : ℝ)| ≤ ε) :
    |(prodMod param b : ℝ) ^ g *
        D.eval (fun i => 1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
      (prodMod param b : ℝ) ^ g *
        D.eval (fun i => 1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ))| ≤
      (heightBound param b g D : ℝ) * (g : ℝ) * (T + 1) ^ (g - 1) * ε := by
  set u : ℕ → ℝ := fun i => 1 + (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)
  set v : ℕ → ℝ := fun i => 1 + ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)
  have hv : ∀ i ∈ {i | i < b}, |v i| ≤ T := fun i hi => by
    have hm1 : (1 : ℝ) ≤ modulus param i := by exact_mod_cast hm_pos i hi
    have hm := zero_lt_one.trans_le hm1
    have hh : (halfMod param i : ℝ) / modulus param i ≤ 1 :=
      (div_le_one hm).2 (by exact_mod_cast halfMod_le param i)
    have hsplit : v i = (1 - (halfMod param i : ℝ) / modulus param i) +
        (z i : ℝ) / modulus param i := by simp only [v]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hh), abs_div, abs_of_pos hm]
    have h₁ := div_le_self (abs_nonneg (z i : ℝ)) hm1
    have h₂ : 0 ≤ (halfMod param i : ℝ) / modulus param i := by positivity
    linarith only [h₁, h₂, hz i hi]
  have hv_le : ∀ i ∈ {i | i < b}, |v i| ≤ T + 1 := fun i hi =>
    (hv i hi).trans (le_add_of_nonneg_right zero_le_one)
  have huv_le : ∀ i ∈ {i | i < b}, |u i - v i| ≤ ε := fun i hi => by
    have hm1 : (1 : ℝ) ≤ modulus param i := by exact_mod_cast hm_pos i hi
    have hdiff : u i - v i = (r i - (z i : ℝ)) / (modulus param i : ℝ) := by simp only [u, v]; ring
    rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < modulus param i by linarith)]
    exact (div_le_self (abs_nonneg _) hm1).trans (hrz i hi)
  have hu_le : ∀ i ∈ {i | i < b}, |u i| ≤ T + 1 := fun i hi => by
    calc |u i| = |(u i - v i) + v i| := by ring_nf
      _ ≤ |u i - v i| + |v i| := abs_add_le _ _
      _ ≤ ε + T := add_le_add (huv_le i hi) (hv i hi)
      _ ≤ T + 1 := by linarith
  have hlip := hD.abs_eval_sub_le hg (T := T + 1) (ε := ε) (by linarith) hε hu_le hv_le huv_le
  have hmH : (prodMod param b : ℝ) ^ g * (D.coeffSum : ℝ) ≤ (heightBound param b g D : ℝ) := by
    have hnat : prodMod param b ^ g * D.coeffSum ≤ heightBound param b g D := by
      unfold heightBound; dsimp only
      have h1 : prodMod param b ^ g ≤ (2 * (prodMod param b + 1)) ^ g :=
        Nat.pow_le_pow_left (by omega) g
      calc prodMod param b ^ g * D.coeffSum = D.coeffSum * prodMod param b ^ g := Nat.mul_comm _ _
        _ ≤ D.coeffSum * (2 * (prodMod param b + 1)) ^ g := Nat.mul_le_mul_left _ h1
        _ ≤ _ := by omega
    exact_mod_cast hnat
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) g)]
  calc (prodMod param b : ℝ) ^ g * |D.eval u - D.eval v|
      ≤ (prodMod param b : ℝ) ^ g * ((D.coeffSum : ℝ) * (g : ℝ) * (T + 1) ^ (g - 1) * ε) :=
        mul_le_mul_of_nonneg_left hlip (pow_nonneg (Nat.cast_nonneg _) g)
    _ = ((prodMod param b : ℝ) ^ g * (D.coeffSum : ℝ)) * (g : ℝ) * (T + 1) ^ (g - 1) * ε := by
        ring
    _ ≤ (heightBound param b g D : ℝ) * (g : ℝ) * (T + 1) ^ (g - 1) * ε := by gcongr

/-- The height bounds the sensitivity of the checksum to errors in all readings. -/
theorem abs_checksum_sub_le (param : MixedRulerParam) {b g : ℕ} (D : PolyList ℕ)
    (hm_pos : ∀ i < b, 1 ≤ modulus param i)
    {r : ℕ → ℝ} {r0 : ℝ} {z : ℕ → ℤ} {z0 : ℤ} {ε : ℝ} (hε : 0 ≤ ε)
    (hrz : ∀ i < b, |r i - (z i : ℝ)| ≤ ε) (hr0 : |r0 - (z0 : ℝ)| ≤ ε) :
    |(prodMod param b : ℝ) *
        ((∑ i ∈ Finset.range b, (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0) -
      (prodMod param b : ℝ) *
        ((∑ i ∈ Finset.range b, ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
          (z0 : ℝ))| ≤
      (heightBound param b g D : ℝ) * ε := by
  have hsplit : (prodMod param b : ℝ) *
      ((∑ i ∈ Finset.range b, (r i - (halfMod param i : ℝ)) / (modulus param i : ℝ)) - r0) -
      (prodMod param b : ℝ) *
      ((∑ i ∈ Finset.range b, ((z i : ℝ) - (halfMod param i : ℝ)) / (modulus param i : ℝ)) -
        (z0 : ℝ)) =
      (prodMod param b : ℝ) *
        ((∑ i ∈ Finset.range b, (r i - (z i : ℝ)) / (modulus param i : ℝ)) - (r0 - (z0 : ℝ))) := by
    rw [← mul_sub]; congr 1
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsum : |∑ i ∈ Finset.range b, (r i - (z i : ℝ)) / (modulus param i : ℝ)| ≤ (b : ℝ) * ε := by
    calc |∑ i ∈ Finset.range b, (r i - (z i : ℝ)) / (modulus param i : ℝ)|
        ≤ ∑ i ∈ Finset.range b, |(r i - (z i : ℝ)) / (modulus param i : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range b, ε := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hib : i < b := Finset.mem_range.1 hi
          have hm1 : (1 : ℝ) ≤ modulus param i := by exact_mod_cast hm_pos i hib
          rw [abs_div, abs_of_pos (show (0 : ℝ) < modulus param i by linarith)]
          exact (div_le_self (abs_nonneg _) hm1).trans (hrz i hib)
      _ = (b : ℝ) * ε := by simp
  have hinner : |(∑ i ∈ Finset.range b, (r i - (z i : ℝ)) / (modulus param i : ℝ)) -
      (r0 - (z0 : ℝ))| ≤ ((b : ℝ) + 1) * ε := by
    calc _ ≤ |∑ i ∈ Finset.range b, (r i - (z i : ℝ)) / (modulus param i : ℝ)| +
          |r0 - (z0 : ℝ)| := abs_sub _ _
      _ ≤ (b : ℝ) * ε + ε := add_le_add hsum hr0
      _ = ((b : ℝ) + 1) * ε := by ring
  have hmH : (prodMod param b : ℝ) * ((b : ℝ) + 1) ≤ (heightBound param b g D : ℝ) := by
    have hnat : prodMod param b * (b + 1) ≤ heightBound param b g D := by
      unfold heightBound; dsimp only
      have h1 : prodMod param b ≤ 2 * (prodMod param b + 1) := by omega
      have h2 := Nat.mul_le_mul_right (b + 1) h1
      omega
    exact_mod_cast hnat
  calc (prodMod param b : ℝ) * _ ≤ (prodMod param b : ℝ) * (((b : ℝ) + 1) * ε) :=
        mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
    _ = ((prodMod param b : ℝ) * ((b : ℝ) + 1)) * ε := by ring
    _ ≤ (heightBound param b g D : ℝ) * ε := mul_le_mul_of_nonneg_right hmH hε

/-- A vanishing integer checksum enforces every offset congruence. -/
theorem dvd_offset_of_checksum_eq_zero (param : MixedRulerParam) {b : ℕ}
    (hcop : ∀ k < b, ∀ l < b, k ≠ l → Nat.Coprime (modulus param k) (modulus param l))
    {z : ℕ → ℤ} {z0 : ℤ}
    (hJ : ∑ i ∈ Finset.range b, (coMod param b i : ℤ) * (z i - (halfMod param i : ℤ)) -
      (prodMod param b : ℤ) * z0 = 0) :
    ∀ i < b, (modulus param i : ℤ) ∣ (z i - (halfMod param i : ℤ)) := by
  have hc : Set.Pairwise (↑(range b) : Set ℕ)
      (fun i j => IsCoprime (modulus param i : ℤ) (modulus param j : ℤ)) :=
    fun i hi j hj hij => Nat.isCoprime_iff_coprime.2
      (hcop i (mem_range.1 hi) j (mem_range.1 hj) hij)
  have hdiv := (prod_dvd_sum_cofactors_iff (m := fun i => (modulus param i : ℤ))
    (a := fun i => z i - (halfMod param i : ℤ)) hc).mp
  refine fun i hi => hdiv ⟨z0, ?_⟩ i (mem_range.2 hi)
  rw [← Nat.cast_prod, ← prodMod_eq_finset_prod, ← sub_eq_zero.mp hJ]
  refine sum_congr rfl fun j _ => ?_
  rw [coMod_eq_prod_erase, Nat.cast_prod, mul_comm]

/-- An odd midpoint class stays far from zero and decodes to positive integers
on its positive half-line. -/
theorem midpoint_le_and_exists_pos_of_dvd {m h : ℕ} (hm : 2 * h + 1 = m) {z : ℤ}
    (hdvd : (m : ℤ) ∣ (z - (h : ℤ))) :
    h ≤ z.natAbs ∧ (0 < z → ∃ k : ℕ, 0 < k ∧ 1 + ((z : ℝ) - (h : ℝ)) / (m : ℝ) = (k : ℝ)) := by
  obtain ⟨q, hq⟩ := hdvd
  have hz : z = (h : ℤ) + (m : ℤ) * q := by linarith
  constructor
  · rcases le_or_gt (0 : ℤ) q with hq0 | hq0
    · have : (h : ℤ) ≤ z := by nlinarith
      omega
    · have hq1 : q ≤ -1 := by omega
      have : z ≤ -(h : ℤ) - 1 := by nlinarith
      omega
  · intro hzpos
    have hq0 : 0 ≤ q := by
      by_contra hlt; push Not at hlt
      have hq1 : q ≤ -1 := by omega
      have : z ≤ -(h : ℤ) - 1 := by nlinarith
      omega
    refine ⟨1 + q.toNat, by omega, ?_⟩
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hq_eq : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq0
    have hz_real : (z : ℝ) - (h : ℝ) = (m : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hz_real, mul_div_cancel_left₀ _ hm_pos.ne', Nat.cast_add, Nat.cast_one, hq_eq]

variable {d : ℕ} {K : Site d → ℝ}

/-- Bounds on the single-step scale needed by the geometric and sign tests. -/
structure StepScale (E : KernelExpansion d K) (C : ℝ) : Prop where
  /-- The logarithmic error at a unit displacement is at most `C / n`. -/
  log_le : 4 * (d + 20 * E.scale) ≤ C
  /-- The displacement estimate applies beyond this scale. -/
  threshold : 640 * E.scale ^ 3 * (d + 20 * E.scale) + 1 ≤ C
  /-- The scale absorbs the coefficient in the lower bound for a relative change. -/
  lower : 1280 * E.scale ^ 3 ≤ C

/-- The mixed estimate at two signed unit steps, with the same constants throughout a placement. -/
def MixedBound (E : KernelExpansion d K) (C cW CW : ℝ) : Prop :=
  ∀ (k l : Fin d) (ε δ : ℤˣ) (y : Site d), C ≤ supNorm y →
    let η : ℝ := max |K (y + ε • step k) / K y - 1| |K (y - δ • step l) / K y - 1|
    let h : ℝ :=
      (K y + K (y + ε • step k - δ • step l) - K (y + ε • step k) - K (y - δ • step l)) / K y
    let H := iteratedFDeriv ℝ 2 E.norm (siteVec y) ![siteVec (ε • step k), siteVec (δ • step l)]
    η ≤ 1 / C → |h - H| ≤ C * η ^ 2 ∧ (k ≠ l → |h| ≤ C * η ^ 2) ∧
      (k = l → cW ≤ supNorm y * iteratedFDeriv ℝ 2 E.norm (siteVec y)
          ![Pi.single k 1, Pi.single k 1] ∧
        supNorm y * iteratedFDeriv ℝ 2 E.norm (siteVec y) ![Pi.single k 1, Pi.single k 1] ≤ CW)

/-- The transverse estimate at every site in the logarithmic neighborhood of the probe. -/
def TransverseBound (E : KernelExpansion d K) (B C : ℝ) : Prop :=
  ∀ (k : Fin d) (ε : ℤˣ) (Y V : Site d), C ≤ supNorm Y →
    |(Y k : ℝ)| ≤ B * (supNorm Y : ℝ) ^ (1 / 4 : ℝ) →
    (supNorm V : ℝ) ≤ B * (1 + Real.log (supNorm Y)) →
    |K (Y - V + ε • step k) / K (Y - V) - 1 +
        iteratedFDeriv ℝ 2 E.norm (siteVec Y) ![Pi.single k 1, Pi.single k 1] *
          (((ε : ℤ) : ℝ) * ((Y - V) k : ℤ) + 1 / 2)| ≤
      C * (1 + supNorm V) ^ 2 / (supNorm Y : ℝ) ^ (3 / 2 : ℝ)

/-- Logarithmic change in a factor of the reward product, measured in units of the sign margin. -/
theorem StepScale.abs_log_reward_le {E : KernelExpansion d K} {C : ℝ} (hC : StepScale E C)
    {N : ℕ} {L : ℝ} (hN : C ≤ (N : ℝ)) (hL : C / (N : ℝ) ≤ L)
    (k : Fin d) (δ : ℤˣ) {x : Site d} (hx : (N : ℝ) ≤ supNorm x) :
    |Real.log (K (x - δ • step k) / K x) -
      fderiv ℝ E.norm (siteVec x) (((δ : ℤ) : ℝ) • Pi.single k 1)| ≤ L := by
  have hC' := hC.log_le
  have hE := E.one_le_scale
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn : 10 * E.scale ≤ (supNorm x : ℝ) := by linarith
  have h₁ := E.abs_log_div_sub_fderiv_le (X := δ • step k) hn (by
    rw [supNorm_unit_smul_step, Nat.cast_one]; linarith)
  rw [siteVec_unit_smul_step, supNorm_unit_smul_step, Nat.cast_one] at h₁
  refine h₁.trans (le_trans ?_ hL)
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) hx

/-- A sup-norm decay bound with the axial rate appearing in the sign test. -/
theorem kernel_le_decay_exp (hd : 0 < d) (E : KernelExpansion d K) (x : Site d) :
    K x ≤ E.decayConst * Real.exp (-E.norm (Pi.single ⟨0, hd⟩ 1) * (supNorm x : ℝ)) := by
  refine (E.le_exp_neg_norm x).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.decayConst_pos.le
  rw [neg_mul]
  have h := E.mul_norm_le_norm ⟨0, hd⟩ (siteVec x)
  rw [norm_siteVec] at h
  exact neg_le_neg h

/-- The normalized numerator at a mark, when the first anchor is the origin. -/
theorem eval_mark_ratio (E : KernelExpansion d K) {x : ℕ → Site d} {Y e V : Site d}
    {i : ℕ} {h : ℝ} (hA : x 0 = 0) (hY : x 2 = Y) (hZ : x 3 = Y + e) (hX : x (4 + i) = V)
    (hs : sPoly.eval (pairReadingK K x) = K Y * h) :
    (wPoly i).eval (pairReadingK K x) / sPoly.eval (pairReadingK K x) =
      (K (Y - V + e) - K (Y - V) - K (Y + e) + K Y) / (K Y * h) := by
  rw [eval_wPoly, hs]
  have hv : V - (Y + e) = -(Y - V + e) := by abel
  simp only [pairReadingK, hA, hY, hZ, hX, sub_zero, hv, ← neg_sub Y V, E.kernel_neg]

end Percolation.Lattice.MixedRuler
