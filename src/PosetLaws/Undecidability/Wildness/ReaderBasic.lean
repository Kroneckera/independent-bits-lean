/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.ReaderData
public import PosetLaws.Undecidability.Wildness.Records
public import PosetLaws.Undecidability.Wildness.Statements
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import PosetLaws.Tools.Analysis.MvPolynomial
public import PosetLaws.Undecidability.FourPortPrice.Basic

/-!
# The excess at the samples, and statement 0

From what the readers know about an objective (`ReaderData`), with the heights
`R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴` (`readerHeight`): the excess `D` vanishes at `0`; at the cap
`2^l q_e(y)` it is at most `0` when no record of the table at the address `e` is active at `y`,
at least the lower bound `c Λ² min(ξ, γ_ρ(y)/R)^M` of every active record `ρ`, and at most the
upper bound `c (1 + C/R) Λ² (γ_ρ(y)/R)^M` when `ρ` is the only record at `e`; so it is positive
exactly when some record at `e` is active at `y`. Statement 0 (`BaselineFlat`) follows:
`D ≥ 0` on `[0, τ]`, `D(δ) ≤ K 2^(-τ/δ)` on `(0, τ]`, `D(δ) = o(δ^k)` as `δ → 0⁺` for every `k`
(as `2^(-τ/δ) = o(δ^k)`), and `D(q_e(y)) > 0 ⟺ D(2 q_e(y)) > 0`.

Outline: GUIDE.md §11.9.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set Filter Asymptotics MvPolynomial FourPortPrice
open scoped Topology

/-- The height `R_{e,ρ} = [N_e b (2 S_{e,ρ} + 1)]⁴` of the record `ρ` at the address `e` for the
witness sums `S`. -/
def readerHeight (S : ℕ → Record → ℕ) (e : ℕ) (ρ : Record) : ℕ :=
  (addrScale e * ρ.b * (2 * S e ρ + 1)) ^ 4

/-- The product `N_e b` is positive. -/
theorem addrScale_mul_pos (e : ℕ) (ρ : Record) : 0 < addrScale e * ρ.b :=
  Nat.mul_pos (addrScale_pos e) (ρ.label_pos 0)

/-- The height is positive. -/
theorem readerHeight_pos (S : ℕ → Record → ℕ) (e : ℕ) (ρ : Record) :
    0 < readerHeight S e ρ := by
  unfold readerHeight
  exact pow_pos (Nat.mul_pos (addrScale_mul_pos e ρ) (by omega)) 4

variable {T : Set (ℕ × Record)} {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ} {c ξ : ℚ}
  {C K : ℝ} {S : ℕ → Record → ℕ}

namespace ReaderData

/-- `D(δ) = A_f(δ) - δ`, as `A_f(0) = 0`. -/
theorem capExcess_eq (hR : ReaderData T d f c ξ C K S) (δ : ℝ) :
    capExcess f δ = capMax (fun μ => aeval μ f) δ - δ := by
  unfold capExcess
  rw [hR.capMax_zero, sub_zero]

/-- `D(0) = 0`. -/
theorem capExcess_zero (hR : ReaderData T d f c ξ C K S) : capExcess f 0 = 0 := by
  rw [capExcess_eq hR, hR.capMax_zero, sub_zero]

/-- At a cap where no record is active, `D ≤ 0`. -/
theorem capExcess_le_zero (hR : ReaderData T d f c ξ C K S) (e : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) (h : ∀ ρ, (e, ρ) ∈ T → ¬0 < ρ.ramp y) :
    capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) ≤ 0 := by
  have hτ : (0 : ℝ) < (2 : ℝ) ^ (-(d + 2 : ℤ)) := by positivity
  have hδ0 : 0 ≤ (2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y :=
    (two_pow_mul_sampleCap_mem_Ioc hτ e hy l).1.le
  have hcap : capMax (fun μ => MvPolynomial.aeval μ f)
      ((2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y) ≤
        (2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y := by
    apply capMax_le (by omega) hδ0
    intro μ hμ hμδ
    rcases hR.upper e y hy l μ hμ hμδ with h1 | ⟨ρ, hρ, hγ, -⟩
    · linarith
    · exact absurd hγ (h ρ hρ)
  rw [capExcess_eq hR]
  linarith

/-- The lower bound of an active record bounds `D` from below. -/
theorem le_capExcess_of_active (hR : ReaderData T d f c ξ C K S) (e : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) {ρ : Record} (hρ : (e, ρ) ∈ T) (hγ : 0 < ρ.ramp y) :
    c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
        min (ξ : ℝ) (ρ.ramp y / readerHeight S e ρ) ^ priceExp ≤
      capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) := by
  obtain ⟨μ, hμ, hμtop, hlow⟩ := hR.lower e y hy l ρ hρ hγ
  have hF : ContinuousOn (fun μ => MvPolynomial.aeval μ f)
      (closure (finiteImageLaws (Cube (d + 15)))) :=
    (MvPolynomial.continuous_aeval f).continuousOn
  have hle : MvPolynomial.aeval μ f ≤ capMax (fun μ => MvPolynomial.aeval μ f)
      ((2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y) :=
    le_capMax hF (subset_closure hμ) hμtop.le
  rw [capExcess_eq hR]
  unfold readerHeight
  linarith

/-- When `ρ` is the only record at `e`, its upper bound bounds `D` from above. -/
theorem capExcess_le_of_unique (hR : ReaderData T d f c ξ C K S) (e : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) {ρ : Record}
    (huniq : ∀ ρ', (e, ρ') ∈ T → ρ' = ρ) :
    capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) ≤
      c * (1 + C / readerHeight S e ρ) * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
        (ρ.ramp y / readerHeight S e ρ) ^ priceExp := by
  have hτ : (0 : ℝ) < (2 : ℝ) ^ (-(d + 2 : ℤ)) := by positivity
  have hδ0 : 0 ≤ (2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y :=
    (two_pow_mul_sampleCap_mem_Ioc hτ e hy l).1.le
  have hRpos : (0 : ℝ) < (readerHeight S e ρ : ℝ) := by exact_mod_cast readerHeight_pos S e ρ
  have hc : (0 : ℝ) ≤ c := by exact_mod_cast hR.pos.le
  have hC : (0 : ℝ) ≤ C := by linarith [hR.one_le_C]
  have hγ0 : 0 ≤ ρ.ramp y := tent_nonneg _
  have hrat : 0 ≤ ρ.ramp y / (readerHeight S e ρ : ℝ) := div_nonneg hγ0 hRpos.le
  have hRHS : 0 ≤ c * (1 + C / readerHeight S e ρ) *
      ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
      (ρ.ramp y / readerHeight S e ρ) ^ priceExp := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hc ?_) (by positivity)) (pow_nonneg hrat _)
    exact add_nonneg zero_le_one (div_nonneg hC hRpos.le)
  have hcap : capMax (fun μ => MvPolynomial.aeval μ f)
      ((2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y) ≤
        (2 : ℝ) ^ (l : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y +
          c * (1 + C / readerHeight S e ρ) * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
            (ρ.ramp y / readerHeight S e ρ) ^ priceExp := by
    apply capMax_le (by omega) hδ0
    intro μ hμ hμδ
    rcases hR.upper e y hy l μ hμ hμδ with h1 | ⟨ρ', hρ', hγ', hle⟩
    · linarith
    · have hρeq := huniq ρ' hρ'
      subst hρeq
      unfold readerHeight
      linarith
  rw [capExcess_eq hR]
  linarith

/-- `D(2^l q_e(y)) > 0` exactly when some record at `e` is active at `y`. -/
theorem capExcess_pos_iff_active (hR : ReaderData T d f c ξ C K S) (e : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (l : Fin 2) :
    0 < capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) ↔
      ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y := by
  constructor
  · intro hpos
    by_contra hne
    have h : ∀ ρ, (e, ρ) ∈ T → ¬0 < ρ.ramp y := fun ρ hρ hγ => hne ⟨ρ, hρ, hγ⟩
    linarith [hR.capExcess_le_zero e hy l h]
  · rintro ⟨ρ, hρ, hγ⟩
    have hRpos : (0 : ℝ) < (readerHeight S e ρ : ℝ) := by
      exact_mod_cast readerHeight_pos S e ρ
    have hc : (0 : ℝ) < c := by exact_mod_cast hR.pos
    have hξ : (0 : ℝ) < ξ := by exact_mod_cast hR.xi_pos
    have hN : (0 : ℝ) < ((addrScale e * ρ.label l : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (addrScale_pos e) (ρ.label_pos l)
    have hL : 0 < c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 *
        min (ξ : ℝ) (ρ.ramp y / readerHeight S e ρ) ^ priceExp :=
      mul_pos (mul_pos hc (pow_pos hN 2))
        (pow_pos (lt_min hξ (div_pos hγ hRpos)) _)
    exact lt_of_lt_of_le hL (hR.le_capExcess_of_active e hy l hρ hγ)

end ReaderData

/-- `2^(-τ/δ) = o(δ^k)` as `δ → 0⁺`, for `τ > 0`. -/
theorem isLittleO_two_rpow_neg_div {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (fun δ : ℝ => (2 : ℝ) ^ (-τ / δ)) =o[𝓝[>] 0] fun δ => δ ^ k := by
  have hb : 0 < τ * Real.log 2 := mul_pos hτ (Real.log_pos one_lt_two)
  have h1 : (fun x : ℝ => Real.exp (-(τ * Real.log 2) * x)) =o[atTop] fun x : ℝ => x ^ (-(k : ℝ)) :=
    isLittleO_exp_neg_mul_rpow_atTop hb _
  have h2 := h1.comp_tendsto tendsto_inv_nhdsGT_zero
  refine h2.congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    ring
  · filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    simp only [Function.comp_apply]
    rw [Real.rpow_neg (inv_nonneg.2 hδ'.le), Real.rpow_natCast, inv_pow, inv_inv]

/-- **Statement 0**: baseline and flatness. -/
theorem ReaderData.baselineFlat (hR : ReaderData T d f c ξ C K S) :
    BaselineFlat (capExcess f) ((2 : ℝ) ^ (-(d + 2 : ℤ))) := by
  have hτ : (0 : ℝ) < (2 : ℝ) ^ (-(d + 2 : ℤ)) := by positivity
  refine ⟨?_, ⟨K, hR.excess_le⟩, ?_, ?_⟩
  · intro δ hδ
    rcases hδ.1.eq_or_lt with h0 | hpos
    · rw [← h0, hR.capExcess_zero]
    · exact hR.excess_nonneg δ ⟨hpos, hδ.2⟩
  · intro k
    have hbig : capExcess f =O[𝓝[>] 0] fun δ => (2 : ℝ) ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by
      refine IsBigO.of_bound |K| ?_
      filter_upwards [Ioo_mem_nhdsGT hτ] with δ hδ
      have hδ' : δ ∈ Ioc 0 ((2 : ℝ) ^ (-(d + 2 : ℤ))) := ⟨hδ.1, hδ.2.le⟩
      have hnn := hR.excess_nonneg δ hδ'
      have hg : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) ^ (-(d + 2 : ℤ)) / δ) := by positivity
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hg.le]
      exact (hR.excess_le δ hδ').trans (mul_le_mul_of_nonneg_right (le_abs_self K) hg.le)
    exact hbig.trans_isLittleO (isLittleO_two_rpow_neg_div hτ k)
  · intro e y hy
    have h0 := hR.capExcess_pos_iff_active e hy 0
    have h1 := hR.capExcess_pos_iff_active e hy 1
    have e0 : (2 : ℝ) ^ ((0 : Fin 2) : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y =
        sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y := by simp
    have e1 : (2 : ℝ) ^ ((1 : Fin 2) : ℕ) * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y =
        2 * sampleCap ((2 : ℝ) ^ (-(d + 2 : ℤ))) e y := by simp
    rw [e0] at h0
    rw [e1] at h1
    exact h0.trans h1.symm

end PosetLaws.Undecidability.Wildness
