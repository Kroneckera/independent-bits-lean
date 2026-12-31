/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.ComputeSamples
public import PosetLaws.Undecidability.Wildness.Loci
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import ComputableAnalysis.Computability.Real.ComputableContinuous

/-!
# The converse of the approximation statement

Statement 2 of the wildness readers has a converse (`ApproximationConverse`): if the ratios
`R_{e(k)}` along a computable sequence of addresses share the domain `O` and converge to `r`
uniformly on `O` at the rate `2^(-k)`, then `O` is effectively open and `r` is computable
continuous for every name of `O`.

`approximationConverse_of_computable` proves it for any excess `D` whose samples `D(q_e(y))` and
`D(2 q_e(y))` have computable Cauchy names at the rational points of `[0, 1]`, uniformly in `e`,
are Lipschitz in `y` with constants independent of `e`, and whose positive loci are effectively
open. A code for `R_e` on a name of `O` is then the quotient of the Lipschitz codes of the two
samples (the denominator is positive on every certified interval, which lies in `dom R_e`), and
the limit of these codes is computable continuous. `approximationConverse_capExcess` applies this
to the cap excess of a polynomial objective with `A_f(0) = 0`, whose samples are computable and
Lipschitz by `CapExcessData`, and `ReaderData.approximationConverse` to an objective with reader
data for the fixed table, whose positive loci are effectively open by statement 1.

Outline: GUIDE.md §11.11.
-/

@[expose] public section

open Set MvPolynomial

namespace PosetLaws.Undecidability.Wildness

/-- **The converse of statement 2**, for an excess `D` whose samples `D(q_e(y))` and
`D(2 q_e(y))` are computable at the rational points of `[0, 1]`, uniformly in `e`, and Lipschitz
in `y ∈ [0, 1]` with constants independent of `e`, and whose positive loci are effectively open:
the common domain of a computable sequence of ratios converging uniformly to `r` at the rate
`2^(-k)` is effectively open, and `r` is computable continuous for each of its names. -/
theorem approximationConverse_of_computable {D : ℝ → ℝ} {τ : ℝ}
    (hloci : ∀ e, EffectivelyOpenUnit (capRatioDom D τ e)) {g₁ g₂ : ℕ → ℚ → ℕ → ℚ}
    (hg₁ : Computable fun x : ℕ × ℚ × ℕ => g₁ x.1 x.2.1 x.2.2)
    (hg₁D : ∀ e (x : ℚ), (x : ℝ) ∈ Icc 0 1 → ∀ k,
      |(g₁ e x k : ℝ) - D (sampleCap τ e x)| ≤ ((2 : ℝ) ^ k)⁻¹)
    (hg₂ : Computable fun x : ℕ × ℚ × ℕ => g₂ x.1 x.2.1 x.2.2)
    (hg₂D : ∀ e (x : ℚ), (x : ℝ) ∈ Icc 0 1 → ∀ k,
      |(g₂ e x k : ℝ) - D (2 * sampleCap τ e x)| ≤ ((2 : ℝ) ^ k)⁻¹)
    {L₁ L₂ : ℕ} (hL₁ : ∀ e, LipschitzOnWith L₁ (fun y => D (sampleCap τ e y)) (Icc 0 1))
    (hL₂ : ∀ e, LipschitzOnWith L₂ (fun y => D (2 * sampleCap τ e y)) (Icc 0 1)) :
    ApproximationConverse D τ := by
  intro O r e hO he hdom hr
  refine ⟨hdom 0 ▸ hloci (e 0), fun cO hcO => ?_⟩
  obtain ⟨cN, hcN, hN⟩ := exists_computable_isComputableContinuousFor_of_lipschitz hcO
    (f := fun a y => D (2 * sampleCap τ a y)) hg₂ (fun a x hx k => hg₂D a x (hO hx) k)
    (L := fun _ _ => L₂) (Computable.const _) fun a _ hJ => (hL₂ a).mono (hJ.trans hO)
  obtain ⟨cD, hcD, hD⟩ := exists_computable_isComputableContinuousFor_of_lipschitz hcO
    (f := fun a y => D (sampleCap τ a y)) hg₁ (fun a x hx k => hg₁D a x (hO hx) k)
    (L := fun _ _ => L₁) (Computable.const _) fun a _ hJ => (hL₁ a).mono (hJ.trans hO)
  obtain ⟨d, hd, hdiv⟩ := IsComputableContinuousFor.exists_computable₂_div
  refine exists_isComputableContinuousFor_of_approx hcO
    (h := fun k => d (cN (e k)) (cD (e k))) (hd.comp (hcN.comp he) (hcD.comp he))
    (f := fun k => capRatio D τ (e k)) (fun k => ?_) fun k y hy => (hr k y hy).le
  refine hdiv cO _ _ _ _ (hN (e k)) (hD (e k)) fun J F hJF x hx => ?_
  have hxO : x ∈ O := hJF.subset hcO hx
  rw [← hdom k] at hxO
  exact hxO.2

/-- **The converse of statement 2 for the cap excess** of a quadratic objective with
`A_f(0) = 0`, given that its positive loci are effectively open. -/
theorem approximationConverse_capExcess {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ}
    (h0 : capMax (fun μ => aeval μ f) 0 = 0)
    (hloci : ∀ e, EffectivelyOpenUnit (capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ))) e)) :
    ApproximationConverse (capExcess f) (2 ^ (-(d + 2 : ℤ))) := by
  obtain ⟨B, hB⟩ := exists_capExcessData (by omega : 1 ≤ d + 15) h0
  have hτ : (((2 : ℚ) ^ (-(d + 2 : ℤ)) : ℚ) : ℝ) = 2 ^ (-(d + 2 : ℤ)) := by push_cast; rfl
  have hτpos : (0 : ℚ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hτ1 : (2 : ℚ) ^ (-(d + 2 : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hτpos' : (0 : ℝ) < 2 ^ (-(d + 2 : ℤ)) := by positivity
  have hτ1' : (2 : ℝ) ^ (-(d + 2 : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  obtain ⟨q₁, hq₁, hq₁n⟩ :=
    hB.computableRealOn_capExcess_sampleCap (κ := 1) one_pos one_le_two hτpos hτ1
  obtain ⟨q₂, hq₂, hq₂n⟩ :=
    hB.computableRealOn_capExcess_sampleCap (κ := 2) two_pos le_rfl hτpos hτ1
  have hp : Computable fun x : ℕ × ℚ × ℕ => (x.1, x.2.1) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  refine approximationConverse_of_computable hloci (g₁ := fun e x k => q₁ (e, x) k)
    (g₂ := fun e x k => q₂ (e, x) k) (hq₁.comp hp (Computable.snd.comp Computable.snd))
    (fun e x hx k => ?_) (hq₂.comp hp (Computable.snd.comp Computable.snd))
    (fun e x hx k => ?_)
    (fun e => by
      simpa only [one_mul] using
        hB.lipschitzOnWith_capExcess_sampleCap one_pos one_le_two hτpos' hτ1' e)
    (fun e => hB.lipschitzOnWith_capExcess_sampleCap two_pos le_rfl hτpos' hτ1' e)
  · have h := hq₁n (e, x) hx k
    dsimp only at h
    rwa [Rat.cast_one, one_mul, hτ] at h
  · have h := hq₂n (e, x) hx k
    dsimp only at h
    rwa [Rat.cast_ofNat, hτ] at h

/-- **The converse of statement 2**, for an objective with reader data for the fixed table. -/
theorem ReaderData.approximationConverse {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ}
    {c ξ : ℚ} {C K : ℝ} {S : ℕ → Record → ℕ} (hR : ReaderData fixedTable d f c ξ C K S) :
    ApproximationConverse (capExcess f) (2 ^ (-(d + 2 : ℤ))) :=
  let ⟨g, _, hg⟩ := hR.positiveLoci.2.1
  approximationConverse_capExcess hR.capMax_zero fun e => ⟨g e, hg e⟩

end PosetLaws.Undecidability.Wildness
