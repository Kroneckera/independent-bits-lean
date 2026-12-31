/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.BandLevels
public import PosetLaws.Laws.DoubleDiamond.Masses

/-!
# Two bands of the double diamond as a pair of positive functionals

For an increasing map of independent bits into the double diamond let `Λ i φ` be the integral of `φ`
over the levels of the band `i` (`Laws/BandLevels`). `IsBandPair ν Λ` collects what the proof of the
opposite-band inequality uses of these two functionals: they are positive on the functions on
`[0, 1]`, they give the masses of the points of their bands, the bottom and the top pay for bad
separation, and Harris' inequality holds for one decreasing function of the levels of each band.
Every law of an increasing map of independent bits has a band pair (`exists_isBandPair`).

With the ends `a`, `1 - b` of a band, the two prices, weighted by `1 - θ` and `θ`, lie above
`1 - a - b` times the tent with its top at `θ` (`tentGap_nonneg`). So the *defect*, which is the
weighted sum of what the bottom and the top can pay, minus `1 - a - b` times the integral of the
tent, is nonnegative for every `θ` in `[0, 1]` (`IsBandPair.defect_nonneg`).

See `GUIDE.md` §4.7.
-/

@[expose] public section

namespace PosetLaws.DoubleDiamond

open Finset BernoulliCube PosetLaws.Laws

/-! ### Tents and steps -/

/-- The tent on `[0, 1]` with its zeros at `0` and `1` and its top at `θ`. -/
noncomputable def tent (θ t : ℝ) : ℝ := min (θ * (1 - t)) ((1 - θ) * t)

/-- The two prices of a band with the ends `a` and `1 - b`, weighted by `1 - θ` and `θ`, minus
`1 - a - b` times the tent with the top at `θ`. -/
noncomputable def tentGap (a b θ t : ℝ) : ℝ :=
  (1 - θ) * (t * max (1 - b - t) 0) + θ * ((1 - t) * max (t - a) 0) - (1 - a - b) * tent θ t

/-- The function that is `1` below `θ` and `0` from `θ` on. -/
noncomputable def step (θ t : ℝ) : ℝ := if t < θ then 1 else 0

/-- A step is decreasing. -/
theorem antitone_step (θ : ℝ) : Antitone (step θ) := by
  intro s t hst
  unfold step
  split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

/-- A step has values in `[0, 1]`. -/
theorem step_mem_Icc (θ t : ℝ) : step θ t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold step
  split_ifs <;> simp

/-- The tent is linear on the left of its top. -/
theorem tent_of_le {θ t : ℝ} (h : t ≤ θ) : tent θ t = (1 - θ) * t :=
  min_eq_right (by linarith)

/-- The tent is linear on the right of its top. -/
theorem tent_of_ge {θ t : ℝ} (h : θ ≤ t) : tent θ t = θ * (1 - t) :=
  min_eq_left (by linarith)

/-- The tent as the difference of a linear function and a positive part. -/
theorem tent_eq (θ t : ℝ) : tent θ t = θ * (1 - t) - max (θ - t) 0 := by
  rw [tent, ← min_sub_sub_left, min_comm]
  congr 1 <;> ring

/-- A step times the variable, by a positive part. -/
theorem mul_step_eq (θ t : ℝ) : t * step θ t = θ * step θ t - max (θ - t) 0 := by
  unfold step
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    ring

/-- **The tent under the prices.** The weighted prices lie above the tent. -/
theorem tentGap_nonneg {a b θ t : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ tentGap a b θ t := by
  have h1 : tent θ t ≤ θ * (1 - t) := min_le_left _ _
  have h2 : tent θ t ≤ (1 - θ) * t := min_le_right _ _
  have h3 : 0 ≤ tent θ t :=
    le_min (mul_nonneg hθ.1 (sub_nonneg.2 ht.2)) (mul_nonneg (sub_nonneg.2 hθ.2) ht.1)
  have h4 := mul_le_mul_of_nonneg_right h2 (le_max_right (1 - b - t) 0)
  have h5 := mul_le_mul_of_nonneg_right h1 (le_max_right (t - a) 0)
  have h6 := mul_le_mul_of_nonneg_left
    (add_le_add (le_max_left (1 - b - t) 0) (le_max_left (t - a) 0)) h3
  unfold tentGap
  linarith

/-! ### Band pairs -/

/-- Two positive functionals on the functions on `[0, 1]` with the properties of the integrals over
the levels of the two bands of an increasing map with the law `ν`. -/
structure IsBandPair (ν : DoubleDiamond → ℝ) (Λ : Bool → (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop where
  /-- `ν` is a probability vector. -/
  mem_simplex : ν ∈ simplex DoubleDiamond
  /-- The functionals are positive. -/
  nonneg (i : Bool) {φ : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ t) : 0 ≤ Λ i φ
  /-- The integral of the levels is the mass of the lower point. -/
  map_id (i : Bool) : Λ i (fun t => t) = ν (.lower i)
  /-- The integral of one minus the levels is the mass of the upper point. -/
  map_one_sub (i : Bool) : Λ i (fun t => 1 - t) = ν (.upper i)
  /-- The bottom pays for bad separation. -/
  price_bot (i : Bool) :
    Λ i (fun t => t * max (1 - upperEnd ν i - t) 0) ≤ upperEnd ν i * ν .bot
  /-- The top pays for bad separation. -/
  price_top (i : Bool) :
    Λ i (fun t => (1 - t) * max (t - lowerEnd ν i) 0) ≤ lowerEnd ν i * ν .top
  /-- Harris' inequality for the levels of both bands. -/
  cut (i : Bool) {φ ψ : ℝ → ℝ} (hφ : Antitone φ) (hψ : Antitone ψ)
    (hφ01 : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1) (hψ01 : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) :
    (lowerEnd ν (!i) + Λ i φ) * (lowerEnd ν i + Λ (!i) ψ) ≤
      ν .bot + Λ i (fun t => t * φ t) + Λ (!i) fun t => t * ψ t

/-- The defect of the band `i` at `θ`: what the bottom and the top can pay, weighted by `1 - θ` and
`θ`, minus the integral of the tent with the top at `θ`. -/
noncomputable def defect (ν : DoubleDiamond → ℝ) (Λ : Bool → (ℝ → ℝ) →ₗ[ℝ] ℝ) (i : Bool)
    (θ : ℝ) : ℝ :=
  (1 - θ) * (upperEnd ν i * ν .bot) + θ * (lowerEnd ν i * ν .top) -
    (1 - lowerEnd ν i - upperEnd ν i) * Λ i (tent θ)

/-! ### The band pair of a law of an increasing map -/

/-- The integrals over the levels of the two bands form a band pair. -/
theorem isBandPair_bandInt {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    {f : (ι → Bool) → DoubleDiamond} (hp : FullSupport p) (hf : Monotone f) :
    IsBandPair (readingLaw p f) (bandInt p f) := by
  have hprob : ∀ A : Finset DoubleDiamond, bernProb p (f ⁻¹' A) = ∑ v ∈ A, readingLaw p f v :=
    fun A => (sum_readingLaw_mem p f A).symm
  have hone : ∀ v, bernProb p (f ⁻¹' {v}) = readingLaw p f v := fun v => by
    rw [← coe_singleton, hprob, sum_singleton]
  have hpair : ∀ i, bernProb p (f ⁻¹' {.bot, .lower i}) = lowerEnd (readingLaw p f) i := fun i => by
    rw [← coe_pair, hprob, sum_pair (by simp), lowerEnd]
  have hup : ∀ x : DoubleDiamond, IsUpperSet ((univ.filter (x ≤ ·) : Finset DoubleDiamond) :
      Set DoubleDiamond) := fun x a b hab ha => by
    simpa using (show x ≤ a by simpa using ha).trans hab
  refine ⟨⟨readingLaw_nonneg hp.isBias f, sum_readingLaw_eq_one p f⟩, bandInt_nonneg hp hf,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i φ ψ hφ hψ hφ01 hψ01 => ?_⟩
  · simpa only [mul_one] using! (bernExp_lower_eq_bandInt hp hf i fun _ => 1).symm
  · simpa only [mul_one] using! (bernExp_upper_eq_bandInt hp hf i fun _ => 1).symm
  · have h := bandInt_price_bot (i := i) hp hf (hup (.upper i)) (by simp [le_iff, rank])
      (by simp [le_iff, rank])
    rwa [hone, hprob, sum_upper_le] at h
  · have h := bandInt_price_top (i := i) hp hf (hup (.lower !i)) (by simp [le_iff, rank])
      (by simp [le_iff, rank])
    have hc : 1 - bernProb p (f ⁻¹' (univ.filter (.lower (!i) ≤ ·) : Finset DoubleDiamond)) =
        lowerEnd (readingLaw p f) i := by
      have h1 := sum_masses (sum_readingLaw_eq_one p f) i
      rw [hprob, sum_lower_le, lowerEnd]
      cases i <;> simp only [Bool.not_false, Bool.not_true] at h1 ⊢ <;> linarith
    rwa [hc, hone] at h
  · have h := bandInt_cut hp hf i hφ hψ hφ01 hψ01
    rwa [hpair, hpair, hone] at h

/-- Every law of an increasing map of independent bits has a band pair. -/
theorem exists_isBandPair {ν : DoubleDiamond → ℝ} (hν : ν ∈ finiteImageLaws DoubleDiamond) :
    ∃ Λ, IsBandPair ν Λ := by
  obtain ⟨n, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  exact ⟨_, isBandPair_bandInt hp hf⟩

/-! ### Consequences -/

namespace IsBandPair

variable {ν : DoubleDiamond → ℝ} {Λ : Bool → (ℝ → ℝ) →ₗ[ℝ] ℝ} (h : IsBandPair ν Λ)
include h

/-- The functionals are increasing. -/
theorem mono (i : Bool) {φ ψ : ℝ → ℝ} (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ ψ t) :
    Λ i φ ≤ Λ i ψ := by
  have := h.nonneg i (φ := ψ - φ) fun t ht => sub_nonneg.2 (hφ t ht)
  rwa [map_sub, sub_nonneg] at this

/-- The integral of `1` is the mass of the band. -/
theorem map_one (i : Bool) : Λ i 1 = bandMass ν i := by
  rw [bandMass, ← h.map_id, ← h.map_one_sub, ← map_add]
  congr 1
  ext t
  simp

/-- The integral of a function with values in `[0, 1]`. -/
theorem map_mem_Icc (i : Bool) {ψ : ℝ → ℝ} (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) :
    Λ i ψ ∈ Set.Icc 0 (bandMass ν i) :=
  ⟨h.nonneg i fun t _ => (hψ t).1, h.map_one i ▸ h.mono i fun t _ => (hψ t).2⟩

/-- The ends of a band are nonnegative. -/
theorem ends_nonneg (i : Bool) : 0 ≤ lowerEnd ν i ∧ 0 ≤ upperEnd ν i :=
  ⟨add_nonneg (h.mem_simplex.1 _) (h.mem_simplex.1 _),
    add_nonneg (h.mem_simplex.1 _) (h.mem_simplex.1 _)⟩

/-- The mass of a band is nonnegative. -/
theorem bandMass_nonneg (i : Bool) : 0 ≤ bandMass ν i :=
  add_nonneg (h.mem_simplex.1 _) (h.mem_simplex.1 _)

omit h in
/-- The defect is the integral of the gap between the prices and the tent, and what the bottom and
the top do not spend. -/
theorem defect_eq (i : Bool) (θ : ℝ) :
    defect ν Λ i θ = Λ i (tentGap (lowerEnd ν i) (upperEnd ν i) θ) +
      (1 - θ) * (upperEnd ν i * ν .bot - Λ i fun t => t * max (1 - upperEnd ν i - t) 0) +
      θ * (lowerEnd ν i * ν .top - Λ i fun t => (1 - t) * max (t - lowerEnd ν i) 0) := by
  have e : tentGap (lowerEnd ν i) (upperEnd ν i) θ =
      (1 - θ) • (fun t => t * max (1 - upperEnd ν i - t) 0) +
        θ • (fun t => (1 - t) * max (t - lowerEnd ν i) 0) -
          (1 - lowerEnd ν i - upperEnd ν i) • tent θ := rfl
  simp only [e, map_sub, map_add, map_smul, smul_eq_mul, defect]
  ring

/-- The integral of the gap between the prices and the tent is at most the defect. -/
theorem map_tentGap_le_defect (i : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Λ i (tentGap (lowerEnd ν i) (upperEnd ν i) θ) ≤ defect ν Λ i θ := by
  rw [defect_eq, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 (h.price_bot i)))
    (mul_nonneg hθ.1 (sub_nonneg.2 (h.price_top i))))

/-- The defect is nonnegative. -/
theorem defect_nonneg (i : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ defect ν Λ i θ :=
  (h.nonneg i fun _ ht => tentGap_nonneg hθ ht).trans (h.map_tentGap_le_defect i hθ)

/-- The lower end of the other band and the integral over the band `i` of a function with values in
`[0, 1]` add up to a point between the ends of the other band. -/
theorem lowerEnd_add_mem_Icc (i : Bool) {ψ : ℝ → ℝ} (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) :
    lowerEnd ν (!i) + Λ i ψ ∈ Set.Icc (lowerEnd ν (!i)) (1 - upperEnd ν (!i)) := by
  have h1 := one_sub_lowerEnd_sub_upperEnd h.mem_simplex.2 (!i)
  have h2 := h.map_mem_Icc i hψ
  rw [Bool.not_not] at h1
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

end IsBandPair

end PosetLaws.DoubleDiamond
