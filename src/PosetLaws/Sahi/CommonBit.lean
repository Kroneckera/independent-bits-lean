/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Influence
public import PosetLaws.Sahi.Tilt

/-!
# Sahi's inequality if two functions have at most one bit in common

Let `f, g, h ≥ 0` be increasing functions of independent bits, any biases in `[0, 1]`. Suppose
that `g` reads only the bits in `S`, that `h` reads only the bits in `T`, and that `S ∩ T` has at
most one element. Nothing is asked of `f`. Statements in words:
* `E₃(f, g, h) ≥ 0` (`sahiThree_nonneg_of_subsingleton_inter`);
* if `S ∩ T ⊆ {j}` and `p` is the bias of bit `j`, then
  `E₃(f, g, h) ≥ p (1 - p)² E Dⱼf · E Dⱼg · E Dⱼh`, where `Dⱼ` is the difference that bit `j` makes
  and `E Dⱼ` is the influence (`mul_influence_le_sahiThree`).

The proof reveals the common bit. A product of two means contains it twice, and the mixed terms
have two lower bounds, one of which is always sufficient (`common_bit_algebra`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube Function PosetLaws.Laws

/-- **The algebra of one common bit.** The index `1` or `0` is the value of the common bit; `F`,
`G`, `H`, `U`, `V`, `T` are the means of `f`, `g`, `h`, `f g`, `f h`, `f g h` for this value; the
means of `g h` are `G₁ H₁` and `G₀ H₀`. -/
private theorem common_bit_algebra {p F₁ F₀ G₁ G₀ H₁ H₀ U₁ U₀ V₁ V₀ T₁ T₀ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hG0 : 0 ≤ G₀) (hH0 : 0 ≤ H₀) (hG : G₀ ≤ G₁) (hH : H₀ ≤ H₁) (hU : U₀ ≤ U₁)
    (hV : V₀ ≤ V₁) (h1 : U₁ * H₁ ≤ T₁) (h2 : V₁ * G₁ ≤ T₁) (h3 : U₀ * H₀ ≤ T₀) (h4 : V₀ * G₀ ≤ T₀)
    (h5 : U₀ * H₁ + V₀ * G₁ ≤ T₁ + T₀) (h6 : F₁ * G₁ ≤ U₁) (h7 : F₁ * H₁ ≤ V₁) :
    p * (1 - p) ^ 2 * ((F₁ - F₀) * (G₁ - G₀) * (H₁ - H₀)) ≤
      2 * (p * T₁ + (1 - p) * T₀) - (p * U₁ + (1 - p) * U₀) * (p * H₁ + (1 - p) * H₀) -
        (p * V₁ + (1 - p) * V₀) * (p * G₁ + (1 - p) * G₀) -
        (p * (G₁ * H₁) + (1 - p) * (G₀ * H₀)) * (p * F₁ + (1 - p) * F₀) +
        (p * F₁ + (1 - p) * F₀) * (p * G₁ + (1 - p) * G₀) * (p * H₁ + (1 - p) * H₀) := by
  -- the mixed terms
  have hM : F₁ * ((G₁ - G₀) * (H₁ - H₀)) ≤
      2 * T₁ + 2 * T₀ - U₁ * H₀ - U₀ * H₁ - V₁ * G₀ - V₀ * G₁ := by
    rcases le_or_gt (F₁ * ((G₁ - G₀) * (H₁ - H₀)))
      ((U₁ - U₀) * (H₁ - H₀) + (V₁ - V₀) * (G₁ - G₀)) with h | h
    · -- equal indices
      linarith
    · -- mixed indices
      have hu := mul_nonneg (sub_nonneg.2 hU) (sub_nonneg.2 hH)
      have hv := mul_nonneg (sub_nonneg.2 hV) (sub_nonneg.2 hG)
      have hpos : 0 < (G₁ - G₀) * (H₁ - H₀) := by
        refine (mul_nonneg (sub_nonneg.2 hG) (sub_nonneg.2 hH)).lt_of_ne' fun h0 => ?_
        rw [h0, mul_zero] at h
        linarith
      have hg : 0 < G₁ - G₀ := (sub_nonneg.2 hG).lt_of_ne' fun h0 => by
        rw [h0, zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hh : 0 < H₁ - H₀ := (pos_iff_pos_of_mul_pos hpos).1 hg
      have k1 : 0 ≤ F₁ * (H₁ - H₀) - (V₁ - V₀) :=
        (mul_nonneg_iff_of_pos_right hg).1 (by linarith)
      have k2 : 0 ≤ F₁ * (G₁ - G₀) - (U₁ - U₀) :=
        (mul_nonneg_iff_of_pos_right hh).1 (by linarith)
      have k3 := mul_nonneg k1 hG0
      have k4 := mul_nonneg k2 hH0
      have k5 := mul_le_mul_of_nonneg_right h6 hh.le
      have k6 := mul_le_mul_of_nonneg_right h7 hg.le
      linarith
  have hq0 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have m1 := mul_nonneg (mul_nonneg hp0 hq0) (sub_nonneg.2 hM)
  have m2 := mul_nonneg (mul_nonneg hp0 hp0) (add_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
  have m3 := mul_nonneg (mul_nonneg hq0 hq0) (add_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4))
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f g h : (ι → Bool) → ℝ}

/-- **One common bit.** Let `f, g, h ≥ 0` be increasing functions of independent bits, `g` of the
bits in `S` and `h` of the bits in `T`, with `S ∩ T ⊆ {j}`. Then
`E₃(f, g, h) ≥ p (1 - p)² E Dⱼf · E Dⱼg · E Dⱼh`, `p` the bias of the bit `j`. -/
theorem mul_influence_le_sahiThree (hp : IsBias p) (hf : Monotone f) (hg : Monotone g)
    (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) {S T : Set ι} (hS : DependsOn g S)
    (hT : DependsOn h T) {j : ι} (hj : S ∩ T ⊆ {j}) :
    p j * (1 - p j) ^ 2 * (influence p f j * influence p g j * influence p h j) ≤
      sahiThree (bernWeight p) f g h := by
  -- the functions for a fixed value of the bit `j`
  have hup : ∀ b, Monotone fun x : ι → Bool => update x j b := fun b x y hxy i => by
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simpa [hi] using hxy i
  have h01 : ∀ x : ι → Bool, update x j false ≤ update x j true := fun x i => by
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi]
  have hcov : ∀ {u v : (ι → Bool) → ℝ}, Monotone u → Monotone v → ∀ b,
      (bernExp p fun x => u (update x j b)) * (bernExp p fun x => v (update x j b)) ≤
        bernExp p fun x => (u * v) (update x j b) := fun hu hv b =>
    sub_nonneg.1 (bernCov_nonneg hp (hu.comp (hup b)) (hv.comp (hup b)))
  have hle : ∀ {u : (ι → Bool) → ℝ}, Monotone u →
      (bernExp p fun x => u (update x j false)) ≤ bernExp p fun x => u (update x j true) :=
    fun hu => bernExp_mono hp fun x => hu (h01 x)
  have hfg := hf.mul hg hf0 hg0
  have hfh := hf.mul hh hf0 hh0
  -- `g` and `h` are independent when the bit `j` is known
  have hind : ∀ b, (bernExp p fun x => (g * h) (update x j b)) =
      (bernExp p fun x => g (update x j b)) * bernExp p fun x => h (update x j b) := fun b => by
    have hdep : ∀ {u : (ι → Bool) → ℝ} {R : Set ι}, DependsOn u R →
        DependsOn (fun x => u (update x j b)) (R \ {j}) := fun hu x y hxy => hu fun i hi => by
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simpa [hij] using hxy i ⟨hi, hij⟩
    refine bernExp_mul_of_dependsOn p (Set.disjoint_left.2 fun i hi hi' => ?_) (hdep hS) (hdep hT)
    exact hi.2 (hj ⟨hi.1, hi'.1⟩)
  -- three functions with mixed values of the bit
  have hmix : (bernExp p fun x => (f * g) (update x j false)) *
        (bernExp p fun x => h (update x j true)) +
      (bernExp p fun x => (f * h) (update x j false)) *
        (bernExp p fun x => g (update x j true)) ≤
      (bernExp p fun x => (f * g * h) (update x j true)) +
        bernExp p fun x => (f * g * h) (update x j false) := by
    have k1 := sub_nonneg.1 (bernCov_nonneg hp (hfg.comp (hup false)) (hh.comp (hup true)))
    have k2 := sub_nonneg.1 (bernCov_nonneg hp (hfh.comp (hup false)) (hg.comp (hup true)))
    refine (add_le_add k1 k2).trans ?_
    rw [← bernExp_add, ← bernExp_add]
    refine bernExp_mono hp fun x => ?_
    have l1 := mul_nonneg (sub_nonneg.2 (hf (h01 x)))
      (mul_nonneg (hg0 (update x j true)) (hh0 (update x j true)))
    have l2 := mul_nonneg (hf0 (update x j false))
      (mul_nonneg (sub_nonneg.2 (hg (h01 x))) (sub_nonneg.2 (hh (h01 x))))
    simp only [Function.comp_apply, Pi.mul_apply]
    linarith
  have key := common_bit_algebra (F₀ := bernExp p fun x => f (update x j false)) (hp j).1 (hp j).2
    (bernExp_nonneg hp fun x => hg0 (update x j false))
    (bernExp_nonneg hp fun x => hh0 (update x j false)) (hle hg) (hle hh) (hle hfg) (hle hfh)
    (hcov hfg hh true) (by simpa only [mul_right_comm f h g] using hcov hfh hg true)
    (hcov hfg hh false) (by simpa only [mul_right_comm f h g] using hcov hfh hg false) hmix
    (hcov hf hg true) (hcov hf hh true)
  rw [influence_eq_sub, influence_eq_sub, influence_eq_sub]
  refine key.trans_eq ?_
  rw [← hind, ← hind]
  simp only [← bernExp_split p _ j]
  rfl

/-- **At most one common bit**: `E₃(f, g, h) ≥ 0` for increasing functions `f, g, h ≥ 0` of
independent bits if at most one bit is read both by `g` and by `h`. -/
theorem sahiThree_nonneg_of_subsingleton_inter (hp : IsBias p) (hf : Monotone f)
    (hg : Monotone g) (hh : Monotone h) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) {S T : Set ι}
    (hS : DependsOn g S) (hT : DependsOn h T) (hST : (S ∩ T).Subsingleton) :
    0 ≤ sahiThree (bernWeight p) f g h := by
  rcases hST.eq_empty_or_singleton with h0 | ⟨j, hj⟩
  · have hind : cov (bernWeight p) g h = 0 := sub_eq_zero.2
      (bernExp_mul_of_dependsOn p (Set.disjoint_iff_inter_eq_empty.2 h0) hS hT)
    rw [sahiThree_eq_cov_mul, hind, mul_zero, sub_zero]
    exact add_nonneg (bernCov_nonneg hp (hf.mul hg hf0 hg0) hh)
      (bernCov_nonneg hp (hf.mul hh hf0 hh0) hg)
  · refine le_trans ?_ (mul_influence_le_sahiThree hp hf hg hh hf0 hg0 hh0 hS hT hj.subset)
    have hq := sub_nonneg.2 (hp j).2
    have := (hp j).1
    have := influence_nonneg hp hf j
    have := influence_nonneg hp hg j
    have := influence_nonneg hp hh j
    positivity

end PosetLaws.Sahi
