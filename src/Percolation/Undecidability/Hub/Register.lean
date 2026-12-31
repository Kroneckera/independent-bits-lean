/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Percolation.Undecidability.Hub.Counting
public import Percolation.Undecidability.Hub.SlopeGamma
public import Percolation.Undecidability.Hub.StarPresentation

/-!
# The four-terminal register

Outline: `GUIDE.md` §10.5. Source: the hub undecidability theorem, statement `register` and proof
§§1–2, catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

**The register** (`register_closure_hubLaws`): with the explicit constants `K = 2 registerConst`
and `t₀ = 1 / 4`, every law of the closure of the hub laws of four terminals with the block
probabilities `t ^ |B| s ^ (|B| - 1)` and the covariance `8 t ^ 5 s ^ 3 (1 - s)`, up to relative
errors `e ≤ 1`, has `1 / s` within `K √(e + t) s ^ (-5)` of a natural number. **Witnesses**
(`exists_register_witness`): `k` equal stars with arm probabilities `t / k` satisfy the conditions
at `s = 1 / k` with `e = O(t)`, uniformly in `k`.

The proof for a family of stars with slopes `a = p / t`:

* the pair bound: `P_ij ≤ 4 t ^ 2` and `P_ij ≥ 1 - ∏_h (1 - p_i^h p_j^h)` give `M_ij ≤ 8`
  (`slopeMoment_pair_le_eight`), so the expansion of `Hub/Expansion` and `Hub/Covariance` holds
  with absolute constants;
* the moments: `M_B = s ^ (|B| - 1) + O(δ)` and the coefficient of the covariance is
  `8 s ^ 3 (1 - s) + O(δ)`, with `δ = e + t` (`abs_slopeMoment_sub_le`,
  `abs_registerCoeff_sub_le`), so `∑_z L_z = 4 s ^ 4 + O(δ)` (`abs_sum_slopeL_sub_le`);
* counting by a weighted variance (`Hub/Counting`, `exists_nat_abs_mul_pow_sub_le`): the number
  `k` of hubs with all slopes within `s / 2` of `s` satisfies `|k s ^ 4 - s ^ 3| = O(√δ / s)`;
* the closure: approximate the law by a hub law that satisfies the conditions with the relative
  error `e + t ≤ 3 / 2`.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### The pair bound -/

section PairBound

variable {T H : Type*} [Fintype T] [DecidableEq T] [Fintype H] [DecidableEq H]

/-- **Direct connections**: the terminals of `B` lie in one block when all arms of some star to
them are open. -/
theorem one_sub_prod_le_blockProb (p : H → T → ℝ) (hp : ∀ h i, p h i ∈ Set.Icc 0 1)
    (B : Finset T) : 1 - ∏ h, (1 - ∏ i ∈ B, p h i) ≤ blockProb (starFamilyLaw p) B := by
  classical
  -- the reading of the star `h`: all its arms to `B` are open
  let y : (H × T → Bool) → H → Bool := fun z h => decide (∀ i ∈ B, z (h, i) = true)
  have hy (h : H) : bernProb (fun e : H × T => p e.1 e.2) {z | y z h = true} = ∏ i ∈ B, p h i := by
    simpa [y] using bernProb_forall_mem (fun e : H × T => p e.1 e.2)
      (B.map (Function.Embedding.sectR h T))
  have hdep (h : H) : DependsOn (fun z => y z h) {e | e.1 = h} := fun z z' hz => by
    have hzz : ∀ i, z (h, i) = z' (h, i) := fun i => hz (h, i) rfl
    simp only [y, hzz]
  have hnone : bernProb (fun e : H × T => p e.1 e.2) {z | ∀ h ∈ univ, y z h = false} =
      ∏ h, (1 - ∏ i ∈ B, p h i) := by
    rw [← bernExp_ite_one]
    refine (bernExp_comp_of_dependsOn _ y (D := fun h => {e | e.1 = h})
      (fun h h' hne => Set.disjoint_left.2 fun e he he' => hne (he.symm.trans he')) hdep
      fun w => if ∀ h ∈ univ, w h = false then 1 else 0).trans ?_
    rw [bernExp_ite_one, bernProb_forall_mem_false]
    simp only [hy]
  have hsub : {z | ∀ h ∈ univ, y z h = false}ᶜ ⊆ {z | (Network.starFamily T H).termPartition
      Sum.inl z ∈ {π : Setoid T | ∀ a ∈ B, ∀ b ∈ B, π a b}} := fun z hz => by
    obtain ⟨h, -, hh⟩ := not_forall₂.1 hz
    have hB : ∀ i ∈ B, z (h, i) = true := by simpa [y] using hh
    simp only [Set.mem_ofPred_eq, Network.termPartition_starFamily]
    exact fun a ha b hb => (le_iSup (fun h' => Setoid.block {k : T | z (h', k) = true}) h)
      (Setoid.block_rel.2 (Or.inr ⟨hB a ha, hB b hb⟩))
  have hq : IsBias fun e : H × T => p e.1 e.2 := fun e => Set.mem_Icc.1 (hp e.1 e.2)
  calc 1 - ∏ h, (1 - ∏ i ∈ B, p h i)
      = bernProb (fun e : H × T => p e.1 e.2) {z | ∀ h ∈ univ, y z h = false}ᶜ := by
        rw [bernProb_compl, hnone]
    _ ≤ _ := bernProb_mono hq hsub
    _ = blockProb (starFamilyLaw p) B := by rw [blockProb_def, starFamilyLaw_def, lawProb_termLaw]

/-- **The pair bound** (source §1): if `P_ij ≤ 4 t ^ 2` with `t ≤ 1 / 4`, then the pair moment of
the slopes `a = p / t` is at most `8`. -/
theorem slopeMoment_pair_le_eight (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ 1 / 4) (hp : ∀ h i, t * a h i ≤ 1) {i j : T} (hij : i ≠ j)
    (hP : blockProb (starFamilyLaw fun h i => t * a h i) {i, j} ≤ 4 * t ^ 2) :
    slopeMoment a {i, j} ≤ 8 := by
  have hpos : 0 < t ^ 2 := by positivity
  have hp' : ∀ h k, t * a h k ∈ Set.Icc (0 : ℝ) 1 :=
    fun h k => ⟨mul_nonneg ht0.le (ha h k), hp h k⟩
  have h1 := one_sub_prod_le_blockProb (fun h k => t * a h k) hp' {i, j}
  simp only [prod_pair hij] at h1
  have h2 : ∑ h, t * a h i * (t * a h j) = t ^ 2 * slopeMoment a {i, j} := by
    rw [slopeMoment, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [Finset.prod_pair hij]; ring
  set X := ∑ h, t * a h i * (t * a h j) with hXdef
  have hx0 : ∀ h, 0 ≤ t * a h i * (t * a h j) := fun h =>
    mul_nonneg (mul_nonneg ht0.le (ha h i)) (mul_nonneg ht0.le (ha h j))
  have hx1 : ∀ h, t * a h i * (t * a h j) ≤ 1 := fun h =>
    (mul_le_mul_of_nonneg_right (hp h i) (mul_nonneg ht0.le (ha h j))).trans
      (by rw [one_mul]; exact hp h j)
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => hx0 h
  have hexp : Real.exp (-X) = ∏ h, Real.exp (-(t * a h i * (t * a h j))) := by
    rw [hXdef, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hprod : ∏ h, (1 - t * a h i * (t * a h j)) ≤ Real.exp (-X) := by
    rw [hexp]
    exact Finset.prod_le_prod₀ (fun h _ => sub_nonneg.2 (hx1 h))
      fun h _ => Real.one_sub_le_exp_neg _
  -- `1 - 4 t ^ 2 ≤ e^{-X}` and `1 + X ≤ e^X` give `(1 - 4 t ^ 2) (1 + X) ≤ 1`
  have hlow : 1 - 4 * t ^ 2 ≤ Real.exp (-X) := by linarith only [h1.trans hP, hprod]
  have hmul : (1 - 4 * t ^ 2) * (1 + X) ≤ 1 :=
    calc (1 - 4 * t ^ 2) * (1 + X) ≤ Real.exp (-X) * Real.exp X :=
          mul_le_mul hlow (by linarith only [Real.add_one_le_exp X]) (by linarith only [hX0])
            (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hXle : X * (1 - 4 * t ^ 2) ≤ 4 * t ^ 2 := by
    have e1 : (1 - 4 * t ^ 2) * (1 + X) = X * (1 - 4 * t ^ 2) + (1 - 4 * t ^ 2) := by ring
    linarith only [e1, hmul]
  have ht2 : 1 - 4 * t ^ 2 ≥ 3 / 4 := by
    have h4 := pow_le_pow_left₀ ht0.le ht 2
    linarith only [h4]
  have hX8 : X ≤ 8 * t ^ 2 := by
    have h3 : X * (3 / 4) ≤ X * (1 - 4 * t ^ 2) := mul_le_mul_of_nonneg_left ht2 hX0
    linarith only [h3, hXle, sq_nonneg t]
  have hS : t ^ 2 * slopeMoment a {i, j} ≤ t ^ 2 * 8 := by
    rw [← h2]
    linarith only [hX8]
  exact le_of_mul_le_mul_left hS hpos

end PairBound

/-! ### Moments from the block probabilities and the covariance -/

section Moments

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- A block probability within `e t ^ |B|` of `t ^ |B| s ^ (|B| - 1)` gives the moment
`M_B = s ^ (|B| - 1)` up to `e + t exp Γ`. -/
theorem abs_slopeMoment_sub_le {T : Type*} [Fintype T] [DecidableEq T] (a : H → T → ℝ)
    (ha : ∀ h i, 0 ≤ a h i) {t s e : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {B : Finset T}
    (hB : 2 ≤ B.card)
    (h1 : |blockProb (starFamilyLaw fun h i => t * a h i) B - t ^ B.card * s ^ (B.card - 1)| ≤
      e * t ^ B.card) :
    |slopeMoment a B - s ^ (B.card - 1)| ≤ e + t * Real.exp (slopeGamma a) := by
  have hk : 0 < t ^ B.card := pow_pos ht0 _
  have hE := abs_blockProb_starFamilyLaw_sub_le a ha ht0.le ht1 hB
  have h2 : |t ^ B.card * slopeMoment a B - t ^ B.card * s ^ (B.card - 1)| ≤
      t ^ B.card * (e + t * Real.exp (slopeGamma a)) := by
    calc |t ^ B.card * slopeMoment a B - t ^ B.card * s ^ (B.card - 1)|
        ≤ |t ^ B.card * slopeMoment a B - blockProb (starFamilyLaw fun h i => t * a h i) B| +
          |blockProb (starFamilyLaw fun h i => t * a h i) B - t ^ B.card * s ^ (B.card - 1)| :=
          abs_sub_le _ _ _
      _ ≤ t ^ (B.card + 1) * Real.exp (slopeGamma a) + e * t ^ B.card := by
          rw [abs_sub_comm (t ^ B.card * slopeMoment a B)]
          exact add_le_add hE h1
      _ = t ^ B.card * (e + t * Real.exp (slopeGamma a)) := by ring
  rw [← mul_sub, abs_mul, abs_of_pos hk] at h2
  exact le_of_mul_le_mul_left h2 hk

/-- A covariance within `e t ^ 5` of `8 t ^ 5 s ^ 3 (1 - s)` gives its coefficient
`8 s ^ 3 (1 - s)` up to `e + t E`. -/
theorem abs_registerCoeff_sub_le (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t s e : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h1 : |pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤
      e * t ^ 5) :
    |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤
      e + t * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a) +
        Real.exp (2 * slopeGamma a)) := by
  have hk : 0 < t ^ 5 := pow_pos ht0 _
  have hP := abs_pairCov_starFamilyLaw_sub_le a ha ht0.le ht1
  have h2 : |t ^ 5 * registerCoeff a - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤
      t ^ 5 * (e + t * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) *
        Real.exp (slopeGamma a) + Real.exp (2 * slopeGamma a))) := by
    calc |t ^ 5 * registerCoeff a - 8 * t ^ 5 * s ^ 3 * (1 - s)|
        ≤ |t ^ 5 * registerCoeff a - pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3| +
          |pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| :=
          abs_sub_le _ _ _
      _ ≤ t ^ 6 * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a) +
            Real.exp (2 * slopeGamma a)) + e * t ^ 5 := by
          rw [abs_sub_comm (t ^ 5 * registerCoeff a)]
          exact add_le_add hP h1
      _ = t ^ 5 * (e + t * ((1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) *
            Real.exp (slopeGamma a) + Real.exp (2 * slopeGamma a))) := by ring
  have e5 : t ^ 5 * registerCoeff a - 8 * t ^ 5 * s ^ 3 * (1 - s) =
      t ^ 5 * (registerCoeff a - 8 * s ^ 3 * (1 - s)) := by ring
  rw [e5, abs_mul, abs_of_pos hk] at h2
  exact le_of_mul_le_mul_left h2 hk

end Moments

/-! ### The register -/

/-- Inversion of a near-integer bound: if `|k s ^ 4 - s ^ 3| ≤ B / s`, then
`|s⁻¹ - k| ≤ B s⁻¹ ^ 5`. -/
private theorem abs_inv_sub_le_of_abs_mul_pow_sub {s : ℝ} (hs : 0 < s) (k : ℕ) {B : ℝ}
    (h : |k * s ^ 4 - s ^ 3| ≤ B / s) : |s⁻¹ - k| ≤ B * s⁻¹ ^ 5 := by
  have hu : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have e1 : s⁻¹ - (k : ℝ) = -((k * s ^ 4 - s ^ 3) * s⁻¹ ^ 4) := by
    linear_combination (-s⁻¹ * ((s * s⁻¹) ^ 2 + s * s⁻¹ + 1) +
      (k : ℝ) * ((s * s⁻¹) ^ 3 + (s * s⁻¹) ^ 2 + s * s⁻¹ + 1)) * hu
  have h4 : (0 : ℝ) ≤ s⁻¹ ^ 4 := by positivity
  rw [e1, abs_neg, abs_mul, abs_of_nonneg h4]
  calc |k * s ^ 4 - s ^ 3| * s⁻¹ ^ 4 ≤ B / s * s⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_right h h4
    _ = B * s⁻¹ ^ 5 := by rw [div_eq_mul_inv]; ring

/-- For `s ≤ 2` and `1 ≤ v`, the inverse `s⁻¹` is at most `20000 v s⁻¹ ^ 5`. -/
private theorem inv_le_mul_pow_five {s v : ℝ} (hs : 0 < s) (hs2 : s ≤ 2) (hv : 1 ≤ v) :
    s⁻¹ ≤ 20000 * v * s⁻¹ ^ 5 := by
  have hu : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hx0 : 0 < s⁻¹ := inv_pos.mpr hs
  have hx : 1 ≤ 2 * s⁻¹ := by
    linarith [mul_le_mul_of_nonneg_right hs2 hx0.le]
  have h2 : 1 / 4 ≤ s⁻¹ ^ 2 := by nlinarith
  have h4 : (1 : ℝ) / 16 ≤ s⁻¹ ^ 4 := by
    calc (1 : ℝ) / 16 = 1 / 4 * (1 / 4) := by norm_num
      _ ≤ s⁻¹ ^ 2 * s⁻¹ ^ 2 := mul_le_mul h2 h2 (by norm_num) (sq_nonneg _)
      _ = s⁻¹ ^ 4 := by ring
  have hw : 1 ≤ 20000 * v * s⁻¹ ^ 4 := by
    linarith [mul_le_mul_of_nonneg_right hv (pow_nonneg hx0.le 4)]
  calc s⁻¹ = s⁻¹ * 1 := (mul_one _).symm
    _ ≤ s⁻¹ * (20000 * v * s⁻¹ ^ 4) := mul_le_mul_of_nonneg_left hw hx0.le
    _ = 20000 * v * s⁻¹ ^ 5 := by ring

/-- The moments of a family of stars with slopes `a` are `s ^ (|B| - 1)` up to `c (e + t)` on
blocks of size at least two, when `e ^ Γ ≤ c` for the slope constant `Γ`. -/
private theorem abs_slopeMoment_sub_le_mul {n : ℕ} (a : Fin n → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i)
    {t s e c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hc : Real.exp (slopeGamma a) ≤ c)
    (hB : ∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw fun h i => t * a h i) B - t ^ B.card * s ^ (B.card - 1)| ≤
        e * t ^ B.card)
    (he0 : 0 ≤ e) (hc1 : 1 ≤ c) :
    ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ c * (e + t) := by
  intro B hB2
  refine (abs_slopeMoment_sub_le a ha ht0 ht1 hB2 (hB B hB2)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hc ht0.le, mul_le_mul_of_nonneg_left hc1 he0]

/-- The coefficient of the covariance is `8 s ^ 3 (1 - s)` up to `c (e + t)`, when the pair moments
`M_{01}` and `M_{23}` are at most `8` and `17 e ^ Γ + e ^ (2 Γ) ≤ c`. -/
private theorem abs_registerCoeff_sub_le_mul {n : ℕ} (a : Fin n → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i)
    {t s e c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (he0 : 0 ≤ e) (hc1 : 1 ≤ c)
    (hT : 17 * Real.exp (slopeGamma a) + Real.exp (2 * slopeGamma a) ≤ c)
    (hM01 : slopeMoment a {0, 1} ≤ 8) (hM23 : slopeMoment a {2, 3} ≤ 8)
    (hC : |pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤
      e * t ^ 5) :
    |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ c * (e + t) := by
  refine (abs_registerCoeff_sub_le a ha ht0 ht1 hC).trans ?_
  have hA : (1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a) ≤
      17 * Real.exp (slopeGamma a) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hT' : (1 + slopeMoment a {0, 1} + slopeMoment a {2, 3}) * Real.exp (slopeGamma a) +
      Real.exp (2 * slopeGamma a) ≤ c := by linarith
  have he' : e ≤ c * e := le_mul_of_one_le_left he0 hc1
  linarith [mul_le_mul_of_nonneg_left hT' ht0.le]

/-- Inversion of the moment bounds: if the moments of the stars are `s ^ (|B| - 1)` up to
`c (e + t)`, then some natural number `k` has `|s⁻¹ - k| ≤ 20000 √c √(e + t) s⁻¹ ^ 5`. -/
private theorem exists_abs_inv_sub_le_of_moments {n : ℕ} (a : Fin n → Fin 4 → ℝ)
    (ha : ∀ h i, 0 ≤ a h i) {s e t c : ℝ} (hs0 : 0 < s) (hs2 : s ≤ 2) (he0 : 0 ≤ e)
    (ht0 : 0 ≤ t) (hc1 : 1 ≤ c)
    (hM : ∀ B : Finset (Fin 4), 2 ≤ B.card → |slopeMoment a B - s ^ (B.card - 1)| ≤ c * (e + t))
    (hC : |registerCoeff a - 8 * s ^ 3 * (1 - s)| ≤ c * (e + t)) :
    ∃ k : ℕ, |s⁻¹ - k| ≤ 20000 * √c * √(e + t) * s⁻¹ ^ 5 := by
  have hc0 : 0 ≤ c := by linarith
  have hδ0 : 0 ≤ c * (e + t) := mul_nonneg hc0 (by linarith)
  by_cases hδ : c * (e + t) ≤ 1
  · obtain ⟨k, hk⟩ := exists_nat_abs_mul_pow_sub_le a ha hs0 hs2 hδ0 hδ hM hC
    refine ⟨k, (abs_inv_sub_le_of_abs_mul_pow_sub hs0 k hk).trans_eq ?_⟩
    rw [Real.sqrt_mul hc0]
    ring
  · have hδ' : 1 < c * (e + t) := not_le.mp hδ
    refine ⟨0, ?_⟩
    simp only [Nat.cast_zero, sub_zero]
    rw [abs_of_pos (inv_pos.mpr hs0)]
    have hv : 1 ≤ √c * √(e + t) := by
      rw [← Real.sqrt_mul hc0]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(c * (e + t)) := Real.sqrt_le_sqrt hδ'.le
    exact (inv_le_mul_pow_five hs0 hs2 hv).trans_eq (by ring)

/-- The bound `4096 · 64` for the slope constant of a register. -/
def registerExp : ℕ :=
  4096 * 64

/-- **The constant of the register for families of stars**, an explicit natural number. -/
def registerConst : ℕ :=
  100000 * 3 ^ registerExp

/-- The constant `20000 √c` of the proof is at most `100000 · 3 ^ G`. -/
private theorem mul_sqrt_le (G : ℕ) :
    20000 * √(1 + Real.exp G + (17 * Real.exp G + Real.exp (2 * G))) ≤ 100000 * 3 ^ G := by
  have h1 : 1 ≤ Real.exp G := Real.one_le_exp G.cast_nonneg
  have h2 : Real.exp (2 * G) = Real.exp G ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h3 : Real.exp G ≤ 3 ^ G := by
    rw [← mul_one (G : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le G
  have h4 : √(1 + Real.exp G + (17 * Real.exp G + Real.exp (2 * G))) ≤ 5 * Real.exp G := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : Real.exp G ≤ Real.exp G ^ 2 := le_self_pow₀ h1 two_ne_zero
    rw [h2, mul_pow]
    linarith
  linarith

/-- **The register for families of stars**, with relative errors up to `3 / 2` and explicit
constants. -/
theorem register_starFamilyLaw {n : ℕ} {p : Fin n → Fin 4 → ℝ} (hp : ∀ h i, p h i ∈ Set.Icc 0 1)
    {t s e : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) (hs0 : 0 < s) (hs2 : s ≤ 2) (he0 : 0 ≤ e)
    (he1 : e ≤ 3 / 2)
    (hB : ∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw p) B - t ^ B.card * s ^ (B.card - 1)| ≤ e * t ^ B.card)
    (hC : |pairCov (starFamilyLaw p) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5) :
    ∃ k : ℕ, |s⁻¹ - k| ≤ registerConst * √(e + t) * s⁻¹ ^ 5 := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (registerExp : ℕ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + Real.exp G + (17 * Real.exp G + Real.exp (2 * G)) :=
    ⟨_, rfl⟩
  have hexpG := Real.exp_pos G
  have hexp2G := Real.exp_pos (2 * G)
  have hc1 : 1 ≤ c := by linarith
  have hT : 17 * Real.exp G + Real.exp (2 * G) ≤ c := by linarith
  suffices h : ∃ k : ℕ, |s⁻¹ - k| ≤ 20000 * √c * √(e + t) * s⁻¹ ^ 5 by
    refine h.imp fun k hk => hk.trans ?_
    have := mul_sqrt_le registerExp
    rw [← hG, ← hc] at this
    rw [registerConst, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    gcongr
  have ht1' : t ≤ 1 := by linarith
  obtain ⟨a, hapdef⟩ : ∃ a : Fin n → Fin 4 → ℝ, ∀ h i, p h i = t * a h i :=
    ⟨fun h i => p h i / t, fun h i => (mul_div_cancel₀ _ ht0.ne').symm⟩
  have hfun : (fun h i => t * a h i) = p := funext fun h => funext fun i => (hapdef h i).symm
  have ha : ∀ h i, 0 ≤ a h i := fun h i =>
    (mul_nonneg_iff_of_pos_left ht0).mp (by rw [← hapdef]; exact (hp h i).1)
  have hat : ∀ h i, t * a h i ≤ 1 := fun h i => by rw [← hapdef]; exact (hp h i).2
  have hB' : ∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw fun h i => t * a h i) B - t ^ B.card * s ^ (B.card - 1)| ≤
        e * t ^ B.card := by
    rw [hfun]; exact hB
  have hC' : |pairCov (starFamilyLaw fun h i => t * a h i) 0 1 2 3 -
      8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5 := by
    rw [hfun]; exact hC
  have hpair : ∀ i j : Fin 4, i ≠ j → slopeMoment a {i, j} ≤ 8 := by
    intro i j hij
    have h2 := hB {i, j} (by rw [Finset.card_pair hij])
    rw [Finset.card_pair hij, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
    have hP : blockProb (starFamilyLaw fun h i => t * a h i) {i, j} ≤ 4 * t ^ 2 := by
      rw [hfun]
      linarith [(abs_le.mp h2).2, mul_le_mul_of_nonneg_left hs2 (sq_nonneg t),
        mul_le_mul_of_nonneg_left he1 (sq_nonneg t), sq_nonneg t]
    exact slopeMoment_pair_le_eight a ha ht0 ht1.le hat hij hP
  have hΓ : slopeGamma a ≤ G := by
    have hm : slopeGamma a ≤ 4096 * max 1 8 ^ 2 := slopeGamma_le a ha hpair
    have hm8 : (max (1 : ℝ) 8) ^ 2 = 64 := by
      rw [max_eq_right (by norm_num)]; norm_num
    rw [hm8] at hm
    rw [hG, registerExp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact hm
  have hexpΓ' : Real.exp (slopeGamma a) ≤ Real.exp G := Real.exp_le_exp.mpr hΓ
  have hexp2Γ : Real.exp (2 * slopeGamma a) ≤ Real.exp (2 * G) :=
    Real.exp_le_exp.mpr (by linarith)
  have hTΓ : 17 * Real.exp (slopeGamma a) + Real.exp (2 * slopeGamma a) ≤ c := by linarith
  have hexpΓ : Real.exp (slopeGamma a) ≤ c := by
    linarith [Real.exp_pos (2 * slopeGamma a), Real.exp_pos (slopeGamma a)]
  have hM := abs_slopeMoment_sub_le_mul a ha ht0 ht1' hexpΓ hB' he0 hc1
  have hC2 := abs_registerCoeff_sub_le_mul a ha ht0 ht1' he0 hc1 hTΓ
    (hpair 0 1 (by decide)) (hpair 2 3 (by decide)) hC'
  exact exists_abs_inv_sub_le_of_moments a ha hs0 hs2 he0 ht0.le hc1 hM hC2

/-- **The register for families of stars**, with constants that exist. -/
theorem exists_register_starFamilyLaw : ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ (n : ℕ) (p : Fin n → Fin 4 → ℝ),
    (∀ h i, p h i ∈ Set.Icc 0 1) → ∀ t s e : ℝ, 0 < t → t < t₀ → 0 < s → s ≤ 2 → 0 ≤ e →
    e ≤ 3 / 2 →
    (∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw p) B - t ^ B.card * s ^ (B.card - 1)| ≤ e * t ^ B.card) →
    |pairCov (starFamilyLaw p) 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5 →
    ∃ k : ℕ, |s⁻¹ - k| ≤ K * √(e + t) * s⁻¹ ^ 5 :=
  ⟨registerConst, 1 / 4, by norm_num, fun _ _ hp _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    register_starFamilyLaw hp h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈⟩

/-- **The four-terminal register** (source `register`, first sentence), with explicit constants: if
a law of the closure of the hub laws of four terminals has the block probabilities
`t ^ |B| s ^ (|B| - 1)` and the covariance `8 t ^ 5 s ^ 3 (1 - s)` up to relative errors `e`, then
`1 / s` is within `2 registerConst √(e + t) s ^ (-5)` of a natural number. -/
theorem register_closure_hubLaws {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ closure (hubLaws (Fin 4)))
    {t s e : ℝ} (ht : 0 < t) (ht₁ : t < 1 / 4) (hs : 0 < s) (hs2 : s ≤ 2) (he0 : 0 ≤ e)
    (he1 : e ≤ 1)
    (hB : ∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb μ B - t ^ B.card * s ^ (B.card - 1)| ≤ e * t ^ B.card)
    (hC : |pairCov μ 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5) :
    ∃ k : ℕ, |s⁻¹ - k| ≤ 2 * registerConst * √(e + t) * s⁻¹ ^ 5 := by
  -- a hub law with the same data up to the relative error `t`
  have hbc (B : Finset (Fin 4)) : Continuous fun ν : Setoid (Fin 4) → ℝ => blockProb ν B := by
    simp only [blockProb_def]
    exact continuous_lawProb _
  have hpc : Continuous fun ν : Setoid (Fin 4) → ℝ => pairCov ν 0 1 2 3 := by
    simp only [pairCov_def]
    exact (continuous_lawProb _).sub ((continuous_connProb _ _).mul (continuous_connProb _ _))
  have hU : ∀ᶠ ν in nhds μ, (∀ B : Finset (Fin 4),
      |blockProb ν B - blockProb μ B| < t * t ^ B.card) ∧
        |pairCov ν 0 1 2 3 - pairCov μ 0 1 2 3| < t * t ^ 5 :=
    (Filter.eventually_all.2 fun B =>
      (isOpen_lt ((hbc B).sub continuous_const).abs continuous_const).mem_nhds
        (by simpa using mul_pos ht (pow_pos ht _))).and
      ((isOpen_lt (hpc.sub continuous_const).abs continuous_const).mem_nhds
        (by simpa using mul_pos ht (pow_pos ht 5)))
  obtain ⟨ν, ⟨hνB, hνC⟩, hν⟩ := (hU.and_frequently (mem_closure_iff_frequently.1 hμ)).exists
  obtain ⟨n, p, hp, rfl⟩ := exists_starFamilyLaw_eq hν
  obtain ⟨k, hk⟩ := register_starFamilyLaw hp ht ht₁ hs hs2 (e := e + t) (by positivity)
    (by linarith)
    (fun B hB2 => by
      linarith [abs_sub_le (blockProb (starFamilyLaw p) B) (blockProb μ B)
        (t ^ B.card * s ^ (B.card - 1)), hνB B, hB B hB2])
    (by
      linarith [abs_sub_le (pairCov (starFamilyLaw p) 0 1 2 3) (pairCov μ 0 1 2 3)
        (8 * t ^ 5 * s ^ 3 * (1 - s)), hνC, hC])
  -- `√(e + 2 t) ≤ 2 √(e + t)`
  have hsq : √(e + t + t) ≤ 2 * √(e + t) := by
    rw [show 2 * √(e + t) = √(2 ^ 2 * (e + t)) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨k, hk.trans ?_⟩
  calc registerConst * √(e + t + t) * s⁻¹ ^ 5 ≤ registerConst * (2 * √(e + t)) * s⁻¹ ^ 5 := by
        gcongr
    _ = 2 * registerConst * √(e + t) * s⁻¹ ^ 5 := by ring

/-- **The four-terminal register**, with constants that exist. -/
theorem exists_register_closure_hubLaws : ∃ K t₀ : ℝ, 0 < t₀ ∧
    ∀ μ ∈ closure (hubLaws (Fin 4)), ∀ t s e : ℝ, 0 < t → t < t₀ → 0 < s →
    s ≤ 2 → 0 ≤ e → e ≤ 1 →
    (∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb μ B - t ^ B.card * s ^ (B.card - 1)| ≤ e * t ^ B.card) →
    |pairCov μ 0 1 2 3 - 8 * t ^ 5 * s ^ 3 * (1 - s)| ≤ e * t ^ 5 →
    ∃ k : ℕ, |s⁻¹ - k| ≤ K * √(e + t) * s⁻¹ ^ 5 :=
  ⟨2 * registerConst, 1 / 4, by norm_num, fun _ hμ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    register_closure_hubLaws hμ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈⟩

/-! ### Witnesses -/

section Witness

/-- The moments of `k` equal stars with slope `1 / k`: `M_B = (1 / k) ^ (|B| - 1)`. -/
theorem slopeMoment_const {T : Type*} (k : ℕ) (hk : 0 < k) {B : Finset T} (hB : B.Nonempty) :
    slopeMoment (fun (_ : Fin k) (_ : T) => (1 / k : ℝ)) B = (1 / k : ℝ) ^ (B.card - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, B.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 hB).ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hs : (k : ℝ) * (1 / k) = 1 := mul_one_div_cancel hk'
  unfold slopeMoment
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hm, Nat.add_sub_cancel]
  calc (k : ℝ) * (1 / k) ^ (m + 1) = ((k : ℝ) * (1 / k)) * (1 / k) ^ m := by ring
    _ = (1 / k) ^ m := by rw [hs, one_mul]

/-- The coefficient of the covariance for `k` equal stars is `8 s ^ 3 (1 - s)` at `s = 1 / k`. -/
theorem registerCoeff_const (k : ℕ) (hk : 0 < k) :
    registerCoeff (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) =
      8 * (1 / k : ℝ) ^ 3 * (1 - 1 / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hsl (z : Fin 4) :
      slopeL (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) z = (1 / k : ℝ) ^ 4 := by
    simp only [slopeL, prod_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hterm : ∀ zw ∈ registerPairs,
      slopeMoment (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) (univ.erase zw.2) *
        slopeMoment (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) {zw.1, zw.2} =
          (1 / k : ℝ) ^ 3 := fun zw hzw => by
    rw [slopeMoment_const k hk (card_pos.1 (by simp)),
      slopeMoment_const k hk (insert_nonempty _ _), card_pair (ne_of_mem_registerPairs hzw)]
    simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    ring
  rw [registerCoeff, sum_congr rfl hterm, sum_const, card_registerPairs, Fin.sum_univ_four, hsl,
    hsl, hsl, hsl, nsmul_eq_mul]
  ring

/-- **Witnesses of the register** (source `register`, second sentence): `k` equal stars with arm
probabilities `t / k` satisfy the conditions of the register at `s = 1 / k` with `e = K t`,
uniformly in `k`. -/
theorem exists_register_witness : ∃ K t₁ : ℝ, 0 < t₁ ∧ ∀ k : ℕ, 0 < k → ∀ t : ℝ, 0 < t →
    t < t₁ →
    (∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw fun (_ : Fin k) (_ : Fin 4) => t / k) B -
          t ^ B.card * (1 / k : ℝ) ^ (B.card - 1)| ≤ K * t ^ (B.card + 1)) ∧
    |pairCov (starFamilyLaw fun (_ : Fin k) (_ : Fin 4) => t / k) 0 1 2 3 -
        8 * t ^ 5 * (1 / k : ℝ) ^ 3 * (1 - 1 / k)| ≤ K * t ^ 6 := by
  refine ⟨3 * Real.exp 4096 + Real.exp (2 * 4096), 1, one_pos, fun k hk t ht ht1 => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  have hs0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hs1 : (1 / k : ℝ) ≤ 1 := (div_le_one hkpos).2 hk1
  have ha : ∀ (_ : Fin k) (_ : Fin 4), (0 : ℝ) ≤ 1 / k := fun _ _ => hs0
  have hfun : (fun (_ : Fin k) (_ : Fin 4) => t / (k : ℝ)) =
      fun (_ : Fin k) (_ : Fin 4) => t * (1 / k : ℝ) := by
    funext h i
    exact div_eq_mul_one_div t k
  rw [hfun]
  have hM2 : ∀ i j : Fin 4, i ≠ j →
      slopeMoment (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) {i, j} = 1 / k := by
    intro i j hij
    rw [slopeMoment_const k hk (Finset.insert_nonempty _ _), Finset.card_pair hij]
    norm_num
  have hΓ : slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) ≤ 4096 := by
    refine (slopeGamma_le (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ)) ha (K := 1)
      fun i j hij => ?_).trans_eq (by norm_num)
    rw [hM2 i j hij]
    exact hs1
  have hexpΓ : Real.exp (slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) ≤
      Real.exp 4096 := Real.exp_le_exp.2 hΓ
  have hexp : Real.exp (slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) ≤
      3 * Real.exp 4096 + Real.exp (2 * 4096) :=
    hexpΓ.trans (le_trans (le_mul_of_one_le_left (Real.exp_pos (4096 : ℝ)).le (by norm_num))
      (le_add_of_nonneg_right (Real.exp_pos (2 * 4096 : ℝ)).le))
  have hblock : ∀ B : Finset (Fin 4), 2 ≤ B.card →
      |blockProb (starFamilyLaw fun (_ : Fin k) (_ : Fin 4) => t * (1 / k : ℝ)) B -
          t ^ B.card * (1 / k : ℝ) ^ (B.card - 1)| ≤
        (3 * Real.exp 4096 + Real.exp (2 * 4096)) * t ^ (B.card + 1) := by
    intro B hB
    have hB' : B.Nonempty := Finset.card_pos.1 (by omega)
    have h1 := abs_blockProb_starFamilyLaw_sub_le (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))
      ha ht.le ht1.le hB
    rw [slopeMoment_const k hk hB'] at h1
    exact (le_trans h1 (mul_le_mul_of_nonneg_left hexp (pow_nonneg ht.le _))).trans_eq
      (mul_comm _ _)
  have hP := abs_pairCov_starFamilyLaw_sub_le (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))
    ha ht.le ht1.le
  rw [registerCoeff_const k hk, hM2 0 1 (by decide), hM2 2 3 (by decide)] at hP
  have hbr : (1 + 1 / (k : ℝ) + 1 / k) *
        Real.exp (slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) +
      Real.exp (2 * slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) ≤
      3 * Real.exp 4096 + Real.exp (2 * 4096) := by
    have h1 : (1 + 1 / (k : ℝ) + 1 / k) *
        Real.exp (slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) ≤
        3 * Real.exp 4096 :=
      mul_le_mul (by linarith) hexpΓ (Real.exp_pos _).le (by norm_num)
    have h2 : Real.exp (2 * slopeGamma (fun (_ : Fin k) (_ : Fin 4) => (1 / k : ℝ))) ≤
        Real.exp (2 * 4096) := Real.exp_le_exp.2 (by linarith)
    linarith
  have heq : 8 * t ^ 5 * (1 / k : ℝ) ^ 3 * (1 - 1 / k) =
      t ^ 5 * (8 * (1 / k : ℝ) ^ 3 * (1 - 1 / k)) := by ring
  refine ⟨hblock, ?_⟩
  rw [heq]
  refine le_trans hP ?_
  exact (mul_le_mul_of_nonneg_left hbr (pow_nonneg ht.le _)).trans_eq (mul_comm _ _)

end Witness

end Percolation
