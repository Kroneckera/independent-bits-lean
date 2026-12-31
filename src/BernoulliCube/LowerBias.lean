/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Product

/-!
# The monotone coupling of two bias vectors

See `GUIDE.md`, section 20. For biases `p' ≤ p`, a word of bias `p` is the union `x ⊔ y` of a word
`x` of bias `p'` and an independent word `y` of bias `tiltBias p' p = (p - p') / (1 - p')`.

* `bernExp_sup_tiltBias`: the coupling.
* `bernExp_mono_bias`, `bernProb_mono_bias`: an increasing function has a larger mean, and an
  increasing event a larger probability, at larger biases. For a decreasing event that reads only
  the coordinates in `S` it suffices to compare the biases on `S` (`bernProb_le_of_isLowerSet`).
* `bernExp_sub_le_of_increment`: a bound for the increase of `E F` when every increase of `F` is
  forced by an event of the lower word, or by an increasing event that occurs in the upper word
  only.
* `IsLowerBias p' p`: `0 ≤ p' ≤ p < 1`, the hypothesis for likelihood ratios.
-/

@[expose] public section

namespace BernoulliCube

variable {ι : Type*} {p' p : ι → ℝ}

/-- The bias `(pᵢ - p'ᵢ) / (1 - p'ᵢ)` of the coordinates added to a word of bias `p'` to reach the
bias `p`. -/
noncomputable def tiltBias (p' p : ι → ℝ) (i : ι) : ℝ :=
  (p i - p' i) / (1 - p' i)

/-- **Adding the tilt bias to the lower bias gives the upper bias**: `1 - (1 - p'ᵢ)(1 - tᵢ) = pᵢ`.
-/
theorem one_sub_mul_one_sub_tiltBias {i : ι} (h : p' i = 1 → p i = 1) :
    1 - (1 - p' i) * (1 - tiltBias p' p i) = p i := by
  by_cases h1 : p' i = 1
  · simp [h1, h h1]
  · rw [tiltBias, mul_sub, mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm h1))]
    ring

/-- The tilt bias of `p' ≤ p ≤ 1` is a bias. -/
theorem isBias_tiltBias (h : ∀ i, p' i ≤ p i) (h1 : ∀ i, p i ≤ 1) : IsBias (tiltBias p' p) :=
  fun i => ⟨div_nonneg (sub_nonneg.2 (h i)) (sub_nonneg.2 ((h i).trans (h1 i))),
    div_le_one_of_le₀ (sub_le_sub_right (h1 i) _) (sub_nonneg.2 ((h i).trans (h1 i)))⟩

section Coupling

variable [Fintype ι] [DecidableEq ι]

/-- **The monotone coupling**: the union of a word of bias `p'` and an independent word of bias
`tiltBias p' p` has the bias `p`. -/
theorem bernExp_sup_tiltBias (h : ∀ i, p' i = 1 → p i = 1) (F : (ι → Bool) → ℝ) :
    (bernExp p' fun x => bernExp (tiltBias p' p) fun y => F (x ⊔ y)) = bernExp p F := by
  rw [← bernExp_sup]
  exact congrArg (bernExp · F) (funext fun i => one_sub_mul_one_sub_tiltBias (h i))

/-- The increase of a mean from the biases `p'` to `p`, in the monotone coupling. -/
theorem bernExp_sub_eq_bernExp_tiltBias (h : ∀ i, p' i = 1 → p i = 1) (F : (ι → Bool) → ℝ) :
    bernExp p F - bernExp p' F =
      bernExp p' fun x => bernExp (tiltBias p' p) fun y => F (x ⊔ y) - F x := by
  simp only [bernExp_sub, bernExp_const, bernExp_sup_tiltBias h]

/-- An increasing function has a larger mean at larger biases. -/
theorem bernExp_mono_bias (hp' : IsBias p') (hp : IsBias p) (h : ∀ i, p' i ≤ p i)
    {F : (ι → Bool) → ℝ} (hF : Monotone F) : bernExp p' F ≤ bernExp p F := by
  rw [← sub_nonneg, bernExp_sub_eq_bernExp_tiltBias fun i hi =>
    le_antisymm (hp i).2 (hi ▸ h i)]
  exact bernExp_nonneg hp' fun x => bernExp_nonneg (isBias_tiltBias h fun i => (hp i).2) fun y =>
    sub_nonneg.2 (hF le_sup_left)

/-- An increasing event has a larger probability at larger biases. -/
theorem bernProb_mono_bias (hp' : IsBias p') (hp : IsBias p) (h : ∀ i, p' i ≤ p i)
    {A : Set (ι → Bool)} (hA : IsUpperSet A) : bernProb p' A ≤ bernProb p A :=
  bernExp_mono_bias hp' hp h hA.monotone_indicator_one

/-- A decreasing event that reads only the coordinates in `S` has a smaller probability at biases
that are larger on `S`. -/
theorem bernProb_le_of_isLowerSet {p q : ι → ℝ} (hp : IsBias p) (hq : IsBias q)
    {S : Set ι} (h : ∀ i ∈ S, p i ≤ q i) {A : Set (ι → Bool)} (hA : IsLowerSet A)
    (hS : DependsOn (· ∈ A) S) : bernProb q A ≤ bernProb p A := by
  classical
  let q' : ι → ℝ := fun i => if i ∈ S then q i else p i
  have hq' : IsBias q' := fun i => by
    unfold q'
    split_ifs
    exacts [hq i, hp i]
  have hpq' : ∀ i, p i ≤ q' i := fun i => by
    unfold q'
    split_ifs with hi
    exacts [h i hi, le_rfl]
  have hqq' : bernProb q A = bernProb q' A :=
    bernExp_congr_bias (dependsOn_indicator_one hS) fun i hi => (ite_eq_left hi).symm
  have hmono := bernProb_mono_bias hp hq' hpq' hA.compl
  rw [bernProb_compl, bernProb_compl] at hmono
  linarith

/-- **Increments forced by events.** Let `F` have increments at most `K`. If every increase of `F`
from `x` to `y ≥ x` needs `x ∈ B`, or `x ∉ C` and `y ∈ C` for an increasing event `C`, then
`E_p F - E_{p'} F ≤ K (P_{p'}(B) + P_p(C) - P_{p'}(C))`. -/
theorem bernExp_sub_le_of_increment (hp' : IsBias p') (hp : IsBias p) (h : ∀ i, p' i ≤ p i)
    {F : (ι → Bool) → ℝ} {K : ℝ} (hK : ∀ x y, x ≤ y → F y - F x ≤ K) {B C : Set (ι → Bool)}
    (hC : IsUpperSet C) (hinc : ∀ x y, x ≤ y → F x < F y → x ∈ B ∨ x ∉ C ∧ y ∈ C) :
    bernExp p F - bernExp p' F ≤ K * (bernProb p' B + (bernProb p C - bernProb p' C)) := by
  classical
  have h1 : ∀ i, p' i = 1 → p i = 1 := fun i hi => le_antisymm (hp i).2 (hi ▸ h i)
  have hK0 : 0 ≤ K := by simpa using hK ⊥ ⊥ le_rfl
  -- the bound for a pair of words `x ≤ y`
  have hpt : ∀ x y, x ≤ y → F y - F x ≤
      K * (B.indicator 1 x + (C.indicator 1 y - C.indicator 1 x)) := fun x y hxy => by
    have hCxy : C.indicator (1 : (ι → Bool) → ℝ) x ≤ C.indicator 1 y :=
      hC.monotone_indicator_one hxy
    have hB : 0 ≤ B.indicator (1 : (ι → Bool) → ℝ) x :=
      Set.indicator_one_nonneg B x
    rcases lt_or_ge (F x) (F y) with hlt | hle
    · refine (hK x y hxy).trans (le_mul_of_one_le_right hK0 ?_)
      rcases hinc x y hxy hlt with hx | ⟨hx, hy⟩
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        linarith
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, Pi.one_apply]
        linarith
    · exact (sub_nonpos.2 hle).trans (mul_nonneg hK0 (add_nonneg hB (sub_nonneg.2 hCxy)))
  calc bernExp p F - bernExp p' F
      = bernExp p' fun x => bernExp (tiltBias p' p) fun y => F (x ⊔ y) - F x :=
        bernExp_sub_eq_bernExp_tiltBias h1 F
    _ ≤ bernExp p' fun x => bernExp (tiltBias p' p) fun y =>
          K * (B.indicator 1 x + (C.indicator 1 (x ⊔ y) - C.indicator 1 x)) :=
        bernExp_mono hp' fun x => bernExp_mono (isBias_tiltBias h fun i => (hp i).2) fun y =>
          hpt x _ le_sup_left
    _ = K * (bernProb p' B + (bernProb p C - bernProb p' C)) := by
        simp only [bernProb_def, bernExp_sub_eq_bernExp_tiltBias h1 (C.indicator 1),
          bernExp_const_mul, bernExp_add, bernExp_const]

end Coupling

/-! ### Lower biases -/

/-- `p'` is a lower bias of `p`: `0 ≤ p'ᵢ ≤ pᵢ < 1` at every coordinate. -/
def IsLowerBias (p' p : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ p' i ∧ p' i ≤ p i ∧ p i < 1

namespace IsLowerBias

/-- Two common levels `0 ≤ l ≤ h < 1` form a lower bias. -/
theorem const {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h < 1) :
    IsLowerBias (fun _ : ι => l) fun _ => h :=
  fun _ => ⟨hl, hlh, hh⟩

/-- A lower bias is a bias. -/
theorem isBias_left (h : IsLowerBias p' p) : IsBias p' := fun i =>
  ⟨(h i).1, (h i).2.1.trans (h i).2.2.le⟩

/-- The upper bias is a bias. -/
theorem isBias_right (h : IsLowerBias p' p) : IsBias p := fun i =>
  ⟨(h i).1.trans (h i).2.1, (h i).2.2.le⟩

/-- The added bias is a bias. -/
theorem isBias_tiltBias (h : IsLowerBias p' p) : IsBias (tiltBias p' p) :=
  BernoulliCube.isBias_tiltBias (fun i => (h i).2.1) fun i => (h i).2.2.le

/-- Adding the tilt bias to the lower bias gives the upper bias. -/
theorem one_sub_mul_one_sub_tiltBias (h : IsLowerBias p' p) (i : ι) :
    1 - (1 - p' i) * (1 - tiltBias p' p i) = p i :=
  BernoulliCube.one_sub_mul_one_sub_tiltBias fun hi =>
    absurd hi ((h i).2.1.trans_lt (h i).2.2).ne

end IsLowerBias

end BernoulliCube
