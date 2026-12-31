/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import BernoulliCube.Fresh
public import BernoulliCube.Influence
public import BernoulliCube.StoppingLaw

/-!
# Pinned coordinates

A coordinate `i` is *deterministic* for the bias vector `p` when `pᵢ = 0` or `pᵢ = 1`. A word
*respects* the deterministic coordinates when it is `false` where `pᵢ = 0` and `true` where
`pᵢ = 1`; the other words have weight zero. See `GUIDE.md`, section 18.

* `bernWeight_ne_zero_iff`: a word has nonzero weight exactly when it respects the deterministic
  coordinates, for all real biases; `bernWeight_pos_iff` is the same for biases in `[0, 1]`.
* `bernExp_congr_of_pinned`, `bernProb_congr_of_pinned`: two functions (events) that agree on the
  words that respect the deterministic coordinates have the same mean (probability), for all real
  biases.
* `bernProb_piecewise_zero`: the bias `0` off a set `S` of coordinates has the same effect as
  closing these coordinates.
* `bernWeight_pos_iff_mem_Icc`: for biases in `[0, 1]`, the words of positive weight form the
  interval between `sureConfig p`, which opens the coordinates with `pᵢ = 1`, and the word that
  opens the coordinates with `pᵢ ≠ 0`.
* `bernExp_le_of_bernWeight_ne_zero`: a bound that holds on the words of nonzero weight bounds the
  mean.
* `pin p x`: the word `x` with the deterministic coordinates set to their values. It has positive
  weight (`bernWeight_pin_pos`), and pinning does not change expectations (`bernExp_comp_pin`).
* `pinWord σ F τ`: the word equal to `τ` on `F` and to `σ` off `F`. If the coordinates off `F` are
  deterministic, means and influences are those on the cube of `F` (`bernExp_eq_bernExp_pinWord`,
  `influence_eq_influence_pinWord`, `sum_influence_eq_sum_influence_pinWord`).
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*}

/-- The word that opens exactly the coordinates of probability one. -/
noncomputable def sureConfig (p : ι → ℝ) : ι → Bool :=
  fun i => decide (p i = 1)

/-- The coordinates of probability one are open in `sureConfig p`. -/
@[simp]
theorem sureConfig_apply (p : ι → ℝ) (i : ι) : sureConfig p i = decide (p i = 1) :=
  rfl

variable [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

omit [DecidableEq ι] in
/-- A word has nonzero weight exactly when it respects the deterministic coordinates: it is `false`
where `pᵢ = 0` and `true` where `pᵢ = 1`. This holds for all real biases. -/
theorem bernWeight_ne_zero_iff {x : ι → Bool} :
    bernWeight p x ≠ 0 ↔ ∀ i, (p i = 0 → x i = false) ∧ (p i = 1 → x i = true) := by
  simp only [bernWeight, ne_eq, prod_eq_zero_iff, mem_univ, true_and, not_exists]
  refine forall_congr' fun i => ?_
  cases x i <;> simp [sub_eq_zero, eq_comm (a := (1 : ℝ))]

omit [DecidableEq ι] in
/-- For probabilities in `[0, 1]`, a word has positive weight exactly when it respects the
deterministic coordinates. -/
theorem bernWeight_pos_iff (hp : IsBias p) {x : ι → Bool} :
    0 < bernWeight p x ↔ ∀ i, (p i = 0 → x i = false) ∧ (p i = 1 → x i = true) :=
  (bernWeight_nonneg hp x).lt_iff_ne'.trans bernWeight_ne_zero_iff

omit [DecidableEq ι] in
/-- For probabilities in `[0, 1]`, the words of positive weight form the interval between the word
of the sure coordinates (`pᵢ = 1`) and that of the possible ones (`pᵢ ≠ 0`). -/
theorem bernWeight_pos_iff_mem_Icc (hp : IsBias p) {x : ι → Bool} :
    0 < bernWeight p x ↔ sureConfig p ≤ x ∧ x ≤ fun i => decide (p i ≠ 0) := by
  rw [bernWeight_pos_iff hp, Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  generalize x i = b
  cases b <;> by_cases h0 : p i = 0 <;> by_cases h1 : p i = 1 <;> simp [h0, h1]

/-- **Pinned coordinates**: two functions with the same values on the words that respect the
deterministic coordinates (`x i = false` where `p i = 0`, `x i = true` where `p i = 1`) have the
same mean, for all real biases. -/
theorem bernExp_congr_of_pinned {f g : (ι → Bool) → ℝ}
    (h : ∀ x, (∀ i, p i = 0 → x i = false) → (∀ i, p i = 1 → x i = true) → f x = g x) :
    bernExp p f = bernExp p g := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : bernWeight p x = 0
  · rw [hx, zero_mul, zero_mul]
  · have hx := bernWeight_ne_zero_iff.1 hx
    rw [h x (fun i => (hx i).1) fun i => (hx i).2]

/-- Two events that agree on the words that respect the deterministic coordinates have the same
probability. -/
theorem bernProb_congr_of_pinned {A B : Set (ι → Bool)}
    (h : ∀ x, (∀ i, p i = 0 → x i = false) → (∀ i, p i = 1 → x i = true) → (x ∈ A ↔ x ∈ B)) :
    bernProb p A = bernProb p B :=
  bernExp_congr_of_pinned fun x h0 h1 => by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((h x h0 h1).1 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (h x h0 h1).2 hx)]

/-- The biases `p` on `S` and `0` off `S` describe the configurations with the biases `p` in which
the coordinates off `S` are closed. -/
theorem bernProb_piecewise_zero (S : Finset ι) (p : ι → ℝ) (A : Set (ι → Bool)) :
    bernProb (S.piecewise p 0) A = bernProb p {x | S.piecewise x (fun _ => false) ∈ A} := by
  rw [bernProb_def, bernExp_piecewise_bias]
  refine bernExp_congr p fun x => Eq.trans (bernExp_congr_of_pinned
    (g := fun _ => A.indicator 1 (S.piecewise x fun _ => false)) fun z h0 _ => ?_)
      (bernExp_const _ _)
  rw [show z = fun _ => false from funext fun i => h0 i rfl]

/-- An expectation is at most a bound that holds on the words of nonzero weight. -/
theorem bernExp_le_of_bernWeight_ne_zero (hp : IsBias p) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : ∀ x, bernWeight p x ≠ 0 → f x ≤ c) : bernExp p f ≤ c := by
  calc bernExp p f ≤ ∑ x, bernWeight p x * c := by
        refine sum_le_sum fun x _ => ?_
        by_cases h0 : bernWeight p x = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (h x h0) (bernWeight_nonneg hp x)
    _ = c := by rw [← sum_mul, sum_bernWeight, one_mul]

/-! ### Setting the deterministic coordinates to their values -/

/-- The word `x` with the deterministic coordinates set to their values: `false` where `pᵢ = 0` and
`true` where `pᵢ = 1`. -/
noncomputable def pin {ι : Type*} (p : ι → ℝ) (x : ι → Bool) : ι → Bool :=
  fun i => if p i = 0 then false else if p i = 1 then true else x i

omit [Fintype ι] [DecidableEq ι] in
/-- Unfolding of `pin`. -/
theorem pin_apply (p : ι → ℝ) (x : ι → Bool) (i : ι) :
    pin p x i = if p i = 0 then false else if p i = 1 then true else x i :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Pinning keeps the order of words. -/
theorem monotone_pin (p : ι → ℝ) : Monotone (pin p) := fun x y h i => by
  unfold pin
  split_ifs
  exacts [le_rfl, le_rfl, h i]

omit [Fintype ι] in
/-- Pinning commutes with the update of a random coordinate, and forgets the update of a
deterministic one. -/
theorem pin_update (x : ι → Bool) (i : ι) (b : Bool) : pin p (Function.update x i b) =
    if p i = 0 ∨ p i = 1 then pin p x else Function.update (pin p x) i b := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · by_cases h0 : p j = 0 <;> by_cases h1 : p j = 1 <;> simp [pin, h0, h1]
  · split_ifs <;> simp [pin, hj]

omit [DecidableEq ι] in
/-- A pinned word has positive weight. -/
theorem bernWeight_pin_pos (hp : IsBias p) (x : ι → Bool) : 0 < bernWeight p (pin p x) :=
  (bernWeight_pos_iff hp).2 fun i => ⟨fun h => by simp [pin, h], fun h => by simp [pin, h]⟩

/-- Pinning the deterministic coordinates does not change an expectation. -/
theorem bernExp_comp_pin (p : ι → ℝ) (φ : (ι → Bool) → ℝ) :
    bernExp p (fun x => φ (pin p x)) = bernExp p φ :=
  bernExp_congr_of_pinned fun x h0 h1 => congrArg φ <| funext fun i => by
    unfold pin
    split_ifs with ha hb
    exacts [(h0 i ha).symm, (h1 i hb).symm, rfl]

/-! ### The cube of the free coordinates -/

/-- The word equal to `τ` on `F` and to `σ` off `F`. -/
def pinWord {ι : Type*} [DecidableEq ι] (σ : ι → Bool) (F : Finset ι) (τ : F → Bool) : ι → Bool :=
  fun i => if h : i ∈ F then τ ⟨i, h⟩ else σ i

section PinWord

omit [Fintype ι]

/-- The pinned word on `F`. -/
@[simp]
theorem pinWord_of_mem {σ : ι → Bool} {F : Finset ι} (τ : F → Bool) {i : ι} (h : i ∈ F) :
    pinWord σ F τ i = τ ⟨i, h⟩ :=
  dite_eq_left h

/-- The pinned word off `F`. -/
@[simp]
theorem pinWord_of_notMem {σ : ι → Bool} {F : Finset ι} (τ : F → Bool) {i : ι} (h : i ∉ F) :
    pinWord σ F τ i = σ i :=
  dite_eq_right h

/-- The pinned word is monotone in both words. -/
theorem pinWord_mono {σ σ' : ι → Bool} {F : Finset ι} {τ τ' : F → Bool} (hσ : σ ≤ σ')
    (hτ : τ ≤ τ') : pinWord σ F τ ≤ pinWord σ' F τ' := fun i => by
  by_cases h : i ∈ F
  · simpa [h] using hτ ⟨i, h⟩
  · simpa [h] using hσ i

/-- Changing one coordinate of `F`. -/
theorem pinWord_update (σ : ι → Bool) (F : Finset ι) (τ : F → Bool) (i : F) (b : Bool) :
    pinWord σ F (Function.update τ i b) = Function.update (pinWord σ F τ) i b := by
  funext j
  by_cases hj : j ∈ F
  · simp only [pinWord_of_mem _ hj, Function.update_apply, Subtype.ext_iff]
  · have hji : j ≠ i := fun h => hj (h.symm ▸ i.property)
    rw [pinWord_of_notMem _ hj, Function.update_of_ne hji, pinWord_of_notMem _ hj]

end PinWord

/-- **The cube of the free coordinates**: if the coordinates off `F` are deterministic, the mean is
the mean over the coordinates of `F`, the others having the values of `sureConfig p`. -/
theorem bernExp_eq_bernExp_pinWord {F : Finset ι} (hp : ∀ i ∉ F, p i = 0 ∨ p i = 1)
    (f : (ι → Bool) → ℝ) :
    bernExp p f = bernExp (fun i : F => p i) fun τ => f (pinWord (sureConfig p) F τ) := by
  have h : bernExp p f = bernExp p fun x => f (pinWord (sureConfig p) F fun i => x i) :=
    bernExp_congr_of_pinned fun x h0 h1 => congrArg f <| funext fun i => by
      by_cases hi : i ∈ F
      · rw [pinWord_of_mem _ hi]
      · rw [pinWord_of_notMem _ hi, sureConfig_apply]
        rcases hp i hi with h | h
        · simp [h, h0 i h]
        · simp [h, h1 i h]
  exact h.trans (bernExp_comp_embedding (Function.Embedding.subtype (· ∈ F)) p
    fun τ => f (pinWord (sureConfig p) F τ))

/-- If the coordinates off `F` are deterministic, the influence of a coordinate of `F` is its
influence on the cube of `F`. -/
theorem influence_eq_influence_pinWord {F : Finset ι} (hp : ∀ i ∉ F, p i = 0 ∨ p i = 1)
    (f : (ι → Bool) → ℝ) (i : F) :
    influence p f i =
      influence (fun i : F => p i) (fun τ => f (pinWord (sureConfig p) F τ)) i := by
  unfold influence
  rw [bernExp_eq_bernExp_pinWord hp]
  exact bernExp_congr _ fun τ => by simp only [coordDeriv_apply, pinWord_update]

/-- The total influence of the coordinates of `F`, if the others are deterministic. -/
theorem sum_influence_eq_sum_influence_pinWord {F : Finset ι}
    (hp : ∀ i ∉ F, p i = 0 ∨ p i = 1) (f : (ι → Bool) → ℝ) :
    ∑ i ∈ F, influence p f i =
      ∑ i : F, influence (fun i : F => p i) (fun τ => f (pinWord (sureConfig p) F τ)) i := by
  rw [← sum_coe_sort F]
  exact sum_congr rfl fun i _ => influence_eq_influence_pinWord hp f i

end BernoulliCube
