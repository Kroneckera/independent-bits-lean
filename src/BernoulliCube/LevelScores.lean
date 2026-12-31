/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Coordinate
public import BernoulliCube.Covariance
public import BernoulliCube.Levels

/-!
# Opening scores of coupled levels

In the coupling of the levels `0 = ℓ 0 ≤ … ≤ ℓ L < 1` (`BernoulliCube.Levels`) a *window* runs from
a level `u = ℓ a` to the next level `v = ℓ (a + 1)`. The score `Zᵢ` of the coordinate `i` in the
window is `1 / (v - u)` when `i` opens in the window, `-1 / (1 - v)` when `i` is still closed at its
top, and `0` when `i` is open at its bottom (`levelScore`). For markers `gᵢ` read at the bottom of
the window, `scoreSum ℓ a g` is `H = ∑ᵢ gᵢ Zᵢ`. See `GUIDE.md`, section 20.

* `bernExp_mul_levelScore_eq_zero`: a score is centered given the other bits.
* `bernExp_scoreSum_mul_scoreSum`: score sums of different windows are orthogonal, for any markers.
* `bernExp_scoreSum_sq`: `E H ^ 2 = (1 / (v - u) + 1 / (1 - v)) ∑ᵢ E_u gᵢ ^ 2` for markers `gᵢ` that
  do not read `i`; `bernExp_sum_scoreSum_sq` is the form for a sum over windows.
* `bernExp_mul_scoreSum`: **the pairing**. For `F` read at a level `q = ℓ b ≥ v`,
  `E[F H] = (1 - q) / (1 - v) ∑ᵢ E[gᵢ Dᵢ F]`.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} {L : ℕ}

/-! ### The score of a coordinate -/

/-- The score `Zᵢ` of the coordinate `i` in the window from `ℓ a` to `ℓ (a + 1)`:
`1 / (ℓ (a + 1) - ℓ a)` when `i` opens in the window, `-1 / (1 - ℓ (a + 1))` when it is still
closed at `ℓ (a + 1)`, and `0` when it is open at `ℓ a`. -/
noncomputable def levelScore (ℓ : ℕ → ℝ) (a : ℕ) (ξ : ι × Fin L → Bool) (i : ι) : ℝ :=
  if levelConfig a ξ i then 0
  else if levelConfig (a + 1) ξ i then (ℓ (a + 1) - ℓ a)⁻¹ else -(1 - ℓ (a + 1))⁻¹

/-- Unfolding of `levelScore`. -/
theorem levelScore_def (ℓ : ℕ → ℝ) (a : ℕ) (ξ : ι × Fin L → Bool) (i : ι) :
    levelScore ℓ a ξ i = if levelConfig a ξ i then 0
      else if levelConfig (a + 1) ξ i then (ℓ (a + 1) - ℓ a)⁻¹ else -(1 - ℓ (a + 1))⁻¹ :=
  rfl

/-- The score of the bit `(i, a)`, for a coordinate `i` closed at the level `ℓ a`. -/
private noncomputable def stepScore (ℓ : ℕ → ℝ) (a : ℕ) (b : Bool) : ℝ :=
  if b then (ℓ (a + 1) - ℓ a)⁻¹ else -(1 - ℓ (a + 1))⁻¹

private theorem levelScore_eq_mul (ℓ : ℕ → ℝ) {a : ℕ} (ha : a < L) (ξ : ι × Fin L → Bool) (i : ι) :
    levelScore ℓ a ξ i =
      stepScore ℓ a (ξ (i, ⟨a, ha⟩)) * if levelConfig a ξ i then 0 else 1 := by
  rw [levelScore, stepScore, levelConfig_succ ha]
  cases levelConfig a ξ i <;> simp

/-- The score of a bit is centered. -/
private theorem mean_stepScore {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a : ℕ} (ha : ℓ a ≠ ℓ (a + 1)) :
    stepBias ℓ a * stepScore ℓ a true + (1 - stepBias ℓ a) * stepScore ℓ a false = 0 := by
  have hu : 1 - ℓ a ≠ 0 := sub_ne_zero.2 (h1 a).symm
  have hv : 1 - ℓ (a + 1) ≠ 0 := sub_ne_zero.2 (h1 (a + 1)).symm
  have hvu : ℓ (a + 1) - ℓ a ≠ 0 := sub_ne_zero.2 ha.symm
  simp only [stepBias, stepScore, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- The second moment of the score of a bit, times the probability `1 - ℓ a` of its window. -/
private theorem mean_stepScore_sq {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a : ℕ}
    (ha : ℓ a ≠ ℓ (a + 1)) :
    (1 - ℓ a) * (stepBias ℓ a * stepScore ℓ a true ^ 2 +
      (1 - stepBias ℓ a) * stepScore ℓ a false ^ 2) =
      (ℓ (a + 1) - ℓ a)⁻¹ + (1 - ℓ (a + 1))⁻¹ := by
  have hu : 1 - ℓ a ≠ 0 := sub_ne_zero.2 (h1 a).symm
  have hv : 1 - ℓ (a + 1) ≠ 0 := sub_ne_zero.2 (h1 (a + 1)).symm
  have hvu : ℓ (a + 1) - ℓ a ≠ 0 := sub_ne_zero.2 ha.symm
  simp only [stepBias, stepScore, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

/-- Two bit vectors that agree off the bit `(i, c)` have the same configurations at the levels
`ℓ k`, `k ≤ c`. -/
private theorem levelConfig_eq_of_eqOn_compl {c : ℕ} (hc : c < L) {i : ι}
    {ξ ξ' : ι × Fin L → Bool} (h : ∀ e ∈ ({(i, ⟨c, hc⟩)}ᶜ : Set (ι × Fin L)), ξ e = ξ' e) {k : ℕ}
    (hk : k ≤ c) : levelConfig k ξ = levelConfig k ξ' :=
  dependsOn_levelConfig k fun e he => h e fun he' => by
    rw [Set.mem_singleton_iff.1 he'] at he
    exact absurd he (not_lt.2 hk)

/-- Two bit vectors that agree off the row of `i` have the same configurations off `i`. -/
private theorem levelConfig_eq_of_ne {i : ι} {ξ ξ' : ι × Fin L → Bool}
    (h : ∀ e ∈ {e : ι × Fin L | e.1 ≠ i}, ξ e = ξ' e) (k : ℕ) {j : ι} (hj : j ≠ i) :
    levelConfig k ξ j = levelConfig k ξ' j :=
  levelConfig_congr fun m _ => h (j, m) hj

/-- The bits off the row of `i` and those in it. -/
private theorem disjoint_rows (i : ι) :
    Disjoint {e : ι × Fin L | e.1 ≠ i} {e : ι × Fin L | e.1 = i} :=
  Set.disjoint_left.2 fun _ h h' => h h'

variable [Fintype ι] [DecidableEq ι]

/-- **A score is centered given the other bits**: `E[Y Zᵢ] = 0` if `Y` does not read the bit
`(i, a)`. -/
theorem bernExp_mul_levelScore_eq_zero {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a : ℕ} (ha : a < L)
    (ha' : ℓ a ≠ ℓ (a + 1)) (i : ι) {Y : (ι × Fin L → Bool) → ℝ}
    (hY : DependsOn Y ({(i, ⟨a, ha⟩)}ᶜ : Set (ι × Fin L))) :
    bernExp (levelBias ℓ L) (fun ξ => Y ξ * levelScore ℓ a ξ i) = 0 := by
  have hdep : DependsOn (fun ξ : ι × Fin L → Bool => (if levelConfig a ξ i then 0 else 1) * Y ξ)
      ({(i, ⟨a, ha⟩)}ᶜ : Set (ι × Fin L)) := fun ξ ξ' h => by
    simp only [levelConfig_eq_of_eqOn_compl ha h le_rfl, hY h]
  have h := bernExp_comp_apply_mul (levelBias ℓ L) (i, ⟨a, ha⟩) (stepScore ℓ a) hdep
  rw [levelBias_apply, mean_stepScore h1 ha', zero_mul] at h
  rw [← h]
  exact bernExp_congr _ fun ξ => by rw [levelScore_eq_mul ℓ ha]; ring

/-- The second moment of a score: `E Zᵢ ^ 2 = 1 / (v - u) + 1 / (1 - v)`. -/
theorem bernExp_levelScore_sq {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {a : ℕ} (ha : a < L)
    (ha' : ℓ a ≠ ℓ (a + 1)) (i : ι) :
    bernExp (levelBias ℓ L) (fun ξ => levelScore ℓ a ξ i ^ 2) =
      (ℓ (a + 1) - ℓ a)⁻¹ + (1 - ℓ (a + 1))⁻¹ := by
  have hdep : DependsOn (fun ξ : ι × Fin L → Bool => if levelConfig a ξ i then (0 : ℝ) else 1)
      ({(i, ⟨a, ha⟩)}ᶜ : Set (ι × Fin L)) := fun ξ ξ' h => by
    simp only [levelConfig_eq_of_eqOn_compl ha h le_rfl]
  have hpt : ∀ ξ : ι × Fin L → Bool, levelScore ℓ a ξ i ^ 2 =
      stepScore ℓ a (ξ (i, ⟨a, ha⟩)) ^ 2 * if levelConfig a ξ i then 0 else 1 := fun ξ => by
    rw [levelScore_eq_mul ℓ ha, mul_pow]
    split_ifs <;> simp
  rw [bernExp_congr _ hpt]
  refine (bernExp_comp_apply_mul (levelBias ℓ L) (i, ⟨a, ha⟩) (fun b => stepScore ℓ a b ^ 2)
    hdep).trans ?_
  rw [bernExp_levelConfig h0 h1 ha.le fun x : ι → Bool => if x i then (0 : ℝ) else 1,
    bernExp_comp_apply _ i fun b => if b then (0 : ℝ) else 1, levelBias_apply,
    ← mean_stepScore_sq h1 ha']
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-! ### Score sums -/

/-- The score sum `H = ∑ᵢ gᵢ Zᵢ` of the window from `ℓ a` to `ℓ (a + 1)`, with the markers `gᵢ`
read at the level `ℓ a`. -/
noncomputable def scoreSum (ℓ : ℕ → ℝ) (a : ℕ) (g : ι → (ι → Bool) → ℝ)
    (ξ : ι × Fin L → Bool) : ℝ :=
  ∑ i, g i (levelConfig a ξ) * levelScore ℓ a ξ i

omit [DecidableEq ι] in
/-- Unfolding of `scoreSum`. -/
theorem scoreSum_def (ℓ : ℕ → ℝ) (a : ℕ) (g : ι → (ι → Bool) → ℝ) (ξ : ι × Fin L → Bool) :
    scoreSum ℓ a g ξ = ∑ i, g i (levelConfig a ξ) * levelScore ℓ a ξ i :=
  rfl

/-- **Orthogonality of the windows.** The score sums of two windows `a < c` are orthogonal, for any
markers: the markers of the upper window are read at its bottom level `ℓ c`, below the bits that
make its scores. -/
theorem bernExp_scoreSum_mul_scoreSum {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a c : ℕ} (hac : a < c)
    (hc : c < L) (hc' : ℓ c ≠ ℓ (c + 1)) (g g' : ι → (ι → Bool) → ℝ) :
    bernExp (levelBias ℓ L) (fun ξ => scoreSum ℓ a g ξ * scoreSum ℓ c g' ξ) = 0 := by
  simp only [scoreSum_def ℓ c, mul_sum, ← mul_assoc]
  rw [bernExp_finset_sum]
  refine sum_eq_zero fun j _ => bernExp_mul_levelScore_eq_zero h1 hc hc' j fun ξ ξ' h => ?_
  have hle : ∀ k ≤ c, levelConfig k ξ = levelConfig k ξ' := fun k =>
    levelConfig_eq_of_eqOn_compl hc h
  simp only [scoreSum, levelScore, hle a hac.le, hle (a + 1) hac, hle c le_rfl]

/-- **The second moment of a score sum**: with markers that do not read their own coordinate,
`E H ^ 2 = (1 / (v - u) + 1 / (1 - v)) ∑ᵢ E_u gᵢ ^ 2` for the window `u = ℓ a < v = ℓ (a + 1)`. -/
theorem bernExp_scoreSum_sq {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {a : ℕ}
    (ha : a < L) (ha' : ℓ a ≠ ℓ (a + 1)) (g : ι → (ι → Bool) → ℝ)
    (hg : ∀ i, DependsOn (g i) ({i}ᶜ : Set ι)) :
    bernExp (levelBias ℓ L) (fun ξ => scoreSum ℓ a g ξ ^ 2) =
      ((ℓ (a + 1) - ℓ a)⁻¹ + (1 - ℓ (a + 1))⁻¹) *
        ∑ i, bernExp (fun _ => ℓ a) (fun x => g i x ^ 2) := by
  simp only [scoreSum_def]
  rw [bernExp_sum_sq_of_orthogonal, mul_sum]
  · -- the diagonal terms: the marker of `i` and the score of `i` read different rows of bits
    refine sum_congr rfl fun i _ => ?_
    have hG : DependsOn (fun ξ : ι × Fin L → Bool => g i (levelConfig a ξ) ^ 2)
        {e | e.1 ≠ i} := fun ξ ξ' h => by
      simp only [hg i fun j hj => levelConfig_eq_of_ne h a hj]
    have hZ : DependsOn (fun ξ : ι × Fin L → Bool => levelScore ℓ a ξ i ^ 2) {e | e.1 = i} :=
      fun ξ ξ' h => by
        have hi : ∀ k, levelConfig k ξ i = levelConfig k ξ' i := fun k =>
          levelConfig_congr fun m _ => h (i, m) rfl
        simp only [levelScore, hi]
    simp only [mul_pow]
    rw [bernExp_mul_of_dependsOn _ (disjoint_rows i) hG hZ,
      bernExp_levelConfig h0 h1 ha.le fun x => g i x ^ 2, bernExp_levelScore_sq h0 h1 ha ha',
      mul_comm]
  · -- the other terms: the bit `(j, a)` is read by the score of `j` only
    intro i _ j _ hij
    simp only [← mul_assoc]
    refine bernExp_mul_levelScore_eq_zero h1 ha ha' j fun ξ ξ' h => ?_
    have hle : levelConfig a ξ = levelConfig a ξ' := levelConfig_eq_of_eqOn_compl ha h le_rfl
    have hi : levelConfig (a + 1) ξ i = levelConfig (a + 1) ξ' i := levelConfig_congr fun m _ =>
      h (i, m) fun h' => hij (congrArg Prod.fst (Set.mem_singleton_iff.1 h'))
    simp only [levelScore, hle, hi]

/-- **Orthogonal sum of windows**: for distinct windows `a ∈ A` with markers that do not read
their own coordinate, the second moment of `∑_a H_a` is the sum of the second moments. -/
theorem bernExp_sum_scoreSum_sq {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < L ∧ ℓ a ≠ ℓ (a + 1)) (g : ℕ → ι → (ι → Bool) → ℝ)
    (hg : ∀ a ∈ A, ∀ i, DependsOn (g a i) ({i}ᶜ : Set ι)) :
    bernExp (levelBias ℓ L) (fun ξ => (∑ a ∈ A, scoreSum ℓ a (g a) ξ) ^ 2) =
      ∑ a ∈ A, ((ℓ (a + 1) - ℓ a)⁻¹ + (1 - ℓ (a + 1))⁻¹) *
        ∑ i, bernExp (fun _ => ℓ a) (fun x => g a i x ^ 2) := by
  rw [bernExp_sum_sq_of_orthogonal]
  · exact sum_congr rfl fun a ha =>
      bernExp_scoreSum_sq h0 h1 (hA a ha).1 (hA a ha).2 (g a) (hg a ha)
  · intro a ha c hc hac
    rcases lt_or_gt_of_ne hac with h | h
    · exact bernExp_scoreSum_mul_scoreSum h1 h (hA c hc).1 (hA c hc).2 (g a) (g c)
    · simp only [mul_comm (scoreSum ℓ a (g a) _)]
      exact bernExp_scoreSum_mul_scoreSum h1 h (hA a ha).1 (hA a ha).2 (g c) (g a)

/-! ### The pairing -/

/-- The mean of the state of `i` at a level `q = ℓ b ≥ ℓ (a + 1)` times its score in the window `a`:
`(1 - q) / (1 - v)`. -/
private theorem bernExp_bitInd_mul_levelScore {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1)
    {a b : ℕ} (hab : a < b) (hb : b ≤ L) (ha' : ℓ a ≠ ℓ (a + 1)) (i : ι) :
    bernExp (levelBias ℓ L) (fun ξ => bitInd (levelConfig b ξ i) * levelScore ℓ a ξ i) =
      (1 - ℓ b) / (1 - ℓ (a + 1)) := by
  have hv : 1 - ℓ (a + 1) ≠ 0 := sub_ne_zero.2 (h1 (a + 1)).symm
  have hvu : ℓ (a + 1) - ℓ a ≠ 0 := sub_ne_zero.2 ha'.symm
  -- for states `x ≤ y ≤ z` the product is linear in the states
  have hlin : ∀ x y z : Bool, x ≤ y → y ≤ z → ∀ A C : ℝ,
      bitInd z * (if x then 0 else if y then A else -C) =
        A * bitInd y - A * bitInd x - C * bitInd z + C * bitInd y := by
    intro x y z hxy hyz A C
    cases x <;> cases y <;> cases z <;> simp_all [Bool.le_iff_imp]
  have hE : ∀ k ≤ L, bernExp (levelBias ℓ L) (fun ξ => bitInd (levelConfig k ξ i)) = ℓ k :=
    fun k hk => (bernExp_levelConfig h0 h1 hk fun x => bitInd (x i)).trans (bernExp_bit _ i)
  refine (bernExp_congr _ fun ξ => hlin _ _ _ (levelConfig_mono (Nat.le_add_right a 1) ξ i)
    (levelConfig_mono (Nat.succ_le_of_lt hab) ξ i) (ℓ (a + 1) - ℓ a)⁻¹ (1 - ℓ (a + 1))⁻¹).trans ?_
  simp only [bernExp_add, bernExp_sub, bernExp_const_mul, hE a (hab.le.trans hb),
    hE (a + 1) (hab.trans_le hb), hE b hb]
  field_simp
  ring

/-- **The pairing of a score sum**: for a function `F` read at a level `q = ℓ b ≥ ℓ (a + 1)` and
markers that do not read their own coordinate, `E[F H] = (1 - q) / (1 - v) ∑ᵢ E[gᵢ Dᵢ F]`,
`v = ℓ (a + 1)`, in the coupling of the levels. -/
theorem bernExp_mul_scoreSum {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {a b : ℕ}
    (hab : a < b) (hb : b ≤ L) (ha' : ℓ a ≠ ℓ (a + 1)) (g : ι → (ι → Bool) → ℝ)
    (hg : ∀ i, DependsOn (g i) ({i}ᶜ : Set ι)) (F : (ι → Bool) → ℝ) :
    bernExp (levelBias ℓ L) (fun ξ => F (levelConfig b ξ) * scoreSum ℓ a g ξ) =
      (1 - ℓ b) / (1 - ℓ (a + 1)) * ∑ i, bernExp (levelBias ℓ L) (fun ξ =>
        g i (levelConfig a ξ) * coordDeriv F i (levelConfig b ξ)) := by
  have ha : a < L := hab.trans_le hb
  simp only [scoreSum_def, mul_sum]
  rw [bernExp_finset_sum]
  refine sum_congr rfl fun i _ => ?_
  -- `F = F(x with i closed) + xᵢ Dᵢ F`
  have hF : ∀ x : ι → Bool,
      F x = F (Function.update x i false) + bitInd (x i) * coordDeriv F i x := fun x => by
    have hx : Function.update x i (x i) = x := Function.update_eq_self i x
    cases h : x i <;> rw [h] at hx <;> simp [coordDeriv_apply, hx]
  have hsplit : ∀ ξ : ι × Fin L → Bool,
      F (levelConfig b ξ) * (g i (levelConfig a ξ) * levelScore ℓ a ξ i) =
        F (Function.update (levelConfig b ξ) i false) * g i (levelConfig a ξ) *
            levelScore ℓ a ξ i +
          g i (levelConfig a ξ) * coordDeriv F i (levelConfig b ξ) *
            (bitInd (levelConfig b ξ i) * levelScore ℓ a ξ i) := fun ξ => by
    rw [hF (levelConfig b ξ)]
    ring
  -- off the row of `i`, the configurations with `i` reset are the same
  have hupd : ∀ (c : Bool) (ξ ξ' : ι × Fin L → Bool),
      (∀ e ∈ {e : ι × Fin L | e.1 ≠ i}, ξ e = ξ' e) →
        Function.update (levelConfig b ξ) i c = Function.update (levelConfig b ξ') i c :=
    fun c ξ ξ' h => funext fun j => by
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, levelConfig_eq_of_ne h b hj]
  have h2 : bernExp (levelBias ℓ L) (fun ξ => g i (levelConfig a ξ) *
      coordDeriv F i (levelConfig b ξ) * (bitInd (levelConfig b ξ i) * levelScore ℓ a ξ i)) =
        bernExp (levelBias ℓ L) (fun ξ => g i (levelConfig a ξ) *
          coordDeriv F i (levelConfig b ξ)) * ((1 - ℓ b) / (1 - ℓ (a + 1))) := by
    rw [← bernExp_bitInd_mul_levelScore h0 h1 hab hb ha' i]
    refine bernExp_mul_of_dependsOn _ (disjoint_rows i) (fun ξ ξ' h => ?_) fun ξ ξ' h => ?_
    · simp only [coordDeriv_apply, hupd _ ξ ξ' h, hg i fun j hj => levelConfig_eq_of_ne h a hj]
    · have hi : ∀ k, levelConfig k ξ i = levelConfig k ξ' i := fun k =>
        levelConfig_congr fun m _ => h (i, m) rfl
      simp only [levelScore, hi]
  rw [bernExp_congr _ hsplit, bernExp_add, h2, mul_comm, add_eq_right]
  refine bernExp_mul_levelScore_eq_zero h1 ha ha' i fun ξ ξ' h => ?_
  simp only [levelConfig_eq_of_eqOn_compl ha h le_rfl, hupd false ξ ξ' fun e he => h e fun h' =>
    he (congrArg Prod.fst (Set.mem_singleton_iff.1 h'))]

end BernoulliCube
