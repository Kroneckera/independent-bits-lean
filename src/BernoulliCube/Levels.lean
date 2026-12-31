/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Fresh
public import BernoulliCube.Product
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Finitely many coupled levels

The monotone coupling of the Bernoulli laws at finitely many levels `0 = ℓ 0 ≤ ℓ 1 ≤ … ≤ ℓ L < 1` is
a Bernoulli cube on the bits `ι × Fin L`: the bit `(i, k)` has the bias
`(ℓ (k + 1) - ℓ k) / (1 - ℓ k)` (`levelBias`), and the word at the level `ℓ k` has a `1` at `i` when
one of the bits `(i, j)`, `j < k`, is `1` (`levelConfig`). This replaces uniform labels. See
`GUIDE.md`, section 20.

* `bernExp_levelConfig`: the word at the level `ℓ k` has the law of bias `ℓ k`.
* `bernExp_levelConfig_two`: the words at two levels `ℓ a ≤ ℓ b` have the law of `(x, x ⊔ y)` for
  independent `x` of bias `ℓ a` and `y` of bias `(ℓ b - ℓ a) / (1 - ℓ a)`.
* `windowLevels u v n q`: the cut points `0, u 0, v 0, …, u (n - 1), v (n - 1), q` of the windows
  `[u k, v k]` below a top level `q`; `windowIndices n` is the set of the indices `2 k + 1` at which
  the windows start.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} {L : ℕ}

/-! ### The coupling -/

/-- The bias of the step from the level `ℓ k` to the level `ℓ (k + 1)`: the probability that a
coordinate closed at `ℓ k` is open at `ℓ (k + 1)`. -/
noncomputable def stepBias (ℓ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (ℓ (k + 1) - ℓ k) / (1 - ℓ k)

/-- Unfolding of `stepBias`. -/
theorem stepBias_def (ℓ : ℕ → ℝ) (k : ℕ) : stepBias ℓ k = (ℓ (k + 1) - ℓ k) / (1 - ℓ k) :=
  rfl

/-- The biases of the coupling of the levels `ℓ 0, …, ℓ L` on the bits `ι × Fin L`: the bit
`(i, k)` has the bias `stepBias ℓ k`. -/
noncomputable def levelBias (ℓ : ℕ → ℝ) (L : ℕ) : ι × Fin L → ℝ :=
  fun e => stepBias ℓ e.2

/-- Unfolding of `levelBias`. -/
@[simp]
theorem levelBias_apply (ℓ : ℕ → ℝ) (L : ℕ) (e : ι × Fin L) :
    levelBias ℓ L e = stepBias ℓ e.2 :=
  rfl

/-- The biases of the coupling lie in `[0, 1]` when the levels increase and stay below `1`. -/
theorem isBias_levelBias {ℓ : ℕ → ℝ} (hmono : Monotone ℓ) (h1 : ∀ k, ℓ k < 1) :
    IsBias (levelBias (ι := ι) ℓ L) := fun _ =>
  ⟨div_nonneg (sub_nonneg.2 (hmono (Nat.le_succ _))) (sub_nonneg.2 (h1 _).le),
    (div_le_one (sub_pos.2 (h1 _))).2 (sub_le_sub_right (h1 _).le _)⟩

/-- The configuration at the level `ℓ k`: the coordinate `i` is open when one of its bits
`(i, j)`, `j < k`, is open. -/
def levelConfig (k : ℕ) (ξ : ι × Fin L → Bool) (i : ι) : Bool :=
  decide (∃ j : Fin L, (j : ℕ) < k ∧ ξ (i, j) = true)

/-- A coordinate is open at the level `ℓ k` when one of its first `k` bits is open. -/
@[simp]
theorem levelConfig_eq_true {k : ℕ} {ξ : ι × Fin L → Bool} {i : ι} :
    levelConfig k ξ i = true ↔ ∃ j : Fin L, (j : ℕ) < k ∧ ξ (i, j) = true := by
  simp [levelConfig]

/-- The configurations grow with the level. -/
theorem levelConfig_mono {a b : ℕ} (h : a ≤ b) (ξ : ι × Fin L → Bool) :
    levelConfig a ξ ≤ levelConfig b ξ := fun i => by
  simp only [Bool.le_iff_imp, levelConfig_eq_true]
  exact fun ⟨j, hj, hξ⟩ => ⟨j, hj.trans_le h, hξ⟩

/-- Two bit vectors give the same state of the coordinate `i` at the level `ℓ k` when their bits
`(i, m)`, `m < k`, agree. -/
theorem levelConfig_congr {ξ ξ' : ι × Fin L → Bool} {k : ℕ} {i : ι}
    (h : ∀ m : Fin L, (m : ℕ) < k → ξ (i, m) = ξ' (i, m)) :
    levelConfig k ξ i = levelConfig k ξ' i := by
  rw [Bool.eq_iff_iff, levelConfig_eq_true, levelConfig_eq_true]
  exact exists_congr fun m => and_congr_right fun hm => by rw [h m hm]

/-- The configuration at the level `ℓ k` reads only the bits `(i, j)` with `j < k`. -/
theorem dependsOn_levelConfig (k : ℕ) :
    DependsOn (levelConfig (ι := ι) (L := L) k) {e | (e.2 : ℕ) < k} := fun _ _ h =>
  funext fun i => levelConfig_congr fun j hj => h (i, j) hj

/-- One more level opens the coordinate `i` when the bit `(i, a)` is open. -/
theorem levelConfig_succ {a : ℕ} (ha : a < L) (ξ : ι × Fin L → Bool) (i : ι) :
    levelConfig (a + 1) ξ i = (levelConfig a ξ i || ξ (i, ⟨a, ha⟩)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, levelConfig_eq_true, levelConfig_eq_true]
  constructor
  · rintro ⟨j, hj, hξ⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact Or.inl ⟨j, hj, hξ⟩
    · obtain rfl : j = ⟨a, ha⟩ := Fin.ext hj
      exact Or.inr hξ
  · rintro (⟨j, hj, hξ⟩ | hξ)
    · exact ⟨j, Nat.lt_succ_of_lt hj, hξ⟩
    · exact ⟨⟨a, ha⟩, Nat.lt_succ_self a, hξ⟩

/-! ### The law of one level and of two levels -/

/-- The coordinates opened between the levels `ℓ a` and `ℓ b`: `i` is open when one of its bits
`(i, j)`, `a ≤ j < b`, is open. -/
private def windowConfig (a b : ℕ) (ξ : ι × Fin L → Bool) (i : ι) : Bool :=
  decide (∃ j : Fin L, (a ≤ (j : ℕ) ∧ (j : ℕ) < b) ∧ ξ (i, j) = true)

private theorem levelConfig_eq_windowConfig (k : ℕ) (ξ : ι × Fin L → Bool) :
    levelConfig k ξ = windowConfig 0 k ξ := by
  funext i
  simp [levelConfig, windowConfig]

private theorem levelConfig_sup_windowConfig {a b : ℕ} (hab : a ≤ b) (ξ : ι × Fin L → Bool) :
    levelConfig a ξ ⊔ windowConfig a b ξ = levelConfig b ξ := by
  funext i
  rw [Pi.sup_apply, Bool.eq_iff_iff]
  simp only [levelConfig, windowConfig, Bool.sup_eq_bor, Bool.or_eq_true, decide_eq_true_eq,
    ← exists_or, ← or_and_right]
  exact exists_congr fun j => and_congr_left fun _ => by omega

/-- The factors `1 - stepBias ℓ m`, `a ≤ m < b`, telescope to `(1 - ℓ b) / (1 - ℓ a)`. -/
private theorem prod_Ico_one_sub_stepBias {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a b : ℕ}
    (hab : a ≤ b) : ∏ m ∈ Ico a b, (1 - stepBias ℓ m) = (1 - ℓ b) / (1 - ℓ a) := by
  have h : ∀ j, 1 - ℓ j ≠ 0 := fun j => sub_ne_zero.2 (h1 j).symm
  induction b, hab using Nat.le_induction with
  | base => rw [Ico_self, prod_empty, div_self (h a)]
  | succ b hab ih =>
    rw [prod_Ico_succ_top hab, ih, stepBias, one_sub_div (h b), sub_sub_sub_cancel_right,
      mul_comm, div_mul_div_cancel₀ (h b)]

variable [Fintype ι] [DecidableEq ι]

/-- The coordinates opened between two levels have the law of bias `(ℓ b - ℓ a) / (1 - ℓ a)`. -/
private theorem bernExp_windowConfig {ℓ : ℕ → ℝ} (h1 : ∀ j, ℓ j ≠ 1) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ L) (F : (ι → Bool) → ℝ) :
    bernExp (levelBias ℓ L) (fun ξ => F (windowConfig a b ξ)) =
      bernExp (fun _ => (ℓ b - ℓ a) / (1 - ℓ a)) F := by
  refine (bernExp_comp_blocks (levelBias ℓ L)
    (fun _ y => decide (∃ j : Fin L, (a ≤ (j : ℕ) ∧ (j : ℕ) < b) ∧ y j = true)) F).trans ?_
  refine congrArg (bernExp · F) (funext fun i => ?_)
  have hc : {y : Fin L → Bool | decide (∃ j : Fin L, (a ≤ (j : ℕ) ∧ (j : ℕ) < b) ∧ y j = true) =
      true} = {y | ∀ j ∈ ({j : Fin L | a ≤ (j : ℕ) ∧ (j : ℕ) < b} : Finset (Fin L)),
        y j = false}ᶜ := by
    ext y
    simp [and_assoc]
  have hIco : ({m ∈ range L | a ≤ m ∧ m < b} : Finset ℕ) = Ico a b := by
    ext m
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hc, bernProb_compl, bernProb_forall_mem_false, prod_filter]
  simp only [levelBias_apply]
  rw [Fin.prod_univ_eq_prod_range (fun m => if a ≤ m ∧ m < b then 1 - stepBias ℓ m else 1),
    ← prod_filter, hIco, prod_Ico_one_sub_stepBias h1 hab,
    one_sub_div (sub_ne_zero.2 (h1 a).symm), sub_sub_sub_cancel_left]

/-- **The law of a level.** With `ℓ 0 = 0`, the configuration at the level `ℓ k`, `k ≤ L`, has the
Bernoulli law of bias `ℓ k`. -/
theorem bernExp_levelConfig {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {k : ℕ}
    (hk : k ≤ L) (F : (ι → Bool) → ℝ) :
    bernExp (levelBias ℓ L) (fun ξ => F (levelConfig k ξ)) = bernExp (fun _ => ℓ k) F := by
  simp only [levelConfig_eq_windowConfig]
  rw [bernExp_windowConfig h1 k.zero_le hk, h0, sub_zero, sub_zero, div_one]

/-- **The law of two levels.** With `ℓ 0 = 0`, the configurations at the levels `ℓ a ≤ ℓ b`,
`a ≤ b ≤ L`, have the law of `(x, x ⊔ y)` for independent `x` of bias `ℓ a` and `y` of bias
`(ℓ b - ℓ a) / (1 - ℓ a)`. -/
theorem bernExp_levelConfig_two {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ L) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    bernExp (levelBias ℓ L) (fun ξ => F (levelConfig a ξ) (levelConfig b ξ)) =
      bernExp (fun _ => ℓ a) fun x =>
        bernExp (fun _ => (ℓ b - ℓ a) / (1 - ℓ a)) fun y => F x (x ⊔ y) := by
  -- the bits below `a` and those between `a` and `b` are independent
  have hfresh := bernExp_fresh (levelBias ℓ L) (levelConfig a) (fun _ => {e | (e.2 : ℕ) < a})
    (fun _ _ => 1) (fun x ξ => F x (x ⊔ windowConfig a b ξ))
    (fun w ξ ξ' h => by simp only [dependsOn_levelConfig a h])
    fun w ξ ξ' h => by
      have hw : windowConfig a b ξ = windowConfig a b ξ' := funext fun i => by
        unfold windowConfig
        rw [decide_eq_decide]
        exact exists_congr fun j => and_congr_right fun hj => by rw [h (i, j) (not_lt.2 hj.1)]
      simp only [hw]
  simp only [one_mul, levelConfig_sup_windowConfig hab] at hfresh
  rw [hfresh, ← bernExp_levelConfig h0 h1 (hab.trans hb)]
  exact bernExp_congr _ fun ξ =>
    bernExp_windowConfig h1 hab hb fun y => F (levelConfig a ξ) (levelConfig a ξ ⊔ y)

/-! ### Cut points of windows -/

/-- The cut points of the windows `[u k, v k]`, `k < n`, below the top level `q`: `0`, then
`u 0, v 0, u 1, v 1, …, u (n - 1), v (n - 1)`, then `q` from the index `2 n + 1` on. The window
`k` runs from the index `2 k + 1` to `2 k + 2`. -/
noncomputable def windowLevels (u v : ℕ → ℝ) (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k < 2 * n + 1 then (if k % 2 = 1 then u (k / 2) else v (k / 2 - 1))
  else q

/-- The first cut point is `0`. -/
@[simp]
theorem windowLevels_zero (u v : ℕ → ℝ) (n : ℕ) (q : ℝ) : windowLevels u v n q 0 = 0 := by
  simp [windowLevels]

/-- The window `k < n` starts at the index `2 k + 1`. -/
theorem windowLevels_bot (u v : ℕ → ℝ) {n k : ℕ} (hk : k < n) (q : ℝ) :
    windowLevels u v n q (2 * k + 1) = u k := by
  rw [windowLevels, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  congr 1
  omega

/-- The window `k < n` ends at the index `2 k + 2`. -/
theorem windowLevels_top (u v : ℕ → ℝ) {n k : ℕ} (hk : k < n) (q : ℝ) :
    windowLevels u v n q (2 * k + 2) = v k := by
  rw [windowLevels, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1
  omega

/-- The top level sits at the indices from `2 n + 1` on. -/
theorem windowLevels_of_le (u v : ℕ → ℝ) {n k : ℕ} (hk : 2 * n + 1 ≤ k) (q : ℝ) :
    windowLevels u v n q k = q := by
  rw [windowLevels, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The cut points increase when the windows increase from `0` to `q`. -/
theorem monotone_windowLevels {u v : ℕ → ℝ} {n : ℕ} {q : ℝ} (hu0 : 0 ≤ u 0)
    (huv : ∀ k < n, u k ≤ v k) (hvu : ∀ k, k + 1 < n → v k ≤ u (k + 1))
    (hvq : ∀ k < n, v k ≤ q) (hq : 0 ≤ q) : Monotone (windowLevels u v n q) := by
  refine monotone_nat_of_le_succ fun m => ?_
  obtain _ | m := m
  · rw [windowLevels_zero]
    rcases n.eq_zero_or_pos with rfl | hn
    · rwa [windowLevels_of_le u v (by omega)]
    · rwa [show 0 + 1 = 2 * 0 + 1 from rfl, windowLevels_bot u v hn]
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · rcases lt_or_ge j n with hj | hj
    · rw [windowLevels_bot u v hj, windowLevels_top u v hj]
      exact huv j hj
    · rw [windowLevels_of_le u v (by omega), windowLevels_of_le u v (by omega)]
  · rw [show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by ring, show 2 * j + 1 + 1 = 2 * j + 2 from rfl]
    rcases lt_or_ge j n with hj | hj
    · rw [windowLevels_top u v hj]
      rcases lt_or_ge (j + 1) n with hj' | hj'
      · rw [windowLevels_bot u v hj']
        exact hvu j hj'
      · rw [windowLevels_of_le u v (by omega)]
        exact hvq j hj
    · rw [windowLevels_of_le u v (by omega), windowLevels_of_le u v (by omega)]

/-- Increasing cut points lie below the top level. -/
theorem windowLevels_le {u v : ℕ → ℝ} {n : ℕ} {q : ℝ} (h : Monotone (windowLevels u v n q))
    (k : ℕ) : windowLevels u v n q k ≤ q :=
  (h (le_max_left k (2 * n + 1))).trans_eq (windowLevels_of_le u v (le_max_right _ _) q)

/-- The indices `2 k + 1`, `k < n`, at which the windows start. -/
def windowIndices (n : ℕ) : Finset ℕ :=
  (range n).image fun k => 2 * k + 1

/-- Membership in `windowIndices`. -/
theorem mem_windowIndices {n a : ℕ} : a ∈ windowIndices n ↔ ∃ k < n, 2 * k + 1 = a := by
  simp [windowIndices]

/-- A sum over the starting indices is a sum over the windows. -/
theorem sum_windowIndices {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ a ∈ windowIndices n, f a = ∑ k ∈ range n, f (2 * k + 1) :=
  sum_image fun _ _ _ _ h => by omega

end BernoulliCube
