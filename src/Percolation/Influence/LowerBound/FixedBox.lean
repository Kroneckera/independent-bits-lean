/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.CenterBounds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Perturbations in the fixed-point box

We control the conditional probabilities and compare the Jacobian to its rational model.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset Metric

namespace Percolation.Influence.LowerBound

/-- Radius `ρ = 10⁻⁹` of the fixed-point box around `(a₀, b₀)`. -/
noncomputable def boxRadius : ℝ := (10 : ℝ) ^ (-9 : ℤ)

/-- The closed box `|a - a₀| ≤ 10⁻⁹` and `|b - b₀| ≤ 10⁻⁹`. -/
def FixedBox (a b : ℝ) : Prop :=
  |a - a0| ≤ boxRadius ∧ |b - b0| ≤ boxRadius

/-- The reference box has positive radius. -/
theorem boxRadius_pos : 0 < boxRadius := by
  unfold boxRadius
  positivity

/-- Weights in `FixedBox` are nonnegative and sum to `1`. -/
theorem symThreeWeight_nonneg_of_fixedBox {a b : ℝ} (h : FixedBox a b) (v : Fin 5) :
    0 ≤ symThreeWeight a b v := by
  rcases h with ⟨ha, hb⟩
  rw [abs_le] at ha hb
  have hr : boxRadius = 1 / (10 ^ 9 : ℝ) := by unfold boxRadius; norm_num
  rw [hr] at ha hb
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp only [symThreeWeight, a0, b0, a0Nat, b0Nat, D0Nat] at ha hb ⊢ <;>
    norm_num at ha hb ⊢ <;> linarith

/-- The `L¹` distance between `symThreeWeight a₁ b₁` and `symThreeWeight a₂ b₂` is at most
`2 |a₁ - a₂| + 2 |b₁ - b₂|`. -/
theorem sum_abs_symThreeWeight_sub (a₁ b₁ a₂ b₂ : ℝ) :
    ∑ v : Fin 5, |symThreeWeight a₁ b₁ v - symThreeWeight a₂ b₂ v| ≤
      2 * |a₁ - a₂| + 2 * |b₁ - b₂| := by
  rw [Fin.sum_univ_five]
  simp only [symThreeWeight]
  have h1 : (1 - a₁ - b₁) / 3 - (1 - a₂ - b₂) / 3 = -((a₁ - a₂) + (b₁ - b₂)) / 3 := by ring
  rw [h1, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have htri : |(a₁ - a₂) + (b₁ - b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := abs_add_le _ _
  linarith

/-- Summing a product over the coordinates other than `j`, with `σ j = v` fixed, factors into the
coordinate sums: the fibre `σ j = v` is a product space. -/
private theorem tcc_fiber_sum_prod (w : Fin 10 → Fin 5 → ℝ) (j : Fin 10) (v : Fin 5) :
    ∑ σ : Fin 10 → Fin 5, (if σ j = v then (1 : ℝ) else 0) * ∏ k ∈ univ.erase j, w k (σ k) =
      ∏ k ∈ univ.erase j, ∑ x : Fin 5, w k x := by
  classical
  let w' : Fin 10 → Fin 5 → ℝ := fun k x => if k = j then (if x = v then 1 else 0) else w k x
  have hprod : ∀ σ : Fin 10 → Fin 5, ∏ k, w' k (σ k) =
      (if σ j = v then (1 : ℝ) else 0) * ∏ k ∈ univ.erase j, w k (σ k) := by
    intro σ
    rw [← Finset.mul_prod_erase univ (fun k => w' k (σ k)) (Finset.mem_univ j)]
    congr 1
    · simp [w']
    · exact Finset.prod_congr rfl fun k hk => by simp [w', Finset.ne_of_mem_erase hk]
  calc ∑ σ : Fin 10 → Fin 5, (if σ j = v then (1 : ℝ) else 0) * ∏ k ∈ univ.erase j, w k (σ k)
      = ∑ σ : Fin 10 → Fin 5, ∏ k, w' k (σ k) := Finset.sum_congr rfl fun σ _ => (hprod σ).symm
    _ = ∏ k, ∑ x : Fin 5, w' k x := (Fintype.prod_sum w').symm
    _ = (∑ x : Fin 5, w' j x) * ∏ k ∈ univ.erase j, ∑ x : Fin 5, w' k x :=
        (Finset.mul_prod_erase univ (fun k => ∑ x : Fin 5, w' k x) (Finset.mem_univ j)).symm
    _ = ∏ k ∈ univ.erase j, ∑ x : Fin 5, w k x := by
        rw [show ∑ x : Fin 5, w' j x = 1 by simp [w'], one_mul]
        exact Finset.prod_congr rfl fun k hk => by simp [w', Finset.ne_of_mem_erase hk]

/-- A pointwise estimate: the difference of two products, weighted by a nonnegative factor. -/
private theorem tcc_abs_step (pa qa X Y R : ℝ) (hpa : 0 ≤ pa) (hY : 0 ≤ Y) (hR : 0 ≤ R) :
    |pa * X - qa * Y| * R ≤ pa * (|X - Y| * R) + |pa - qa| * (Y * R) := by
  have e : pa * X - qa * Y = pa * (X - Y) + (pa - qa) * Y := by ring
  have htri : |pa * X - qa * Y| ≤ pa * |X - Y| + |pa - qa| * Y := by
    rw [e]
    calc |pa * (X - Y) + (pa - qa) * Y| ≤ |pa * (X - Y)| + |(pa - qa) * Y| := abs_add_le _ _
      _ = pa * |X - Y| + |pa - qa| * Y := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpa, abs_of_nonneg hY]
  calc |pa * X - qa * Y| * R ≤ (pa * |X - Y| + |pa - qa| * Y) * R :=
        mul_le_mul_of_nonneg_right htri hR
    _ = pa * (|X - Y| * R) + |pa - qa| * (Y * R) := by ring

/-- Fibre identity for one coordinate `a` added to the telescoping set `T`. -/
private theorem tcc_fiber_insert (p q : Fin 5 → ℝ) (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1)
    (j : Fin 10) (v : Fin 5) (a : Fin 10) (T : Finset (Fin 10)) (haU : a ∈ univ.erase j)
    (hsub' : T ⊆ (univ.erase j).erase a) :
    ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
        |p (σ a) - q (σ a)| * ((∏ k ∈ T, q (σ k)) *
          ∏ k ∈ univ.erase j \ insert a T, p (σ k)) = ∑ w : Fin 5, |p w - q w| := by
  have hw := tcc_fiber_sum_prod
    (fun k x => if k = a then |p x - q x| else if k ∈ T then q x else p x) j v
  have hfilT : ((univ.erase j).erase a).filter (fun k => k ∈ T) = T := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub']
  have hfilN : ((univ.erase j).erase a).filter (fun k => ¬ k ∈ T) =
      univ.erase j \ insert a T := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, fun h => h.elim h1 h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨fun e => h3 (Or.inl e), h2⟩, fun hT => h3 (Or.inr hT)⟩
  have hterm : ∀ σ : Fin 10 → Fin 5, ∏ k ∈ univ.erase j,
      (if k = a then |p (σ k) - q (σ k)| else if k ∈ T then q (σ k) else p (σ k)) =
      |p (σ a) - q (σ a)| * ((∏ k ∈ T, q (σ k)) *
        ∏ k ∈ univ.erase j \ insert a T, p (σ k)) := by
    intro σ
    have hA : ∏ k ∈ (univ.erase j).erase a,
        (if k = a then |p (σ k) - q (σ k)| else if k ∈ T then q (σ k) else p (σ k)) =
        ∏ k ∈ (univ.erase j).erase a, (if k ∈ T then q (σ k) else p (σ k)) :=
      Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [← Finset.mul_prod_erase (univ.erase j) _ haU, hA, Finset.prod_ite, hfilT, hfilN]
    simp
  have hR : ∏ k ∈ univ.erase j, ∑ x : Fin 5,
      (if k = a then |p x - q x| else if k ∈ T then q x else p x) = ∑ w : Fin 5, |p w - q w| := by
    rw [← Finset.mul_prod_erase (univ.erase j) _ haU, Finset.prod_eq_one, mul_one]
    · simp
    · intro k hk
      have hka : k ≠ a := Finset.ne_of_mem_erase hk
      by_cases hT : k ∈ T
      · simp [hka, hT, hq1]
      · simp [hka, hT, hp1]
  rw [Finset.sum_filter]
  calc ∑ σ : Fin 10 → Fin 5, (if σ j = v then
          |p (σ a) - q (σ a)| * ((∏ k ∈ T, q (σ k)) *
            ∏ k ∈ univ.erase j \ insert a T, p (σ k)) else 0)
      = ∑ σ : Fin 10 → Fin 5, (if σ j = v then (1 : ℝ) else 0) *
          ∏ k ∈ univ.erase j, (if k = a then |p (σ k) - q (σ k)| else
            if k ∈ T then q (σ k) else p (σ k)) :=
        Finset.sum_congr rfl fun σ _ => by rw [hterm σ]; split_ifs <;> simp
    _ = ∏ k ∈ univ.erase j, ∑ x : Fin 5,
          (if k = a then |p x - q x| else if k ∈ T then q x else p x) := hw
    _ = ∑ w : Fin 5, |p w - q w| := hR

/-- Telescoping bound on the fibre `σ j = v`. -/
private theorem tcc_fiber_telescope (p q : Fin 5 → ℝ) (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hp1 : ∑ w, p w = 1) (hq1 : ∑ w, q w = 1) (j : Fin 10) (v : Fin 5)
    (T : Finset (Fin 10)) : T ⊆ univ.erase j →
      ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
          |(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| * ∏ k ∈ univ.erase j \ T, p (σ k) ≤
        (T.card : ℝ) * ∑ w : Fin 5, |p w - q w| := by
  refine Finset.induction_on T ?_ ?_
  · intro _
    simp
  · intro a T haT ih hsub
    have haU : a ∈ univ.erase j := hsub (Finset.mem_insert_self a T)
    have hTU : T ⊆ univ.erase j := fun k hk => hsub (Finset.mem_insert_of_mem hk)
    have hsub' : T ⊆ (univ.erase j).erase a := fun k hk =>
      Finset.mem_erase.2 ⟨fun h => haT (h ▸ hk), hTU hk⟩
    have ha' : a ∈ univ.erase j \ T := Finset.mem_sdiff.2 ⟨haU, haT⟩
    have hset : (univ.erase j \ T).erase a = univ.erase j \ insert a T := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, fun h => h.elim h1 h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨fun e => h3 (Or.inl e), h2, fun hT => h3 (Or.inr hT)⟩
    have hsplit : ∀ σ : Fin 10 → Fin 5,
        ∏ k ∈ univ.erase j \ T, p (σ k) = p (σ a) * ∏ k ∈ univ.erase j \ insert a T, p (σ k) := by
      intro σ
      rw [← hset, ← Finset.mul_prod_erase (univ.erase j \ T) (fun k => p (σ k)) ha']
    have hpt : ∀ σ : Fin 10 → Fin 5,
        |(∏ k ∈ insert a T, p (σ k)) - ∏ k ∈ insert a T, q (σ k)| *
            ∏ k ∈ univ.erase j \ insert a T, p (σ k) ≤
          p (σ a) * (|(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| *
              ∏ k ∈ univ.erase j \ insert a T, p (σ k)) +
          |p (σ a) - q (σ a)| * ((∏ k ∈ T, q (σ k)) *
              ∏ k ∈ univ.erase j \ insert a T, p (σ k)) := by
      intro σ
      rw [Finset.prod_insert haT, Finset.prod_insert haT]
      exact tcc_abs_step _ _ _ _ _ (hp _) (Finset.prod_nonneg fun k _ => hq _)
        (Finset.prod_nonneg fun k _ => hp _)
    have hfib := tcc_fiber_insert p q hp1 hq1 j v a T haU hsub'
    have hΦ : ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
        p (σ a) * (|(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| *
          ∏ k ∈ univ.erase j \ insert a T, p (σ k)) =
        ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
          |(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| * ∏ k ∈ univ.erase j \ T, p (σ k) :=
      Finset.sum_congr rfl fun σ _ => by rw [hsplit σ]; ring
    calc ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
          |(∏ k ∈ insert a T, p (σ k)) - ∏ k ∈ insert a T, q (σ k)| *
            ∏ k ∈ univ.erase j \ insert a T, p (σ k)
        ≤ ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
            (p (σ a) * (|(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| *
                ∏ k ∈ univ.erase j \ insert a T, p (σ k)) +
              |p (σ a) - q (σ a)| * ((∏ k ∈ T, q (σ k)) *
                ∏ k ∈ univ.erase j \ insert a T, p (σ k))) :=
          Finset.sum_le_sum fun σ _ => hpt σ
      _ = ∑ σ ∈ univ.filter (fun σ : Fin 10 → Fin 5 => σ j = v),
            |(∏ k ∈ T, p (σ k)) - ∏ k ∈ T, q (σ k)| * ∏ k ∈ univ.erase j \ T, p (σ k) +
          ∑ w : Fin 5, |p w - q w| := by
        rw [Finset.sum_add_distrib, hΦ, hfib]
      _ ≤ (T.card : ℝ) * ∑ w : Fin 5, |p w - q w| + ∑ w : Fin 5, |p w - q w| :=
          add_le_add (ih hTU) le_rfl
      _ = ((insert a T).card : ℝ) * ∑ w : Fin 5, |p w - q w| := by
          rw [Finset.card_insert_of_notMem haT]
          push_cast
          ring

/-- Multilinear `L¹` perturbation bound for `tenCopyCondProb`. -/
theorem abs_tenCopyCondProb_sub_le {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : ∀ v, 0 ≤ symThreeWeight a₁ b₁ v) (h₂ : ∀ v, 0 ≤ symThreeWeight a₂ b₂ v)
    (j : Fin 10) (u v : Fin 5) :
    |tenCopyCondProb a₁ b₁ j u v - tenCopyCondProb a₂ b₂ j u v| ≤
      9 * ∑ w : Fin 5, |symThreeWeight a₁ b₁ w - symThreeWeight a₂ b₂ w| := by
  have key := tcc_fiber_telescope (symThreeWeight a₁ b₁) (symThreeWeight a₂ b₂) h₁ h₂
    (sum_symThreeWeight a₁ b₁) (sum_symThreeWeight a₂ b₂) j v (univ.erase j) subset_rfl
  have hcard : ((univ.erase j).card : ℝ) = 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    norm_num
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, hcard] at key
  unfold tenCopyCondProb
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun σ _ => ?_) key)
  rw [← sub_mul, abs_mul]
  have hI : |(if tenCopyOut σ = u then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  exact mul_le_of_le_one_right (abs_nonneg _) hI

/-- Perturbation of `tenCopyMat` across `FixedBox`: each entry varies by at most `72 · 10⁻⁹`. -/
theorem abs_tenCopyMat_sub_center_le {a b : ℝ} (h : FixedBox a b) (j : Fin 10) (u v : Fin 4) :
    |tenCopyMat a b j u v - tenCopyMat a0 b0 j u v| ≤ 72 * boxRadius := by
  have h0 : FixedBox a0 b0 := by
    refine ⟨?_, ?_⟩ <;> simp [boxRadius_pos.le]
  have hL1 : ∑ w : Fin 5, |symThreeWeight a b w - symThreeWeight a0 b0 w| ≤ 4 * boxRadius := by
    have := sum_abs_symThreeWeight_sub a b a0 b0
    linarith [h.1, h.2]
  have hc1 := abs_tenCopyCondProb_sub_le (symThreeWeight_nonneg_of_fixedBox h)
    (symThreeWeight_nonneg_of_fixedBox h0) j u.succ v.succ
  have hc0 := abs_tenCopyCondProb_sub_le (symThreeWeight_nonneg_of_fixedBox h)
    (symThreeWeight_nonneg_of_fixedBox h0) j u.succ 0
  have heq : tenCopyMat a b j u v - tenCopyMat a0 b0 j u v =
      (tenCopyCondProb a b j u.succ v.succ - tenCopyCondProb a0 b0 j u.succ v.succ) -
      (tenCopyCondProb a b j u.succ 0 - tenCopyCondProb a0 b0 j u.succ 0) := by
    simp only [tenCopyMat]; ring
  rw [heq]
  have htri := abs_sub
    (tenCopyCondProb a b j u.succ v.succ - tenCopyCondProb a0 b0 j u.succ v.succ)
    (tenCopyCondProb a b j u.succ 0 - tenCopyCondProb a0 b0 j u.succ 0)
  linarith

/-- **Matrix approximation throughout `FixedBox`**: every entry of `H_r(a, b)` lies within `10⁻⁶`
of `K_r`. -/
theorem abs_tenCopyMat_sub_KMat_le {a b : ℝ} (h : FixedBox a b) (r u v : Fin 4) :
    |tenCopyMat a b (roleIndex r) u v - KMat r u v| ≤ 1 / (10 ^ 6 : ℝ) := by
  have h1 := abs_tenCopyMat_sub_center_le h (roleIndex r) u v
  have h2 := abs_tenCopyMat_a0_b0_sub_K_le r u v
  have htri := abs_sub_le (tenCopyMat a b (roleIndex r) u v)
    (tenCopyMat a0 b0 (roleIndex r) u v) (KMat r u v)
  have hnum : 72 * boxRadius + 1 / (2 * (10 ^ 6 : ℝ)) ≤ 1 / (10 ^ 6 : ℝ) := by
    unfold boxRadius
    norm_num
  linarith

/-! ### Exact rational reference Jacobian `J_K` and its inverse `(I - J_K)⁻¹` -/

/-- Exact rational Jacobian `J_K` built from `KInt` (denominators `10⁶`). -/
def JQ : Fin 2 → Fin 2 → ℚ
  | 0, 0 => 1076899 / 1000000
  | 0, 1 => 833529 / 1000000
  | 1, 0 => 1129508 / 1000000
  | 1, 1 => 1137452 / 1000000

/-- Exact rational inverse `M = (I - J_K)⁻¹`. -/
def MQ : Fin 2 → Fin 2 → ℚ
  | 0, 0 => 2147687500 / 14545433631
  | 0, 1 => -4341296875 / 4848477877
  | 1, 0 => -17648562500 / 14545433631
  | 1, 1 => 400515625 / 4848477877

/-- Real casts of `JQ` and `MQ`. -/
noncomputable def JR (i k : Fin 2) : ℝ := (JQ i k : ℝ)
/-- Real cast of the rational `2 × 2` Jacobian approximation `MQ`. -/
noncomputable def MR (i k : Fin 2) : ℝ := (MQ i k : ℝ)

/-- Multiplicity `n = (1, 3, 3, 3)` of each of the four representative roles. -/
def roleMult : Fin 4 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 3

/-- Contribution of a row `r : Fin 4 → ℝ` to the `(a, -b)` Jacobian: `(r₃ - r̄, r̄)`. -/
noncomputable def rowJac (row : Fin 4 → ℝ) : Fin 2 → ℝ
  | 0 => row 3 - (row 0 + row 1 + row 2) / 3
  | 1 => (row 0 + row 1 + row 2) / 3

/-- The exact `(a, -b)` Jacobian of `tenCopyProb` at `(a, b)`, written in terms of `tenCopyMat`. -/
noncomputable def jacMat (a b : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, k => ∑ r : Fin 4, (roleMult r : ℝ) * rowJac (fun v => tenCopyMat a b (roleIndex r) 3 v) k
  | 1, k => ∑ r : Fin 4, (roleMult r : ℝ) *
      rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b (roleIndex r) u v) k

/-- `JR` matches the `KMat` formula for `jacMat`. -/
theorem JR_eq_KMat (i k : Fin 2) :
    JR i k = match i with
      | 0 => ∑ r : Fin 4, (roleMult r : ℝ) * rowJac (fun v => KMat r 3 v) k
      | 1 => ∑ r : Fin 4, (roleMult r : ℝ) *
          rowJac (fun v => ∑ u : Fin 4, KMat r u v) k := by
  have hq : ∀ i' k' : Fin 2, JQ i' k' = match i' with
      | 0 => ∑ r : Fin 4, (roleMult r : ℚ) *
          match k' with
          | 0 => (KInt r 3 3 : ℚ) / 10 ^ 6 -
              ((KInt r 3 0 : ℚ) / 10 ^ 6 + (KInt r 3 1 : ℚ) / 10 ^ 6 +
                (KInt r 3 2 : ℚ) / 10 ^ 6) / 3
          | 1 => ((KInt r 3 0 : ℚ) / 10 ^ 6 + (KInt r 3 1 : ℚ) / 10 ^ 6 +
              (KInt r 3 2 : ℚ) / 10 ^ 6) / 3
      | 1 => ∑ r : Fin 4, (roleMult r : ℚ) *
          match k' with
          | 0 => (∑ u : Fin 4, (KInt r u 3 : ℚ) / 10 ^ 6) -
              ((∑ u : Fin 4, (KInt r u 0 : ℚ) / 10 ^ 6) +
                (∑ u : Fin 4, (KInt r u 1 : ℚ) / 10 ^ 6) +
                (∑ u : Fin 4, (KInt r u 2 : ℚ) / 10 ^ 6)) / 3
          | 1 => ((∑ u : Fin 4, (KInt r u 0 : ℚ) / 10 ^ 6) +
              (∑ u : Fin 4, (KInt r u 1 : ℚ) / 10 ^ 6) +
              (∑ u : Fin 4, (KInt r u 2 : ℚ) / 10 ^ 6)) / 3 := by
    intro i' k'
    fin_cases i' <;> fin_cases k' <;>
      simp only [JQ, Fin.sum_univ_four, roleMult, KInt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> norm_num
  have hcast := congrArg (Rat.cast (K := ℝ)) (hq i k)
  fin_cases i <;> fin_cases k <;>
    simpa only [JR, KMat, rowJac, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_add,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hcast

/-- Algebraic inverse identity: `MQ * (I - JQ) = I`. -/
theorem MR_mul_sub_JR (i k : Fin 2) :
    MR i 0 * ((if (0 : Fin 2) = k then 1 else 0) - JR 0 k) +
      MR i 1 * ((if (1 : Fin 2) = k then 1 else 0) - JR 1 k) =
      if i = k then 1 else 0 := by
  have hq : MQ i 0 * ((if (0 : Fin 2) = k then 1 else 0) - JQ 0 k) +
      MQ i 1 * ((if (1 : Fin 2) = k then 1 else 0) - JQ 1 k) =
      if i = k then 1 else 0 := by
    fin_cases i <;> fin_cases k <;> norm_num [MQ, JQ]
  have hcast := congrArg (Rat.cast (K := ℝ)) hq
  fin_cases i <;> fin_cases k <;> simpa [MR, JR] using hcast

/-- Left inverse identity: `(I - JQ) * MQ = I`. -/
theorem sub_JR_mul_MR (i k : Fin 2) :
    ((if i = 0 then 1 else 0) - JR i 0) * MR 0 k +
      ((if i = 1 then 1 else 0) - JR i 1) * MR 1 k =
      if i = k then 1 else 0 := by
  have hq : ((if i = 0 then 1 else 0) - JQ i 0) * MQ 0 k +
      ((if i = 1 then 1 else 0) - JQ i 1) * MQ 1 k =
      if i = k then 1 else 0 := by
    fin_cases i <;> fin_cases k <;> norm_num [MQ, JQ]
  have hcast := congrArg (Rat.cast (K := ℝ)) hq
  fin_cases i <;> fin_cases k <;> simpa [MR, JR] using hcast

/-- Operator `ℓ∞` norm bound `‖(I - J_K)⁻¹‖_∞ ≤ 2`. -/
theorem abs_MR_row_sum_le (i : Fin 2) : |MR i 0| + |MR i 1| ≤ 2 := by
  have hq : |MQ i 0| + |MQ i 1| ≤ 2 := by
    fin_cases i <;> norm_num [MQ]
  have hcast : ((|MQ i 0| + |MQ i 1| : ℚ) : ℝ) ≤ (2 : ℚ) := by exact_mod_cast hq
  simpa [MR] using hcast

/-- Entrywise deviation `|jacMat a b i k - JR i k| ≤ 8 · 10⁻⁵` throughout `FixedBox`. -/
theorem abs_jacMat_sub_JR_le {a b : ℝ} (h : FixedBox a b) (i k : Fin 2) :
    |jacMat a b i k - JR i k| ≤ 8 / (10 ^ 5 : ℝ) := by
  have hK := fun r u v => abs_tenCopyMat_sub_KMat_le h r u v
  rw [JR_eq_KMat]
  have hrow : ∀ (f g : Fin 4 → ℝ) (B : ℝ), (∀ v, |f v - g v| ≤ B) → ∀ k',
      |rowJac f k' - rowJac g k'| ≤ 2 * B := by
    intro f g B hB k'
    fin_cases k'
    · simp only [rowJac]
      have : (f 3 - (f 0 + f 1 + f 2) / 3) - (g 3 - (g 0 + g 1 + g 2) / 3) =
          (f 3 - g 3) - ((f 0 - g 0) + (f 1 - g 1) + (f 2 - g 2)) / 3 := by ring
      rw [this]
      calc |(f 3 - g 3) - ((f 0 - g 0) + (f 1 - g 1) + (f 2 - g 2)) / 3|
          ≤ |f 3 - g 3| + |((f 0 - g 0) + (f 1 - g 1) + (f 2 - g 2)) / 3| := abs_sub _ _
        _ ≤ B + (|f 0 - g 0| + |f 1 - g 1| + |f 2 - g 2|) / 3 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            have t1 := abs_add_le (f 0 - g 0 + (f 1 - g 1)) (f 2 - g 2)
            have t2 := abs_add_le (f 0 - g 0) (f 1 - g 1)
            linarith [hB 3]
        _ ≤ 2 * B := by linarith [hB 0, hB 1, hB 2]
    · simp only [rowJac]
      have : (f 0 + f 1 + f 2) / 3 - (g 0 + g 1 + g 2) / 3 =
          ((f 0 - g 0) + (f 1 - g 1) + (f 2 - g 2)) / 3 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have t1 := abs_add_le (f 0 - g 0 + (f 1 - g 1)) (f 2 - g 2)
      have t2 := abs_add_le (f 0 - g 0) (f 1 - g 1)
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
      linarith [hB 0, hB 1, hB 2]
  fin_cases i
  · simp only [jacMat, ← sum_sub_distrib, ← mul_sub]
    calc |∑ r : Fin 4, (roleMult r : ℝ) *
            (rowJac (fun v => tenCopyMat a b (roleIndex r) 3 v) k -
              rowJac (fun v => KMat r 3 v) k)|
        ≤ ∑ r : Fin 4, |(roleMult r : ℝ) *
            (rowJac (fun v => tenCopyMat a b (roleIndex r) 3 v) k -
              rowJac (fun v => KMat r 3 v) k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 4, (roleMult r : ℝ) * (2 * (1 / (10 ^ 6 : ℝ))) := by
          refine sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hrow _ _ _ (hK r 3) k) (Nat.cast_nonneg _)
      _ ≤ 8 / (10 ^ 5 : ℝ) := by
          simp only [Fin.sum_univ_four, roleMult]; norm_num
  · simp only [jacMat, ← sum_sub_distrib, ← mul_sub]
    have hsum : ∀ r v, |(∑ u : Fin 4, tenCopyMat a b (roleIndex r) u v) -
        ∑ u : Fin 4, KMat r u v| ≤ 4 * (1 / (10 ^ 6 : ℝ)) := fun r v => by
      rw [← sum_sub_distrib]
      calc |∑ u : Fin 4, (tenCopyMat a b (roleIndex r) u v - KMat r u v)|
          ≤ ∑ u : Fin 4, |tenCopyMat a b (roleIndex r) u v - KMat r u v| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin 4, (1 / (10 ^ 6 : ℝ)) := sum_le_sum fun u _ => hK r u v
        _ = 4 * (1 / (10 ^ 6 : ℝ)) := by simp
    calc |∑ r : Fin 4, (roleMult r : ℝ) *
            (rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b (roleIndex r) u v) k -
              rowJac (fun v => ∑ u : Fin 4, KMat r u v) k)|
        ≤ ∑ r : Fin 4, |(roleMult r : ℝ) *
            (rowJac (fun v => ∑ u : Fin 4, tenCopyMat a b (roleIndex r) u v) k -
              rowJac (fun v => ∑ u : Fin 4, KMat r u v) k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin 4, (roleMult r : ℝ) * (2 * (4 * (1 / (10 ^ 6 : ℝ)))) := by
          refine sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hrow _ _ _ (hsum r) k) (Nat.cast_nonneg _)
      _ = 8 / (10 ^ 5 : ℝ) := by
          simp only [Fin.sum_univ_four, roleMult]; norm_num

end Percolation.Influence.LowerBound
