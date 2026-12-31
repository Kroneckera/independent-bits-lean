/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Undecidability.Moments.Basic
public import PosetLaws.Undecidability.Moments.Incidence

/-!
# Scaling and density of moment vectors

Rescaling the functions, and approximating moment vectors by moment vectors of positive
functions (GUIDE.md §10.4).

Statements in words: multiplying the function `fᵢ` by `mᵢ` multiplies `k_S` by `∏_{i ∈ S} mᵢ`
(`momentOf_mul_left`), and a polynomial of incidence degree `r` is then multiplied by
`∏ᵢ mᵢ^r` (`eval_scale_of_hasIncidenceDegree`). Every point of `M_n` is a uniform rescaling, by
a positive integer, of a point of `C_n` (`exists_bounded_scale_of_mem_momentSet`), and every
rescaling of a point of `C_n` by a nonnegative constant lies in `M_n`
(`scale_mem_momentSet`). A point of `M_n` with positive means is a rescaling of a point of mean
one (`exists_meanOne_scale`); a zero mean `k_{i} = 0` forces `k_S = 0` for every `S ∋ i`
(`eq_zero_of_mean_eq_zero`). Every point of `M_n` is a limit of moment vectors of positive
functions (`momentSet_subset_closure_pos`), and every point of `C_n` a limit of moment vectors of
functions with values in `(0, 1]` (`boundedMomentSet_subset_closure_pos`), by `f + ε` and
`ε + (1 - ε) f`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {n : ℕ}

/-- The empty moment of any moment vector is one. -/
theorem eq_one_of_mem_momentSetIn {V : Set ℝ} {k : Cube n → ℝ} (hk : k ∈ momentSetIn V n) :
    k ⊥ = 1 := by
  obtain ⟨N, p, f, -, -, rfl⟩ := hk
  exact momentOf_bot _ f

/-- Multiplying `f i` by `m i` multiplies `k_S` by `∏_{i ∈ S} m i`. -/
theorem momentOf_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (f : Fin n → (ι → Bool) → ℝ) (m : Fin n → ℝ) (S : Cube n) :
    momentOf q (fun i x => m i * f i x) S = (∏ i, if S i then m i else 1) * momentOf q f S := by
  unfold momentOf
  rw [← bernExp_const_mul]
  refine bernExp_congr q fun x => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The scaling factors of a list of cube points, multiplied over the list, are the product over
the indices of the powers counting the occurrences of each index. -/
theorem prod_cube_scale_countP (m : Fin n → ℝ) (l : List (Cube n)) :
    (l.map fun S => ∏ i, if S i then m i else 1).prod = ∏ i, m i ^ l.countP (· i) := by
  induction l with
  | nil => simp
  | cons S l ih =>
    rw [List.map_cons, List.prod_cons, ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : S i = true <;> simp [h, pow_add, mul_comm]

/-- A polynomial of incidence degree `r` scales by `∏ᵢ mᵢ^r`. -/
theorem eval_scale_of_hasIncidenceDegree {r : ℕ} {P : MomentPoly n}
    (hP : P.HasIncidenceDegree r) (m : Fin n → ℝ) (k : Cube n → ℝ) :
    P.eval (fun S => (∏ i, if S i then m i else 1) * k S) = (∏ i, m i ^ r) * P.eval k := by
  unfold PolyList.eval
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [List.prod_map_mul]
  rw [prod_cube_scale_countP m t.2]
  simp only [hP t ht]
  ring

/-- Dividing the functions by `m i ≠ 0`, and multiplying the moments back by `∏_{i ∈ S} m i`,
gives the moment vector. -/
theorem momentVec_eq_scale_inv {N : ℕ} (p : Fin N → unitInterval) (f : Fin n → Cube N → ℝ)
    (m : Fin n → ℝ) (hm : ∀ i, m i ≠ 0) :
    momentVec p f = fun (S : Cube n) => (∏ i, if S i then m i else 1) *
      momentVec p (fun i x => (m i)⁻¹ * f i x) S := by
  funext S
  have h := momentOf_mul_left (fun j => (p j : ℝ)) (fun i x => (m i)⁻¹ * f i x) m S
  have e : (fun (i : Fin n) (x : Cube N) => m i * ((m i)⁻¹ * f i x)) = f := by
    funext i x
    rw [← mul_assoc, mul_inv_cancel₀ (hm i), one_mul]
  rw [e] at h
  exact h

/-- Every point of `M_n` is a rescaling of a point of `C_n` by a positive integer. -/
theorem exists_bounded_scale_of_mem_momentSet {k : Cube n → ℝ} (hk : k ∈ momentSet n) :
    ∃ L : ℕ, 0 < L ∧ ∃ k' ∈ boundedMomentSet n,
      k = fun S => (∏ i, if S i then (L : ℝ) else 1) * k' S := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hk
  obtain ⟨L, hLpos, hLB⟩ : ∃ L : ℕ, 0 < L ∧ ∀ i x, f i x ≤ (L : ℝ) := by
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ i x, f i x ≤ (B : ℝ) := by
      refine ⟨∑ i, ∑ x, ⌈f i x⌉₊, fun i x => ?_⟩
      have h1 : ⌈f i x⌉₊ ≤ ∑ i, ∑ x, ⌈f i x⌉₊ :=
        (Finset.single_le_sum (f := fun x => ⌈f i x⌉₊) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)).trans
          (Finset.single_le_sum (f := fun i => ∑ x, ⌈f i x⌉₊) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i))
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    exact ⟨B + 1, Nat.succ_pos B, fun i x => by have := hB i x; push_cast; linarith⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hmemB : momentVec p (fun i x => (L : ℝ)⁻¹ * f i x) ∈ boundedMomentSet n := by
    refine ⟨N, p, fun i x => (L : ℝ)⁻¹ * f i x, fun i a b hab => ?_, fun i x => ?_, rfl⟩
    · change (L : ℝ)⁻¹ * f i a ≤ (L : ℝ)⁻¹ * f i b
      exact mul_le_mul_of_nonneg_left (hf i hab) (inv_nonneg.mpr hL0.le)
    · refine ⟨mul_nonneg (inv_nonneg.mpr hL0.le) (hV i x), ?_⟩
      calc (L : ℝ)⁻¹ * f i x ≤ (L : ℝ)⁻¹ * L :=
            mul_le_mul_of_nonneg_left (hLB i x) (inv_nonneg.mpr hL0.le)
        _ = 1 := inv_mul_cancel₀ hL0.ne'
  exact ⟨L, hLpos, momentVec p (fun i x => (L : ℝ)⁻¹ * f i x), hmemB,
    momentVec_eq_scale_inv p f (fun _ => (L : ℝ)) (fun _ => hL0.ne')⟩

/-- A rescaling of a point of `C_n` by a nonnegative constant lies in `M_n`. -/
theorem scale_mem_momentSet {k : Cube n → ℝ} (hk : k ∈ boundedMomentSet n) {L : ℝ}
    (hL : 0 ≤ L) : (fun S => (∏ i, if S i then L else 1) * k S) ∈ momentSet n := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hk
  refine ⟨N, p, fun i x => L * f i x, fun i a b hab => mul_le_mul_of_nonneg_left (hf i hab) hL,
    fun i x => mul_nonneg hL (hV i x).1, ?_⟩
  funext S
  exact (momentOf_mul_left (fun j => (p j : ℝ)) f (fun _ => L) S).symm

/-- The mean of the singleton `{i}` is the expectation of the function `f i`. -/
theorem momentVec_single_eq {N : ℕ} (p : Fin N → unitInterval) (f : Fin n → Cube N → ℝ)
    (i : Fin n) : momentVec p f (Cube.single i) = bernExp (fun j => (p j : ℝ)) (f i) := by
  rw [momentVec_eq_momentOf]
  unfold momentOf
  congr 1
  funext x
  simp [Cube.single]

/-- A point of `M_n` with positive means is the rescaling of a point of mean one by its means. -/
theorem exists_meanOne_scale {k : Cube n → ℝ} (hk : k ∈ momentSet n)
    (hpos : ∀ i, 0 < k (Cube.single i)) :
    ∃ k' ∈ meanOneMomentSet n, k = fun S => (∏ i, if S i then k (Cube.single i) else 1) * k' S := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hk
  obtain ⟨m, hm⟩ : ∃ m : Fin n → ℝ, ∀ i, bernExp (fun j => (p j : ℝ)) (f i) = m i :=
    ⟨fun i => bernExp (fun j => (p j : ℝ)) (f i), fun i => rfl⟩
  have hmpos : ∀ i, 0 < m i := fun i => by
    have h := hpos i
    rw [momentVec_single_eq, hm i] at h
    exact h
  have hmne : ∀ i, m i ≠ 0 := fun i => (hmpos i).ne'
  have hmono : ∀ i, Monotone (fun x => (m i)⁻¹ * f i x) := fun i a b hab =>
    mul_le_mul_of_nonneg_left (hf i hab) (inv_nonneg.mpr (hmpos i).le)
  have hmem : momentVec p (fun i x => (m i)⁻¹ * f i x) ∈ momentSet n :=
    ⟨N, p, fun i x => (m i)⁻¹ * f i x, hmono,
      fun i x => mul_nonneg (inv_nonneg.mpr (hmpos i).le) (hV i x), rfl⟩
  have hone : ∀ i, momentVec p (fun i x => (m i)⁻¹ * f i x) (Cube.single i) = 1 := fun i => by
    rw [momentVec_single_eq]
    change bernExp _ (fun x => (m i)⁻¹ * f i x) = 1
    rw [bernExp_const_mul, hm i, inv_mul_cancel₀ (hmne i)]
  refine ⟨momentVec p (fun i x => (m i)⁻¹ * f i x), ⟨hmem, hone⟩, ?_⟩
  funext S
  simp only [momentVec_single_eq, hm]
  exact congrFun (momentVec_eq_scale_inv p f m hmne) S

/-- The moments of nonnegative functions are nonnegative. -/
theorem nonneg_of_mem_momentSet {k : Cube n → ℝ} (hk : k ∈ momentSet n) (S : Cube n) :
    0 ≤ k S := by
  obtain ⟨N, p, f, -, hV, rfl⟩ := hk
  rw [momentVec_eq_momentOf]
  unfold momentOf
  refine bernExp_nonneg (isBias_coe p) fun x =>
    Finset.prod_nonneg fun i _ => ?_
  split_ifs
  · exact hV i x
  · exact zero_le_one

/-- A zero mean annihilates every moment containing the index. -/
theorem eq_zero_of_mean_eq_zero {k : Cube n → ℝ} (hk : k ∈ momentSet n) {i : Fin n}
    (h0 : k (Cube.single i) = 0) {S : Cube n} (hS : S i = true) : k S = 0 := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hk
  rw [momentVec_single_eq] at h0
  rw [momentVec_eq_momentOf]
  refine bernExp_eq_zero_of_bernExp_eq_zero (isBias_coe p) (hV i) h0 fun x hx => ?_
  rw [← Finset.mul_prod_erase univ (fun j => if S j = true then f j x else 1)
    (Finset.mem_univ i)]
  simp only [hS, ↓reduceIte, hx, zero_mul]

/-- A moment vector depends continuously on a real parameter in the functions. -/
theorem continuous_momentVec_param {N : ℕ} (p : Fin N → unitInterval)
    (g : ℝ → Fin n → Cube N → ℝ) (hg : ∀ i x, Continuous fun t => g t i x) :
    Continuous fun t => momentVec p (g t) := by
  refine continuous_pi fun S => ?_
  unfold momentVec
  refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  by_cases h : S i = true
  · simp only [h]
    exact hg i x
  · simp only [h]
    exact continuous_const

/-- Every point of `M_n` is a limit of moment vectors of positive increasing functions. -/
theorem momentSet_subset_closure_pos : momentSet n ⊆ closure (momentSetIn (Set.Ioi 0) n) := by
  rintro k ⟨N, p, f, hf, hV, rfl⟩
  have hc := continuous_momentVec_param p (fun (t : ℝ) (i : Fin n) (x : Cube N) => f i x + t)
    fun i x => continuous_const.add continuous_id
  have h0 : momentVec p (fun (i : Fin n) (x : Cube N) => f i x + (0 : ℝ)) = momentVec p f := by
    simp only [add_zero]
  have hT : Filter.Tendsto (fun t : ℝ => momentVec p (fun i x => f i x + t)) (nhds 0)
      (nhds (momentVec p f)) := by
    rw [← h0]
    exact hc.tendsto 0
  refine mem_closure_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  refine eventually_nhdsWithin_of_forall fun t ht => ⟨N, p, fun i x => f i x + t,
    fun i a b hab => ?_, fun i x => add_pos_of_nonneg_of_pos (hV i x) ht, rfl⟩
  change f i a + t ≤ f i b + t
  linarith [hf i hab]

/-- Every point of `C_n` is a limit of moment vectors of increasing functions with values in
`(0, 1]`. -/
theorem boundedMomentSet_subset_closure_pos :
    boundedMomentSet n ⊆ closure (momentSetIn (Set.Ioc 0 1) n) := by
  rintro k ⟨N, p, f, hf, hV, rfl⟩
  have hc := continuous_momentVec_param p
    (fun (t : ℝ) (i : Fin n) (x : Cube N) => t + (1 - t) * f i x)
    fun i x => continuous_id.add ((continuous_const.sub continuous_id).mul continuous_const)
  have h0 : momentVec p (fun (i : Fin n) (x : Cube N) => (0 : ℝ) + (1 - 0) * f i x)
      = momentVec p f := by
    simp only [zero_add, sub_zero, one_mul]
  have hT : Filter.Tendsto (fun t : ℝ => momentVec p (fun i x => t + (1 - t) * f i x))
      (nhds 0) (nhds (momentVec p f)) := by
    rw [← h0]
    exact hc.tendsto 0
  have hev : ∀ᶠ t in nhds (0 : ℝ), t ∈ Set.Iio (1 : ℝ) := Iio_mem_nhds one_pos
  refine mem_closure_of_tendsto (hT.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with t ht1 ht2
  have ht1' : t < 1 := ht1
  have ht2' : 0 < t := ht2
  have hb : ∀ (i : Fin n) (x : Cube N), t + (1 - t) * f i x ∈ Set.Ioc (0 : ℝ) 1 := fun i x => by
    have h1 : 0 ≤ (1 - t) * f i x := mul_nonneg (by linarith) (hV i x).1
    have h2 : (1 - t) * f i x ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left (hV i x).2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  exact ⟨N, p, fun i x => t + (1 - t) * f i x, fun i a b hab => by
    change t + (1 - t) * f i a ≤ t + (1 - t) * f i b
    linarith [mul_le_mul_of_nonneg_left (hf i hab) (show (0 : ℝ) ≤ 1 - t by linarith)],
    fun i x => hb i x, rfl⟩

end PosetLaws.Undecidability
