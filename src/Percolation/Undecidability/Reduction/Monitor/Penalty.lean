/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Reduction.Monitor.Entropy
public import Percolation.Undecidability.Reduction.Monitor.ZeroMass

/-!
# Eliminating a forbidden event with two monitors

The same entropy argument handles two fresh triples and two wired triples.
Gluing two independent fans gives the converse for the fresh layout.
See `GUIDE.md` §10, reduction from a zero face.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation


namespace Monitor

private theorem exp_le_quarter {r : ℝ} (hr : 0 < r) (h8 : r ≤ 1 / 8) :
    Real.exp (-(1 / (4 * r))) ≤ 1 / 4 := by
  have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).2 (by norm_num; exact h2)
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hexp_neg2
  rw [le_div_iff₀ (by positivity)]
  linarith only [h8]

private theorem response_pos {ν : Setoid (Fin 3) → ℝ} (hν : ν ∈ bondClosure (Fin 3))
    {t : ℝ} (h : 0 < t * rootCov ν 0 1 2 - ν (alone 0)) : 0 < t :=
  pos_of_mul_pos_left ((nonneg_of_mem_bondClosure hν _).trans_lt (sub_pos.mp h))
    (rootCov_nonneg hν (by decide) (by decide) (by decide))

/-- Soundness depends only on the two observed triple laws, not on their joint realization. -/
theorem recover {n H : ℕ} (hH : 8 ≤ H) (hc : IsFaceThreshold n H)
    (E : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n))) {μ : Setoid (Fin n) → ℝ}
    (hμ : μ ∈ bondClosure (Fin n)) {ν₁ ν₂ : Setoid (Fin 3) → ℝ}
    (h₁ : ν₁ ∈ bondClosure (Fin 3)) (h₂ : ν₂ ∈ bondClosure (Fin 3))
    (hp : let s : ℝ := (H * penaltyScale P : ℕ)
          0 < (P.eval μ * rootCov ν₁ 0 1 2 + -s * ν₁ (alone 0)) * rootCov ν₂ 0 1 2 +
            -s * ν₂ (alone 0) + -s * lawProb μ E) :
    ∃ ν ∈ bondLaws (Fin n), ν ∈ zeroFace E ∧ 0 < P.eval ν := by
  let s : ℝ := (H * penaltyScale P : ℕ)
  have hs : 0 < s := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (penaltyScale_pos P))
  let r := P.eval μ / s
  let u := r * rootCov ν₁ 0 1 2 - ν₁ (alone 0)
  have hZ : lawProb μ E < u * rootCov ν₂ 0 1 2 - ν₂ (alone 0) := by
    apply lt_of_mul_lt_mul_left _ hs.le
    have heq : s * u = P.eval μ * rootCov ν₁ 0 1 2 + -s * ν₁ (alone 0) := by
      dsimp only [u, r]
      rw [mul_sub, ← mul_assoc,
        mul_div_cancel₀ _ hs.ne', neg_mul, sub_eq_add_neg]
    rw [mul_sub, ← mul_assoc, heq]
    dsimp only at hp
    change 0 < (P.eval μ * rootCov ν₁ 0 1 2 + -s * ν₁ (alone 0)) * rootCov ν₂ 0 1 2 +
      -s * ν₂ (alone 0) + -s * lawProb μ E at hp
    linarith only [hp]
  have hpos := (lawProb_nonneg (nonneg_of_mem_bondClosure hμ) E).trans_lt hZ
  have hu : 0 < u := response_pos h₂ hpos
  have hr : 0 < r := response_pos h₁ hu
  have h8 : r ≤ 1 / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hH : (8 : ℝ) ≤ H) hr.le).trans
      (rate_mul_le_one (by omega : 0 < H) P hμ)
  have hu' := (entropy_monitor_bound h₁ hr (by linarith only [h8]) hu).2
  have hres := (entropy_monitor_bound h₂ hu (hu'.trans (exp_le_quarter hr h8)) hpos).2
  refine hc E P hμ hr ((hZ.trans_le hres).trans_le (Real.exp_le_exp.mpr (neg_le_neg ?_)))
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hu' (by norm_num))

private theorem exists_response {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∃ ν ∈ bondLaws (Fin 3), 0 < r * rootCov ν 0 1 2 + -s * ν (alone 0) := by
  obtain ⟨ν, hν, -, h⟩ := exists_bondLaw_fan_ratio_gt (s / r)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at h
  exact ⟨ν, hν, by linarith only [h]⟩

private theorem fresh_complete {n H : ℕ} (hn : 2 ≤ n)
    (E : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n)))
    {μ₀ : Setoid (Fin n) → ℝ} (hμ₀ : μ₀ ∈ bondLaws (Fin n))
    (hZ0 : μ₀ ∈ zeroFace E) (hP0 : 0 < P.eval μ₀) :
    ∃ ρ ∈ bondLaws (Fin (n + 4)), 0 < (penaltyTwoMonitorPoly n H E P).eval ρ := by
  let emb : Fin n → Fin (n + 4) := Fin.castAdd 4
  let mon1 : Fin 3 → Fin (n + 4) := ![⟨0, by omega⟩, ⟨n, by omega⟩, ⟨n + 1, by omega⟩]
  let mon2 : Fin 3 → Fin (n + 4) := ![⟨0, by omega⟩, ⟨n + 2, by omega⟩, ⟨n + 3, by omega⟩]
  let s : ℝ := (H * penaltyScale P : ℕ)
  obtain ⟨ν1, hν1, h₁⟩ := exists_response hP0 s
  obtain ⟨ν2, hν2, h₂⟩ := exists_response h₁ s
  have hμ₀_sum := sum_eq_one_of_mem_bondClosure (subset_closure hμ₀)
  have hν1_sum := sum_eq_one_of_mem_bondClosure (subset_closure hν1)
  have hν2_sum := sum_eq_one_of_mem_bondClosure (subset_closure hν2)
  let emb1 : Fin n → Fin (n + 2) := Fin.castAdd 2
  let m1 : Fin 3 → Fin (n + 2) := ![⟨0, by omega⟩, ⟨n, by omega⟩, ⟨n + 1, by omega⟩]
  let emb2 : Fin (n + 2) → Fin (n + 4) := Fin.castAdd 2
  let ρ1 := lawJoin (lawMap emb1 μ₀) (lawMap m1 ν1)
  have hρ1_bond : ρ1 ∈ bondLaws (Fin (n + 2)) :=
    lawJoin_mem_bondLaws (lawMap_mem_bondLaws emb1 hμ₀) (lawMap_mem_bondLaws m1 hν1)
  have hρ1_sum : ∑ π, ρ1 π = 1 :=
    (closure_rankLaws_subset_simplex 2 (subset_closure (by rwa [rankLaws_two]))).2
  let ρ := lawJoin (lawMap emb2 ρ1) (lawMap mon2 ν2)
  have hρ_bond : ρ ∈ bondLaws (Fin (n + 4)) :=
    lawJoin_mem_bondLaws (lawMap_mem_bondLaws emb2 hρ1_bond) (lawMap_mem_bondLaws mon2 hν2)
  have hemb1_inj : Function.Injective emb1 := Fin.castAdd_injective n 2
  have hm1_inj : Function.Injective m1 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [m1, Fin.ext_iff] at hij ⊢ <;> omega
  have hmeet1 : ∀ i j, emb1 i = m1 j → i = ⟨0, by omega⟩ ∧ j = 0 := by
    intro i j hij
    have hval := congrArg Fin.val hij
    fin_cases j
    · exact ⟨Fin.ext (by simpa [emb1, m1] using hval), rfl⟩
    · exfalso; simp [emb1, m1] at hval; omega
    · exfalso; simp [emb1, m1] at hval; omega
  obtain ⟨hc1a, hc1b⟩ := lawComap_lawJoin_single_shared hemb1_inj hm1_inj hmeet1 hμ₀_sum hν1_sum
  have hemb2_inj : Function.Injective emb2 := Fin.castAdd_injective (n + 2) 2
  have hmon2_inj : Function.Injective mon2 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [mon2, Fin.ext_iff] at hij ⊢
  have hmeet2 : ∀ i j, emb2 i = mon2 j → i = ⟨0, by omega⟩ ∧ j = 0 := by
    intro i j hij
    have hval := congrArg Fin.val hij
    fin_cases j
    · exact ⟨Fin.ext (by simpa [emb2, mon2] using hval), rfl⟩
    · exfalso; simp [emb2, mon2] at hval; omega
    · exfalso; simp [emb2, mon2] at hval; omega
  obtain ⟨hc2a, hc2b⟩ :=
    lawComap_lawJoin_single_shared hemb2_inj hmon2_inj hmeet2 hρ1_sum hν2_sum
  have hce : lawComap emb ρ = μ₀ := by
    have hcomp : emb = emb2 ∘ emb1 := by funext i; exact Fin.ext rfl
    rw [hcomp, lawComap_comp, hc2a, hc1a]
  have hcm1 : lawComap mon1 ρ = ν1 := by
    have hcomp : mon1 = emb2 ∘ m1 := by
      funext i; fin_cases i <;> exact Fin.ext rfl
    rw [hcomp, lawComap_comp, hc2a, hc1b]
  refine ⟨ρ, hρ_bond, ?_⟩
  unfold penaltyTwoMonitorPoly
  rw [eval_monitorPoly]
  simp only [← lawComap_eq_pushMass]
  change 0 < (P.eval (lawComap emb ρ) * rootCov (lawComap mon1 ρ) 0 1 2 +
    -s * (lawComap mon1 ρ) (alone 0)) * rootCov (lawComap mon2 ρ) 0 1 2 +
    -s * (lawComap mon2 ρ) (alone 0) + -s * lawProb (lawComap emb ρ) E
  rw [hce, hcm1, hc2b]
  have hz := (mem_zeroFace_iff_lawProb_eq_zero
    (nonneg_of_mem_bondClosure (subset_closure hμ₀))).mp hZ0
  rw [hz, mul_zero, add_zero]
  exact h₂

end Monitor

/-- Eliminate any coordinate zero face at a cost of four additional terminals. -/
theorem exists_penalty_monitors (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ (E : Set (Setoid (Fin n))) (P : PolyList (Setoid (Fin n))),
      (∃ μ ∈ bondLaws (Fin n), μ ∈ zeroFace E ∧ 0 < P.eval μ) ↔
        ∃ ρ ∈ bondLaws (Fin (n + 4)), 0 < (penaltyTwoMonitorPoly n H E P).eval ρ := by
  obtain ⟨H, hH, hc⟩ := exists_face_witness_of_tiny_zeroFace n hn
  refine ⟨H, by omega, fun E P => ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ, hz, hp⟩
    exact Monitor.fresh_complete hn E P hμ hz hp
  · rintro ⟨ρ, hρ, hp⟩
    unfold penaltyTwoMonitorPoly at hp
    rw [eval_monitorPoly] at hp
    simp only [← lawComap_eq_pushMass] at hp
    have h := bondLaws_subset_bondClosure _ hρ
    exact Monitor.recover hH hc E P (lawComap_mem_bondClosure _ h)
      (lawComap_mem_bondClosure _ h) (lawComap_mem_bondClosure _ h) hp

end Percolation
