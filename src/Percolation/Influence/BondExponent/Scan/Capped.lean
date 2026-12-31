/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Scan.Identity

/-!
# Likelihood up to a discovery cap

Before the cap is attained the stopped search agrees with the full one. At the cap we
still have a mean-one likelihood, since the change of measure holds for the stopped search.
See `GUIDE.md` §11.6, rank payment on the ordinary clock.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

namespace Scan

variable (G : Network V E) (eqv : Setoid V) (ω : E → Bool)

/-- A search never makes more discoveries than its budget. -/
theorem run_hits_le (n k : ℕ) (S : Finset V) (D : Finset E) : (run G eqv ω n k S D).hits ≤ k := by
  classical
  induction n generalizing k S D with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [run]
      cases nextEdge G S D with
      | none => exact Nat.zero_le _
      | some e =>
        dsimp only
        split
        · exact Nat.succ_le_succ (ih ..)
        · exact ih ..

private theorem run_eq_of_lt (n l k : ℕ) (S : Finset V) (D : Finset E) (hl : n ≤ l)
    (h : (run G eqv ω n l S D).hits < k) : run G eqv ω n k S D = run G eqv ω n l S D := by
  classical
  induction n generalizing l k S D with
  | zero => rfl
  | succ n ih =>
    cases l with
    | zero => exact (Nat.not_succ_le_zero n hl).elim
    | succ l =>
      cases k with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ k =>
        rw [run] at h
        rw [run, run]
        cases he : nextEdge G S D with
        | none => rfl
        | some e =>
          rw [he] at h
          dsimp only at h ⊢
          split <;> rename_i ho <;> simp only [ho, ↓reduceIte] at h
          · rw [ih l k _ _ (Nat.le_of_succ_le_succ hl) (Nat.lt_of_succ_lt_succ h)]
          · rw [ih (l + 1) (k + 1) _ _ (Nat.le_of_succ_le hl) h]

/-- Whenever the full search finds fewer than `k` occupied edges, the cap has no effect. -/
theorem search_eq_of_lt (v : V) {k : ℕ}
    (h : (search G eqv ω v (Fintype.card E)).hits < k) :
    search G eqv ω v k = search G eqv ω v (Fintype.card E) :=
  run_eq_of_lt G eqv ω _ _ _ _ _ le_rfl h

end Scan

variable (G : Network V E) (eqv : Setoid V) {m : ℕ}

/-- The likelihood on just the part of the scan through the `k`-th discovery or exhaustion. -/
noncomputable def bondCappedLikelihood (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ)
    (v : V) (k : ℕ) (t : ℝ) : ℝ :=
  let z := Scan.search G eqv (occupied π) v k
  prefixLikelihood t (Scan.length r (List.ofFn fun i => (π i, s i)) z.queried) z.hits

/-- At zero tilt the likelihood is one, regardless of the cap. -/
@[simp]
theorem bondCappedLikelihood_zero (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ) (v : V) (k : ℕ) :
    bondCappedLikelihood G eqv r π s v k 0 = 1 := by
  simp [bondCappedLikelihood, prefixLikelihood]

/-- Measurability in the observed marks. -/
theorem measurable_bondCappedLikelihood (r : E → ℝ) (π : Fin m → E) (v : V) (k : ℕ) (t : ℝ) :
    Measurable fun s : Fin m → ℝ => bondCappedLikelihood G eqv r π s v k t :=
  (Real.measurable_exp.comp
    (measurable_const.mul (Scan.continuous_length r π _).measurable)).mul measurable_const

private theorem prefix_mem {B M t : ℝ} (hB : B ≤ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    prefixLikelihood t B j ∈ Set.Icc 0 (Real.exp (t * M)) := by
  have hu := sub_nonneg.mpr ht1
  exact ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg hu _),
    (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hu (sub_le_self _ ht0))).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB ht0))⟩

/-- The deterministic length bound gives a uniform bound, independent of the cap. -/
theorem bondCappedLikelihood_mem_Icc {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Fin m → E)
    (s : Fin m → ℝ) (v : V) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bondCappedLikelihood G eqv r π s v k t ∈ Set.Icc 0 (Real.exp (t * ∑ e, r e)) :=
  prefix_mem (Scan.length_mem hr _ _).2 ht0 ht1 _

/-- The full likelihood has the same uniform bound. -/
theorem bondScanLikelihood_mem_Icc {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (π : Fin m → E)
    (s : Fin m → ℝ) (v : V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bondScanLikelihood G eqv r π s v t ∈ Set.Icc 0 (Real.exp (t * ∑ e, r e)) :=
  prefix_mem (bondScanRate_mem_Icc G eqv hr π s v).2 ht0 ht1 _

/-- Below the cap, the stopped likelihood is the component likelihood. -/
theorem bondCappedLikelihood_eq_of_lt {G : Network V E} (hG : G.IsBond) (eqv : Setoid V)
    (r : E → ℝ) (π : Fin m → E) (s : Fin m → ℝ) (v : V) {k : ℕ}
    (h : bondCompRank G eqv π v < k) (t : ℝ) :
    bondCappedLikelihood G eqv r π s v k t = bondScanLikelihood G eqv r π s v t := by
  have hy : (Scan.search G eqv (occupied π) v (Fintype.card E)).hits = bondCompRank G eqv π v :=
    (Scan.search_full hG eqv _ v).2
  unfold bondCappedLikelihood
  rw [Scan.search_eq_of_lt G eqv _ v (hy.trans_lt h)]
  dsimp only
  rw [hy]
  rfl

/-- The stopped likelihood has mean one even for a zero budget or a zero intensity. -/
theorem markedPoissonExp_bondCappedLikelihood_eq_one {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (v : V) (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    markedPoissonExp r (fun _ π s _ => bondCappedLikelihood G eqv r π s v k t) = 1 := by
  simpa only [bondCappedLikelihood, one_mul, bernExp_const] using
    Scan.markedPoissonExp_search G eqv hr v k ht0 ht1 (f := fun _ => 1) (fun _ => zero_le_one)

end Percolation.Influence.BondExponent
