/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Definability.BondNotSemialgebraic
public import Percolation.Undecidability.Reduction.Register

/-!
# The laws of a class with a register are not semialgebraic

Let `r` be a register for a class of laws, and let `X` lie between the laws of the class on the
terminals of `r` and their closure. The numbers `s ∈ (0, 1]` at which laws of `X` have small rows
(`RegisterData.Passes`) for arbitrarily small scales `T > 0` are exactly the numbers `1`, `1/2`,
`1/3`, … (`RegisterData.IsFor.frequently_passes_iff`). If `X` were semialgebraic, then so would be
this set, by Tarski–Seidenberg; but it is not (`RegisterData.IsFor.not_isSemialgebraicSet`).
-/

@[expose] public section

open Filter MvPolynomial Set Topology
open scoped Percolation.Partitions

namespace Percolation

/-! ### Rows as polynomials -/

section EventPoly

variable {T σ : Type*} [Finite T]

open scoped Classical in
/-- The probability of the set `A` of partitions as a polynomial in the masses, where `f π` is the
variable of the mass of `π`. -/
noncomputable def eventPoly (f : Setoid T → σ) (A : Set (Setoid T)) : MvPolynomial σ ℝ :=
  ∑ π with π ∈ A, MvPolynomial.X (f π)

/-- The polynomial of an event evaluates to its probability. -/
theorem aeval_eventPoly (f : Setoid T → σ) (A : Set (Setoid T)) (φ : σ → ℝ) :
    aeval φ (eventPoly f A) = lawProb (φ ∘ f) A := by
  classical
  simp only [eventPoly, map_sum, aeval_X, lawProb_def, Set.indicator_apply, Function.comp_apply,
    ← Finset.sum_filter]

end EventPoly

/-- A row with polynomials `S`, `τ` in place of the parameter and the scale, and the polynomial
`p l` in place of the probability of the connection event `l`. -/
noncomputable def RegisterRow.poly {σ : Type*} (q : RegisterRow) (S τ : MvPolynomial σ ℝ)
    (p : List (ℕ × ℕ) → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  (q.map fun m => (m.1.1 : MvPolynomial σ ℝ) * S ^ m.1.2.1 * τ ^ m.1.2.2 * p m.2).sum

/-- The polynomial of a row evaluates to the value of the row. -/
theorem RegisterRow.aeval_poly {σ : Type*} (q : RegisterRow) (S τ : MvPolynomial σ ℝ)
    (p : List (ℕ × ℕ) → MvPolynomial σ ℝ) (φ : σ → ℝ) :
    aeval φ (q.poly S τ p) = q.value (aeval φ S) (aeval φ τ) fun l => aeval φ (p l) := by
  rw [RegisterRow.poly, RegisterRow.value, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [Function.comp_apply, map_mul, map_pow, map_intCast]

namespace RegisterData

/-! ### The spectrum of a register -/

/-- All rows of the register are small at the law `μ`, the parameter `s` and the scale `T`. -/
def Passes (r : RegisterData) (s T : ℝ) (μ : Setoid (Fin r.size) → ℝ) : Prop :=
  ∀ q ∈ r.rows, |q.1.value s T (connReading μ)| ≤ T ^ q.2

variable {r : RegisterData} {V : (n : ℕ) → Set (Setoid (Fin n) → ℝ)} {outer : ℕ → ℕ}
  {X : Set (Setoid (Fin r.size) → ℝ)}

/-- If limits of laws of the class pass the test at `s ∈ (0, 1]` for arbitrarily small scales, then
`s` is the reciprocal of a positive integer. -/
theorem IsFor.exists_eq_inv_of_frequently_passes (h : r.IsFor V outer) (hX : X ⊆ closure (V r.size))
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hf : ∃ᶠ T in 𝓝[>] (0 : ℝ), ∃ μ ∈ X, r.Passes s T μ) :
    ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  -- the distance of `1 / s` to the integers is at most a bound that tends to `0`
  have hlim : Tendsto (fun T : ℝ => r.const * T * s⁻¹ ^ r.loss) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hthr : Tendsto (fun T : ℝ => r.threshold * T) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmem : s⁻¹ ∈ range ((↑) : ℕ → ℝ) := by
    rw [← Nat.isClosedEmbedding_coe_real.isClosed_range.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have hpos : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T := self_mem_nhdsWithin
    obtain ⟨T, ⟨μ, hμ, hp⟩, ⟨hT, hthr⟩, hlt⟩ := (hf.and_eventually
      ((hpos.and (hthr.eventually_le_const one_pos)).and (hlim.eventually_lt_const hε))).exists
    have hleak : leak (outer r.size) 0 r.size μ = 0 := by
      have h₀ : leakPairs (outer r.size) 0 r.size = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun e he => by
          have h₁ := mem_leakPairs.1 he
          have h₂ := h.outer_le r.size
          omega
      rw [leak, h₀, List.map_nil, List.sum_nil]
    obtain ⟨k, hk⟩ := h.sound (hX hμ) 0 (Nat.zero_add _).le hT hthr hs hs₁
      (hleak.trans_le (pow_nonneg hT.le _)) (by simp only [shiftPairs_zero]; exact hp)
    exact ⟨k, ⟨k, rfl⟩, hk.trans_lt hlt⟩
  obtain ⟨k, hk⟩ := hmem
  refine ⟨k, Nat.pos_of_ne_zero fun h₀ => ?_, by rw [hk, inv_inv]⟩
  rw [h₀, Nat.cast_zero] at hk
  exact (inv_pos.2 hs).ne hk

/-- At the reciprocal of a positive integer some laws of the class pass the test for all small
scales. -/
theorem IsFor.eventually_passes_inv (h : r.IsFor V outer) (hX : V r.size ⊆ X) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), ∃ μ ∈ X, r.Passes (k : ℝ)⁻¹ T μ := by
  obtain ⟨K, T₁, hT₁, hK⟩ := h.witness k hk
  have hlim : Tendsto (fun T : ℝ => K * T) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hT₁, hlim.eventually_le_const one_pos] with T hT hKT
  obtain ⟨μ, hμ, hrows⟩ := hK T hT.1 hT.2
  refine ⟨μ, hX hμ, fun q hq => (hrows q hq).trans ?_⟩
  rw [pow_succ', ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hT.1.le _) hKT

/-- **The spectrum of a register**: the numbers of `(0, 1]` at which laws of `X` pass the test for
arbitrarily small scales are the reciprocals of the positive integers. -/
theorem IsFor.frequently_passes_iff (h : r.IsFor V outer) (h₁ : V r.size ⊆ X)
    (h₂ : X ⊆ closure (V r.size)) (s : ℝ) :
    (0 < s ∧ s ≤ 1 ∧ ∃ᶠ T in 𝓝[>] (0 : ℝ), ∃ μ ∈ X, r.Passes s T μ) ↔
      ∃ k : ℕ, 0 < k ∧ s = (k : ℝ)⁻¹ := by
  constructor
  · rintro ⟨hs, hs₁, hf⟩
    exact h.exists_eq_inv_of_frequently_passes h₂ hs hs₁ hf
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by positivity, inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hk),
      (h.eventually_passes_inv h₁ hk).frequently⟩

/-! ### The spectrum of a semialgebraic set -/

/-- The conditions `Passes` are polynomial inequalities in the parameters and the masses. -/
theorem isSemialgebraicSet_passes (hX : IsSemialgebraicSet ℝ X) :
    IsSemialgebraicSet ℝ {w : (Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size) → ℝ |
      (fun π => w (.inr π)) ∈ X ∧
        r.Passes (w (.inl (.inl 0))) (w (.inl (.inr ()))) fun π => w (.inr π)} := by
  let S : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size)) ℝ := MvPolynomial.X (.inl (.inl 0))
  let τ : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size)) ℝ := MvPolynomial.X (.inl (.inr ()))
  have hrow (q : RegisterRow × ℕ) :
      IsSemialgebraicSet ℝ {w : (Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size) → ℝ |
        |q.1.value (w (.inl (.inl 0))) (w (.inl (.inr ()))) (connReading fun π => w (.inr π))| ≤
          w (.inl (.inr ())) ^ q.2} := by
    let Q := q.1.poly S τ fun l => eventPoly Sum.inr (connEvent r.size l)
    have hQ (w : (Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size) → ℝ) : aeval w Q =
        q.1.value (w (.inl (.inl 0))) (w (.inl (.inr ()))) (connReading fun π => w (.inr π)) := by
      simp only [Q, S, τ, RegisterRow.aeval_poly, aeval_X, aeval_eventPoly]
      rfl
    simpa only [abs_le', map_neg, map_pow, hQ, τ, aeval_X, ofPred_and] using
      (isSemialgebraicSet_setOf_aeval_le Q (τ ^ q.2)).inter
        (isSemialgebraicSet_setOf_aeval_le (-Q) (τ ^ q.2))
  have hX' := hX.preimage_aeval fun π =>
    (MvPolynomial.X (.inr π) : MvPolynomial ((Fin 1 ⊕ Unit) ⊕ Setoid (Fin r.size)) ℝ)
  simp only [aeval_X] at hX'
  exact hX'.inter (IsSemialgebraicSet.setOf_forall_mem_list fun q _ => hrow q)

/-- **No set between the laws of a class with a register and their closure is semialgebraic**, on
the terminals of the register, even with real parameters. -/
theorem IsFor.not_isSemialgebraicSet (h : r.IsFor V outer) (h₁ : V r.size ⊆ X)
    (h₂ : X ⊆ closure (V r.size)) : ¬IsSemialgebraicSet ℝ X := fun hX => by
  refine not_isSemialgebraicSet_inv_natCast ?_
  have h₀ : IsSemialgebraicSet ℝ {x : Fin 1 → ℝ | 0 < x 0} := by
    simpa using isSemialgebraicSet_setOf_aeval_lt (R := ℝ) (0 : MvPolynomial (Fin 1) ℝ)
      (MvPolynomial.X 0)
  have h₀' : IsSemialgebraicSet ℝ {x : Fin 1 → ℝ | x 0 ≤ 1} := by
    simpa using isSemialgebraicSet_setOf_aeval_le (R := ℝ)
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) 1
  convert h₀.inter (h₀'.inter
    (isSemialgebraicSet_passes hX).setOf_exists_sumElim.setOf_frequently_nhdsGT_zero) using 1
  exact Set.ext fun x => (h.frequently_passes_iff h₁ h₂ (x 0)).symm

end RegisterData

end Percolation
