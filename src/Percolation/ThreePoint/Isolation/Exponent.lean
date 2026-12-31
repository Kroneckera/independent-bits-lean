/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Isolation.Basic

/-!
# The isolation exponents

Outline: `GUIDE.md` §7.1.

The exponents `s₂ = 2`, `s_{k+1} = (k + 1) (s_k - 1 / k) / (s_k + k - 2)` (`isolationExponent`)
give the symmetric isolation inequality `o ^ s_k ≤ ∏ᵢ Iᵢ` for `k` terminals
(`Network.separationProb_rpow_isolationExponent_le`, `isolProb_isolationExponent`). The step from
`k` to `k + 1` terminals is the lift of `Network.separationProb_rpow_le_of_lift` with unit far
weights, the exponent `s_k`, and the root weight `r_k = (s_k - 1) ^ 2 / (s_k - 1 / k)`
(`isolationRootWeight`), followed by the product over the `k + 1` roots
(`rpow_le_prod_of_forall_rooted`).

The exponents increase strictly to `φ ^ 2 = (3 + √5) / 2` (`isolationExponent_strictMonoOn`,
`tendsto_isolationExponent`): `s_k` stays below the fixed point
`α_k = (3 + √(5 - 4 / k)) / 2` of the step, and above `φ ^ 2 - 2 / k`.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions goldenRatio

namespace Percolation

/-! ### The recursion -/

/-- The recursion for the exponents from `k ≥ 1` terminals to `k + 1`. -/
theorem isolationExponent_succ {k : ℕ} (hk : 1 ≤ k) : isolationExponent (k + 1) =
    (k + 1) * (isolationExponent k - 1 / k) / (isolationExponent k + k - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [show n + 1 + 1 = n + 2 from rfl, isolationExponent_add_two]
  push_cast
  ring_nf

/-- The exponents are at least `2`. -/
theorem two_le_isolationExponent (k : ℕ) : 2 ≤ isolationExponent k := by
  induction k with
  | zero => norm_num [isolationExponent]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [isolationExponent]
    · have hK : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hinv : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hK
      have h1 : (n : ℝ) * (1 / n) = 1 := mul_one_div_cancel (by linarith)
      have hden : 0 < isolationExponent n + n - 2 := by linarith
      have key : 0 ≤ ((n : ℝ) - 1) * (isolationExponent n - 2) :=
        mul_nonneg (by linarith) (by linarith)
      rw [isolationExponent_succ hn, le_div_iff₀ hden]
      linarith

/-- The weight of the root in the lift from `k` to `k + 1` terminals. -/
noncomputable def isolationRootWeight (k : ℕ) : ℝ :=
  (isolationExponent k - 1) ^ 2 / (isolationExponent k - 1 / k)

/-- Unfolding of `isolationRootWeight`. -/
theorem isolationRootWeight_def (k : ℕ) : isolationRootWeight k =
    (isolationExponent k - 1) ^ 2 / (isolationExponent k - 1 / k) :=
  rfl

/-- The root weight is positive. -/
theorem isolationRootWeight_pos {k : ℕ} (hk : 1 ≤ k) : 0 < isolationRootWeight k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := two_le_isolationExponent k
  have hinv : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hK
  have hs1 : 0 < isolationExponent k - 1 := by linarith
  rw [isolationRootWeight_def]
  exact div_pos (pow_pos hs1 2) (by linarith)

/-- The product of the `k + 1` rooted inequalities has the exponent `s_{k+1}`. -/
theorem isolationExponent_succ_eq_div {k : ℕ} (hk : 1 ≤ k) :
    isolationExponent (k + 1) = (k + 1) * isolationExponent k / (isolationRootWeight k + k) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := two_le_isolationExponent k
  have hinv : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hK
  have hD : 0 < isolationExponent k - 1 / k := by linarith
  have hB : 0 < isolationExponent k + k - 2 := by linarith
  have h1 : (k : ℝ) * (1 / k) = 1 := mul_one_div_cancel (by linarith)
  have hrD : isolationRootWeight k * (isolationExponent k - 1 / k) =
      (isolationExponent k - 1) ^ 2 := by
    rw [isolationRootWeight_def]
    exact div_mul_cancel₀ _ hD.ne'
  have hr' : (isolationRootWeight k + k) * (isolationExponent k - 1 / k) =
      isolationExponent k * (isolationExponent k + k - 2) := by
    linear_combination hrD - h1
  have hRk : 0 < isolationRootWeight k + k := by
    have hr := isolationRootWeight_pos hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [isolationExponent_succ hk, div_eq_div_iff hB.ne' hRk.ne']
  linear_combination ((k : ℝ) + 1) * hr'

/-- The quadratic in `T ∈ [0, X]` with the Cauchy–Schwarz bound `T ^ 2 ≤ M Q` is nonnegative. -/
private theorem quadratic_lift_nonneg {M S r X T Q : ℝ} (hM : 1 ≤ M) (hS : 2 ≤ S) (hr : 0 < r)
    (hrel : r * (S - 1 / M) = (S - 1) ^ 2) (hT : 0 ≤ T) (hTX : T ≤ X) (hCS : T ^ 2 ≤ M * Q) :
    0 ≤ (S * X - T) ^ 2 - r * S * X ^ 2 + r * Q := by
  have hM0 : 0 < M := by linarith
  have hX : 0 ≤ X := by linarith
  have hrelM : r * (M * S - 1) = M * (S - 1) ^ 2 := by
    have e : M * S - 1 = M * (S - 1 / M) := by
      rw [mul_sub, mul_one_div_cancel hM0.ne']
    calc r * (M * S - 1) = M * (r * (S - 1 / M)) := by rw [e]; ring
      _ = M * (S - 1) ^ 2 := by rw [hrel]
  have hMS : 0 < M * S - 1 := by
    have := mul_le_mul hM hS zero_le_two (by linarith)
    linarith
  have hrM : r ≤ M * (S - 1) := by
    refine le_of_mul_le_mul_right ?_ hMS
    have hk : 0 ≤ M * (S - 1) * S * (M - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM0.le (by linarith)) (by linarith)) (by linarith)
    have e : M * (S - 1) * (M * S - 1) - M * (S - 1) ^ 2 = M * (S - 1) * S * (M - 1) := by ring
    linarith
  have h1 : r * T ^ 2 ≤ r * (M * Q) := mul_le_mul_of_nonneg_left hCS hr.le
  have hA : 0 ≤ (X - T) * (2 * S * X * M - (M + r) * (X + T)) := by
    apply mul_nonneg (by linarith)
    have h2 : (M + r) * (X + T) ≤ (M + r) * (2 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : 0 ≤ X * (M * (S - 1) - r) := mul_nonneg hX (by linarith)
    have e : 2 * S * X * M - (M + r) * (2 * X) = 2 * (X * (M * (S - 1) - r)) := by ring
    linarith
  have hB : 0 ≤ M * ((S * X - T) ^ 2 - r * S * X ^ 2 + r * Q) := by
    have e : M * ((S * X - T) ^ 2 - r * S * X ^ 2 + r * Q) =
        (X - T) * (2 * S * X * M - (M + r) * (X + T)) + (r * (M * Q) - r * T ^ 2) := by
      linear_combination (-X ^ 2) * hrelM
    rw [e]
    exact add_nonneg hA (sub_nonneg.2 h1)
  exact (mul_nonneg_iff_of_pos_left hM0).mp hB

/-- The form of the lift from `k` to `k + 1` terminals is nonnegative: with unit weights,
`∑ Eⱼ ^ 2 ≥ (∑ Eⱼ) ^ 2 / k`, and the remaining quadratic in `∑ Eⱼ ∈ [0, X]` is smallest at
`∑ Eⱼ = X`, where it vanishes. -/
theorem isolationExponent_liftForm {ι : Type*} (s : Finset ι) (hs : 1 ≤ s.card) (X : ℝ)
    (E : ι → ℝ) (hE : ∀ j ∈ s, 0 ≤ E j) (hX : ∑ j ∈ s, E j ≤ X) :
    0 ≤ (isolationExponent s.card * X - ∑ j ∈ s, 1 * E j) ^ 2 -
      isolationRootWeight s.card * isolationExponent s.card * X ^ 2 +
        isolationRootWeight s.card * ∑ j ∈ s, 1 * E j ^ 2 := by
  have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs
  have hinv : 1 / (s.card : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hs1
  have hD : 0 < isolationExponent s.card - 1 / (s.card : ℝ) := by
    linarith [two_le_isolationExponent s.card]
  have hrel : isolationRootWeight s.card * (isolationExponent s.card - 1 / (s.card : ℝ)) =
      (isolationExponent s.card - 1) ^ 2 := by
    rw [isolationRootWeight_def]
    exact div_mul_cancel₀ _ hD.ne'
  have hT : 0 ≤ ∑ j ∈ s, E j := Finset.sum_nonneg hE
  have hCS : (∑ j ∈ s, E j) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, E j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) E
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
  simp only [one_mul]
  exact quadratic_lift_nonneg hs1 (two_le_isolationExponent s.card)
    (isolationRootWeight_pos hs) hrel hT hX hCS

/-! ### Symmetrization -/

/-- **Product over the roots.** If `o ^ β ≤ xᵢ ^ r ∏_{j ≠ i} xⱼ` for every root `i` of `s`, then
`o ^ (n β / (r + n - 1)) ≤ ∏ᵢ xᵢ`, where `n = #s ≥ 1`. -/
theorem rpow_le_prod_of_forall_rooted {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : 1 ≤ s.card) {o β r : ℝ} {x : ι → ℝ} (ho : 0 ≤ o) (hx : ∀ i ∈ s, 0 ≤ x i) (hr : 0 < r)
    (h : ∀ i ∈ s, o ^ β ≤ x i ^ r * ∏ j ∈ s.erase i, x j) :
    o ^ (s.card * β / (r + (s.card - 1))) ≤ ∏ i ∈ s, x i := by
  have hn1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs
  have hden : 0 < r + ((s.card : ℝ) - 1) := by linarith
  rcases (Finset.prod_nonneg hx).eq_or_lt with hP | hP
  · -- some factor vanishes: the hypothesis at that root forces `o = 0` and `β ≠ 0`
    obtain ⟨i₀, hi₀, hx₀⟩ := Finset.prod_eq_zero_iff.mp hP.symm
    have h0 := h i₀ hi₀
    rw [hx₀, Real.zero_rpow hr.ne', zero_mul] at h0
    have hob : o ^ β = 0 := le_antisymm h0 (Real.rpow_nonneg ho β)
    obtain ⟨ho0, hβ⟩ := (Real.rpow_eq_zero_iff_of_nonneg ho).mp hob
    have he : (s.card : ℝ) * β / (r + ((s.card : ℝ) - 1)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (ne_of_gt (by linarith)) hβ) hden.ne'
    rw [← hP, ho0, Real.zero_rpow he]
  · have hxpos : ∀ i ∈ s, 0 < x i := fun i hi => lt_of_le_of_ne (hx i hi) fun h0 => by
      have := Finset.prod_eq_zero hi h0.symm
      linarith
    have hE : ∀ i ∈ s, ∏ j ∈ s.erase i, x j = (∏ j ∈ s, x j) / x i := by
      intro i hi
      rw [eq_div_iff (hxpos i hi).ne', Finset.prod_erase_mul s x hi]
    have prodr : ∏ i ∈ s, x i ^ r = (∏ i ∈ s, x i) ^ r := Real.finsetProd_rpow s x hx r
    have hmain : (o ^ β) ^ s.card ≤
        (∏ i ∈ s, x i) ^ r * ((∏ i ∈ s, x i) ^ s.card / ∏ i ∈ s, x i) := by
      calc (o ^ β) ^ s.card = ∏ _i ∈ s, o ^ β := (Finset.prod_const _).symm
        _ ≤ ∏ i ∈ s, (x i ^ r * ∏ j ∈ s.erase i, x j) :=
          Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg ho _) h
        _ = (∏ i ∈ s, x i ^ r) * ∏ i ∈ s, ∏ j ∈ s.erase i, x j := Finset.prod_mul_distrib
        _ = (∏ i ∈ s, x i) ^ r * ∏ i ∈ s, (∏ j ∈ s, x j) / x i := by
          rw [prodr, Finset.prod_congr rfl hE]
        _ = (∏ i ∈ s, x i) ^ r * ((∏ i ∈ s, x i) ^ s.card / ∏ i ∈ s, x i) := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
    have hR : (∏ i ∈ s, x i) ^ r * ((∏ i ∈ s, x i) ^ s.card / ∏ i ∈ s, x i) =
        (∏ i ∈ s, x i) ^ (r + ((s.card : ℝ) - 1)) := by
      rw [Real.rpow_add hP, Real.rpow_sub hP, Real.rpow_one, Real.rpow_natCast]
    have hL : (o ^ β) ^ s.card = o ^ (β * (s.card : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ho]
    have key : o ^ (β * (s.card : ℝ)) ≤ (∏ i ∈ s, x i) ^ (r + ((s.card : ℝ) - 1)) := by
      rw [← hL, ← hR]
      exact hmain
    calc o ^ ((s.card : ℝ) * β / (r + ((s.card : ℝ) - 1)))
        = (o ^ (β * (s.card : ℝ))) ^ (r + ((s.card : ℝ) - 1))⁻¹ := by
          rw [← Real.rpow_mul ho]
          congr 1
          ring
      _ ≤ ((∏ i ∈ s, x i) ^ (r + ((s.card : ℝ) - 1))) ^ (r + ((s.card : ℝ) - 1))⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg ho _) key (inv_nonneg.mpr hden.le)
      _ = ∏ i ∈ s, x i := Real.rpow_rpow_inv hP.le hden.ne'

/-! ### The isolation inequality for `k` terminals -/

/-- **Isolation inequality for `k` terminals** in a bond network:
`o_S ^ s_k ≤ ∏_{i ∈ S} I_i^S` with `k = #S`. -/
theorem Network.separationProb_rpow_isolationExponent_le {V E T : Type*} [Finite V]
    [Fintype E] [DecidableEq E] {p : E → ℝ} (hp : IsBias p) (S : Finset T) {G : Network V E}
    (hG : G.IsBond) (t : T → V) :
    G.separationProb t p S ^ isolationExponent S.card ≤ ∏ i ∈ S, G.isolationProb t p S i := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S G t with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- at most one terminal: both sides are `1`
    have hS1 : ∀ a ∈ S, ∀ b ∈ S, a = b := Finset.card_le_one.1 (by omega)
    have hsep : G.separationProb t p S = 1 := by
      have hset : {ω | ∀ i ∈ S, ∀ j ∈ S, G.conn ω (t i) (t j) → i = j} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun i hi j hj _ => hS1 i hi j hj
      rw [separationProb_def, hset, bernProb_univ]
    have hiso : ∀ i ∈ S, G.isolationProb t p S i = 1 := by
      intro i hi
      have hset : {ω | ∀ j ∈ S, G.conn ω (t i) (t j) → j = i} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun j hj _ => hS1 j hj i hi
      rw [isolationProb_def, hset, bernProb_univ]
    rw [hsep, Real.one_rpow, Finset.prod_eq_one hiso]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hrooted : ∀ i ∈ S, G.separationProb t p S ^ isolationExponent m ≤
      G.isolationProb t p S i ^ isolationRootWeight m *
        ∏ j ∈ S.erase i, G.isolationProb t p S j := by
    intro i hi
    have hcard : (S.erase i).card = m := by rw [card_erase_of_mem hi, hn]; rfl
    have h := Network.separationProb_rpow_le_of_lift (S := S.erase i) (i := i)
      (b := fun _ => 1) (notMem_erase i S) (isolationRootWeight_pos hm)
      (by linarith [two_le_isolationExponent m]) (fun _ _ => zero_le_one)
      (fun _ _ => by linarith [two_le_isolationExponent m])
      (hcard ▸ isolationExponent_liftForm (S.erase i) (by omega)) hp
      (fun G t hG => by simpa [hcard] using ih m (by omega) (S.erase i) hG t hcard) hG t
    rw [insert_erase hi] at h
    simpa using h
  have h := rpow_le_prod_of_forall_rooted S (by omega) (G.separationProb_nonneg t hp S)
    (fun i _ => G.isolationProb_nonneg t hp S i) (isolationRootWeight_pos hm) hrooted
  rw [isolationExponent_succ_eq_div hm]
  simpa [hn] using h

/-- **Isolation inequality for `k` terminals** in the closed law space of bond percolation:
`μ ⊥ ^ s_k ≤ ∏ᵢ isolProb μ i`, where `k` is the number of terminals. -/
theorem isolProb_isolationExponent {T : Type*} [Fintype T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ bondClosure T) : μ ⊥ ^ isolationExponent (Fintype.card T) ≤ ∏ i, isolProb μ i := by
  classical
  have hs : 0 ≤ isolationExponent (Fintype.card T) := by
    linarith [two_le_isolationExponent (Fintype.card T)]
  have hS : IsClosed {μ : Setoid T → ℝ |
      μ ⊥ ^ isolationExponent (Fintype.card T) ≤ ∏ i, isolProb μ i} := by
    refine isClosed_le ?_ ?_
    · exact (continuous_apply ⊥).rpow_const fun _ => Or.inr hs
    · exact continuous_finsetProd _ fun i _ => continuous_isolProb i
  refine bondClosure_subset_of_forall_termLaw_mem hS ?_ hμ
  intro n m G p hG hp
  simp only [Set.mem_ofPred_eq]
  rw [Network.termLaw_bot]
  simp only [Network.isolProb_termLaw_eq]
  have key := Network.separationProb_rpow_isolationExponent_le hp univ hG Sum.inl
  rw [Finset.card_univ] at key
  exact key

/-! ### Monotonicity and limit -/

/-- The fixed point `α_k = (3 + √(5 - 4 / k)) / 2` of the step from `k` terminals, the larger root
of `α ^ 2 - 3 α + 1 + 1 / k = 0`. -/
noncomputable def isolationFixedPoint (k : ℕ) : ℝ :=
  (3 + √(5 - 4 / k)) / 2

/-- `4 / k ≤ 2` for `k ≥ 2`. -/
private theorem four_div_le_two {k : ℝ} (hk : 2 ≤ k) : 4 / k ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `k - 2 + 1 / k > 0` for `k ≥ 2`. -/
private theorem k_sub_two_add_inv_pos {k : ℝ} (hk : 2 ≤ k) : 0 < k - 2 + 1 / k := by
  have : 0 < 1 / k := one_div_pos.2 (by linarith)
  linarith

/-- The difference of the step `s ↦ (k + 1) (s - 1 / k) / (s + k - 2)` at two arguments. -/
private theorem isolationStep_sub {k s t : ℝ} (hk : 2 ≤ k) (hs : 0 < s + k - 2)
    (ht : 0 < t + k - 2) : (k + 1) * (t - 1 / k) / (t + k - 2) - (k + 1) * (s - 1 / k) / (s + k - 2)
      = (k + 1) * (k - 2 + 1 / k) * (t - s) / ((s + k - 2) * (t + k - 2)) := by
  have hk0 : k ≠ 0 := by
    intro h
    linarith
  have hs0 : s + k - 2 ≠ 0 := hs.ne'
  have ht0 : t + k - 2 ≠ 0 := ht.ne'
  field_simp
  ring

/-- The step is strictly increasing on arguments with positive denominators. -/
private theorem isolationStep_lt {k s t : ℝ} (hk : 2 ≤ k) (hs : 0 < s + k - 2)
    (ht : 0 < t + k - 2) (hst : s < t) :
    (k + 1) * (s - 1 / k) / (s + k - 2) < (k + 1) * (t - 1 / k) / (t + k - 2) := by
  have h := isolationStep_sub hk hs ht
  have hp : 0 < (k + 1) * (k - 2 + 1 / k) * (t - s) / ((s + k - 2) * (t + k - 2)) :=
    div_pos (mul_pos (mul_pos (by linarith) (k_sub_two_add_inv_pos hk)) (by linarith))
      (mul_pos hs ht)
  linarith

/-- The step is monotone on arguments with positive denominators. -/
private theorem isolationStep_le {k s t : ℝ} (hk : 2 ≤ k) (hs : 0 < s + k - 2)
    (ht : 0 < t + k - 2) (hst : s ≤ t) :
    (k + 1) * (s - 1 / k) / (s + k - 2) ≤ (k + 1) * (t - 1 / k) / (t + k - 2) := by
  have h := isolationStep_sub hk hs ht
  have hp : 0 ≤ (k + 1) * (k - 2 + 1 / k) * (t - s) / ((s + k - 2) * (t + k - 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (k_sub_two_add_inv_pos hk).le)
      (by linarith)) (mul_pos hs ht).le
  linarith

/-- A root `α` of `α ^ 2 - 3 α + 1 + 1 / k = 0` is a fixed point of the step. -/
private theorem isolationStep_fixed {k α : ℝ} (hk : 0 < k)
    (hα : α ^ 2 - 3 * α + 1 + 1 / k = 0) (hd : α + k - 2 ≠ 0) :
    (k + 1) * (α - 1 / k) / (α + k - 2) = α := by
  have hk' : k * (1 / k) = 1 := by rw [mul_one_div, div_self hk.ne']
  rw [div_eq_iff hd]
  linear_combination (-1 : ℝ) * hα + (-1 : ℝ) * hk'

/-- `α_k` is a root of `α ^ 2 - 3 α + 1 + 1 / k = 0` for `k ≥ 2`. -/
private theorem isolationFixedPoint_quadratic {k : ℕ} (hk : 2 ≤ k) :
    isolationFixedPoint k ^ 2 - 3 * isolationFixedPoint k + 1 + 1 / (k : ℝ) = 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 5 - 4 / (k : ℝ) := by linarith [four_div_le_two hk']
  have hr := Real.sq_sqrt h0
  unfold isolationFixedPoint
  linear_combination (1 / 4 : ℝ) * hr

/-- `α_k ≥ 2` for `k ≥ 2`. -/
private theorem two_le_isolationFixedPoint {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ isolationFixedPoint k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ √(5 - 4 / (k : ℝ)) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 5 - 4 / (k : ℝ) by linarith [four_div_le_two hk'])
    rwa [Real.sqrt_one] at this
  unfold isolationFixedPoint
  linarith

/-- `α_k` is nondecreasing in `k` (from `k ≥ 1`). -/
private theorem isolationFixedPoint_mono {k : ℕ} (hk : 1 ≤ k) :
    isolationFixedPoint k ≤ isolationFixedPoint (k + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 4 / ((k + 1 : ℕ) : ℝ) ≤ 4 / (k : ℝ) := by
    push_cast
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have := Real.sqrt_le_sqrt (show 5 - 4 / (k : ℝ) ≤ 5 - 4 / ((k + 1 : ℕ) : ℝ) by linarith)
  unfold isolationFixedPoint
  linarith

/-- `α_k ≤ φ ^ 2 = (3 + √5) / 2` for `k ≥ 2`. -/
private theorem isolationFixedPoint_le_goldenRatio_sq {k : ℕ} (hk : 2 ≤ k) :
    isolationFixedPoint k ≤ φ ^ 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 0 ≤ 4 / (k : ℝ) := by positivity
  have h5 : √(5 - 4 / (k : ℝ)) ≤ √5 := Real.sqrt_le_sqrt (by linarith)
  have hsq : φ ^ 2 = (3 + √5) / 2 := by
    rw [Real.goldenRatio_sq]
    change (1 + √5) / 2 + 1 = (3 + √5) / 2
    ring
  unfold isolationFixedPoint
  rw [hsq]
  linarith

/-- The golden ratio facts: `5 / 2 < φ ^ 2 < 3`. -/
private theorem goldenRatio_sq_bounds : 5 / 2 < φ ^ 2 ∧ φ ^ 2 < 3 := by
  have h2 : (2 : ℝ) < √5 := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hφ : φ = (1 + √5) / 2 := rfl
  have hgt : 3 / 2 < φ := by
    rw [hφ]
    linarith
  have hlt : φ < 2 := Real.goldenRatio_lt_two
  have hsq := Real.goldenRatio_sq
  constructor <;> linarith

/-- The one-step inequality from `a - 2 / k` to `a - 2 / (k + 1)`, for `a ^ 2 = 3 a - 1`
and `a > 5 / 2`. -/
private theorem goldenRatio_sq_step {k : ℝ} (hk : 2 ≤ k) {a : ℝ} (ha : a ^ 2 = 3 * a - 1)
    (ha' : 5 / 2 < a) :
    a - 2 / (k + 1) ≤ (k + 1) * ((a - 2 / k) - 1 / k) / ((a - 2 / k) + k - 2) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 2 * k ≤ k ^ 2 := by nlinarith [mul_nonneg hk0.le (sub_nonneg.2 hk)]
  have hak : 5 / 2 * k ≤ a * k := mul_le_mul_of_nonneg_right ha'.le hk0.le
  have hD : 0 < a * k - 2 + k ^ 2 - 2 * k := by linarith
  have hDx : (a - 2 / k) + k - 2 ≠ 0 := by
    have : (a - 2 / k) + k - 2 = (a * k - 2 + k ^ 2 - 2 * k) / k := by
      field_simp
    rw [this]
    exact div_ne_zero hD.ne' hk0.ne'
  have hF : (k + 1) * ((a - 2 / k) - 1 / k) / ((a - 2 / k) + k - 2) =
      (k + 1) * (a * k - 3) / (a * k - 2 + k ^ 2 - 2 * k) := by
    field_simp
    ring
  have hT : a - 2 / (k + 1) = (a * (k + 1) - 2) / (k + 1) := by
    field_simp
  have h0 : a ^ 2 - 3 * a + 1 = 0 := by linarith
  have key : (k + 1) * (a * k - 3) * (k + 1) - (a * (k + 1) - 2) * (a * k - 2 + k ^ 2 - 2 * k)
      = (4 * k + 2) * a - (9 * k + 7) := by
    linear_combination (-(k ^ 2 + k)) * h0
  have hpos : (4 * k + 2) * (5 / 2) ≤ (4 * k + 2) * a :=
    mul_le_mul_of_nonneg_left ha'.le (by linarith)
  rw [hF, hT, div_le_div_iff₀ (by linarith) hD]
  linarith

/-- For `k ≥ 2` terminals, `2 ≤ s_k < α_k`. -/
theorem isolationExponent_lt_isolationFixedPoint {k : ℕ} (hk : 2 ≤ k) :
    isolationExponent k < isolationFixedPoint k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [isolationExponent_two]
    have h1 : (1 : ℝ) < √(5 - 4 / ((2 : ℕ) : ℝ)) := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
        (show (1 : ℝ) < 5 - 4 / ((2 : ℕ) : ℝ) by norm_num)
      rwa [Real.sqrt_one] at this
    unfold isolationFixedPoint
    linarith
  | succ n hn ih =>
    have hn1 : 1 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hs2 := two_le_isolationExponent n
    have hα2 := two_le_isolationFixedPoint hn
    have hd : isolationFixedPoint n + n - 2 ≠ 0 := by
      have : 0 < isolationFixedPoint n + n - 2 := by linarith
      exact this.ne'
    rw [isolationExponent_succ hn1]
    refine lt_of_lt_of_le ?_ (isolationFixedPoint_mono hn1)
    have hlt := isolationStep_lt (k := (n : ℝ)) hnR (by linarith) (by linarith) ih
    rw [isolationStep_fixed (by linarith) (isolationFixedPoint_quadratic hn) hd] at hlt
    exact hlt

/-- The exponents increase from `k = 2` on. -/
theorem isolationExponent_lt_succ {k : ℕ} (hk : 2 ≤ k) :
    isolationExponent k < isolationExponent (k + 1) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 := two_le_isolationExponent k
  have h1 := isolationExponent_lt_isolationFixedPoint hk
  have hα2 := two_le_isolationFixedPoint hk
  have hq := isolationFixedPoint_quadratic hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hk' : (k : ℝ) * (1 / k) = 1 := by
    rw [mul_one_div, div_self hk0]
  have hd : 0 < isolationExponent k + k - 2 := by linarith
  have e : ((k : ℝ) + 1) * (isolationExponent k - 1 / k)
      - isolationExponent k * (isolationExponent k + k - 2)
      = (isolationFixedPoint k - isolationExponent k)
        * (isolationExponent k - (3 - isolationFixedPoint k)) := by
    linear_combination (-1 : ℝ) * hq + (-1 : ℝ) * hk'
  have hpos : 0 < (isolationFixedPoint k - isolationExponent k)
      * (isolationExponent k - (3 - isolationFixedPoint k)) :=
    mul_pos (by linarith) (by linarith)
  rw [isolationExponent_succ (by omega : 1 ≤ k), lt_div_iff₀ hd]
  linarith

/-- The exponents stay below `φ ^ 2`. -/
theorem isolationExponent_lt_goldenRatio_sq {k : ℕ} (hk : 2 ≤ k) : isolationExponent k < φ ^ 2 :=
  (isolationExponent_lt_isolationFixedPoint hk).trans_le (isolationFixedPoint_le_goldenRatio_sq hk)

/-- The exponents stay above `φ ^ 2 - 2 / k`. -/
theorem goldenRatio_sq_sub_le_isolationExponent {k : ℕ} (hk : 2 ≤ k) :
    φ ^ 2 - 2 / k ≤ isolationExponent k := by
  obtain ⟨h52, h3⟩ := goldenRatio_sq_bounds
  have ha : (φ ^ 2) ^ 2 = 3 * φ ^ 2 - 1 := by
    linear_combination (φ ^ 2 + φ - 1) * Real.goldenRatio_sq
  induction k, hk using Nat.le_induction with
  | base =>
    have h22 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [isolationExponent_two, h22]
    linarith
  | succ n hn ih =>
    have hn1 : 1 ≤ n := by omega
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2n : 2 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hs2 := two_le_isolationExponent n
    rw [isolationExponent_succ hn1]
    push_cast
    calc φ ^ 2 - 2 / ((n : ℝ) + 1)
        ≤ ((n : ℝ) + 1) * ((φ ^ 2 - 2 / n) - 1 / n) / ((φ ^ 2 - 2 / n) + n - 2) :=
          goldenRatio_sq_step hnR ha h52
      _ ≤ ((n : ℝ) + 1) * (isolationExponent n - 1 / n) / (isolationExponent n + n - 2) :=
          isolationStep_le hnR (by linarith) (by linarith) ih

/-- The isolation exponents increase strictly from two terminals on. -/
theorem isolationExponent_strictMonoOn : StrictMonoOn isolationExponent (Set.Ici 2) := by
  intro m hm n hn hmn
  have hm2 : 2 ≤ m := hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  clear hmn hm hn
  induction d with
  | zero => exact isolationExponent_lt_succ hm2
  | succ d ih =>
    rw [show m + (d + 1) + 1 = m + d + 1 + 1 by omega]
    exact lt_trans ih (isolationExponent_lt_succ (by omega))

/-- The isolation exponents tend to `φ ^ 2 = (3 + √5) / 2`. -/
theorem tendsto_isolationExponent : Tendsto isolationExponent atTop (𝓝 (φ ^ 2)) := by
  have hlow : Tendsto (fun k : ℕ => φ ^ 2 - 2 / (k : ℝ)) atTop (𝓝 (φ ^ 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact goldenRatio_sq_sub_le_isolationExponent hk
  · filter_upwards [eventually_ge_atTop 2] with k hk
    exact (isolationExponent_lt_goldenRatio_sq hk).le

end Percolation
