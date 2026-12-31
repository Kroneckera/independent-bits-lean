/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.BlockTerms
public import Percolation.Influence.BondExponent.RankBill.ShortReachedBlocks
public import Percolation.Influence.BondExponent.RankBill.ShortRankConcavity

/-!
# The pointwise short-step bound

The centered likelihood gives the difference of the two capped-rank deductions. We sum over
initial classes, since distinct searches in the same component may read different intervals.
The cap becomes the kernel after normalization. See `GUIDE.md` §11.6, equation (5).
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E}
  (π : Setoid V) (a b : V) {r : E → ℝ}

namespace Short

private theorem kernel_cap (L : ℝ) (y : ℕ) :
    bThresh ^ 2 * ((y : ℝ) / (y + 1 : ℝ) * bKernel (Real.exp (-L) * Real.sqrt y)) =
      min (y : ℝ) (bThresh ^ 2 * Real.exp (2 * L)) / (y + 1 : ℝ) := by
  have hh : 0 < bThresh := by unfold bThresh; norm_num
  let x := Real.exp (-L) * Real.sqrt y
  have hx : 0 ≤ x := by unfold x; positivity
  have h : x ^ 2 * Real.exp (2 * L) = y := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_right_comm, ← Real.exp_natCast_mul,
      ← Real.exp_add, Nat.cast_ofNat, mul_neg, neg_add_cancel, Real.exp_zero, one_mul]
  rw [bKernel_apply]
  rcases le_total x bThresh with he | he
  · have hy := h.ge.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2)
      (Real.exp_pos _).le)
    rw [max_eq_left he, min_eq_left hy]
    field_simp
  · have hy := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le he 2)
      (Real.exp_pos (2 * L)).le).trans_eq h
    have hx' := hh.trans_le he
    rw [max_eq_right he, min_eq_right hy]
    field_simp
    linear_combination -h

open Classical in
private noncomputable def piece (s : ℝ) (P : ℕ → Prop) (S : Finset V) : ℝ :=
  if P (Clock.scanEqvClassCard π S - 1) then share π a b s S else 0

private theorem piece_nonneg {s : ℝ} (hs : 0 ≤ s) (P : ℕ → Prop) (S : Finset V) :
    0 ≤ piece π a b s P S := by
  unfold piece
  split
  · exact share_nonneg π a b s hs S
  · exact le_rfl

open Classical in
private noncomputable def part (G : Network V E) (π : Setoid V) (a b : V) (s : ℝ)
    (P : ℕ → Prop) (O : E → Bool) : ℝ :=
  ∑ q : Quotient π, piece π a b s P (univ.filter fun w => (π ⊔ G.conn O) q.out w)

omit [Fintype E] [DecidableEq E] in
private theorem part_add (G : Network V E) {s : ℝ} (hs : 0 ≤ s) (O : E → Bool) :
    part G π a b s (bKStar ≤ ·) O + part G π a b s (fun y => 0 < y ∧ y < bKStar) O =
      deduction G π a b s O := by
  classical
  rw [part, part, ← sum_add_distrib, deduction_apply]
  refine sum_congr rfl fun q _ => ?_
  let S := univ.filter fun w => (π ⊔ G.conn O) q.out w
  let y := Clock.scanEqvClassCard π S - 1
  unfold piece
  rcases le_or_gt bKStar y with hy | hy
  · rw [ite_eq_left hy, ite_eq_right (fun h => hy.not_gt h.2), add_zero]
  · rw [ite_eq_right hy.not_ge, zero_add]
    by_cases hp : 0 < y
    · rw [ite_eq_left ⟨hp, hy⟩]
    · have hz : Clock.scanEqvClassCard π S - 1 = 0 := Nat.eq_zero_of_not_pos hp
      rw [ite_eq_right (fun h => hp h.1), share_apply]
      unfold S at hz
      simp only [hz, Nat.cast_zero, min_eq_left hs, zero_div, ite_self]

open Classical in
private theorem scan_diff (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t < 1) {f : Finset V → ℝ} (hf : ∀ S, 0 ≤ f S) :
    let A (O : E → Bool) (q : Quotient π) :=
      f (univ.filter fun w => (π ⊔ G.conn O) q.out w)
    (markedPoissonExp r fun _ ρ u _ => ∑ q : Quotient π,
      A (occupied ρ) q * (bondScanLikelihood G π r ρ u q.out t - 1)) =
      bernExp (rateBias fun e => (1 - t) * r e) (fun O => ∑ q, A O q) -
        bernExp (rateBias r) (fun O => ∑ q, A O q) := by
  intro A
  let U := Real.exp (t * ∑ e, r e)
  let M := ∑ S, f S
  have hA (O) (q) : |A O q| ≤ M := by
    unfold A
    rw [abs_of_nonneg (hf _)]
    exact single_le_sum (f := f) (fun S _ => hf S) (mem_univ _)
  let B (q : Quotient π) (n : ℕ) (ρ : Fin n → E) (u : Fin n → ℝ) :=
    A (occupied ρ) q * (bondScanLikelihood G π r ρ u q.out t - 1)
  have hB (q n ρ u) : |B q n ρ u| ≤ M * (U + 1) := by
    have h := bondScanLikelihood_mem_Icc G π hr ρ u q.out ht0 ht.le
    rw [show B q n ρ u = _ * _ from rfl, abs_mul]
    refine mul_le_mul (hA _ _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hA (occupied ρ) q))
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg h.1, abs_one]
    exact add_le_add_left h.2 _
  have hm (q n ρ) : Measurable (B q n ρ) :=
    measurable_const.mul (((measurable_bondScanLikelihood G π r ρ q.out).comp
      (measurable_const.prodMk measurable_id)).sub measurable_const)
  rw [markedPoissonExp_sum_s hr univ (f := B) (fun q _ => hB q) (fun q _ => hm q),
    bernExp_finset_sum, bernExp_finset_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [eq_sub_iff_add_eq, ← markedPoissonExp_occupied r (fun O => A O q)]
  rw [← markedPoissonExp_add_s hr (hB q) (g := fun _ ρ _ => A (occupied ρ) q)
    (fun _ ρ _ => hA (occupied ρ) q) (hm q) (fun _ _ => measurable_const)]
  simp only [B, mul_sub, mul_one, sub_add_cancel]
  exact markedPoissonExp_bondScanLikelihood_eq hG π hr q.out ht0 ht hf

omit [Fintype E] in
open Classical in
private theorem piece_occ (G : Network V E) (L : ℝ) (P : ℕ → Prop) {n : ℕ} (ρ : Fin n → E)
    (v : V) :
    piece π a b (bThresh ^ 2 * Real.exp (2 * L)) P
      (univ.filter fun w => (π ⊔ G.conn (occupied ρ)) v w) =
    let y := bondCompRank G π ρ v
    if bondCompNonterm G π a b ρ v ∧ P y then
      bThresh ^ 2 * ((y : ℝ) / (y + 1 : ℝ) * bKernel (Real.exp (-L) * Real.sqrt y)) else 0 := by
  simp only [piece, share, kernel_cap, bondCompNonterm_iff, bondCompRank, mem_filter,
    mem_univ, true_and]
  rw [← ite_and]
  exact if_congr and_comm rfl rfl

private theorem block_eq (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hZ : 0 < expOpenRank G π r)
    {L : ℝ} (hL : 0 < L) (P : ℕ → Prop) :
    let s := bThresh ^ 2 * Real.exp (2 * L)
    bThresh ^ 2 * expOpenRank G π r * bondBlockTerm G π a b r P L =
      bernExp (rateBias fun e => (1 - Real.exp (-L)) * r e) (part G π a b s P) -
        bernExp (rateBias r) (part G π a b s P) := by
  classical
  intro s
  have ht := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have hs : 0 ≤ s := by unfold s; positivity
  have hd := scan_diff π hG hr (Real.exp_pos _).le ht (piece_nonneg π a b hs P)
  dsimp only at hd
  rw [bondBlockTerm, mul_assoc, ← mul_assoc (expOpenRank G π r), mul_inv_cancel₀ hZ.ne',
    one_mul, ← markedPoissonExp_const_mul]
  unfold part
  rw [← hd]
  apply congrArg (markedPoissonExp r)
  funext n ρ u v
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold s
  rw [piece_occ]
  dsimp only
  split
  · exact (mul_assoc _ _ _).symm
  · rw [mul_zero, zero_mul]

private theorem blocks_eq (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hZ : 0 < expOpenRank G π r)
    {L : ℝ} (hL : 0 < L) :
    let s := bThresh ^ 2 * Real.exp (2 * L)
    bThresh ^ 2 * expOpenRank G π r *
      (bondLargeBlockTerm G π a b r L + bondSmallBlockTerm G π a b r L) =
      bernExp (rateBias fun e => (1 - Real.exp (-L)) * r e) (deduction G π a b s) -
        bernExp (rateBias r) (deduction G π a b s) := by
  intro s
  have hs : 0 ≤ s := by unfold s; positivity
  have h (p : E → ℝ) : bernExp p (deduction G π a b s) =
      bernExp p (part G π a b s (bKStar ≤ ·)) +
        bernExp p (part G π a b s (fun y => 0 < y ∧ y < bKStar)) := by
    rw [← bernExp_add]
    exact bernExp_congr p fun O => (part_add π a b G hs O).symm
  rw [bondLargeBlockTerm_apply, bondSmallBlockTerm_apply, mul_add, block_eq π a b hG hr hZ hL,
    block_eq π a b hG hr hZ hL, h, h, sub_add_sub_comm]

private theorem normalize {Z q d dc t h u V K : ℝ} (hZ : 0 < Z) (hh : 0 < h)
    (pay : h * u * V + (q - dc) ≤ Z - d + h * u) (loss : Z - q ≤ t * Z)
    (blocks : h * Z * K = dc - d) :
    u / Z * V ≤ t / h + u / Z + K := by
  apply (mul_le_mul_iff_right₀ (mul_pos hh hZ)).mp
  rw [mul_add, mul_add, ← mul_assoc (h * Z), mul_assoc h Z (u / Z), mul_div_cancel₀ _ hZ.ne',
    mul_comm h Z, mul_assoc Z h (t / h), mul_div_cancel₀ _ hh.ne', mul_comm Z t,
    mul_comm Z h, blocks]
  linarith only [pay, loss]

end Short

/-- Equation (5): at every short age the normalized mean outgoing volume is bounded by the
rank loss, one terminal bonus and the large- and small-rank centered scan contributions. -/
theorem bond_short_eq5 {G : Network V E} (hG : G.IsBond) (eqv : Setoid V) (a b : V)
    {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (hZ : bZStar ≤ expOpenRank G eqv r) :
    ∀ L ∈ Set.Ioc bL0 (bondLongCutoff (expOpenRank G eqv r)),
      markedPoissonExp r (fun _ π _ mark =>
          Real.exp (2 * L) * bondOutVol G eqv r a b L π mark / expOpenRank G eqv r) ≤
        Real.exp (-L) / bThresh ^ 2 + Real.exp (2 * L) / expOpenRank G eqv r +
          bondLargeBlockTerm G eqv a b r L + bondSmallBlockTerm G eqv a b r L := by
  intro L hL
  have hpos : 0 < L := lt_trans (by unfold bL0; norm_num : 0 < bL0) hL.1
  have hz : 0 < expOpenRank G eqv r := (Real.exp_pos _).trans_le hZ
  have hh : 0 < bThresh ^ 2 := sq_pos_of_pos (by unfold bThresh; norm_num)
  have ht : Real.exp (-L) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos.le)⟩
  simp_rw [← div_mul_eq_mul_div]
  rw [markedPoissonExp_const_mul, add_assoc _ (bondLargeBlockTerm _ _ _ _ _ _)]
  exact Short.normalize hz hh (Short.mean_payment G eqv a b hr hpos hL.2)
    (expOpenRank_sub_scale_le hG eqv hr ht) (Short.blocks_eq eqv a b hG hr hz hpos)

end Percolation.Influence.BondExponent
