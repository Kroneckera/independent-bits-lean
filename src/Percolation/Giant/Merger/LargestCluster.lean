/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Variance
public import Mathlib.Algebra.Ring.Identities
public import Percolation.Giant.Merger.Poincare
public import Percolation.Giant.PartitionMass
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Tools.Order.ClassSum
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Variance of the largest cluster from the merger Poincaré inequality

Outline: `GUIDE.md` §8. For `Q` the sum of the squared cluster masses, the merger energy
of `√Q` plus half the squared error in approximating `L₁` is at most `Q - L₁²`. A merger
Poincaré constant `K` therefore gives the variance bound `(K + 2) E[Q - L₁²]`. Removing
one largest cluster also gives the pointwise comparison `Q - L₁² ≤ L₂ (1 - L₁)`.
-/

@[expose] public section

open BernoulliCube Finset Percolation

namespace Setoid

variable {V : Type*}

/-- Each unordered pair of distinct classes has two orderings. -/
theorem two_nsmul_sum_classPairs [Finite V] (π : Setoid V) [Fintype (Quotient π)]
    {M : Type*} [AddCommMonoid M] (f : Sym2 (Quotient π) → M) :
    2 • (∑ P ∈ π.classPairs, f P) =
      ∑ p ∈ (univ : Finset (Quotient π)).offDiag, f s(p.1, p.2) := by
  classical
  have hmap : ∀ p ∈ (univ : Finset (Quotient π)).offDiag, s(p.1, p.2) ∈ π.classPairs :=
    fun _ hp => mk_mem_classPairs.2 (mem_offDiag.1 hp).2.2
  rw [smul_sum, ← sum_fiberwise_of_maps_to (g := Sym2.mk.uncurry) hmap]
  refine sum_congr rfl fun P hP => ?_
  induction P using Sym2.ind with
  | _ A B =>
    have hAB := mk_mem_classPairs.1 hP
    have hfiber : {p ∈ (univ : Finset (Quotient π)).offDiag | Sym2.mk.uncurry p = s(A, B)} =
        {(A, B), (B, A)} := by
      ext p
      have hmem (h : s(p.1, p.2) = s(A, B)) : p ∈ (univ : Finset (Quotient π)).offDiag :=
        mem_offDiag.2 ⟨mem_univ _, mem_univ _, mk_mem_classPairs.1 (h.symm ▸ hP)⟩
      rw [mem_filter, Function.uncurry, and_iff_right_of_imp hmem]
      change p ∈ Sym2.mk.uncurry ⁻¹' {s(A, B)} ↔ _
      rw [Sym2.mk_fiber]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_insert, mem_singleton]
    rw [hfiber, sum_pair (by simp [hAB]), two_nsmul]
    exact congrArg (fun P => f s(A, B) + f P) Sym2.eq_swap

variable [Fintype V] (π : Setoid V) {w : V → ℝ}

private theorem exists_classMass_eq_nthMass_one (hw : IsProbWeight w) :
    ∃ A, π.classMass w A = π.nthMass w 1 := by
  obtain ⟨v, -⟩ := nonempty_of_sum_ne_zero (hw.sum_eq_one.trans_ne one_ne_zero)
  have : Nonempty V := ⟨v⟩
  obtain ⟨z, hz⟩ := exists_mass_singleton_eq_nthMass_one (r := π) hw.nonneg
  exact ⟨⟦z⟧, by rw [classMass_mk, ← mass_singleton, hz]⟩

private theorem classMass_le_second_of_ne {A B : Quotient π}
    (hA : π.classMass w A = π.nthMass w 1) (hBA : B ≠ A) : π.classMass w B ≤ π.nthMass w 2 := by
  classical
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨b, rfl⟩ := Quotient.exists_rep B
  have h : ∀ x ∈ ({b} : Finset V), ¬π x a := by
    simpa only [mem_singleton, forall_eq] using (mt Quotient.sound hBA : ¬π b a)
  rw [classMass_mk, ← mass_singleton, nthMass_one] at hA
  rw [classMass_mk, ← mass_singleton, π.nthMass_succ w 1, le_sub_iff_add_le, ← hA,
    ← mass_insert h]
  exact mass_le_topMass ((card_insert_le _ _).trans (by simp))

/-- After removing one largest class, each remaining mass is at most the second largest.
In particular, the bound holds even if the largest mass is attained more than once. -/
theorem classSum_sq_sub_nthMass_one_sq_le_second_mul (hw : IsProbWeight w) :
    π.classSum w (fun m => m ^ 2) - π.nthMass w 1 ^ 2 ≤
      π.nthMass w 2 * (1 - π.nthMass w 1) := by
  classical
  obtain ⟨A, hA⟩ := π.exists_classMass_eq_nthMass_one hw
  calc
    _ = ∑ B ∈ univ.erase A, π.classMass w B ^ 2 := by
      rw [sum_erase_eq_sub (mem_univ A), hA]
      rfl
    _ ≤ ∑ B ∈ univ.erase A, π.nthMass w 2 * π.classMass w B := by
      refine sum_le_sum fun B hB => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (π.classMass_le_second_of_ne hA (mem_erase.1 hB).1)
        (sum_nonneg fun v _ => hw.nonneg v)
    _ = _ := by rw [← mul_sum, sum_erase_eq_sub (mem_univ A), sum_classMass, hw.sum_eq_one, hA]

/-! ### Merger energy of the square root of the sum of squares -/

private theorem sq_sqrt_add_two_mul_sub_mul_le {Q z : ℝ} (hQ : 0 ≤ Q) (hz : 0 ≤ z) :
    (√(Q + 2 * z) - √Q) ^ 2 * Q ≤ z ^ 2 := by
  have h : Q ≤ Q + 2 * z := le_add_of_nonneg_right (mul_nonneg zero_le_two hz)
  calc
    _ = ((√(Q + 2 * z) - √Q) * √Q) ^ 2 := by rw [mul_pow, Real.sq_sqrt hQ]
    _ ≤ _ := by
      refine pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt h))
        (Real.sqrt_nonneg _)) ?_ 2
      rw [sub_mul, Real.mul_self_sqrt hQ]
      have hprod := two_mul_le_add_sq (√(Q + 2 * z)) (√Q)
      rw [Real.sq_sqrt (hQ.trans h), Real.sq_sqrt hQ] at hprod
      linarith only [hprod]

/-- The gain in the sum of squares is twice the product of the two masses. -/
private theorem classSum_sq_mergePair {A B : Quotient π} (hne : A ≠ B) :
    (π.mergePair s(A, B)).classSum w (fun m => m ^ 2) =
      π.classSum w (fun m => m ^ 2) + 2 * (π.classMass w A * π.classMass w B) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep A
  obtain ⟨b, rfl⟩ := Quotient.exists_rep B
  rw [mergePair_mk, classSum_sup_block_pair (mt Quotient.sound hne), classMass_mk, classMass_mk]
  congr 1
  ring

/-- The diagonal term of one largest class pays for the squared approximation error. -/
private theorem energy_add_half_sq_le {Q L A : ℝ} (hQ : 0 < Q) (hL : 0 ≤ L)
    (hA : 2 * A * Q ≤ Q * Q - L ^ 2 * L ^ 2) : A + (L - √Q) ^ 2 / 2 ≤ Q - L ^ 2 := by
  have herr : (L - √Q) ^ 2 * Q ≤ (Q - L ^ 2) ^ 2 := by
    calc
      _ ≤ (L - √Q) ^ 2 * (L + √Q) ^ 2 := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.1 (le_add_of_nonneg_left hL)).2 (sq_nonneg _)
      _ = _ := by
        rw [← mul_pow, mul_comm, ← sq_sub_sq, Real.sq_sqrt hQ.le, ← neg_sub Q, neg_sq]
  refine le_of_mul_le_mul_right ?_ hQ
  linear_combination hA / 2 + herr / 2

private theorem sum_merger_sqrt_classSum_sq_add_le (hw : IsProbWeight w) :
    let Q := π.classSum w fun m => m ^ 2
    let F := fun r : Setoid V => √(r.classSum w fun m => m ^ 2)
    (∑ P ∈ π.classPairs, (F (π.mergePair P) - F π) ^ 2) +
        (π.nthMass w 1 - F π) ^ 2 / 2 ≤ Q - π.nthMass w 1 ^ 2 := by
  classical
  intro Q F
  let S (A : Quotient π) := π.classMass w A ^ 2
  have hQ : 0 < Q := by
    have hsum := (π.sum_classMass w).trans hw.sum_eq_one
    obtain ⟨A, hA, ha⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    exact sum_pos' (f := S) (fun _ _ => sq_nonneg _) ⟨A, hA, sq_pos_of_ne_zero ha⟩
  have hmass (A : Quotient π) : 0 ≤ π.classMass w A := sum_nonneg fun v _ => hw.nonneg v
  let D (P : Sym2 (Quotient π)) := (F (π.mergePair P) - F π) ^ 2
  have hpair (A B : Quotient π) (hne : A ≠ B) : D s(A, B) * Q ≤ S A * S B := by
    dsimp only [D, F, S]
    rw [π.classSum_sq_mergePair hne, ← mul_pow]
    exact sq_sqrt_add_two_mul_sub_mul_le hQ.le (mul_nonneg (hmass A) (hmass B))
  refine energy_add_half_sq_le hQ (nthMass_nonneg hw.nonneg 1) ?_
  calc
    2 * (∑ P ∈ π.classPairs, D P) * Q =
        ∑ p ∈ (univ : Finset (Quotient π)).offDiag, D s(p.1, p.2) * Q := by
      rw [two_mul, ← two_nsmul, two_nsmul_sum_classPairs, sum_mul]
    _ ≤ ∑ p ∈ (univ : Finset (Quotient π)).offDiag, S p.1 * S p.2 :=
      sum_le_sum fun _ hp => hpair _ _ (mem_offDiag.1 hp).2.2
    _ = Q * Q - ∑ A, S A * S A := sum_offDiag_mul univ S S
    _ ≤ _ := by
      obtain ⟨A, hA⟩ := π.exists_classMass_eq_nthMass_one hw
      refine sub_le_sub_left ?_ _
      rw [← hA]
      exact single_le_sum (f := fun B => S B * S B) (fun _ _ => mul_self_nonneg _) (mem_univ A)

end Setoid

namespace Percolation

/-! ### Transferring the variance bound to the largest mass -/

/-- Two-dimensional Cauchy–Schwarz with coefficients `√K` and `√2`. -/
private theorem sq_sqrt_mul_add_sqrt_le {K A B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (√(K * A) + √B) ^ 2 ≤ (K + 2) * (A + B / 2) := by
  have h := sq_add_sq_mul_sq_add_sq (x₁ := √K) (x₂ := √2) (y₁ := √(B / 2)) (y₂ := √A)
  rw [Real.sq_sqrt hK, Real.sq_sqrt zero_le_two, Real.sq_sqrt (div_nonneg hB zero_le_two),
    Real.sq_sqrt hA, add_comm (B / 2), ← Real.sqrt_mul hK A, ← Real.sqrt_mul zero_le_two (B / 2),
    mul_div_cancel₀ B two_ne_zero] at h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h.symm

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {p : E → ℝ} {w : V → ℝ}

/-- An all-pairs merger Poincaré inequality with constant `K` controls the variance of the
largest mass by `K + 2` times the expected sum of squares of the remaining masses. -/
theorem bernCov_nthMass_one_le_sum_sq_of_mergerPoincare (hp : IsBias p) (hw : IsProbWeight w)
    {K : ℝ} (hK : 0 ≤ K) (hMP : ∀ F : Setoid V → ℝ,
      bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ K * bernExp p fun ω =>
        ∑ P ∈ (G.conn ω).classPairs, (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2) :
    bernCov p (fun ω => (G.conn ω).nthMass w 1) (fun ω => (G.conn ω).nthMass w 1) ≤
      (K + 2) * bernExp p fun ω =>
        (G.conn ω).classSum w (fun m => m ^ 2) - (G.conn ω).nthMass w 1 ^ 2 := by
  let F (π : Setoid V) := √(π.classSum w fun m => m ^ 2)
  let X (ω : E → Bool) := F (G.conn ω)
  let L (ω : E → Bool) := (G.conn ω).nthMass w 1
  let A (ω : E → Bool) := ∑ P ∈ (G.conn ω).classPairs, (F ((G.conn ω).mergePair P) - X ω) ^ 2
  let B (ω : E → Bool) := (L ω - X ω) ^ 2
  have hsd : √(bernCov p L L) ≤ √(K * bernExp p A) + √(bernExp p B) := by
    refine (Real.sqrt_le_sqrt (bernCov_self_le_bernExp_sub_sq p L (bernExp p X))).trans ?_
    have h := sqrt_bernExp_add_sq_le hp (fun ω => L ω - X ω) (fun ω => X ω - bernExp p X)
    simp only [sub_add_sub_cancel, ← bernCov_self_eq_bernExp_sub_sq] at h
    rw [add_comm]
    exact h.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (hMP F)))
  have hA : 0 ≤ bernExp p A := bernExp_nonneg hp fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ bernExp p B := bernExp_nonneg hp fun _ => sq_nonneg _
  refine (Real.sqrt_le_iff.1 hsd).2.trans ((sq_sqrt_mul_add_sqrt_le hK hA hB).trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hK zero_le_two)
  rw [← bernExp_div_const, ← bernExp_add]
  exact bernExp_mono hp fun ω => (G.conn ω).sum_merger_sqrt_classSum_sq_add_le hw

namespace Network.IsBond

/-- In a bond network the variance of `L₁` is bounded by `10 ^ 6 + 2` times the expected
sum of squared cluster masses after removing one largest cluster. -/
theorem bernCov_nthMass_one_le_sum_sq (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w) :
    bernCov p (fun ω => (G.conn ω).nthMass w 1) (fun ω => (G.conn ω).nthMass w 1) ≤
      (10 ^ 6 + 2) * bernExp p fun ω =>
        (G.conn ω).classSum w (fun m => m ^ 2) - (G.conn ω).nthMass w 1 ^ 2 :=
  bernCov_nthMass_one_le_sum_sq_of_mergerPoincare hp hw (by positivity)
    (hG.bernCov_le_allPairsMergerEnergy hp)

/-- In a bond network the variance of `L₁` is at most `(10 ^ 6 + 2) E[L₂ (1 - L₁)]`. -/
theorem bernCov_nthMass_one_le_second_mul (hG : G.IsBond) (hp : IsBias p) (hw : IsProbWeight w) :
    bernCov p (fun ω => (G.conn ω).nthMass w 1) (fun ω => (G.conn ω).nthMass w 1) ≤
      (10 ^ 6 + 2) * bernExp p fun ω =>
        (G.conn ω).nthMass w 2 * (1 - (G.conn ω).nthMass w 1) :=
  (hG.bernCov_nthMass_one_le_sum_sq hp hw).trans <| mul_le_mul_of_nonneg_left
    (bernExp_mono hp fun ω => (G.conn ω).classSum_sq_sub_nthMass_one_sq_le_second_mul hw)
    (by positivity)

end Network.IsBond

end Percolation
