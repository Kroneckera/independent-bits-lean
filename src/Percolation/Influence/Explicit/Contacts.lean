/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Excess
public import Percolation.Influence.ExcessVariance
public import Percolation.Influence.Explicit.Multiplicity

/-!
# Contacts in a network with small expected cluster squares

Outline: `GUIDE.md` §11.4.

Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1 (the explicit weaker
bound).

Consider a network without terminals: the vertices have mass `0` and the hyperedges mass `1`, so
the mass of a cluster is its number of open hyperedges. Let `Q = ∑_C (mass C) ^ 2`, the case
`φ y = y ^ 2` of `Network.clusterSum`. With at most `m` hyperedges, all open with the probability
`0.4985 ≤ q ≤ 1 / 2`, `b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8` and a scale `s = 16 ^ j`, `j ≥ 2 b`, the
contacts `k_{i,s}` satisfy (`Network.sum_bernExp_contacts_sub_one_le_sqrt`)
`∑ᵢ E_q (k_{i,s} - 1)₊ ≤ 158 √(m E_q Q / b) / s + 4.2`.

The excess `G_s` is paired with the scores of the auxiliary scales
(`BernoulliCube.sum_mul_sum_bernExp_coordDeriv_le`). Up to the factor `1 - 10 ^ (-6)`, the pairing
is at least `s` times the number of large contacts that survive the thinning, by the insertion
increment `D_i G_s ≥ s (k_{i,s} - 1)₊`, and that number is at least `0.5065 b` times the left side,
up to `2.1 b`, by the survival with multiplicity. The pairing is at most `√(Var G_s)` times the
norm of the scores, with `Var_q G_s ≤ E_q Q` (`Network.bernExp_sq_excessMass_sub_le`) and the
second moment `6401 m b` of the scores (`Network.sum_window_le`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

/-! ### The explicit contact bound -/

/-- The pairing of the excess with the scores is at least `(1 - 10 ^ (-6)) s` times the expected
number of surviving large contacts. -/
theorem le_sum_mul_sum_bernExp_coordDeriv {B : ℕ} (hB : 6 ≤ B) {q : ℝ} (hq : 0.4985 ≤ q)
    (hq' : q ≤ 1 / 2) {s : ℝ} (hs : 0 ≤ s) :
    (1 - 1 / 10 ^ 6) * s * ∑ a ∈ windowIndices B, ∑ i,
        bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
          G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ) *
            ((G.contacts 0 1 s (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ)) ≤
      ∑ a ∈ windowIndices B, (1 - q) / (1 - auxLevels B q (a + 1)) *
        ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
          G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ) *
            coordDeriv (G.excessMass 0 1 s) i (levelConfig (2 * B + 1) ξ)) := by
  have hB2 : 2 ≤ B := by omega
  have h1 := auxLevels_lt_one hB2 hq hq'
  have hβ : IsBias (levelBias (ι := E) (auxLevels B q) (2 * B + 1)) :=
    isBias_levelBias (monotone_auxLevels hB2 hq) h1
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  -- the coefficient of the window is close to `1`
  have hc : 1 - 1 / 10 ^ 6 ≤ (1 - q) / (1 - auxLevels B q (a + 1)) := by
    refine (le_div_iff₀ (sub_pos.2 (h1 _))).2 ?_
    obtain ⟨k, hk, rfl⟩ := mem_windowIndices.1 ha
    rw [auxLevels_top hk]
    exact mul_one_sub_scaleHigh_le hq' (by omega)
  rw [mul_assoc]
  refine mul_le_mul hc ?_ (mul_nonneg hs (sum_nonneg fun i _ => bernExp_nonneg hβ fun ξ =>
    mul_nonneg (G.twoContacts_nonneg _ i _) (Nat.cast_nonneg _))) (le_trans (by norm_num) hc)
  rw [mul_sum]
  refine sum_le_sum fun i _ => (bernExp_const_mul _ _ _).symm.le.trans (bernExp_mono hβ fun ξ => ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (G.mul_contacts_sub_one_le_coordDeriv (w := 0) (ν := 1)
    (fun _ => le_rfl) (fun _ => zero_le_one) hs _ i) (G.twoContacts_nonneg _ i _)

/-- The expected number of surviving large contacts is the total number of large contacts on all
the scales minus those that do not survive. -/
theorem sum_bernExp_twoContacts_mul_add {B : ℕ} (hB : 2 ≤ B) {q : ℝ} (hq : 0.4985 ≤ q)
    (hq' : q ≤ 1 / 2) (s : ℝ) :
    ∑ a ∈ windowIndices B, ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
        G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ) *
          ((G.contacts 0 1 s (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ)) +
      ∑ a ∈ windowIndices B, ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
        (1 - G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ)) *
          ((G.contacts 0 1 s (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ)) =
      B * ∑ i, bernExp (fun _ => q) (fun ω => ((G.contacts 0 1 s ω i - 1 : ℕ) : ℝ)) := by
  have hterm : ∀ a ∈ windowIndices B,
      (∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
          G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ) *
            ((G.contacts 0 1 s (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ)) +
        ∑ i, bernExp (levelBias (auxLevels B q) (2 * B + 1)) (fun ξ =>
          (1 - G.twoContacts (16 ^ (B + a / 2)) i (levelConfig a ξ)) *
            ((G.contacts 0 1 s (levelConfig (2 * B + 1) ξ) i - 1 : ℕ) : ℝ))) =
      ∑ i, bernExp (fun _ => q) (fun ω => ((G.contacts 0 1 s ω i - 1 : ℕ) : ℝ)) := by
    intro a _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hc := bernExp_levelConfig (ι := E) (L := 2 * B + 1) (auxLevels_zero B q)
      (fun j => (auxLevels_lt_one hB hq hq' j).ne) (le_refl (2 * B + 1))
      (fun ω => ((G.contacts 0 1 s ω i - 1 : ℕ) : ℝ))
    rw [auxLevels_base] at hc
    rw [← hc, ← bernExp_add]
    exact bernExp_congr _ fun ξ => by ring
  rw [← sum_add_distrib, sum_congr rfl hterm, sum_windowIndices]
  simp only [sum_const, card_range, nsmul_eq_mul]

/-- The final arithmetic of the contact bound: from the pairing
`(1 - 10 ^ (-6)) s (0.5065 b D - 2.1 b) ≤ √Q √(6401 m b)`, `D ≤ 158 √(m Q / b) / s + 4.2`. -/
private theorem le_of_mul_sub_le_sqrt_mul_sqrt {D Q s b m : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hQ : 0 ≤ Q)
    (h : (1 - 1 / 10 ^ 6) * s * (0.5065 * b * D - 2.1 * b) ≤ √Q * √(6401 * m * b)) :
    D ≤ 158 * √(m * Q / b) / s + 4.2 := by
  have hroot : √Q * √(6401 * m * b) = b * (√6401 * √(m * Q / b)) := by
    rw [← Real.sqrt_mul hQ, show Q * (6401 * m * b) = b ^ 2 * (6401 * (m * Q / b)) by field_simp,
      Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le, Real.sqrt_mul (by norm_num)]
  have h80 : √(6401 : ℝ) ≤ 80.01 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hS : 0 ≤ √(m * Q / b) := Real.sqrt_nonneg _
  rw [hroot] at h
  generalize √(m * Q / b) = S at h hS ⊢
  have h1 : (1 - 1 / 10 ^ 6) * (s * (0.5065 * D - 2.1)) ≤ 80.01 * S := by
    refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h80 hS) hb.le))) hb
    ring
  rw [← sub_le_iff_le_add, le_div_iff₀ hs]
  linarith only [h1, hS, hs]

/-- **Contacts in a network with small expected cluster squares.** In a network with at most `m`
hyperedges of mass `1` and no vertex mass, all open with the probability `0.4985 ≤ q ≤ 1 / 2`, with
`b = ⌊log_{2 ^ 32} m⌋ ≥ 2 ^ 8` and a scale `s = 16 ^ j`, `j ≥ 2 b`,
`∑ᵢ E_q (k_{i,s} - 1)₊ ≤ 158 √(m E_q Q / b) / s + 4.2`. -/
theorem sum_bernExp_contacts_sub_one_le_sqrt {m j : ℕ} {q : ℝ} (hE : Fintype.card E ≤ m)
    (hb : 2 ^ 8 ≤ Nat.log (2 ^ 32) m) (hj : 2 * Nat.log (2 ^ 32) m ≤ j)
    (hq : 0.4985 ≤ q) (hq' : q ≤ 1 / 2) :
    ∑ i, bernExp (fun _ => q) (fun ω => ((G.contacts 0 1 (16 ^ j) ω i - 1 : ℕ) : ℝ)) ≤
      158 * √(m * bernExp (fun _ => q) (G.clusterSum 0 1 (· ^ 2)) / Nat.log (2 ^ 32) m) / 16 ^ j +
        4.2 := by
  have hmult := G.sum_bernExp_one_sub_twoContacts_mul_le hE rfl hb hj hq hq'
  have hB6 : 6 ≤ Nat.log (2 ^ 32) m := (by norm_num : 6 ≤ 2 ^ 8).trans hb
  generalize Nat.log (2 ^ 32) m = B at *
  have hB2 : 2 ≤ B := by omega
  have hs : (0 : ℝ) < 16 ^ j := by positivity
  have hqb : IsBias (fun _ : E => q) := fun _ => ⟨by linarith, by linarith⟩
  -- the pairing, bounded above by Cauchy–Schwarz, the variance and the second moment
  have hP := sum_mul_sum_bernExp_coordDeriv_le (auxLevels_zero B q) (monotone_auxLevels hB2 hq)
    (auxLevels_lt_one hB2 hq hq') (windowIndices B) (fun a ha => auxLevels_lt_succ_of_mem ha q)
    (fun a i => G.twoContacts (16 ^ (B + a / 2)) i) (fun a _ i => G.dependsOn_twoContacts _ i)
    (G.excessMass 0 1 (16 ^ j))
  rw [auxLevels_base] at hP
  have hupper := hP.trans (mul_le_mul (Real.sqrt_le_sqrt (G.bernExp_sq_excessMass_sub_le hqb
    (w := 0) (ν := 1) (fun _ => le_rfl) (fun _ => zero_le_one) hs.le))
    (Real.sqrt_le_sqrt (G.sum_window_le hE (by omega) hq hq')) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  -- the pairing, bounded below by the surviving large contacts
  have hlow := G.le_sum_mul_sum_bernExp_coordDeriv hB6 hq hq' hs.le
  have hsplit := G.sum_bernExp_twoContacts_mul_add hB2 hq hq' (16 ^ j)
  refine le_of_mul_sub_le_sqrt_mul_sqrt hs (Nat.cast_pos.2 (by omega))
    (bernExp_nonneg hqb fun ω => G.clusterSum_nonneg 0 1 sq_nonneg ω)
    ((mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hs.le)).trans (hlow.trans hupper))
  linarith only [hsplit, hmult]

end Percolation.Network
