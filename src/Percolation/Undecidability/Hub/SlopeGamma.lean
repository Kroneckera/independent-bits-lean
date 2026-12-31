/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Hub.StarCoeff

/-!
# The tail weight of four slopes through the pair moments

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §1, catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

If every pair moment of slopes on four terminals is at most `K`, then at every star the product
over a set of at least two terminals is at most `max 1 K` times the sum of its pair products, so
the tail weight `Γ` is at most `4096 max 1 K ^ 2` (`slopeGamma_le`): the expansion of
`Hub/StarCoeff` holds with absolute constants without a bound on the slopes.
-/

@[expose] public section

open Finset

namespace Percolation

/-- Four nonnegative reals with pairwise products at most `M ≥ 1`: a set of at least two of them
has a pair whose product bounds the product over the set. -/
private theorem exists_pair_prod_le {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) {M : ℝ} (hM : 1 ≤ M)
    (hpair : ∀ i j, i ≠ j → x i * x j ≤ M) {X : Finset (Fin 4)} (hX : 2 ≤ X.card) :
    ∃ i ∈ X, ∃ j ∈ X, i ≠ j ∧ ∏ k ∈ X, x k ≤ M * (x i * x j) := by
  have hcard : X.card ≤ 4 := by simpa using card_le_univ X
  rcases (show X.card = 2 ∨ X.card = 3 ∨ X.card = 4 by omega) with h2 | h3 | h4
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h2
    refine ⟨i, by simp, j, by simp, hij, ?_⟩
    rw [Finset.prod_pair hij]
    exact le_mul_of_one_le_left (mul_nonneg (hx i) (hx j)) hM
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, ← mul_assoc]
    by_cases hc : x c ≤ M
    · exact ⟨a, by simp, b, by simp, hab, (mul_le_mul_of_nonneg_left hc
        (mul_nonneg (hx a) (hx b))).trans_eq (mul_comm _ _)⟩
    by_cases hb : x b ≤ M
    · refine ⟨a, by simp, c, by simp, hac, ?_⟩
      calc x a * x b * x c = x a * x c * x b := by ring
        _ ≤ M * (x a * x c) :=
          (mul_le_mul_of_nonneg_left hb (mul_nonneg (hx a) (hx c))).trans_eq (mul_comm _ _)
    by_cases ha : x a ≤ M
    · refine ⟨b, by simp, c, by simp, hbc, ?_⟩
      calc x a * x b * x c = x b * x c * x a := by ring
        _ ≤ M * (x b * x c) :=
          (mul_le_mul_of_nonneg_left ha (mul_nonneg (hx b) (hx c))).trans_eq (mul_comm _ _)
    exfalso
    have h1 := hpair a b hab
    have hb1 : 1 ≤ x b := by linarith [not_le.1 hb]
    have h2 := mul_le_mul_of_nonneg_left hb1 (hx a)
    linarith [not_le.1 ha]
  · have hX4 : X = Finset.univ := Finset.eq_univ_of_card X (by simpa using h4)
    subst hX4
    refine ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide, ?_⟩
    rw [Fin.prod_univ_four]
    calc x 0 * x 1 * x 2 * x 3 = (x 0 * x 1) * (x 2 * x 3) := by ring
      _ ≤ (x 0 * x 1) * M := mul_le_mul_of_nonneg_left (hpair 2 3 (by decide))
          (mul_nonneg (hx 0) (hx 1))
      _ = M * (x 0 * x 1) := mul_comm _ _

/-- The product over a set of at least two of four nonnegative reals is at most `M` times the sum
of the ordered pair products over the set. -/
private theorem prod_le_sum_pairs {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) {M : ℝ} (hM : 1 ≤ M)
    (hpair : ∀ i j, i ≠ j → x i * x j ≤ M) {X : Finset (Fin 4)} (hX : 2 ≤ X.card) :
    ∏ k ∈ X, x k ≤ M * ∑ i ∈ X, ∑ j ∈ X.erase i, x i * x j := by
  obtain ⟨i, hi, j, hj, hij, hle⟩ := exists_pair_prod_le hx hM hpair hX
  have h1 : x i * x j ≤ ∑ l ∈ X.erase i, x i * x l :=
    Finset.single_le_sum (f := fun l => x i * x l) (fun l _ => mul_nonneg (hx i) (hx l))
      (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
  have h2 : ∑ l ∈ X.erase i, x i * x l ≤ ∑ k ∈ X, ∑ l ∈ X.erase k, x k * x l :=
    Finset.single_le_sum (f := fun k => ∑ l ∈ X.erase k, x k * x l)
      (fun k _ => Finset.sum_nonneg fun l _ => mul_nonneg (hx k) (hx l)) hi
  exact hle.trans (mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith))

/-- The moment `M_X` of a set of at least two terminals is at most `M * (16 * M)`, when every
pair moment is at most `M ≥ 1`. -/
private theorem slopeMoment_le_of_pairs {H : Type*} [Fintype H] (a : H → Fin 4 → ℝ)
    (ha : ∀ h i, 0 ≤ a h i) {M : ℝ} (hM : 1 ≤ M)
    (hpair : ∀ i j, i ≠ j → slopeMoment a {i, j} ≤ M) {X : Finset (Fin 4)} (hX : 2 ≤ X.card) :
    slopeMoment a X ≤ M * (16 * M) := by
  have hpair' : ∀ h i j, i ≠ j → a h i * a h j ≤ M := by
    intro h i j hij
    refine le_trans ?_ (hpair i j hij)
    simp only [slopeMoment, Finset.prod_pair hij]
    exact Finset.single_le_sum (f := fun h' => a h' i * a h' j)
      (fun h' _ => mul_nonneg (ha _ _) (ha _ _)) (Finset.mem_univ h)
  have hstar : ∀ h, ∏ k ∈ X, a h k ≤ M * ∑ i ∈ X, ∑ j ∈ X.erase i, a h i * a h j :=
    fun h => prod_le_sum_pairs (fun k => ha h k) hM (fun i j hij => hpair' h i j hij) hX
  have hsm : ∀ i ∈ X, ∀ j ∈ X.erase i, slopeMoment a {i, j} = ∑ h, a h i * a h j := by
    intro i _ j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [slopeMoment, Finset.prod_pair hij]
  have hexch : ∑ h, M * ∑ i ∈ X, ∑ j ∈ X.erase i, a h i * a h j =
      M * ∑ i ∈ X, ∑ j ∈ X.erase i, slopeMoment a {i, j} := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j hj => (hsm i hi j hj).symm
  have hin : ∀ i, ∑ j ∈ X.erase i, slopeMoment a {i, j} ≤ 4 * M := by
    intro i
    calc ∑ j ∈ X.erase i, slopeMoment a {i, j}
        ≤ ∑ j ∈ X.erase i, M :=
          Finset.sum_le_sum fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm
      _ ≤ ∑ _j : Fin 4, M := Finset.sum_le_univ_sum_of_nonneg fun _ => by linarith
      _ = 4 * M := by simp
  have hS : ∑ i ∈ X, ∑ j ∈ X.erase i, slopeMoment a {i, j} ≤ 16 * M := by
    have hc : (X.card : ℝ) ≤ 4 := by exact_mod_cast (show X.card ≤ 4 by simpa using card_le_univ X)
    calc ∑ i ∈ X, ∑ j ∈ X.erase i, slopeMoment a {i, j}
        ≤ ∑ _i ∈ X, 4 * M := Finset.sum_le_sum fun i _ => hin i
      _ = (X.card : ℝ) * (4 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (4 * M) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ = 16 * M := by ring
  calc slopeMoment a X = ∑ h, ∏ k ∈ X, a h k := rfl
    _ ≤ ∑ h, M * ∑ i ∈ X, ∑ j ∈ X.erase i, a h i * a h j :=
      Finset.sum_le_sum fun h _ => hstar h
    _ = M * ∑ i ∈ X, ∑ j ∈ X.erase i, slopeMoment a {i, j} := hexch
    _ ≤ M * (16 * M) := mul_le_mul_of_nonneg_left hS (by linarith)

/-- **Moments through the pair moments** (source §1): if every pair moment is at most `K`, then at
every star the product over a set of at least two terminals is at most `max 1 K` times the sum of
its pair products, so every moment and the weight of the tail are bounded. -/
theorem slopeGamma_le {H : Type*} [Fintype H] (a : H → Fin 4 → ℝ) (ha : ∀ h i, 0 ≤ a h i) {K : ℝ}
    (hK : ∀ i j, i ≠ j → slopeMoment a {i, j} ≤ K) : slopeGamma a ≤ 4096 * max 1 K ^ 2 := by
  have hM : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have hpair : ∀ i j, i ≠ j → slopeMoment a {i, j} ≤ max 1 K :=
    fun i j hij => (hK i j hij).trans (le_max_right _ _)
  have hGamma : slopeGamma a = ∑ X ∈ univ.filter (fun X : Finset (Fin 4) => 2 ≤ X.card),
      2 ^ X.card * slopeMoment a X := by
    unfold slopeGamma
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [slopeMoment, Finset.mul_sum]
  have hterm : ∀ X ∈ univ.filter (fun X : Finset (Fin 4) => 2 ≤ X.card),
      2 ^ X.card * slopeMoment a X ≤ 256 * max 1 K ^ 2 := by
    intro X hX
    have hX2 : 2 ≤ X.card := (Finset.mem_filter.1 hX).2
    have h2 : (2 : ℝ) ^ X.card ≤ 16 := by
      calc (2 : ℝ) ^ X.card ≤ 2 ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ X)
        _ = 16 := by norm_num
    have hm := slopeMoment_le_of_pairs a ha hM hpair hX2
    have hm0 : 0 ≤ slopeMoment a X := sum_nonneg fun h _ => prod_nonneg fun i _ => ha h i
    calc 2 ^ X.card * slopeMoment a X ≤ 16 * (max 1 K * (16 * max 1 K)) :=
          mul_le_mul h2 hm hm0 (by norm_num)
      _ = 256 * max 1 K ^ 2 := by ring
  have hF : ((univ.filter (fun X : Finset (Fin 4) => 2 ≤ X.card)).card : ℝ) ≤ 16 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  rw [hGamma]
  calc _ ≤ (univ.filter (fun X : Finset (Fin 4) => 2 ≤ X.card)).card • (256 * max 1 K ^ 2) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = ((univ.filter (fun X : Finset (Fin 4) => 2 ≤ X.card)).card : ℝ) * (256 * max 1 K ^ 2) :=
        nsmul_eq_mul _ _
    _ ≤ 16 * (256 * max 1 K ^ 2) := mul_le_mul_of_nonneg_right hF (by positivity)
    _ = 4096 * max 1 K ^ 2 := by ring

end Percolation
