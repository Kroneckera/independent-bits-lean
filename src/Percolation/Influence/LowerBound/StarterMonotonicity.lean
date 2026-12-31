/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.StarterLaw
public import Percolation.Influence.LowerBound.FixedBox

/-!
# Monotonicity of the complete-graph starter law

We prove continuity and strict monotonicity in the spoke parameter.

See `GUIDE.md` §6.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Influence.LowerBound

private theorem completeConn_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    0 ≤ completeConn q n := by
  rcases n with _ | m
  · norm_num [completeConn]
  · have h := bernProb_completeGraph_conn_eq_top (V := Fin (m + 1)) q
    rw [Fintype.card_fin] at h
    rw [← h]
    exact bernProb_nonneg (fun _ => ⟨by linarith, by linarith⟩) _

private theorem completeConn_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    0 < completeConn q (m + 1) := by
  have h := bernProb_completeGraph_conn_eq_top (V := Fin (m + 1)) q
  rw [Fintype.card_fin] at h
  rw [← h]
  refine bernProb_pos_of_mem (fun _ => ⟨by linarith, by linarith⟩) (x := fun _ => true) ?_ ?_
  · change (completeGraphNetwork (Fin (m + 1))).conn (fun _ => true) = ⊤
    refine Setoid.eq_top_iff.2 fun u v => ?_
    exact Network.conn_of_mem_members (G := completeGraphNetwork (Fin (m + 1))) (e := s(u, v))
      rfl (Network.mem_ofBonds.2 (Sym2.mem_mk_left u v))
      (Network.mem_ofBonds.2 (Sym2.mem_mk_right u v))
  · simp only [bernWeight, ↓reduceIte]
    exact Finset.prod_pos fun _ _ => by linarith

private theorem continuous_completeConn (n : ℕ) : Continuous fun q : ℝ => completeConn q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · have h0 : (fun q : ℝ => completeConn q 0) = fun _ => 1 := funext fun q => by
        norm_num [completeConn]
      rw [h0]
      exact continuous_const
    · have hfun : (fun q : ℝ => completeConn q (m + 1)) = fun q => 1 - ∑ i : Fin m,
          (m.choose i : ℝ) * completeConn q (i + 1) * q ^ ((i + 1) * (m - i)) :=
        funext fun q => completeConn.eq_2 q m
      rw [hfun]
      refine continuous_const.sub (continuous_finsetSum (f := fun (i : Fin m) (q : ℝ) =>
    (m.choose i : ℝ) * completeConn q (i + 1) * q ^ ((i + 1) * (m - i))) Finset.univ
    fun i _ => ?_)
      exact (continuous_const.mul (ih (i + 1) (by have := i.isLt; omega))).mul
        (continuous_id.pow _)

private theorem completeSep_nonneg {J : Type*} [Fintype J] [DecidableEq J] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) (n : ℕ) :
    0 ≤ completeSep q t n := by
  have h := bernProb_completeGood q t (univ : Finset (Fin n))
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  refine bernProb_nonneg ?_ _
  rintro (e | ⟨v, j⟩)
  · exact ⟨by simp only [completeBias, Sum.elim_inl]; linarith,
      by simp only [completeBias, Sum.elim_inl]; linarith⟩
  · exact ⟨by simp only [completeBias, Sum.elim_inr]; linarith [(ht j).2],
      by simp only [completeBias, Sum.elim_inr]; linarith [(ht j).1]⟩

/-- The complete-graph separation probability is continuous in the biases. -/
theorem continuous_completeSep {J : Type*} [Fintype J] [DecidableEq J]
    (T : ℝ × ℝ → J → ℝ) (hT : ∀ k : ℕ, Continuous fun pq => blockFactor (T pq) k) (n : ℕ) :
    Continuous fun pq : ℝ × ℝ => completeSep (1 - pq.1) (T pq) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp only [completeSep_zero]
      exact continuous_const
    · refine Continuous.congr (continuous_finsetSum (Icc 1 (m + 1)) fun k hk => ?_)
        fun pq => (completeSep_eq (1 - pq.1) (T pq) (by omega : 1 ≤ m + 1)).symm
      have hk' := Finset.mem_Icc.1 hk
      have hG := ih (m + 1 - k) (by omega)
      have hC : Continuous fun pq : ℝ × ℝ => completeConn (1 - pq.1) k :=
        (continuous_completeConn k).comp (continuous_const.sub continuous_fst)
      have hP : Continuous fun pq : ℝ × ℝ => (1 - pq.1) ^ (k * (m + 1 - k)) :=
        (continuous_const.sub continuous_fst).pow _
      exact (((continuous_const.mul hC).mul hP).mul (hT k)).mul hG

private theorem completeSep_term_le {A bfx bfy Gx Gy : ℝ} (hA : 0 ≤ A) (hb : bfx ≤ bfy)
    (hG : Gx ≤ Gy) (hG0 : 0 ≤ Gx) (hbfy : 0 ≤ bfy) : A * bfx * Gx ≤ A * bfy * Gy :=
  mul_le_mul (mul_le_mul_of_nonneg_left hb hA) hG hG0 (mul_nonneg hA hbfy)

/-- The monotone recursion: when every block factor is monotone and nonnegative in the block
parameter, so is `completeSep`. -/
theorem completeSep_monotoneOn {J : Type*} [Fintype J] [DecidableEq J] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : ℝ → J → ℝ)
    (hT : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ j, 0 ≤ T x j ∧ T x j ≤ 1)
    (hbf : ∀ k, MonotoneOn (fun x => blockFactor (T x) k) (Set.Icc (0 : ℝ) 1))
    (hbf0 : ∀ k, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ blockFactor (T x) k) (n : ℕ) :
    MonotoneOn (fun x => completeSep q (T x) n) (Set.Icc (0 : ℝ) 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx y hy hxy
    rcases n with _ | m
    · simp only [completeSep_zero, le_refl]
    · change completeSep q (T x) (m + 1) ≤ completeSep q (T y) (m + 1)
      rw [completeSep_eq q (T x) (by omega : 1 ≤ m + 1),
        completeSep_eq q (T y) (by omega : 1 ≤ m + 1)]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.1 hk
      have hA : 0 ≤ ((m + 1 - 1).choose (k - 1) : ℝ) * completeConn q k *
          q ^ (k * (m + 1 - k)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (completeConn_nonneg hq0 hq1 k))
          (pow_nonneg hq0 _)
      have hG := ih (m + 1 - k) (by omega) hx hy hxy
      have hG0 : 0 ≤ completeSep q (T x) (m + 1 - k) :=
        completeSep_nonneg hq0 hq1 (fun j => hT x hx j) _
      exact completeSep_term_le hA (hbf k hx hy hxy) hG hG0 (hbf0 k y hy)

/-- The block factor of three equal blocks. -/
theorem blockFactor_const3 (x : ℝ) (k : ℕ) :
    blockFactor (fun _ : Fin 3 => x) k = 3 * (x ^ k) ^ 2 - 2 * (x ^ k) ^ 3 := by
  have hp : ∀ j : Fin 3, ∏ i ∈ (univ : Finset (Fin 3)).erase j, x = x ^ 2 := fun j => by
    rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  unfold blockFactor
  simp only [hp, Finset.prod_const, card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  norm_num
  ring

/-- The block factor of the two blocks `x` and `x ^ 2`. -/
theorem blockFactor_pair (x : ℝ) (k : ℕ) :
    blockFactor (![x, x ^ 2] : Fin 2 → ℝ) k = (x ^ k) + (x ^ k) ^ 2 - (x ^ k) ^ 3 := by
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  unfold blockFactor
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, e0, e1, Finset.prod_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  norm_num
  ring

/-- `u ↦ 3 u² - 2 u³` is strictly increasing on `[0, 1]`. -/
private theorem poly3_strictMonoOn :
    StrictMonoOn (fun u : ℝ => 3 * u ^ 2 - 2 * u ^ 3) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  simp only [Set.mem_Icc] at hu hv
  have hs : 0 < 3 * (v + u) - 2 * (v ^ 2 + v * u + u ^ 2) := by
    nlinarith [mul_nonneg hv.1 (sub_nonneg.2 hv.2), mul_nonneg hu.1 (sub_nonneg.2 hv.2),
      mul_nonneg hu.1 (sub_nonneg.2 hu.2)]
  nlinarith [mul_pos (sub_pos.2 huv) hs]

/-- `u ↦ u + u² - u³` is nondecreasing on `[0, 1]`. -/
private theorem poly3'_monoOn :
    MonotoneOn (fun u : ℝ => u + u ^ 2 - u ^ 3) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  simp only [Set.mem_Icc] at hu hv
  have hs : 0 ≤ 1 + (v + u) - (v ^ 2 + v * u + u ^ 2) := by
    nlinarith [mul_nonneg hv.1 (sub_nonneg.2 hv.2), mul_nonneg hu.1 (sub_nonneg.2 hv.2),
      mul_nonneg hu.1 (sub_nonneg.2 hu.2)]
  nlinarith [mul_nonneg (sub_nonneg.2 huv) hs]

/-- The block factor of three equal blocks is monotone in the block parameter. -/
private theorem blockFactor_const3_monoOn (k : ℕ) :
    MonotoneOn (fun x : ℝ => blockFactor (fun _ : Fin 3 => x) k) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : x ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 k, pow_le_one₀ hx.1 hx.2⟩
  have hy' : y ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hy.1 k, pow_le_one₀ hy.1 hy.2⟩
  simp only [blockFactor_const3]
  exact (poly3_strictMonoOn.monotoneOn) hx' hy' (pow_le_pow_left₀ hx.1 hxy k)

/-- The block factor of three equal blocks is nonnegative. -/
private theorem blockFactor_const3_nonneg (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ blockFactor (fun _ : Fin 3 => x) k := by
  have h1 : 0 ≤ x ^ k := pow_nonneg hx.1 k
  have h2 : x ^ k ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [blockFactor_const3]
  nlinarith [mul_nonneg (mul_nonneg h1 h1) (sub_nonneg.2 h2)]

/-- The block factor of the pair `![x, x ^ 2]` is monotone in `x`. -/
theorem blockFactor_pair_monoOn (k : ℕ) :
    MonotoneOn (fun x : ℝ => blockFactor (![x, x ^ 2] : Fin 2 → ℝ) k) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx' : x ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hx.1 k, pow_le_one₀ hx.1 hx.2⟩
  have hy' : y ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hy.1 k, pow_le_one₀ hy.1 hy.2⟩
  simp only [blockFactor_pair]
  exact poly3'_monoOn hx' hy' (pow_le_pow_left₀ hx.1 hxy k)

/-- The block factor of the pair `![x, x ^ 2]` is nonnegative. -/
theorem blockFactor_pair_nonneg (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ blockFactor (![x, x ^ 2] : Fin 2 → ℝ) k := by
  have h1 : 0 ≤ x ^ k := pow_nonneg hx.1 k
  have h2 : x ^ k ≤ 1 := pow_le_one₀ hx.1 hx.2
  rw [blockFactor_pair]
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg h1 h1) (sub_nonneg.2 h2)]

/-- The recursion for three equal blocks is strictly increasing when the connectivity is
positive. -/
theorem completeSep_strictMonoOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    StrictMonoOn (fun x : ℝ => completeSep q (fun _ : Fin 3 => x) (m + 1)) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hmono : ∀ n, MonotoneOn (fun x : ℝ => completeSep q (fun _ : Fin 3 => x) n)
      (Set.Icc (0 : ℝ) 1) :=
    fun n => completeSep_monotoneOn hq0 hq1.le (fun x _ => x) (fun x hx j => ⟨hx.1, hx.2⟩)
      (fun k => blockFactor_const3_monoOn k) (fun k x hx => blockFactor_const3_nonneg k x hx) n
  change completeSep q (fun _ : Fin 3 => x) (m + 1) < completeSep q (fun _ : Fin 3 => y) (m + 1)
  rw [completeSep_eq q (fun _ : Fin 3 => x) (by omega : 1 ≤ m + 1),
    completeSep_eq q (fun _ : Fin 3 => y) (by omega : 1 ≤ m + 1)]
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨m + 1, by simp, ?_⟩
  · have hA : 0 ≤ ((m + 1 - 1).choose (k - 1) : ℝ) * completeConn q k *
        q ^ (k * (m + 1 - k)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (completeConn_nonneg hq0 hq1.le k))
        (pow_nonneg hq0 _)
    exact completeSep_term_le hA (blockFactor_const3_monoOn k hx hy hxy.le) (hmono _ hx hy hxy.le)
      (completeSep_nonneg hq0 hq1.le (fun j => ⟨hx.1, hx.2⟩) _)
      (blockFactor_const3_nonneg k y hy)
  · have hbfS : blockFactor (fun _ : Fin 3 => x) (m + 1) <
        blockFactor (fun _ : Fin 3 => y) (m + 1) := by
      simp only [blockFactor_const3]
      exact poly3_strictMonoOn ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩
        ⟨pow_nonneg hy.1 _, pow_le_one₀ hy.1 hy.2⟩
        (pow_lt_pow_left₀ hxy hx.1 (Nat.succ_ne_zero m))
    have hc : 0 < completeConn q (m + 1) := completeConn_pos hq0 hq1 m
    simp only [Nat.sub_self, completeSep_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_zero,
      pow_zero, mul_one, Nat.add_sub_cancel]
    exact mul_lt_mul_of_pos_left hbfS hc

end Percolation.Influence.LowerBound
