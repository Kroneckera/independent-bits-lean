/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.Fold
public import PosetLaws.Tools.Analysis.BoxPigeonhole

/-!
# A pair of bits of small folding cost

Outline: GUIDE.md §7.

Statement in words: let `f : Cube n → P`, `m = |P|`, `aᵢ = linCoeff f i` and
`b_ij = pairCoeff f i j`, with `‖x‖² = ∑ᵥ x(v)²`. The Fourier energy of `f` is at most one,
`∑ᵢ ‖aᵢ‖² + ∑_{i<j} ‖b_ij‖² ≤ 1` (`sum_linCoeff_sq_add_sum_pairCoeff_sq_le_one`: Bessel's
inequality for the Walsh characters of order one and two, applied to the indicator of each fiber
of `f`), and every `aᵢ` has coordinate sum zero (`sum_linCoeff_eq_zero`). If `n ≥ 2^(m+1)`, some
pair `i ≠ j` has folding cost `foldCost f i j ≤ 16 m n^(-1-2/(m+1))` (`exists_foldCost_le`): at
least `n/2` of the `aᵢ` have `‖aᵢ‖² ≤ 2/n`; the box pigeonhole in the `(m-1)`-dimensional space
of coordinate sum zero, with `k = ⌊n^(1/(m+1))⌋` cells per axis, gives at least
`n²/(8 k^(m-1))` ordered pairs with `‖aᵢ - aⱼ‖² ≤ 32(m-1) n^(-1-2/(m+1))`; averaging the
second-order energy over them gives one with `‖b_ij‖² ≤ 16 n^(-1-2/(m+1))`.
-/

@[expose] public section

open Finset BernoulliCube PosetLaws.Tools

namespace PosetLaws.Undecidability

variable {P : Type*} [DecidableEq P] {n : ℕ}

/-! ### Fourier energy -/

/-- `aᵢ(v)` is the Walsh coefficient of order `{i}` of the indicator of the fiber of `v`. -/
theorem linCoeff_eq_walsh (f : Cube n → P) (i : Fin n) (v : P) :
    linCoeff f i v = (∑ ω, (if f ω = v then 1 else 0) * walsh {i} ω) / 2 ^ n := by
  simp only [linCoeff, sum_filter, boole_mul]

/-- `b_ij(v)` is the Walsh coefficient of order `{i, j}` of the indicator of the fiber of `v`. -/
theorem pairCoeff_eq_walsh (f : Cube n → P) {i j : Fin n} (h : i ≠ j) (v : P) :
    pairCoeff f i j v = (∑ ω, (if f ω = v then 1 else 0) * walsh {i, j} ω) / 2 ^ n := by
  simp only [pairCoeff, sum_filter, boole_mul, walsh_pair h]

/-- `b_ij = b_ji`. -/
theorem pairCoeff_comm (f : Cube n → P) (i j : Fin n) : pairCoeff f i j = pairCoeff f j i := by
  funext v
  unfold pairCoeff
  congr 1
  exact sum_congr rfl fun ω _ => mul_comm _ _

/-- The first-order coefficients have coordinate sum zero: `∑ᵥ aᵢ(v) = E ξᵢ = 0`. -/
theorem sum_linCoeff_eq_zero [Fintype P] (f : Cube n → P) (i : Fin n) :
    ∑ v, linCoeff f i v = 0 := by
  simp only [linCoeff]
  rw [← sum_div, sum_fiberwise univ f (walsh {i}), sum_walsh,
    ite_eq_right (singleton_nonempty i).ne_empty, zero_div]

/-- The Walsh sets `{i}` and `{i, j}` (`i < j`) are distinct. -/
theorem injOn_walshIndex :
    Set.InjOn
      (Sum.elim (fun i : Fin n => ({i} : Finset (Fin n))) fun p : Fin n × Fin n => {p.1, p.2})
      (((univ : Finset (Fin n)).disjSum ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)) :
        Finset (Fin n ⊕ Fin n × Fin n)) : Set (Fin n ⊕ Fin n × Fin n)) := by
  have card_ne : ∀ (i : Fin n) (p : Fin n × Fin n), p.1 < p.2 →
      ({i} : Finset (Fin n)) ≠ {p.1, p.2} := fun i p hp h => by
    simpa [card_pair hp.ne] using congrArg card h
  have lt_of_mem : ∀ {p : Fin n × Fin n}, Sum.inr p ∈ ((univ : Finset (Fin n)).disjSum
      ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)) : Set (Fin n ⊕ Fin n × Fin n)) →
      p.1 < p.2 := fun hp => (mem_filter.1 (inr_mem_disjSum.1 (mem_coe.1 hp))).2
  rintro (i | p) hx (j | q) hy h
  · exact congrArg Sum.inl (singleton_inj.1 h)
  · exact (card_ne i q (lt_of_mem hy) h).elim
  · exact (card_ne j p (lt_of_mem hx) h.symm).elim
  · have h' := congrArg (fun s : Finset (Fin n) => (s : Set (Fin n))) h
    simp only [Sum.elim_inr, coe_pair, Set.pair_eq_pair_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact congrArg Sum.inr (Prod.ext h1 h2)
    · have hp := lt_of_mem hx
      rw [h1, h2] at hp
      exact ((lt_of_mem hy).not_gt hp).elim

/-- A sum over the pairs `i < j` as an iterated sum. -/
theorem sum_filter_lt_eq_sum_Ioi (F : Fin n → Fin n → ℝ) :
    ∑ p ∈ ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)), F p.1 p.2 =
      ∑ i, ∑ j ∈ Ioi i, F i j := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_lt_eq_Ioi, sum_filter]

/-- The fiber indicators of `f` have total mean square one. -/
theorem sum_sum_ite_sq_div [Fintype P] (f : Cube n → P) :
    ∑ v, (∑ ω, (if f ω = v then (1 : ℝ) else 0) ^ 2) / 2 ^ n = 1 := by
  rw [← sum_div, sum_comm]
  simp only [ite_pow, one_pow, zero_pow two_ne_zero]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  exact div_self (pow_ne_zero _ (two_ne_zero' ℝ))

/-- **Fourier energy** (3): `∑ᵢ ‖aᵢ‖² + ∑_{i<j} ‖b_ij‖² ≤ 1`. -/
theorem sum_linCoeff_sq_add_sum_pairCoeff_sq_le_one [Fintype P] (f : Cube n → P) :
    ∑ i, ∑ v, linCoeff f i v ^ 2 + ∑ i, ∑ j ∈ Ioi i, ∑ v, pairCoeff f i j v ^ 2 ≤ 1 := by
  set s := (univ : Finset (Fin n)).disjSum
    ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n))
  set φ := Sum.elim (fun i : Fin n => ({i} : Finset (Fin n))) fun p : Fin n × Fin n => {p.1, p.2}
  set g : P → Cube n → ℝ := fun v ω => if f ω = v then 1 else 0
  have hL : ∀ v, ∑ a ∈ s, ((∑ ω, g v ω * walsh (φ a) ω) / 2 ^ n) ^ 2 =
      ∑ i, linCoeff f i v ^ 2 + ∑ i, ∑ j ∈ Ioi i, pairCoeff f i j v ^ 2 := by
    intro v
    rw [sum_disjSum, ← sum_filter_lt_eq_sum_Ioi]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [linCoeff_eq_walsh]
      rfl
    · refine sum_congr rfl fun p hp => ?_
      rw [pairCoeff_eq_walsh f (mem_filter.1 hp).2.ne]
      rfl
  have e2 : ∑ i, ∑ j ∈ Ioi i, ∑ v, pairCoeff f i j v ^ 2 =
      ∑ v, ∑ i, ∑ j ∈ Ioi i, pairCoeff f i j v ^ 2 :=
    (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  calc ∑ i, ∑ v, linCoeff f i v ^ 2 + ∑ i, ∑ j ∈ Ioi i, ∑ v, pairCoeff f i j v ^ 2
      = ∑ v, (∑ i, linCoeff f i v ^ 2 + ∑ i, ∑ j ∈ Ioi i, pairCoeff f i j v ^ 2) := by
        rw [e2, sum_comm, ← sum_add_distrib]
    _ = ∑ v, ∑ a ∈ s, ((∑ ω, g v ω * walsh (φ a) ω) / 2 ^ n) ^ 2 :=
        sum_congr rfl fun v _ => (hL v).symm
    _ ≤ ∑ v, (∑ ω, g v ω ^ 2) / 2 ^ n :=
        sum_le_sum fun v _ => sum_sq_walshCoeff_le s φ injOn_walshIndex (g v)
    _ = 1 := sum_sum_ite_sq_div f

/-- The second-order energy over ordered pairs of distinct indices is at most `2`. -/
theorem sum_offDiag_pairCoeff_sq_le_two [Fintype P] (f : Cube n → P) :
    ∑ p ∈ (univ : Finset (Fin n)).offDiag, ∑ v, pairCoeff f p.1 p.2 v ^ 2 ≤ 2 := by
  have hlt : ∑ p ∈ ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)),
      ∑ v, pairCoeff f p.1 p.2 v ^ 2 ≤ 1 := by
    rw [sum_filter_lt_eq_sum_Ioi fun i j => ∑ v, pairCoeff f i j v ^ 2]
    have h := sum_linCoeff_sq_add_sum_pairCoeff_sq_le_one f
    have h0 : 0 ≤ ∑ i, ∑ v, linCoeff f i v ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have h1 : ({p ∈ (univ : Finset (Fin n)).offDiag | p.1 < p.2} : Finset (Fin n × Fin n)) =
      ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)) := by
    ext p
    simp only [mem_filter, mem_offDiag, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  have h2 : ∑ p ∈ (univ : Finset (Fin n)).offDiag with ¬p.1 < p.2,
      ∑ v, pairCoeff f p.1 p.2 v ^ 2 =
      ∑ p ∈ ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)),
        ∑ v, pairCoeff f p.1 p.2 v ^ 2 := by
    refine sum_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_)
      (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p) (fun p _ => ?_)
    · simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp ⊢
      exact lt_of_le_of_ne (not_lt.1 hp.2) (Ne.symm hp.1)
    · simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp ⊢
      exact ⟨hp.ne', not_lt.2 hp.le⟩
    · rw [Prod.fst_swap, Prod.snd_swap, pairCoeff_comm f p.1 p.2]
  rw [← sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 < p.2), h1, h2]
  linarith

/-- At least `n/2` of the first-order coefficients have `‖aᵢ‖² ≤ 2/n`. -/
theorem card_le_two_mul_card_filter_linCoeff [Fintype P] (f : Cube n → P) :
    (n : ℝ) ≤ 2 * #{i | ∑ v, linCoeff f i v ^ 2 ≤ 2 / n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero]
    positivity
  set A : Fin n → ℝ := fun i => ∑ v, linCoeff f i v ^ 2
  have hA : ∑ i, A i ≤ 1 := by
    have h := sum_linCoeff_sq_add_sum_pairCoeff_sq_le_one f
    have h0 : 0 ≤ ∑ i, ∑ j ∈ Ioi i, ∑ v, pairCoeff f i j v ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hx : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcompl : (#{i | ¬A i ≤ 2 / n} : ℝ) * (2 / n) ≤ 1 := by
    calc (#{i | ¬A i ≤ 2 / n} : ℝ) * (2 / n) = ∑ _i ∈ {i | ¬A i ≤ 2 / n}, 2 / (n : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ {i | ¬A i ≤ 2 / n}, A i :=
          sum_le_sum fun i hi => (not_le.1 (mem_filter.1 hi).2).le
      _ ≤ ∑ i, A i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          sum_nonneg fun _ _ => sq_nonneg _
      _ ≤ 1 := hA
  rw [mul_div_assoc', div_le_one hx] at hcompl
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => A i ≤ 2 / n)
  rw [card_univ, Fintype.card_fin] at hcard
  have hcard' : (#{i | A i ≤ 2 / n} : ℝ) + #{i | ¬A i ≤ 2 / n} = n := by
    exact_mod_cast hcard
  linarith

/-! ### Arithmetic of the pair selection -/

private theorem two_le_rpow_one_div {m n : ℕ} (hn : 2 ^ (m + 1) ≤ n) :
    2 ≤ (n : ℝ) ^ (1 / ((m : ℝ) + 1)) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos zero_le_two (Nat.cast_nonneg _) (by positivity),
    ← Nat.cast_succ, Real.rpow_natCast]
  exact_mod_cast hn

/-- `r^(m+1) = n` for `r = n^(1/(m+1))`. -/
private theorem rpow_one_div_pow (m n : ℕ) : ((n : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m + 1) = n := by
  rw [one_div, ← Nat.cast_succ]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) m.succ_ne_zero

/-- `n^(-1-2/(m+1)) = 1 / (n r²)` for `r = n^(1/(m+1))`. -/
private theorem rpow_neg_one_sub_eq (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-1 - 2 / ((m : ℝ) + 1)) = 1 / (n * ((n : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have key : ((n : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ 2 = (n : ℝ) ^ (2 / ((m : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Nat.cast_ofNat, one_div_mul_eq_div]
  have hp : (0 : ℝ) < (n : ℝ) ^ (2 / ((m : ℝ) + 1)) := Real.rpow_pos_of_pos hn' _
  rw [Real.rpow_sub hn', Real.rpow_neg_one, key]
  field_simp

/-- The boxes times `r²` fit: `k^(m-1) r² ≤ r^(m+1)` for `0 ≤ k ≤ r`, `m ≥ 1`. -/
private theorem pow_mul_sq_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : (k : ℝ) ≤ r) :
    (k : ℝ) ^ (m - 1) * r ^ 2 ≤ r ^ (m + 1) := by
  rw [show m + 1 = m - 1 + 2 by omega, pow_add]
  gcongr

/-- The final arithmetic: with `x = r^(m+1)`, `r ≥ 2` and `k = ⌊r⌋`, the bound
`16 k^(m-1)/x² + ½ (m-1) (2√(2/x)/k)²` on the folding cost is at most `16 m/(x r²)`. -/
private theorem pair_cost_le {m k : ℕ} {r x : ℝ} (hm : 1 ≤ m) (hr : 2 ≤ r) (hrx : r ^ (m + 1) = x)
    (hk1 : (k : ℝ) ≤ r) (hk2 : r < k + 1) :
    16 * (k : ℝ) ^ (m - 1) / x ^ 2 + ((m - 1 : ℕ) : ℝ) * (2 * √(2 / x) / k) ^ 2 / 2 ≤
      16 * m / (x * r ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hx0 : 0 < x := hrx ▸ pow_pos hr0 _
  have T1 : 16 * (k : ℝ) ^ (m - 1) / x ^ 2 ≤ 16 / (x * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 16 * (k : ℝ) ^ (m - 1) * (x * r ^ 2) = 16 * x * ((k : ℝ) ^ (m - 1) * r ^ 2) := by ring
      _ ≤ 16 * x * x := by gcongr; exact hrx ▸ pow_mul_sq_le hm hk1
      _ = 16 * x ^ 2 := by ring
  have T2 : 4 / (x * k ^ 2) ≤ 16 / (x * r ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * (x * r ^ 2) ≤ 4 * (x * (2 * k) ^ 2) := by gcongr; linarith
      _ = 16 * (x * k ^ 2) := by ring
  have hsq : (2 * √(2 / x) / k) ^ 2 = 8 / (x * k ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  calc 16 * (k : ℝ) ^ (m - 1) / x ^ 2 + ((m - 1 : ℕ) : ℝ) * (2 * √(2 / x) / k) ^ 2 / 2
      = 16 * (k : ℝ) ^ (m - 1) / x ^ 2 + ((m - 1 : ℕ) : ℝ) * (4 / (x * k ^ 2)) := by
        rw [hsq]; ring
    _ ≤ 16 / (x * r ^ 2) + ((m - 1 : ℕ) : ℝ) * (16 / (x * r ^ 2)) := by gcongr
    _ = 16 * m / (x * r ^ 2) := by rw [Nat.cast_sub hm, Nat.cast_one]; ring

/-- The count of close pairs: `x²/(8K) ≤ l²/K - l` for `x ≤ 2l` and `4K ≤ x`. -/
private theorem sq_div_le_sq_div_sub {x l K : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hl : x ≤ 2 * l)
    (hKx : 4 * K ≤ x) : x ^ 2 / (8 * K) ≤ l ^ 2 / K - l := by
  have h : x ^ 2 + 8 * K * l ≤ 8 * l ^ 2 := by
    nlinarith [pow_le_pow_left₀ hx hl 2,
      mul_le_mul_of_nonneg_left (show 2 * K ≤ l by linarith) (show 0 ≤ 4 * l by linarith)]
  rw [le_sub_iff_add_le, div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) hK]
  nlinarith [mul_le_mul_of_nonneg_left h hK.le]

/-! ### The pair -/

/-- **A pair of small folding cost**: for `f : Cube n → P` with `n ≥ 2^(m+1)`, `m = |P|`, some
pair of distinct bits has `foldCost f i j ≤ 16 m n^(-1-2/(m+1))`. -/
theorem exists_foldCost_le {P : Type*} [Fintype P] [DecidableEq P] {n : ℕ} (f : Cube n → P)
    (hn : 2 ^ (Fintype.card P + 1) ≤ n) :
    ∃ i j : Fin n, i ≠ j ∧
      foldCost f i j ≤ 16 * Fintype.card P * (n : ℝ) ^ (-1 - 2 / ((Fintype.card P : ℝ) + 1)) := by
  set m := Fintype.card P
  have : Nonempty P := ⟨f fun _ => false⟩
  have hm : 1 ≤ m := Fintype.card_pos
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hx : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set r : ℝ := (n : ℝ) ^ (1 / ((m : ℝ) + 1))
  have hr2 : 2 ≤ r := two_le_rpow_one_div hn
  have hrx : r ^ (m + 1) = n := rpow_one_div_pow m n
  set k := ⌊r⌋₊
  have hk1 : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hk2 : r < k + 1 := Nat.lt_floor_add_one r
  have hk0 : 0 < k := Nat.floor_pos.2 (by linarith)
  set K : ℝ := (k : ℝ) ^ (m - 1)
  have hK0 : 0 < K := pow_pos (Nat.cast_pos.2 hk0) _
  have hK4 : 4 * K ≤ n := by
    calc 4 * K ≤ K * r ^ 2 := by rw [mul_comm]; gcongr; nlinarith
      _ ≤ n := hrx ▸ pow_mul_sq_le hm hk1
  set R : Finset (Fin n) := {i | ∑ v, linCoeff f i v ^ 2 ≤ 2 / n}
  have hR : (n : ℝ) ≤ 2 * #R := card_le_two_mul_card_filter_linCoeff f
  set ρ := √(2 / (n : ℝ))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hbox := sq_card_div_sub_card_le_card_close_pairs_of_sum_eq_zero R (linCoeff f)
    (fun i _ => sum_linCoeff_eq_zero f i) hρ
    (fun i hi => by rw [Real.sq_sqrt (by positivity)]; exact (mem_filter.1 hi).2) hk0
  set C : Finset (Fin n × Fin n) := {p ∈ R ×ˢ R | p.1 ≠ p.2 ∧
    ∑ v, (linCoeff f p.1 v - linCoeff f p.2 v) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) * (2 * ρ / k) ^ 2}
  have hC : (n : ℝ) ^ 2 / (8 * K) ≤ #C := (sq_div_le_sq_div_sub hK0 hx.le hR hK4).trans hbox
  have hCpos : (0 : ℝ) < #C := lt_of_lt_of_le (by positivity) hC
  have hCne : C.Nonempty := card_pos.1 (by exact_mod_cast hCpos)
  have hsumC : ∑ p ∈ C, ∑ v, pairCoeff f p.1 p.2 v ^ 2 ≤ ∑ _p ∈ C, 2 / (#C : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hCpos.ne']
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _) (sum_offDiag_pairCoeff_sq_le_two f)
    intro p hp
    exact mem_offDiag.2 ⟨mem_univ _, mem_univ _, (mem_filter.1 hp).2.1⟩
  obtain ⟨p, hpC, hp⟩ := exists_le_of_sum_le hCne hsumC
  have hpC' := mem_filter.1 hpC
  refine ⟨p.1, p.2, hpC'.2.1, ?_⟩
  have hb : ∑ v, pairCoeff f p.1 p.2 v ^ 2 ≤ 16 * K / n ^ 2 := by
    refine hp.trans ?_
    rw [div_le_div_iff₀ hCpos (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hC
    calc 2 * (n : ℝ) ^ 2 ≤ 2 * (#C * (8 * K)) := by gcongr
      _ = 16 * K * #C := by ring
  rw [rpow_neg_one_sub_eq m hn0]
  calc foldCost f p.1 p.2
      = ∑ v, pairCoeff f p.1 p.2 v ^ 2 + (∑ v, (linCoeff f p.1 v - linCoeff f p.2 v) ^ 2) / 2 :=
        rfl
    _ ≤ 16 * K / n ^ 2 + ((m - 1 : ℕ) : ℝ) * (2 * ρ / k) ^ 2 / 2 := by
        gcongr
        exact hpC'.2.2
    _ ≤ 16 * m / (n * r ^ 2) := pair_cost_le hm hr2 hrx hk1 hk2
    _ = 16 * m * (1 / (n * r ^ 2)) := by ring

end PosetLaws.Undecidability
