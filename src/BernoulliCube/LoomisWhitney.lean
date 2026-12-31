/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Reimer
public import BernoulliCube.Splitting
public import BernoulliCube.Tools.Analysis.FinnerInequality

/-!
# The Loomis–Whitney inequality for disjoint occurrence of increasing events

Outline: `GUIDE.md` §15.

Let `A j` be increasing events on the Boolean cube, with `j` in a set of `K` elements. For
nonnegative weights of the coordinates the generating functions `Z = openWeight l` satisfy

`Z(□ A) ^ (K - 1) ≤ ∏ j, Z(□_{i ≠ j} A i)`

(`openWeight_boxAll_pow_le_prod`). For `K = k + 1` copies of one event `A` other than the sure event
the right side may be multiplied by `k! / (k + 1) ^ k` (`pow_mul_openWeight_boxPow_succ_pow_le`); by
`BernoulliCube.exists_lt_openWeight_boxPow` this constant is best possible.

Under a Bernoulli product the inequalities hold with the probability `∏ i, (1 - p i)` that all
coordinates are closed as an extra factor on the left side (`prod_mul_bernProb_boxAll_pow_le_prod`,
`prod_mul_pow_mul_bernProb_boxPow_succ_pow_le`). If this probability is at least `2 / 9`, then
`P(A^{□(k+1)}) ^ k ≤ P(A^{□k}) ^ (k + 1)` for all `k`
(`bernProb_boxPow_succ_pow_le_of_two_ninths_le`); the case `k = 1` is the van den
Berg–Kesten–Reimer inequality.

## Proof

Let `n = K - 1`, and let `r_j(V)` be the number of splittings of `V` for the family without `A j`.
The functional Loomis–Whitney inequality is applied to the functions `splittingRoot` of these
families, which take the value `(l^V / r_j(V)) ^ (1 / n)` at every splitting of a set `V`, where
`l^V` is the weight of `V`. The sum of their `n`-th powers is `Z(□_{i ≠ j} A i)`. It remains to see
that for every set `U` with a splitting the sum over the splittings `t` of `U` of the products of
these functions is at least `c ^ (-1 / n) * l^U`. By Jensen's inequality
(`one_le_mul_sum_inv_rpow_pow`) this follows from an upper bound for the sum over `t` of
`∏ j, r_j(U \ t j)`, which is proved in `BernoulliCube.Splitting`, with `c = 1` in general and with
`c = K! / K ^ K` for equal events.
-/

@[expose] public section

open Finset
open scoped Nat

namespace BernoulliCube

/-! ### The inequality with a constant controlled by splittings -/

section Splittings

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {A : J → Set (ι → Bool)} {U : Finset ι} {t : J → Finset ι} {l : ι → ℝ} {n : ℕ}

/-- For a splitting `t` of a set `V`, the `n`-th root of the weight of `V` divided by the number of
splittings of `V`. -/
noncomputable def splittingRoot (n : ℕ) (l : ι → ℝ) (A : J → Set (ι → Bool)) (t : J → Finset ι) :
    ℝ :=
  if t ∈ splittings A (univ.biUnion t) then
    ((∏ i ∈ univ.biUnion t, l i) / #(splittings A (univ.biUnion t))) ^ (n⁻¹ : ℝ) else 0

/-- Unfolding of `splittingRoot` at a splitting. -/
theorem splittingRoot_of_mem (ht : t ∈ splittings A U) :
    splittingRoot n l A t = ((∏ i ∈ U, l i) / #(splittings A U)) ^ (n⁻¹ : ℝ) := by
  obtain rfl := (mem_splittings.1 ht).2.1
  exact ite_eq_left ht

/-- The function `splittingRoot n l A` is nonnegative for nonnegative weights. -/
theorem splittingRoot_nonneg (hl : ∀ i, 0 ≤ l i) (n : ℕ) (A : J → Set (ι → Bool))
    (t : J → Finset ι) : 0 ≤ splittingRoot n l A t := by
  rw [splittingRoot]
  split_ifs
  · exact Real.rpow_nonneg (div_nonneg (prod_nonneg fun i _ => hl i) (Nat.cast_nonneg _)) _
  · exact le_rfl

/-- The `n`-th powers of `splittingRoot n l A` add up to the generating function of the disjoint
occurrence. -/
theorem sum_splittingRoot_pow [Nonempty J] (hn : n ≠ 0) (hl : ∀ i, 0 ≤ l i)
    (hA : ∀ j, IsUpperSet (A j)) :
    ∑ t, splittingRoot n l A t ^ n = openWeight l (boxAll A) := by
  rw [openWeight_boxAll_eq_sum hA]
  refine sum_congr rfl fun t _ => ?_
  rw [splittingRoot]
  split_ifs
  · exact Real.rpow_inv_natCast_pow
      (div_nonneg (prod_nonneg fun i _ => hl i) (Nat.cast_nonneg _)) hn
  · exact zero_pow hn

/-- The product of `splittingRoot` over the families obtained from a splitting `t` of `U` by leaving
out one part is the weight of `U`, divided by the `n`-th root of the product over `j` of the numbers
of splittings of `U` with the `j`-th part `t j`. -/
theorem prod_splittingRoot_restrict (hn : n ≠ 0) (hJ : Fintype.card J = n + 1)
    (hl : ∀ i, 0 ≤ l i) (ht : t ∈ splittings A U) :
    ∏ j, splittingRoot n l (fun i : {i // i ≠ j} => A i) (fun i => t i.val) =
      (∏ i ∈ U, l i) * (∏ j, (#{s ∈ splittings A U | s j = t j} : ℝ))⁻¹ ^ (n⁻¹ : ℝ) := by
  have h0 : ∀ V : Finset ι, 0 ≤ ∏ i ∈ V, l i := fun V => prod_nonneg fun i _ => hl i
  have h : ∀ j, splittingRoot n l (fun i : {i // i ≠ j} => A i) (fun i => t i.val) =
      ((∏ i ∈ U \ t j, l i) / #{s ∈ splittings A U | s j = t j}) ^ (n⁻¹ : ℝ) := fun j => by
    rw [splittingRoot_of_mem (restrict_mem_splittings ht j), card_filter_splittings_eq ht]
  rw [prod_congr rfl fun j _ => h j,
    Real.finsetProd_rpow _ _ fun j _ => div_nonneg (h0 _) (Nat.cast_nonneg _), prod_div_distrib,
    prod_prod_sdiff_of_mem_splittings ht, hJ, Nat.add_sub_cancel, div_eq_mul_inv,
    Real.mul_rpow (pow_nonneg (h0 U) n) (inv_nonneg.2 (prod_nonneg fun j _ => Nat.cast_nonneg _)),
    Real.pow_rpow_inv_natCast (h0 U) hn]

/-- A lower bound for a sum over all families of sets in terms of the generating function of a
disjoint occurrence, when the splittings of every set `U` contribute at least `b` times the weight
of `U`. -/
theorem openWeight_boxAll_mul_le_sum [Nonempty J] (hA : ∀ j, IsUpperSet (A j))
    {F : (J → Finset ι) → ℝ} (hF : ∀ t, 0 ≤ F t) {b : ℝ}
    (h : ∀ U, (splittings A U).Nonempty → (∏ i ∈ U, l i) * b ≤ ∑ t ∈ splittings A U, F t) :
    openWeight l (boxAll A) * b ≤ ∑ t, F t := by
  classical
  rw [openWeight_eq_sum_finset, sum_mul,
    ← sum_fiberwise univ fun t : J → Finset ι => univ.biUnion t]
  calc ∑ U with onesPoint U ∈ boxAll A, (∏ i ∈ U, l i) * b
      ≤ ∑ U with onesPoint U ∈ boxAll A, ∑ t ∈ splittings A U, F t :=
        sum_le_sum fun U hU =>
          h U ((mem_boxAll_iff_splittings_nonempty hA).1 (mem_filter.1 hU).2)
    _ ≤ ∑ U, ∑ t ∈ splittings A U, F t :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => sum_nonneg fun t _ => hF t
    _ ≤ ∑ U, ∑ t with univ.biUnion t = U, F t :=
        sum_le_sum fun U _ => sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_filter.2 ⟨mem_univ t, (mem_splittings.1 ht).2.1⟩) fun t _ _ => hF t

/-- The Loomis–Whitney inequality for disjoint occurrence with a constant `c` that is controlled by
the splittings of single sets. -/
theorem openWeight_boxAll_pow_le_mul_prod (hn : n ≠ 0) (hJ : Fintype.card J = n + 1)
    (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j)) {c : ℝ} (hc : 0 < c)
    (h : ∀ U, ∑ t ∈ splittings A U, ∏ j, (#{s ∈ splittings A U | s j = t j} : ℝ) ≤
      c * #(splittings A U) ^ (n + 1)) :
    openWeight l (boxAll A) ^ n ≤
      c * ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 (by lia)
  -- the functional Loomis–Whitney inequality for the functions `splittingRoot`
  have hLW := sum_prod_pow_le_prod_sum_pow (X := fun _ : J => Finset ι)
    (f := fun j => splittingRoot n l fun i : {i // i ≠ j} => A i)
    fun j => splittingRoot_nonneg hl _ _
  have hsum : ∀ j, ∑ t, splittingRoot n l (fun i : {i // i ≠ j} => A i) t ^ n =
      openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) := fun j =>
    have : Nonempty {i // i ≠ j} := let ⟨i, hi⟩ := exists_ne j; ⟨⟨i, hi⟩⟩
    sum_splittingRoot_pow hn hl fun i => hA i
  rw [hJ, Nat.add_sub_cancel, prod_congr rfl fun j _ => hsum j] at hLW
  -- the splittings of every set `U` contribute at least `c ^ (-1 / n)` times its weight
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hle : openWeight l (boxAll A) * c⁻¹ ^ (n⁻¹ : ℝ) ≤ ∑ t : J → Finset ι,
      ∏ j, splittingRoot n l (fun i : {i // i ≠ j} => A i) fun i => t i.val := by
    refine openWeight_boxAll_mul_le_sum hA
      (fun t => prod_nonneg fun j _ => splittingRoot_nonneg hl _ _ _) fun U hU => ?_
    rw [sum_congr rfl fun t ht => prod_splittingRoot_restrict hn hJ hl ht, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hl i)
    have hM : ∀ t ∈ splittings A U, 0 < ∏ j, (#{s ∈ splittings A U | s j = t j} : ℝ) := fun t ht =>
      prod_pos fun j _ => Nat.cast_pos.2 (card_pos.2 ⟨t, by simp [ht]⟩)
    have h1 := one_le_mul_sum_inv_rpow_pow hU hM hn (h U)
    rw [← inv_le_iff_one_le_mul₀' hc, ← Real.rpow_inv_natCast_pow hc' hn] at h1
    exact le_of_pow_le_pow_left₀ hn (sum_nonneg fun t ht => Real.rpow_nonneg
      (inv_nonneg.2 (hM t ht).le) _) h1
  have hb : 0 ≤ openWeight l (boxAll A) * c⁻¹ ^ (n⁻¹ : ℝ) :=
    mul_nonneg (openWeight_nonneg hl _) (Real.rpow_nonneg hc' _)
  have := (pow_le_pow_left₀ hb hle n).trans hLW
  rwa [mul_pow, Real.rpow_inv_natCast_pow hc' hn, ← div_eq_mul_inv, div_le_iff₀' hc] at this

end Splittings

/-! ### Generating functions -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l : ι → ℝ} {p : ι → ℝ}

/-- **Loomis–Whitney inequality for disjoint occurrence**: for increasing events `A j`, with `j` in
a set of `K` elements, the generating functions at nonnegative weights satisfy
`Z(□ A) ^ (K - 1) ≤ ∏ j, Z(□_{i ≠ j} A i)`. -/
theorem openWeight_boxAll_pow_le_prod {J : Type*} [Fintype J] {A : J → Set (ι → Bool)}
    (hl : ∀ i, 0 ≤ l i) (hA : ∀ j, IsUpperSet (A j)) :
    openWeight l (boxAll A) ^ (Fintype.card J - 1) ≤
      ∏ j, openWeight l (boxAll fun i : {i // i ≠ j} => A i.val) := by
  classical
  obtain h1 | h1 := le_or_gt (Fintype.card J) 1
  · rw [Nat.sub_eq_zero_of_le h1, pow_zero]
    refine one_le_prod₀ fun j _ => ?_
    have : IsEmpty {i // i ≠ j} := ⟨fun i => i.property (Fintype.card_le_one_iff.1 h1 _ _)⟩
    rw [boxAll_of_isEmpty]
    exact one_le_openWeight_univ hl
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h1
    have h := openWeight_boxAll_pow_le_mul_prod (n := n + 1) n.succ_ne_zero (by lia) hl hA one_pos
      fun U => by
        rw [one_mul, show n + 1 + 1 = Fintype.card J by lia]
        exact_mod_cast sum_prod_card_filter_le (splittings A U)
    rwa [one_mul, ← show Fintype.card J - 1 = n + 1 by lia] at h

/-- **Sharp Loomis–Whitney inequality for equal events**: for an increasing event `A` other than the
sure event, `(k + 1) ^ k * Z(A^{□(k+1)}) ^ k ≤ k! * Z(A^{□k}) ^ (k + 1)`. -/
theorem pow_mul_openWeight_boxPow_succ_pow_le {A : Set (ι → Bool)} (hl : ∀ i, 0 ≤ l i)
    (hA : IsUpperSet A) (hAu : A ≠ Set.univ) (k : ℕ) :
    (k + 1 : ℝ) ^ k * openWeight l (boxPow A (k + 1)) ^ k ≤
      k ! * openWeight l (boxPow A k) ^ (k + 1) := by
  obtain rfl | hk := eq_or_ne k 0
  · simpa using one_le_openWeight_univ hl
  have hbot : (fun _ => false) ∉ A := fun h => hAu <| Set.eq_univ_of_forall fun x =>
    hA (fun i => Bool.false_le (x i)) h
  have hbox : ∀ j : Fin (k + 1), boxAll (fun _ : {i // i ≠ j} => A) = boxPow A k := fun j =>
    (boxAll_comp_equiv (finSuccAboveEquiv j) fun _ => A).symm
  have h := openWeight_boxAll_pow_le_mul_prod (A := fun _ : Fin (k + 1) => A) hk (by simp) hl
    (fun _ => hA) (c := (k + 1)! / (k + 1) ^ (k + 1)) (by positivity) fun U => by
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact_mod_cast pow_mul_sum_prod_card_filter_splittings_le hbot k U
  simp only [hbox, prod_const, card_univ, Fintype.card_fin] at h
  rw [Nat.factorial_succ, pow_succ' (k + 1 : ℝ), Nat.cast_mul, Nat.cast_succ,
    mul_div_mul_left _ _ (by positivity), div_mul_eq_mul_div, le_div_iff₀' (by positivity)] at h
  exact h

/-! ### Bernoulli products -/

/-- **Loomis–Whitney inequality for disjoint occurrence under a Bernoulli product**: for increasing
events `A j`, with `j` in a set of `K` elements, `P(□ A) ^ (K - 1)` times the probability that all
coordinates are closed is at most `∏ j, P(□_{i ≠ j} A i)`. -/
theorem prod_mul_bernProb_boxAll_pow_le_prod (hp : IsBias p) {J : Type*} [Fintype J]
    {A : J → Set (ι → Bool)} (hA : ∀ j, IsUpperSet (A j)) :
    (∏ i, (1 - p i)) * bernProb p (boxAll A) ^ (Fintype.card J - 1) ≤
      ∏ j, bernProb p (boxAll fun i : {i // i ≠ j} => A i.val) := by
  have hp0 : ∀ i, 0 ≤ 1 - p i := fun i => sub_nonneg.2 (hp i).2
  by_cases hp1 : ∀ i, p i ≠ 1
  · obtain hJ | hJ := isEmpty_or_nonempty J
    · simpa using prod_le_one₀ (fun i _ => hp0 i) fun i _ => sub_le_self 1 (hp i).1
    have h := openWeight_boxAll_pow_le_prod (fun i => div_nonneg (hp i).1 (hp0 i)) hA
    simp only [bernProb_eq_mul_openWeight hp1, prod_mul_distrib, prod_const, card_univ]
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg (prod_nonneg fun i _ => hp0 i) _)
  · push Not at hp1
    obtain ⟨i, hi⟩ := hp1
    rw [prod_eq_zero (mem_univ i) (sub_eq_zero.2 hi.symm), zero_mul]
    exact prod_nonneg fun j _ => bernProb_nonneg hp _

/-- **Sharp Loomis–Whitney inequality for equal events under a Bernoulli product**: for an
increasing event `A` other than the sure event, `(k + 1) ^ k * P(A^{□(k+1)}) ^ k` times the
probability that all coordinates are closed is at most `k! * P(A^{□k}) ^ (k + 1)`. -/
theorem prod_mul_pow_mul_bernProb_boxPow_succ_pow_le (hp : IsBias p) {A : Set (ι → Bool)}
    (hA : IsUpperSet A) (hAu : A ≠ Set.univ) (k : ℕ) :
    (∏ i, (1 - p i)) * ((k + 1) ^ k * bernProb p (boxPow A (k + 1)) ^ k) ≤
      k ! * bernProb p (boxPow A k) ^ (k + 1) := by
  have hp0 : ∀ i, 0 ≤ 1 - p i := fun i => sub_nonneg.2 (hp i).2
  by_cases hp1 : ∀ i, p i ≠ 1
  · have h := pow_mul_openWeight_boxPow_succ_pow_le (fun i => div_nonneg (hp i).1 (hp0 i)) hA hAu k
    simp only [bernProb_eq_mul_openWeight hp1]
    have hQ : 0 ≤ ∏ i, (1 - p i) := prod_nonneg fun i _ => hp0 i
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left h (pow_nonneg hQ (k + 1))).trans_eq ?_) <;>
      ring
  · push Not at hp1
    obtain ⟨i, hi⟩ := hp1
    rw [prod_eq_zero (mem_univ i) (sub_eq_zero.2 hi.symm), zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (bernProb_nonneg hp _) _)

/-- `k! / (k + 1) ^ k ≤ 2 / 9` for `k ≥ 2`, without denominators. -/
theorem nine_mul_factorial_le {k : ℕ} (hk : 2 ≤ k) : 9 * k ! ≤ 2 * (k + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    calc 9 * (k + 1)! = (k + 1) * (9 * k !) := by rw [Nat.factorial_succ, mul_left_comm]
      _ ≤ (k + 1) * (2 * (k + 1) ^ k) := by gcongr
      _ = 2 * (k + 1) ^ (k + 1) := by ring
      _ ≤ 2 * (k + 1 + 1) ^ (k + 1) := by gcongr; exact Nat.le_succ _

/-- **Small total mass**: if all coordinates are closed with probability at least `2 / 9`, then the
`k`-th root of the probability of `k` disjoint occurrences of an increasing event does not increase
with `k`, stated without roots. -/
theorem bernProb_boxPow_succ_pow_le_of_two_ninths_le (hp : IsBias p)
    (h : 2 / 9 ≤ ∏ i, (1 - p i)) {A : Set (ι → Bool)} (hA : IsUpperSet A) (k : ℕ) :
    bernProb p (boxPow A (k + 1)) ^ k ≤ bernProb p (boxPow A k) ^ (k + 1) := by
  obtain rfl | hAu := eq_or_ne A Set.univ
  · simp
  obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by lia
  · simp
  · simpa using bernProb_boxPow_le_pow hp A 2
  have hP : 0 ≤ bernProb p (boxPow A (k + 1)) ^ k := pow_nonneg (bernProb_nonneg hp _) k
  have hk' : (k ! : ℝ) ≤ 2 / 9 * (k + 1) ^ k := by
    have : (9 * k ! : ℝ) ≤ 2 * (k + 1) ^ k := by exact_mod_cast nine_mul_factorial_le hk
    linarith
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 k.factorial_pos : (0 : ℝ) < k !)
  calc (k ! : ℝ) * bernProb p (boxPow A (k + 1)) ^ k
      ≤ 2 / 9 * (k + 1) ^ k * bernProb p (boxPow A (k + 1)) ^ k := by gcongr
    _ ≤ (∏ i, (1 - p i)) * ((k + 1) ^ k * bernProb p (boxPow A (k + 1)) ^ k) := by
        rw [mul_assoc]
        gcongr
    _ ≤ k ! * bernProb p (boxPow A k) ^ (k + 1) :=
        prod_mul_pow_mul_bernProb_boxPow_succ_pow_le hp hA hAu k

end Main

end BernoulliCube
