/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import BernoulliCube.EfronStein
public import BernoulliCube.Variance
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Increasing events of prescribed probability without two disjoint occurrences

Outline: `GUIDE.md` §16.

For every bias `p ∈ (0, 1)`, every `r ∈ [0, 1]` and every `η > 0` some increasing event on a finite
cube whose coordinates all have the bias `p` has probability `r` up to `η` and occurs twice
disjointly with probability at most `η` (`exists_isUpperSet_bernProb_box_le`).

The event is chosen inside the event `T` that at least `3 / 4` of the expected number `s p` of the
`s` coordinates are open. By Chebyshev's inequality (`bernProb_sq_le_sq_sum_bitInd_sub_le`) the
event `T` has probability close to `1`, while two disjoint occurrences of `T` need `3 s p / 2` open
coordinates (`box_setOf_le_sum_bitInd_subset`), which is improbable. Increasing events inside `T`
grow from the empty event to `T` one word at a time, so one of them has probability `r` up to the
largest weight of a word (`exists_isUpperSet_subset_bernProb`).
-/

@[expose] public section

open Filter Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The number of open coordinates -/

/-- The mean square of the centred number of open coordinates is `∑ i, p i * (1 - p i)`. -/
theorem bernExp_sq_sum_bitInd_sub (p : ι → ℝ) :
    bernExp p (fun x => (∑ i, (bitInd (x i) - p i)) ^ 2) = ∑ i, p i * (1 - p i) := by
  have h := bernCov_self_eq_bernExp_sub_sq p fun x => ∑ i, bitInd (x i)
  simp only [bernExp_finset_sum, bernExp_bit, ← sum_sub_distrib] at h
  rw [← h, bernCov_finset_sum_left]
  simp [bernCov_finset_sum_right, bernCov_bitInd_bitInd]

/-- **Chebyshev's inequality** for the number of open coordinates: it differs from its mean
`∑ i, p i` by at least `t > 0` with probability at most `(∑ i, p i) / t ^ 2`. -/
theorem bernProb_sq_le_sq_sum_bitInd_sub_le {p : ι → ℝ} (hp : IsBias p) {t : ℝ} (ht : 0 < t) :
    bernProb p {x | t ^ 2 ≤ (∑ i, bitInd (x i) - ∑ i, p i) ^ 2} ≤ (∑ i, p i) / t ^ 2 := by
  simp only [← sum_sub_distrib]
  refine (bernProb_le_bernExp_div hp (fun x => sq_nonneg _) (pow_pos ht 2)).trans ?_
  rw [bernExp_sq_sum_bitInd_sub]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg t)
  exact mul_le_of_le_one_right (hp i).1 (sub_le_self 1 (hp i).1)

omit [DecidableEq ι] in
/-- The event that at least `c` coordinates are open is increasing. -/
theorem isUpperSet_setOf_le_sum_bitInd (c : ℝ) :
    IsUpperSet {x : ι → Bool | c ≤ ∑ i, bitInd (x i)} :=
  fun _ _ hxy hx => le_trans hx (sum_le_sum fun i _ => monotone_bitInd (hxy i))

omit [DecidableEq ι] in
/-- If at least `c` and at least `d` coordinates are open disjointly, then at least `c + d`
coordinates are open. -/
theorem box_setOf_le_sum_bitInd_subset (c d : ℝ) :
    box {x : ι → Bool | c ≤ ∑ i, bitInd (x i)} {x | d ≤ ∑ i, bitInd (x i)} ⊆
      {x | c + d ≤ ∑ i, bitInd (x i)} := by
  classical
  rintro x ⟨K, L, hKL, hK, hL⟩
  rw [(isUpperSet_setOf_le_sum_bitInd c).certifies_iff, Set.mem_ofPred_eq] at hK
  rw [(isUpperSet_setOf_le_sum_bitInd d).certifies_iff, Set.mem_ofPred_eq] at hL
  refine (add_le_add hK hL).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ K
  · simp [hi, disjoint_left.1 hKL hi]
  · simpa [hi] using monotone_bitInd (Bool.and_le_right _ _)

omit [DecidableEq ι] in
/-- Under equal biases `p` every word has weight at most `max p (1 - p) ^ n`, where `n` is the
number of coordinates. -/
theorem bernWeight_const_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : ι → Bool) :
    bernWeight (fun _ => p) x ≤ max p (1 - p) ^ Fintype.card ι := by
  rw [← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · split_ifs
    exacts [hp.1, sub_nonneg.2 hp.2]
  · split_ifs
    exacts [le_max_left _ _, le_max_right _ _]

/-! ### Increasing events of prescribed probability -/

/-- **A discrete intermediate value theorem.** If every word has weight at most `δ`, then an
increasing event `T` contains, for every `r` between `0` and its probability, an increasing event
with probability in `[r - δ, r]`. -/
theorem exists_isUpperSet_subset_bernProb {p : ι → ℝ} (hp : IsBias p) {δ : ℝ}
    (hδ : ∀ x, bernWeight p x ≤ δ) {T : Set (ι → Bool)} (hT : IsUpperSet T) {r : ℝ} (h0 : 0 ≤ r)
    (hr : r ≤ bernProb p T) :
    ∃ G ⊆ T, IsUpperSet G ∧ r - δ ≤ bernProb p G ∧ bernProb p G ≤ r := by
  classical
  obtain ⟨G, ⟨hGT, hG, hGr⟩, hmax⟩ := Set.Finite.exists_maximal
    (s := {G : Set (ι → Bool) | G ⊆ T ∧ IsUpperSet G ∧ bernProb p G ≤ r}) (Set.toFinite _)
    ⟨∅, Set.empty_subset T, isUpperSet_empty, by rwa [bernProb_empty]⟩
  refine ⟨G, hGT, hG, ?_, hGr⟩
  rcases (T \ G).eq_empty_or_nonempty with h | h
  · rw [hGT.antisymm (Set.sdiff_eq_empty.1 h)]
    linarith [(bernWeight_nonneg hp fun _ => true).trans (hδ _)]
  -- adding a maximal word of `T \ G` gives a larger increasing event inside `T`
  obtain ⟨x, ⟨hxT, hxG⟩, hx⟩ := Set.Finite.exists_maximal (Set.toFinite (T \ G)) h
  have hup : IsUpperSet (insert x G) := by
    rintro y z hyz (rfl | hy)
    · by_cases hz : z ∈ G
      · exact Or.inr hz
      · exact Or.inl ((hx ⟨hT hyz hxT, hz⟩ hyz).antisymm hyz)
    · exact Or.inr (hG hyz hy)
  have hadd : bernProb p (insert x G) = bernWeight p x + bernProb p G := by
    rw [← Set.singleton_union, bernProb_union_disjoint p (Set.disjoint_singleton_left.2 hxG),
      bernProb_singleton]
  have hlt : r < bernProb p (insert x G) := by
    by_contra! hle
    exact hxG (hmax ⟨Set.insert_subset hxT hGT, hup, hle⟩ (Set.subset_insert x G)
      (Set.mem_insert x G))
  linarith [hδ x]

/-- **The gadget**: at every bias `p ∈ (0, 1)` there are increasing events with probability
arbitrarily close to a prescribed `r ∈ [0, 1]` that occur twice disjointly with arbitrarily small
probability. -/
theorem exists_isUpperSet_bernProb_box_le {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 < η) :
    ∃ (s : ℕ) (G : Set (Fin s → Bool)), IsUpperSet G ∧ |bernProb (fun _ => p) G - r| ≤ η ∧
      bernProb (fun _ => p) (box G G) ≤ η := by
  obtain ⟨hp0, hp1⟩ := hp
  -- the largest weight of a word and Chebyshev's bound are small
  obtain ⟨s, hs1, hsw, hsc⟩ : ∃ s : ℕ, 1 ≤ s ∧ max p (1 - p) ^ s ≤ η / 2 ∧
      16 / p / s ≤ η / 2 := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left hp0.le)
      (max_lt hp1 (by linarith : 1 - p < 1))
    have h2 := tendsto_const_div_atTop_nhds_zero_nat (16 / p)
    exact ((eventually_ge_atTop 1).and ((h1.eventually_le_const (half_pos hη)).and
      (h2.eventually_le_const (half_pos hη)))).exists
  have hb : IsBias fun _ : Fin s => p := fun _ => ⟨hp0.le, hp1.le⟩
  -- the number `N x` of open coordinates is close to its mean `m`
  set m : ℝ := s * p with hm
  have hm0 : 0 < m := mul_pos (Nat.cast_pos.2 hs1) hp0
  set N : (Fin s → Bool) → ℝ := fun x => ∑ i, bitInd (x i)
  have hdev : bernProb (fun _ => p) {x | (m / 4) ^ 2 ≤ (N x - m) ^ 2} ≤ η / 2 := by
    have h := bernProb_sq_le_sq_sum_bitInd_sub_le hb (by positivity : 0 < m / 4)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hm] at h
    refine (h.trans_eq ?_).trans hsc
    rw [div_div, mul_comm p, ← hm]
    field_simp
    norm_num
  set T : Set (Fin s → Bool) := {x | 3 / 4 * m ≤ N x}
  have hT : 1 - η / 2 ≤ bernProb (fun _ => p) T := by
    have h : bernProb (fun _ => p) Tᶜ ≤ η / 2 := by
      refine (bernProb_mono hb fun x hx => ?_).trans hdev
      have hx' : N x < 3 / 4 * m := not_le.1 hx
      rw [Set.mem_ofPred_eq, ← neg_sq (N x - m)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [bernProb_compl (fun _ => p) T]
  have hw : ∀ x : Fin s → Bool, bernWeight (fun _ => p) x ≤ η / 2 := fun x => by
    have h := bernWeight_const_le ⟨hp0.le, hp1.le⟩ x
    rw [Fintype.card_fin] at h
    exact h.trans hsw
  obtain ⟨G, hGT, hG, hG1, hG2⟩ := exists_isUpperSet_subset_bernProb hb hw
    (isUpperSet_setOf_le_sum_bitInd (3 / 4 * m)) (le_min hr.1 (bernProb_nonneg hb T))
    (min_le_right r _)
  refine ⟨s, G, hG, abs_sub_le_iff.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [min_le_left r (bernProb (fun _ => p) T)]
  · have : r - η / 2 ≤ min r (bernProb (fun _ => p) T) :=
      le_min (by linarith) (by linarith [hr.2])
    linarith
  -- two disjoint occurrences of `G` need `3 m / 2` open coordinates
  · refine (bernProb_mono hb fun x hx => ?_).trans (hdev.trans (half_le_self hη.le))
    have h : 3 / 4 * m + 3 / 4 * m ≤ N x := box_setOf_le_sum_bitInd_subset _ _ (box_mono hGT hGT hx)
    have h4 : m / 4 ≤ N x - m := by linarith
    exact pow_le_pow_left₀ (by positivity) h4 2

end BernoulliCube
