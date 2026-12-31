/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.CommonBit
public import PosetLaws.Sahi.Quarter
public import PosetLaws.Sahi.ThreeColors

/-!
# Portrait of a counterexample to Sahi's inequality

Suppose that three increasing events `A, B, C` of independent bits, any biases in `[0, 1]`, violate
Sahi's inequality, `E₃(A, B, C) < 0`. Statements in words, for the three events in any order:
* no event contains another, none of them is principal, and at least two bits are read both by
  `A` and by `B` (`not_subset_of_sahiThree_neg`, `ne_principal_of_sahiThree_neg`,
  `nontrivial_inter_of_sahiThree_neg`);
* given `A`, the other two events are negatively correlated (`cond_lt_of_sahiThree_neg`);
* `P(A ∩ B ∩ C)² < P(A ∩ B) P(A ∩ C) P(B ∩ C)`, and it is less likely that all three events occur
  than that at most one of them occurs (`sq_lt_of_sahiThree_neg`, `inter_lt_of_sahiThree_neg`);
* the normalized covariances satisfy strict triangle inequalities (`triangle_of_sahiThree_neg`);
* the violation is at most a quarter of `P(A ∩ B ∩ C) - P(A) P(B) P(C)`
  (`neg_sahiThree_indicator_le`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {A B C : Set (ι → Bool)}

/-- Sahi's functional of three events of independent bits. -/
theorem sahiThree_bernWeight_indicator (p : ι → ℝ) (A B C : Set (ι → Bool)) :
    sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) =
      2 * bernProb p (A ∩ B ∩ C) - bernProb p (A ∩ B) * bernProb p C -
        bernProb p (A ∩ C) * bernProb p B - bernProb p (B ∩ C) * bernProb p A +
        bernProb p A * bernProb p B * bernProb p C := by
  simp only [sahiThree_bernWeight, ← Set.inter_indicator_one, ← bernProb_def]

/-- Events that violate Sahi's inequality have positive probability. -/
theorem bernProb_pos_of_sahiThree_neg (hp : IsBias p)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) :
    0 < bernProb p A ∧ 0 < bernProb p B ∧ 0 < bernProb p C := by
  have key : ∀ A B C : Set (ι → Bool),
      sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0 →
        0 < bernProb p A := fun A B C h =>
    (bernProb_nonneg hp A).lt_of_ne' fun h0 => h.ne
      (sahiThree_eq_zero_of_mean_eq_zero (bernWeight_nonneg hp) (Set.indicator_one_nonneg A) h0 _ _)
  refine ⟨key A B C h, key B A C ?_, key C A B ?_⟩
  · rwa [sahiThree_swap_left]
  · rwa [sahiThree_swap_left, sahiThree_swap_right]

/-- **No event contains another.** -/
theorem not_subset_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) : ¬ A ⊆ B :=
  fun hAB => h.not_ge (sahiThree_indicator_nonneg_of_subset (isAssociated_bernWeight hp)
    (bernWeight_nonneg hp) (sum_bernWeight p) hA hB hC hAB)

/-- **No event is principal**: `A` is not the event that all bits of a set `J` are on. -/
theorem ne_principal_of_sahiThree_neg (hp : IsBias p) (hB : IsUpperSet B) (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0)
    (J : Set ι) : A ≠ {x | ∀ i ∈ J, x i = true} := by
  rintro rfl
  exact h.not_ge (sahiThree_bernWeight_nonneg_of_principal hp J (Set.indicator_one_nonneg B)
    (Set.indicator_one_nonneg C) hB.monotone_indicator_one hC.monotone_indicator_one)

/-- **Two common bits**: if `A` reads only the bits in `S` and `B` only those in `T`, then `S ∩ T`
has at least two elements. -/
theorem nontrivial_inter_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0)
    {S T : Set ι} (hS : DependsOn (A.indicator (1 : (ι → Bool) → ℝ)) S)
    (hT : DependsOn (B.indicator (1 : (ι → Bool) → ℝ)) T) : (S ∩ T).Nontrivial := by
  by_contra hST
  rw [sahiThree_swap_right, sahiThree_swap_left] at h
  exact h.not_ge (sahiThree_nonneg_of_subsingleton_inter hp hC.monotone_indicator_one
    hA.monotone_indicator_one hB.monotone_indicator_one (Set.indicator_one_nonneg C)
    (Set.indicator_one_nonneg A) (Set.indicator_one_nonneg B) hS hT (Set.not_nontrivial_iff.1 hST))

/-- **Given `A`, the other two events are negatively correlated**:
`P(B ∩ C ∣ A) < P(B ∣ A) P(C ∣ A)`. -/
theorem cond_lt_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) :
    bernProb p (A ∩ B ∩ C) / bernProb p A <
      bernProb p (A ∩ B) / bernProb p A * (bernProb p (A ∩ C) / bernProb p A) := by
  have h0 := (bernProb_pos_of_sahiThree_neg hp h).1
  have key : bernProb p A * bernProb p (A ∩ B ∩ C) < bernProb p (A ∩ B) * bernProb p (A ∩ C) := by
    by_contra! hcon
    refine h.not_ge (sahiThree_nonneg_of_tilt (bernWeight_nonneg hp)
      (Set.indicator_one_nonneg A) ?_ ?_ ?_ ?_)
    · simp only [← Set.inter_indicator_one]
      exact hcon
    · rw [← Set.inter_indicator_one]
      exact bernCov_nonneg hp hA.monotone_indicator_one (hB.inter hC).monotone_indicator_one
    · exact bernCov_nonneg hp hA.monotone_indicator_one hB.monotone_indicator_one
    · exact bernCov_nonneg hp hA.monotone_indicator_one hC.monotone_indicator_one
  rw [div_mul_div_comm, div_lt_div_iff₀ h0 (mul_pos h0 h0)]
  calc _ = bernProb p A * bernProb p (A ∩ B ∩ C) * bernProb p A := by ring
    _ < _ := mul_lt_mul_of_pos_right key h0

/-- **The intersections**: `P(A ∩ B ∩ C)² < P(A ∩ B) P(A ∩ C) P(B ∩ C)`. -/
theorem sq_lt_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) :
    bernProb p (A ∩ B ∩ C) ^ 2 <
      bernProb p (A ∩ B) * bernProb p (A ∩ C) * bernProb p (B ∩ C) := by
  by_contra! hcon
  exact h.not_ge (sahiThree_indicator_nonneg_of_inter (isAssociated_bernWeight hp)
    (bernWeight_nonneg hp) (sum_bernWeight p) hA hB hC hcon)

/-- **It is less likely that all three events occur than that at most one of them occurs.** -/
theorem inter_lt_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) :
    bernProb p (A ∩ B ∩ C) < bernProb p (A ∩ B ∪ A ∩ C ∪ B ∩ C)ᶜ := by
  by_contra! hcon
  exact h.not_ge (sahiThree_indicator_nonneg_of_bernProb_le hp hA hB hC hcon)

/-- **Triangle inequality** for the normalized covariances: with
`a = P(B ∩ C) / (P(B) P(C))`, `b = P(A ∩ C) / (P(A) P(C))` and `c = P(A ∩ B) / (P(A) P(B))` one has
`a - 1 < (b - 1) + (c - 1)`. -/
theorem triangle_of_sahiThree_neg (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C)
    (h : sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) < 0) :
    bernProb p (B ∩ C) / (bernProb p B * bernProb p C) - 1 <
      bernProb p (A ∩ C) / (bernProb p A * bernProb p C) - 1 +
        (bernProb p (A ∩ B) / (bernProb p A * bernProb p B) - 1) := by
  obtain ⟨a0, b0, c0⟩ := bernProb_pos_of_sahiThree_neg hp h
  have h1 := bernProb_mul_le_bernProb_inter hp hA (hB.inter hC)
  rw [← Set.inter_assoc] at h1
  rw [sahiThree_bernWeight_indicator] at h
  rw [← sub_neg]
  have e : bernProb p (B ∩ C) / (bernProb p B * bernProb p C) - 1 -
      (bernProb p (A ∩ C) / (bernProb p A * bernProb p C) - 1 +
        (bernProb p (A ∩ B) / (bernProb p A * bernProb p B) - 1)) =
      (bernProb p (B ∩ C) * bernProb p A - bernProb p (A ∩ C) * bernProb p B -
        bernProb p (A ∩ B) * bernProb p C + bernProb p A * bernProb p B * bernProb p C) /
        (bernProb p A * bernProb p B * bernProb p C) := by
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **The violation is small**: `-E₃(A, B, C) ≤ (P(A ∩ B ∩ C) - P(A) P(B) P(C)) / 4`, for every
three increasing events. -/
theorem neg_sahiThree_indicator_le (hp : IsBias p) (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hC : IsUpperSet C) :
    -sahiThree (bernWeight p) (A.indicator 1) (B.indicator 1) (C.indicator 1) ≤
      (bernProb p (A ∩ B ∩ C) - bernProb p A * bernProb p B * bernProb p C) / 4 := by
  have := sahi_quarter_harris_slack hp hA.monotone_indicator_one hB.monotone_indicator_one
    hC.monotone_indicator_one (Set.indicator_one_nonneg A) (Set.indicator_one_nonneg B)
    (Set.indicator_one_nonneg C)
  simp only [← Set.inter_indicator_one, ← bernProb_def] at this
  linarith

end PosetLaws.Sahi
