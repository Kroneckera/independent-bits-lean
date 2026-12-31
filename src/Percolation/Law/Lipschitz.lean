/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.L1
public import Percolation.Undecidability.Compactness.Net
public import Percolation.Undecidability.Hub.Stars

/-!
# Variation of the star law with its arm probabilities

The network variation bound applied to a single star controls its total absolute change.
See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The star law is Lipschitz in its vector of arm probabilities. -/
theorem l1Norm_starLaw_sub_le {t t' : V → ℝ}
    (ht : IsBias t) (ht' : IsBias t') :
    l1Norm (starLaw t - starLaw t') ≤ 2 * ∑ i : V, |t i - t' i| := by
  classical
  have h (s : V → ℝ) := starFamilyLaw_eq_starLaw (H := Unit) fun _ => s
  rw [l1Norm_sub_eq, ← h t, ← h t', starFamilyLaw_def, starFamilyLaw_def]
  refine (mul_le_mul_of_nonneg_left (Network.tvDist_termLaw_le _ _ (fun e => ht e.2)
    fun e => ht' e.2) zero_le_two).trans_eq ?_
  simp [Fintype.sum_prod_type]

end Percolation
