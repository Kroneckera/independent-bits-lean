/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.RingTheory.Multiplicity

/-!
# Multiplicity as a bounded search

For `p > 1` the multiplicity of `p` in `n` is the greatest `k ≤ n` with `p ^ k ∣ n`
(`Nat.multiplicity_eq_findGreatest`), so it is computed by a bounded search; for `n = 0` both
sides are `0`. This makes `v₂` primitive recursive in the one-cap decoder of the wildness readers.

Used by the decoder of GUIDE.md §11.12, which outputs `v₂(I)/(2M - 1) - 2j - 1`.
-/

@[expose] public section

/-- For `p > 1`, the multiplicity of `p` in `n` is the greatest `k ≤ n` with `p^k ∣ n`. -/
theorem Nat.multiplicity_eq_findGreatest {p : ℕ} (hp : 1 < p) (n : ℕ) :
    multiplicity p n = Nat.findGreatest (fun k => p ^ k ∣ n) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.findGreatest_zero]
    exact multiplicity_eq_zero_of_not_finiteMultiplicity
      (FiniteMultiplicity.not_iff_forall.2 fun k => dvd_zero _)
  · have hfin : FiniteMultiplicity p n := Nat.finiteMultiplicity_iff.2 ⟨hp.ne', hn⟩
    have hdvd : p ^ multiplicity p n ∣ n := pow_multiplicity_dvd p n
    have hlt : multiplicity p n < p ^ multiplicity p n := Nat.lt_pow_self hp
    symm
    rw [Nat.findGreatest_eq_iff]
    refine ⟨?_, fun _ => hdvd, fun k hk hkn hdiv => ?_⟩
    · exact hlt.le.trans (Nat.le_of_dvd hn hdvd)
    · have := hfin.le_multiplicity_of_pow_dvd hdiv
      omega
