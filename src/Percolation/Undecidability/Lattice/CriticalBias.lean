/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Real.Bounds
public import Percolation.Lattice.Phase.Continuity
public import Percolation.Lattice.Subcritical.Boxes
public import Percolation.Undecidability.Lattice.BoxCode
public import Percolation.Undecidability.Lattice.Tests.Constants

/-!
# The critical probability is computable

Source: *Monotone Functions of Independent Bits*, the chapter on the continuity of the transition.

For every dimension `d ≥ 2` the critical probability `p_c(ℤ^d)` of bond percolation is a computable
real number, and one algorithm works for all `d`. Both phases have finite certificates in terms of
the one-arm probabilities `π_p(n)`, which can be computed at rational `p`:

* `p < p_c` exactly when `2 d (2 n + 1) ^ d π_p(n) < 1` for some `n`
  (`Lattice.lt_criticalBias_iff_exists_mul_armProb_lt_one`);
* `p > p_c` exactly when `n π_p(n) ^ A > C` for some `n`, with explicit constants `A = armExp d` and
  `C = armConst d` (`Lattice.criticalBias_lt_iff_exists_armConst_lt`).

So the rational numbers on the two sides of `p_c` can be enumerated, uniformly in `d`. This is a
statement of principle: the second certificate can hold only for `n > C`.

* `Lattice.computableRealOn_criticalBias`: one algorithm for all dimensions `d ≥ 2`.
* `Lattice.isComputable_criticalBias`: `p_c(ℤ^d)` is computable.
-/

@[expose] public section

namespace Percolation.Lattice

open BoxCode

/-! ### Certificates at rational biases -/

/-- The number `numer` at the rational bias `r`. -/
private def ratNumer (d n : ℕ) (r : ℚ) : ℤ := numer d n (r.den - 1) r.num.toNat

/-- The denominator of the one-arm probability at the rational bias `r`. -/
private def ratDenom (d n : ℕ) (r : ℚ) : ℕ := r.den ^ ((2 * n + 1) ^ d * d)

/-- The one-arm probability at a rational bias. -/
private theorem armProb_rat {d : ℕ} (hd : 0 < d) (n : ℕ) {r : ℚ} (h0 : 0 ≤ (r : ℝ))
    (h1 : (r : ℝ) ≤ 1) :
    armProb d ⟨r, h0, h1⟩ n = ratNumer d n r / ratDenom d n r := by
  have hden : (((r.den - 1 : ℕ) : ℝ) + 1) = r.den := by
    rw [Nat.cast_sub r.den_pos]
    simp
  have hnum : ((r.num.toNat : ℕ) : ℝ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (by exact_mod_cast h0))
  rw [armProb_eq hd n (G := r.den - 1) (a := r.num.toNat) (by
    rw [hden, hnum]
    exact Rat.cast_def r), hden, ratNumer, ratDenom]
  push_cast
  rfl

/-- The certificate of the subcritical phase at the scale `n`, for the rational bias `r`. -/
private def Sub (x : (ℕ × ℚ) × ℕ) : Prop :=
  ((2 * x.1.1 * (2 * x.2 + 1) ^ x.1.1 : ℕ) : ℤ) * ratNumer x.1.1 x.2 x.1.2 <
    (ratDenom x.1.1 x.2 x.1.2 : ℕ)

/-- The certificate of the supercritical phase at the scale `n`, for the rational bias `r`. -/
private def Super (x : (ℕ × ℚ) × ℕ) : Prop :=
  ((armConst x.1.1 * ratDenom x.1.1 x.2 x.1.2 ^ armExp x.1.1 : ℕ) : ℤ) <
    (x.2 : ℤ) * (ratNumer x.1.1 x.2 x.1.2).toNat ^ armExp x.1.1

private theorem primrec_ratNumer :
    Primrec fun x : (ℕ × ℚ) × ℕ => ratNumer x.1.1 x.2 x.1.2 := by
  have hr : Primrec fun x : (ℕ × ℚ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  exact primrec_numer (Primrec.fst.comp Primrec.fst) Primrec.snd
    (Primrec.pred.comp (Primrec.rat_den.comp hr))
    (Primrec.int_toNat.comp (Primrec.rat_num.comp hr))

private theorem primrec_ratDenom :
    Primrec fun x : (ℕ × ℚ) × ℕ => ratDenom x.1.1 x.2 x.1.2 := by
  have hd : Primrec fun x : (ℕ × ℚ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.nat_pow.comp (Primrec.rat_den.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) hd) hd)

/-- The certificates of the subcritical phase can be checked. -/
private theorem primrecPred_sub : PrimrecPred Sub := by
  have hd : Primrec fun x : (ℕ × ℚ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  exact Primrec.int_lt.comp (Primrec.int_mul.comp (Primrec.int_natCast.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hd) (Primrec.nat_pow.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)) hd)))
    primrec_ratNumer) (Primrec.int_natCast.comp primrec_ratDenom)

/-- The certificates of the supercritical phase can be checked. -/
private theorem primrecPred_super : PrimrecPred Super := by
  have hd : Primrec fun x : (ℕ × ℚ) × ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have hA := primrec_armExp hd
  exact Primrec.int_lt.comp (Primrec.int_natCast.comp (Primrec.nat_mul.comp
    (primrec_armConst hd) (Primrec.nat_pow.comp primrec_ratDenom hA)))
    (Primrec.int_mul.comp (Primrec.int_natCast.comp Primrec.snd)
      (Primrec.int_natCast_pow.comp (Primrec.int_toNat.comp primrec_ratNumer) hA))

variable {d : ℕ} {r : ℚ}

/-- The certificates of the subcritical phase are correct and complete. -/
private theorem exists_sub_iff (hd : 0 < d) (h0 : 0 ≤ (r : ℝ)) (h1 : (r : ℝ) ≤ 1) :
    (∃ n, Sub ((d, r), n)) ↔ (r : ℝ) < criticalBias d := by
  have h : (⟨r, h0, h1⟩ : unitInterval) < criticalBias d ↔ (r : ℝ) < criticalBias d := Iff.rfl
  rw [← h, lt_criticalBias_iff_exists_mul_armProb_lt_one hd]
  refine exists_congr fun n => ?_
  have hD : (0 : ℝ) < ratDenom d n r := by
    exact_mod_cast pow_pos r.den_pos _
  rw [armProb_rat hd n h0 h1, ← mul_div_assoc, div_lt_one hD, Sub, ← Int.cast_lt (R := ℝ)]
  push_cast
  rfl

/-- The certificates of the supercritical phase are correct and complete. -/
private theorem exists_super_iff (hd : 2 ≤ d) (h0 : 0 ≤ (r : ℝ)) (h1 : (r : ℝ) ≤ 1) :
    (∃ n, Super ((d, r), n)) ↔ criticalBias d < (r : ℝ) := by
  have h : criticalBias d < (⟨r, h0, h1⟩ : unitInterval) ↔ criticalBias d < (r : ℝ) := Iff.rfl
  rw [← h, criticalBias_lt_iff_exists_armConst_lt hd]
  refine exists_congr fun n => ?_
  have hD : (0 : ℝ) < ratDenom d n r := by
    exact_mod_cast pow_pos r.den_pos _
  have hN : 0 ≤ ratNumer d n r := by
    have h2 := armProb_nonneg d ⟨r, h0, h1⟩ n
    rw [armProb_rat (by omega) n h0 h1, div_nonneg_iff] at h2
    exact_mod_cast (h2.resolve_right fun h => h.2.not_gt hD).1
  rw [armProb_rat (by omega) n h0 h1, div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hD _), Super,
    ← Int.cast_lt (R := ℝ), Int.toNat_of_nonneg hN]
  push_cast
  rfl

/-! ### The theorem -/

/-- **The critical probability is computable, uniformly in the dimension**: one algorithm computes
rational approximations of `p_c(ℤ^d)` with any given precision, for all `d ≥ 2`. -/
theorem computableRealOn_criticalBias :
    ComputableRealOn (fun d : ℕ => (criticalBias d : ℝ)) {d | 2 ≤ d} := by
  have hpred {β : Type} [Primcodable β] {P : β → Prop} (h : PrimrecPred P) : REPred P := by
    obtain ⟨w, h⟩ := h
    exact ComputablePred.to_re ⟨w, h.to_comp⟩
  have hr : Primrec fun x : ℕ × ℚ => x.2 := Primrec.snd
  refine ComputableRealOn.of_rePred
    (p := fun x => x.2 ≤ 0 ∨ x.2 ≤ 1 ∧ ∃ n, Sub (x, n))
    (q := fun x => 1 ≤ x.2 ∨ 0 ≤ x.2 ∧ ∃ n, Super (x, n))
    ((hpred (Primrec.rat_le.comp hr (Primrec.const 0))).or
      ((hpred (Primrec.rat_le.comp hr (Primrec.const 1))).and
        (REPred.exists (p := fun x n => Sub (x, n)) (hpred primrecPred_sub))))
    ((hpred (Primrec.rat_le.comp (Primrec.const 1) hr)).or
      ((hpred (Primrec.rat_le.comp (Primrec.const 0) hr)).and
        (REPred.exists (p := fun x n => Super (x, n)) (hpred primrecPred_super))))
    (hpred (Primrec.nat_le.comp (Primrec.const 2) Primrec.id).not) ?_ ?_ ?_ ?_
  · rintro d (hd : 2 ≤ d) r (h | ⟨h1, h⟩)
    · exact (Rat.cast_nonpos.2 h).trans (criticalBias d).property.1
    · rcases le_or_gt r 0 with h0 | h0
      · exact (Rat.cast_nonpos.2 h0).trans (criticalBias d).property.1
      · exact ((exists_sub_iff (by omega) (by exact_mod_cast h0.le) (by exact_mod_cast h1)).1 h).le
  · intro d hd r h
    have h1 : (r : ℝ) ≤ 1 := h.le.trans (criticalBias d).property.2
    rcases le_or_gt r 0 with h0 | h0
    · exact .inl h0
    · exact .inr ⟨by exact_mod_cast h1, (exists_sub_iff (two_pos.trans_le hd)
        (by exact_mod_cast h0.le) h1).2 h⟩
  · rintro d hd r (h | ⟨h0, h⟩)
    · exact (criticalBias d).property.2.trans (by exact_mod_cast h)
    · rcases le_or_gt 1 r with h1 | h1
      · exact (criticalBias d).property.2.trans (by exact_mod_cast h1)
      · exact ((exists_super_iff hd (by exact_mod_cast h0) (by exact_mod_cast h1.le)).1 h).le
  · intro d hd r h
    have h0 : 0 ≤ (r : ℝ) := (criticalBias d).property.1.trans h.le
    rcases le_or_gt 1 r with h1 | h1
    · exact .inl h1
    · exact .inr ⟨by exact_mod_cast h0, (exists_super_iff hd h0 (by exact_mod_cast h1.le)).2 h⟩

/-- **The critical probability `p_c(ℤ^d)` is a computable real number**, for every `d ≥ 2`. -/
theorem isComputable_criticalBias (hd : 2 ≤ d) : Real.IsComputable (criticalBias d) :=
  Real.isComputable_iff_computableRealOn.2
    (computableRealOn_criticalBias.comp (Computable.const d) fun _ _ => hd)

end Percolation.Lattice
