/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Association
public import PosetLaws.Undecidability.QuadValidity.Evaluation

/-!
# Gates on genuine payload laws

Outline: GUIDE.md §6.9.

Statement in words: on a law `ν` in the closure of the finite image laws of `B 12`, the event
codes of the construction are up-sets: bit events, their pairs (intersections) and the monomial
events (intersections of bit events). So the facts on association (`Laws/Association`) apply to
the readings: a gate on a display with `E P ≈ a` and `E C ≈ 1 - a` outputs `E[P H] ≈ a E H`,
and a complement test bounds the covariance of two bits. On genuine payload laws, one per
display, with every display residual at most `η` (`LawSol`), a gate with inputs `a` and `b/β`
outputs `a b/β` up to `5η`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset PosetLaws.Laws

/-! ### Events on payload laws -/

/-- The covariance of the payload bits `u` and `w` under a payload law. -/
noncomputable def bitCov (ν : Cube 12 → ℝ) (u w : ℕ) : ℝ :=
  setCov ν (evSet (bitEv u)) (evSet (bitEv w))

/-- A bit event is an up-set. -/
theorem isUpperSet_evSet_bitEv {j : ℕ} (hj : j < 12) :
    IsUpperSet (evSet (bitEv j) : Set (Cube 12)) := fun _ _ h hy => by
  rw [mem_coe, mem_evSet_bitEv hj] at hy ⊢
  exact Bool.le_iff_imp.1 (h _) hy

variable {ν : Cube 12 → ℝ}

section Closure

variable (hν : ν ∈ closure (finiteImageLaws (Cube 12)))
include hν

theorem evMass_zero : evMass ν 0 = 1 := by
  rw [evMass, evSet_zero, sum_eq_one_of_mem_closure hν]

theorem evMass_nonneg (e : ℕ) : 0 ≤ evMass ν e := sum_nonneg_of_mem_closure hν _

theorem evMass_le_one (e : ℕ) : evMass ν e ≤ 1 := sum_le_one_of_mem_closure hν _

/-- **A gate on a payload law**: with `E P ≈ a`, `E C ≈ 1 - a` and the test
`E[P H] + E[C H] ≈ E H`, the joint mass `E[P H]` is close to `a E H`. -/
theorem abs_evMass_pairEv_sub_le {P C H : ℕ} (hP : P < 12) (hC : C < 12) (hH : H < 12)
    (hPH : P ≠ H) (hCH : C ≠ H) {a η₁ η₂ η₃ : ℝ} (h₁ : |evMass ν (bitEv P) - a| ≤ η₁)
    (h₂ : |evMass ν (bitEv C) - (1 - a)| ≤ η₂)
    (h₃ : |evMass ν (pairEv P H) + evMass ν (pairEv C H) - evMass ν (bitEv H)| ≤ η₃) :
    |evMass ν (pairEv P H) - a * evMass ν (bitEv H)| ≤ 2 * η₁ + η₂ + η₃ := by
  simp only [evMass, evSet_pairEv hP hH hPH, evSet_pairEv hC hH hCH] at h₁ h₂ h₃ ⊢
  exact (isAssociated_of_mem_closure hν).abs_sum_inter_sub_mul_le
    (closure_finiteImageLaws_subset_simplex hν) (isUpperSet_evSet_bitEv hP)
    (isUpperSet_evSet_bitEv hC) (isUpperSet_evSet_bitEv hH) h₁ h₂ h₃

/-- **The complement test on a payload law**: bit `C` complements bit `U` and is tested
against bit `W`. -/
theorem bitCov_le_of_compl {U C W : ℕ} (hU : U < 12) (hC : C < 12) (hW : W < 12) (hUW : U ≠ W)
    (hCW : C ≠ W) {η₁ η₂ : ℝ} (h₁ : |evMass ν (bitEv U) + evMass ν (bitEv C) - 1| ≤ η₁)
    (h₂ : |evMass ν (pairEv U W) + evMass ν (pairEv C W) - evMass ν (bitEv W)| ≤ η₂) :
    bitCov ν U W ≤ η₁ + η₂ := by
  simp only [evMass, evSet_pairEv hU hW hUW, evSet_pairEv hC hW hCW] at h₁ h₂
  exact (isAssociated_of_mem_closure hν).setCov_le_of_compl
    (closure_finiteImageLaws_subset_simplex hν) (isUpperSet_evSet_bitEv hC)
    (isUpperSet_evSet_bitEv hW) h₁ h₂

omit hν in
theorem bitCov_comm (u w : ℕ) : bitCov ν u w = bitCov ν w u := setCov_comm _ _ _

omit hν in
/-- The covariance of two distinct bits in terms of the event masses. -/
theorem bitCov_eq {u w : ℕ} (hu : u < 12) (hw : w < 12) (h : u ≠ w) :
    bitCov ν u w = evMass ν (pairEv u w) - evMass ν (bitEv u) * evMass ν (bitEv w) := by
  rw [bitCov, setCov, evMass, evSet_pairEv hu hw h]
  rfl

/-- **Sum minus product on a monomial event**: if the bits of `monoEv a j` have pair covariances
at most `η`, its mass is within `144 η` of the product of the masses of its bits. -/
theorem abs_evMass_monoEv_sub_prod_le {a j : ℕ} (ha : a ≤ 5) (hj : j < 16) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ u ∈ monoBits a j, ∀ w ∈ monoBits a j, u ≠ w → bitCov ν u w ≤ η) :
    |evMass ν (monoEv a j) - ∏ r ∈ monoBits a j, evMass ν (bitEv r)| ≤ 144 * η := by
  have hlt : ∀ r ∈ monoBits a j, r < 12 := fun r hr => by
    have := lt_ten_of_mem_monoBits ha hj hr; omega
  have hcard : ((monoBits a j).card : ℝ) ^ 2 ≤ 144 := by
    have h12 : ((monoBits a j).card : ℝ) ≤ 12 := by
      exact_mod_cast (card_filter_le _ _).trans_eq (card_range 12)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h12 2).trans_eq (by norm_num)
  rw [evMass, evSet_monoEv ha hj]
  exact ((isAssociated_of_mem_closure hν).abs_sum_inf_sub_prod_le
    (closure_finiteImageLaws_subset_simplex hν) _
    (fun r hr => isUpperSet_evSet_bitEv (hlt r hr)) hη0 hη).trans
      (mul_le_mul_of_nonneg_right hcard hη0)

end Closure

/-! ### Readings on a family of payload laws -/

/-- Genuine payload laws on every display, with every display residual at most `η`. -/
structure LawSol (S : QuadSystem) (ν : ℕ → Cube 12 → ℝ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  mem : ∀ k < numDisplays, ν k ∈ closure (finiteImageLaws (Cube 12))
  res : ∀ r ∈ dispRes S, |lawVal ν r| ≤ η

variable {S : QuadSystem} {ν : ℕ → Cube 12 → ℝ} {η : ℝ}

/-- A single term with coefficient `1` on a display reads in `[0, 1]`. -/
theorem LawSol.lawVal_single_mem (hν : LawSol S ν η) {k e : ℕ} (hk : k < numDisplays) :
    0 ≤ lawVal ν [(k, e, 1)] ∧ lawVal ν [(k, e, 1)] ≤ 1 := by
  simpa using ⟨evMass_nonneg (hν.mem k hk) e, evMass_le_one (hν.mem k hk) e⟩

/-- **A gate** with inputs `a` and `b/β` outputs `a b/β` up to `5η`. -/
theorem LawSol.abs_out_sub_le (hν : LawSol S ν η) {γ : ℕ} (hγ : γ < 1044) {a b : List Term}
    {β : ℤ} (hβ : 1 ≤ β) (ha : 0 ≤ lawVal ν a) (ha' : lawVal ν a ≤ 1)
    (hres : ∀ r ∈ gateRes γ a b β, r ∈ dispRes S) :
    |lawVal ν (outR γ) - lawVal ν a * lawVal ν b / β| ≤ 5 * η := by
  have hk := hν.mem _ (gateDisp_lt hγ)
  have h1 := hν.res _ (hres ((gateDisp γ, gP γ, 1) :: negR a) (by simp [gateRes]))
  have h2 := hν.res _ (hres ((gateDisp γ, gC γ, 1) :: (gateDisp γ, 0, -1) :: a)
    (by simp [gateRes]))
  have h3 := hν.res _ (hres ((gateDisp γ, gH γ, β) :: negR b) (by simp [gateRes]))
  have h4 := hν.res _ (hres [(gateDisp γ, gPH γ, 1), (gateDisp γ, gCH γ, 1),
    (gateDisp γ, gH γ, -1)] (by simp [gateRes]))
  simp only [lawVal_cons, lawVal_negR, lawVal_nil, evMass_zero hk, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul, add_zero, ← sub_eq_add_neg] at h1 h2 h3 h4
  simp only [gP, gC, gH, gPH, gCH] at h1 h2 h3 h4
  have hgate := abs_evMass_pairEv_sub_le hk (P := 3 * (γ % 4)) (C := 3 * (γ % 4) + 1)
    (H := 3 * (γ % 4) + 2) (by omega) (by omega) (by omega) (by omega) (by omega) h1
    (by convert h2 using 2; ring) (by convert h4 using 2; ring)
  have hβ0 : (0 : ℝ) < β := by exact_mod_cast hβ.trans_lt' zero_lt_one
  have hβ1 : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  set EH := evMass (ν (gateDisp γ)) (bitEv (3 * (γ % 4) + 2))
  have hH : |lawVal ν a * EH - lawVal ν a * lawVal ν b / β| ≤ η := by
    rw [show lawVal ν a * EH - lawVal ν a * lawVal ν b / β =
      lawVal ν a * (β * EH - lawVal ν b) / β by field_simp, abs_div, abs_mul, abs_of_nonneg ha,
      abs_of_pos hβ0, div_le_iff₀ hβ0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha').trans
      (h3.trans (le_mul_of_one_le_right hν.nonneg hβ1))
  have hout : lawVal ν (outR γ) =
      evMass (ν (gateDisp γ)) (pairEv (3 * (γ % 4)) (3 * (γ % 4) + 2)) := by
    simp [outR, gPH]
  rw [hout]
  exact (abs_sub_le _ (lawVal ν a * EH) _).trans (by linarith)

end PosetLaws.Undecidability
