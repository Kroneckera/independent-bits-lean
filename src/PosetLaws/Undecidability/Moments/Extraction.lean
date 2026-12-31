/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import PosetLaws.Tools.Probability.IsotonicCalibration
public import PosetLaws.Undecidability.Moments.Gadgets

/-!
# Extracting bounded functions from the mask correction

From `2d` positive increasing functions, increasing `[0, 1]`-valued functions whose moments the
mask correction controls (GUIDE.md §10.6).

Statement in words (`exists_bounded_of_mem_momentSetIn_pos`): let `K` be the moment vector of
positive increasing functions `F₁, …, F_d, G₁, …, G_d`. Then every `h_i = E[F_i G_i]` is
positive, every `u_S` is nonnegative, and there is a point `v ∈ C_d` with
`0 ≤ u_S u_T - v_S v_T ≤ R_S u_T + u_S R_T` for all `S`, `T`. The deterministic input bits are
pinned first (`exists_fullSupport_isCubeExt`); `v` is the moment vector of the isotonic
calibrations `V_i` of `U_i = F_i g_i / h_i` against `T_i = F_i G_i / h_i`
(`exists_isCalibrated`), and the bound is factor replacement (`factor_replacement_mul`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Tools

variable {d : ℕ}

/-- A moment vector is a moment vector on a full-support Bernoulli cube. -/
theorem exists_fullSupport_of_mem_momentSetIn {n : ℕ} {V : Set ℝ} {K : Cube n → ℝ}
    (hK : K ∈ momentSetIn V n) :
    ∃ (N : ℕ) (q : Fin N → ℝ) (f : Fin n → Cube N → ℝ), FullSupport q ∧
      (∀ i, Monotone (f i)) ∧ (∀ i x, f i x ∈ V) ∧ K = momentOf q f := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hK
  obtain ⟨q, hq, π, hπ, hE⟩ := exists_fullSupport_isCubeExt (isBias_coe p)
  refine ⟨N, q, fun i x => f i (π x), hq, fun i x y hxy => hf i (hπ hxy),
    fun i x => hV i _, ?_⟩
  funext S
  exact (hE _).symm

/-- **Extraction.** The moment vector of positive increasing functions `F, G` yields positive
`h`, nonnegative `u` and a bounded moment vector `v` whose products the replacement bound
controls. -/
theorem exists_bounded_of_mem_momentSetIn_pos {K : Cube (d + d) → ℝ}
    (hKpos : K ∈ momentSetIn (Set.Ioi 0) (d + d)) :
    (∀ i, 0 < hK K i) ∧ ∃ v ∈ boundedMomentSet d, ∀ S T : Cube d,
      0 ≤ uK K S.toFinset * uK K T.toFinset - v S * v T ∧
        uK K S.toFinset * uK K T.toFinset - v S * v T ≤
          RK K S.toFinset * uK K T.toFinset + uK K S.toFinset * RK K T.toFinset := by
  obtain ⟨N, q, f, hq, hf, hfpos, rfl⟩ := exists_fullSupport_of_mem_momentSetIn hKpos
  obtain ⟨F, G, rfl⟩ : ∃ F G : Fin d → Cube N → ℝ, f = Fin.append F G :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := f)).symm⟩
  have hF : ∀ i, Monotone (F i) := fun i => by
    have := hf (Fin.castAdd d i)
    rwa [Fin.append_left] at this
  have hG : ∀ i, Monotone (G i) := fun i => by
    have := hf (Fin.natAdd d i)
    rwa [Fin.append_right] at this
  have hF0 : ∀ i x, 0 < F i x := fun i x => by
    have := hfpos (Fin.castAdd d i) x
    rwa [Fin.append_left] at this
  have hG0 : ∀ i x, 0 < G i x := fun i x => by
    have := hfpos (Fin.natAdd d i) x
    rwa [Fin.append_right] at this
  have hblock := momentOf_append_pairBlock q F G
  set K := momentOf q (Fin.append F G) with hKdef
  have hgK : ∀ i, gK K i = bernExp q (G i) := fun i => by
    rw [gK, hblock]
    exact bernExp_congr q fun x => by simp
  have hhK : ∀ i, hK K i = bernExp q (fun x => F i x * G i x) := fun i => by
    rw [hK, hblock]
    exact bernExp_congr q fun x => by simp
  have hpos : ∀ i, 0 < hK K i := fun i => by
    rw [hhK]
    exact bernExp_pos hq (fun x => (mul_pos (hF0 i x) (hG0 i x)).le) (x₀ := fun _ => false)
      (mul_pos (hF0 i _) (hG0 i _))
  have hg0 : ∀ i, 0 ≤ gK K i := fun i => by
    rw [hgK]
    exact bernExp_nonneg hq.isBias fun x => (hG0 i x).le
  refine ⟨hpos, ?_⟩
  choose V hV hV01 hcal using fun i => exists_isCalibrated hq (hF i) (hG i)
    (fun x => (hF0 i x).le) (fun x => (hG0 i x).le) (hgK i).symm (hhK i).symm (hpos i)
  obtain ⟨U, hU⟩ : ∃ U : Fin d → Cube N → ℝ, U = fun i x => F i x * gK K i / hK K i := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin d → Cube N → ℝ, T = fun i x => F i x * G i x / hK K i := ⟨_, rfl⟩
  have hcal' : ∀ i, IsCalibrated q (U i) (T i) (V i) := by
    subst hU hT
    exact hcal
  have hUm : ∀ i, Monotone (U i) := fun i x y hxy => by
    subst hU
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hF i hxy) (hg0 i))
      (hpos i).le
  have hU0 : ∀ i x, 0 ≤ U i x := fun i x => by
    subst hU
    exact div_nonneg (mul_nonneg (hF0 i x).le (hg0 i)) (hpos i).le
  have hTm : ∀ i, Monotone (T i) := fun i x y hxy => by
    subst hT
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hF i hxy) (hG i hxy) (hG0 i x).le (hF0 i y).le) (hpos i).le
  have hT0 : ∀ i x, 0 ≤ T i x := fun i x => by
    subst hT
    exact div_nonneg (mul_nonneg (hF0 i x).le (hG0 i x).le) (hpos i).le
  have hprodU : ∀ (A : Finset (Fin d)) x,
      ∏ i ∈ A, U i x = (∏ i ∈ A, gK K i / hK K i) * ∏ i ∈ A, F i x := fun A x => by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by
      subst hU
      ring
  have huK : ∀ A, uK K A = bernExp q (fun x => ∏ i ∈ A, U i x) := fun A => by
    rw [bernExp_congr q fun x => hprodU A x, bernExp_const_mul, uK, hblock, mul_comm]
    congr 1
    exact bernExp_congr q fun x => by rw [prod_empty, mul_one]
  have hDK : ∀ i A, i ∉ A → DK K i A = replacementCost q U T i A := fun i A hi => by
    have e : ∀ x, T i x * ∏ j ∈ A, U j x = ((∏ j ∈ A, gK K j / hK K j) / hK K i) *
        ((∏ j ∈ insert i A, F j x) * ∏ j ∈ {i}, G j x) := fun x => by
      rw [hprodU, prod_insert hi, prod_singleton]
      subst hT
      ring
    rw [replacementCost, ← huK, DK, hblock, bernExp_congr q e, bernExp_const_mul]
    ring
  have hRK : ∀ A, RK K A = replaceBound (replacementCost q U T) A :=
    fun A => replaceBound_congr hDK A
  refine ⟨momentOf q V, momentOf_mem_momentSetIn hq.isBias hV
    fun i x => ⟨(hV01 i x).1, (hV01 i x).2⟩, fun S S' => ?_⟩
  have h := factor_replacement_mul hq.isBias hUm hU0 hTm hT0 hV (fun i x => (hV01 i x).1)
    hcal' S.toFinset S'.toFinset
  simp only [← huK, ← hRK, ← momentOf_eq_bernExp_prod_toFinset] at h
  exact h

end PosetLaws.Undecidability
