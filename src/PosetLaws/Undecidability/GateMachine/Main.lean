/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Range
public import PosetLaws.Undecidability.GateMachine.Realization
public import PosetLaws.Undecidability.GateMachine.Rounding

/-!
# The display gate machine

The theorem `gateMachine` (GUIDE.md §11.4). The constants `C`, `x₀` depend on the sizes of the
program and on `d`, but not on the coefficients of the affine constraints. For every admissible
dimension `d`, a layout whose centers form a display system (`exists_layout`) gives the readings
`ℓ_w = 2^d μ(S_w)` of the user slots and the residual forms `machineForms G L`. Then:

* the affine forms are in the list and are the only forms with a nonzero slope
  (`GateMachine.Residuals`);
* range and products follow from the tag constraints and the gates (`GateMachine.Range`), with
  `C ≥ K`, the gate constant;
* rounding: for `0 < x ≤ x₀ ≤ 1/16` and `η ≤ x^51201 ≤ 1/8`, the readings of each register
  (exposure chain, register slots, monomials and register display) satisfy the hypotheses of
  `exists_register_rounding` with the constant `max K C_disp 1` (`exists_nat_reg_le`);
* exact realization (`exists_realization`).
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset PosetLaws.Laws

section Machine

variable {V : Type*} [Fintype V] {k d hd gd : ℕ} (G : GateProgram V k)
  (L : Layout V k d hd gd G.prods.length)

/-- **Products** of the user program hold within `K η`. -/
theorem IsGateBound.abs_prod_le {K : ℝ} (hK : IsGateBound d K) (t : ℝ) {μ : Cube (d + 12) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12)))) {p : V × V × V} (hp : p ∈ G.prods) :
    |reading d (L.S p.2.2) μ - reading d (L.S p.1) μ * reading d (L.S p.2.1) μ| ≤
      K * resMax (machineForms G L) t μ := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hp
  exact hK.abs_extProd_le G L t hμ (.inl ⟨u, hu⟩)

/-- **Rounding of a register** in the machine: for a constant `K ≥ 1` above the gate constant
`Kg` and the display constant `Cd`, the readings of register `i` satisfy the hypotheses of the
rounding bound `IsRoundingBound K C x₀`. -/
theorem exists_nat_reg_le {Kg Cd K C x₀ : ℝ} (hKg : IsGateBound d Kg) (hCd : IsDisplayBound d Cd)
    (hK1 : 1 ≤ K) (hKgK : Kg ≤ K) (hCdK : Cd ≤ K) (hR : IsRoundingBound K C x₀)
    (hx₀ : x₀ ≤ 1 / 16) (t : ℝ) {μ : Cube (d + 12) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12))))
    (hx : 0 < reading d (L.S G.scale) μ) (hxx₀ : reading d (L.S G.scale) μ ≤ x₀)
    (hη : resMax (machineForms G L) t μ ≤ reading d (L.S G.scale) μ ^ 51201) (i : Fin k) :
    ∃ n : ℕ, |reading d (L.S (G.reg i)) μ - reading d (L.S G.scale) μ * n| ≤
      C * reading d (L.S G.scale) μ ^ 26 := by
  set η := resMax (machineForms G L) t μ with hηdef
  have hsum : ∑ y, μ y = 1 := sum_eq_one_of_mem_closure hμ
  have hη0 : 0 ≤ η := resMax_nonneg _ _ _
  -- the three error constants are at most `K`
  have hηK : η ≤ K * η := le_mul_of_one_le_left hη0 hK1
  have hKgη : Kg * η ≤ K * η := mul_le_mul_of_nonneg_right hKgK hη0
  have hCdη : Cd * η ≤ K * η := mul_le_mul_of_nonneg_right hCdK hη0
  have hη18 : η ≤ 1 / 8 := by
    have h1 : reading d (L.S G.scale) μ ^ 51201 ≤ reading d (L.S G.scale) μ :=
      pow_le_of_le_one hx.le (by linarith) (by norm_num)
    linarith
  obtain ⟨ν, hν, hνy⟩ := hCd.exists_reg G L t hμ hη18 i
  have hrange : ∀ s : ExtSlot V k, 0 ≤ reading d (evSet (L.slotEv s)) μ ∧
      reading d (evSet (L.slotEv s)) μ ≤ 2 := fun s => by
    have h := reading_slotEv_mem G L t hμ s
    constructor <;> linarith [h.1, h.2]
  -- the gates: the exposure chain, the slot product and the monomial chains
  have hprod := fun g => (hKg.abs_extProd_le G L t hμ g).trans hKgη
  have hsq : ∀ r < 9, |reading d (evSet (L.slotEv (ExtSlot.eps G.scale (r + 1)))) μ -
      reading d (evSet (L.slotEv (ExtSlot.eps G.scale r))) μ ^ 2| ≤ K * η := fun r hr => by
    rw [sq]
    exact hprod (.inr (.inl ⟨r, hr⟩))
  -- the affine relations of the register slots, the atoms and the total mass
  have hgv := (abs_reg_g_le G L t hsum i).trans hηK
  have hpx := (abs_reg_p_le G L t hsum i).trans hηK
  have htot : |∑ y, reading d (evSet (L.regCenter i, {y})) μ - 1| ≤ K * η := by
    rw [sum_reading_evSet_singleton]
    exact (abs_tag_le G L t hsum (L.regCenter i)).trans hηK
  exact hR (reading d (L.S G.scale) μ) (reading d (L.S (G.reg i)) μ)
    (reading d (evSet (L.slotEv (ExtSlot.reg i 0))) μ)
    (reading d (evSet (L.slotEv (ExtSlot.reg i 1))) μ)
    (reading d (evSet (L.slotEv (ExtSlot.reg i 2))) μ) η
    (fun r => reading d (evSet (L.slotEv (ExtSlot.eps G.scale r))) μ)
    (fun a j => reading d (evSet (L.slotEv (ExtSlot.mono i a j))) μ)
    (fun y => reading d (evSet (L.regCenter i, {y})) μ) ν hν hx hxx₀ hη0 hη
    (hrange (ExtSlot.user (G.reg i))).1 (hrange (ExtSlot.user (G.reg i))).2
    (hrange (ExtSlot.reg i 0)).1 (hrange (ExtSlot.reg i 0)).2
    (hrange (ExtSlot.reg i 1)).1 (hrange (ExtSlot.reg i 1)).2
    (fun r _ => hrange (ExtSlot.eps G.scale r)) (fun r _ j _ => hrange (ExtSlot.mono i r j))
    rfl hsq hgv hpx (hprod (.inr (.inr (i, .inl ()))))
    (fun r hr => hprod (.inr (.inr (i, .inr (.inl ⟨r, hr⟩)))))
    (fun r hr j hj => hprod (.inr (.inr (i, .inr (.inr (⟨r, by omega⟩, ⟨j, hj⟩))))))
    (fun y => (abs_atom_le G L t hsum i y).trans hηK) htot fun y => (hνy y).trans hCdη

end Machine

end PosetLaws.Undecidability.GateMachine

namespace PosetLaws.Undecidability

open GateMachine

/-- **The display gate machine.** For all sizes `(|V|, |P|, k)`, `k ≥ 1`, and every
admissible dimension `d` for `L = displayCount |V| |P| k`, there are constants `C ≥ 1` and
`0 < x₀ ≤ 1/16` such that every gate program with these sizes has readings `ℓ_w = 2^d μ(S_w)` on
`B_{d+12}` and a list `R` of residual forms with:
* `R` contains the residual form of each affine constraint, and every other form of `R` has slope
  `0` (`t` occurs in no other form);
* (1) range and products: on `U(B_{d+12})` and for every real `t`, `0 ≤ ℓ_w ≤ 1 + 2^d η` and
  `|ℓ_c - ℓ_a ℓ_b| ≤ C η` for each product `(a, b, c)`, with `η = resMax R t μ`;
* (2) rounding: if `μ ∈ U(B_{d+12})`, `0 < x = ℓ_x(μ) ≤ x₀` and `η ≤ x^51201`, then there are
  natural `n̂ᵢ` with `|ℓ_{vᵢ}(μ) - x n̂ᵢ| ≤ C x^26`;
* (3) exact realization: every realizable point at `t` is read exactly by a law of
  `F(B_{d+12})` with all residuals zero at `t` and top mass `2^(-d)`. -/
theorem gateMachine {nV nP k d : ℕ} (hk : 1 ≤ k) (hd : AdmissibleDim d (displayCount nV nP k)) :
    ∃ C x₀ : ℝ, 1 ≤ C ∧ 0 < x₀ ∧ x₀ ≤ 1 / 16 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : GateProgram V k),
        Fintype.card V = nV → G.prods.length = nP →
        ∃ (S : V → Finset (Cube (d + 12))) (R : List (ResForm (d + 12))),
          (∀ a ∈ G.affs, affForm d S a ∈ R) ∧
          (∀ ρ ∈ R, ρ.slope ≠ 0 → ∃ a ∈ G.affs, ρ = affForm d S a) ∧
          (∀ (t : ℝ), ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))),
            (∀ v, 0 ≤ reading d (S v) μ ∧ reading d (S v) μ ≤ 1 + 2 ^ d * resMax R t μ) ∧
            ∀ p ∈ G.prods, |reading d (S p.2.2) μ - reading d (S p.1) μ * reading d (S p.2.1) μ|
              ≤ C * resMax R t μ) ∧
          (∀ (t : ℝ), ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))),
            0 < reading d (S G.scale) μ → reading d (S G.scale) μ ≤ x₀ →
            resMax R t μ ≤ reading d (S G.scale) μ ^ 51201 →
            ∃ n : Fin k → ℕ, ∀ i, |reading d (S (G.reg i)) μ - reading d (S G.scale) μ * n i| ≤
              C * reading d (S G.scale) μ ^ 26) ∧
          ∀ (t : ℝ) (w : V → ℝ), G.Realizable t w →
            ∃ μ ∈ finiteImageLaws (Cube (d + 12)), (∀ v, reading d (S v) μ = w v) ∧
              (∀ ρ ∈ R, ρ.eval t μ = 0) ∧ μ ⊤ = (2 ^ d)⁻¹ := by
  obtain ⟨Cd, -, hCd⟩ := exists_isDisplayBound d
  obtain ⟨Kg, -, hKg⟩ := exists_isGateBound d
  obtain ⟨C₄, x₀, -, hx₀, hx₀16, hR⟩ := exists_register_rounding (max (max Kg Cd) 1)
  refine ⟨max (max C₄ Kg) 1, x₀, le_max_right _ _, hx₀, hx₀16, fun V _ _ G hV hP => ?_⟩
  subst hV hP
  have : NeZero k := ⟨by omega⟩
  obtain ⟨L, hL⟩ := exists_layout V k d G.prods.length hd
  refine ⟨L.S, machineForms G L, fun a ha => affForm_mem_machineForms G L ha,
    fun ρ hρ hs => exists_eq_affForm_of_slope_ne_zero G L hρ hs,
    fun t μ hμ => ⟨fun v => reading_S_mem G L t hμ v, fun p hp => ?_⟩,
    fun t μ hμ hx hxx₀ hη => ?_, fun t w hw => exists_realization hL hw⟩
  · exact (hKg.abs_prod_le G L t hμ hp).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (resMax_nonneg _ _ _))
  · choose n hn using exists_nat_reg_le G L hKg hCd (le_max_right _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) hR
      hx₀16 t hμ hx hxx₀ hη
    exact ⟨n, fun i => (hn i).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (pow_nonneg hx.le 26))⟩

end PosetLaws.Undecidability
