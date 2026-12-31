/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.ApproxRecords
public import PosetLaws.Undecidability.Wildness.Loci

/-!
# Approximation of computable continuous functions by ratios

Statement 2 of the fixed-quadratic readers (`Approximation`), for the cap excess `D = capExcess f`
of an objective with reader data for the fixed table (`ReaderData.approximation`): one computable
map takes a name `cO` of `O` and codes `cr`, `cε` showing that `r, ε : O → (0, ∞)` are computable
continuous for it to an address `e` with `dom R_e = O` and `|R_e(y) - r(y)| < ε(y)` on `O` (GUIDE.md
§11.11).

At an active record `ρ = (a, b, p)` the two samples are bracketed by the charged bounds of the
reader data, so `R_e(y)` lies between `(p/b)² / κ_ρ` and `κ_ρ (p/b)²` for active records, with
`κ_ρ = 1 + C / R_{e,ρ} ≤ 1 + 1/b` (`ReaderData.capRatio_bracket`,
`one_add_div_readerHeight_le`). The address is `2i + 1` for an index `i`, computable from
`(cO, cr, cε)`, of the records with `b ≥ b₀ = max ⌈C⌉ ⌈1/ξ⌉` that approximate the ratio
(`Wildness/ApproxRecords`).
-/

@[expose] public section

open Set MvPolynomial Nat.Partrec Topology
open PosetLaws.Undecidability.FourPortPrice

namespace PosetLaws.Undecidability.Wildness

variable {T : Set (ℕ × Record)} {d : ℕ} {f : MvPolynomial (Cube (d + 15)) ℚ} {c ξ : ℚ} {C K : ℝ}
  {S : ℕ → Record → ℕ}

/-! ### The ratio between the bounds of the active records -/

/-- The square of the scale is at most the height: `b² ≤ R_{e,ρ}`. -/
theorem b_sq_le_readerHeight (S : ℕ → Record → ℕ) (e : ℕ) (ρ : Record) :
    ρ.b ^ 2 ≤ readerHeight S e ρ := by
  have hb : ρ.b ≤ addrScale e * ρ.b * (2 * S e ρ + 1) :=
    calc ρ.b = 1 * ρ.b * 1 := by ring
      _ ≤ addrScale e * ρ.b * (2 * S e ρ + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul Nat.one_le_two_pow le_rfl) (by omega)
  calc ρ.b ^ 2 ≤ ρ.b ^ 4 := Nat.pow_le_pow_right (by have := ρ.eight_le_b; omega) (by norm_num)
    _ ≤ readerHeight S e ρ := Nat.pow_le_pow_left hb 4

/-- **Lower bound at an active record** with `1/b ≤ ξ`: then `γ_ρ(y) / R_{e,ρ} ≤ ξ`, so
`D(2^l q_e(y)) ≥ c (N_e Λ_l)² (γ_ρ(y) / R_{e,ρ})^M`. -/
theorem ReaderData.le_capExcess_of_inv_le (hR : ReaderData T d f c ξ C K S) {e : ℕ} {y : ℝ}
    (hy : y ∈ Icc 0 1) (l : Fin 2) {ρ : Record} (hρ : (e, ρ) ∈ T) (hγ : 0 < ρ.ramp y)
    (hξ : (ρ.b : ℝ)⁻¹ ≤ ξ) :
    c * ((addrScale e * ρ.label l : ℕ) : ℝ) ^ 2 * (ρ.ramp y / readerHeight S e ρ) ^ priceExp ≤
      capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) := by
  have hb : (1 : ℝ) ≤ ρ.b := by exact_mod_cast (show 1 ≤ ρ.b by have := ρ.eight_le_b; omega)
  have hH : (ρ.b : ℝ) ≤ readerHeight S e ρ := by
    have h := b_sq_le_readerHeight S e ρ
    have h' : ρ.b ≤ ρ.b ^ 2 := Nat.le_self_pow (by norm_num) _
    exact_mod_cast h'.trans h
  have hle : ρ.ramp y / readerHeight S e ρ ≤ ξ :=
    calc ρ.ramp y / readerHeight S e ρ ≤ 1 / (ρ.b : ℝ) :=
          div_le_div₀ zero_le_one (tent_le_one _) (by positivity) hH
      _ = (ρ.b : ℝ)⁻¹ := one_div _
      _ ≤ ξ := hξ
  simpa only [min_eq_right hle] using hR.le_capExcess_of_active e hy l hρ hγ

/-- A ratio of two excesses is at most `κ (Lp/Lb)²` once the numerator is at most a charged
upper bound and the denominator at least a charged lower bound. -/
theorem capRatio_div_le_of_bounds {D₁ D₂ cc κ g Lb Lp : ℝ} (hLb : Lb ≠ 0) (hκ : 0 ≤ κ)
    (hD₁ : 0 < D₁) (h₂ : D₂ ≤ cc * κ * Lp ^ 2 * g) (h₁ : cc * Lb ^ 2 * g ≤ D₁) :
    D₂ / D₁ ≤ κ * (Lp / Lb) ^ 2 := by
  rw [div_le_iff₀ hD₁]
  have h3 : κ * (Lp / Lb) ^ 2 * (cc * Lb ^ 2 * g) = cc * κ * Lp ^ 2 * g := by
    field_simp
  have h4 : κ * (Lp / Lb) ^ 2 * (cc * Lb ^ 2 * g) ≤ κ * (Lp / Lb) ^ 2 * D₁ :=
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hκ (sq_nonneg _))
  linarith

/-- The reverse ratio bound: `(Lp/Lb)²/κ ≤ D₂/D₁` once `D₁` is at most a charged upper bound and
`D₂` at least a charged lower bound. -/
theorem capRatio_le_div_of_bounds {D₁ D₂ cc κ g Lb Lp : ℝ} (hLb : Lb ≠ 0) (hκ : 0 < κ)
    (hD₁ : 0 < D₁) (h₁ : D₁ ≤ cc * κ * Lb ^ 2 * g) (h₂ : cc * Lp ^ 2 * g ≤ D₂) :
    (Lp / Lb) ^ 2 / κ ≤ D₂ / D₁ := by
  rw [div_le_div_iff₀ hκ hD₁]
  have h3 : (Lp / Lb) ^ 2 * (cc * κ * Lb ^ 2 * g) = κ * (cc * Lp ^ 2 * g) := by
    field_simp
  have h4 : (Lp / Lb) ^ 2 * D₁ ≤ (Lp / Lb) ^ 2 * (cc * κ * Lb ^ 2 * g) :=
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
  have h5 : κ * (cc * Lp ^ 2 * g) ≤ κ * D₂ := mul_le_mul_of_nonneg_left h₂ hκ.le
  linarith

/-- **The ratio lies between the bounds of the active records**: on the domain, with `1/b ≤ ξ`
for the active records, `R_e(y) ≥ (p/b)² / κ_ρ` for some active `ρ` and `R_e(y) ≤ κ_ρ (p/b)²`
for some active `ρ`, where `κ_ρ = 1 + C / R_{e,ρ}`. -/
theorem ReaderData.capRatio_bracket (hR : ReaderData T d f c ξ C K S) {e : ℕ} {y : ℝ}
    (hy : y ∈ Icc 0 1) (hact : ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y)
    (hξ : ∀ ρ, (e, ρ) ∈ T → 0 < ρ.ramp y → (ρ.b : ℝ)⁻¹ ≤ ξ) :
    (∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y ∧
      ((ρ.p : ℝ) / ρ.b) ^ 2 / (1 + C / readerHeight S e ρ) ≤
        capRatio (capExcess f) (2 ^ (-(d + 2 : ℤ))) e y) ∧
    ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y ∧
      capRatio (capExcess f) (2 ^ (-(d + 2 : ℤ))) e y ≤
        (1 + C / readerHeight S e ρ) * ((ρ.p : ℝ) / ρ.b) ^ 2 := by
  have e0 : (2 : ℝ) ^ ((0 : Fin 2) : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y =
      sampleCap (2 ^ (-(d + 2 : ℤ))) e y := by simp
  have e1 : (2 : ℝ) ^ ((1 : Fin 2) : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y =
      2 * sampleCap (2 ^ (-(d + 2 : ℤ))) e y := by simp
  have hpos : ∀ l : Fin 2,
      0 < capExcess f (2 ^ (l : ℕ) * sampleCap (2 ^ (-(d + 2 : ℤ))) e y) :=
    fun l => (hR.capExcess_pos_iff_active e hy l).2 hact
  have hq0 : 0 < capExcess f (sampleCap (2 ^ (-(d + 2 : ℤ))) e y) := by
    rw [← e0]
    exact hpos 0
  have hA : addrScale e ≠ 0 := by unfold addrScale; positivity
  have hA' : (addrScale e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
  have hratio : ∀ ρ : Record,
      ((addrScale e * ρ.p : ℕ) : ℝ) / ((addrScale e * ρ.b : ℕ) : ℝ) = (ρ.p : ℝ) / ρ.b := by
    intro ρ
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hA']
  have hLb : ∀ ρ : Record, ((addrScale e * ρ.b : ℕ) : ℝ) ≠ 0 := by
    intro ρ
    have := ρ.eight_le_b
    exact Nat.cast_ne_zero.mpr (mul_ne_zero hA (by omega))
  have hκpos : ∀ ρ : Record, (0 : ℝ) < 1 + C / readerHeight S e ρ := by
    intro ρ
    have hC0 : 0 ≤ C := by linarith [hR.one_le_C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hC0 (Nat.cast_nonneg _))
  obtain ⟨ρ₁, hT₁, hγ₁, hup₁⟩ := hR.exists_active_capExcess_le hy 1 (hpos 1)
  obtain ⟨ρ₀, hT₀, hγ₀, hup₀⟩ := hR.exists_active_capExcess_le hy 0 (hpos 0)
  have hlow₁ := hR.le_capExcess_of_inv_le hy 0 hT₁ hγ₁ (hξ ρ₁ hT₁ hγ₁)
  have hlow₀ := hR.le_capExcess_of_inv_le hy 1 hT₀ hγ₀ (hξ ρ₀ hT₀ hγ₀)
  rw [e1, Record.label_one] at hup₁
  rw [e0, Record.label_zero] at hup₀
  rw [e0, Record.label_zero] at hlow₁
  rw [e1, Record.label_one] at hlow₀
  refine ⟨⟨ρ₀, hT₀, hγ₀, ?_⟩, ⟨ρ₁, hT₁, hγ₁, ?_⟩⟩
  · have key := capRatio_le_div_of_bounds (hLb ρ₀) (hκpos ρ₀) hq0 hup₀ hlow₀
    rw [hratio ρ₀] at key
    unfold capRatio
    exact key
  · have key := capRatio_div_le_of_bounds (hLb ρ₁) (hκpos ρ₁).le hq0 hup₁ hlow₁
    rw [hratio ρ₁] at key
    unfold capRatio
    exact key

/-- The factor `κ_ρ = 1 + C / R_{e,ρ}` is at most `1 + 1/b` when `C ≤ b`. -/
theorem one_add_div_readerHeight_le {C : ℝ} (S : ℕ → Record → ℕ) (e : ℕ) {ρ : Record}
    (hCb : C ≤ ρ.b) : 1 + C / readerHeight S e ρ ≤ 1 + 1 / (ρ.b : ℝ) := by
  have hb : (0 : ℝ) < ρ.b := by exact_mod_cast (show 0 < ρ.b by have := ρ.eight_le_b; omega)
  have hH : (ρ.b : ℝ) ^ 2 ≤ readerHeight S e ρ := by exact_mod_cast b_sq_le_readerHeight S e ρ
  refine (add_le_add_iff_left 1).2 ?_
  calc C / readerHeight S e ρ ≤ ρ.b / (ρ.b : ℝ) ^ 2 := div_le_div₀ hb.le hCb (by positivity) hH
    _ = 1 / ρ.b := by field_simp

section Approx

variable {cO cr cε : Code} {O : Set ℝ} {r ε : ℝ → ℝ}

/-- **The ratio at an address of approximating records is within `ε` of `r`**, once
`b₀ ≥ ⌈C⌉` and `b₀ ≥ ⌈1/ξ⌉`. -/
theorem ReaderData.abs_capRatio_sub_lt (hR : ReaderData T d f c ξ C K S)
    (hO : IsUnitOpenName cO O) (hr : IsComputableContinuousFor cO cr r)
    (hε : IsComputableContinuousFor cO cε ε) (hεpos : ∀ y ∈ O, 0 < ε y) {b₀ e : ℕ}
    (hTe : ∀ ρ, (e, ρ) ∈ T ↔ IsApproxRecord b₀ (cO, cr, cε) ρ) (hbC : ⌈C⌉₊ ≤ b₀)
    (hbξ : ⌈(ξ : ℝ)⁻¹⌉₊ ≤ b₀) {y : ℝ} (hy : y ∈ capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ))) e) :
    |capRatio (capExcess f) (2 ^ (-(d + 2 : ℤ))) e y - r y| < ε y := by
  have hξpos : (0 : ℝ) < ξ := by exact_mod_cast hR.xi_pos
  have hbound : ∀ ρ : Record, (e, ρ) ∈ T → C ≤ (ρ.b : ℝ) ∧ (ρ.b : ℝ)⁻¹ ≤ ξ := by
    intro ρ hρT
    obtain ⟨hb, -⟩ := (hTe ρ).1 hρT
    have hbC' : ⌈C⌉₊ ≤ ρ.b := hbC.trans hb
    have hbξ' : ⌈(ξ : ℝ)⁻¹⌉₊ ≤ ρ.b := hbξ.trans hb
    have hbpos : (0 : ℝ) < ρ.b := by
      have := ρ.eight_le_b
      exact_mod_cast (by omega : 0 < ρ.b)
    refine ⟨?_, ?_⟩
    · have h1 : (⌈C⌉₊ : ℝ) ≤ ρ.b := by exact_mod_cast hbC'
      exact (Nat.le_ceil C).trans h1
    · have h1 : (ξ : ℝ)⁻¹ ≤ (ρ.b : ℝ) := by
        have h2 : (⌈(ξ : ℝ)⁻¹⌉₊ : ℝ) ≤ ρ.b := by exact_mod_cast hbξ'
        exact (Nat.le_ceil _).trans h2
      exact (inv_le_comm₀ hξpos hbpos).1 h1
  rw [hR.capRatioDom_eq e] at hy
  obtain ⟨hy01, hyU⟩ := hy
  obtain ⟨I, hI, hyI⟩ := mem_iUnion₂.1 hyU
  obtain ⟨ρ₂, hρ₂T, rfl⟩ := hI
  have hact : ∃ ρ, (e, ρ) ∈ T ∧ 0 < ρ.ramp y :=
    ⟨ρ₂, hρ₂T, (Record.ramp_pos_iff ρ₂ y).2 hyI⟩
  obtain ⟨⟨ρ₀, hT₀, hγ₀, hlow⟩, ⟨ρ₁, hT₁, hγ₁, hup⟩⟩ :=
    hR.capRatio_bracket hy01 hact (fun ρ hρT _ => (hbound ρ hρT).2)
  have hyw0 : y ∈ Icc (ρ₀.unitWindow.1 : ℝ) ρ₀.unitWindow.2 :=
    Record.Icc_inter_ratIoo_window_subset ρ₀ ⟨hy01, (Record.ramp_pos_iff ρ₀ y).1 hγ₀⟩
  have hyw1 : y ∈ Icc (ρ₁.unitWindow.1 : ℝ) ρ₁.unitWindow.2 :=
    Record.Icc_inter_ratIoo_window_subset ρ₁ ⟨hy01, (Record.ramp_pos_iff ρ₁ y).1 hγ₁⟩
  obtain ⟨-, -, hB0⟩ := IsApproxRecord.bounds hO hr hε hεpos ((hTe ρ₀).1 hT₀) hyw0
  obtain ⟨-, hB1, -⟩ := IsApproxRecord.bounds hO hr hε hεpos ((hTe ρ₁).1 hT₁) hyw1
  have hκ0 : 1 + C / readerHeight S e ρ₀ ≤ 1 + 1 / (ρ₀.b : ℝ) :=
    one_add_div_readerHeight_le S e (hbound ρ₀ hT₀).1
  have hκ0pos : (0 : ℝ) < 1 + C / readerHeight S e ρ₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (by linarith [hR.one_le_C]) (Nat.cast_nonneg _))
  have hκ1 : 1 + C / readerHeight S e ρ₁ ≤ 1 + 1 / (ρ₁.b : ℝ) :=
    one_add_div_readerHeight_le S e (hbound ρ₁ hT₁).1
  have hdiv0 : ((ρ₀.p : ℝ) / ρ₀.b) ^ 2 / (1 + 1 / (ρ₀.b : ℝ)) ≤
      ((ρ₀.p : ℝ) / ρ₀.b) ^ 2 / (1 + C / readerHeight S e ρ₀) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hκ0pos hκ0
  have hLo : r y - ε y < capRatio (capExcess f) (2 ^ (-(d + 2 : ℤ))) e y :=
    lt_of_lt_of_le hB0 (hdiv0.trans hlow)
  have hmul : (1 + C / readerHeight S e ρ₁) *
      ((ρ₁.p : ℝ) / ρ₁.b) ^ 2 ≤ ((ρ₁.p : ℝ) / ρ₁.b) ^ 2 * (1 + 1 / (ρ₁.b : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hκ1 (sq_nonneg (((ρ₁.p : ℝ) / ρ₁.b)))
    linarith
  have hHi : capRatio (capExcess f) (2 ^ (-(d + 2 : ℤ))) e y < r y + ε y := by
    linarith
  refine abs_sub_lt_iff.2 ⟨?_, ?_⟩
  · linarith
  · linarith

end Approx

/-- **Statement 2 (approximation)**, for an objective with reader data for the fixed table: from a
name of `O` and codes computing `r, ε > 0` on `O`, an address `e` with `dom R_e = O` and
`|R_e - r| < ε` on `O` is computable. -/
theorem ReaderData.approximation (hR : ReaderData fixedTable d f c ξ C K S) :
    Approximation (capExcess f) (2 ^ (-(d + 2 : ℤ))) := by
  set b₀ := max ⌈C⌉₊ ⌈(ξ : ℝ)⁻¹⌉₊
  obtain ⟨k, hk, hke⟩ := Code.exists_computable_eval_dom_iff
    (p := fun (x : Code × Code × Code) ρ => IsApproxRecord b₀ x ρ) (rePred_isApproxRecord b₀)
  have hT : ∀ x ρ, (2 * Encodable.encode (k x) + 1, ρ) ∈ fixedTable ↔ IsApproxRecord b₀ x ρ := by
    intro x ρ
    rw [mem_fixedTable_odd, mem_recordsOf, phi, Denumerable.ofNat_encode, hke]
  refine ⟨fun x => 2 * Encodable.encode (k x) + 1,
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
      (Primrec.const 1)).to_comp.comp hk, ?_⟩
  intro cO cr cε O r ε hO hrpos hεpos hr hε
  have hdom : capRatioDom (capExcess f) (2 ^ (-(d + 2 : ℤ)))
      (2 * Encodable.encode (k (cO, cr, cε)) + 1) = O := by
    rw [hR.capRatioDom_eq, ← union_isApproxRecord_eq hO hr hε hrpos hεpos b₀]
    simp only [hT]
  refine ⟨hdom, fun y hy => ?_⟩
  exact hR.abs_capRatio_sub_lt hO hr hε hεpos (hT (cO, cr, cε)) (le_max_left _ _)
    (le_max_right _ _) (hdom.symm ▸ hy)

end PosetLaws.Undecidability.Wildness
