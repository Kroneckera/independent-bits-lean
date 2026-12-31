/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.FourteenUnknowns.Basic
public import Mrdp.Jones.UniversalPair.System

/-!
# The universal pair with fourteen unknowns: the conditions represent the set

For a `Mrdp.Jones.UniversalPair.Setup` (a representation `P(x, z₁, …, z_ν)` of degree at most `4`)
whose `z` exceeds `4 (|P_α| + 1)` for every `α`, this file proves that `P(x, z) = 0` has a solution
in natural numbers if and only if the four conditions `Mrdp.Jones.FourteenUnknowns.Holds` hold for
some natural unknowns with `ε, λ, h, s, w, φ, i, j` positive
(`Mrdp.Jones.FourteenUnknowns.exists_eval_eq_zero_iff_exists_holds`).

* Sufficiency. The stacked inequality gives (D8) and (B3), so the code unknowns satisfy the size
  conditions of §5 and complete to a solution of the code part
  (`Mrdp.Jones.UniversalPair.Setup.Sizes.codePart_fill`). The Pell part gives `N² ∣ C(2R, R)` and
  `b` a power of `2` (`Mrdp.Jones.PellVars.Admissible.sq_dvd`), Lemma 2.26 gives `Q = B^{B₁}`
  (`Mrdp.Jones.eq_pow_of_pell_data`), whence a solution of `P = 0` by the code part
  (`Mrdp.Jones.UniversalPair.Setup.exists_eval_eq_zero_iff`).
* Necessity. The intended solution of the code part satisfies (D8) with room to spare
  (`Mrdp.Jones.FourteenUnknowns.four_mul_codeTerms_lt`, which needs the larger `z`), and the
  necessity halves of the same lemmas give the other unknowns.
-/

@[expose] public section

open Finset

namespace Mrdp.Jones.FourteenUnknowns

open UniversalPair

/-! ### The code unknowns as a candidate of §5 -/

/-- The candidate of §5 determined by the code unknowns `ε, λ, g, t, m` of `v`: `B`, `c`, `l`, `e`
are computed by (D2), (D6), (D9), (D10); the other fields are `0`. -/
def Vars.codeSol (d : Setup) (v : Vars ℕ) : Sol :=
  let B := 2 * (v.ε + v.x) ^ 4 * (2 * d.z) ^ (d.B₁ + 1)
  { B := B, C₁ := 0, D := 0, D₁ := 0, E := 0, F := 0, G := 0, H := 0, I := 0, K := 0, M := 0,
    N := 0, P := 0, R := 0, S := 0, T := 0, U := 0, Y := 0,
    c := 1 + v.x * B + v.g, e := d.y + v.m * (B - 2 * d.z), g := v.g, h := 0, i := 0, j := 0,
    l := d.u + v.t * (B - 2 * d.z), m := v.m, o := 0, s := 0, t := v.t, w := 0, α := 0,
    Δ := 0, γ := 0, lam := v.lam, φ := 0, ε := v.ε }

/-- **The code quantities are those of §5.** If a candidate `w₁` of §5 satisfies (D1), (D2), (D6),
(D9), (D10) and (D16)–(D18) with the code unknowns of `v`, then the quantities `b, B, Q, c, l, e,
S, T, N, R` and the left side `X₁` of (D8) of `v` are the casts of those of `w₁`. -/
theorem Vars.cast_code {d : Setup} {v : Vars ℕ} {w₁ : Sol} (hpos : 0 < v.ε) (hε : w₁.ε = v.ε)
    (hlam : w₁.lam = v.lam) (hg : w₁.g = v.g)
    (hD2 : w₁.B = 2 * w₁.b v.x ^ 4 * (2 * d.z) ^ (d.B₁ + 1))
    (hD6 : w₁.c = 1 + v.x * w₁.B + w₁.g)
    (hD9 : (w₁.l : ℤ) = d.u + v.t * ((w₁.B : ℤ) - 2 * d.z))
    (hD10 : (w₁.e : ℤ) = d.y + v.m * ((w₁.B : ℤ) - 2 * d.z)) :
    (v.map ((↑) : ℕ → ℤ)).b = (w₁.b v.x : ℤ) ∧ (v.map ((↑) : ℕ → ℤ)).B d = w₁.B ∧
      (v.map ((↑) : ℕ → ℤ)).Q d = w₁.Q ∧ (v.map ((↑) : ℕ → ℤ)).c d = w₁.c ∧
      (v.map ((↑) : ℕ → ℤ)).l d = w₁.l ∧ (v.map ((↑) : ℕ → ℤ)).e d = w₁.e ∧
      (v.map ((↑) : ℕ → ℤ)).X₁ d =
        ((w₁.e + 2 * d.z * w₁.b v.x * w₁.l + 2 * d.z * w₁.B * w₁.c ^ 4 : ℕ) : ℤ) := by
  have hB : 4 * d.z ≤ w₁.B := (le_of_D2 d.two_le_z (by rw [Sol.b, hε]; omega)
    (by have := d.twentyfive_le_B₁; omega) hD2).2.1
  have hB1 : 1 ≤ w₁.B := by have := d.two_le_z; omega
  have cb : (v.map ((↑) : ℕ → ℤ)).b = (w₁.b v.x : ℤ) := by simp [Vars.b, Sol.b, hε]
  have cB : (v.map ((↑) : ℕ → ℤ)).B d = w₁.B := by rw [Vars.B, cb, hD2]; push_cast; ring
  have cQ : (v.map ((↑) : ℕ → ℤ)).Q d = w₁.Q := by
    rw [Vars.Q, cB, Sol.Q, hlam]; push_cast [Nat.cast_sub hB1]; simp
  have cc : (v.map ((↑) : ℕ → ℤ)).c d = w₁.c := by rw [Vars.c, cB, hD6, hg]; push_cast; simp
  have cl : (v.map ((↑) : ℕ → ℤ)).l d = w₁.l := by rw [Vars.l, cB, hD9]; simp
  have ce : (v.map ((↑) : ℕ → ℤ)).e d = w₁.e := by rw [Vars.e, cB, hD10]; simp
  refine ⟨cb, cB, cQ, cc, cl, ce, ?_⟩
  rw [Vars.X₁, ce, cb, cl, cB, cc]
  push_cast
  ring

/-- The rest of the code quantities: under the code part (D1)–(D18), `S, T, N, R` of `v` are the
casts of those of `w₁`. -/
theorem Vars.cast_code_SR {d : Setup} {v : Vars ℕ} {w₁ : Sol} (h : d.CodePart v.x w₁)
    (hε : w₁.ε = v.ε) (hlam : w₁.lam = v.lam) (hg : w₁.g = v.g)
    (hD9 : (w₁.l : ℤ) = d.u + v.t * ((w₁.B : ℤ) - 2 * d.z))
    (hD10 : (w₁.e : ℤ) = d.y + v.m * ((w₁.B : ℤ) - 2 * d.z)) :
    (v.map ((↑) : ℕ → ℤ)).S d = w₁.S ∧ (v.map ((↑) : ℕ → ℤ)).T d = w₁.T ∧
      (v.map ((↑) : ℕ → ℤ)).N d = w₁.N ∧ (v.map ((↑) : ℕ → ℤ)).R d = w₁.R := by
  obtain ⟨-, cB, cQ, cc, cl, ce, -⟩ :=
    Vars.cast_code (hε ▸ h.1) hε hlam hg h.2.2.1 h.2.2.2.1 hD9 hD10
  have cb : (v.map ((↑) : ℕ → ℤ)).b = (w₁.b v.x : ℤ) := by simp [Vars.b, Sol.b, hε]
  have cN₂ : (v.map ((↑) : ℕ → ℤ)).N₂ d = (d.N₂ w₁ : ℤ) := by
    rw [Vars.N₂, cQ, Setup.N₂]; push_cast; ring
  have cN₃ : (v.map ((↑) : ℕ → ℤ)).N₃ d = (w₁.N₃ : ℤ) := by
    rw [Vars.N₃, cQ, Sol.N₃]; push_cast; ring
  have cS : (v.map ((↑) : ℕ → ℤ)).S d = w₁.S := by
    rw [h.2.2.2.2.2.2.2.1, Vars.S, Vars.S₂, Vars.S₃, Vars.D₀, cl, ce, cQ, cc, cB, cN₂, Setup.S₃,
      Setup.D₀, Sol.S₂, hg, hlam]
    push_cast
    simp only [Vars.map_g, Vars.map_lam]
  have cT : (v.map ((↑) : ℕ → ℤ)).T d = w₁.T := by
    rw [h.2.2.2.2.2.2.2.2.1, Vars.T, Vars.M₁, Vars.T₂, Vars.T₃, cl, cQ, cb, cB, cN₂, Setup.T₂,
      Sol.M₁, Sol.T₃, hlam]
    simp
  have cN : (v.map ((↑) : ℕ → ℤ)).N d = w₁.N := by
    rw [Vars.N, cQ, cN₂, cN₃, h.N_eq]
    push_cast
    ring
  refine ⟨cS, cT, cN, ?_⟩
  rw [Vars.R, cS, cT, cN, h.2.2.2.2.2.2.2.2.2.2]

/-- The code unknowns of `v` satisfy (D2), (D6), (D9), (D10) for `v.codeSol d` (for `ε ≥ 1`, so
that `B ≥ 2z`). -/
theorem Vars.codeSol_spec (d : Setup) {v : Vars ℕ} (hε : 0 < v.ε) :
    (v.codeSol d).B = 2 * (v.codeSol d).b v.x ^ 4 * (2 * d.z) ^ (d.B₁ + 1) ∧
      (v.codeSol d).c = 1 + v.x * (v.codeSol d).B + (v.codeSol d).g ∧
      ((v.codeSol d).l : ℤ) = d.u + v.t * (((v.codeSol d).B : ℤ) - 2 * d.z) ∧
      ((v.codeSol d).e : ℤ) = d.y + v.m * (((v.codeSol d).B : ℤ) - 2 * d.z) := by
  have hB : 2 * d.z ≤ (v.codeSol d).B := by
    have := (le_of_D2 d.two_le_z (b := v.ε + v.x) (K := d.B₁) (by omega)
      (by have := d.twentyfive_le_B₁; omega) rfl).2.1
    change 2 * d.z ≤ 2 * (v.ε + v.x) ^ 4 * (2 * d.z) ^ (d.B₁ + 1)
    omega
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change ((d.u + v.t * ((v.codeSol d).B - 2 * d.z) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub hB]
    ring
  · change ((d.y + v.m * ((v.codeSol d).B - 2 * d.z) : ℕ) : ℤ) = _
    push_cast [Nat.cast_sub hB]
    ring

/-! ### The arguments of the Pell part as natural numbers -/

/-- If `R`, `N`, `b` of `v` are the casts of natural `R, N, b` and `C₁` satisfies (D5), then the
arguments of the Pell part of `v` are the casts of the natural ones. -/
theorem Vars.pell_eq_cast {d : Setup} {v : Vars ℕ} {R N b C₁ : ℕ}
    (hR : (v.map ((↑) : ℕ → ℤ)).R d = R) (hN : (v.map ((↑) : ℕ → ℤ)).N d = N)
    (hb : (v.map ((↑) : ℕ → ℤ)).b = b) {p : PellVars ℕ}
    (hp : p = ⟨R, N, b, v.h, v.i, v.j, v.s, v.w, C₁ + v.φ⟩)
    (hC₁ : (C₁ : ℤ) = d.B₁ + v.Δ * ((p.A : ℤ) - 1)) :
    (v.map ((↑) : ℕ → ℤ)).pell d = p.cast ∧ (v.map ((↑) : ℕ → ℤ)).A d = p.A ∧
      (v.map ((↑) : ℕ → ℤ)).C₁ d = C₁ := by
  have h₀ : (v.map ((↑) : ℕ → ℤ)).pell₀ d = { p.cast with φ := (v.φ : ℤ) } := by
    ext <;> simp [pell₀, hR, hN, hb, hp]
  have hA : (v.map ((↑) : ℕ → ℤ)).A d = p.A := by
    rw [Vars.A, h₀, ← PellVars.cast_A]
    rfl
  have hC : (v.map ((↑) : ℕ → ℤ)).C₁ d = C₁ := by
    rw [Vars.C₁, hA, hC₁, map_Δ]
  refine ⟨?_, hA, hC⟩
  rw [Vars.pell, h₀, hC, hp]
  ext <;> simp

/-- For positive unknowns and `R, N, b` in the range of Lemma 2.25 there is a natural `C₁` with
(D5), so that the arguments of the Pell part are the casts of admissible natural ones. -/
theorem Vars.exists_pell_eq_cast {d : Setup} {v : Vars ℕ} {R N b : ℕ}
    (hR : (v.map ((↑) : ℕ → ℤ)).R d = R) (hN : (v.map ((↑) : ℕ → ℤ)).N d = N)
    (hb : (v.map ((↑) : ℕ → ℤ)).b = b) (hv : v.Pos) (h8R : 8 ≤ R) (h8N : 8 ≤ N) (hbR : b ≤ R)
    (hbN : b ≤ N) :
    ∃ (p : PellVars ℕ) (C₁ : ℕ), (p.R = R ∧ p.N = N ∧ p.b = b ∧ p.φ = C₁ + v.φ) ∧ p.Admissible ∧
      (C₁ : ℤ) = d.B₁ + v.Δ * ((p.A : ℤ) - 1) ∧ (v.map ((↑) : ℕ → ℤ)).pell d = p.cast ∧
      (v.map ((↑) : ℕ → ℤ)).A d = p.A ∧ (v.map ((↑) : ℕ → ℤ)).C₁ d = C₁ := by
  obtain ⟨-, -, hh, hs, hw, hφ, hi, hj⟩ := hv
  -- `A` does not depend on the summand `φ` of `C`
  obtain ⟨A, hA⟩ : ∃ A, A = (⟨R, N, b, v.h, v.i, v.j, v.s, v.w, 0⟩ : PellVars ℕ).A := ⟨_, rfl⟩
  let p : PellVars ℕ := ⟨R, N, b, v.h, v.i, v.j, v.s, v.w, d.B₁ + v.Δ * (A - 1) + v.φ⟩
  have hp : p.Admissible := ⟨h8R, h8N, hbR, hbN, hh, hi, hj, hs, hw, Nat.add_pos_right _ hφ⟩
  have hA' : A = p.A := hA
  have hD5 : ((d.B₁ + v.Δ * (A - 1) : ℕ) : ℤ) = d.B₁ + v.Δ * ((p.A : ℤ) - 1) := by
    rw [hA']
    push_cast [Nat.cast_sub hp.one_lt_A.le]
    rfl
  exact ⟨p, _, ⟨rfl, rfl, rfl, rfl⟩, hp, hD5, Vars.pell_eq_cast hR hN hb rfl hD5⟩

/-! ### Slack in (D8) for the intended solution -/

/-- Arithmetic core of `four_mul_codeTerms_lt`: from `E < T Q`, `4 T + 1 ≤ 5 z`, `4 < z` and
`X₁ + X₂ < Q` one gets `4 (E + X₁ + X₂) < 3 (2 z Q)`. -/
private theorem four_mul_aux {E X₁ X₂ Q z T : ℕ} (hz : 4 < z) (hT : 4 * T + 1 ≤ 5 * z)
    (hE : E < T * Q) (hX : X₁ + X₂ < Q) : 4 * (E + X₁ + X₂) < 3 * (2 * z * Q) := by
  have h1 : 4 * (T * Q) + Q ≤ 5 * (z * Q) := by
    calc 4 * (T * Q) + Q = (4 * T + 1) * Q := by ring
      _ ≤ 5 * z * Q := Nat.mul_le_mul hT le_rfl
      _ = 5 * (z * Q) := by ring
  have h2 : 3 * Q ≤ z * Q := Nat.mul_le_mul (by omega) le_rfl
  rw [show 3 * (2 * z * Q) = 6 * (z * Q) by ring]
  omega

/-- **(D8) with room to spare**: if `4 (|P_α| + 1) < z` for every `α`, then
the intended values of §5 satisfy `4 (e + 2zbl + 2zBc⁴) < 3 · 2zQ` with `Q = B ^ B₁`. -/
theorem four_mul_codeTerms_lt {d : Setup}
    (hz : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)), 4 * (|d.Pc α| + 1) < d.z)
    {B b x : ℕ} (hb : 0 < b) (hB : B = 2 * b ^ 4 * (2 * d.z) ^ (d.B₁ + 1)) (f : Fin d.ν → ℕ)
    (hx : x < b) (hf : ∀ k, f k < b) :
    4 * (d.eSum B + 2 * d.z * b * d.lSum B + 2 * d.z * B * (1 + x * B + d.gSum B f) ^ 4) <
      3 * (2 * d.z * B ^ d.B₁) := by
  have hz2 := d.two_le_z
  have hB₁ := d.twentyfive_le_B₁
  obtain ⟨-, hB4, -⟩ := le_of_D2 hz2 hb (show 1 ≤ d.B₁ by omega) hB
  have hz4 : 4 < d.z := by
    have hα : (Pi.single 0 4 : Fin (d.ν + 2) → ℕ) ∈ (univ.piAntidiag 4 : Finset _) := by
      simp [Finset.mem_piAntidiag]
    have h := hz _ hα
    have := abs_nonneg (d.Pc (Pi.single 0 4))
    have h' : (4 : ℤ) < d.z := by linarith
    exact_mod_cast h'
  have hdig : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)),
      d.digit α ≤ (5 * d.z - 1) / 4 - 1 := by
    intro α hα
    have h1 := hz α hα
    have hc := d.digit_cast hα
    have hl := le_abs_self (d.Pc α)
    have h4 : (4 * ((d.digit α : ℤ) + 1) + 1 ≤ 5 * (d.z : ℤ)) := by
      rw [hc]; linarith
    have h5 : 4 * (d.digit α + 1) + 1 ≤ 5 * d.z := by exact_mod_cast h4
    omega
  have hB1 : 1 ≤ B := by omega
  have htB : (5 * d.z - 1) / 4 - 1 ≤ B - 1 := by omega
  have hE := Setup.eSum_lt_of_digit_le (d := d) hB1 htB hdig
  have hC := Setup.code_terms_lt (d := d) hb hB f hx hf
  have hT : (5 * d.z - 1) / 4 - 1 + 1 = (5 * d.z - 1) / 4 := by omega
  rw [hT] at hE
  exact four_mul_aux hz4 (by omega) hE hC

/-! ### The two directions -/

/-- **Sufficiency**: positive unknowns satisfying the four conditions give a solution of `P = 0`. -/
theorem exists_eval_eq_zero_of_holds {d : Setup} {v : Vars ℕ} (hv : v.Pos)
    (h : Holds d (v.map ((↑) : ℕ → ℤ))) :
    ∃ f : Fin d.ν → ℕ, MvPolynomial.eval (Fin.cons (v.x : ℤ) fun i => (f i : ℤ)) d.P = 0 := by
  obtain ⟨hsq₁, hsq₂, hdvd, hgap⟩ := h
  obtain ⟨hε, hlam, hh, hs, hw, hφ, hi, hj⟩ := hv
  obtain ⟨hD2, hD6, hD9, hD10⟩ := Vars.codeSol_spec d hε
  obtain ⟨cb, cB, cQ, -, -, -, cX⟩ :=
    Vars.cast_code (d := d) (w₁ := v.codeSol d) hε rfl rfl rfl hD2 hD6 hD9 hD10
  -- the stacked inequality gives (D8) and (B3)
  have hZ : (0 : ℤ) < 2 * d.z * (v.map ((↑) : ℕ → ℤ)).Q d := by
    have h1 : (2 : ℤ) ≤ d.z := by exact_mod_cast d.two_le_z
    have h2 : (0 : ℤ) < (v.codeSol d).Q := by exact_mod_cast Nat.add_pos_left one_pos _
    rw [cQ]
    positivity
  obtain ⟨hD8, hB3⟩ := PellVars.lt_and_lt_of_gap_pos hZ (by rw [cX]; positivity) hgap
  rw [cX, cQ] at hD8
  have hsizes : d.Sizes v.x (v.codeSol d) := ⟨hε, hlam, hD2, hD6, by exact_mod_cast hD8⟩
  have hcp : d.CodePart v.x (d.fill v.x (v.codeSol d)) := hsizes.codePart_fill hD9 hD10
  obtain ⟨-, -, cN, cR⟩ := Vars.cast_code_SR (v := v) hcp rfl rfl rfl hD9 hD10
  obtain ⟨h8R, h8N, hbR, hbN, -, h3, h3B, hBQ, hQN, hNR⟩ := hcp.pell_bounds
  -- the arguments of the Pell part as natural numbers
  obtain ⟨p, C₁, ⟨hR, hN, hb, hφC⟩, hp, hD5, cp, cA, cC₁⟩ :=
    Vars.exists_pell_eq_cast cR cN cb ⟨hε, hlam, hh, hs, hw, hφ, hi, hj⟩ h8R h8N hbR hbN
  rw [cp] at hsq₂ hdvd hB3
  obtain ⟨hB13, hFHC⟩ := p.cast.divisor_dvd_dividend_iff.1 hdvd
  obtain ⟨hE4, hsq₀⟩ := (Int.isSquare_sub_sq_mul_iff _ _).1 hsq₁
  rw [cp] at hsq₀
  have hB14 := hp.yn_eq hsq₂ hFHC
  obtain ⟨hNdvd, hb2⟩ := hp.sq_dvd hsq₀ hB3 hB13 hB14
  -- Lemma 2.26
  have hD4 : ((p.A : ℤ) ^ 2 - 1) * C₁ ^ 2 + 1 = (((v.codeSol d).Q : ℤ) +
      C₁ * ((p.A : ℤ) - (v.codeSol d).B) +
      v.α * (2 * p.A * (v.codeSol d).B - ((v.codeSol d).B : ℤ) ^ 2 - 1)) ^ 2 := by
    simp only [Vars.E₄, Vars.D₁, cA, cC₁, cQ, cB, Vars.map_α] at hE4
    linear_combination -hE4
  obtain ⟨hNU, hUA, hBA⟩ := hp.lt_A
  have hUR := hp.U_pow_lt_A hsq₀ hB3 hB14
  have hC₁C : C₁ ≤ p.C := by rw [PellVars.C, hφC]; omega
  have hB' : p.B' = 2 * p.R + 1 := rfl
  have hB₁ := d.twentyfive_le_B₁
  change (v.codeSol d).Q ≤ (d.fill v.x (v.codeSol d)).N at hQN
  change (v.codeSol d).B ≤ (v.codeSol d).Q at hBQ
  change 3 * d.B₁ ≤ (v.codeSol d).B at h3B
  have hpow : (v.codeSol d).B ^ d.B₁ < p.A :=
    ((Nat.pow_le_pow_left (show (v.codeSol d).B ≤ p.U by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (show d.B₁ ≤ p.R by omega))).trans_lt hUR
  have hQB := eq_pow_of_pell_data hp.one_lt_A (by omega) (show d.B₁ ≤ p.B' by omega) (by omega)
    (by omega) (by omega) hpow (by omega) hD5 (hB14 ▸ hC₁C) hD4
  rw [hR, hN] at hNdvd
  rw [hb] at hb2
  exact (d.exists_eval_eq_zero_iff v.x).2 ⟨_, hcp, hb2, hQB, hNdvd⟩

/-- **Necessity**: a solution of `P = 0` gives positive unknowns satisfying the four conditions,
when `4 (|P_α| + 1) < z` for every `α`. -/
theorem exists_holds_of_eval_eq_zero {d : Setup}
    (hz : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)), 4 * (|d.Pc α| + 1) < d.z)
    {x : ℕ} {f : Fin d.ν → ℕ}
    (hf : MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0) :
    ∃ v : Vars ℕ, v.x = x ∧ v.Pos ∧ Holds d (v.map ((↑) : ℕ → ℤ)) := by
  -- the intended solution of the code part
  have hfx : ∀ k, f k < 2 ^ (x + ∑ k, f k) := fun k =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Nat.le_add_left _ _) |>.trans_lt Nat.lt_two_pow_self
  have hx : x < 2 ^ (x + ∑ k, f k) := (Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self
  obtain ⟨w₁, hcp, hb, hQ, hl, he, hg⟩ := d.exists_codePart (x := x) (f := f) hx hfx
  have hNdvd : w₁.N ^ 2 ∣ w₁.R.centralBinom :=
    (hcp.sq_dvd_iff hb hQ).2 ⟨hl, he, f, by rw [hb]; exact hfx, hg, hf⟩
  obtain ⟨h8R, h8N, hbR, hbN, hb0, h3, h3B, hBQ, hQN, hNR⟩ := hcp.pell_bounds
  have hB₁ := d.twentyfive_le_B₁
  -- the Pell part with the sharper (B3)
  obtain ⟨p, ⟨hpR, hpN, hpb⟩, hp, hB14, hsq₀, hsq₂, hdvd, hB3⟩ :=
    PellVars.exists_admissible h8R h8N hbR hbN hNdvd ⟨_, hb⟩
  -- Lemma 2.26 with `C₁ = ψ_A(B₁)`; the summand `φ` of `C` in the Pell part is larger than `C₁`
  obtain ⟨hNU, hUA, hBA⟩ := hp.lt_A
  have hB' : p.B' = 2 * p.R + 1 := rfl
  obtain ⟨Δ, α, hD5, hD3, -⟩ := exists_pell_data_of_eq_pow (B := w₁.B) (B₁ := d.B₁) hp.one_lt_A
    (by omega) (by rw [← hQ]; omega)
  have hD4 := Pell.xn_sq_eq hp.one_lt_A d.B₁
  have hφ := Pell.yn_add_two_mul_sub_two_le hp.one_lt_A (show 0 < d.B₁ by omega)
    (show d.B₁ < p.B' by omega)
  rw [hB14] at hφ
  rw [hD3, ← hQ] at hD4
  generalize Pell.yn hp.one_lt_A d.B₁ = C₁ at hφ hD5 hD4
  have hCφ : C₁ < p.φ := by
    have : p.C = p.B' + p.W + p.φ := rfl
    omega
  -- the unknowns
  let v : Vars ℕ :=
    ⟨x, w₁.ε, w₁.lam, w₁.g, w₁.t, w₁.m, p.h, p.s, p.w, p.φ - C₁, Δ, α, p.i, p.j⟩
  refine ⟨v, rfl, ⟨hcp.1, hcp.2.1, hp.h_pos, hp.s_pos, hp.w_pos, Nat.sub_pos_of_lt hCφ, hp.i_pos,
    hp.j_pos⟩, ?_⟩
  obtain ⟨cb, cB, cQ, -, -, -, cX⟩ :=
    Vars.cast_code (d := d) (v := v) (w₁ := w₁) hcp.1 rfl rfl rfl hcp.2.2.1 hcp.2.2.2.1
      hcp.D9 hcp.D10
  obtain ⟨-, -, cN, cR⟩ := Vars.cast_code_SR (v := v) hcp rfl rfl rfl hcp.D9 hcp.D10
  obtain ⟨cp, cA, cC₁⟩ := Vars.pell_eq_cast (v := v) (p := p) (C₁ := C₁) cR cN cb
    (PellVars.ext hpR hpN hpb rfl rfl rfl rfl rfl (Nat.add_sub_cancel' hCφ.le).symm) hD5
  rw [Holds, Vars.sq₁, Vars.gap, cp]
  refine ⟨(Int.isSquare_sub_sq_mul_iff _ _).2 ⟨?_, hsq₀⟩, hsq₂, hdvd,
    PellVars.gap_pos ?_ ?_ hB3⟩
  · simp only [Vars.E₄, Vars.D₁, cA, cC₁, cQ, cB, Vars.map_α]
    linear_combination hD4
  · have h1 : (2 : ℤ) ≤ d.z := by exact_mod_cast d.two_le_z
    have h2 : (0 : ℤ) < w₁.Q := by exact_mod_cast Nat.add_pos_left one_pos _
    rw [cQ]
    positivity
  · have key := four_mul_codeTerms_lt hz (b := w₁.b x) (B := w₁.B) hb0 hcp.2.2.1 f
      (by rw [hb]; exact hx) (by rw [hb]; exact hfx)
    rw [← he, ← hl, ← hg, ← hcp.2.2.2.1, ← hQ] at key
    rw [cX, cQ]
    exact_mod_cast key

/-- **The fourteen-unknown system represents the set**: if `4 (|P_α| + 1) < z` for every `α`, then
`P(x, z₁, …, z_ν) = 0` has a solution in natural numbers if and only if the four conditions
`Mrdp.Jones.FourteenUnknowns.Holds` hold for some natural unknowns with `ε, λ, h, s, w, φ, i, j`
positive. -/
theorem exists_eval_eq_zero_iff_exists_holds {d : Setup}
    (hz : ∀ α ∈ (univ.piAntidiag 4 : Finset (Fin (d.ν + 2) → ℕ)), 4 * (|d.Pc α| + 1) < d.z)
    (x : ℕ) :
    (∃ f : Fin d.ν → ℕ, MvPolynomial.eval (Fin.cons (x : ℤ) fun i => (f i : ℤ)) d.P = 0) ↔
      ∃ v : Vars ℕ, v.x = x ∧ v.Pos ∧ Holds d (v.map ((↑) : ℕ → ℤ)) :=
  ⟨fun ⟨_, hf⟩ => exists_holds_of_eval_eq_zero hz hf,
    fun ⟨_, hx, hv, h⟩ => hx ▸ exists_eval_eq_zero_of_holds hv h⟩

end Mrdp.Jones.FourteenUnknowns
