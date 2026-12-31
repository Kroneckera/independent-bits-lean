/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.NineUnknowns.Code
public import Mrdp.Jones.Pell.Vars

/-!
# Jones's nine unknowns: eight unknowns and four conditions

This file formalizes J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982),
549–571, §3, pp. 562–563: after the code of `Mrdp.Jones.NineUnknowns.Code`, the conditions
"`b` is a power of `2`" and `N² ∣ C(2R, R)` are expressed by the Pell part `Mrdp.Jones.PellVars`
(Lemmas 2.25 and 2.27), the inequality (3.8) `g < 2 b B ^ 5 ^ ν` is stacked with (B3) into (B3′),
and (M3) becomes (M3′) `x + ε = b`. This leaves the eight unknowns `g, h, i, j, s, w, ε, φ` and the
four conditions
* (B2) `(P² − 1) K² + 1 = □`,
* (A1) `D F I = □`,
* (M18) `J F ∣ ((V² − 1) W C − V (W² − 1)) F + J (H − C)`,
* (B3′) `4 (C / K − Y)² + g / (2 b B ^ 5 ^ ν) < 1`, as the positivity of the integer
  `Q K² − g K² − 4 Q (C − K Y)²` with `Q = 2 b B ^ 5 ^ ν`.

## Main statements

* `Mrdp.Jones.NineUnknowns.Vars`: the unknowns `x, g, h, i, j, s, w, ε, φ`, and the arguments
  `Vars.pell` of the Pell part as functions of them over any commutative ring;
* `Mrdp.Jones.NineUnknowns.Holds`: the four conditions;
* `Mrdp.Jones.NineUnknowns.Setup.rep_iff`: `x` is represented if and only if the four conditions
  hold for some positive `g, h, i, j, s, w, ε, φ`.

## Deviations from the paper

* (B3′) needs the sharper bound `16 (C − K Y)² < K²` of the necessity proof of Lemma 2.25 (p. 558);
  `Mrdp.Jones.PellVars.exists_admissible` provides it.
* The initial conditions `R, N ≥ 8` and `R, N ≥ b` of Lemma 2.25 hold for every `b ≥ 1` and all
  `x, g` (`Mrdp.Jones.NineUnknowns.Setup.size_conditions`); Jones does not check them.
  `B′ = 2R + 1` is odd, as Lemma 2.27 requires.
-/

@[expose] public section

namespace Mrdp.Jones.NineUnknowns

/-- The unknowns of (3.14) besides `n`: `x` and Jones's eight unknowns `g, h, i, j, s, w, ε, φ`. -/
structure Vars (L : Type*) where
  /-- The argument `x`. -/
  x : L
  /-- The digits `g = ∑ z_i B ^ 5 ^ i` of the code (M2). -/
  g : L
  /-- The multiplier `h` of (B4). -/
  h : L
  /-- The unknown `i` of Lemma 2.27 (A3). -/
  i : L
  /-- The unknown `j` of Lemma 2.27 (A6). -/
  j : L
  /-- The unknown `s` of (B10). -/
  s : L
  /-- The unknown `w` of (B9), (B11). -/
  w : L
  /-- The unknown `ε` of (M3′) `x + ε = b`. -/
  ε : L
  /-- The unknown `φ` of (B8′). -/
  φ : L

namespace Vars

variable {L L' : Type*}

/-- Apply a function to every unknown. -/
def map (f : L → L') (v : Vars L) : Vars L' :=
  ⟨f v.x, f v.g, f v.h, f v.i, f v.j, f v.s, f v.w, f v.ε, f v.φ⟩

section Map

variable (f : L → L') (v : Vars L)

@[simp] theorem map_x : (v.map f).x = f v.x := rfl
@[simp] theorem map_g : (v.map f).g = f v.g := rfl
@[simp] theorem map_h : (v.map f).h = f v.h := rfl
@[simp] theorem map_i : (v.map f).i = f v.i := rfl
@[simp] theorem map_j : (v.map f).j = f v.j := rfl
@[simp] theorem map_s : (v.map f).s = f v.s := rfl
@[simp] theorem map_w : (v.map f).w = f v.w := rfl
@[simp] theorem map_ε : (v.map f).ε = f v.ε := rfl
@[simp] theorem map_φ : (v.map f).φ = f v.φ := rfl

end Map

/-- Jones's eight unknowns `g, h, i, j, s, w, ε, φ` are positive. -/
def Pos (v : Vars ℕ) : Prop :=
  0 < v.g ∧ 0 < v.h ∧ 0 < v.i ∧ 0 < v.j ∧ 0 < v.s ∧ 0 < v.w ∧ 0 < v.ε ∧ 0 < v.φ

section Ring

variable [CommRing L] (d : Setup) (v : Vars L)

/-- `b = x + ε` (M3′). -/
def b : L := v.x + v.ε

/-- The arguments of the Pell part: `R` of (M16) and `N` of (M15) at `b = x + ε`, and the unknowns
`h, i, j, s, w, φ`. -/
def pell : PellVars L := ⟨d.R v.x v.b v.g, d.N v.b, v.b, v.h, v.i, v.j, v.s, v.w, v.φ⟩

/-- The number of (B3′) `4 (C / K − Y)² + g / Q < 1`, to be positive, with Jones's bound
`Q = 2 b B ^ 5 ^ ν` on `g` (3.8). -/
def gap : L := (v.pell d).gap (d.cap v.b) v.g

variable [CommRing L'] (f : L →+* L')

@[simp] theorem map_b : f v.b = (v.map f).b := by simp [b]

@[simp] theorem map_pell : (v.pell d).map f = (v.map f).pell d := by simp [pell, PellVars.map]

@[simp] theorem map_gap : f (v.gap d) = (v.map f).gap d := by simp [gap]

end Ring

end Vars

/-- The four conditions of Jones (1982), p. 563: the squares (B2) and (A1), the divisibility (M18)
and the inequality (B3′). -/
def Holds (d : Setup) (v : Vars ℤ) : Prop :=
  IsSquare (v.pell d).sq₁ ∧ IsSquare (v.pell d).sq₂ ∧ (v.pell d).divisor ∣ (v.pell d).dividend ∧
    0 < v.gap d

namespace Setup

variable (d : Setup)

/-- `Q = 2 b B ^ 5 ^ ν > 0` for `b ≥ 1`. -/
theorem cap_pos {b : ℕ} (hb : 1 ≤ b) : 0 < d.cap (b : ℤ) := by
  unfold Setup.cap Setup.B
  positivity

/-- The size conditions of Lemma 2.25 hold for every `b ≥ 1`: the natural numbers `N` and `R`
of (M15), (M16) are at least `8` and at least `b`. -/
theorem size_conditions (x g : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ∃ R N : ℕ, (R : ℤ) = d.R (x : ℤ) b g ∧ (N : ℤ) = d.N (b : ℤ) ∧
      8 ≤ R ∧ 8 ≤ N ∧ b ≤ R ∧ b ≤ N := by
  have h8 := d.eight_le_N hb
  have hbN := d.le_N hb
  have hNR := d.N_le_R x g hb
  lift d.N (b : ℤ) to ℕ using by linarith with N
  lift d.R (x : ℤ) b g to ℕ using by linarith with R
  exact ⟨R, N, rfl, rfl, by omega, by omega, by omega, by omega⟩

/-- Jones (1982), p. 563, necessity: if `x` is represented, the four conditions hold for some
positive `g, h, i, j, s, w, ε, φ`. -/
theorem exists_holds_of_rep {x : ℕ} (h : d.Rep x) :
    ∃ v : Vars ℕ, v.x = x ∧ v.Pos ∧ Holds d (v.map ((↑) : ℕ → ℤ)) := by
  obtain ⟨r, g, hx, hg0, hg2, hND⟩ := d.exists_of_rep h
  obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ r := ⟨_, rfl⟩
  have hbz : (2 : ℤ) ^ r = b := by rw [hb]; push_cast; rfl
  rw [← hb] at hx
  rw [hbz] at hg2 hND
  obtain ⟨R, N, hR, hN, hR8, hN8, hbR, hbN⟩ := d.size_conditions x g (show 1 ≤ b by omega)
  rw [← hR, ← hN, Int.toNat_natCast, Int.toNat_natCast] at hND
  obtain ⟨p, ⟨rfl, rfl, hpb⟩, hp, -, hsq₁, hsq₂, hdvd, hB3⟩ :=
    PellVars.exists_admissible hR8 hN8 hbR hbN hND ⟨r, hb⟩
  let v : Vars ℕ := ⟨x, g, p.h, p.i, p.j, p.s, p.w, b - x, p.φ⟩
  have hvb : (v.map ((↑) : ℕ → ℤ)).b = b := by
    simp only [Vars.b, Vars.map, v]
    omega
  have hvp : (v.map ((↑) : ℕ → ℤ)).pell d = p.cast := by
    ext <;> simp [Vars.pell, hvb, hR, hN, hpb, v]
  refine ⟨v, rfl, ⟨hg0, hp.h_pos, hp.i_pos, hp.j_pos, hp.s_pos, hp.w_pos, Nat.sub_pos_of_lt hx,
    hp.φ_pos⟩, ?_⟩
  rw [Holds, Vars.gap, hvp, hvb]
  exact ⟨hsq₁, hsq₂, hdvd, PellVars.gap_pos (d.cap_pos (by omega)) (by
    change 4 * (g : ℤ) < _
    omega) hB3⟩

/-- Jones (1982), p. 563, sufficiency: if the four conditions hold for positive
`g, h, i, j, s, w, ε, φ`, then `x` is represented. -/
theorem rep_of_holds {v : Vars ℕ} (hv : v.Pos)
    (h : Holds d (v.map ((↑) : ℕ → ℤ))) : d.Rep v.x := by
  obtain ⟨hg, hh, hi, hj, hs, hw, hε, hφ⟩ := hv
  obtain ⟨R, N, hR, hN, hR8, hN8, hbR, hbN⟩ :=
    d.size_conditions v.x v.g (show 1 ≤ v.x + v.ε by omega)
  let p : PellVars ℕ := ⟨R, N, v.x + v.ε, v.h, v.i, v.j, v.s, v.w, v.φ⟩
  have hp : p.Admissible := ⟨hR8, hN8, hbR, hbN, hh, hi, hj, hs, hw, hφ⟩
  have hvb : (v.map ((↑) : ℕ → ℤ)).b = ((v.x + v.ε : ℕ) : ℤ) := by simp [Vars.b]
  have hvp : (v.map ((↑) : ℕ → ℤ)).pell d = p.cast := by
    ext <;> simp [Vars.pell, hvb, hR, hN, p]
  rw [Holds, Vars.gap, hvp, hvb, PellVars.divisor_dvd_dividend_iff] at h
  obtain ⟨hsq₁, hsq₂, ⟨hB13, hFHC⟩, hgap⟩ := h
  obtain ⟨hcap, hB3⟩ :=
    PellVars.lt_and_lt_of_gap_pos (d.cap_pos (by omega)) (Int.natCast_nonneg _) hgap
  obtain ⟨hND, r, hr⟩ := hp.sq_dvd hsq₁ hB3 hB13 (hp.yn_eq hsq₂ hFHC)
  have hbz : (2 : ℤ) ^ r = ((v.x + v.ε : ℕ) : ℤ) := by
    rw [show v.x + v.ε = 2 ^ r from hr]
    push_cast
    rfl
  refine d.rep_of_dvd (r := r) (g := v.g) (hr ▸ Nat.lt_add_of_pos_right hε) ?_ ?_
  · rw [hbz]
    exact hcap
  · rw [hbz, ← hR, ← hN, Int.toNat_natCast, Int.toNat_natCast]
    exact hND

/-- **Jones (1982), §3, p. 563**: `x` is represented if and only if the four conditions (B2), (A1),
(M18), (B3′) hold for some positive `g, h, i, j, s, w, ε, φ`. -/
theorem rep_iff (x : ℕ) :
    d.Rep x ↔ ∃ v : Vars ℕ, v.x = x ∧ v.Pos ∧ Holds d (v.map ((↑) : ℕ → ℤ)) :=
  ⟨d.exists_holds_of_rep, fun ⟨_, hx, hv, h⟩ => hx ▸ d.rep_of_holds hv h⟩

end Setup

end Mrdp.Jones.NineUnknowns
