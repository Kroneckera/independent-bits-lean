/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.UniversalPair.System
public import Mrdp.Jones.UniversalPair.DegreeTwo

/-!
# Jones's universal pair: the solutions of the degree-`2` system

For a `Mrdp.Jones.UniversalPair.Setup`, this file proves that Jones's system (D1)–(D37) of §5
(`Setup.Holds`) and its degree-`2` form in `58` unknowns (`Setup.Eqs`) have the same solutions
for every value `x` of the parameter (`Setup.exists_holds_iff_exists_eqs`): a point `a` of the
degree-`2` system gives the solution `toSol a` (the positive unknowns shifted back by `1`), and a
solution `v` gives the point `Setup.ofSol x v` (the auxiliary unknowns are the products they
name, the slacks of the strict inequalities (D8), (D21) and the root of the square in (D20)).
-/

@[expose] public section

namespace Mrdp.Jones.UniversalPair

/-- The solution of Jones's system read off a point `a` of the degree-`2` system: the positive
unknowns `ε, λ, h, s, w, φ, Δ, α, γ, i, j, o` are `a k + 1`. -/
def toSol (a : Var → ℕ) : Sol :=
  Sol.mk (a .B) (a .C₁) (a .D) (a .D₁) (a .E) (a .F) (a .G) (a .H) (a .I) (a .K) (a .M) (a .N) (a
    .P) (a .R) (a .S) (a .T) (a .U) (a .Y) (a .c) (a .e) (a .g) (a .h + 1) (a .i + 1) (a .j + 1) (a
    .l) (a .m) (a .o + 1) (a .s + 1) (a .t) (a .w + 1) (a .α + 1) (a .Δ + 1) (a .γ + 1) (a .lam + 1)
    (a .φ + 1) (a .ε + 1)

namespace Setup

variable (d : Setup) (x : ℕ)

/-- The point of the degree-`2` system given by a solution `v` of Jones's system. -/
def ofSol (v : Sol) : Var → ℕ
  | .B => v.B
  | .C₁ => v.C₁
  | .D => v.D
  | .D₁ => v.D₁
  | .E => v.E
  | .F => v.F
  | .G => v.G
  | .H => v.H
  | .I => v.I
  | .K => v.K
  | .M => v.M
  | .N => v.N
  | .P => v.P
  | .R => v.R
  | .S => v.S
  | .T => v.T
  | .U => v.U
  | .Y => v.Y
  | .c => v.c
  | .e => v.e
  | .g => v.g
  | .h => v.h - 1
  | .i => v.i - 1
  | .j => v.j - 1
  | .l => v.l
  | .m => v.m
  | .o => v.o - 1
  | .s => v.s - 1
  | .t => v.t
  | .w => v.w - 1
  | .α => v.α - 1
  | .Δ => v.Δ - 1
  | .γ => v.γ - 1
  | .lam => v.lam - 1
  | .φ => v.φ - 1
  | .ε => v.ε - 1
  | .lamB => v.lam * v.B
  | .b2 => v.b x ^ 2
  | .c2 => v.c ^ 2
  | .c4 => v.c ^ 4
  | .Q2 => v.Q ^ 2
  | .Q3 => v.Q ^ 3
  | .Q4 => v.Q ^ 4
  | .c4Q3 => v.c ^ 4 * v.Q ^ 3
  | .NN => v.N ^ 2
  | .MU => v.M * v.U
  | .X3 => 2 * v.A * v.B - v.B ^ 2 - 1
  | .AC₁ => v.A * v.C₁
  | .PK => v.P * v.K
  | .YK => v.Y * v.K
  | .AC => v.A * v.C
  | .C2 => v.C ^ 2
  | .AE => v.A * v.E
  | .F2 => v.F ^ 2
  | .GH => v.G * v.H
  | .lt1 => 2 * d.z * v.Q - (v.e + 2 * d.z * v.b x * v.l + 2 * d.z * v.B * v.c ^ 4) - 1
  | .lt2 => ((v.K : ℤ) ^ 2 - 4 * ((v.C : ℤ) - v.K * v.Y) ^ 2 - 1).toNat
  | .sq => (Int.sqrt (((v.P : ℤ) ^ 2 - 1) * v.K ^ 2 + 1)).toNat


variable {d x}

/-! ### From the degree-`2` system to Jones's system -/

variable {a : Var → ℕ}

/-- At a point of the degree-`2` system, `B ≥ 1` (by (D2)). -/
theorem Eqs.one_le_B (h : d.Eqs x a) : 1 ≤ a .B := by
  have h2 := h.D2
  rw [h.b2] at h2
  have hz : (2 : ℤ) ≤ d.z := by exact_mod_cast d.two_le_z
  have hK : (1 : ℤ) ≤ 2 * (2 * (d.z : ℤ)) ^ (d.B₁ + 1) := by
    have : (1 : ℤ) ≤ (2 * (d.z : ℤ)) ^ (d.B₁ + 1) := one_le_pow₀ (by linarith)
    linarith
  have hb : (1 : ℤ) ≤ bZ x a := by unfold bZ; omega
  have hbb : (1 : ℤ) ≤ bZ x a * bZ x a := one_le_mul_of_one_le_of_one_le hb hb
  have : (1 : ℤ) ≤ a .B := by
    rw [h2]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hbb) hbb
  exact_mod_cast this

/-- The bound `b` of `toSol a` is `bZ x a`. -/
theorem cast_b_toSol (a : Var → ℕ) : ((toSol a).b x : ℤ) = bZ x a := by
  simp only [Sol.b, toSol, bZ]
  push_cast
  ring

/-- The number `C` of `toSol a` is `CZ a`. -/
theorem cast_C_toSol (a : Var → ℕ) : ((toSol a).C : ℤ) = CZ a := by
  simp only [Sol.C, toSol, CZ]
  push_cast
  ring

/-- The number `A` of `toSol a` is `AZ a`. -/
theorem Eqs.cast_A (h : d.Eqs x a) : ((toSol a).A : ℤ) = AZ a := by
  simp only [Sol.A, toSol, AZ]
  push_cast
  rw [h.MU]
  ring

/-- The number `Q` of `toSol a` is `QZ a` (using `B ≥ 1`). -/
theorem Eqs.cast_Q (h : d.Eqs x a) : ((toSol a).Q : ℤ) = QZ a := by
  simp only [Sol.Q, toSol, QZ]
  push_cast [Nat.cast_sub h.one_le_B]
  rw [h.lamB]
  ring

/-- The code part (D1)–(D18) holds at `toSol a`. -/
theorem Eqs.codePart (h : d.Eqs x a) : d.CodePart x (toSol a) := by
  have hb := cast_b_toSol (x := x) a
  have hQ := h.cast_Q
  have hc4 : (a .c4 : ℤ) = (a .c : ℤ) ^ 4 := by rw [h.c4, h.c2]; ring
  have hQ2 : (a .Q2 : ℤ) = QZ a ^ 2 := by rw [h.Q2]; ring
  have hQ3 : (a .Q3 : ℤ) = QZ a ^ 3 := by rw [h.Q3, hQ2]; ring
  have hQ4 : (a .Q4 : ℤ) = QZ a ^ 4 := by rw [h.Q4, hQ3]; ring
  have hNN : (a .NN : ℤ) = (a .N : ℤ) ^ 2 := by rw [h.NN]; ring
  have e2 := h.D2
  rw [h.b2] at e2
  have e8 := h.D8
  rw [hc4] at e8
  have e16S := h.D16S
  rw [h.c4Q3, hc4, hQ2, hQ3, hQ4, h.lamB] at e16S
  have e16T := h.D16T
  rw [hQ2, hQ4, h.lamB] at e16T
  have e17 := h.D17
  rw [hQ4] at e17
  have e18 := h.D18
  rw [hNN] at e18
  have hlt1 : (0 : ℤ) ≤ a .lt1 := Int.natCast_nonneg _
  simp only [CodePart, Sol.M₁, Sol.S₂, Sol.T₃, Sol.N₃, D₀, T₂, N₂, S₃]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try zify
    try simp only [hb, hQ]
    simp only [toSol]
    try push_cast
  · omega
  · omega
  · linear_combination e2
  · linear_combination h.D6
  · linarith
  · linear_combination h.D9
  · linear_combination h.D10
  · linear_combination e16S
  · linear_combination e16T
  · linear_combination e17
  · linear_combination e18

/-- The Pell part (D3)–(D5), (D19)–(D37) holds at `toSol a`. -/
theorem Eqs.pellPart (h : d.Eqs x a) : d.PellPart x (toSol a) := by
  have hb := cast_b_toSol (x := x) a
  have hQ := h.cast_Q
  have hA := h.cast_A
  have hC := cast_C_toSol a
  have hNN : (a .NN : ℤ) = (a .N : ℤ) ^ 2 := by rw [h.NN]; ring
  have e3 := h.D3
  rw [h.AC₁, h.X3] at e3
  have e4 := h.D4
  rw [h.AC₁] at e4
  have e19 := h.D19
  rw [h.MU] at e19
  have e20 := h.D20
  rw [h.PK] at e20
  have e21 := h.D21
  rw [h.YK] at e21
  have e26 := h.D26
  rw [hNN] at e26
  have e27 := h.D27
  rw [hNN] at e27
  have e30 := h.D30
  rw [h.AC] at e30
  have e32 := h.D32
  rw [h.AC, h.C2] at e32
  have e33 := h.D33
  rw [h.C2] at e33
  have e34 := h.D34
  rw [h.AE] at e34
  have e35 := h.D35
  rw [h.F2] at e35
  have e37 := h.D37
  rw [h.GH] at e37
  have hlt2 : (0 : ℤ) ≤ a .lt2 := Int.natCast_nonneg _
  simp only [PellPart, Sol.W]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try zify
    try push_cast
    try simp only [hb, hQ, hA, hC]
    simp only [toSol]
    try push_cast
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · linear_combination e3
  · linear_combination e4
  · linear_combination h.D5
  · linear_combination e19
  · exact ⟨(a .sq : ℤ), by linear_combination -e20⟩
  · linarith
  · linear_combination h.D22
  · linear_combination h.D23
  · linear_combination e26
  · linear_combination e27
  · linear_combination e30
  · linear_combination h.D31
  · linear_combination e32
  · linear_combination e33
  · linear_combination e34
  · linear_combination e35
  · linear_combination h.D36
  · linear_combination e37

/-! ### From Jones's system to the degree-`2` system -/

variable {v : Sol}

/-- A solution of Jones's system has `B ≥ 1`. -/
theorem Holds.one_le_B (h : d.Holds x v) : 1 ≤ v.B := by
  have := h.1.pell_bounds
  omega

/-- A solution of Jones's system has `B ≤ A` (as `B ≤ R ≤ M ≤ A`). -/
theorem Holds.B_le_A (h : d.Holds x v) : v.B ≤ v.A := by
  obtain ⟨-, hN, -, -, -, -, -, hBQ, hQN, hNR⟩ := h.1.pell_bounds
  obtain ⟨-, hs, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h23, -, h27, -⟩ := h.2
  have hY : 1 ≤ v.Y := by rw [h27]; exact Nat.mul_pos (pow_pos (by omega) 2) hs
  have hM : v.R ≤ v.M := by rw [h23]; exact Nat.le_mul_of_pos_right _ hY
  have hA : v.M ≤ v.A := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- A solution of Jones's system gives a point of the degree-`2` system. -/
theorem Holds.eqs (h : d.Holds x v) : d.Eqs x (d.ofSol x v) := by
  have hB1 := h.one_le_B
  have hBA := h.B_le_A
  obtain ⟨⟨hε, hlam, h2, h6, h8, h9, h10, h16S, h16T, h17, h18⟩,
    hh, hs, hw, hφ, hΔ, hα, hγ, hi, hj, ho, h3, h4, h5, h19, h20, h21, h22, h23, h26, h27, h30,
    h31, h32, h33, h34, h35, h36, h37⟩ := h
  have pε : 1 ≤ v.ε := hε
  have plam : 1 ≤ v.lam := hlam
  have ph : 1 ≤ v.h := hh
  have ps : 1 ≤ v.s := hs
  have pw : 1 ≤ v.w := hw
  have pφ : 1 ≤ v.φ := hφ
  have pΔ : 1 ≤ v.Δ := hΔ
  have pα : 1 ≤ v.α := hα
  have pγ : 1 ≤ v.γ := hγ
  have pi : 1 ≤ v.i := hi
  have pj : 1 ≤ v.j := hj
  have po : 1 ≤ v.o := ho
  have hb : bZ x (d.ofSol x v) = v.b x := by
    simp only [bZ, ofSol, Sol.b]
    push_cast [Nat.cast_sub pε]
    ring
  have hQ : QZ (d.ofSol x v) = v.Q := by
    simp only [QZ, ofSol, Sol.Q]
    push_cast [Nat.cast_sub hB1, Nat.cast_sub plam]
    ring
  have hA : AZ (d.ofSol x v) = v.A := by
    simp only [AZ, ofSol, Sol.A]
    push_cast
    ring
  have hC : CZ (d.ofSol x v) = v.C := by
    simp only [CZ, ofSol, Sol.C]
    push_cast [Nat.cast_sub pφ]
    ring
  have hX3 : ((d.ofSol x v .X3 : ℕ) : ℤ) = 2 * (v.A : ℤ) * v.B - (v.B : ℤ) ^ 2 - 1 := by
    have hAB : 1 ≤ v.A * v.B := Nat.mul_pos (by omega) (by omega)
    have hBB : v.B * v.B ≤ v.A * v.B := Nat.mul_le_mul_right _ hBA
    have h1 : v.B ^ 2 ≤ 2 * v.A * v.B := by linarith
    have h2 : 1 ≤ 2 * v.A * v.B - v.B ^ 2 := Nat.le_sub_of_add_le (by linarith)
    rw [ofSol, Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring
  have hlt1 : ((d.ofSol x v .lt1 : ℕ) : ℤ) = 2 * d.z * (v.Q : ℤ) -
      (v.e + 2 * d.z * v.b x * v.l + 2 * d.z * v.B * (v.c : ℤ) ^ 4) - 1 := by
    rw [ofSol, Nat.cast_sub (Nat.sub_pos_of_lt h8), Nat.cast_sub h8.le]
    push_cast
    ring
  have hlt2 : ((d.ofSol x v .lt2 : ℕ) : ℤ) =
      (v.K : ℤ) ^ 2 - 4 * ((v.C : ℤ) - v.K * v.Y) ^ 2 - 1 := by
    rw [ofSol]
    exact Int.toNat_of_nonneg (by linarith)
  have hsq : ((d.ofSol x v .sq : ℕ) : ℤ) * (d.ofSol x v .sq : ℤ) =
      ((v.P : ℤ) ^ 2 - 1) * v.K ^ 2 + 1 := by
    obtain ⟨r, hr⟩ := h20
    rw [ofSol, hr, Int.sqrt_eq, Int.toNat_natCast, Int.natAbs_mul_self']
  simp only [Sol.M₁, Sol.S₂, Sol.T₃, Sol.N₃, D₀, T₂, N₂, S₃, Sol.W] at h16S h16T h17 h30
  push_cast at h16S h16T h30
  zify at h2 h6 h17 h19 h23 h26 h27 h31 h33 h36
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try simp only [hb, hQ, hA, hC, hX3, hlt1, hlt2, hsq]
    dsimp only [ofSol]
    try push_cast [Nat.cast_sub pε, Nat.cast_sub plam, Nat.cast_sub ph, Nat.cast_sub ps,
        Nat.cast_sub pw, Nat.cast_sub pφ, Nat.cast_sub pΔ, Nat.cast_sub pα, Nat.cast_sub pγ,
        Nat.cast_sub pi, Nat.cast_sub pj, Nat.cast_sub po]
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination h2
  · linear_combination h6
  · ring
  · linear_combination h9
  · linear_combination h10
  · linear_combination h16S
  · linear_combination h16T
  · linear_combination h17
  · linear_combination h18
  · linear_combination h3
  · linear_combination h4
  · linear_combination h5
  · linear_combination h19
  · ring
  · ring
  · linear_combination h22
  · linear_combination h23
  · linear_combination h26
  · linear_combination h27
  · linear_combination h30
  · linear_combination h31
  · linear_combination h32
  · linear_combination h33
  · linear_combination h34
  · linear_combination h35
  · linear_combination h36
  · linear_combination h37

/-- **Jones's system and its degree-`2` form have the same solutions.** -/
theorem exists_holds_iff_exists_eqs : (∃ v : Sol, d.Holds x v) ↔ ∃ a : Var → ℕ, d.Eqs x a :=
  ⟨fun ⟨_, h⟩ => ⟨_, h.eqs⟩, fun ⟨_, h⟩ => ⟨_, h.codePart, h.pellPart⟩⟩

end Setup

end Mrdp.Jones.UniversalPair
