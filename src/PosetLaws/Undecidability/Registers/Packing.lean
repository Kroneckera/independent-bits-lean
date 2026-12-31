/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Registers.Power
public import PosetLaws.Undecidability.Registers.Words
public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.Nat
public import Mathlib.Computability.Partrec

/-!
# Packing a quartic equation into a bounded number of registers

Packing a quartic equation in many digits into a bounded number of registers (GUIDE.md §6.3).

Statements: the packing map `pack` is primitive recursive (`primrec_pack`) and sends every datum
`(K, M, w)` of the packed quartic question to a system of quadratic equations with `435`
unknowns and `308` quadratic term occurrences (`small_regSystem`), soluble exactly when the main
equations and the nine power facts have a common natural solution (`soluble_regSystem_iff`).
Soundness and completeness against the quartic question are in `Registers/Sound.lean` and
`Registers/Complete.lean`; the main equations hold at a point exactly when the structure
`MainSpec` does (`holds_mainSys_pins_iff`), each equation turned into one in natural numbers
by `eq_zero_iff_of_eq_natCast_sub`.

Registers. Radices `b = 2 ^ h` and `B = 2 ^ H` with `H ≥ K h + 1`, `H ≥ K⁴ log₂ b₀ + 1` and
`H ≥ 4 h + K⁴ + log₂ b₀`, and `D_j = 2 ^ (K ^ j H)`, `j ≤ 4`, so `D₀ = B` and `L = D₄ = B ^ K⁴`.
Four words `U_j ≡ z (mod D_j - b)` with masks `M_j` (`K` digits below `b` in the radix `D_j`),
`z = 1 + b q` below `B - b`, and a fifth word `U₄ ≡ z₀ (mod B - b₀)` with mask `M₄` (`K⁴` digits
below `b₀` in the radix `B`), where `z₀` has the weights `w a` as its base-`b₀` digits in reverse
order. All five words are below `L`; concatenated in the radix `L` to `u` and the masks to `m`,
the single inclusion test is the oddness of the digit at `u` of `(1 + T) ^ m` in the radix
`T = 2 ^ (m + 1)`. Then all four words carry the base-`b` digits `n i` of `z`, with `n 0 = 1`;
`S = U₀ mod (B - 1)` is `∑ n i`, and the digit at `K⁴ - 1` of `U₀ U₁ U₂ U₃ U₄` in the radix `B`,
read by divisions by `N = L / B` and `B`, is `∑ w a n_i n_j n_r n_q`; it is required to be
`M S ⁴`. The nine powers are power gadgets (`powSys`); the instance enters only through nine
parameter registers fixed by linear equations (`pins`).

The power gadget is Matiyasevich's certificate, as in Mathlib's `Pell.eq_pow_of_pell` (a
certificate by two index certificates and a logarithmic test would also do).
-/

@[expose] public section

open Finset PosetLaws.Tools

namespace PosetLaws.Undecidability

namespace Packing

/-! ### The registers -/

/-- `2`, the base of the power-of-two radices. -/ abbrev iTwo : ℕ := 0
/-- `h`, with `b = 2 ^ h`. -/ abbrev ih : ℕ := 1
/-- `b`, the digit bound. -/ abbrev ib : ℕ := 2
/-- `H`, with `B = 2 ^ H`. -/ abbrev iH : ℕ := 3
/-- Slack of `H ≥ K h + 1`. -/ abbrev is1 : ℕ := 4
/-- Slack of `H ≥ c₁`. -/ abbrev is2 : ℕ := 5
/-- Slack of `H ≥ 4 h + c₂`. -/ abbrev is3 : ℕ := 6
/-- `B = D₀`. -/ abbrev iB : ℕ := 7
/-- `E_j = K ^ j H`, `1 ≤ j ≤ 4`. -/ abbrev iE (j : ℕ) : ℕ := 7 + j
/-- `D_j = 2 ^ E_j`, `1 ≤ j ≤ 4`; `D₄ = L`. -/ abbrev iD (j : ℕ) : ℕ := 11 + j
/-- `L = D₄`. -/ abbrev iL : ℕ := 15
/-- `z`, the word in the radix `b`. -/ abbrev iz : ℕ := 16
/-- `z = 1 + b qz`. -/ abbrev iqz : ℕ := 17
/-- Slack of `z + b < B`. -/ abbrev isz : ℕ := 18
/-- The word `U_j`, `j ≤ 4`. -/ abbrev iU (j : ℕ) : ℕ := 19 + 4 * j
/-- The mask `M_j`. -/ abbrev iM (j : ℕ) : ℕ := 20 + 4 * j
/-- The quotient of `U_j` by its radix difference. -/ abbrev iq (j : ℕ) : ℕ := 21 + 4 * j
/-- Slack of `U_j < L`. -/ abbrev isU (j : ℕ) : ℕ := 22 + 4 * j
/-- Partial concatenations of the words: `tu j = U_j + L tu (j + 1)`, `1 ≤ j ≤ 3`. -/
abbrev itu (j : ℕ) : ℕ := 38 + 4 - j
/-- `u`, the concatenated words. -/ abbrev iu : ℕ := 42
/-- Partial concatenations of the masks. -/ abbrev itm (j : ℕ) : ℕ := 42 + 4 - j
/-- `m`, the concatenated masks. -/ abbrev im : ℕ := 46
/-- `m + 1`. -/ abbrev imp1 : ℕ := 47
/-- `T = 2 ^ (m + 1)`. -/ abbrev iT : ℕ := 48
/-- `T + 1`. -/ abbrev iT1 : ℕ := 49
/-- `P = (T + 1) ^ m`. -/ abbrev iP : ℕ := 50
/-- `Q = T ^ u`. -/ abbrev iQ : ℕ := 51
/-- `α = P / Q`. -/ abbrev iα : ℕ := 52
/-- `ρ = P % Q`. -/ abbrev iρ : ℕ := 53
/-- Slack of `ρ < Q`. -/ abbrev isρ : ℕ := 54
/-- `β = α / T`. -/ abbrev iβ : ℕ := 55
/-- `d = α % T`, the binomial digit. -/ abbrev idg : ℕ := 56
/-- Slack of `d < T`. -/ abbrev isd : ℕ := 57
/-- `d = 2 e + 1`. -/ abbrev ie : ℕ := 58
/-- `qS = U₀ / (B - 1)`. -/ abbrev iqS : ℕ := 59
/-- `S = U₀ % (B - 1)`, the digit sum. -/ abbrev iS : ℕ := 60
/-- Slack of `S < B - 1`. -/ abbrev isS : ℕ := 61
/-- `N = L / B`. -/ abbrev iN : ℕ := 62
/-- Partial products `U₀ U₁`, `U₀ U₁ U₂`, `U₀ U₁ U₂ U₃`. -/ abbrev ip (j : ℕ) : ℕ := 62 + j
/-- `Π = U₀ U₁ U₂ U₃ U₄`. -/ abbrev iPi : ℕ := 66
/-- `γ = Π / N`. -/ abbrev iγ : ℕ := 67
/-- `Π % N`. -/ abbrev iρ₁ : ℕ := 68
/-- Slack of `Π % N < N`. -/ abbrev is4 : ℕ := 69
/-- `γ / B`. -/ abbrev iδ : ℕ := 70
/-- `γ % B`, the middle digit. -/ abbrev iwd : ℕ := 71
/-- Slack of `γ % B < B`. -/ abbrev is5 : ℕ := 72
/-- `S ^ 2`. -/ abbrev iS2 : ℕ := 73
/-- `S ^ 4`. -/ abbrev iS4 : ℕ := 74
/-- The parameter registers: `K, K², K³, K⁴, b₀, z₀, M, c₁, c₂`. -/
abbrev iθ (j : ℕ) : ℕ := 75 + j

/-- The number of main registers. -/
abbrev mainCount : ℕ := 84

/-! ### The equations -/

/-- The main equations, apart from the parameters. -/
def mainSys : QuadSystem :=
  [ -- two = 2
    ([], [(1, iTwo)], -2),
    -- H = K h + 1 + s₁
    ([(-1, iθ 0, ih)], [(1, iH), (-1, is1)], -1),
    -- H = c₁ + s₂
    ([], [(1, iH), (-1, iθ 7), (-1, is2)], 0),
    -- H = 4 h + c₂ + s₃
    ([], [(1, iH), (-4, ih), (-1, iθ 8), (-1, is3)], 0),
    -- E_j = K ^ j H
    ([(-1, iθ 0, iH)], [(1, iE 1)], 0),
    ([(-1, iθ 1, iH)], [(1, iE 2)], 0),
    ([(-1, iθ 2, iH)], [(1, iE 3)], 0),
    ([(-1, iθ 3, iH)], [(1, iE 4)], 0),
    -- z = 1 + b qz
    ([(-1, ib, iqz)], [(1, iz)], -1),
    -- z + sz + 1 + b = B
    ([], [(1, iz), (1, isz), (1, ib), (-1, iB)], 1),
    -- word 0, radix B = D₀: (B - 1) M₀ = (b - 1)(D₁ - 1); U₀ = z + (B - b) q₀; U₀ + 1 + s = L
    ([(1, iB, iM 0), (-1, ib, iD 1)], [(-1, iM 0), (1, ib), (1, iD 1)], -1),
    ([(-1, iB, iq 0), (1, ib, iq 0)], [(1, iU 0), (-1, iz)], 0),
    ([], [(1, iU 0), (1, isU 0), (-1, iL)], 1),
    -- word 1, radix D₁
    ([(1, iD 1, iM 1), (-1, ib, iD 2)], [(-1, iM 1), (1, ib), (1, iD 2)], -1),
    ([(-1, iD 1, iq 1), (1, ib, iq 1)], [(1, iU 1), (-1, iz)], 0),
    ([], [(1, iU 1), (1, isU 1), (-1, iL)], 1),
    -- word 2, radix D₂
    ([(1, iD 2, iM 2), (-1, ib, iD 3)], [(-1, iM 2), (1, ib), (1, iD 3)], -1),
    ([(-1, iD 2, iq 2), (1, ib, iq 2)], [(1, iU 2), (-1, iz)], 0),
    ([], [(1, iU 2), (1, isU 2), (-1, iL)], 1),
    -- word 3, radix D₃
    ([(1, iD 3, iM 3), (-1, ib, iD 4)], [(-1, iM 3), (1, ib), (1, iD 4)], -1),
    ([(-1, iD 3, iq 3), (1, ib, iq 3)], [(1, iU 3), (-1, iz)], 0),
    ([], [(1, iU 3), (1, isU 3), (-1, iL)], 1),
    -- word 4, radix B, digits below b₀: (B - 1) M₄ = (b₀ - 1)(L - 1); U₄ = z₀ + (B - b₀) q₄
    ([(1, iB, iM 4), (-1, iθ 4, iL)], [(-1, iM 4), (1, iθ 4), (1, iL)], -1),
    ([(-1, iB, iq 4), (1, iθ 4, iq 4)], [(1, iU 4), (-1, iθ 5)], 0),
    ([], [(1, iU 4), (1, isU 4), (-1, iL)], 1),
    -- concatenations: tu₃ = U₃ + L U₄, tu₂ = U₂ + L tu₃, tu₁ = U₁ + L tu₂, u = U₀ + L tu₁
    ([(-1, iL, iU 4)], [(1, itu 3), (-1, iU 3)], 0),
    ([(-1, iL, itu 3)], [(1, itu 2), (-1, iU 2)], 0),
    ([(-1, iL, itu 2)], [(1, itu 1), (-1, iU 1)], 0),
    ([(-1, iL, itu 1)], [(1, iu), (-1, iU 0)], 0),
    ([(-1, iL, iM 4)], [(1, itm 3), (-1, iM 3)], 0),
    ([(-1, iL, itm 3)], [(1, itm 2), (-1, iM 2)], 0),
    ([(-1, iL, itm 2)], [(1, itm 1), (-1, iM 1)], 0),
    ([(-1, iL, itm 1)], [(1, im), (-1, iM 0)], 0),
    -- the inclusion test
    ([], [(1, imp1), (-1, im)], -1),
    ([], [(1, iT1), (-1, iT)], -1),
    ([(-1, iQ, iα)], [(1, iP), (-1, iρ)], 0),
    ([], [(1, iρ), (1, isρ), (-1, iQ)], 1),
    ([(-1, iT, iβ)], [(1, iα), (-1, idg)], 0),
    ([], [(1, idg), (1, isd), (-1, iT)], 1),
    ([], [(1, idg), (-2, ie)], -1),
    -- the digit sum: U₀ = (B - 1) qS + S, S + 2 + sS = B
    ([(-1, iB, iqS)], [(1, iU 0), (1, iqS), (-1, iS)], 0),
    ([], [(1, iS), (1, isS), (-1, iB)], 2),
    -- N B = L
    ([(1, iN, iB)], [(-1, iL)], 0),
    -- the product of the five words
    ([(-1, iU 0, iU 1)], [(1, ip 1)], 0),
    ([(-1, ip 1, iU 2)], [(1, ip 2)], 0),
    ([(-1, ip 2, iU 3)], [(1, ip 3)], 0),
    ([(-1, ip 3, iU 4)], [(1, iPi)], 0),
    -- its digit at K⁴ - 1: Π = N γ + ρ₁, ρ₁ < N, γ = B δ + wd, wd < B
    ([(-1, iN, iγ)], [(1, iPi), (-1, iρ₁)], 0),
    ([], [(1, iρ₁), (1, is4), (-1, iN)], 1),
    ([(-1, iB, iδ)], [(1, iγ), (-1, iwd)], 0),
    ([], [(1, iwd), (1, is5), (-1, iB)], 1),
    -- wd = M S ⁴
    ([(-1, iS, iS)], [(1, iS2)], 0),
    ([(-1, iS2, iS2)], [(1, iS4)], 0),
    ([(-1, iθ 6, iS4)], [(1, iwd)], 0) ]

/-- The equations fixing the parameter registers to `θ`. -/
def pins (θ : List ℕ) : QuadSystem :=
  (List.range θ.length).map fun j => ([], [(1, iθ j)], -((θ.getD j 0 : ℕ) : ℤ))

/-- The nine power gadgets: `b = 2 ^ h`, `B = 2 ^ H`, `D_j = 2 ^ E_j`, `T = 2 ^ (m + 1)`,
`P = (T + 1) ^ m`, `Q = T ^ u`. -/
def gadgets : List (QuadSystem × ℕ × List ℕ) :=
  [(powSys, 42, [iTwo, ih, ib]), (powSys, 42, [iTwo, iH, iB]),
    (powSys, 42, [iTwo, iE 1, iD 1]), (powSys, 42, [iTwo, iE 2, iD 2]),
    (powSys, 42, [iTwo, iE 3, iD 3]), (powSys, 42, [iTwo, iE 4, iD 4]),
    (powSys, 42, [iTwo, imp1, iT]), (powSys, 42, [iT1, im, iP]), (powSys, 42, [iT, iu, iQ])]

/-- The register system with the parameters `θ`. -/
def regSystem (θ : List ℕ) : QuadSystem :=
  (mainSys ++ pins θ) ++ QuadSystem.assemble mainCount gadgets

/-! ### The parameters -/

/-- Horner's rule: the number with the base-`b₀` digits `w` (most significant first). -/
def horner (b₀ : ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun acc x => acc * b₀ + x) 0

/-- The parameters `K, K², K³, K⁴, b₀, z₀, M, c₁, c₂` of a datum `(K, M, w)`, with
`b₀ = 2 ^ l` above every weight (`l - 1` is the number of binary digits of `∑ w`), `z₀` the number
with the base-`b₀` digits `w`, `c₁ = K⁴ l + 1` and `c₂ = K⁴ + l`. -/
def packParams (d : ℕ × ℕ × List ℕ) : List ℕ :=
  [d.1, d.1 ^ 2, d.1 ^ 3, d.1 ^ 4, 2 ^ (d.2.2.sum.size + 1),
    horner (2 ^ (d.2.2.sum.size + 1)) d.2.2, d.2.1, d.1 ^ 4 * (d.2.2.sum.size + 1) + 1,
    d.1 ^ 4 + (d.2.2.sum.size + 1)]

/-- The packing map. -/
def pack (d : ℕ × ℕ × List ℕ) : QuadSystem :=
  regSystem (packParams d)

theorem horner_foldl_eq (b₀ : ℕ) (w : List ℕ) (a : ℕ) :
    w.foldl (fun acc x => acc * b₀ + x) a =
      a * b₀ ^ w.length + ∑ i ∈ range w.length, w.getD (w.length - 1 - i) 0 * b₀ ^ i := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    rw [List.foldl_cons, ih, List.length_cons, Finset.sum_range_succ]
    have hs : ∑ i ∈ range w.length, w.getD (w.length - 1 - i) 0 * b₀ ^ i =
        ∑ i ∈ range w.length, (x :: w).getD (w.length + 1 - 1 - i) 0 * b₀ ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : w.length + 1 - 1 - i = (w.length - 1 - i) + 1 := by omega
      rw [h1, List.getD_cons_succ]
    have h0 : (x :: w).getD (w.length + 1 - 1 - w.length) 0 = x := by simp
    rw [h0, hs]
    ring

theorem horner_eq (b₀ : ℕ) (w : List ℕ) :
    horner b₀ w = ∑ i ∈ range w.length, w.getD (w.length - 1 - i) 0 * b₀ ^ i := by
  unfold horner
  rw [horner_foldl_eq]
  simp

/-! ### The main equations in natural numbers -/

/-- The main equations and the parameters `θ`, in natural numbers. -/
@[mk_iff] structure MainSpec (θ : List ℕ) (r : ℕ → ℕ) : Prop where
  two : r iTwo = 2
  H_ge_Kh : r iH = r (iθ 0) * r ih + 1 + r is1
  H_ge_c₁ : r iH = r (iθ 7) + r is2
  H_ge_c₂ : r iH = 4 * r ih + r (iθ 8) + r is3
  E1 : r (iE 1) = r (iθ 0) * r iH
  E2 : r (iE 2) = r (iθ 1) * r iH
  E3 : r (iE 3) = r (iθ 2) * r iH
  E4 : r (iE 4) = r (iθ 3) * r iH
  z_eq : r iz = 1 + r ib * r iqz
  z_lt : r iz + r isz + 1 + r ib = r iB
  mask0 : r iB * r (iM 0) + r ib + r (iD 1) = r (iM 0) + r ib * r (iD 1) + 1
  word0 : r (iU 0) + r ib * r (iq 0) = r iz + r iB * r (iq 0)
  lt0 : r (iU 0) + r (isU 0) + 1 = r iL
  mask1 : r (iD 1) * r (iM 1) + r ib + r (iD 2) = r (iM 1) + r ib * r (iD 2) + 1
  word1 : r (iU 1) + r ib * r (iq 1) = r iz + r (iD 1) * r (iq 1)
  lt1 : r (iU 1) + r (isU 1) + 1 = r iL
  mask2 : r (iD 2) * r (iM 2) + r ib + r (iD 3) = r (iM 2) + r ib * r (iD 3) + 1
  word2 : r (iU 2) + r ib * r (iq 2) = r iz + r (iD 2) * r (iq 2)
  lt2 : r (iU 2) + r (isU 2) + 1 = r iL
  mask3 : r (iD 3) * r (iM 3) + r ib + r (iD 4) = r (iM 3) + r ib * r (iD 4) + 1
  word3 : r (iU 3) + r ib * r (iq 3) = r iz + r (iD 3) * r (iq 3)
  lt3 : r (iU 3) + r (isU 3) + 1 = r iL
  mask4 : r iB * r (iM 4) + r (iθ 4) + r iL = r (iM 4) + r (iθ 4) * r iL + 1
  word4 : r (iU 4) + r (iθ 4) * r (iq 4) = r (iθ 5) + r iB * r (iq 4)
  lt4 : r (iU 4) + r (isU 4) + 1 = r iL
  tu3 : r (itu 3) = r (iU 3) + r iL * r (iU 4)
  tu2 : r (itu 2) = r (iU 2) + r iL * r (itu 3)
  tu1 : r (itu 1) = r (iU 1) + r iL * r (itu 2)
  u_eq : r iu = r (iU 0) + r iL * r (itu 1)
  tm3 : r (itm 3) = r (iM 3) + r iL * r (iM 4)
  tm2 : r (itm 2) = r (iM 2) + r iL * r (itm 3)
  tm1 : r (itm 1) = r (iM 1) + r iL * r (itm 2)
  m_eq : r im = r (iM 0) + r iL * r (itm 1)
  mp1 : r imp1 = r im + 1
  T1 : r iT1 = r iT + 1
  divQ : r iP = r iQ * r iα + r iρ
  ltQ : r iρ + r isρ + 1 = r iQ
  divT : r iα = r iT * r iβ + r idg
  ltT : r idg + r isd + 1 = r iT
  odd : r idg = 2 * r ie + 1
  divS : r (iU 0) + r iqS = r iB * r iqS + r iS
  ltS : r iS + r isS + 2 = r iB
  N_eq : r iN * r iB = r iL
  p1 : r (ip 1) = r (iU 0) * r (iU 1)
  p2 : r (ip 2) = r (ip 1) * r (iU 2)
  p3 : r (ip 3) = r (ip 2) * r (iU 3)
  Pi : r iPi = r (ip 3) * r (iU 4)
  divN : r iPi = r iN * r iγ + r iρ₁
  ltN : r iρ₁ + r is4 + 1 = r iN
  divB : r iγ = r iB * r iδ + r iwd
  ltB : r iwd + r is5 + 1 = r iB
  S2 : r iS2 = r iS * r iS
  S4 : r iS4 = r iS2 * r iS2
  digit : r iwd = r (iθ 6) * r iS4
  pins : ∀ j < θ.length, r (iθ j) = θ.getD j 0

theorem pins_holds_iff (θ : List ℕ) (r : ℕ → ℕ) :
    (pins θ).Holds r ↔ ∀ j < θ.length, r (iθ j) = θ.getD j 0 := by
  constructor
  · intro h j hj
    have := h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    simp only [QuadEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
    omega
  · intro h q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have := h j (List.mem_range.1 hj)
    simp only [QuadEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem holds_mainSys_pins_iff (θ : List ℕ) (r : ℕ → ℕ) :
    (mainSys ++ pins θ).Holds r ↔ MainSpec θ r := by
  rw [QuadSystem.holds_append, pins_holds_iff, mainSpec_iff]
  simp only [mainSys, QuadSystem.Holds, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, QuadEq.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    and_assoc]
  repeat' refine and_congr ?_ ?_
  all_goals first | exact Iff.rfl | exact eq_zero_iff_of_eq_natCast_sub (by push_cast; ring)

/-- The facts certified by the nine power gadgets. -/
@[mk_iff] structure PowFacts (r : ℕ → ℕ) : Prop where
  b : 0 < r iTwo ∧ 0 < r ih ∧ r iTwo ^ r ih = r ib
  B : 0 < r iTwo ∧ 0 < r iH ∧ r iTwo ^ r iH = r iB
  D1 : 0 < r iTwo ∧ 0 < r (iE 1) ∧ r iTwo ^ r (iE 1) = r (iD 1)
  D2 : 0 < r iTwo ∧ 0 < r (iE 2) ∧ r iTwo ^ r (iE 2) = r (iD 2)
  D3 : 0 < r iTwo ∧ 0 < r (iE 3) ∧ r iTwo ^ r (iE 3) = r (iD 3)
  D4 : 0 < r iTwo ∧ 0 < r (iE 4) ∧ r iTwo ^ r (iE 4) = r (iD 4)
  T : 0 < r iTwo ∧ 0 < r imp1 ∧ r iTwo ^ r imp1 = r iT
  P : 0 < r iT1 ∧ 0 < r im ∧ r iT1 ^ r im = r iP
  Q : 0 < r iT ∧ 0 < r iu ∧ r iT ^ r iu = r iQ

theorem mainSys_varsLT : mainSys.VarsLT mainCount := by
  decide

theorem mainSys_products : mainSys.products = 47 := by
  rfl

theorem pins_varsLT {θ : List ℕ} (hθ : θ.length = 9) : (pins θ).VarsLT mainCount := by
  intro q hq
  simp only [pins, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.mem_singleton,
    forall_eq, true_and]
  simp only [iθ, mainCount]
  omega

theorem pins_products (θ : List ℕ) : (pins θ).products = 0 := by
  simp [pins, QuadSystem.products, Function.comp_def]

theorem gadgets_wellPlaced : QuadSystem.WellPlaced mainCount gadgets := by
  simp only [QuadSystem.WellPlaced, gadgets, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨powSys_varsLT, by decide, by decide⟩

theorem soluble_regSystem_iff {θ : List ℕ} (hθ : θ.length = 9) :
    (regSystem θ).Soluble ↔ ∃ r : ℕ → ℕ, MainSpec θ r ∧ PowFacts r := by
  rw [regSystem, QuadSystem.soluble_append_assemble
    (QuadSystem.varsLT_append.2 ⟨mainSys_varsLT, pins_varsLT hθ⟩) gadgets_wellPlaced]
  refine exists_congr fun r => and_congr (holds_mainSys_pins_iff θ r) ?_
  simp only [gadgets, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, List.map_cons, List.map_nil, powSys_holdsAt, powFacts_iff]

theorem small_regSystem {θ : List ℕ} (hθ : θ.length = 9) : (regSystem θ).Small := by
  have hmain := QuadSystem.varsLT_append.2 ⟨mainSys_varsLT, pins_varsLT hθ⟩
  refine (QuadSystem.small_iff _).2 ⟨?_, ?_⟩
  · have h := QuadSystem.varsLT_append_assemble hmain gadgets_wellPlaced
    have hend : QuadSystem.assembleEnd mainCount gadgets = 435 := by rfl
    rw [hend] at h
    exact h.mono (by norm_num)
  · rw [regSystem, QuadSystem.products_append_assemble, QuadSystem.products_append,
      mainSys_products, pins_products]
    simp [gadgets, powSys_products]

/-! ### Computability -/

theorem primrec_pins : Primrec pins := by
  have hg : Primrec₂ fun (θ : List ℕ) (j : ℕ) =>
      ((([] : List (ℤ × ℕ × ℕ)), [((1 : ℤ), iθ j)], -((θ.getD j 0 : ℕ) : ℤ)) : QuadEq) :=
    Primrec₂.mk <| Primrec.pair (Primrec.const _) <| Primrec.pair
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1)
        (Primrec.nat_add.comp (Primrec.const 75) Primrec.snd)) (Primrec.const []))
      (Primrec.int_neg.comp (Primrec.int_natCast.comp
        ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd)))
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) hg).of_eq fun θ => rfl

theorem primrec_packParams : Primrec packParams := by
  have hK : Primrec fun d : ℕ × ℕ × List ℕ => d.1 := Primrec.fst
  have hKe (e : ℕ) : Primrec fun d : ℕ × ℕ × List ℕ => d.1 ^ e :=
    Primrec.nat_pow.comp hK (Primrec.const e)
  have hl : Primrec fun d : ℕ × ℕ × List ℕ => d.2.2.sum.size + 1 :=
    Primrec.succ.comp (Primrec.nat_size.comp (Primrec.list_sum (Primrec.snd.comp Primrec.snd)))
  have hb₀ : Primrec fun d : ℕ × ℕ × List ℕ => 2 ^ (d.2.2.sum.size + 1) :=
    Primrec.nat_pow.comp (Primrec.const 2) hl
  have hz₀ : Primrec fun d : ℕ × ℕ × List ℕ => horner (2 ^ (d.2.2.sum.size + 1)) d.2.2 :=
    (Primrec.list_foldl (h := fun d p => p.1 * 2 ^ (d.2.2.sum.size + 1) + p.2)
      (Primrec.snd.comp Primrec.snd) (Primrec.const 0) <| Primrec₂.mk <|
        Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
          (hb₀.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)).of_eq fun _ => rfl
  exact (Primrec.list_cons.comp hK <| Primrec.list_cons.comp (hKe 2) <|
    Primrec.list_cons.comp (hKe 3) <| Primrec.list_cons.comp (hKe 4) <|
    Primrec.list_cons.comp hb₀ <| Primrec.list_cons.comp hz₀ <|
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) <|
    Primrec.list_cons.comp (Primrec.succ.comp (Primrec.nat_mul.comp (hKe 4) hl)) <|
    Primrec.list_cons.comp (Primrec.nat_add.comp (hKe 4) hl) (Primrec.const [])).of_eq
    fun d => rfl

/-- The packing map is primitive recursive. -/
theorem primrec_pack : Primrec pack :=
  (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const mainSys)
    (primrec_pins.comp primrec_packParams)) (Primrec.const _)).of_eq fun _ => rfl

end Packing

end PosetLaws.Undecidability
