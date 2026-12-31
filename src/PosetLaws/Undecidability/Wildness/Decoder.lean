/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Statements
public import PosetLaws.Tools.NumberTheory.Multiplicity
public import ComputableAnalysis.Computability.Primrec.Nat

/-!
# The one-cap decoder

Statement 3 of the wildness readers, the decoder part (`OneCapDecoder`): for `M > 0` and
`c > 0` one computable prefix machine `oneCapDec M c` reads, from an address `j` and a Cauchy
name of `x`, the value `v₂(Y)/(2M - 1) - 2j - 1` of the integer `Y` nearest to
`Θ = (c / x)^(1/(4M))`, and halts exactly when `x > 0`, on the promise that `Θ` is within `1/4`
of an integer (`oneCapDecoder`).

The machine searches, at the last term `q` of a prefix of length `n`, the least `Y < n` with a
rational certificate `OneCapCert M c (n - 1) q Y`: `c (Y + 1/2)^(-4M) < q - 2^(1-n)` and, if
`Y > 0`, `q + 2^(1-n) < c (Y - 1/2)^(-4M)`. A certificate forces `x > 0` and `round Θ = Y`
(`round_oneCapTheta_eq_of_oneCapCert`), and under the promise the terms of a Cauchy name certify
`round Θ` from some index on (`exists_forall_oneCapCert`). The value `v₂(Y)` is a bounded search
(`Nat.multiplicity_eq_findGreatest`), so the machine is primitive recursive.

Outline: GUIDE.md §11.12.
-/

@[expose] public section

open Set

namespace PosetLaws.Undecidability.Wildness

/-! ### The one-cap value and inequalities for `Θ` -/

section Theta

variable {M : ℕ} {c : ℚ} {x s : ℝ}

/-- `Θ = (c / x)^(1/(4M))` is positive for `c, x > 0`. -/
theorem oneCapTheta_pos (hc : 0 < c) (hx : 0 < x) : 0 < oneCapTheta M c x := by
  unfold oneCapTheta
  exact Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hc) hx) _

/-- `Θ^(4M) = c / x` for `c, x > 0`. -/
theorem oneCapTheta_pow_eq (hM : 0 < M) (hc : 0 < c) (hx : 0 < x) :
    oneCapTheta M c x ^ (4 * M) = (c : ℝ) / x := by
  have hcx : (0 : ℝ) ≤ (c : ℝ) / x := div_nonneg (by exact_mod_cast hc.le) hx.le
  have h := Real.rpow_inv_natCast_pow hcx (show 4 * M ≠ 0 by omega)
  unfold oneCapTheta
  exact_mod_cast h

/-- For `s > 0`: `Θ < s` iff `c / s^(4M) < x`. -/
theorem oneCapTheta_lt_iff (hM : 0 < M) (hc : 0 < c) (hx : 0 < x) (hs : 0 < s) :
    oneCapTheta M c x < s ↔ (c : ℝ) / s ^ (4 * M) < x := by
  have hΘ := oneCapTheta_pos (M := M) hc hx
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [← pow_lt_pow_iff_left₀ hΘ.le hs.le (show 4 * M ≠ 0 by omega),
    oneCapTheta_pow_eq hM hc hx, div_lt_iff₀ hx, div_lt_iff₀ (pow_pos hs _)]
  constructor <;> intro h <;> linarith

/-- For `s > 0`: `s < Θ` iff `x < c / s^(4M)`. -/
theorem lt_oneCapTheta_iff (hM : 0 < M) (hc : 0 < c) (hx : 0 < x) (hs : 0 < s) :
    s < oneCapTheta M c x ↔ x < (c : ℝ) / s ^ (4 * M) := by
  have hΘ := oneCapTheta_pos (M := M) hc hx
  rw [← pow_lt_pow_iff_left₀ hs.le hΘ.le (show 4 * M ≠ 0 by omega),
    oneCapTheta_pow_eq hM hc hx, lt_div_iff₀ hx, lt_div_iff₀ (pow_pos hs _)]
  constructor <;> intro h <;> linarith

end Theta

/-! ### The decoder -/

/-- The certificate, read from an approximation `q` of `x` within `2^(-t)`, that `x` lies strictly
between `c (Y + 1/2)^(-4M)` and `c (Y - 1/2)^(-4M)` (only the lower bound when `Y = 0`); then
the integer nearest to `Θ = (c / x)^(1/(4M))` is `Y`. Rational arithmetic only. -/
def OneCapCert (M : ℕ) (c : ℚ) (t : ℕ) (q : ℚ) (Y : ℕ) : Prop :=
  c / ((Y : ℚ) + 1 / 2) ^ (4 * M) < q - ((2 : ℚ) ^ t)⁻¹ ∧
    (Y = 0 ∨ q + ((2 : ℚ) ^ t)⁻¹ < c / ((Y : ℚ) - 1 / 2) ^ (4 * M))

instance (M : ℕ) (c : ℚ) (t : ℕ) (q : ℚ) (Y : ℕ) : Decidable (OneCapCert M c t q Y) := by
  unfold OneCapCert
  infer_instance

/-- The output `v₂(Y)/(2M - 1) - 2j - 1` of the decoder at the address `j` for the integer `Y`,
with `v₂(Y)` computed as the greatest `k ≤ Y` with `2^k ∣ Y`. -/
def oneCapOut (M j Y : ℕ) : ℚ :=
  (Nat.findGreatest (fun k => 2 ^ k ∣ Y) Y : ℚ) / (2 * M - 1) - 2 * j - 1

/-- One step of the decoder: with the approximation `q` of precision `2^(-(n-1))`, the least
`Y < n` with a certificate, and its output. -/
def oneCapSearch (M : ℕ) (c : ℚ) (j n : ℕ) (q : ℚ) : Option ℚ :=
  if (List.range n).findIdx (fun Y => decide (OneCapCert M c (n - 1) q Y)) < n then
    some (oneCapOut M j ((List.range n).findIdx fun Y => decide (OneCapCert M c (n - 1) q Y)))
  else none

/-- The prefix machine of the decoder: on the address `j` and a prefix `[q₀, …, q_{n-1}]` of a
Cauchy name, it looks for a certificate `Y < n` from the last term `q_{n-1}`. -/
def oneCapDec (M : ℕ) (c : ℚ) (j : ℕ) (L : List ℚ) : Option ℚ :=
  L[L.length - 1]?.bind (oneCapSearch M c j L.length)

/-- The certificate is a primitive recursive relation. -/
theorem primrecRel_oneCapCert (M : ℕ) (c : ℚ) :
    PrimrecRel fun (x : ℕ × ℚ) (Y : ℕ) => OneCapCert M c x.1 x.2 Y := by
  have hY : Primrec fun p : (ℕ × ℚ) × ℕ => ((p.2 : ℕ) : ℚ) :=
    Primrec.rat_natCast.comp Primrec.snd
  have hT : Primrec fun p : (ℕ × ℚ) × ℕ => ((2 : ℚ) ^ p.1.1)⁻¹ :=
    Primrec.rat_inv_two_pow.comp (Primrec.fst.comp Primrec.fst)
  have hQ : Primrec fun p : (ℕ × ℚ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have hC : Primrec fun _ : (ℕ × ℚ) × ℕ => c := Primrec.const c
  have hK : Primrec fun _ : (ℕ × ℚ) × ℕ => 4 * M := Primrec.const _
  have hH : Primrec fun _ : (ℕ × ℚ) × ℕ => (1 / 2 : ℚ) := Primrec.const _
  have hUp : Primrec fun p : (ℕ × ℚ) × ℕ => ((p.2 : ℕ) : ℚ) + 1 / 2 :=
    Primrec.rat_add.comp hY hH
  have hDn : Primrec fun p : (ℕ × ℚ) × ℕ => ((p.2 : ℕ) : ℚ) - 1 / 2 :=
    Primrec.rat_sub.comp hY hH
  have hL : Primrec fun p : (ℕ × ℚ) × ℕ => c / (((p.2 : ℕ) : ℚ) + 1 / 2) ^ (4 * M) :=
    Primrec.rat_div.comp hC (Primrec.rat_pow.comp hUp hK)
  have hR : Primrec fun p : (ℕ × ℚ) × ℕ => c / (((p.2 : ℕ) : ℚ) - 1 / 2) ^ (4 * M) :=
    Primrec.rat_div.comp hC (Primrec.rat_pow.comp hDn hK)
  have h1 : PrimrecPred fun p : (ℕ × ℚ) × ℕ =>
      c / (((p.2 : ℕ) : ℚ) + 1 / 2) ^ (4 * M) < p.1.2 - ((2 : ℚ) ^ p.1.1)⁻¹ :=
    Primrec.rat_lt.comp hL (Primrec.rat_sub.comp hQ hT)
  have h0 : PrimrecPred fun p : (ℕ × ℚ) × ℕ => p.2 = 0 :=
    Primrec.eq.comp Primrec.snd (Primrec.const 0)
  have h2 : PrimrecPred fun p : (ℕ × ℚ) × ℕ =>
      p.1.2 + ((2 : ℚ) ^ p.1.1)⁻¹ < c / (((p.2 : ℕ) : ℚ) - 1 / 2) ^ (4 * M) :=
    Primrec.rat_lt.comp (Primrec.rat_add.comp hQ hT) hR
  exact PrimrecPred.and h1 (PrimrecPred.or h0 h2)

/-- The divisibility `2 ^ k ∣ Y` is a primitive recursive relation. -/
theorem primrecRel_pow_dvd : PrimrecRel fun (Y k : ℕ) => 2 ^ k ∣ Y := by
  have h : PrimrecPred fun p : ℕ × ℕ => p.1 % 2 ^ p.2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst
      (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 0)
  obtain ⟨_, hh⟩ := h
  exact ⟨inferInstance, Primrec.of_eq hh fun p => by simp [Nat.dvd_iff_mod_eq_zero]⟩

/-- The output of the decoder at the address `j` and the integer `Y` is primitive recursive. -/
theorem primrec₂_oneCapOut (M : ℕ) : Primrec₂ (oneCapOut M) := by
  have hg : Primrec fun Y : ℕ => Nat.findGreatest (fun k => 2 ^ k ∣ Y) Y :=
    Primrec.nat_findGreatest (p := fun Y k => 2 ^ k ∣ Y) Primrec.id primrecRel_pow_dvd
  have hG : Primrec fun p : ℕ × ℕ => ((Nat.findGreatest (fun k => 2 ^ k ∣ p.2) p.2 : ℕ) : ℚ) :=
    Primrec.rat_natCast.comp (hg.comp Primrec.snd)
  have hJ : Primrec fun p : ℕ × ℕ => ((p.1 : ℕ) : ℚ) := Primrec.rat_natCast.comp Primrec.fst
  have h1 : Primrec fun p : ℕ × ℕ => ((Nat.findGreatest (fun k => 2 ^ k ∣ p.2) p.2 : ℕ) : ℚ) /
      (2 * (M : ℚ) - 1) := Primrec.rat_div.comp hG (Primrec.const _)
  have h2 : Primrec fun p : ℕ × ℕ => 2 * ((p.1 : ℕ) : ℚ) :=
    Primrec.rat_mul.comp (Primrec.const 2) hJ
  exact (Primrec.rat_sub.comp (Primrec.rat_sub.comp h1 h2) (Primrec.const 1)).of_eq
    fun p => rfl

/-- The search step of the decoder is primitive recursive, in the address, the length and the
approximation. -/
theorem primrec_oneCapSearch (M : ℕ) (c : ℚ) :
    Primrec fun a : (ℕ × ℕ) × ℚ => oneCapSearch M c a.1.1 a.1.2 a.2 := by
  have hn : Primrec fun a : (ℕ × ℕ) × ℚ => a.1.2 := Primrec.snd.comp Primrec.fst
  have hfY : Primrec fun x : ((ℕ × ℕ) × ℚ) × ℕ => (x.1.1.2 - 1, x.1.2) :=
    Primrec.pair (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const 1)) (Primrec.snd.comp Primrec.fst)
  have hgY : Primrec fun x : ((ℕ × ℕ) × ℚ) × ℕ => x.2 := Primrec.snd
  obtain ⟨_, hp⟩ : PrimrecPred fun x : ((ℕ × ℕ) × ℚ) × ℕ =>
      OneCapCert M c (x.1.1.2 - 1) x.1.2 x.2 := (primrecRel_oneCapCert M c).comp hfY hgY
  have hp' : Primrec₂ fun (a : (ℕ × ℕ) × ℚ) (Y : ℕ) => decide (OneCapCert M c (a.1.2 - 1) a.2 Y) :=
    Primrec.of_eq hp fun x => decide_eq_decide.2 Iff.rfl
  have hidx : Primrec fun a : (ℕ × ℕ) × ℚ =>
      (List.range a.1.2).findIdx (fun Y => decide (OneCapCert M c (a.1.2 - 1) a.2 Y)) :=
    Primrec.list_findIdx (f := fun a : (ℕ × ℕ) × ℚ => List.range a.1.2)
      (p := fun a Y => decide (OneCapCert M c (a.1.2 - 1) a.2 Y)) (Primrec.list_range.comp hn) hp'
  have hite : Primrec fun a : (ℕ × ℕ) × ℚ =>
      if (List.range a.1.2).findIdx (fun Y => decide (OneCapCert M c (a.1.2 - 1) a.2 Y)) < a.1.2
      then some (oneCapOut M a.1.1 ((List.range a.1.2).findIdx
        (fun Y => decide (OneCapCert M c (a.1.2 - 1) a.2 Y))))
      else none :=
    Primrec.ite (Primrec.nat_lt.comp hidx hn)
      (Primrec.option_some.comp ((primrec₂_oneCapOut M).comp (Primrec.fst.comp Primrec.fst) hidx))
      (Primrec.const none)
  exact hite.of_eq fun a => rfl

/-- The decoder is computable. -/
theorem computable₂_oneCapDec (M : ℕ) (c : ℚ) : Computable₂ (oneCapDec M c) := by
  have hL : Primrec fun p : ℕ × List ℚ => p.2 := Primrec.snd
  have hn : Primrec fun p : ℕ × List ℚ => p.2.length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp hL) (Primrec.const 1)
  have hget : Primrec₂ fun (L : List ℚ) (n : ℕ) => L[n]? := Primrec.list_getElem?
  have hf : Primrec fun p : ℕ × List ℚ => p.2[p.2.length - 1]? := hget.comp hL hn
  have harg : Primrec fun x : (ℕ × List ℚ) × ℚ => ((x.1.1, x.1.2.length), x.2) :=
    Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  have hg : Primrec₂ fun (p : ℕ × List ℚ) (q : ℚ) => oneCapSearch M c p.1 p.2.length q :=
    Primrec.comp (g := fun x : (ℕ × List ℚ) × ℚ => ((x.1.1, x.1.2.length), x.2))
      (primrec_oneCapSearch M c) harg
  have h : Primrec₂ (oneCapDec M c) := by
    unfold oneCapDec
    exact Primrec.option_bind hf hg
  exact h.to_comp

/-- An answer of the decoder on a prefix comes from a certificate at its last term. -/
theorem exists_oneCapCert_of_oneCapDec_eq_some {M : ℕ} {c : ℚ} {j n : ℕ} {φ : ℕ → ℚ}
    {v : ℚ} (h : oneCapDec M c j (seqPrefix φ n) = some v) :
    ∃ Y, OneCapCert M c (n - 1) (φ (n - 1)) Y ∧ v = oneCapOut M j Y := by
  unfold oneCapDec at h
  rw [length_seqPrefix] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnone : (seqPrefix φ 0)[0 - 1]? = none :=
      List.getElem?_eq_none (by simp)
    rw [hnone] at h
    cases h
  · have hlen : n - 1 < (seqPrefix φ n).length := by
      rw [length_seqPrefix]; omega
    have hget : (seqPrefix φ n)[n - 1]? = some (φ (n - 1)) := by
      rw [List.getElem?_eq_getElem hlen, getElem_seqPrefix]
    rw [hget] at h
    change oneCapSearch M c j n (φ (n - 1)) = some v at h
    unfold oneCapSearch at h
    split_ifs at h with hlt
    · have hlt' : (List.range n).findIdx (fun Y => decide (OneCapCert M c (n - 1) (φ (n - 1)) Y))
          < (List.range n).length := by
        rw [List.length_range]; exact hlt
      have key := List.findIdx_getElem (w := hlt')
      rw [List.getElem_range] at key
      exact ⟨_, by simpa using key, (Option.some.inj h).symm⟩

/-- A certificate `Y < n` at the last term of a prefix makes the decoder answer. -/
theorem isSome_oneCapDec_of_oneCapCert {M : ℕ} {c : ℚ} {j n Y : ℕ} {φ : ℕ → ℚ} (hn : 0 < n)
    (hY : Y < n) (h : OneCapCert M c (n - 1) (φ (n - 1)) Y) :
    (oneCapDec M c j (seqPrefix φ n)).isSome := by
  have hlen : n - 1 < (seqPrefix φ n).length := by
    rw [length_seqPrefix]; omega
  have hget : (seqPrefix φ n)[n - 1]? = some (φ (n - 1)) := by
    rw [List.getElem?_eq_getElem hlen, getElem_seqPrefix]
  unfold oneCapDec
  rw [length_seqPrefix, hget]
  change (oneCapSearch M c j n (φ (n - 1))).isSome
  unfold oneCapSearch
  have hex : ∃ Y' ∈ List.range n, decide (OneCapCert M c (n - 1) (φ (n - 1)) Y') = true :=
    ⟨Y, List.mem_range.2 hY, by simpa using h⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  rw [List.length_range] at hlt
  simp only [hlt, ↓reduceIte]
  rfl

/-- **Soundness of a certificate**: if `q` is within `2^(-t)` of `x` and certifies `Y`, then
`x > 0` and `Y` is the integer nearest to `Θ`. -/
theorem round_oneCapTheta_eq_of_oneCapCert {M : ℕ} (hM : 0 < M) {c : ℚ} (hc : 0 < c) {x : ℝ}
    {t : ℕ} {q : ℚ} {Y : ℕ} (hq : |(q : ℝ) - x| ≤ ((2 : ℝ) ^ t)⁻¹)
    (h : OneCapCert M c t q Y) : 0 < x ∧ round (oneCapTheta M c x) = Y := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) < (q : ℝ) - ((2 : ℝ) ^ t)⁻¹ := by
    have h0 : ((c / ((Y : ℚ) + 1 / 2) ^ (4 * M) : ℚ) : ℝ) < ((q - ((2 : ℚ) ^ t)⁻¹ : ℚ) : ℝ) :=
      Rat.cast_lt.2 h.1
    push_cast at h0
    exact h0
  have hq' := abs_le.1 hq
  have hYpos : (0 : ℝ) < (Y : ℝ) + 1 / 2 := by positivity
  have hlow : (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) < x := by linarith [hq'.2]
  have hxpos : 0 < x := by
    have : 0 < (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) := div_pos hc' (pow_pos hYpos _)
    linarith
  have hup : oneCapTheta M c x < (Y : ℝ) + 1 / 2 :=
    (oneCapTheta_lt_iff hM hc hxpos hYpos).2 hlow
  have hΘ := oneCapTheta_pos (M := M) hc hxpos
  refine ⟨hxpos, ?_⟩
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  by_cases hY0 : Y = 0
  · have hY' : (Y : ℝ) = 0 := by rw [hY0]; simp
    constructor <;> linarith
  · have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hY0
    have hx2 := h.2.resolve_left hY0
    have hx2' : x < (c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) := by
      have : (q : ℝ) + ((2 : ℝ) ^ t)⁻¹ < (c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) := by
        have h0 : ((q + ((2 : ℚ) ^ t)⁻¹ : ℚ) : ℝ) < ((c / ((Y : ℚ) - 1 / 2) ^ (4 * M) : ℚ) : ℝ) :=
          Rat.cast_lt.2 hx2
        push_cast at h0
        exact h0
      linarith [hq'.1]
    have hYm : (0 : ℝ) < (Y : ℝ) - 1 / 2 := by linarith
    have hlo : (Y : ℝ) - 1 / 2 < oneCapTheta M c x :=
      (lt_oneCapTheta_iff hM hc hxpos hYm).2 hx2'
    constructor <;> linarith

/-- **Completeness of the certificates**: if `x > 0` and `Θ` is within `1/4` of the integer `Y`
nearest to it, then the terms of a Cauchy name of `x` certify `Y` from some index on. -/
theorem exists_forall_oneCapCert {M : ℕ} (hM : 0 < M) {c : ℚ} (hc : 0 < c) {x : ℝ} (hx : 0 < x)
    (hΘ : |oneCapTheta M c x - round (oneCapTheta M c x)| < 1 / 4) {φ : ℕ → ℚ}
    (hφ : Real.IsCauchyName φ x) :
    ∃ t₀, ∀ t ≥ t₀, OneCapCert M c t (φ t) (round (oneCapTheta M c x)).toNat := by
  have hΘpos := oneCapTheta_pos (M := M) hc hx
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hround := abs_lt.1 hΘ
  have hr1 : (-1 : ℝ) < (round (oneCapTheta M c x) : ℝ) := by linarith [hround.2]
  have hr1' : (-1 : ℤ) < round (oneCapTheta M c x) := by exact_mod_cast hr1
  have hYcast : ((round (oneCapTheta M c x)).toNat : ℝ) = (round (oneCapTheta M c x) : ℝ) := by
    have h := Int.toNat_of_nonneg (show 0 ≤ round (oneCapTheta M c x) by omega)
    have h' : ((((round (oneCapTheta M c x)).toNat : ℕ) : ℤ) : ℝ)
        = ((round (oneCapTheta M c x) : ℤ) : ℝ) := by rw [h]
    exact_mod_cast h'
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = (round (oneCapTheta M c x)).toNat := ⟨_, rfl⟩
  rw [← hY]
  have hYr : (Y : ℝ) = (round (oneCapTheta M c x) : ℝ) := by rw [hY]; exact hYcast
  have hup : oneCapTheta M c x < (Y : ℝ) + 1 / 2 := by linarith [hround.2]
  have hs1 : (0 : ℝ) < (Y : ℝ) + 1 / 2 := by positivity
  have g1 : (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) < x :=
    (oneCapTheta_lt_iff hM hc hx hs1).1 hup
  have hA : 0 < x - (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) := by linarith
  obtain ⟨ε, hε, hεA, hεB⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < (x - (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M)) / 2
      ∧ (Y = 0 ∨ ε < ((c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) - x) / 2) := by
    by_cases hY0 : Y = 0
    · exact ⟨(x - (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M)) / 4, by linarith, by linarith, Or.inl hY0⟩
    · have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hY0
      have hYm : (0 : ℝ) < (Y : ℝ) - 1 / 2 := by linarith
      have hlo : (Y : ℝ) - 1 / 2 < oneCapTheta M c x := by linarith [hround.1]
      have g2 : x < (c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) :=
        (lt_oneCapTheta_iff hM hc hx hYm).1 hlo
      refine ⟨min ((x - (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M)) / 4)
        (((c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) - x) / 4), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), Or.inr ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨t₀, fun t ht => ?_⟩
  have he : ((2 : ℝ) ^ t)⁻¹ < ε := by
    have h1 : ((2 : ℝ) ^ t)⁻¹ = (1 / 2) ^ t := by rw [one_div_pow, one_div]
    rw [h1]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) ht₀
  have hq' := abs_le.1 (hφ t)
  refine ⟨?_, ?_⟩
  · have h1 : (c : ℝ) / ((Y : ℝ) + 1 / 2) ^ (4 * M) < (φ t : ℝ) - ((2 : ℝ) ^ t)⁻¹ := by
      linarith [hq'.1]
    have h1q : ((c / ((Y : ℚ) + 1 / 2) ^ (4 * M) : ℚ) : ℝ)
        < (((φ t - ((2 : ℚ) ^ t)⁻¹ : ℚ)) : ℝ) := by
      push_cast
      exact h1
    exact Rat.cast_lt.1 h1q
  · rcases hεB with h | h
    · exact Or.inl h
    · right
      have h2 : (φ t : ℝ) + ((2 : ℝ) ^ t)⁻¹ < (c : ℝ) / ((Y : ℝ) - 1 / 2) ^ (4 * M) := by
        linarith [hq'.2]
      have h2q : (((φ t + ((2 : ℚ) ^ t)⁻¹ : ℚ)) : ℝ)
          < ((c / ((Y : ℚ) - 1 / 2) ^ (4 * M) : ℚ) : ℝ) := by
        push_cast
        exact h2
      exact Rat.cast_lt.1 h2q

/-- **The decoder of statement 3**: for `M > 0` and `c > 0`, one computable prefix machine reads
from `j` and a Cauchy name of `x` the value `v₂(Y)/(2M - 1) - 2j - 1`, halting exactly when
`x > 0`, on the promise that `Θ` is within `1/4` of an integer. -/
theorem oneCapDecoder {M : ℕ} (hM : 0 < M) {c : ℚ} (hc : 0 < c) : OneCapDecoder M c := by
  refine ⟨oneCapDec M c, computable₂_oneCapDec M c, fun j x φ hφ hprom => ⟨?_, ?_⟩⟩
  · rw [evalPrefix_dom_iff]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨Y, hY, -⟩ := exists_oneCapCert_of_oneCapDec_eq_some hv
      exact (round_oneCapTheta_eq_of_oneCapCert hM hc (hφ (n - 1)) hY).1
    · intro hx
      obtain ⟨t₀, ht₀⟩ := exists_forall_oneCapCert hM hc hx (hprom hx) hφ
      exact ⟨max t₀ (round (oneCapTheta M c x)).toNat + 1,
        isSome_oneCapDec_of_oneCapCert (by omega) (by omega) (ht₀ _ (by omega))⟩
  · intro q hq
    obtain ⟨n, hn⟩ := exists_of_mem_evalPrefix hq
    obtain ⟨Y, hY, rfl⟩ := exists_oneCapCert_of_oneCapDec_eq_some hn
    obtain ⟨-, hround⟩ := round_oneCapTheta_eq_of_oneCapCert hM hc (hφ (n - 1)) hY
    rw [oneCapValue, hround, oneCapOut, padicValInt.of_nat,
      Nat.multiplicity_eq_findGreatest one_lt_two]

end PosetLaws.Undecidability.Wildness
