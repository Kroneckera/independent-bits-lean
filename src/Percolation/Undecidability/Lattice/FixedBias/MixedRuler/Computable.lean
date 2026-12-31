/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Defs

/-!
# Primitive recursion and the singular case

Outline: `GUIDE.md` §10.17. All four certificate fields may vary computably with the input.
When the common mixed difference vanishes, only nonnegative terms survive.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

section Primrec

variable {α : Type*} [Primcodable α]

/-- Fixed powers of natural coefficients, viewed as integers. -/
private theorem primrec_int_pow_nat {f : α → ℕ} (hf : Primrec f) (k : ℕ) :
    Primrec fun x => ((f x : ℤ) ^ k) := by
  have h : (fun x => (f x : ℤ) ^ k) = fun x => ((f x ^ k : ℕ) : ℤ) := by
    ext x; simp
  rw [h]
  have hpow : Primrec fun x => f x ^ k := by primrec
  primrec

private theorem primrec_modulus {param : α → MixedRulerParam} {i : α → ℕ}
    (hp : Primrec param) (hi : Primrec i) :
    Primrec fun x => modulus (param x) (i x) := by
  have hget : Primrec fun x => (param x).moduli[i x]? :=
    Primrec.list_getElem?.comp (MixedRulerParam.primrec_moduli hp) hi
  have h : (fun x => modulus (param x) (i x)) =
      fun x => Option.casesOn ((param x).moduli[i x]?) 3 id := by
    ext x
    unfold modulus
    cases (param x).moduli[i x]? <;> rfl
  rw [h]
  exact Primrec.option_casesOn hget (Primrec.const 3) Primrec.snd

private theorem primrec_halfMod {param : α → MixedRulerParam} {i : α → ℕ}
    (hp : Primrec param) (hi : Primrec i) :
    Primrec fun x => halfMod (param x) (i x) := by
  have hm := primrec_modulus hp hi
  unfold halfMod
  primrec

private theorem primrec_prodMod {param : α → MixedRulerParam} {b : α → ℕ}
    (hp : Primrec param) (hb : Primrec b) :
    Primrec fun x => prodMod (param x) (b x) := by
  have hmap : Primrec fun x => (List.range (b x)).map (modulus (param x)) :=
    Primrec.list_map (Primrec.list_range.comp hb)
      (primrec_modulus (hp.comp Primrec.fst) Primrec.snd)
  unfold prodMod
  primrec

private theorem primrec_coMod {param : α → MixedRulerParam} {b i : α → ℕ}
    (hp : Primrec param) (hb : Primrec b) (hi : Primrec i) :
    Primrec fun x => coMod (param x) (b x) (i x) := by
  have hmap : Primrec fun x =>
      (List.range (b x)).map (fun j => if j = i x then 1 else modulus (param x) j) :=
    Primrec.list_map (Primrec.list_range.comp hb)
      (Primrec.ite (Primrec.eq.comp Primrec.snd (hi.comp Primrec.fst))
        (Primrec.const 1) (primrec_modulus (hp.comp Primrec.fst) Primrec.snd))
  unfold coMod
  primrec

private theorem primrec_qPoly {b : α → ℕ} (hb : Primrec b) : Primrec fun x => qPoly (b x) := by
  unfold qPoly pPoly p'Poly tAX tBX
  primrec

private theorem primrec_xSumPoly {b : α → ℕ} (hb : Primrec b) :
    Primrec fun x => xSumPoly (b x) := by
  unfold xSumPoly tXY tAY
  primrec

private theorem primrec_argPoly {param : α → MixedRulerParam} {b i : α → ℕ}
    (hp : Primrec param) (hb : Primrec b) (hi : Primrec i) :
    Primrec fun x => argPoly (param x) (b x) (i x) := by
  have hmod := primrec_modulus hp hi
  have hhalf := primrec_halfMod hp hi
  have hco := primrec_coMod hp hb hi
  unfold argPoly wPoly tXZ tXY tAZ tAY
  primrec

private theorem primrec_gHomPoly {param : α → MixedRulerParam} {b g : α → ℕ} {D : α → PolyList ℕ}
    (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) (hD : Primrec D) :
    Primrec fun x => gHomPoly (param x) (b x) (g x) (D x) := by
  have hprod := primrec_prodMod hp hb
  have hterm : Primrec fun y : α × (ℤ × List ℕ) =>
      PolyList.smul (y.2.1 * ((prodMod (param y.1) (b y.1) ^ (g y.1 - y.2.2.length) : ℕ) : ℤ))
        (PolyList.mul (PolyList.pow sPoly (max (g y.1) 3 - y.2.2.length))
          (PolyList.prod (y.2.2.map (argPoly (param y.1) (b y.1))))) := by
    have hcoeff : Primrec fun y : α × (ℤ × List ℕ) =>
        y.2.1 * ((prodMod (param y.1) (b y.1) ^ (g y.1 - y.2.2.length) : ℕ) : ℤ) := by
      have hm : Primrec fun y : α × (ℤ × List ℕ) =>
          (prodMod (param y.1) (b y.1) ^ (g y.1 - y.2.2.length) : ℕ) := by
        have hp1 : Primrec fun y : α × (ℤ × List ℕ) => prodMod (param y.1) (b y.1) :=
          hprod.comp Primrec.fst
        have hg1 : Primrec fun y : α × (ℤ × List ℕ) => g y.1 := hg.comp Primrec.fst
        primrec
      primrec
    have hsp : Primrec fun y : α × (ℤ × List ℕ) =>
        PolyList.pow sPoly (max (g y.1) 3 - y.2.2.length) := by
      have hs : Primrec fun _ : α × (ℤ × List ℕ) => sPoly := Primrec.const _
      have hexp : Primrec fun y : α × (ℤ × List ℕ) => max (g y.1) 3 - y.2.2.length := by
        have hg1 : Primrec fun y : α × (ℤ × List ℕ) => g y.1 := hg.comp Primrec.fst
        primrec
      exact PolyList.primrec_pow hs hexp
    have hmap : Primrec fun y : α × (ℤ × List ℕ) =>
        y.2.2.map (argPoly (param y.1) (b y.1)) :=
      Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (primrec_argPoly (hp.comp (Primrec.fst.comp Primrec.fst))
          (hb.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
    exact PolyList.primrec_smul hcoeff (PolyList.primrec_mul hsp (PolyList.primrec_prod hmap))
  unfold gHomPoly
  exact Primrec.list_flatMap hD hterm

private theorem primrec_jHomPoly {param : α → MixedRulerParam} {b : α → ℕ}
    (hp : Primrec param) (hb : Primrec b) :
    Primrec fun x => jHomPoly (param x) (b x) := by
  have hprod := primrec_prodMod hp hb
  have hterm : Primrec fun y : α × ℕ =>
      ((wPoly y.2).sub (sPoly.smul (halfMod (param y.1) y.2 : ℤ))).smul
        ((2 * coMod (param y.1) (b y.1) y.2 : ℕ) : ℤ) := by
    have hc := primrec_coMod (hp.comp Primrec.fst) (hb.comp Primrec.fst) (Primrec.snd (β := ℕ))
    have hh := primrec_halfMod (hp.comp Primrec.fst) (Primrec.snd (β := ℕ))
    unfold wPoly tXZ tXY tAZ tAY
    primrec
  unfold jHomPoly
  exact PolyList.primrec_sub (Primrec.list_flatMap (Primrec.list_range.comp hb) hterm)
    (PolyList.primrec_smul (by primrec) (Primrec.const _))

private theorem primrec_heightBound {param : α → MixedRulerParam} {b g : α → ℕ}
    {D : α → PolyList ℕ} (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) (hD : Primrec D) :
    Primrec fun x => heightBound (param x) (b x) (g x) (D x) := by
  have hprod := primrec_prodMod hp hb
  unfold heightBound
  primrec

private theorem primrec_anchorPenalty {param : α → MixedRulerParam} {b g : α → ℕ}
    {D : α → PolyList ℕ} (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) (hD : Primrec D) :
    Primrec fun x => anchorPenalty (param x) (b x) (g x) (D x) := by
  have hQ := primrec_qPoly hb
  have hH16 : Primrec fun x => (heightBound (param x) (b x) (g x) (D x) : ℤ) ^ 16 :=
    primrec_int_pow_nat (primrec_heightBound hp hb hg hD) 16
  have hqden2 : Primrec fun x => ((param x).unitApprox.den : ℤ) ^ 2 :=
    primrec_int_pow_nat (Primrec.rat_den.comp (MixedRulerParam.primrec_unitApprox hp)) 2
  have hM2 : Primrec fun x => ((param x).penalty : ℤ) ^ 2 :=
    primrec_int_pow_nat (MixedRulerParam.primrec_penalty hp) 2
  unfold anchorPenalty
  dsimp only
  primrec

private theorem primrec_ratioPenalty {param : α → MixedRulerParam} {b g : α → ℕ}
    (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) :
    Primrec fun x => ratioPenalty (param x) (b x) (g x) := by
  have hQ := primrec_qPoly hb
  have hx := primrec_xSumPoly hb
  have hqden2 :=
    primrec_int_pow_nat (Primrec.rat_den.comp (MixedRulerParam.primrec_unitApprox hp)) 2
  have hM2 := primrec_int_pow_nat (MixedRulerParam.primrec_penalty hp) 2
  unfold ratioPenalty
  dsimp only
  primrec

private theorem primrec_arithmeticReward {param : α → MixedRulerParam} {b g : α → ℕ}
    {D : α → PolyList ℕ} (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) (hD : Primrec D) :
    Primrec fun x => arithmeticReward (param x) (b x) (g x) (D x) := by
  have hQ := primrec_qPoly hb
  have hgH := primrec_gHomPoly hp hb hg hD
  have hjH := primrec_jHomPoly hp hb
  have hP : Primrec fun x => pPoly (b x) := by unfold pPoly tAX; primrec
  have hP' : Primrec fun x => p'Poly (b x) := by unfold p'Poly tBX; primrec
  have hqden2 : Primrec fun x => ((param x).unitApprox.den : ℤ) ^ 2 :=
    primrec_int_pow_nat (Primrec.rat_den.comp (MixedRulerParam.primrec_unitApprox hp)) 2
  unfold arithmeticReward
  dsimp only
  primrec

/-- **The mixed-ruler compiler is primitive recursive** in `(param, b, g, D)`. -/
@[fun_prop]
theorem primrec_mixedRulerPoly {param : α → MixedRulerParam} {b g : α → ℕ} {D : α → PolyList ℕ}
    (hp : Primrec param) (hb : Primrec b) (hg : Primrec g) (hD : Primrec D) :
    Primrec fun x => mixedRulerPoly (param x) (b x) (g x) (D x) :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_anchorPenalty hp hb hg hD) (primrec_ratioPenalty hp hb hg))
    (primrec_arithmeticReward hp hb hg hD)

end Primrec

/-- When `s = 0` and all pair readings are nonnegative, `mixedRulerPoly` evaluates to `≥ 0`. -/
theorem eval_mixedRulerPoly_nonneg_of_s_eq_zero (param : MixedRulerParam) (b g : ℕ)
    (D : PolyList ℕ) {μ : ℕ × ℕ → ℝ} (hμ : ∀ e, 0 ≤ μ e) (hs : sPoly.eval μ = 0) :
    0 ≤ (mixedRulerPoly param b g D).eval μ := by
  have hl3 : 3 ≤ max g 3 := le_max_right g 3
  have h2l : 2 * max g 3 ≠ 0 := by omega
  have h2l2 : 2 * max g 3 - 2 ≠ 0 := by omega
  have h2l_p2 : 2 * max g 3 + 2 ≠ 0 := by omega
  have hQ : 0 ≤ (qPoly b).eval μ := by
    rw [qPoly, PolyList.eval_append, pPoly, p'Poly, PolyList.eval_prod, PolyList.eval_prod]
    apply add_nonneg <;> apply List.prod_nonneg <;>
      simp only [List.map_map, Function.comp_def, tAX, tBX, PolyList.eval_var] <;>
      exact List.forall_mem_map.2 fun _ _ => hμ _
  have hs0 : (PolyList.pow sPoly (2 * max g 3)).eval μ = 0 := by
    rw [PolyList.eval_pow, hs, zero_pow h2l]
  have hs2 : (PolyList.pow sPoly (2 * max g 3 - 2)).eval μ = 0 := by
    rw [PolyList.eval_pow, hs, zero_pow h2l2]
  have hs_p2 : (PolyList.pow sPoly (2 * max g 3 + 2)).eval μ = 0 := by
    rw [PolyList.eval_pow, hs, zero_pow h2l_p2]
  unfold mixedRulerPoly anchorPenalty ratioPenalty arithmeticReward
  dsimp only
  simp only [PolyList.eval_append, PolyList.eval_smul, PolyList.eval_mul, hs0, hs2, hs_p2,
    mul_zero, zero_mul, add_zero, zero_add, PolyList.eval_pow]
  push_cast
  rw [hs]
  positivity

end Percolation.Lattice.MixedRuler
