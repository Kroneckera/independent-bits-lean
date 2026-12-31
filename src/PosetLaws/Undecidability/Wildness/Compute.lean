/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Setting
public import PosetLaws.Undecidability.Wildness.Lipschitz
public import PosetLaws.Undecidability.CapCompiler.Modulus
public import PosetLaws.Tools.Analysis.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Tower
public import PosetLaws.Undecidability.Compactness.Main
public import PosetLaws.Undecidability.Compactness.RationalTest
public import ComputableAnalysis.Computability.Rat.MvPolynomial
public import ComputableAnalysis.Computability.Real.Bounds

/-!
# Computing the cap excess

The cap excess `D(δ) = A_f(δ) - A_f(0) - δ` of a rational polynomial objective `f` is a computable
real function of the rational cap `δ ∈ (0, 1/2]` (`CapExcessData.computableRealOn_capExcess`).

The bounds are read from a computable sequence of finite lists of rational finite-image laws
that are `1/(n+1)`-dense in `U(B_m)` in total variation (computable compactness): the maximum
`netMax` of `f` over the listed laws with top mass at most `δ` gives the lower bound
`excessLower`, and the TV-Lipschitz constant `B` of `f` with the cap modulus
`A_f(δ) - A_f(σ) ≤ B (1 - σ/δ) δ^(1/m)` (`CapExcessData`) gives the upper bound
`excessUpper`, with a gap `O(1/(n+1))`.

Outline: GUIDE.md §11.11.
-/

@[expose] public section

open Set MvPolynomial PosetLaws.Laws

namespace PosetLaws.Undecidability

/-- A rational polynomial at a rational vector is the cast of the rational evaluation. -/
theorem RatVec.aeval_toFun {P : Type*} [DecidableEq P] (f : MvPolynomial P ℚ) (q : RatVec P) :
    aeval q.toFun f = ((eval q.toRatFun f : ℚ) : ℝ) := by
  have hfun : q.toFun = algebraMap ℚ ℝ ∘ q.toRatFun :=
    funext fun a => (RatVec.cast_toRatFun q a).symm
  rw [hfun, aeval_algebraMap_apply, eq_ratCast]
  simp

namespace Wildness

variable {m : ℕ}

/-! ### Maxima over a finite list of rational vectors -/

/-- The largest value of `f` over the rational vectors of a list with top mass at most `δ`, or
`0` if there is none or all values are negative. -/
def netMax (f : MvPolynomial (Cube m) ℚ) (L : List (RatVec (Cube m))) (δ : ℚ) : ℚ :=
  ((L.filter fun q => q.toRatFun ⊤ ≤ δ).map fun q => eval q.toRatFun f).foldr max 0

/-- The maximum over a list is primitive recursive in the list and the cap. -/
theorem primrec₂_netMax (f : MvPolynomial (Cube m) ℚ) : Primrec₂ (netMax f) := by
  change Primrec fun p : List (RatVec (Cube m)) × ℚ => netMax f p.1 p.2
  have hT : Primrec fun p : RatVec (Cube m) × ℚ => RatVec.toRatFun p.1 ⊤ :=
    RatVec.primrec₂_toRatFun.comp Primrec.fst (Primrec.const (⊤ : Cube m))
  have hR : PrimrecRel fun (q : RatVec (Cube m)) (δ : ℚ) => q.toRatFun ⊤ ≤ δ :=
    Primrec.rat_le.comp hT Primrec.snd
  have hfilt : Primrec fun p : List (RatVec (Cube m)) × ℚ =>
      p.1.filter fun q => q.toRatFun ⊤ ≤ p.2 :=
    PrimrecRel.listFilter hR
  have hcoord : ∀ i : Cube m, Primrec fun x : (List (RatVec (Cube m)) × ℚ) × RatVec (Cube m) =>
      RatVec.toRatFun x.2 i := fun i =>
    RatVec.primrec₂_toRatFun.comp (Primrec.snd (α := List (RatVec (Cube m)) × ℚ)
      (β := RatVec (Cube m))) (Primrec.const i)
  have hev : Primrec fun x : (List (RatVec (Cube m)) × ℚ) × RatVec (Cube m) =>
      MvPolynomial.eval (fun i => RatVec.toRatFun x.2 i) f :=
    Primrec.mvPolynomial_eval f hcoord
  have hg : Primrec₂ fun (_ : List (RatVec (Cube m)) × ℚ) (q : RatVec (Cube m)) =>
      MvPolynomial.eval q.toRatFun f := hev
  have hmap : Primrec fun p : List (RatVec (Cube m)) × ℚ =>
      (p.1.filter fun q => q.toRatFun ⊤ ≤ p.2).map fun q => MvPolynomial.eval q.toRatFun f :=
    Primrec.list_map hfilt hg
  have hmax : Primrec₂ fun (_ : List (RatVec (Cube m)) × ℚ) (x : ℚ × ℚ) => max x.1 x.2 :=
    Primrec.rat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hmap (Primrec.const (0 : ℚ)) hmax).of_eq fun p => ?_
  simp [netMax]

/-- Each admissible vector of the list is below the maximum. -/
theorem le_netMax {f : MvPolynomial (Cube m) ℚ} {L : List (RatVec (Cube m))} {δ : ℚ}
    {q : RatVec (Cube m)} (hq : q ∈ L) (hδ : q.toRatFun ⊤ ≤ δ) :
    eval q.toRatFun f ≤ netMax f L δ := by
  unfold netMax
  exact List.le_max_of_le' 0
    (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, decide_eq_true hδ⟩, rfl⟩) le_rfl

/-- A list of rationals whose elements are real-bounded by `b ≥ 0` has its maximum (with `0`)
bounded by `b`. -/
private theorem foldr_max_le_of_le (l : List ℚ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ x ∈ l, (x : ℝ) ≤ b) :
    ((l.foldr max 0 : ℚ) : ℝ) ≤ b := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [Rat.cast_max]
    exact max_le (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The maximum is below every nonnegative real bound of the admissible vectors. -/
theorem netMax_le {f : MvPolynomial (Cube m) ℚ} {L : List (RatVec (Cube m))} {δ : ℚ} {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ q ∈ L, q.toRatFun ⊤ ≤ δ → (eval q.toRatFun f : ℝ) ≤ b) :
    (netMax f L δ : ℝ) ≤ b := by
  unfold netMax
  apply foldr_max_le_of_le _ b hb
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_filter] at hy
  exact h y hy.1 (of_decide_eq_true hy.2)

/-! ### The data used to compute the cap excess -/

/-- The facts about the objective `F(μ) = f(μ)` used to compute its cap excess `D`: `F` is
Lipschitz in total variation on `U(B_m)` with the constant `B`, `A_F(0) = 0`, and the cap modulus
`A_F(δ) - A_F(σ) ≤ B (1 - σ/δ) δ^(1/m)`; the maxima `A_F(δ)` are attained
(`CapExcessData.isGreatest`). -/
structure CapExcessData (f : MvPolynomial (Cube m) ℚ) (B : ℚ) : Prop where
  /-- The cube is nonempty: `m ≥ 1`. -/
  one_le : 1 ≤ m
  /-- The Lipschitz constant is nonnegative. -/
  nonneg : 0 ≤ B
  /-- `F` is `B`-Lipschitz in total variation on `U(B_m)`. -/
  lipschitz : ∀ μ ∈ closure (finiteImageLaws (Cube m)), ∀ ν ∈ closure (finiteImageLaws (Cube m)),
    |aeval μ f - aeval ν f| ≤ B * tvDist μ ν
  /-- `A_F(0) = 0`. -/
  capMax_zero : capMax (fun μ => aeval μ f) 0 = 0
  /-- The cap modulus. -/
  capMax_sub_le : ∀ σ δ : ℝ, 0 ≤ σ → σ ≤ δ → δ ≤ 1 → 0 < δ →
    capMax (fun μ => aeval μ f) δ - capMax (fun μ => aeval μ f) σ ≤
      B * (1 - σ / δ) * δ ^ ((m : ℝ)⁻¹)

/-- An objective with `A_F(0) = 0` has these data for some rational `B`: a rational polynomial is
Lipschitz in total variation, and the cap modulus holds. -/
theorem exists_capExcessData {f : MvPolynomial (Cube m) ℚ} (hm : 1 ≤ m)
    (h0 : capMax (fun μ => aeval μ f) 0 = 0) : ∃ B, CapExcessData f B := by
  obtain ⟨B, hB, hlip⟩ := exists_tvLipschitz_aeval f
  exact ⟨B, hm, hB, hlip, h0, fun σ δ hσ hσδ _ hδ => capMax_sub_capMax_le hm hlip hσ hσδ hδ⟩

namespace CapExcessData

variable {f : MvPolynomial (Cube m) ℚ} {B : ℚ} (h : CapExcessData f B)
include h

/-- The maxima `A_F(δ)` are attained. -/
theorem isGreatest {δ : ℝ} (hδ : 0 ≤ δ) : IsGreatest ((fun μ => aeval μ f) ''
    {μ | μ ∈ closure (finiteImageLaws (Cube m)) ∧ μ ⊤ ≤ δ}) (capMax (fun μ => aeval μ f) δ) :=
  isGreatest_capMax (continuous_aeval f).continuousOn h.one_le hδ

/-- `A_F` is monotone on `[0, ∞)`. -/
theorem capMax_mono {σ δ : ℝ} (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) :
    capMax (fun μ => aeval μ f) σ ≤ capMax (fun μ => aeval μ f) δ :=
  PosetLaws.Undecidability.capMax_mono (continuous_aeval f).continuousOn h.one_le hσ hσδ

/-- `A_F ≥ 0` on `[0, ∞)`. -/
theorem capMax_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ capMax (fun μ => aeval μ f) δ :=
  h.capMax_zero ▸ h.capMax_mono le_rfl hδ

/-- The cap modulus in the form `A_F(δ) - A_F(σ) ≤ B (δ - σ) / δ`. -/
theorem capMax_sub_capMax_le {σ δ : ℝ} (hσ : 0 ≤ σ) (hσδ : σ ≤ δ) (hδ1 : δ ≤ 1) (hδ : 0 < δ) :
    capMax (fun μ => aeval μ f) δ - capMax (fun μ => aeval μ f) σ ≤ B * (δ - σ) / δ := by
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have hpow : δ ^ ((m : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hfrac : 0 ≤ 1 - σ / δ := by
    rw [sub_nonneg, div_le_one hδ]
    exact hσδ
  have hkey := h.capMax_sub_le σ δ hσ hσδ hδ1 hδ
  have h2 : B * (1 - σ / δ) * δ ^ ((m : ℝ)⁻¹) ≤ B * (1 - σ / δ) * 1 :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hfrac)
  have h3 : B * (δ - σ) / δ = B * (1 - σ / δ) := by
    rw [mul_div_assoc, sub_div, div_self hδ.ne']
  linarith

/-- The maximum over a list of finite image laws is a lower bound for `A_F`. -/
theorem netMax_le_capMax {L : List (RatVec (Cube m))}
    (hL : ∀ q ∈ L, q.toFun ∈ finiteImageLaws (Cube m)) {δ : ℚ} (hδ : 0 ≤ δ) :
    (netMax f L δ : ℝ) ≤ capMax (fun μ => aeval μ f) δ := by
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  refine netMax_le (h.capMax_nonneg hδR) fun q hq hqδ => ?_
  have hqδR : q.toFun ⊤ ≤ (δ : ℝ) := by
    rw [← RatVec.cast_toRatFun]
    exact Rat.cast_le.2 hqδ
  have hA := RatVec.aeval_toFun f q
  rw [← hA]
  exact (h.isGreatest hδR).2 ⟨q.toFun, ⟨subset_closure (hL q hq), hqδR⟩, rfl⟩

/-- A list `ε`-dense in `U(B_m)` gives an upper bound for `A_F(δ)` at the cap `δ + 2ε`. -/
theorem capMax_le_netMax {L : List (RatVec (Cube m))} {ε : ℚ}
    (hLmem : ∀ q ∈ L, q.toFun ∈ finiteImageLaws (Cube m))
    (hL : ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ L, tvDist v q.toFun ≤ ε) {δ : ℚ}
    (hδ : 0 ≤ δ) :
    capMax (fun μ => aeval μ f) δ ≤ (netMax f L (δ + 2 * ε) : ℝ) + B * ε := by
  have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨μ, ⟨hμ, hμδ⟩, hμeq⟩ := (h.isGreatest hδR).1
  have hμeq' : aeval μ f = capMax (fun μ => aeval μ f) (δ : ℝ) := hμeq
  obtain ⟨q, hq, hqε⟩ := hL μ hμ
  have hTop := (abs_le.1 (abs_sub_le_two_mul_tvDist μ q.toFun ⊤)).1
  have hqδ : q.toRatFun ⊤ ≤ δ + 2 * ε := by
    have hR : ((q.toRatFun ⊤ : ℚ) : ℝ) ≤ ((δ + 2 * ε : ℚ) : ℝ) := by
      rw [RatVec.cast_toRatFun]
      push_cast
      linarith
    exact Rat.cast_le.1 hR
  have hlip := (abs_le.1 (h.lipschitz μ hμ q.toFun (subset_closure (hLmem q hq)))).2
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have hBε : (B : ℝ) * tvDist μ q.toFun ≤ B * ε := mul_le_mul_of_nonneg_left hqε hB
  have hleR : ((eval q.toRatFun f : ℚ) : ℝ) ≤ (netMax f L (δ + 2 * ε) : ℝ) :=
    Rat.cast_le.2 (le_netMax hq hqδ)
  have hA := RatVec.aeval_toFun f q
  linarith

/-- A list `ε`-dense in `U(B_m)` gives a lower bound `A_F(δ - 2ε) - Bε` for its maximum at the
cap `δ`. -/
theorem capMax_sub_le_netMax {L : List (RatVec (Cube m))} {ε : ℚ}
    (hLmem : ∀ q ∈ L, q.toFun ∈ finiteImageLaws (Cube m))
    (hL : ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ L, tvDist v q.toFun ≤ ε) {δ : ℚ}
    (hδε : 0 ≤ δ - 2 * ε) :
    capMax (fun μ => aeval μ f) (δ - 2 * ε) - B * ε ≤ (netMax f L δ : ℝ) := by
  have hc : (0 : ℝ) ≤ (δ : ℝ) - 2 * ε := by
    have h0 : (0 : ℝ) ≤ ((δ - 2 * ε : ℚ) : ℝ) := by exact_mod_cast hδε
    push_cast at h0
    exact h0
  obtain ⟨μ, ⟨hμ, hμc⟩, hμeq⟩ := (h.isGreatest hc).1
  have hμeq' : aeval μ f = capMax (fun μ => aeval μ f) ((δ : ℝ) - 2 * ε) := hμeq
  obtain ⟨q, hq, hqε⟩ := hL μ hμ
  have hTop := (abs_le.1 (abs_sub_le_two_mul_tvDist μ q.toFun ⊤)).1
  have hqδ : q.toRatFun ⊤ ≤ δ := by
    have hR : ((q.toRatFun ⊤ : ℚ) : ℝ) ≤ ((δ : ℚ) : ℝ) := by
      rw [RatVec.cast_toRatFun]
      linarith
    exact Rat.cast_le.1 hR
  have hlip := (abs_le.1 (h.lipschitz μ hμ q.toFun (subset_closure (hLmem q hq)))).2
  have hB : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have hBε : (B : ℝ) * tvDist μ q.toFun ≤ B * ε := mul_le_mul_of_nonneg_left hqε hB
  have hleR : ((eval q.toRatFun f : ℚ) : ℝ) ≤ (netMax f L δ : ℝ) :=
    Rat.cast_le.2 (le_netMax hq hqδ)
  have hA := RatVec.aeval_toFun f q
  linarith

end CapExcessData

/-! ### Rational bounds for the cap excess -/

/-- Lower bounds for the cap excess `D(δ)` at a rational `δ ∈ (0, 1/2]` from the lists
`net n` (`0` elsewhere). -/
def excessLower (f : MvPolynomial (Cube m) ℚ) (net : ℕ → List (RatVec (Cube m))) (δ : ℚ)
    (n : ℕ) : ℚ :=
  if 0 < δ ∧ δ ≤ 1 / 2 then netMax f (net n) δ - δ else 0

/-- Upper bounds for the cap excess `D(δ)` at a rational `δ ∈ (0, 1/2]` from the lists `net n`,
`1/(n+1)`-dense in `U(B_m)` (`0` elsewhere). -/
def excessUpper (f : MvPolynomial (Cube m) ℚ) (B : ℚ) (net : ℕ → List (RatVec (Cube m)))
    (δ : ℚ) (n : ℕ) : ℚ :=
  if 0 < δ ∧ δ ≤ 1 / 2 then netMax f (net n) (δ + 2 / (n + 1)) + B / (n + 1) - δ else 0

/-- The lower bounds are computable from computable lists. -/
theorem computable₂_excessLower (f : MvPolynomial (Cube m) ℚ) {net : ℕ → List (RatVec (Cube m))}
    (hnet : Computable net) : Computable₂ (excessLower f net) := by
  change Computable fun p : ℚ × ℕ => excessLower f net p.1 p.2
  have hN : Computable fun p : ℚ × ℕ => netMax f (net p.2) p.1 :=
    (primrec₂_netMax f).to_comp.comp (hnet.comp Computable.snd) Computable.fst
  have hthen : Computable fun p : ℚ × ℕ => netMax f (net p.2) p.1 - p.1 :=
    (Primrec₂.to_comp Primrec.rat_sub).comp hN Computable.fst
  have hguard : Primrec fun p : ℚ × ℕ => decide (0 < p.1 ∧ p.1 ≤ 1 / 2) :=
    (PrimrecPred.and (Primrec.rat_lt.comp (Primrec.const (0 : ℚ)) Primrec.fst)
      (Primrec.rat_le.comp Primrec.fst (Primrec.const (1 / 2 : ℚ)))).decide
  refine (Computable.cond (c := fun p : ℚ × ℕ => decide (0 < p.1 ∧ p.1 ≤ 1 / 2))
    hguard.to_comp hthen (Computable.const (0 : ℚ))).of_eq fun p => ?_
  by_cases h : 0 < p.1 ∧ p.1 ≤ 1 / 2
  · simp only [excessLower, ite_eq_left h, decide_eq_true h, Bool.cond_true]
  · simp only [excessLower, ite_eq_right h, decide_eq_false h, Bool.cond_false]

/-- The upper bounds are computable from computable lists. -/
theorem computable₂_excessUpper (f : MvPolynomial (Cube m) ℚ) (B : ℚ)
    {net : ℕ → List (RatVec (Cube m))} (hnet : Computable net) :
    Computable₂ (excessUpper f B net) := by
  change Computable fun p : ℚ × ℕ => excessUpper f B net p.1 p.2
  have hd : Primrec fun p : ℚ × ℕ => (p.2 : ℚ) + 1 :=
    Primrec.rat_add.comp (Primrec.rat_natCast.comp Primrec.snd) (Primrec.const (1 : ℚ))
  have hδ : Primrec fun p : ℚ × ℕ => p.1 + 2 / ((p.2 : ℚ) + 1) :=
    Primrec.rat_add.comp Primrec.fst (Primrec.rat_div.comp (Primrec.const (2 : ℚ)) hd)
  have hN : Computable fun p : ℚ × ℕ => netMax f (net p.2) (p.1 + 2 / ((p.2 : ℚ) + 1)) :=
    (primrec₂_netMax f).to_comp.comp (hnet.comp Computable.snd) hδ.to_comp
  have hB : Primrec fun p : ℚ × ℕ => B / ((p.2 : ℚ) + 1) :=
    Primrec.rat_div.comp (Primrec.const B) hd
  have hthen : Computable fun p : ℚ × ℕ =>
      netMax f (net p.2) (p.1 + 2 / ((p.2 : ℚ) + 1)) + B / ((p.2 : ℚ) + 1) - p.1 :=
    (Primrec₂.to_comp Primrec.rat_sub).comp
      ((Primrec₂.to_comp Primrec.rat_add).comp hN hB.to_comp) Computable.fst
  have hguard : Primrec fun p : ℚ × ℕ => decide (0 < p.1 ∧ p.1 ≤ 1 / 2) :=
    (PrimrecPred.and (Primrec.rat_lt.comp (Primrec.const (0 : ℚ)) Primrec.fst)
      (Primrec.rat_le.comp Primrec.fst (Primrec.const (1 / 2 : ℚ)))).decide
  refine (Computable.cond (c := fun p : ℚ × ℕ => decide (0 < p.1 ∧ p.1 ≤ 1 / 2))
    hguard.to_comp hthen (Computable.const (0 : ℚ))).of_eq fun p => ?_
  by_cases h : 0 < p.1 ∧ p.1 ≤ 1 / 2
  · simp only [excessUpper, ite_eq_left h, decide_eq_true h, Bool.cond_true]
  · simp only [excessUpper, ite_eq_right h, decide_eq_false h, Bool.cond_false]

namespace CapExcessData

variable {f : MvPolynomial (Cube m) ℚ} {B : ℚ} (h : CapExcessData f B)
  {net : ℕ → List (RatVec (Cube m))}
include h

/-- The lower bounds are lower bounds of `D`. -/
theorem excessLower_le (hmem : ∀ n, ∀ q ∈ net n, q.toFun ∈ finiteImageLaws (Cube m)) {δ : ℚ}
    (hδ : 0 < δ ∧ δ ≤ 1 / 2) (n : ℕ) : (excessLower f net δ n : ℝ) ≤ capExcess f δ := by
  have h1 := h.netMax_le_capMax (hmem n) hδ.1.le
  unfold excessLower capExcess
  rw [ite_eq_left hδ, h.capMax_zero]
  push_cast
  linarith

/-- The upper bounds are upper bounds of `D`. -/
theorem le_excessUpper (hmem : ∀ n, ∀ q ∈ net n, q.toFun ∈ finiteImageLaws (Cube m))
    (hdense : ∀ n, ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n,
      tvDist v q.toFun ≤ 1 / (n + 1)) {δ : ℚ} (hδ : 0 < δ ∧ δ ≤ 1 / 2) (n : ℕ) :
    capExcess f δ ≤ excessUpper f B net δ n := by
  have hd : ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n,
      tvDist v q.toFun ≤ ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) := fun v hv => by
    obtain ⟨q, hq, hle⟩ := hdense n v hv
    exact ⟨q, hq, by push_cast; exact hle⟩
  have h1 := h.capMax_le_netMax (hmem n) hd (ε := 1 / ((n : ℚ) + 1)) hδ.1.le
  have hsum : (2 : ℚ) / ((n : ℚ) + 1) = 2 * (1 / ((n : ℚ) + 1)) := by ring
  have hBq : B / ((n : ℚ) + 1) = B * (1 / ((n : ℚ) + 1)) := by ring
  unfold excessUpper capExcess
  rw [ite_eq_left hδ, h.capMax_zero, hsum, hBq]
  push_cast at h1 ⊢
  linarith

/-- The gap between the bounds is at most `(4B/δ + 2B)/(n+1)` once `2/(n+1) ≤ δ`. -/
theorem excessUpper_sub_excessLower_le
    (hmem : ∀ n, ∀ q ∈ net n, q.toFun ∈ finiteImageLaws (Cube m))
    (hdense : ∀ n, ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n,
      tvDist v q.toFun ≤ 1 / (n + 1)) {δ : ℚ} (hδ : 0 < δ ∧ δ ≤ 1 / 2) {n : ℕ}
    (hn : 2 / ((n : ℚ) + 1) ≤ δ) :
    excessUpper f B net δ n - excessLower f net δ n ≤ (4 * B / δ + 2 * B) / (n + 1) := by
  set ε : ℚ := 1 / ((n : ℚ) + 1) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have h2ε : (2 : ℚ) / ((n : ℚ) + 1) = 2 * ε := by rw [hε]; ring
  have hBε : B / ((n : ℚ) + 1) = B * ε := by rw [hε]; ring
  have hgε : (4 * B / δ + 2 * B) / ((n : ℚ) + 1) = (4 * B / δ + 2 * B) * ε := by rw [hε]; ring
  have hd : ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n, tvDist v q.toFun ≤ (ε : ℝ) :=
    fun v hv => by
      obtain ⟨q, hq, hle⟩ := hdense n v hv
      exact ⟨q, hq, by rw [hε]; push_cast; exact hle⟩
  rw [h2ε] at hn
  have f1 := h.netMax_le_capMax (hmem n) (δ := δ + 2 * ε) (by linarith [hδ.1])
  have f2 := h.capMax_sub_le_netMax (hmem n) hd (δ := δ) (by linarith)
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδ.1
  have hεR : (0 : ℝ) ≤ ε := by exact_mod_cast hε0
  have hnR : 2 * (ε : ℝ) ≤ δ := by exact_mod_cast hn
  have hδ1R : (δ : ℝ) ≤ 1 / 2 := by
    have h' : (δ : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 hδ.2
    push_cast at h'
    exact h'
  have hBR : (0 : ℝ) ≤ B := by exact_mod_cast h.nonneg
  have f3 := h.capMax_sub_capMax_le (σ := δ - 2 * ε) (δ := δ + 2 * ε) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have f4 : (B : ℝ) * ((δ + 2 * ε) - (δ - 2 * ε)) / (δ + 2 * ε) ≤ B * (4 * ε) / δ := by
    rw [show (δ + 2 * ε : ℝ) - (δ - 2 * ε) = 4 * ε by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hBR (by linarith)) hδR (by linarith)
  have hid : (B : ℝ) * (4 * ε) / δ + 2 * B * ε = (4 * B / δ + 2 * B) * ε := by ring
  unfold excessUpper excessLower
  rw [ite_eq_left hδ, ite_eq_left hδ, h2ε, hBε, hgε, ← Rat.cast_le (K := ℝ)]
  push_cast at f1 f2 ⊢
  linarith

/-- The gap between the bounds closes, at every rational `δ`. -/
theorem exists_excessUpper_sub_excessLower_le
    (hmem : ∀ n, ∀ q ∈ net n, q.toFun ∈ finiteImageLaws (Cube m))
    (hdense : ∀ n, ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n,
      tvDist v q.toFun ≤ 1 / (n + 1)) (δ : ℚ) (k : ℕ) :
    ∃ n, excessUpper f B net δ n - excessLower f net δ n ≤ ((2 : ℚ) ^ k)⁻¹ := by
  by_cases hδ : 0 < δ ∧ δ ≤ 1 / 2
  · have hδ0 : (0 : ℚ) < δ := hδ.1
    have hB : (0 : ℚ) ≤ B := h.nonneg
    have hC : (0 : ℚ) ≤ 4 * B / δ + 2 * B := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ + (4 * B / δ + 2 * B) * 2 ^ k)
    have hnn : (0 : ℚ) ≤ (4 * B / δ + 2 * B) * 2 ^ k := by positivity
    have h2d : (0 : ℚ) ≤ 2 / δ := by positivity
    have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have h2 : 2 / ((n : ℚ) + 1) ≤ δ := by
      rw [div_le_iff₀ hn1]
      have h3 : 2 / δ < (n : ℚ) := by linarith
      rw [div_lt_iff₀ hδ0] at h3
      nlinarith
    have hgap := h.excessUpper_sub_excessLower_le hmem hdense hδ h2
    have hfin : (4 * B / δ + 2 * B) / ((n : ℚ) + 1) ≤ ((2 : ℚ) ^ k)⁻¹ := by
      rw [div_le_iff₀ hn1, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    exact ⟨n, hgap.trans hfin⟩
  · exact ⟨0, by simp only [excessUpper, excessLower, ite_eq_right hδ, sub_self]; positivity⟩

/-- **The cap excess is computable** at the rational caps `δ ∈ (0, 1/2]`. -/
theorem computableRealOn_capExcess :
    ComputableRealOn (fun δ : ℚ => capExcess f δ) {δ | 0 < δ ∧ δ ≤ 1 / 2} := by
  obtain ⟨net, hnet, hnetk⟩ := closureComputablyCompact (Cube m)
  have hdense : ∀ n, ∀ v ∈ closure (finiteImageLaws (Cube m)), ∃ q ∈ net n,
      tvDist v q.toFun ≤ 1 / (n + 1) := fun n => (hnetk n).2
  exact ComputableRealOn.of_bounds (computable₂_excessLower f hnet)
    (computable₂_excessUpper f B hnet) (fun δ hδ n => h.excessLower_le (fun n => (hnetk n).1) hδ n)
    (fun δ hδ n => h.le_excessUpper (fun n => (hnetk n).1) hdense hδ n)
    (h.exists_excessUpper_sub_excessLower_le (fun n => (hnetk n).1) hdense)

end CapExcessData

end Wildness

end PosetLaws.Undecidability
